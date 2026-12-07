/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBC04CorrelationClustNPAndPTASCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Ailon–Charikar–Newman (2008): `KwikCluster` `3`-Approx, `2.5`-LP Pivot, & `2 - 2/(n-1)` Gap

This module formalizes the combinatorial and pairwise-LP correlation clustering theory of
Nir Ailon, Moses Charikar, and Alantha Newman, *"Aggregating inconsistent information"*,
*Journal of the ACM* **55**(5):23 (2008), `doi:10.1145/1411509.1411513`:

1. **Bad-Triangle `(+, +, -)` Fractional Dual Packing (`Section 1`):**
   - Formalizes bad triangles (`IsBadTriangle`, `badTrianglesIn`) and proves that every integral
     clustering and every feasible pairwise triangle-inequality metric LP solution (`PairwiseLPFeasible`)
     pays cost at least `1` on every bad triangle (`badTriangle_disagree_ge_one`,
     `badTriangle_lp_ge_one`).
   - Proves weak LP duality for fractional bad-triangle packings (`badTriangle_dual_packing_lb`):
     if `∑_{T ∋ e} β(T) ≤ 1` for every unordered edge `e`, then `∑_T β(T) ≤ pairwiseLPVal G x` and
     `∑_T β(T) ≤ optDisagree G`.

2. **LP-Free Uniform-Pivot `KwikCluster` `3`-Approximation & Exact `3 - 6/n` Tightness (`Section 2`):**
   - Defines exact recursive rational expected disagreement `kwikClusterExp G S : ℚ` and the
     corresponding recursive alive-pivot dual weights `kwikTriBeta G S T : ℚ`.
   - Proves the exact mistake-to-packing identity `kwikClusterExp G S = 3 * ∑_T kwikTriBeta G S T`
     and edge-packing feasibility `∑_{T ∋ e} kwikTriBeta G S T ≤ 1`, establishing
     **`kwikClusterExp G Finset.univ ≤ 3 * optDisagree G`** and
     **`(kwikClusterExp G Finset.univ : ℝ) ≤ 3 * pairwiseLPVal G x`** (`acn08_kwikCluster_three_approx`),
     plus deterministic pivot derandomization (`acn08_kwikCluster_exists_det_three_approx`).
   - Proves exact asymptotic tightness on `K_n \ {e_{01}}` (`acnTightGraph n`, `n ≥ 3`):
     `optDisagree = 1`, **`kwikClusterExp (acnTightGraph n) Finset.univ = 3 - 6 / n`**
     (`acnTightGraph_kwikClusterExp`), hitting **`29 / 10`** at `n = 60` (`witness_acn08_tightness_n60`).

3. **General Product-Measure LP-Pivot Framework & `2.5`-Approximation (`Section 3`):**
   - Establishes exact product-measure marginal identities (`sum_prodProb_eq_one`, `sum_prodProb_mem`,
     `sum_prodProb_mem_pair`) and the reusable global inductive theorem `lpPivotExp_le_alpha_mul_lp`
     converting any `2`-vertex edge bound and `3`-vertex triangle charge bound (`≤ α`) into a global
     `α`-approximation guarantee `lpPivotExp G rule x Finset.univ ≤ α * pairwiseLPVal G x`.
   - Instantiates `rule = id` (`f^+(x) = f^-(x) = x`) to prove `ACN '08`'s **`5/2`-approximation**
     (`acn08_lp_pivot_five_halves_approx`) across all four triangle sign patterns `(+,+,+)`,
     `(+,+,-)`, `(+,-,-)`, `(-,-,-)`, together with the exact **`5/2` bottleneck** at `(1/2, 1/2, 1)`
     on `(+,+,-)` (`witness_acn08_five_halves_bottleneck`).

4. **Exact `+`-Star `K_{1, n-1}` Pairwise-LP vs. Cluster-LP Separation (`Section 4`):**
   - Proves for every `n ≥ 3` on the `+`-star `K_{1, n-1}` (`starGraph n`):
     - `optDisagree (starGraph n) = n - 2` (`starGraph_optDisagree`);
     - `OPT_PairwiseLP = (n - 1) / 2` (`starGraph_pairwiseLP_opt`), yielding exact integrality gap
       **`2 - 2 / (n - 1)`** (`starGraph_integrality_gap_eq`);
     - **Exponential-size Cluster LP exactness (`starGraph_clusterLP_exact`):**
       `OPT_ClusterLP = OPT_int = n - 2` (`gap = 1`), contrasting directly with the `2 - 2/(n-1)`
       gap of the `O(n³)` pairwise triangle-LP;
     - **Non-metric collapse (`starGraph_nonmetric_lp_zero`):** dropping the triangle inequality
       collapses the pairwise relaxation objective to **`0`**!

## External Lean 4 Prior-Art Attribution

We acknowledge and credit `https://github.com/google-deepmind/formal-papers`
(`PaperLib/Optimization/Combinatorial/CorrelationClustering/{Basic,Preclustering,Rounding,Pillars}.lean`),
which formalizes the exponential-size Cluster LP (`1.485`-approximation). This module is strictly
complementary, establishing the combinatorial `KwikCluster` `3`-approximation, the pairwise
triangle-LP `2.5`-approximation, and the exact `2 - 2/(n-1)` polyhedral separation between the
pairwise metric LP and the Cluster LP.
-/

set_option autoImplicit false

namespace PNP.ACN08KwikClusterAndTriangleLPGapCore

open Classical
open PNP.BBC04CorrelationClustNPAndPTASCore

private theorem ite_of_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_of_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ## Section 1: Pairwise Triangle-Inequality LP & Bad-Triangle `(+, +, -)` Dual Packing -/

/-- Pairwise triangle-inequality metric LP feasibility for complete-graph Correlation Clustering:
symmetric `[0, 1]`-valued pseudometric `x : Fin n → Fin n → ℝ` with zero diagonal. -/
structure PairwiseLPFeasible {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop where
  -- Every variable is nonnegative (`0 ≤ x u v`).
  nonneg : ∀ u v : Fin n, 0 ≤ x u v
  -- Every variable is at most `1` (`x u v ≤ 1`).
  le_one : ∀ u v : Fin n, x u v ≤ 1
  -- Zero self-distance (`x u u = 0`).
  diag : ∀ u : Fin n, x u u = 0
  -- Symmetry (`x u v = x v u`).
  symm : ∀ u v : Fin n, x u v = x v u
  -- Triangle inequality (`x u w ≤ x u v + x v w`).
  tri : ∀ u v w : Fin n, x u w ≤ x u v + x v w

/-- Relaxed non-metric `[0, 1]` feasibility without the triangle inequality. -/
structure NonMetricLPFeasible {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop where
  -- Every variable is nonnegative.
  nonneg : ∀ u v : Fin n, 0 ≤ x u v
  -- Every variable is at most `1`.
  le_one : ∀ u v : Fin n, x u v ≤ 1
  -- Zero self-distance.
  diag : ∀ u : Fin n, x u u = 0
  -- Symmetry.
  symm : ∀ u v : Fin n, x u v = x v u

/-- Per-edge LP cost of unordered pair `{u, v}`: `x u v` for a `+`-edge, `1 - x u v` for a `-`-edge. -/
def lpEdgeCost {n : ℕ} (G : SignedCompleteGraph n) (x : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  if G.plus u v then x u v else 1 - x u v

/-- `lpEdgeCost` is symmetric whenever `x` is symmetric. -/
theorem lpEdgeCost_symm {n : ℕ} (G : SignedCompleteGraph n) {x : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, x u v = x v u) (u v : Fin n) :
    lpEdgeCost G x u v = lpEdgeCost G x v u := by
  unfold lpEdgeCost; rw [G.plus_symm, hsymm]

/-- `lpEdgeCost` is nonnegative whenever `0 ≤ x u v ≤ 1`. -/
theorem lpEdgeCost_nonneg {n : ℕ} (G : SignedCompleteGraph n) {x : Fin n → Fin n → ℝ}
    (h0 : ∀ u v, 0 ≤ x u v) (h1 : ∀ u v, x u v ≤ 1) (u v : Fin n) :
    0 ≤ lpEdgeCost G x u v := by
  unfold lpEdgeCost; split_ifs <;> linarith [h0 u v, h1 u v]

/-- Canonical finset of unordered pairs strictly inside a vertex subset `S : Finset (Fin n)`. -/
def unorderedPairsIn {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (unorderedPairs n).filter fun e => e.1 ∈ S ∧ e.2 ∈ S

/-- Total pairwise LP objective on subset `S`. -/
def lpBudget {n : ℕ} (G : SignedCompleteGraph n) (x : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  ∑ e ∈ unorderedPairsIn S, lpEdgeCost G x e.1 e.2

/-- Total pairwise LP objective over the full graph `Finset.univ`. -/
def pairwiseLPVal {n : ℕ} (G : SignedCompleteGraph n) (x : Fin n → Fin n → ℝ) : ℝ :=
  lpBudget G x Finset.univ

/-- Every integral clustering `c` induces a feasible `{0, 1}` pairwise LP solution with exact
objective equal to `disagreeCount G c`. -/
def clusteringToLP {n : ℕ} (c : Clustering n) : Fin n → Fin n → ℝ := fun u v =>
  if c u = c v then 0 else 1

/-- `clusteringToLP c` is always feasible for the pairwise triangle-inequality metric LP. -/
theorem clusteringToLP_feasible {n : ℕ} (c : Clustering n) :
    PairwiseLPFeasible (clusteringToLP c) where
  nonneg u v := by unfold clusteringToLP; split_ifs <;> norm_num
  le_one u v := by unfold clusteringToLP; split_ifs <;> norm_num
  diag u := by simp [clusteringToLP]
  symm u v := by unfold clusteringToLP; by_cases h : c u = c v <;> simp [h, eq_comm]
  tri u v w := by
    unfold clusteringToLP
    by_cases h1 : c u = c v
    · by_cases h2 : c v = c w
      · rw [ite_of_pos (h1.trans h2), ite_of_pos h1, ite_of_pos h2]; norm_num
      · rw [ite_of_pos h1, ite_of_neg h2]; split_ifs <;> norm_num
    · rw [ite_of_neg h1]; split_ifs <;> norm_num

/-- Exact objective agreement: `pairwiseLPVal G (clusteringToLP c) = disagreeCount G c`. -/
theorem pairwiseLPVal_clusteringToLP {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) :
    pairwiseLPVal G (clusteringToLP c) = (disagreeCount G c : ℝ) := by
  unfold pairwiseLPVal lpBudget unorderedPairsIn disagreeCount
  have huniv : ((unorderedPairs n).filter fun e => e.1 ∈ Finset.univ ∧ e.2 ∈ Finset.univ) =
      unorderedPairs n := by ext e; simp
  rw [huniv, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold lpEdgeCost clusteringToLP isDisagreeEdge
  cases G.plus e.1 e.2 <;> by_cases hc : c e.1 = c e.2 <;> simp [hc]

/-- A bad triangle `(+, +, -)` in `G`: a `3`-vertex subset `T : Finset (Fin n)` containing exactly
`2` `+`-edges and `1` `-`-edge. -/
def IsBadTriangle {n : ℕ} (G : SignedCompleteGraph n) (T : Finset (Fin n)) : Prop :=
  T.card = 3 ∧ clusterPlusEdges G T = 2

/-- Finset of all bad triangles `(+, +, -)` contained in `S : Finset (Fin n)`. -/
noncomputable def badTrianglesIn {n : ℕ} (G : SignedCompleteGraph n)
    (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (S.powersetCard 3).filter fun T => clusterPlusEdges G T = 2

/-- Helper: canonical ordered pair `(min x y, max x y)` uniquely identifies the unordered pair `{x, y}`. -/
private theorem ordPair_ne_of_ne {n : ℕ} {a b c d : Fin n}
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    (if a < b then (a, b) else (b, a)) ≠ (if c < d then (c, d) else (d, c)) := by
  intro h; split_ifs at h <;>
    exact hne (by have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; tauto)

/-- Characterization of a bad triangle: `T = {a, b, c}` with `a, b, c` distinct, `(a, b)` and
`(a, c)` labeled `+`, and `(b, c)` labeled `-`. -/
theorem isBadTriangle_exists_apex {n : ℕ} (G : SignedCompleteGraph n) {T : Finset (Fin n)}
    (hbad : IsBadTriangle G T) :
    ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ T = {a, b, c} ∧
      G.plus a b = true ∧ G.plus a c = true ∧ G.plus b c = false := by
  rcases Finset.card_eq_three.mp hbad.1 with ⟨u, v, w, huv, huw, hvw, rfl⟩
  have hpairs : (unorderedPairsIn {u, v, w}).card = 3 := by
    have h2 := two_mul_clusterPairs_eq G {u, v, w}
    have hc3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hvw]
      · simp [huv, huw]
    have hsplit : clusterPlusEdges G {u, v, w} + clusterMinusEdges G {u, v, w} =
        (unorderedPairsIn {u, v, w}).card := by
      unfold clusterPlusEdges clusterMinusEdges unorderedPairsIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
        cases G.plus e.1 e.2 <;> tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2.2] at h2; cases h2.2.2.2
    rw [hc3] at h2; omega
  have hcount : (if G.plus u v then 1 else 0) + (if G.plus u w then 1 else 0) +
      (if G.plus v w then 1 else 0) = clusterPlusEdges G {u, v, w} := by
    let p_uv : Fin n × Fin n := if u < v then (u, v) else (v, u)
    let p_uw : Fin n × Fin n := if u < w then (u, w) else (w, u)
    let p_vw : Fin n × Fin n := if v < w then (v, w) else (w, v)
    have hp_mem : ∀ (x y : Fin n), x ≠ y → x ∈ ({u, v, w} : Finset (Fin n)) →
        y ∈ ({u, v, w} : Finset (Fin n)) →
        (if x < y then (x, y) else (y, x)) ∈ unorderedPairsIn {u, v, w} := by
      intro x y hxy hx hy; unfold unorderedPairsIn unorderedPairs
      split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hx, hy⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne (not_lt.mp hlt) hxy.symm⟩, hy, hx⟩
    have hplus_ord : ∀ x y : Fin n,
        G.plus (if x < y then (x, y) else (y, x)).1 (if x < y then (x, y) else (y, x)).2 =
          G.plus x y := fun x y => by split_ifs <;> [rfl; exact G.plus_symm y x]
    have hne1 : p_uv ≠ p_uw := ordPair_ne_of_ne (by tauto)
    have hne2 : p_uv ≠ p_vw := ordPair_ne_of_ne (by tauto)
    have hne3 : p_uw ≠ p_vw := ordPair_ne_of_ne (by tauto)
    have hset : unorderedPairsIn {u, v, w} = {p_uv, p_uw, p_vw} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hp_mem u v huv (by simp) (by simp)
        · exact hp_mem u w huw (by simp) (by simp)
        · exact hp_mem v w hvw (by simp) (by simp)
      · rw [hpairs, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [hne3]
        · simp [hne1, hne2]
    have hpe_eq : clusterPlusEdges G {u, v, w} =
        ((unorderedPairsIn {u, v, w}).filter fun e => G.plus e.1 e.2 = true).card := by
      unfold clusterPlusEdges unorderedPairsIn; congr 1; ext e; simp [and_assoc]
    rw [hpe_eq, hset, Finset.card_filter, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton, hplus_ord u v, hplus_ord u w, hplus_ord v w]
    · omega
    · simp [hne3]
    · simp [hne1, hne2]
  rw [hbad.2] at hcount
  cases h1 : G.plus u v <;> cases h2 : G.plus u w <;> cases h3 : G.plus v w <;>
    simp [h1, h2, h3] at hcount
  · exact ⟨w, u, v, huw.symm, huv, hvw.symm, by ext z; simp; tauto,
      by rw [G.plus_symm]; exact h2, by rw [G.plus_symm]; exact h3, h1⟩
  · exact ⟨v, u, w, huv.symm, huw, hvw, by ext z; simp; tauto,
      by rw [G.plus_symm]; exact h1, h3, h2⟩
  · exact ⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩

/-- **Pairwise Metric LP Lower Bound on Every Bad Triangle (`badTriangle_lp_ge_one`):**
Every feasible pairwise metric LP solution `x` pays total LP cost at least `1` across the three
edges of any bad triangle `T`. -/
theorem badTriangle_lp_ge_one {n : ℕ} (G : SignedCompleteGraph n)
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x)
    {T : Finset (Fin n)} (hbad : IsBadTriangle G T) :
    1 ≤ lpBudget G x T := by
  obtain ⟨a, b, c, hab, hbc, hac, rfl, h1, h2, h3⟩ := isBadTriangle_exists_apex G hbad
  let p_ab : Fin n × Fin n := if a < b then (a, b) else (b, a)
  let p_ac : Fin n × Fin n := if a < c then (a, c) else (c, a)
  let p_bc : Fin n × Fin n := if b < c then (b, c) else (c, b)
  have hmem : ∀ (u v : Fin n), u ≠ v → u ∈ ({a, b, c} : Finset (Fin n)) →
      v ∈ ({a, b, c} : Finset (Fin n)) →
      (if u < v then (u, v) else (v, u)) ∈ unorderedPairsIn {a, b, c} := by
    intro u v huv hu hv; unfold unorderedPairsIn unorderedPairs
    split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hu, hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (not_lt.mp hlt) huv.symm⟩, hv, hu⟩
  have hcost : ∀ u v : Fin n,
      lpEdgeCost G x (if u < v then (u, v) else (v, u)).1 (if u < v then (u, v) else (v, u)).2 =
        lpEdgeCost G x u v := fun u v => by split_ifs <;> [rfl; exact lpEdgeCost_symm G hx.symm v u]
  have hne1 : p_ab ≠ p_ac := ordPair_ne_of_ne (by tauto)
  have hne2 : p_ab ≠ p_bc := ordPair_ne_of_ne (by tauto)
  have hne3 : p_ac ≠ p_bc := ordPair_ne_of_ne (by tauto)
  have hsub : ({p_ab, p_ac, p_bc} : Finset (Fin n × Fin n)) ⊆ unorderedPairsIn {a, b, c} := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hmem a b hab (by simp) (by simp)
    · exact hmem a c hac (by simp) (by simp)
    · exact hmem b c hbc (by simp) (by simp)
  have hsum_le : ∑ e ∈ ({p_ab, p_ac, p_bc} : Finset (Fin n × Fin n)), lpEdgeCost G x e.1 e.2 ≤
      lpBudget G x {a, b, c} :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
      lpEdgeCost_nonneg G hx.nonneg hx.le_one e.1 e.2
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton, hcost a b, hcost a c, hcost b c] at hsum_le
  unfold lpEdgeCost at hsum_le
  simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true] at hsum_le
  have htri : x b c ≤ x b a + x a c := hx.tri b a c
  rw [hx.symm b a] at htri
  linarith

/-- **Integral Bad-Triangle Lower Bound (`badTriangle_disagree_ge_one`):**
Every clustering `c` disagrees on at least `1` edge of every bad triangle `T`. -/
theorem badTriangle_disagree_ge_one {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n)
    {T : Finset (Fin n)} (hbad : IsBadTriangle G T) :
    1 ≤ ((unorderedPairsIn T).filter fun e => isDisagreeEdge G c e = true).card := by
  have h1 := badTriangle_lp_ge_one G (clusteringToLP_feasible c) hbad
  have heq : lpBudget G (clusteringToLP c) T =
      (((unorderedPairsIn T).filter fun e => isDisagreeEdge G c e = true).card : ℝ) := by
    unfold lpBudget
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold lpEdgeCost clusteringToLP isDisagreeEdge
    cases G.plus e.1 e.2 <;> by_cases hc : c e.1 = c e.2 <;> simp [hc]
  rw [heq] at h1
  exact_mod_cast h1

/-- **Fractional Bad-Triangle Dual Packing Lower Bound (`badTriangle_dual_packing_lb`):**
If `β : Finset (Fin n) → ℝ` assigns nonnegative weights to bad triangles in `S` such that every
unordered pair `e ∈ unorderedPairsIn S` has edge-load `∑_{T ∈ badTrianglesIn G S, e.1 ∈ T ∧ e.2 ∈ T} β T ≤ 1`,
then `∑ T ∈ badTrianglesIn G S, β T ≤ lpBudget G x S` for every feasible metric LP solution `x`
(and in particular `≤ optDisagree G` when `S = Finset.univ`). -/
theorem badTriangle_dual_packing_lb {n : ℕ} (G : SignedCompleteGraph n) (S : Finset (Fin n))
    (β : Finset (Fin n) → ℝ)
    (hβ_nn : ∀ T ∈ badTrianglesIn G S, 0 ≤ β T)
    (hpack : ∀ e ∈ unorderedPairsIn S,
      ∑ T ∈ (badTrianglesIn G S).filter (fun T => e.1 ∈ T ∧ e.2 ∈ T), β T ≤ 1)
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x) :
    ∑ T ∈ badTrianglesIn G S, β T ≤ lpBudget G x S := by
  calc ∑ T ∈ badTrianglesIn G S, β T
      ≤ ∑ T ∈ badTrianglesIn G S, β T * lpBudget G x T := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hbad : IsBadTriangle G T := by
          simp only [badTrianglesIn, Finset.mem_filter, Finset.mem_powersetCard] at hT
          exact ⟨hT.1.2, hT.2⟩
        have h1 := badTriangle_lp_ge_one G hx hbad
        nlinarith [hβ_nn T hT]
    _ = ∑ T ∈ badTrianglesIn G S, ∑ e ∈ unorderedPairsIn S,
          if e.1 ∈ T ∧ e.2 ∈ T then β T * lpEdgeCost G x e.1 e.2 else 0 := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTS : T ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
        rw [lpBudget, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp only [unorderedPairsIn, Finset.mem_filter]
        constructor
        · rintro ⟨he, h1, h2⟩; exact ⟨⟨he, hTS h1, hTS h2⟩, h1, h2⟩
        · rintro ⟨⟨he, _, _⟩, h1, h2⟩; exact ⟨he, h1, h2⟩
    _ = ∑ e ∈ unorderedPairsIn S,
          (∑ T ∈ (badTrianglesIn G S).filter (fun T => e.1 ∈ T ∧ e.2 ∈ T), β T) *
            lpEdgeCost G x e.1 e.2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ e ∈ unorderedPairsIn S, 1 * lpEdgeCost G x e.1 e.2 := by
        refine Finset.sum_le_sum fun e he => ?_
        exact mul_le_mul_of_nonneg_right (hpack e he) (lpEdgeCost_nonneg G hx.nonneg hx.le_one e.1 e.2)
    _ = lpBudget G x S := by simp [lpBudget]

/-! ## Section 2: `ACN '08` LP-Free `KwikCluster` `3`-Approximation & Exact `3 - 6/n` Tightness -/

/-- Cluster carved out by pivot `u ∈ S` in `KwikCluster`: `u` together with all `+`-neighbors in `S`. -/
def kwikBall {n : ℕ} (G : SignedCompleteGraph n) (S : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  insert u (S.filter fun v => G.plus u v = true)

/-- The remaining active set `S \ kwikBall G S u` is strictly smaller than `S` whenever `u ∈ S`. -/
theorem kwikRem_card_lt {n : ℕ} (G : SignedCompleteGraph n) {S : Finset (Fin n)} {u : Fin n}
    (hu : u ∈ S) : (S \ kwikBall G S u).card < S.card := by
  refine Finset.card_lt_card ⟨Finset.sdiff_subset, ?_⟩
  intro hsub
  have hu' : u ∈ S \ kwikBall G S u := hsub hu
  exact (Finset.mem_sdiff.mp hu').2 (Finset.mem_insert_self u _)

/-- Number of disagreements decided immediately by pivot `u ∈ S`:
`-`-edges inside `kwikBall G S u` plus `+`-edges crossing between `kwikBall G S u` and
`S \ kwikBall G S u`. Notice edges incident to `u` NEVER disagree! -/
def kwikStepCost {n : ℕ} (G : SignedCompleteGraph n) (S : Finset (Fin n)) (u : Fin n) : ℕ :=
  let C := kwikBall G S u
  ((unorderedPairsIn S).filter fun e =>
    (G.plus e.1 e.2 = false ∧ e.1 ∈ C ∧ e.2 ∈ C) ∨
    (G.plus e.1 e.2 = true ∧ ((e.1 ∈ C ∧ e.2 ∉ C) ∨ (e.1 ∉ C ∧ e.2 ∈ C)))).card

/-- Exact one-step bad-triangle bijection: for every `u ∈ S` and every unordered pair `e ∈ unorderedPairsIn S`,
`u` causes a disagreement on `e` iff `u ∉ {e.1, e.2}` and `{u, e.1, e.2}` is a bad triangle `(+, +, -)`! -/
theorem kwikStep_disagree_iff_badTriangle {n : ℕ} (G : SignedCompleteGraph n)
    {S : Finset (Fin n)} {u : Fin n} (hu : u ∈ S) {e : Fin n × Fin n}
    (he : e ∈ unorderedPairsIn S) :
    let C := kwikBall G S u
    ((G.plus e.1 e.2 = false ∧ e.1 ∈ C ∧ e.2 ∈ C) ∨
     (G.plus e.1 e.2 = true ∧ ((e.1 ∈ C ∧ e.2 ∉ C) ∨ (e.1 ∉ C ∧ e.2 ∈ C)))) ↔
    (u ≠ e.1 ∧ u ≠ e.2 ∧ IsBadTriangle G {u, e.1, e.2}) := by
  intro C
  rcases e with ⟨e1, e2⟩
  have he1S : e1 ∈ S := (Finset.mem_filter.mp he).2.1
  have he2S : e2 ∈ S := (Finset.mem_filter.mp he).2.2
  have hlt : e1 < e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have he12 : e1 ≠ e2 := ne_of_lt hlt
  have hmemC : ∀ v ∈ S, v ∈ C ↔ v = u ∨ G.plus u v = true := by
    intro v hv; simp [C, kwikBall, hv]
  have hbad_iff : u ≠ e1 → u ≠ e2 →
      (IsBadTriangle G {u, e1, e2} ↔
        (G.plus e1 e2 = false ∧ G.plus u e1 = true ∧ G.plus u e2 = true) ∨
        (G.plus e1 e2 = true ∧ ((G.plus u e1 = true ∧ G.plus u e2 = false) ∨
          (G.plus u e1 = false ∧ G.plus u e2 = true)))) := by
    intro hu1 hu2
    have hcard3 : ({u, e1, e2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [he12]
      · simp [hu1, hu2]
    constructor
    · intro hbad
      obtain ⟨a, b, c, hab, hbc, hac, heqT, hp1, hp2, hm3⟩ := isBadTriangle_exists_apex G hbad
      have hm_u : u ∈ ({a, b, c} : Finset (Fin n)) := heqT ▸ by simp
      have hm_1 : e1 ∈ ({a, b, c} : Finset (Fin n)) := heqT ▸ by simp
      have hm_2 : e2 ∈ ({a, b, c} : Finset (Fin n)) := heqT ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_u hm_1 hm_2
      rcases hm_u with rfl | rfl | rfl <;> rcases hm_1 with rfl | rfl | rfl <;>
        rcases hm_2 with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hu1 | exact absurd rfl hu2 | exact absurd rfl he12
        | (left; exact ⟨hm3, hp1, hp2⟩)
        | (left; exact ⟨by rw [G.plus_symm]; exact hm3, hp2, hp1⟩)
        | (right; refine ⟨hp2, Or.inl ⟨by rw [G.plus_symm]; exact hp1, hm3⟩⟩)
        | (right; refine ⟨by rw [G.plus_symm]; exact hp2, Or.inr ⟨hm3, by rw [G.plus_symm]; exact hp1⟩⟩)
        | (right; refine ⟨hp1, Or.inl ⟨by rw [G.plus_symm]; exact hp2, by rw [G.plus_symm]; exact hm3⟩⟩)
        | (right; refine ⟨by rw [G.plus_symm]; exact hp1,
            Or.inr ⟨by rw [G.plus_symm]; exact hm3, by rw [G.plus_symm]; exact hp2⟩⟩)
    · intro hsign
      refine ⟨hcard3, ?_⟩
      let p1 : Fin n × Fin n := if u < e1 then (u, e1) else (e1, u)
      let p2 : Fin n × Fin n := if u < e2 then (u, e2) else (e2, u)
      let p3 : Fin n × Fin n := if e1 < e2 then (e1, e2) else (e2, e1)
      have hp3_eq : p3 = (e1, e2) := ite_of_pos hlt
      have hne12 : p1 ≠ p2 := ordPair_ne_of_ne (by tauto)
      have hne13 : p1 ≠ p3 := ordPair_ne_of_ne (by tauto)
      have hne23 : p2 ≠ p3 := ordPair_ne_of_ne (by tauto)
      have hset : unorderedPairsIn {u, e1, e2} = {p1, p2, p3} := by
        ext p; rcases p with ⟨x, y⟩
        simp only [unorderedPairsIn, unorderedPairs, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hp_lt, hp1, hp2⟩
          rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl
          · exact absurd hp_lt (lt_irrefl _)
          · left; dsimp [p1]; rw [ite_of_pos hp_lt]
          · right; left; dsimp [p2]; rw [ite_of_pos hp_lt]
          · left; dsimp [p1]; rw [ite_of_neg (not_lt.mpr (le_of_lt hp_lt))]
          · exact absurd hp_lt (lt_irrefl _)
          · right; right; rw [hp3_eq]
          · right; left; dsimp [p2]; rw [ite_of_neg (not_lt.mpr (le_of_lt hp_lt))]
          · exact absurd (lt_trans hp_lt hlt) (lt_irrefl _)
          · exact absurd hp_lt (lt_irrefl _)
        · rintro (h | h | h)
          · have h1 : x = p1.1 := congrArg Prod.fst h
            have h2 : y = p1.2 := congrArg Prod.snd h
            rw [h1, h2]; dsimp [p1]; split_ifs with h' <;>
              [exact ⟨h', Or.inl rfl, Or.inr (Or.inl rfl)⟩;
               exact ⟨lt_of_le_of_ne (not_lt.mp h') hu1.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩]
          · have h1 : x = p2.1 := congrArg Prod.fst h
            have h2 : y = p2.2 := congrArg Prod.snd h
            rw [h1, h2]; dsimp [p2]; split_ifs with h' <;>
              [exact ⟨h', Or.inl rfl, Or.inr (Or.inr rfl)⟩;
               exact ⟨lt_of_le_of_ne (not_lt.mp h') hu2.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩]
          · have h1 : x = p3.1 := congrArg Prod.fst h
            have h2 : y = p3.2 := congrArg Prod.snd h
            rw [h1, h2, hp3_eq]; exact ⟨hlt, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      have hpe : clusterPlusEdges G {u, e1, e2} =
          ((unorderedPairsIn {u, e1, e2}).filter fun p => G.plus p.1 p.2 = true).card := by
        unfold clusterPlusEdges unorderedPairsIn; congr 1; ext p; simp [and_assoc]
      rw [hpe, hset, Finset.card_filter, Finset.sum_insert (by simp [hne12, hne13]),
        Finset.sum_insert (by simp [hne23]), Finset.sum_singleton, hp3_eq]
      have hg1 : G.plus p1.1 p1.2 = G.plus u e1 := by
        dsimp [p1]; split_ifs <;> [rfl; exact G.plus_symm _ _]
      have hg2 : G.plus p2.1 p2.2 = G.plus u e2 := by
        dsimp [p2]; split_ifs <;> [rfl; exact G.plus_symm _ _]
      rw [hg1, hg2]
      rcases hsign with ⟨h12, hu1', hu2'⟩ | ⟨h12, ⟨hu1', hu2'⟩ | ⟨hu1', hu2'⟩⟩ <;>
        simp [h12, hu1', hu2']
  constructor
  · intro hdis
    have hu1 : u ≠ e1 := by
      intro h; subst h
      rcases hdis with ⟨h12, _, h2C⟩ | ⟨h12, ⟨_, h2nC⟩ | ⟨h1nC, _⟩⟩
      · rcases (hmemC e2 he2S).mp h2C with rfl | hp
        · exact he12 rfl
        · rw [h12] at hp; cases hp
      · exact h2nC ((hmemC e2 he2S).mpr (Or.inr h12))
      · exact h1nC ((hmemC u he1S).mpr (Or.inl rfl))
    have hu2 : u ≠ e2 := by
      intro h; subst h
      rcases hdis with ⟨h12, h1C, _⟩ | ⟨h12, ⟨h1C, h2nC⟩ | ⟨h1nC, _⟩⟩
      · rcases (hmemC e1 he1S).mp h1C with rfl | hp
        · exact he12 rfl
        · rw [G.plus_symm, h12] at hp; cases hp
      · exact h2nC ((hmemC u he2S).mpr (Or.inl rfl))
      · exact h1nC ((hmemC e1 he1S).mpr (Or.inr (by rw [G.plus_symm]; exact h12)))
    refine ⟨hu1, hu2, (hbad_iff hu1 hu2).mpr ?_⟩
    have h1C_iff : e1 ∈ C ↔ G.plus u e1 = true := by rw [hmemC e1 he1S]; simp [hu1.symm]
    have h2C_iff : e2 ∈ C ↔ G.plus u e2 = true := by rw [hmemC e2 he2S]; simp [hu2.symm]
    rw [h1C_iff, h2C_iff] at hdis
    rcases hdis with ⟨h12, h1, h2⟩ | ⟨h12, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h12, h1, h2⟩
    · exact Or.inr ⟨h12, Or.inl ⟨h1, Bool.eq_false_iff.mpr h2⟩⟩
    · exact Or.inr ⟨h12, Or.inr ⟨Bool.eq_false_iff.mpr h1, h2⟩⟩
  · rintro ⟨hu1, hu2, hbad⟩
    have hsign := (hbad_iff hu1 hu2).mp hbad
    have h1C_iff : e1 ∈ C ↔ G.plus u e1 = true := by rw [hmemC e1 he1S]; simp [hu1.symm]
    have h2C_iff : e2 ∈ C ↔ G.plus u e2 = true := by rw [hmemC e2 he2S]; simp [hu2.symm]
    rw [h1C_iff, h2C_iff]
    rcases hsign with ⟨h12, h1, h2⟩ | ⟨h12, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h12, h1, h2⟩
    · exact Or.inr ⟨h12, Or.inl ⟨h1, by simp [h2]⟩⟩
    · exact Or.inr ⟨h12, Or.inr ⟨by simp [h1], h2⟩⟩

/-- Exact rational expected disagreement of uniform-pivot `KwikCluster` on active vertex subset `S`,
defined by well-founded recursion on `S.card`. -/
def kwikClusterExp {n : ℕ} (G : SignedCompleteGraph n) (S : Finset (Fin n)) : ℚ :=
  if h : S.Nonempty then
    (1 / (S.card : ℚ)) *
      ∑ u ∈ S.attach,
        ((kwikStepCost G S u.1 : ℚ) + kwikClusterExp G (S \ kwikBall G S u.1))
  else 0
termination_by S.card
decreasing_by exact kwikRem_card_lt G u.2

/-- Exact rational probability (same recursion on `S.card`) that all vertices of `T` remain active
until `w` is selected as pivot. -/
def kwikAlivePivotProb {n : ℕ} (G : SignedCompleteGraph n) (T : Finset (Fin n))
    (w : Fin n) (S : Finset (Fin n)) : ℚ :=
  if h : S.Nonempty then
    if T ⊆ S then
      (1 / (S.card : ℚ)) *
        ((if w ∈ S then 1 else 0) +
          ∑ u ∈ S.attach, kwikAlivePivotProb G T w (S \ kwikBall G S u.1))
    else 0
  else 0
termination_by S.card
decreasing_by exact kwikRem_card_lt G u.2

/-- Symmetry of `kwikAlivePivotProb G T w S` across all vertices `w ∈ T`. -/
theorem kwikAlivePivotProb_symm {n : ℕ} (G : SignedCompleteGraph n) (T : Finset (Fin n))
    {w₁ w₂ : Fin n} (hw₁ : w₁ ∈ T) (hw₂ : w₂ ∈ T) (S : Finset (Fin n)) :
    kwikAlivePivotProb G T w₁ S = kwikAlivePivotProb G T w₂ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hne : S.Nonempty
    · by_cases hTS : T ⊆ S
      · rw [kwikAlivePivotProb, kwikAlivePivotProb, dite_eq_left_of_eq_true (eq_true hne),
          dite_eq_left_of_eq_true (eq_true hne), ite_of_pos hTS, ite_of_pos hTS,
          ite_of_pos (hTS hw₁), ite_of_pos (hTS hw₂)]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun u _ =>
          ih (S \ kwikBall G S u.1).card (hn ▸ kwikRem_card_lt G u.2) _ rfl
      · rw [kwikAlivePivotProb, kwikAlivePivotProb, dite_eq_left_of_eq_true (eq_true hne),
          dite_eq_left_of_eq_true (eq_true hne), ite_of_neg hTS, ite_of_neg hTS]
    · rw [kwikAlivePivotProb, kwikAlivePivotProb, dite_eq_right_of_eq_false (eq_false hne),
        dite_eq_right_of_eq_false (eq_false hne)]

/-- `kwikAlivePivotProb` is nonnegative. -/
theorem kwikAlivePivotProb_nonneg {n : ℕ} (G : SignedCompleteGraph n) (T : Finset (Fin n))
    (w : Fin n) (S : Finset (Fin n)) :
    0 ≤ kwikAlivePivotProb G T w S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hne : S.Nonempty
    · by_cases hTS : T ⊆ S
      · rw [kwikAlivePivotProb, dite_eq_left_of_eq_true (eq_true hne), ite_of_pos hTS]
        refine mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> norm_num) ?_)
        exact Finset.sum_nonneg fun u _ => ih _ (hn ▸ kwikRem_card_lt G u.2) _ rfl
      · rw [kwikAlivePivotProb, dite_eq_left_of_eq_true (eq_true hne), ite_of_neg hTS]
    · rw [kwikAlivePivotProb, dite_eq_right_of_eq_false (eq_false hne)]

/-- Exact edge-event probability: probability that unordered pair `e` becomes a disagreement in
`KwikCluster` starting from `S`. -/
noncomputable def kwikEdgeMistakeProb {n : ℕ} (G : SignedCompleteGraph n) (e : Fin n × Fin n)
    (S : Finset (Fin n)) : ℚ :=
  if h : S.Nonempty then
    if e ∈ unorderedPairsIn S then
      (1 / (S.card : ℚ)) *
        ∑ u ∈ S.attach,
          ((if u.1 ≠ e.1 ∧ u.1 ≠ e.2 ∧ IsBadTriangle G {u.1, e.1, e.2} then (1 : ℚ) else 0) +
            kwikEdgeMistakeProb G e (S \ kwikBall G S u.1))
    else 0
  else 0
termination_by S.card
decreasing_by exact kwikRem_card_lt G u.2

/-- Every edge becomes a disagreement with probability at most `1`:
crucially, whenever `u` creates a mistake on `e` (`{u, e.1, e.2}` is a bad triangle), AT LEAST ONE
of `e.1, e.2` enters `kwikBall G S u`, so `e ∉ unorderedPairsIn (S \ kwikBall G S u)` and the
recursive probability is identically `0`! -/
theorem kwikEdgeMistakeProb_le_one {n : ℕ} (G : SignedCompleteGraph n) (e : Fin n × Fin n)
    (S : Finset (Fin n)) :
    kwikEdgeMistakeProb G e S ≤ 1 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rw [kwikEdgeMistakeProb]
    split_ifs with hne heS
    · have hSpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hterm : ∀ u ∈ S.attach,
          (if u.1 ≠ e.1 ∧ u.1 ≠ e.2 ∧ IsBadTriangle G {u.1, e.1, e.2} then (1 : ℚ) else 0) +
            kwikEdgeMistakeProb G e (S \ kwikBall G S u.1) ≤ 1 := by
        intro u _
        by_cases hbad : u.1 ≠ e.1 ∧ u.1 ≠ e.2 ∧ IsBadTriangle G {u.1, e.1, e.2}
        · rw [ite_of_pos hbad]
          -- At least one of `e.1, e.2` belongs to `kwikBall G S u.1`!
          have hdis := (kwikStep_disagree_iff_badTriangle G u.2 heS).mpr hbad
          have hnot_rem : ¬ (e ∈ unorderedPairsIn (S \ kwikBall G S u.1)) := by
            intro hmem
            have h1 : e.1 ∉ kwikBall G S u.1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).2.1).2
            have h2 : e.2 ∉ kwikBall G S u.1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).2.2).2
            rcases hdis with ⟨_, h1C, _⟩ | ⟨_, ⟨h1C, _⟩ | ⟨_, h2C⟩⟩
            · exact h1 h1C
            · exact h1 h1C
            · exact h2 h2C
          have hzero : kwikEdgeMistakeProb G e (S \ kwikBall G S u.1) = 0 := by
            rw [kwikEdgeMistakeProb]
            by_cases hne' : (S \ kwikBall G S u.1).Nonempty <;> simp [hne', hnot_rem]
          rw [hzero]; norm_num
        · rw [ite_of_neg hbad, zero_add]
          exact ih _ (hn ▸ kwikRem_card_lt G u.2) _ rfl
      calc (1 / (S.card : ℚ)) * ∑ u ∈ S.attach,
              ((if u.1 ≠ e.1 ∧ u.1 ≠ e.2 ∧ IsBadTriangle G {u.1, e.1, e.2} then (1 : ℚ) else 0) +
                kwikEdgeMistakeProb G e (S \ kwikBall G S u.1))
          ≤ (1 / (S.card : ℚ)) * ∑ _u ∈ S.attach, (1 : ℚ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = 1 := by simp [Finset.sum_const, hSpos.ne']
    · norm_num
    · norm_num

/-- **Exact Linearity of Expectation (`kwikClusterExp_eq_sum_edgeMistakeProb`):**
`kwikClusterExp G S = ∑ e ∈ unorderedPairsIn S, kwikEdgeMistakeProb G e S`. -/
theorem kwikClusterExp_eq_sum_edgeMistakeProb {n : ℕ} (G : SignedCompleteGraph n)
    (S : Finset (Fin n)) :
    kwikClusterExp G S = ∑ e ∈ unorderedPairsIn S, kwikEdgeMistakeProb G e S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rw [kwikClusterExp]
    split_ifs with hne
    · have hih : ∀ u ∈ S.attach,
          kwikClusterExp G (S \ kwikBall G S u.1) =
            ∑ e ∈ unorderedPairsIn S, kwikEdgeMistakeProb G e (S \ kwikBall G S u.1) := by
        intro u _
        rw [ih _ (hn ▸ kwikRem_card_lt G u.2) _ rfl]
        apply Finset.sum_subset (fun e he => by
          simp only [unorderedPairsIn, Finset.mem_filter] at he ⊢
          exact ⟨he.1, (Finset.mem_sdiff.mp he.2.1).1, (Finset.mem_sdiff.mp he.2.2).1⟩)
        intro e _ hnot
        rw [kwikEdgeMistakeProb]
        by_cases hne' : (S \ kwikBall G S u.1).Nonempty <;> simp [hne', hnot]
      have hstep : ∀ u ∈ S.attach,
          (kwikStepCost G S u.1 : ℚ) =
            ∑ e ∈ unorderedPairsIn S,
              if u.1 ≠ e.1 ∧ u.1 ≠ e.2 ∧ IsBadTriangle G {u.1, e.1, e.2} then (1 : ℚ) else 0 := by
        intro u _
        unfold kwikStepCost
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have hiff := kwikStep_disagree_iff_badTriangle G u.2 he
        by_cases hb : u.1 ≠ e.1 ∧ u.1 ≠ e.2 ∧ IsBadTriangle G {u.1, e.1, e.2}
        · rw [ite_of_pos (hiff.mpr hb), ite_of_pos hb]; rfl
        · rw [ite_of_neg (fun h => hb (hiff.mp h)), ite_of_neg hb]; rfl
      calc (1 / (S.card : ℚ)) * ∑ u ∈ S.attach,
              ((kwikStepCost G S u.1 : ℚ) + kwikClusterExp G (S \ kwikBall G S u.1))
          = (1 / (S.card : ℚ)) * ∑ u ∈ S.attach, ∑ e ∈ unorderedPairsIn S,
              ((if u.1 ≠ e.1 ∧ u.1 ≠ e.2 ∧ IsBadTriangle G {u.1, e.1, e.2} then (1 : ℚ) else 0) +
                kwikEdgeMistakeProb G e (S \ kwikBall G S u.1)) := by
            congr 1; refine Finset.sum_congr rfl fun u hu => ?_
            rw [hstep u hu, hih u hu, Finset.sum_add_distrib]
        _ = ∑ e ∈ unorderedPairsIn S, (1 / (S.card : ℚ)) * ∑ u ∈ S.attach,
              ((if u.1 ≠ e.1 ∧ u.1 ≠ e.2 ∧ IsBadTriangle G {u.1, e.1, e.2} then (1 : ℚ) else 0) +
                kwikEdgeMistakeProb G e (S \ kwikBall G S u.1)) := by
            rw [Finset.sum_comm, Finset.mul_sum]
        _ = ∑ e ∈ unorderedPairsIn S, kwikEdgeMistakeProb G e S := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [kwikEdgeMistakeProb, dite_eq_left_of_eq_true (eq_true hne), ite_of_pos he]
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      have : unorderedPairsIn (∅ : Finset (Fin n)) = ∅ := by ext e; simp [unorderedPairsIn]
      rw [this, Finset.sum_empty]

/-- Canonical dual weight `β(T)` of a bad triangle `T` in `KwikCluster`: the common probability
`kwikAlivePivotProb G T w S` for any `w ∈ T` (picking `T.min'` canonically when `T.Nonempty`). -/
noncomputable def kwikTriBeta {n : ℕ} (G : SignedCompleteGraph n)
    (S : Finset (Fin n)) (T : Finset (Fin n)) : ℚ :=
  if h : T.Nonempty then kwikAlivePivotProb G T (T.min' h) S else 0

/-- `kwikTriBeta G S T` equals `kwikAlivePivotProb G T w S` for EVERY vertex `w ∈ T`. -/
theorem kwikTriBeta_eq_of_mem {n : ℕ} (G : SignedCompleteGraph n) (S : Finset (Fin n))
    {T : Finset (Fin n)} {w : Fin n} (hw : w ∈ T) :
    kwikTriBeta G S T = kwikAlivePivotProb G T w S := by
  have hne : T.Nonempty := ⟨w, hw⟩
  rw [kwikTriBeta, dite_eq_left_of_eq_true (eq_true hne)]
  exact kwikAlivePivotProb_symm G T (Finset.min'_mem T hne) hw S

/-- **Exact Edge-to-Bad-Triangle Decomposition (`kwikEdgeMistakeProb_eq_sum_triBeta`):**
For every ordered pair `e ∈ unorderedPairs n` and active subset `S`,
`kwikEdgeMistakeProb G e S = ∑ T ∈ (badTrianglesIn G S).filter (fun T => e.1 ∈ T ∧ e.2 ∈ T), kwikTriBeta G S T`. -/
theorem kwikEdgeMistakeProb_eq_sum_triBeta {n : ℕ} (G : SignedCompleteGraph n)
    {e : Fin n × Fin n} (he_ord : e ∈ unorderedPairs n) (S : Finset (Fin n)) :
    kwikEdgeMistakeProb G e S =
      ∑ T ∈ (badTrianglesIn G S).filter (fun T => e.1 ∈ T ∧ e.2 ∈ T), kwikTriBeta G S T := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hne : S.Nonempty
    · by_cases heS : e ∈ unorderedPairsIn S
      · have he1S : e.1 ∈ S := (Finset.mem_filter.mp heS).2.1
        have he2S : e.2 ∈ S := (Finset.mem_filter.mp heS).2.2
        have he12 : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he_ord).2
        let W := S.filter fun w => w ≠ e.1 ∧ w ≠ e.2 ∧ IsBadTriangle G {w, e.1, e.2}
        let BT := (badTrianglesIn G S).filter fun T => e.1 ∈ T ∧ e.2 ∈ T
        have hbij_sum : ∀ (f : Finset (Fin n) → ℚ),
            ∑ T ∈ BT, f T = ∑ w ∈ W, f {w, e.1, e.2} := by
          intro f; symm
          refine Finset.sum_bij (fun w _ => {w, e.1, e.2}) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro w hw
            simp only [W, Finset.mem_filter] at hw
            simp only [BT, badTrianglesIn, Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨⟨?_, hw.2.2.2.1⟩, hw.2.2.2.2⟩, by simp, by simp⟩
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hw.1
            · exact (Finset.mem_filter.mp heS).2.1
            · exact (Finset.mem_filter.mp heS).2.2
          · intro w₁ hw₁ w₂ hw₂ hEq
            simp only [W, Finset.mem_filter] at hw₁ hw₂
            have hm : w₁ ∈ ({w₂, e.1, e.2} : Finset (Fin n)) := hEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · rfl
            · exact absurd rfl hw₁.2.1
            · exact absurd rfl hw₁.2.2.1
          · intro T hT
            simp only [BT, badTrianglesIn, Finset.mem_filter, Finset.mem_powersetCard] at hT
            have hcard3 : T.card = 3 := hT.1.1.2
            have he1T : e.1 ∈ T := hT.2.1
            have he2T : e.2 ∈ T := hT.2.2
            have her2 : ((T.erase e.1).erase e.2).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he12.symm, he2T⟩),
                Finset.card_erase_of_mem he1T, hcard3]
            rcases Finset.card_eq_one.mp her2 with ⟨w, hw_eq⟩
            have hw_mem : w ∈ (T.erase e.1).erase e.2 := hw_eq.symm ▸ Finset.mem_singleton_self w
            have hw2 : w ≠ e.2 := (Finset.mem_erase.mp hw_mem).1
            have hw1 : w ≠ e.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
            have hwT : w ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
            have hTeq : {w, e.1, e.2} = T := by
              ext z; by_cases hz1 : z = e.1
              · subst hz1; simp [he1T]
              · by_cases hz2 : z = e.2
                · subst hz2; simp [he2T]
                · have : z ∈ (T.erase e.1).erase e.2 ↔ z ∈ T := by simp [hz1, hz2]
                  rw [← this, hw_eq]; simp [hz1, hz2]
            refine ⟨w, ?_, hTeq⟩
            simp only [W, Finset.mem_filter]
            exact ⟨hT.1.1.1 hwT, hw1, hw2, hTeq.symm ▸ ⟨hcard3, hT.1.2⟩⟩
        rw [hbij_sum, kwikEdgeMistakeProb, dite_eq_left_of_eq_true (eq_true hne), ite_of_pos heS]
        have hstep_w : ∀ w ∈ W,
            kwikTriBeta G S {w, e.1, e.2} =
              (1 / (S.card : ℚ)) *
                (1 + ∑ u ∈ S.attach, kwikTriBeta G (S \ kwikBall G S u.1) {w, e.1, e.2}) := by
          intro w hw
          have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
          have hsubS : ({w, e.1, e.2} : Finset (Fin n)) ⊆ S := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hwS
            · exact (Finset.mem_filter.mp heS).2.1
            · exact (Finset.mem_filter.mp heS).2.2
          rw [kwikTriBeta_eq_of_mem G S (by simp : w ∈ ({w, e.1, e.2} : Finset (Fin n))),
            kwikAlivePivotProb, dite_eq_left_of_eq_true (eq_true hne), ite_of_pos hsubS, ite_of_pos hwS]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun u _ =>
            (kwikTriBeta_eq_of_mem G _ (by simp : w ∈ ({w, e.1, e.2} : Finset (Fin n)))).symm
        rw [Finset.sum_congr rfl hstep_w, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hsum1 : ∑ w ∈ W, (1 : ℚ) =
            ∑ u ∈ S.attach,
              if u.1 ≠ e.1 ∧ u.1 ≠ e.2 ∧ IsBadTriangle G {u.1, e.1, e.2} then (1 : ℚ) else 0 := by
          rw [Finset.sum_attach S (fun u =>
            if u ≠ e.1 ∧ u ≠ e.2 ∧ IsBadTriangle G {u, e.1, e.2} then (1 : ℚ) else 0)]
          rw [← Finset.sum_filter]
        have hrec : ∀ u ∈ S.attach,
            kwikEdgeMistakeProb G e (S \ kwikBall G S u.1) =
              ∑ w ∈ W, kwikTriBeta G (S \ kwikBall G S u.1) {w, e.1, e.2} := by
          intro u _
          let S' := S \ kwikBall G S u.1
          rw [ih S'.card (hn ▸ kwikRem_card_lt G u.2) S' rfl]
          have hsub : (badTrianglesIn G S').filter (fun T => e.1 ∈ T ∧ e.2 ∈ T) ⊆ BT := by
            intro T hT
            simp only [BT, badTrianglesIn, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
            exact ⟨⟨⟨hT.1.1.1.trans Finset.sdiff_subset, hT.1.1.2⟩, hT.1.2⟩, hT.2⟩
          rw [← hbij_sum (kwikTriBeta G S')]
          refine Finset.sum_subset hsub fun T hT hnot => ?_
          have hTne : T.Nonempty := ⟨e.1, (Finset.mem_filter.mp hT).2.1⟩
          rw [kwikTriBeta, dite_eq_left_of_eq_true (eq_true hTne), kwikAlivePivotProb]
          have hnot_sub : ¬ (T ⊆ S') := by
            intro hTS'; apply hnot
            simp only [BT, badTrianglesIn, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
            exact ⟨⟨⟨hTS', hT.1.1.2⟩, hT.1.2⟩, hT.2⟩
          by_cases hne' : S'.Nonempty <;> simp [hne', hnot_sub]
        rw [← hsum1]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu => hrec u hu
      · rw [kwikEdgeMistakeProb, dite_eq_left_of_eq_true (eq_true hne), ite_of_neg heS]
        symm; apply Finset.sum_eq_zero; intro T hT
        exfalso; apply heS
        simp only [badTrianglesIn, Finset.mem_filter, Finset.mem_powersetCard] at hT
        exact Finset.mem_filter.mpr ⟨he_ord, hT.1.1.1 hT.2.1, hT.1.1.1 hT.2.2⟩
    · rw [kwikEdgeMistakeProb, dite_eq_right_of_eq_false (eq_false hne)]
      have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      have hbad0 : badTrianglesIn G (∅ : Finset (Fin n)) = ∅ := by
        ext T; simp only [badTrianglesIn, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨⟨rfl, hc⟩, _⟩; simp at hc
      rw [hbad0]; simp

/-- **Exact `KwikCluster` Bad-Triangle Identity (`kwikClusterExp_eq_three_mul_packing`):**
`kwikClusterExp G S = 3 * ∑ T ∈ badTrianglesIn G S, kwikTriBeta G S T`. -/
theorem kwikClusterExp_eq_three_mul_packing {n : ℕ} (G : SignedCompleteGraph n)
    (S : Finset (Fin n)) :
    kwikClusterExp G S = 3 * ∑ T ∈ badTrianglesIn G S, kwikTriBeta G S T := by
  rw [kwikClusterExp_eq_sum_edgeMistakeProb]
  have hrew : ∑ e ∈ unorderedPairsIn S, kwikEdgeMistakeProb G e S =
      ∑ e ∈ unorderedPairsIn S, ∑ T ∈ badTrianglesIn G S,
        if e.1 ∈ T ∧ e.2 ∈ T then kwikTriBeta G S T else 0 := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [kwikEdgeMistakeProb_eq_sum_triBeta G (Finset.mem_filter.mp he).1 S, Finset.sum_filter]
  rw [hrew, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
  have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
  have hpairs3 : ((unorderedPairsIn S).filter fun e => e.1 ∈ T ∧ e.2 ∈ T).card = 3 := by
    have heq : (unorderedPairsIn S).filter (fun e => e.1 ∈ T ∧ e.2 ∈ T) = unorderedPairsIn T := by
      ext e; simp only [unorderedPairsIn, Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, _, _⟩, h1, h2⟩; exact ⟨he, h1, h2⟩
      · rintro ⟨he, h1, h2⟩; exact ⟨⟨he, hTS h1, hTS h2⟩, h1, h2⟩
    rw [heq]
    have h2 := two_mul_clusterPairs_eq G T
    have hsp : clusterPlusEdges G T + clusterMinusEdges G T = (unorderedPairsIn T).card := by
      unfold clusterPlusEdges clusterMinusEdges unorderedPairsIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
        cases G.plus e.1 e.2 <;> tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2.2] at h2; cases h2.2.2.2
    rw [hcard3] at h2; omega
  rw [← Finset.sum_filter, Finset.sum_const, hpairs3, nsmul_eq_mul]; ring

/-- **`ACN '08` LP-Free Uniform-Pivot `KwikCluster` `3`-Approximation Theorem
(`acn08_kwikCluster_three_approx`):**
For every complete `{+, -}` graph `G`:
1. Against every feasible pairwise triangle-inequality metric LP solution `x`:
   `(kwikClusterExp G Finset.univ : ℝ) ≤ 3 * pairwiseLPVal G x`;
2. Against the integral optimum:
   `kwikClusterExp G Finset.univ ≤ 3 * (optDisagree G : ℚ)`. -/
theorem acn08_kwikCluster_three_approx {n : ℕ} (G : SignedCompleteGraph n) :
    (∀ x : Fin n → Fin n → ℝ, PairwiseLPFeasible x →
      (kwikClusterExp G Finset.univ : ℝ) ≤ 3 * pairwiseLPVal G x) ∧
    kwikClusterExp G Finset.univ ≤ 3 * (optDisagree G : ℚ) := by
  have hlp : ∀ x : Fin n → Fin n → ℝ, PairwiseLPFeasible x →
      (kwikClusterExp G Finset.univ : ℝ) ≤ 3 * pairwiseLPVal G x := by
    intro x hx
    have hsum_cast : ∀ (s : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ),
        ((∑ T ∈ s, f T : ℚ) : ℝ) = ∑ T ∈ s, (f T : ℝ) := fun s f =>
      map_sum (Rat.castHom ℝ) f s
    rw [kwikClusterExp_eq_three_mul_packing]
    push_cast
    rw [hsum_cast]
    have hpack := badTriangle_dual_packing_lb G Finset.univ
      (fun T => (kwikTriBeta G Finset.univ T : ℝ))
      (fun T hT => by
        have hcard3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
        have hne : T.Nonempty := Finset.card_pos.mp (by omega)
        rw [kwikTriBeta, dite_eq_left_of_eq_true (eq_true hne)]
        exact_mod_cast kwikAlivePivotProb_nonneg G T _ _)
      (fun e he => by
        have hq : ∑ T ∈ (badTrianglesIn G Finset.univ).filter (fun T => e.1 ∈ T ∧ e.2 ∈ T),
            kwikTriBeta G Finset.univ T ≤ 1 := by
          rw [← kwikEdgeMistakeProb_eq_sum_triBeta G (Finset.mem_filter.mp he).1 Finset.univ]
          exact kwikEdgeMistakeProb_le_one G e Finset.univ
        have hqR : ((∑ T ∈ (badTrianglesIn G Finset.univ).filter (fun T => e.1 ∈ T ∧ e.2 ∈ T),
            kwikTriBeta G Finset.univ T : ℚ) : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hq
        rwa [hsum_cast] at hqR)
      hx
    unfold pairwiseLPVal; linarith
  refine ⟨hlp, ?_⟩
  obtain ⟨cOpt, hcOpt⟩ := exists_optDisagree G
  have hR := hlp (clusteringToLP cOpt) (clusteringToLP_feasible cOpt)
  rw [pairwiseLPVal_clusteringToLP, hcOpt] at hR
  exact_mod_cast hR

/-- **Deterministic Pivot Derandomization (`acn08_kwikCluster_exists_det_three_approx`):**
By finite averaging over the pivot choices at each step, every complete `{+, -}` graph admits a
deterministic clustering `c` achieving `(disagreeCount G c : ℚ) ≤ kwikClusterExp G Finset.univ ≤ 3 * optDisagree G`. -/
theorem acn08_kwikCluster_exists_det_three_approx {n : ℕ} (G : SignedCompleteGraph n) :
    ∃ c : Clustering n,
      (disagreeCount G c : ℚ) ≤ kwikClusterExp G Finset.univ ∧
      disagreeCount G c ≤ 3 * optDisagree G := by
  -- Prove stronger claim for every subset `S`: there is a clustering on `S` (using IDs inside `S`!)
  -- whose disagreements on `unorderedPairsIn S` are `≤ kwikClusterExp G S`!
  have hind : ∀ S : Finset (Fin n),
      ∃ c : Clustering n,
        (∀ v ∈ S, c v ∈ S) ∧
        (((unorderedPairsIn S).filter fun e => isDisagreeEdge G c e = true).card : ℚ) ≤
          kwikClusterExp G S := by
    intro S
    induction hn : S.card using Nat.strong_induction_on generalizing S with
    | _ k ih =>
      by_cases hne : S.Nonempty
      · -- Finite averaging picks a pivot `u ∈ S` with `stepCost + exp(S \ C_u) ≤ exp(S)`!
        have hex_u : ∃ u ∈ S,
            (kwikStepCost G S u : ℚ) + kwikClusterExp G (S \ kwikBall G S u) ≤
              kwikClusterExp G S := by
          by_contra hall
          have hgt : ∀ u ∈ S.attach,
              kwikClusterExp G S <
                (kwikStepCost G S u.1 : ℚ) + kwikClusterExp G (S \ kwikBall G S u.1) := by
            intro u _; exact lt_of_not_ge fun hle => hall ⟨u.1, u.2, hle⟩
          have hlt := Finset.sum_lt_sum_of_nonempty (Finset.attach_nonempty_iff.mpr hne) hgt
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at hlt
          rw [kwikClusterExp, dite_eq_left_of_eq_true (eq_true hne)] at hlt
          have hSpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
          have : (S.card : ℚ) * ((1 / (S.card : ℚ)) *
              ∑ u ∈ S.attach, ((kwikStepCost G S u.1 : ℚ) +
                kwikClusterExp G (S \ kwikBall G S u.1))) =
              ∑ u ∈ S.attach, ((kwikStepCost G S u.1 : ℚ) +
                kwikClusterExp G (S \ kwikBall G S u.1)) := by
            field_simp [hSpos.ne']
          linarith
        obtain ⟨u, huS, hu_le⟩ := hex_u
        let C := kwikBall G S u
        let S' := S \ C
        obtain ⟨c', hc'_in, hc'_cost⟩ := ih S'.card (hn ▸ kwikRem_card_lt G huS) S' rfl
        let c : Clustering n := fun v => if v ∈ C then u else c' v
        have hc_in : ∀ v ∈ S, c v ∈ S := by
          intro v hv; dsimp only [c]
          split_ifs with hvC
          · exact huS
          · exact Finset.sdiff_subset (hc'_in v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩))
        -- Split disagreements on `unorderedPairsIn S` into those decided by `C` + those inside `S'`!
        have hdis_split :
            ((unorderedPairsIn S).filter fun e => isDisagreeEdge G c e = true).card =
              kwikStepCost G S u +
                ((unorderedPairsIn S').filter fun e => isDisagreeEdge G c' e = true).card := by
          unfold kwikStepCost
          have hdisj : Disjoint
              ((unorderedPairsIn S).filter fun e =>
                (G.plus e.1 e.2 = false ∧ e.1 ∈ C ∧ e.2 ∈ C) ∨
                (G.plus e.1 e.2 = true ∧ ((e.1 ∈ C ∧ e.2 ∉ C) ∨ (e.1 ∉ C ∧ e.2 ∈ C))))
              ((unorderedPairsIn S').filter fun e => isDisagreeEdge G c' e = true) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            simp only [Finset.mem_filter, unorderedPairsIn, S', Finset.mem_sdiff] at h1 h2
            rcases h1.2 with ⟨_, a, _⟩ | ⟨_, ⟨a, _⟩ | ⟨_, b⟩⟩
            · exact h2.1.2.1.2 a
            · exact h2.1.2.1.2 a
            · exact h2.1.2.2.2 b
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext e
          simp only [Finset.mem_union, Finset.mem_filter, unorderedPairsIn, S', Finset.mem_sdiff]
          have hne_cross : ∀ {a b : Fin n}, a ∈ C → b ∈ S → b ∉ C → c a ≠ c b := by
            intro a b ha hb hnb
            dsimp only [c]; rw [ite_of_pos ha, ite_of_neg hnb]
            intro heq
            have hc'b : c' b ∈ S \ C := hc'_in b (Finset.mem_sdiff.mpr ⟨hb, hnb⟩)
            rw [← heq] at hc'b
            exact (Finset.mem_sdiff.mp hc'b).2 (Finset.mem_insert_self u _)
          by_cases heU : e ∈ unorderedPairs n <;> by_cases h1S : e.1 ∈ S <;> by_cases h2S : e.2 ∈ S
          · simp only [heU, h1S, h2S, true_and, and_true]
            by_cases h1C : e.1 ∈ C <;> by_cases h2C : e.2 ∈ C
            · have hcc : c e.1 = c e.2 := by simp [c, h1C, h2C]
              unfold isDisagreeEdge; cases G.plus e.1 e.2 <;> simp [h1C, h2C, hcc]
            · have hcc : c e.1 ≠ c e.2 := hne_cross h1C h2S h2C
              unfold isDisagreeEdge; cases G.plus e.1 e.2 <;> simp [h1C, h2C, hcc]
            · have hcc : c e.1 ≠ c e.2 := Ne.symm (hne_cross h2C h1S h1C)
              unfold isDisagreeEdge; cases G.plus e.1 e.2 <;> simp [h1C, h2C, hcc]
            · have hc1 : c e.1 = c' e.1 := by simp [c, h1C]
              have hc2 : c e.2 = c' e.2 := by simp [c, h2C]
              simp [h1C, h2C, isDisagreeEdge, hc1, hc2]
          all_goals simp [heU, h1S, h2S]
        refine ⟨c, hc_in, ?_⟩
        rw [hdis_split, Nat.cast_add]
        linarith
      · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hempty
        refine ⟨id, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
        have : unorderedPairsIn (∅ : Finset (Fin n)) = ∅ := by ext e; simp [unorderedPairsIn]
        rw [this, kwikClusterExp, dite_eq_right_of_eq_false (eq_false (by simp))]; simp
  obtain ⟨c, _, hc⟩ := hind Finset.univ
  have huniv : unorderedPairsIn (Finset.univ : Finset (Fin n)) = unorderedPairs n := by
    ext e; simp [unorderedPairsIn]
  rw [huniv] at hc
  change (disagreeCount G c : ℚ) ≤ kwikClusterExp G Finset.univ at hc
  have h3 := (acn08_kwikCluster_three_approx G).2
  have hnat : disagreeCount G c ≤ 3 * optDisagree G := by exact_mod_cast le_trans hc h3
  exact ⟨c, hc, hnat⟩

/-- **`ACN '08` Exact Tightness Family `K_n \ {e_{01}}` (`acnTightGraph n`):**
complete graph on `Fin n` where every edge is `+` except `{0, 1}`, which is `-`. -/
def acnTightGraph (n : ℕ) : SignedCompleteGraph n where
  plus u v := decide (u ≠ v) && !(decide (u.val = 0 ∧ v.val = 1) || decide (u.val = 1 ∧ v.val = 0))
  plus_symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      by_cases hu0 : u.val = 0 <;> by_cases hu1 : u.val = 1 <;>
        by_cases hv0 : v.val = 0 <;> by_cases hv1 : v.val = 1 <;>
        simp [hu0, hu1, hv0, hv1]
  plus_irrefl u := by simp

/-- On `acnTightGraph n` (`n ≥ 3`), `optDisagree = 1`. -/
theorem acnTightGraph_optDisagree {n : ℕ} (hn : 3 ≤ n) :
    optDisagree (acnTightGraph n) = 1 := by
  have hn0 : 0 < n := by omega
  have hgrand : disagreeCount (acnTightGraph n) (fun _ => ⟨0, hn0⟩) = 1 := by
    unfold disagreeCount
    have hsing : ((unorderedPairs n).filter fun e =>
        isDisagreeEdge (acnTightGraph n) (fun _ => ⟨0, hn0⟩) e = true) =
        {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, unorderedPairs, Finset.mem_univ,
        true_and, isDisagreeEdge, acnTightGraph]
      constructor
      · rintro ⟨hlt, hdis⟩
        have hne : e.1 ≠ e.2 := ne_of_lt hlt
        simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and, not_true_eq_false,
          decide_false, Bool.and_false, Bool.false_or, Bool.not_not, Bool.and_true,
          Bool.or_eq_true, decide_eq_true_eq] at hdis
        rcases hdis with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · have : e.1.val < e.2.val := hlt; omega
      · rintro rfl; simp [show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp]
    rw [hsing, Finset.card_singleton]
  have hlb : 1 ≤ optDisagree (acnTightGraph n) := by
    obtain ⟨c, hc⟩ := exists_optDisagree (acnTightGraph n)
    rw [← hc]
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    by_cases h01 : c v0 = c v1
    · exact Finset.card_pos.mpr ⟨(v0, v1), by simp [unorderedPairs, isDisagreeEdge, acnTightGraph, v0, v1, h01]⟩
    · by_cases h02 : c v0 = c v2
      · have h12 : c v1 ≠ c v2 := fun h => h01 (h02.trans h.symm)
        exact Finset.card_pos.mpr ⟨(v1, v2), by simp [unorderedPairs, isDisagreeEdge, acnTightGraph, v1, v2, h12]⟩
      · exact Finset.card_pos.mpr ⟨(v0, v2), by simp [unorderedPairs, isDisagreeEdge, acnTightGraph, v0, v2, h02]⟩
  exact le_antisymm (hgrand ▸ optDisagree_le _ _) hlb

/-- **`ACN '08` Exact `3 - 6 / n` Tightness Formula (`acnTightGraph_kwikClusterExp`):**
On `K_n \ {e_{01}}` (`n ≥ 3`), uniform-pivot `KwikCluster` incurs exact expected cost
`kwikClusterExp (acnTightGraph n) Finset.univ = 3 - 6 / n`, matching `optDisagree = 1` with ratio
`3 - 6 / n → 3`! -/
theorem acnTightGraph_kwikClusterExp {n : ℕ} (hn : 3 ≤ n) :
    kwikClusterExp (acnTightGraph n) Finset.univ = 3 - 6 / (n : ℚ) := by
  have hn0 : 0 < n := by omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  have hnpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn0
  rw [kwikClusterExp, dite_eq_left_of_eq_true (eq_true hne), Finset.card_univ, Fintype.card_fin]
  -- Evaluate `kwikBall`, remainder, and `kwikStepCost` for every pivot `u : Fin n`!
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have hrem_zero : ∀ S : Finset (Fin n), S.card ≤ 1 → kwikClusterExp (acnTightGraph n) S = 0 := by
    intro S hS1
    by_cases hS : S.Nonempty
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS1 (Finset.card_pos.mpr hS))
      rw [kwikClusterExp, dite_eq_left_of_eq_true (eq_true ⟨a, Finset.mem_singleton_self a⟩)]
      have hsc : kwikStepCost (acnTightGraph n) {a} a = 0 := by
        unfold kwikStepCost; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he; exfalso
        have h1 : e.1 = a := Finset.mem_singleton.mp (Finset.mem_filter.mp he).2.1
        have h2 : e.2 = a := Finset.mem_singleton.mp (Finset.mem_filter.mp he).2.2
        have hlt : e.1 < e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        rw [h1, h2] at hlt; exact lt_irrefl _ hlt
      have hempty : ({a} : Finset (Fin n)) \ kwikBall (acnTightGraph n) {a} a = ∅ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton, kwikBall, Finset.mem_insert,
          Finset.notMem_empty, iff_false, not_and, not_not]
        rintro rfl; exact Or.inl rfl
      have hexp0 : kwikClusterExp (acnTightGraph n) ∅ = 0 := by rw [kwikClusterExp]; simp
      rw [Finset.sum_attach ({a} : Finset (Fin n)) (fun u =>
        (kwikStepCost (acnTightGraph n) {a} u : ℚ) +
          kwikClusterExp (acnTightGraph n) ({a} \ kwikBall (acnTightGraph n) {a} u)),
        Finset.sum_singleton, hsc, hempty, hexp0]
      simp
    · rw [kwikClusterExp, dite_eq_right_of_eq_false (eq_false hS)]
  have hterm : ∀ u : Fin n,
      (kwikStepCost (acnTightGraph n) Finset.univ u : ℚ) +
        kwikClusterExp (acnTightGraph n) (Finset.univ \ kwikBall (acnTightGraph n) Finset.univ u) =
        if u = v0 ∨ u = v1 then ((n : ℚ) - 2) else 1 := by
    intro u
    by_cases hu0 : u = v0
    · subst hu0
      have hball : kwikBall (acnTightGraph n) Finset.univ v0 = Finset.univ.erase v1 := by
        ext x; simp only [kwikBall, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, acnTightGraph, v0, v1]
        by_cases hx0 : x.val = 0
        · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0; rw [hx]; simp
        · by_cases hx1 : x.val = 1
          · have hx : x = ⟨1, by omega⟩ := Fin.ext hx1; rw [hx]; simp
          · have hne0 : (⟨0, by omega⟩ : Fin n) ≠ x := fun h => hx0 (congrArg Fin.val h).symm
            have hne1 : x ≠ ⟨1, by omega⟩ := fun h => hx1 (congrArg Fin.val h)
            simp [hne0, hne1, hx1]
      have hrem : Finset.univ \ kwikBall (acnTightGraph n) Finset.univ v0 = {v1} := by
        rw [hball]; ext x; simp
      rw [hrem, hrem_zero {v1} (by simp), add_zero, ite_of_pos (Or.inl rfl)]
      have hcost : kwikStepCost (acnTightGraph n) Finset.univ v0 = n - 2 := by
        unfold kwikStepCost; dsimp only; rw [hball]
        have hset : ((unorderedPairsIn Finset.univ).filter fun e =>
            ((acnTightGraph n).plus e.1 e.2 = false ∧
                e.1 ∈ Finset.univ.erase v1 ∧ e.2 ∈ Finset.univ.erase v1) ∨
            ((acnTightGraph n).plus e.1 e.2 = true ∧
                ((e.1 ∈ Finset.univ.erase v1 ∧ e.2 ∉ Finset.univ.erase v1) ∨
                 (e.1 ∉ Finset.univ.erase v1 ∧ e.2 ∈ Finset.univ.erase v1)))) =
            (Finset.univ.filter fun x : Fin n => 2 ≤ x.val).image (fun x => (v1, x)) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_true,
            unorderedPairsIn, unorderedPairs, Finset.mem_erase, acnTightGraph, v1]
          constructor
          · rintro ⟨hlt, hdis⟩
            have hne' : e.1 ≠ e.2 := ne_of_lt hlt
            have hltv : e.1.val < e.2.val := hlt
            rcases hdis with ⟨hpl, h1, h2⟩ | ⟨hpl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · simp only [hne', ne_eq, not_false_eq_true, decide_true, Bool.true_and,
                Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hpl
              rcases hpl with ⟨_, h⟩ | ⟨h, _⟩
              · exact absurd (Fin.ext h) h2
              · exact absurd (Fin.ext h) h1
            · exfalso
              have h2eq : e.2 = ⟨1, by omega⟩ := not_not.mp h2
              have : e.1.val = 0 := by rw [h2eq] at hltv; dsimp at hltv; omega
              simp [this, h2eq] at hpl
            · have h1eq : e.1 = ⟨1, by omega⟩ := not_not.mp h1
              refine ⟨e.2, by rw [h1eq] at hltv; dsimp at hltv; omega, Prod.ext h1eq.symm rfl⟩
          · rintro ⟨x, hx2, rfl⟩
            have hlt : (⟨1, by omega⟩ : Fin n) < x := by change 1 < x.val; omega
            have hne' : (⟨1, by omega⟩ : Fin n) ≠ x := ne_of_lt hlt
            have hx0 : x.val ≠ 0 := by omega
            refine ⟨hlt, Or.inr ⟨by simp [hne', hx0], Or.inr ⟨by simp, by simp [hne'.symm]⟩⟩⟩
        rw [hset, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        have hcomp : (Finset.univ.filter fun x : Fin n => 2 ≤ x.val).card +
            ({v0, v1} : Finset (Fin n)).card = n := by
          have hun : (Finset.univ.filter fun x : Fin n => 2 ≤ x.val) ∪ {v0, v1} = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, v0, v1, iff_true]
            by_cases h2 : 2 ≤ x.val
            · exact Or.inl h2
            · right; by_cases h0 : x.val = 0
              · left; exact Fin.ext h0
              · right; exact Fin.ext (by change x.val = 1; omega)
          have hdisj : Disjoint (Finset.univ.filter fun x : Fin n => 2 ≤ x.val) {v0, v1} := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, v0, v1] at hx1 hx2
            rcases hx2 with rfl | rfl <;> simp at hx1
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        have hp2 : ({v0, v1} : Finset (Fin n)).card = 2 :=
          Finset.card_pair (by intro h; have := congrArg Fin.val h; simp [v0, v1] at this)
        omega
      rw [hcost, Nat.cast_sub (by omega : 2 ≤ n)]; simp
    · by_cases hu1 : u = v1
      · subst hu1
        have hball : kwikBall (acnTightGraph n) Finset.univ v1 = Finset.univ.erase v0 := by
          ext x; simp only [kwikBall, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_erase, acnTightGraph, v0, v1]
          by_cases hx1 : x.val = 1
          · have hx : x = ⟨1, by omega⟩ := Fin.ext hx1; rw [hx]; simp
          · by_cases hx0 : x.val = 0
            · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0; rw [hx]; simp
            · have hne1 : (⟨1, by omega⟩ : Fin n) ≠ x := fun h => hx1 (congrArg Fin.val h).symm
              have hne0 : x ≠ ⟨0, by omega⟩ := fun h => hx0 (congrArg Fin.val h)
              simp [hne1, hne0, hx0]
        have hrem : Finset.univ \ kwikBall (acnTightGraph n) Finset.univ v1 = {v0} := by
          rw [hball]; ext x; simp
        rw [hrem, hrem_zero {v0} (by simp), add_zero, ite_of_pos (Or.inr rfl)]
        have hcost : kwikStepCost (acnTightGraph n) Finset.univ v1 = n - 2 := by
          unfold kwikStepCost; dsimp only; rw [hball]
          have hset : ((unorderedPairsIn Finset.univ).filter fun e =>
              ((acnTightGraph n).plus e.1 e.2 = false ∧
                  e.1 ∈ Finset.univ.erase v0 ∧ e.2 ∈ Finset.univ.erase v0) ∨
              ((acnTightGraph n).plus e.1 e.2 = true ∧
                  ((e.1 ∈ Finset.univ.erase v0 ∧ e.2 ∉ Finset.univ.erase v0) ∨
                   (e.1 ∉ Finset.univ.erase v0 ∧ e.2 ∈ Finset.univ.erase v0)))) =
              (Finset.univ.filter fun x : Fin n => 2 ≤ x.val).image (fun x => (v0, x)) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_true,
              unorderedPairsIn, unorderedPairs, Finset.mem_erase, acnTightGraph, v0]
            constructor
            · rintro ⟨hlt, hdis⟩
              have hne' : e.1 ≠ e.2 := ne_of_lt hlt
              have hltv : e.1.val < e.2.val := hlt
              rcases hdis with ⟨hpl, h1, h2⟩ | ⟨hpl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · simp only [hne', ne_eq, not_false_eq_true, decide_true, Bool.true_and,
                  Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hpl
                rcases hpl with ⟨h, _⟩ | ⟨_, h⟩
                · exact absurd (Fin.ext h) h1
                · exact absurd (Fin.ext h) h2
              · exfalso; have h2eq : e.2 = ⟨0, by omega⟩ := not_not.mp h2
                rw [h2eq] at hltv; simp at hltv
              · have h1eq : e.1 = ⟨0, by omega⟩ := not_not.mp h1
                have h2ne1 : e.2.val ≠ 1 := by
                  intro h21; simp [h1eq, h21] at hpl
                refine ⟨e.2, by rw [h1eq] at hltv; dsimp at hltv; omega, Prod.ext h1eq.symm rfl⟩
            · rintro ⟨x, hx2, rfl⟩
              have hlt : (⟨0, by omega⟩ : Fin n) < x := by change 0 < x.val; omega
              have hne' : (⟨0, by omega⟩ : Fin n) ≠ x := ne_of_lt hlt
              have hx1 : x.val ≠ 1 := by omega
              refine ⟨hlt, Or.inr ⟨by simp [hne', hx1], Or.inr ⟨by simp, by simp [hne'.symm]⟩⟩⟩
          rw [hset, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
          have hcomp : (Finset.univ.filter fun x : Fin n => 2 ≤ x.val).card +
              ({v0, v1} : Finset (Fin n)).card = n := by
            have hun : (Finset.univ.filter fun x : Fin n => 2 ≤ x.val) ∪ {v0, v1} = Finset.univ := by
              ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, v0, v1, iff_true]
              by_cases h2 : 2 ≤ x.val
              · exact Or.inl h2
              · right; by_cases h0 : x.val = 0
                · left; exact Fin.ext h0
                · right; exact Fin.ext (by change x.val = 1; omega)
            have hdisj : Disjoint (Finset.univ.filter fun x : Fin n => 2 ≤ x.val) {v0, v1} := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, v0, v1] at hx1 hx2
              rcases hx2 with rfl | rfl <;> simp at hx1
            rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
          have hp2 : ({v0, v1} : Finset (Fin n)).card = 2 :=
            Finset.card_pair (by intro h; have := congrArg Fin.val h; simp [v0, v1] at this)
          omega
        rw [hcost, Nat.cast_sub (by omega : 2 ≤ n)]; simp
      · -- Pivot `u ∉ {v0, v1}`: `u` takes ALL of `Finset.univ`, paying `1` (the `-`-edge `{v0, v1}`)!
        have hu0v : u.val ≠ 0 := fun h => hu0 (Fin.ext h)
        have hu1v : u.val ≠ 1 := fun h => hu1 (Fin.ext h)
        have hball : kwikBall (acnTightGraph n) Finset.univ u = Finset.univ := by
          ext x; simp only [kwikBall, Finset.mem_insert, Finset.mem_univ, iff_true, acnTightGraph]
          by_cases hux : x = u
          · exact Or.inl hux
          · right; simp [Ne.symm hux, hu0v, hu1v]
        have hrem : Finset.univ \ kwikBall (acnTightGraph n) Finset.univ u = ∅ := by
          rw [hball]; simp
        rw [hrem, hrem_zero ∅ (by simp), add_zero, ite_of_neg (by tauto)]
        have hcost : kwikStepCost (acnTightGraph n) Finset.univ u = 1 := by
          unfold kwikStepCost; dsimp only; rw [hball]
          have hset : ((unorderedPairsIn Finset.univ).filter fun e =>
              ((acnTightGraph n).plus e.1 e.2 = false ∧ e.1 ∈ Finset.univ ∧ e.2 ∈ Finset.univ) ∨
              ((acnTightGraph n).plus e.1 e.2 = true ∧
                  ((e.1 ∈ Finset.univ ∧ e.2 ∉ Finset.univ) ∨
                   (e.1 ∉ Finset.univ ∧ e.2 ∈ Finset.univ)))) = {(v0, v1)} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_singleton, unorderedPairsIn,
              unorderedPairs, Finset.mem_univ, true_and, and_true, not_true_eq_false, and_false,
              or_false, acnTightGraph, v0, v1]
            constructor
            · rintro ⟨hlt, hpl⟩
              have hne' : e.1 ≠ e.2 := ne_of_lt hlt
              simp only [hne', ne_eq, not_false_eq_true, decide_true, Bool.true_and,
                Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hpl
              rcases hpl with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Prod.ext (Fin.ext h1) (Fin.ext h2)
              · have : e.1.val < e.2.val := hlt; omega
            · rintro rfl; simp [show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp]
          rw [hset, Finset.card_singleton]
        simp [hcost]
  rw [Finset.sum_attach (Finset.univ : Finset (Fin n)) (fun u =>
    (kwikStepCost (acnTightGraph n) Finset.univ u : ℚ) +
      kwikClusterExp (acnTightGraph n) (Finset.univ \ kwikBall (acnTightGraph n) Finset.univ u))]
  simp_rw [hterm]
  have hsum_val :
      ∑ u : Fin n, (if u = v0 ∨ u = v1 then ((n : ℚ) - 2) else 1) = 3 * ((n : ℚ) - 2) := by
    have hsplit : ∑ u : Fin n, (if u = v0 ∨ u = v1 then ((n : ℚ) - 2) else 1) =
        ∑ u ∈ ({v0, v1} : Finset (Fin n)), ((n : ℚ) - 2) +
        ∑ u ∈ (Finset.univ \ {v0, v1} : Finset (Fin n)), (1 : ℚ) := by
      have h1 : ∀ u ∈ ({v0, v1} : Finset (Fin n)),
          (if u = v0 ∨ u = v1 then ((n : ℚ) - 2) else 1) = (n : ℚ) - 2 := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rw [ite_of_pos hu]
      have h2 : ∀ u ∈ (Finset.univ \ {v0, v1} : Finset (Fin n)),
          (if u = v0 ∨ u = v1 then ((n : ℚ) - 2) else 1) = 1 := fun u hu => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hu; rw [ite_of_neg hu]
      rw [← Finset.sum_congr rfl h1, ← Finset.sum_congr rfl h2,
        ← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext u; by_cases hu : u ∈ ({v0, v1} : Finset (Fin n)) <;> simp
    rw [hsplit]
    have hp2 : ({v0, v1} : Finset (Fin n)).card = 2 :=
      Finset.card_pair (by intro h; have := congrArg Fin.val h; simp [v0, v1] at this)
    have hrem_c : (Finset.univ \ {v0, v1} : Finset (Fin n)).card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hp2]
    rw [Finset.sum_const, hp2, Finset.sum_const, hrem_c, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast; ring
  rw [hsum_val]
  field_simp [hnpos.ne']
  ring

/-- Certified rational witness for `ACN '08` `KwikCluster` tightness at `n = 60`:
`kwikClusterExp (acnTightGraph 60) Finset.univ = 3 - 6 / 60 = 29 / 10`. -/
theorem witness_acn08_tightness_n60 :
    kwikClusterExp (acnTightGraph 60) Finset.univ = 29 / 10 ∧
    optDisagree (acnTightGraph 60) = 1 := by
  refine ⟨?_, acnTightGraph_optDisagree (by decide)⟩
  rw [acnTightGraph_kwikClusterExp (by decide)]
  norm_num

/-! ## Section 3: Product-Measure LP-Pivot Framework & `ACN '08` `2.5`-Approximation -/

/-- Product-measure probability of choosing subset `A ⊆ T` when each element `v ∈ T` is included
independently with probability `1 - p v` (and excluded with probability `p v`). -/
def prodProb {α : Type*} [DecidableEq α] (T : Finset α) (p : α → ℝ) (A : Finset α) : ℝ :=
  (∏ v ∈ A, (1 - p v)) * (∏ v ∈ T \ A, p v)

/-- Normalization of the product distribution over `T.powerset`: `∑ A ∈ T.powerset, prodProb T p A = 1`. -/
theorem sum_prodProb_eq_one {α : Type*} [DecidableEq α] (T : Finset α) (p : α → ℝ) :
    ∑ A ∈ T.powerset, prodProb T p A = 1 := by
  induction T using Finset.induction_on with
  | empty => simp [prodProb]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ s.powerset, prodProb (insert a s) p A = p a * ∑ A ∈ s.powerset, prodProb s p A := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA => ?_
        have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
        have hsdiff : insert a s \ A = insert a (s \ A) := Finset.insert_sdiff_of_notMem s haA
        have haSA : a ∉ s \ A := fun h => ha (Finset.mem_sdiff.mp h).1
        unfold prodProb; rw [hsdiff, Finset.prod_insert haSA]; ring
      have h2 : ∑ A ∈ s.powerset.image (insert a), prodProb (insert a s) p A =
          (1 - p a) * ∑ A ∈ s.powerset, prodProb s p A := by
        rw [Finset.sum_image (fun A hA B hB hEq => by
          have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          rw [← Finset.erase_insert haA, ← Finset.erase_insert haB, hEq]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
        have hsdiff : insert a s \ insert a A = s \ A := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hxa : x = a
          · subst hxa; simp [ha]
          · simp [hxa]
        unfold prodProb; rw [Finset.prod_insert haA, hsdiff]; ring
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]; intro A h1 h2
      rcases Finset.mem_image.mp h2 with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a B))

/-- Single-element marginal of `prodProb`: for `v ∈ T`, `Pr[v ∈ A] = 1 - p v`. -/
theorem sum_prodProb_mem {α : Type*} [DecidableEq α] {T : Finset α} {v : α} (hv : v ∈ T)
    (p : α → ℝ) :
    ∑ A ∈ T.powerset, (if v ∈ A then prodProb T p A else 0) = 1 - p v := by
  let s := T.erase v
  have hvs : v ∉ s := Finset.notMem_erase v T
  have hT : insert v s = T := Finset.insert_erase hv
  rw [← hT, Finset.powerset_insert, Finset.sum_union]
  · have h1 : ∑ A ∈ s.powerset, (if v ∈ A then prodProb (insert v s) p A else 0) = 0 := by
      apply Finset.sum_eq_zero; intro A hA
      have hvA : v ∉ A := fun h => hvs (Finset.mem_powerset.mp hA h)
      simp [hvA]
    have h2 : ∑ A ∈ s.powerset.image (insert v),
        (if v ∈ A then prodProb (insert v s) p A else 0) =
        (1 - p v) * ∑ A ∈ s.powerset, prodProb s p A := by
      rw [Finset.sum_image (fun A hA B hB hEq => by
        have hvA : v ∉ A := fun h => hvs (Finset.mem_powerset.mp hA h)
        have hvB : v ∉ B := fun h => hvs (Finset.mem_powerset.mp hB h)
        rw [← Finset.erase_insert hvA, ← Finset.erase_insert hvB, hEq]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hvA : v ∉ A := fun h => hvs (Finset.mem_powerset.mp hA h)
      have hsdiff : insert v s \ insert v A = s \ A := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hxv : x = v
        · subst hxv; simp [hvs]
        · simp [hxv]
      rw [ite_of_pos (Finset.mem_insert_self v A)]
      unfold prodProb; rw [Finset.prod_insert hvA, hsdiff]; ring
    rw [h1, h2, sum_prodProb_eq_one]; ring
  · rw [Finset.disjoint_left]; intro A h1 h2
    rcases Finset.mem_image.mp h2 with ⟨B, _, rfl⟩
    exact hvs (Finset.mem_powerset.mp h1 (Finset.mem_insert_self v B))

/-- Single-element exclusion marginal: for `v ∈ T`, `Pr[v ∉ A] = p v`. -/
theorem sum_prodProb_notMem {α : Type*} [DecidableEq α] {T : Finset α} {v : α} (hv : v ∈ T)
    (p : α → ℝ) :
    ∑ A ∈ T.powerset, (if v ∉ A then prodProb T p A else 0) = p v := by
  have h1 := sum_prodProb_mem hv p
  have htot := sum_prodProb_eq_one T p
  have hsplit : ∑ A ∈ T.powerset, (if v ∈ A then prodProb T p A else 0) +
      ∑ A ∈ T.powerset, (if v ∉ A then prodProb T p A else 0) =
      ∑ A ∈ T.powerset, prodProb T p A := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => by by_cases h : v ∈ A <;> simp [h]
  linarith

/-- Pairwise joint marginal of `prodProb`: for distinct `v, w ∈ T` (`v ≠ w`),
`Pr[v ∈ A ∧ w ∈ A] = (1 - p v) * (1 - p w)`. -/
theorem sum_prodProb_mem_pair {α : Type*} [DecidableEq α] {T : Finset α} {v w : α}
    (hv : v ∈ T) (hw : w ∈ T) (hvw : v ≠ w) (p : α → ℝ) :
    ∑ A ∈ T.powerset, (if v ∈ A ∧ w ∈ A then prodProb T p A else 0) = (1 - p v) * (1 - p w) := by
  let s := T.erase v
  have hvs : v ∉ s := Finset.notMem_erase v T
  have hws : w ∈ s := Finset.mem_erase.mpr ⟨hvw.symm, hw⟩
  have hT : insert v s = T := Finset.insert_erase hv
  rw [← hT, Finset.powerset_insert, Finset.sum_union]
  · have h1 : ∑ A ∈ s.powerset, (if v ∈ A ∧ w ∈ A then prodProb (insert v s) p A else 0) = 0 := by
      apply Finset.sum_eq_zero; intro A hA
      have hvA : v ∉ A := fun h => hvs (Finset.mem_powerset.mp hA h)
      simp [hvA]
    have h2 : ∑ A ∈ s.powerset.image (insert v),
        (if v ∈ A ∧ w ∈ A then prodProb (insert v s) p A else 0) =
        (1 - p v) * ∑ A ∈ s.powerset, (if w ∈ A then prodProb s p A else 0) := by
      rw [Finset.sum_image (fun A hA B hB hEq => by
        have hvA : v ∉ A := fun h => hvs (Finset.mem_powerset.mp hA h)
        have hvB : v ∉ B := fun h => hvs (Finset.mem_powerset.mp hB h)
        rw [← Finset.erase_insert hvA, ← Finset.erase_insert hvB, hEq]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hvA : v ∉ A := fun h => hvs (Finset.mem_powerset.mp hA h)
      have hsdiff : insert v s \ insert v A = s \ A := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hxv : x = v
        · subst hxv; simp [hvs]
        · simp [hxv]
      by_cases hwA : w ∈ A
      · have hmem : v ∈ insert v A ∧ w ∈ insert v A :=
          ⟨Finset.mem_insert_self v A, Finset.mem_insert_of_mem hwA⟩
        rw [ite_of_pos hmem, ite_of_pos hwA]
        unfold prodProb; rw [Finset.prod_insert hvA, hsdiff]; ring
      · have hnmem : ¬ (v ∈ insert v A ∧ w ∈ insert v A) := by
          rintro ⟨_, h⟩; rcases Finset.mem_insert.mp h with h' | h'
          · exact hvw.symm h'
          · exact hwA h'
        rw [ite_of_neg hnmem, ite_of_neg hwA, mul_zero]
    rw [h1, h2, sum_prodProb_mem hws p]; ring
  · rw [Finset.disjoint_left]; intro A h1 h2
    rcases Finset.mem_image.mp h2 with ⟨B, _, rfl⟩
    exact hvs (Finset.mem_powerset.mp h1 (Finset.mem_insert_self v B))

/-- Derived pairwise marginals of `prodProb` for distinct `v, w ∈ T`:
1. `Pr[v ∈ A ∧ w ∉ A] = (1 - p v) * p w`;
2. `Pr[v ∉ A ∧ w ∈ A] = p v * (1 - p w)`;
3. `Pr[v ∈ A ∨ w ∈ A] = 1 - p v * p w`. -/
theorem sum_prodProb_pair_marginals {α : Type*} [DecidableEq α] {T : Finset α} {v w : α}
    (hv : v ∈ T) (hw : w ∈ T) (hvw : v ≠ w) (p : α → ℝ) :
    (∑ A ∈ T.powerset, (if v ∈ A ∧ w ∉ A then prodProb T p A else 0) = (1 - p v) * p w) ∧
    (∑ A ∈ T.powerset, (if v ∉ A ∧ w ∈ A then prodProb T p A else 0) = p v * (1 - p w)) ∧
    (∑ A ∈ T.powerset, (if v ∈ A ∨ w ∈ A then prodProb T p A else 0) = 1 - p v * p w) := by
  have h1 := sum_prodProb_mem hv p
  have h2 := sum_prodProb_mem hw p
  have h12 := sum_prodProb_mem_pair hv hw hvw p
  have ha : ∑ A ∈ T.powerset, (if v ∈ A ∧ w ∉ A then prodProb T p A else 0) =
      (∑ A ∈ T.powerset, if v ∈ A then prodProb T p A else 0) -
      (∑ A ∈ T.powerset, if v ∈ A ∧ w ∈ A then prodProb T p A else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => by by_cases a : v ∈ A <;> by_cases b : w ∈ A <;> simp [a, b]
  have hb : ∑ A ∈ T.powerset, (if v ∉ A ∧ w ∈ A then prodProb T p A else 0) =
      (∑ A ∈ T.powerset, if w ∈ A then prodProb T p A else 0) -
      (∑ A ∈ T.powerset, if v ∈ A ∧ w ∈ A then prodProb T p A else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => by by_cases a : v ∈ A <;> by_cases b : w ∈ A <;> simp [a, b]
  have hc : ∑ A ∈ T.powerset, (if v ∈ A ∨ w ∈ A then prodProb T p A else 0) =
      (∑ A ∈ T.powerset, if v ∈ A then prodProb T p A else 0) +
      (∑ A ∈ T.powerset, if w ∈ A then prodProb T p A else 0) -
      (∑ A ∈ T.powerset, if v ∈ A ∧ w ∈ A then prodProb T p A else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => by by_cases a : v ∈ A <;> by_cases b : w ∈ A <;> simp [a, b]
  refine ⟨by rw [ha, h1, h12]; ring, by rw [hb, h2, h12]; ring, by rw [hc, h1, h2, h12]; ring⟩

/-- A sign-dependent edge separation probability function `rule : Bool → ℝ → ℝ`:
for edge sign `s` (`true` = `+`, `false` = `-`) and LP value `t ∈ [0, 1]`, `rule s t ∈ [0, 1]` is
the probability of separating the endpoint from the pivot. -/
structure EdgeRoundingRule where
  -- Separation probability for `+`-edges (`true`) and `-`-edges (`false`).
  sep : Bool → ℝ → ℝ
  -- Separation probabilities lie in `[0, 1]` on `[0, 1]`.
  sep_mem : ∀ (s : Bool) (t : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ sep s t ∧ sep s t ≤ 1

/-- Disagreement cost of carving out cluster `C = insert u A` from active set `S`. -/
def stepDisagreeCost {n : ℕ} (G : SignedCompleteGraph n) (S : Finset (Fin n))
    (C : Finset (Fin n)) : ℝ :=
  ∑ e ∈ unorderedPairsIn S,
    if (G.plus e.1 e.2 = false ∧ e.1 ∈ C ∧ e.2 ∈ C) ∨
       (G.plus e.1 e.2 = true ∧ ((e.1 ∈ C ∧ e.2 ∉ C) ∨ (e.1 ∉ C ∧ e.2 ∈ C)))
    then (1 : ℝ) else 0

/-- Exact recursive expected disagreement of LP-pivot rounding with `rule` on active subset `S`. -/
noncomputable def lpPivotExp {n : ℕ} (G : SignedCompleteGraph n) (rule : EdgeRoundingRule)
    (x : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  if h : S.Nonempty then
    (1 / (S.card : ℝ)) *
      ∑ u ∈ S.attach,
        ∑ A ∈ (S.erase u.1).powerset,
          prodProb (S.erase u.1) (fun v => rule.sep (G.plus u.1 v) (x u.1 v)) A *
            (stepDisagreeCost G S (insert u.1 A) + lpPivotExp G rule x ((S.erase u.1) \ A))
  else 0
termination_by S.card
decreasing_by
  exact lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) (Finset.card_erase_lt_of_mem u.2)

/-- Per-edge expected algorithm cost when one endpoint of `(u, v)` is chosen as pivot. -/
def pivotEdgeAlg (s : Bool) (p : ℝ) : ℝ :=
  if s then p else 1 - p

/-- Per-edge LP cost for sign `s` and LP distance `t`. -/
def pivotEdgeLP (s : Bool) (t : ℝ) : ℝ :=
  if s then t else 1 - t

/-- Expected algorithm cost incurred on edge `(i, j)` of sign `s` when third vertex `k` is pivot
with separation probabilities `p1 = sep(k, i)` and `p2 = sep(k, j)`. -/
def pivotOppCost (s : Bool) (p1 p2 : ℝ) : ℝ :=
  if s then p1 * (1 - p2) + (1 - p1) * p2 else (1 - p1) * (1 - p2)

/-- Total expected algorithm cost across the 3 pivots of a triangle with edge signs `(s0, s1, s2)`
and separation probabilities `(p0, p1, p2)` (`s0` on `(a, b)` with prob `p0`, `s1` on `(a, c)`
with prob `p1`, and `s2` on `(b, c)` with prob `p2`). -/
def triAlgCost (s0 s1 s2 : Bool) (p0 p1 p2 : ℝ) : ℝ :=
  pivotOppCost s0 p1 p2 + pivotOppCost s1 p0 p2 + pivotOppCost s2 p0 p1

/-- Total expected LP cost removed across the 3 pivots of a triangle with edge signs `(s0, s1, s2)`,
LP lengths `(t0, t1, t2)`, and separation probabilities `(p0, p1, p2)`. -/
def triLPCost (s0 s1 s2 : Bool) (t0 t1 t2 p0 p1 p2 : ℝ) : ℝ :=
  pivotEdgeLP s0 t0 * (1 - p1 * p2) +
  pivotEdgeLP s1 t1 * (1 - p0 * p2) +
  pivotEdgeLP s2 t2 * (1 - p0 * p1)

/-- **Master Global LP-Pivot Charging Theorem (`lpPivotExp_le_alpha_mul_lp`):**
If `rule : EdgeRoundingRule` and `α ≥ 0` satisfy:
1. (`2`-vertex bound): for every sign `s` and `t ∈ [0, 1]`,
   `pivotEdgeAlg s (rule.sep s t) ≤ α * pivotEdgeLP s t`;
2. (`3`-vertex triangle bound): for every sign triple `(s0, s1, s2)` and metric triple
   `t0, t1, t2 ∈ [0, 1]` (`t0 ≤ t1 + t2`, `t1 ≤ t0 + t2`, `t2 ≤ t0 + t1`),
   `triAlgCost s0 s1 s2 (rule.sep s0 t0) (rule.sep s1 t1) (rule.sep s2 t2) ≤
     α * triLPCost s0 s1 s2 t0 t1 t2 (rule.sep s0 t0) (rule.sep s1 t1) (rule.sep s2 t2)`,
then for EVERY signed complete graph `G`, EVERY feasible metric LP solution `x`, and EVERY active
subset `S`, **`lpPivotExp G rule x S ≤ α * lpBudget G x S`**!
(Reused directly in `CMSY15PiecewiseLPRounding206Core` for the `< 2.06` theorem!) -/
theorem lpPivotExp_le_alpha_mul_lp {n : ℕ} (G : SignedCompleteGraph n)
    (rule : EdgeRoundingRule) {α : ℝ} (_hα : 0 ≤ α)
    (h2vtx : ∀ (s : Bool) (t : ℝ), 0 ≤ t → t ≤ 1 →
      pivotEdgeAlg s (rule.sep s t) ≤ α * pivotEdgeLP s t)
    (h3vtx : ∀ (s0 s1 s2 : Bool) (t0 t1 t2 : ℝ),
      0 ≤ t0 → t0 ≤ 1 → 0 ≤ t1 → t1 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 →
      t0 ≤ t1 + t2 → t1 ≤ t0 + t2 → t2 ≤ t0 + t1 →
      triAlgCost s0 s1 s2 (rule.sep s0 t0) (rule.sep s1 t1) (rule.sep s2 t2) ≤
        α * triLPCost s0 s1 s2 t0 t1 t2 (rule.sep s0 t0) (rule.sep s1 t1) (rule.sep s2 t2))
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x) (S : Finset (Fin n)) :
    lpPivotExp G rule x S ≤ α * lpBudget G x S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hne : S.Nonempty
    · rw [lpPivotExp, dite_eq_left_of_eq_true (eq_true hne)]
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hprob_nn : ∀ (u : Fin n) (A : Finset (Fin n)), A ⊆ S.erase u →
          0 ≤ prodProb (S.erase u) (fun v => rule.sep (G.plus u v) (x u v)) A := by
        intro u A _
        unfold prodProb
        refine mul_nonneg (Finset.prod_nonneg fun v _ => ?_) (Finset.prod_nonneg fun v _ => ?_)
        · linarith [(rule.sep_mem (G.plus u v) (x u v) (hx.nonneg u v) (hx.le_one u v)).2]
        · exact (rule.sep_mem (G.plus u v) (x u v) (hx.nonneg u v) (hx.le_one u v)).1
      -- Step 1: Apply IH to `lpPivotExp G rule x ((S.erase u) \ A)`!
      have hstep_ih :
          ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) (fun v => rule.sep (G.plus u.1 v) (x u.1 v)) A *
              (stepDisagreeCost G S (insert u.1 A) + lpPivotExp G rule x ((S.erase u.1) \ A)) ≤
          (S.card : ℝ) * (α * lpBudget G x S) +
          ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) (fun v => rule.sep (G.plus u.1 v) (x u.1 v)) A *
              (stepDisagreeCost G S (insert u.1 A) -
                α * (lpBudget G x S - lpBudget G x ((S.erase u.1) \ A))) := by
        have hsum_norm : (S.card : ℝ) * (α * lpBudget G x S) =
            ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
              prodProb (S.erase u.1) (fun v => rule.sep (G.plus u.1 v) (x u.1 v)) A *
                (α * lpBudget G x S) := by
          have hinner : ∀ u : {v // v ∈ S},
              ∑ A ∈ (S.erase u.1).powerset,
                prodProb (S.erase u.1) (fun v => rule.sep (G.plus u.1 v) (x u.1 v)) A *
                  (α * lpBudget G x S) = α * lpBudget G x S := fun u => by
            rw [← Finset.sum_mul, sum_prodProb_eq_one, one_mul]
          simp_rw [hinner, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        rw [hsum_norm, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun A hA => ?_
        have hlt : ((S.erase u.1) \ A).card < k :=
          hn ▸ lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
            (Finset.card_erase_lt_of_mem u.2)
        have hrec := ih _ hlt _ rfl
        have hnn := hprob_nn u.1 A (Finset.mem_powerset.mp hA)
        nlinarith
      -- Step 2: Evaluate exact expectation over `A` for each pivot `u ∈ S` edge-by-edge!
      have hdiff_budget : ∀ (u : Fin n) (A : Finset (Fin n)), A ⊆ S.erase u →
          lpBudget G x S - lpBudget G x ((S.erase u) \ A) =
            ∑ e ∈ unorderedPairsIn S,
              if e.1 ∈ insert u A ∨ e.2 ∈ insert u A then lpEdgeCost G x e.1 e.2 else 0 := by
        intro u A _
        unfold lpBudget
        have hsub : unorderedPairsIn ((S.erase u) \ A) ⊆ unorderedPairsIn S := by
          intro e he; simp only [unorderedPairsIn, Finset.mem_filter, Finset.mem_sdiff,
            Finset.mem_erase] at he ⊢
          exact ⟨he.1, he.2.1.1.2, he.2.2.1.2⟩
        rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, unorderedPairsIn, Finset.mem_erase,
          Finset.mem_insert]
        constructor
        · rintro ⟨⟨heU, h1, h2⟩, hnot⟩
          refine ⟨⟨heU, h1, h2⟩, ?_⟩
          by_contra hnor; push Not at hnor
          exact hnot ⟨heU, ⟨⟨hnor.1.1, h1⟩, hnor.1.2⟩, ⟨⟨hnor.2.1, h2⟩, hnor.2.2⟩⟩
        · rintro ⟨⟨heU, h1, h2⟩, hor⟩
          refine ⟨⟨heU, h1, h2⟩, fun h => ?_⟩
          rcases hor with (h1 | h1A) | (h2 | h2A)
          · exact h.2.1.1.1 h1
          · exact h.2.1.2 h1A
          · exact h.2.2.1.1 h2
          · exact h.2.2.2 h2A
      -- For fixed `u ∈ S`, compute `𝔼_A[stepCost - α * lpRemoved]` as a sum over `e ∈ unorderedPairsIn S`!
      have hexp_u : ∀ (u : {v // v ∈ S}),
          ∑ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) (fun v => rule.sep (G.plus u.1 v) (x u.1 v)) A *
              (stepDisagreeCost G S (insert u.1 A) -
                α * (lpBudget G x S - lpBudget G x ((S.erase u.1) \ A))) =
          ∑ e ∈ unorderedPairsIn S,
            if u.1 = e.1 ∨ u.1 = e.2 then
              pivotEdgeAlg (G.plus e.1 e.2) (rule.sep (G.plus e.1 e.2) (x e.1 e.2)) -
                α * pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2)
            else
              pivotOppCost (G.plus e.1 e.2)
                  (rule.sep (G.plus u.1 e.1) (x u.1 e.1))
                  (rule.sep (G.plus u.1 e.2) (x u.1 e.2)) -
                α * (pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2) *
                  (1 - rule.sep (G.plus u.1 e.1) (x u.1 e.1) *
                    rule.sep (G.plus u.1 e.2) (x u.1 e.2))) := by
        intro u
        let p : Fin n → ℝ := fun v => rule.sep (G.plus u.1 v) (x u.1 v)
        have hrew : ∀ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) p A *
              (stepDisagreeCost G S (insert u.1 A) -
                α * (lpBudget G x S - lpBudget G x ((S.erase u.1) \ A))) =
            ∑ e ∈ unorderedPairsIn S,
              prodProb (S.erase u.1) p A *
                ((if (G.plus e.1 e.2 = false ∧ e.1 ∈ insert u.1 A ∧ e.2 ∈ insert u.1 A) ∨
                     (G.plus e.1 e.2 = true ∧ ((e.1 ∈ insert u.1 A ∧ e.2 ∉ insert u.1 A) ∨
                       (e.1 ∉ insert u.1 A ∧ e.2 ∈ insert u.1 A))) then (1 : ℝ) else 0) -
                  α * (if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then lpEdgeCost G x e.1 e.2 else 0)) := by
          intro A hA
          rw [hdiff_budget u.1 A (Finset.mem_powerset.mp hA), stepDisagreeCost, Finset.mul_sum,
            ← Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e he => ?_
        have h1S : e.1 ∈ S := (Finset.mem_filter.mp he).2.1
        have h2S : e.2 ∈ S := (Finset.mem_filter.mp he).2.2
        have h12 : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        by_cases hu_inc : u.1 = e.1 ∨ u.1 = e.2
        · rw [ite_of_pos hu_inc]
          -- One endpoint IS `u.1`, so `e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A` is ALWAYS true!
          have hmem_other : ∀ (a b : Fin n), u.1 = a → a ≠ b →
              (∀ A ∈ (S.erase u.1).powerset,
                (if (G.plus a b = false ∧ a ∈ insert u.1 A ∧ b ∈ insert u.1 A) ∨
                    (G.plus a b = true ∧ ((a ∈ insert u.1 A ∧ b ∉ insert u.1 A) ∨
                      (a ∉ insert u.1 A ∧ b ∈ insert u.1 A))) then (1 : ℝ) else 0) =
                if G.plus a b = false then (if b ∈ A then 1 else 0)
                else (if b ∉ A then 1 else 0)) := by
            intro a b hua hab A _
            rw [hua]
            have hb_mem : b ∈ insert a A ↔ b ∈ A := by simp [hab.symm]
            cases G.plus a b <;> by_cases hbA : b ∈ A <;> simp [hb_mem, hbA]
          rcases hu_inc with hu1 | hu2
          · have hb_er : e.2 ∈ S.erase u.1 := Finset.mem_erase.mpr ⟨hu1.symm ▸ h12.symm, h2S⟩
            have hsum_cost : ∑ A ∈ (S.erase u.1).powerset, prodProb (S.erase u.1) p A *
                (if (G.plus e.1 e.2 = false ∧ e.1 ∈ insert u.1 A ∧ e.2 ∈ insert u.1 A) ∨
                    (G.plus e.1 e.2 = true ∧ ((e.1 ∈ insert u.1 A ∧ e.2 ∉ insert u.1 A) ∨
                      (e.1 ∉ insert u.1 A ∧ e.2 ∈ insert u.1 A))) then (1 : ℝ) else 0) =
                pivotEdgeAlg (G.plus e.1 e.2) (p e.2) := by
              rw [Finset.sum_congr rfl fun A hA => by rw [hmem_other e.1 e.2 hu1 h12 A hA]]
              cases G.plus e.1 e.2
              · simp only [pivotEdgeAlg, ↓reduceIte, Bool.false_eq_true, mul_ite, mul_one, mul_zero]
                exact sum_prodProb_mem hb_er p
              · simp only [pivotEdgeAlg, ↓reduceIte, Bool.true_eq_false, mul_ite, mul_one, mul_zero]
                exact sum_prodProb_notMem hb_er p
            have hsum_lp : ∑ A ∈ (S.erase u.1).powerset, prodProb (S.erase u.1) p A *
                (α * if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then lpEdgeCost G x e.1 e.2 else 0) =
                α * pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2) := by
              have : ∀ A ∈ (S.erase u.1).powerset,
                  prodProb (S.erase u.1) p A *
                    (α * if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then lpEdgeCost G x e.1 e.2 else 0) =
                  prodProb (S.erase u.1) p A * (α * lpEdgeCost G x e.1 e.2) := fun A _ => by
                simp [hu1]
              rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_prodProb_eq_one, one_mul]
              rfl
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, hsum_cost, hsum_lp]
            have hp_eq : p e.2 = rule.sep (G.plus e.1 e.2) (x e.1 e.2) := by
              dsimp only [p]; rw [hu1]
            rw [hp_eq]
          · have ha_er : e.1 ∈ S.erase u.1 := Finset.mem_erase.mpr ⟨hu2.symm ▸ h12, h1S⟩
            have hsum_cost : ∑ A ∈ (S.erase u.1).powerset, prodProb (S.erase u.1) p A *
                (if (G.plus e.1 e.2 = false ∧ e.1 ∈ insert u.1 A ∧ e.2 ∈ insert u.1 A) ∨
                    (G.plus e.1 e.2 = true ∧ ((e.1 ∈ insert u.1 A ∧ e.2 ∉ insert u.1 A) ∨
                      (e.1 ∉ insert u.1 A ∧ e.2 ∈ insert u.1 A))) then (1 : ℝ) else 0) =
                pivotEdgeAlg (G.plus e.1 e.2) (p e.1) := by
              have hrew2 : ∀ A ∈ (S.erase u.1).powerset,
                  (if (G.plus e.1 e.2 = false ∧ e.1 ∈ insert u.1 A ∧ e.2 ∈ insert u.1 A) ∨
                      (G.plus e.1 e.2 = true ∧ ((e.1 ∈ insert u.1 A ∧ e.2 ∉ insert u.1 A) ∨
                        (e.1 ∉ insert u.1 A ∧ e.2 ∈ insert u.1 A))) then (1 : ℝ) else 0) =
                  if G.plus e.1 e.2 = false then (if e.1 ∈ A then 1 else 0)
                  else (if e.1 ∉ A then 1 else 0) := by
                intro A _
                rw [hu2]
                have ha_mem : e.1 ∈ insert e.2 A ↔ e.1 ∈ A := by simp [h12]
                cases G.plus e.1 e.2 <;> by_cases haA : e.1 ∈ A <;> simp [ha_mem, haA]
              rw [Finset.sum_congr rfl fun A hA => by rw [hrew2 A hA]]
              cases G.plus e.1 e.2
              · simp only [pivotEdgeAlg, ↓reduceIte, Bool.false_eq_true, mul_ite, mul_one, mul_zero]
                exact sum_prodProb_mem ha_er p
              · simp only [pivotEdgeAlg, ↓reduceIte, Bool.true_eq_false, mul_ite, mul_one, mul_zero]
                exact sum_prodProb_notMem ha_er p
            have hsum_lp : ∑ A ∈ (S.erase u.1).powerset, prodProb (S.erase u.1) p A *
                (α * if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then lpEdgeCost G x e.1 e.2 else 0) =
                α * pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2) := by
              have : ∀ A ∈ (S.erase u.1).powerset,
                  prodProb (S.erase u.1) p A *
                    (α * if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then lpEdgeCost G x e.1 e.2 else 0) =
                  prodProb (S.erase u.1) p A * (α * lpEdgeCost G x e.1 e.2) := fun A _ => by
                simp [hu2]
              rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_prodProb_eq_one, one_mul]
              rfl
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, hsum_cost, hsum_lp]
            have hp_eq : p e.1 = rule.sep (G.plus e.1 e.2) (x e.1 e.2) := by
              dsimp only [p]; rw [hu2, G.plus_symm, hx.symm]
            rw [hp_eq]
        · rw [ite_of_neg hu_inc]
          push Not at hu_inc
          have h1er : e.1 ∈ S.erase u.1 := Finset.mem_erase.mpr ⟨hu_inc.1.symm, h1S⟩
          have h2er : e.2 ∈ S.erase u.1 := Finset.mem_erase.mpr ⟨hu_inc.2.symm, h2S⟩
          have h1mem : ∀ A : Finset (Fin n), e.1 ∈ insert u.1 A ↔ e.1 ∈ A := fun A => by
            simp [hu_inc.1.symm]
          have h2mem : ∀ A : Finset (Fin n), e.2 ∈ insert u.1 A ↔ e.2 ∈ A := fun A => by
            simp [hu_inc.2.symm]
          have hmarg := sum_prodProb_pair_marginals h1er h2er h12 p
          have hpair := sum_prodProb_mem_pair h1er h2er h12 p
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib]
          congr 1
          · cases G.plus e.1 e.2
            · simp only [pivotOppCost, Bool.false_eq_true, ↓reduceIte, false_and, or_false,
                true_and, h1mem, h2mem, mul_ite, mul_one, mul_zero]
              exact hpair
            · simp only [pivotOppCost, ↓reduceIte, Bool.true_eq_false, false_and, false_or,
                true_and, h1mem, h2mem]
              have hdisj_term : ∀ A : Finset (Fin n),
                  prodProb (S.erase u.1) p A *
                    (if (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.1 ∉ A ∧ e.2 ∈ A) then (1 : ℝ) else 0) =
                  (if e.1 ∈ A ∧ e.2 ∉ A then prodProb (S.erase u.1) p A else 0) +
                  (if e.1 ∉ A ∧ e.2 ∈ A then prodProb (S.erase u.1) p A else 0) := fun A => by
                by_cases a : e.1 ∈ A <;> by_cases b : e.2 ∈ A <;> simp [a, b]
              simp_rw [hdisj_term, Finset.sum_add_distrib, hmarg.1, hmarg.2.1]; ring
          · have hlp_term : ∀ A : Finset (Fin n),
                prodProb (S.erase u.1) p A *
                  (α * if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then lpEdgeCost G x e.1 e.2 else 0) =
                α * lpEdgeCost G x e.1 e.2 *
                  (if e.1 ∈ A ∨ e.2 ∈ A then prodProb (S.erase u.1) p A else 0) := fun A => by
              simp only [h1mem, h2mem]; split_ifs <;> ring
            simp_rw [hlp_term, ← Finset.mul_sum, hmarg.2.2]
            unfold lpEdgeCost pivotEdgeLP; ring
      -- Step 3: Show the double sum over `u ∈ S, e ∈ unorderedPairsIn S` is `≤ 0` by grouping
      -- incident pairs (`2`-vtx bound) and non-incident triples (`3`-vtx bound)!
      have hnonpos :
          ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) (fun v => rule.sep (G.plus u.1 v) (x u.1 v)) A *
              (stepDisagreeCost G S (insert u.1 A) -
                α * (lpBudget G x S - lpBudget G x ((S.erase u.1) \ A))) ≤ 0 := by
        simp_rw [hexp_u]
        rw [Finset.sum_attach S (fun u => ∑ e ∈ unorderedPairsIn S,
          if u = e.1 ∨ u = e.2 then
            pivotEdgeAlg (G.plus e.1 e.2) (rule.sep (G.plus e.1 e.2) (x e.1 e.2)) -
              α * pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2)
          else
            pivotOppCost (G.plus e.1 e.2)
                (rule.sep (G.plus u e.1) (x u e.1))
                (rule.sep (G.plus u e.2) (x u e.2)) -
              α * (pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2) *
                (1 - rule.sep (G.plus u e.1) (x u e.1) *
                  rule.sep (G.plus u e.2) (x u e.2))))]
        -- Split into incident terms (`u = e.1 ∨ u = e.2`) and non-incident terms (`u ∉ {e.1, e.2}`)!
        have hsplit :
            ∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
              (if u = e.1 ∨ u = e.2 then
                pivotEdgeAlg (G.plus e.1 e.2) (rule.sep (G.plus e.1 e.2) (x e.1 e.2)) -
                  α * pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2)
              else
                pivotOppCost (G.plus e.1 e.2)
                    (rule.sep (G.plus u e.1) (x u e.1))
                    (rule.sep (G.plus u e.2) (x u e.2)) -
                  α * (pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2) *
                    (1 - rule.sep (G.plus u e.1) (x u e.1) *
                      rule.sep (G.plus u e.2) (x u e.2)))) =
            (∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
              if u = e.1 ∨ u = e.2 then
                pivotEdgeAlg (G.plus e.1 e.2) (rule.sep (G.plus e.1 e.2) (x e.1 e.2)) -
                  α * pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2)
              else 0) +
            (∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
              if ¬ (u = e.1 ∨ u = e.2) then
                pivotOppCost (G.plus e.1 e.2)
                    (rule.sep (G.plus u e.1) (x u e.1))
                    (rule.sep (G.plus u e.2) (x u e.2)) -
                  α * (pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2) *
                    (1 - rule.sep (G.plus u e.1) (x u e.1) *
                      rule.sep (G.plus u e.2) (x u e.2)))
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        rw [hsplit]
        have hpart2vtx :
            ∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
              (if u = e.1 ∨ u = e.2 then
                pivotEdgeAlg (G.plus e.1 e.2) (rule.sep (G.plus e.1 e.2) (x e.1 e.2)) -
                  α * pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2)
              else 0) ≤ 0 := by
          refine Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun e _ => ?_
          split_ifs
          · linarith [h2vtx (G.plus e.1 e.2) (x e.1 e.2) (hx.nonneg _ _) (hx.le_one _ _)]
          · exact le_refl 0
        -- Group non-incident pairs `(u, e)` by their unordered 3-element set `{u, e.1, e.2} ∈ S.powersetCard 3`!
        have hpart3vtx :
            ∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
              (if ¬ (u = e.1 ∨ u = e.2) then
                pivotOppCost (G.plus e.1 e.2)
                    (rule.sep (G.plus u e.1) (x u e.1))
                    (rule.sep (G.plus u e.2) (x u e.2)) -
                  α * (pivotEdgeLP (G.plus e.1 e.2) (x e.1 e.2) *
                    (1 - rule.sep (G.plus u e.1) (x u e.1) *
                      rule.sep (G.plus u e.2) (x u e.2)))
              else 0) ≤ 0 := by
          let f3 : Fin n × (Fin n × Fin n) → ℝ := fun q =>
            pivotOppCost (G.plus q.2.1 q.2.2)
                (rule.sep (G.plus q.1 q.2.1) (x q.1 q.2.1))
                (rule.sep (G.plus q.1 q.2.2) (x q.1 q.2.2)) -
              α * (pivotEdgeLP (G.plus q.2.1 q.2.2) (x q.2.1 q.2.2) *
                (1 - rule.sep (G.plus q.1 q.2.1) (x q.1 q.2.1) *
                  rule.sep (G.plus q.1 q.2.2) (x q.1 q.2.2)))
          let Q := (S ×ˢ unorderedPairsIn S).filter fun q => ¬ (q.1 = q.2.1 ∨ q.1 = q.2.2)
          have hQ_eq :
              ∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
                (if ¬ (u = e.1 ∨ u = e.2) then f3 (u, e) else 0) = ∑ q ∈ Q, f3 q := by
            rw [Finset.sum_filter, Finset.sum_product]
          rw [hQ_eq]
          -- Partition `Q` by fiber `T = {q.1, q.2.1, q.2.2} ∈ S.powersetCard 3`!
          rw [← Finset.sum_fiberwise_of_maps_to (t := S.powersetCard 3)
            (g := fun q : Fin n × (Fin n × Fin n) => ({q.1, q.2.1, q.2.2} : Finset (Fin n)))]
          · refine Finset.sum_nonpos fun T hT => ?_
            have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
            have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
            -- Sort the 3 elements of `T` as `a < b < c`!
            obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
            -- Permute so `a < b < c`!
            have hsort : ∃ a' b' c' : Fin n, a' < b' ∧ b' < c' ∧
                ({a, b, c} : Finset (Fin n)) = {a', b', c'} := by
              rcases lt_or_gt_of_ne hab with h1 | h1 <;>
                rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
                rcases lt_or_gt_of_ne hac with h3 | h3
              · exact ⟨a, b, c, h1, h2, rfl⟩
              · exact absurd (lt_trans h1 h2) (not_lt.mpr (le_of_lt h3))
              · exact ⟨a, c, b, h3, h2, by ext z; simp; tauto⟩
              · exact ⟨c, a, b, h3, h1, by ext z; simp; tauto⟩
              · exact ⟨b, a, c, h1, h3, by ext z; simp; tauto⟩
              · exact ⟨b, c, a, h2, h3, by ext z; simp; tauto⟩
              · exact absurd (lt_trans h2 h1) (not_lt.mpr (le_of_lt h3))
              · exact ⟨c, b, a, h2, h1, by ext z; simp; tauto⟩
            obtain ⟨a', b', c', hab', hbc', hTeq⟩ := hsort
            have hac' : a' < c' := lt_trans hab' hbc'
            rw [hTeq] at hTS ⊢
            have hfib_eq : Q.filter (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin n)) = {a', b', c'}) =
                {(c', (a', b')), (b', (a', c')), (a', (b', c'))} := by
              ext q
              simp only [Q, Finset.mem_filter, Finset.mem_product, unorderedPairsIn, unorderedPairs,
                Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨⟨_, hlt, _, _⟩, hneq⟩, hset⟩
                have hm1 : q.1 ∈ ({a', b', c'} : Finset (Fin n)) := hset ▸ by simp
                have hm2 : q.2.1 ∈ ({a', b', c'} : Finset (Fin n)) := hset ▸ by simp
                have hm3 : q.2.2 ∈ ({a', b', c'} : Finset (Fin n)) := hset ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
                rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
                  rcases hm3 with h3 | h3 | h3
                all_goals (rw [h2, h3] at hlt; rw [h1, h2, h3] at hneq)
                all_goals first
                  | exact absurd (Or.inl rfl) hneq
                  | exact absurd (Or.inr rfl) hneq
                  | exact absurd hlt (lt_irrefl _)
                  | exact absurd (lt_trans hlt hab') (lt_irrefl _)
                  | exact absurd (lt_trans hlt hbc') (lt_irrefl _)
                  | exact absurd (lt_trans hlt hac') (lt_irrefl _)
                  | (left; exact Prod.ext h1 (Prod.ext h2 h3))
                  | (right; left; exact Prod.ext h1 (Prod.ext h2 h3))
                  | (right; right; exact Prod.ext h1 (Prod.ext h2 h3))
              · rintro (rfl | rfl | rfl)
                · refine ⟨⟨⟨hTS (by simp), hab', hTS (by simp), hTS (by simp)⟩, ?_⟩, by ext z; simp; tauto⟩
                  rintro (h | h) <;> [exact absurd h (ne_of_gt hac'); exact absurd h (ne_of_gt hbc')]
                · refine ⟨⟨⟨hTS (by simp), hac', hTS (by simp), hTS (by simp)⟩, ?_⟩, by ext z; simp; tauto⟩
                  rintro (h | h) <;> [exact absurd h (ne_of_gt hab'); exact absurd h (ne_of_lt hbc')]
                · refine ⟨⟨⟨hTS (by simp), hbc', hTS (by simp), hTS (by simp)⟩, ?_⟩, rfl⟩
                  rintro (h | h) <;> [exact absurd h (ne_of_lt hab'); exact absurd h (ne_of_lt hac')]
            rw [hfib_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
            · -- Exact match with `triAlgCost - α * triLPCost ≤ 0`!
              have htri := h3vtx (G.plus a' b') (G.plus a' c') (G.plus b' c')
                (x a' b') (x a' c') (x b' c')
                (hx.nonneg _ _) (hx.le_one _ _) (hx.nonneg _ _) (hx.le_one _ _)
                (hx.nonneg _ _) (hx.le_one _ _)
                (by rw [hx.symm b' c']; exact hx.tri a' c' b')
                (hx.tri a' b' c')
                (by rw [hx.symm a' b']; exact hx.tri b' a' c')
              unfold triAlgCost triLPCost at htri
              dsimp only [f3]
              have s1 : G.plus c' a' = G.plus a' c' := G.plus_symm _ _
              have s2 : G.plus c' b' = G.plus b' c' := G.plus_symm _ _
              have s3 : G.plus b' a' = G.plus a' b' := G.plus_symm _ _
              have x1 : x c' a' = x a' c' := hx.symm _ _
              have x2 : x c' b' = x b' c' := hx.symm _ _
              have x3 : x b' a' = x a' b' := hx.symm _ _
              rw [s1, s2, s3, x1, x2, x3]
              linarith
            · simp [ne_of_gt hab']
            · simp [ne_of_gt hbc', ne_of_gt hac']
          · intro q hq
            simp only [Q, Finset.mem_filter, Finset.mem_product, unorderedPairsIn,
              unorderedPairs, Finset.mem_univ, true_and] at hq
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> [exact hq.1.1; exact hq.1.2.2.1; exact hq.1.2.2.2]
            · have hne12 : q.2.1 ≠ q.2.2 := ne_of_lt hq.1.2.1
              push Not at hq
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hne12]
              · simp [hq.2.1, hq.2.2]
        linarith
      calc (1 / (S.card : ℝ)) * ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
              prodProb (S.erase u.1) (fun v => rule.sep (G.plus u.1 v) (x u.1 v)) A *
                (stepDisagreeCost G S (insert u.1 A) + lpPivotExp G rule x ((S.erase u.1) \ A))
          ≤ (1 / (S.card : ℝ)) * ((S.card : ℝ) * (α * lpBudget G x S) + 0) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = α * lpBudget G x S := by field_simp [hSpos.ne']; ring
    · rw [lpPivotExp, dite_eq_right_of_eq_false (eq_false hne)]
      have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      have : unorderedPairsIn (∅ : Finset (Fin n)) = ∅ := by ext e; simp [unorderedPairsIn]
      rw [lpBudget, this, Finset.sum_empty, mul_zero]

/-- Identity LP-pivot rounding rule of `ACN '08`: `f^+(x) = f^-(x) = x`. -/
def acnIdRule : EdgeRoundingRule where
  sep _ t := t
  sep_mem _ _ h0 h1 := ⟨h0, h1⟩

/-- **`ACN '08` Triangle Charge Bound (`acn08_lp_pivot_five_halves_triangle`):**
For all 4 sign patterns `(+,+,+)`, `(+,+,-)`, `(+,-,-)`, `(-,-,-)` and all metric triples
`t0, t1, t2 ∈ [0, 1]`, `triAlgCost s0 s1 s2 t0 t1 t2 ≤ (5 / 2) * triLPCost s0 s1 s2 t0 t1 t2 t0 t1 t2`. -/
theorem acn08_lp_pivot_five_halves_triangle (s0 s1 s2 : Bool) (t0 t1 t2 : ℝ)
    (h0l : 0 ≤ t0) (h0u : t0 ≤ 1) (h1l : 0 ≤ t1) (h1u : t1 ≤ 1) (h2l : 0 ≤ t2) (h2u : t2 ≤ 1)
    (ht0 : t0 ≤ t1 + t2) (ht1 : t1 ≤ t0 + t2) (ht2 : t2 ≤ t0 + t1) :
    triAlgCost s0 s1 s2 t0 t1 t2 ≤ (5 / 2 : ℝ) * triLPCost s0 s1 s2 t0 t1 t2 t0 t1 t2 := by
  -- Helper for canonical `(+, +, -)` (`s0 = +, s1 = +, s2 = -`)
  have hppm : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      a ≤ b + c → b ≤ a + c → c ≤ a + b →
      triAlgCost true true false a b c ≤ (5 / 2 : ℝ) * triLPCost true true false a b c a b c := by
    intro a b c hal hau hbl hbu hcl hcu hab hba hca
    -- WLOG `a ≤ b` by symmetry of `(a, b)`!
    have hordered : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
        y - x ≤ z → z ≤ x + y →
        triAlgCost true true false x y z ≤ (5 / 2 : ℝ) * triLPCost true true false x y z x y z := by
      intro x y z hx hxy hy hz hzu hlo hhi
      -- `5 * lp - 2 * alg` is affine in `z`, so it suffices to check endpoints `z = y - x` and `z = min 1 (x + y)`!
      let F : ℝ → ℝ := fun w =>
        5 * triLPCost true true false x y w x y w - 2 * triAlgCost true true false x y w
      have hF_aff : ∀ w : ℝ, F w = F (y - x) + (w - (y - x)) * (F 1 - F 0) := by
        intro w
        simp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost, ↓reduceIte,
          Bool.false_eq_true]
        ring
      have hF_lo : 0 ≤ F (y - x) := by
        set t := y - x
        set r := 1 - y
        have ht : 0 ≤ t := by linarith
        have hr : 0 ≤ r := by linarith
        have hy_eq : y = x + t := by ring
        have h1_eq : (1 : ℝ) = x + t + r := by ring
        have hid : F (y - x) =
            6 * x ^ 3 + 14 * x ^ 2 * t + 22 * x ^ 2 * r + 11 * x * t ^ 2 +
            31 * x * t * r + 19 * x * r ^ 2 + 3 * t ^ 3 + 5 * t ^ 2 * r +
            5 * t * r ^ 2 + 3 * r ^ 3 := by
          simp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost, ↓reduceIte,
            Bool.false_eq_true, t, r]
          ring
        rw [hid]; positivity
      have hF_hi : 0 ≤ F (min 1 (x + y)) := by
        by_cases h1 : 1 ≤ x + y
        · rw [min_eq_left h1]
          have hid : F 1 = 3 * (x - y) ^ 2 + 3 * (2 - x - y) * (x + y - 1) := by
            simp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost, ↓reduceIte,
              Bool.false_eq_true]
            ring
          rw [hid]
          nlinarith [sq_nonneg (x - y)]
        · push Not at h1
          rw [min_eq_right (le_of_lt h1)]
          set s := x + y
          have hs0 : 0 ≤ s := by linarith
          have hs1 : s ≤ 1 := le_of_lt h1
          have hp : 4 * (x * y) ≤ s ^ 2 := by nlinarith [sq_nonneg (x - y)]
          have h4F : 4 * F s = 12 - 16 * s + 16 * s ^ 2 - 4 * (x * y) * (7 + 5 * s) := by
            simp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost, ↓reduceIte,
              Bool.false_eq_true, s]
            ring
          have hlb : 4 * F s ≥ 12 - 16 * s + 16 * s ^ 2 - s ^ 2 * (7 + 5 * s) := by
            have h75 : 0 ≤ 7 + 5 * s := by linarith
            nlinarith
          have hfac : 12 - 16 * s + 16 * s ^ 2 - s ^ 2 * (7 + 5 * s) =
              (1 - s) * (5 * (s - 2 / 5) ^ 2 + 56 / 5) := by ring
          have hpos : 0 ≤ (1 - s) * (5 * (s - 2 / 5) ^ 2 + 56 / 5) := by
            refine mul_nonneg (by linarith) (by nlinarith [sq_nonneg (s - 2 / 5)])
          linarith
      have hz_hi : z ≤ min 1 (x + y) := le_min hzu hhi
      by_cases hspan : min 1 (x + y) = y - x
      · have hzeq : z = y - x := le_antisymm (hspan ▸ hz_hi) hlo
        have : 0 ≤ F z := hzeq ▸ hF_lo
        dsimp only [F] at this; linarith
      · have hgt : y - x < min 1 (x + y) := lt_of_le_of_ne (le_trans hlo hz_hi) (Ne.symm hspan)
        have hlen : 0 < min 1 (x + y) - (y - x) := sub_pos.mpr hgt
        have hconv : F z * (min 1 (x + y) - (y - x)) =
            F (y - x) * (min 1 (x + y) - z) + F (min 1 (x + y)) * (z - (y - x)) := by
          rw [hF_aff z, hF_aff (min 1 (x + y))]; ring
        have hnn : 0 ≤ F z * (min 1 (x + y) - (y - x)) := by
          rw [hconv]
          exact add_nonneg (mul_nonneg hF_lo (sub_nonneg.mpr hz_hi))
            (mul_nonneg hF_hi (sub_nonneg.mpr hlo))
        have hFz : 0 ≤ F z := nonneg_of_mul_nonneg_left hnn hlen
        dsimp only [F] at hFz; linarith
    rcases le_total a b with h | h
    · exact hordered a b c hal h hbu hcl hcu (by linarith) hca
    · have hsym := hordered b a c hbl h hau hcl hcu (by linarith) (by linarith)
      simp only [triAlgCost, triLPCost, pivotEdgeLP, pivotOppCost, ↓reduceIte,
        Bool.false_eq_true] at hsym ⊢
      linarith
  -- Helper for canonical `(+, -, -)` (`s0 = +, s1 = -, s2 = -`): even `alg ≤ 2 * lp`!
  have hpmm : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      triAlgCost true false false a b c ≤ (5 / 2 : ℝ) * triLPCost true false false a b c a b c := by
    intro a b c hal hau hbl hbu hcl hcu
    simp only [triAlgCost, triLPCost, pivotEdgeLP, pivotOppCost, ↓reduceIte, Bool.false_eq_true]
    have hlin : 2 * (a * (1 - b * c) + (1 - b) * (1 - a * c) + (1 - c) * (1 - a * b)) -
        ((b * (1 - c) + (1 - b) * c) + (1 - a) * (1 - c) + (1 - a) * (1 - b)) =
        (1 - a) * (2 * (1 - b) * (1 - c)) + a * (5 * (1 - b) * (1 - c) + (1 - b * c)) := by
      ring
    have hbc1 : b * c ≤ 1 := by nlinarith
    have h2ge : 0 ≤ 2 * (a * (1 - b * c) + (1 - b) * (1 - a * c) + (1 - c) * (1 - a * b)) -
        ((b * (1 - c) + (1 - b) * c) + (1 - a) * (1 - c) + (1 - a) * (1 - b)) := by
      rw [hlin]
      exact add_nonneg (mul_nonneg (by linarith) (by nlinarith))
        (mul_nonneg hal (by nlinarith))
    have hlp_nn : 0 ≤ a * (1 - b * c) + (1 - b) * (1 - a * c) + (1 - c) * (1 - a * b) := by
      have hab1 : a * b ≤ 1 := by nlinarith
      have hac1 : a * c ≤ 1 := by nlinarith
      nlinarith
    linarith
  cases s0 <;> cases s1 <;> cases s2
  · -- `(-, -, -)`: `alg ≤ lp ≤ (5/2) lp`
    simp only [triAlgCost, triLPCost, pivotEdgeLP, pivotOppCost, Bool.false_eq_true, ↓reduceIte]
    have hdiff :
        ((1 - t0) * (1 - t1 * t2) + (1 - t1) * (1 - t0 * t2) + (1 - t2) * (1 - t0 * t1)) -
        ((1 - t1) * (1 - t2) + (1 - t0) * (1 - t2) + (1 - t0) * (1 - t1)) =
        (1 - t0) * (1 - t1) * t2 + (1 - t0) * t1 * (1 - t2) + t0 * (1 - t1) * (1 - t2) := by
      ring
    have hge : 0 ≤ (1 - t0) * (1 - t1) * t2 + (1 - t0) * t1 * (1 - t2) +
        t0 * (1 - t1) * (1 - t2) := by
      have p1 : 0 ≤ (1 - t0) * (1 - t1) * t2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr h0u) (sub_nonneg.mpr h1u)) h2l
      have p2 : 0 ≤ (1 - t0) * t1 * (1 - t2) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr h0u) h1l) (sub_nonneg.mpr h2u)
      have p3 : 0 ≤ t0 * (1 - t1) * (1 - t2) :=
        mul_nonneg (mul_nonneg h0l (sub_nonneg.mpr h1u)) (sub_nonneg.mpr h2u)
      linarith
    have hlp_nn : 0 ≤ (1 - t0) * (1 - t1 * t2) + (1 - t1) * (1 - t0 * t2) +
        (1 - t2) * (1 - t0 * t1) := by
      have h01 : t0 * t1 ≤ 1 := by nlinarith
      have h02 : t0 * t2 ≤ 1 := by nlinarith
      have h12 : t1 * t2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  · -- `(-, -, +)` -> permutation of `(+, -, -)`
    have h := hpmm t2 t0 t1 h2l h2u h0l h0u h1l h1u
    simp only [triAlgCost, triLPCost, pivotEdgeLP, pivotOppCost, ↓reduceIte,
      Bool.false_eq_true] at h ⊢
    linarith
  · -- `(-, +, -)` -> permutation of `(+, -, -)`
    have h := hpmm t1 t0 t2 h1l h1u h0l h0u h2l h2u
    simp only [triAlgCost, triLPCost, pivotEdgeLP, pivotOppCost, ↓reduceIte,
      Bool.false_eq_true] at h ⊢
    linarith
  · -- `(-, +, +)` -> permutation of `(+, +, -)`
    have h := hppm t1 t2 t0 h1l h1u h2l h2u h0l h0u (by linarith) (by linarith) (by linarith)
    simp only [triAlgCost, triLPCost, pivotEdgeLP, pivotOppCost, ↓reduceIte,
      Bool.false_eq_true] at h ⊢
    linarith
  · -- `(+, -, -)`
    exact hpmm t0 t1 t2 h0l h0u h1l h1u h2l h2u
  · -- `(+, -, +)` -> permutation of `(+, +, -)`
    have h := hppm t0 t2 t1 h0l h0u h2l h2u h1l h1u (by linarith) (by linarith) (by linarith)
    simp only [triAlgCost, triLPCost, pivotEdgeLP, pivotOppCost, ↓reduceIte,
      Bool.false_eq_true] at h ⊢
    linarith
  · -- `(+, +, -)`
    exact hppm t0 t1 t2 h0l h0u h1l h1u h2l h2u ht0 ht1 ht2
  · -- `(+, +, +)`: `(5/2) lp - alg ≥ 0` in 3 lines!
    simp only [triAlgCost, triLPCost, pivotEdgeLP, pivotOppCost, ↓reduceIte]
    have h01 : 0 ≤ t0 * t1 := mul_nonneg h0l h1l
    have h12 : 0 ≤ t1 * t2 := mul_nonneg h1l h2l
    have h02 : 0 ≤ t0 * t2 := mul_nonneg h0l h2l
    have h1 : t0 * t1 * t2 ≤ t0 * t1 := by nlinarith
    have h2 : t0 * t1 * t2 ≤ t1 * t2 := by nlinarith
    have h3 : t0 * t1 * t2 ≤ t0 * t2 := by nlinarith
    have h4 : t0 * t1 * t2 ≤ t0 := by nlinarith
    have h5 : t0 * t1 * t2 ≤ t1 := by nlinarith
    have h6 : t0 * t1 * t2 ≤ t2 := by nlinarith
    linarith

/-- **`ACN '08` Global `2.5`-Approximation Pairwise-LP Pivot Theorem
(`acn08_lp_pivot_five_halves_approx`):**
For every complete `{+, -}` graph `G` and feasible metric LP solution `x`,
`lpPivotExp G acnIdRule x Finset.univ ≤ (5 / 2) * pairwiseLPVal G x`. -/
theorem acn08_lp_pivot_five_halves_approx {n : ℕ} (G : SignedCompleteGraph n)
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x) :
    lpPivotExp G acnIdRule x Finset.univ ≤ (5 / 2 : ℝ) * pairwiseLPVal G x := by
  exact lpPivotExp_le_alpha_mul_lp G acnIdRule (by norm_num)
    (fun s t h0 h1 => by cases s <;> simp [pivotEdgeAlg, pivotEdgeLP, acnIdRule] <;> linarith)
    (fun s0 s1 s2 t0 t1 t2 h0l h0u h1l h1u h2l h2u ht0 ht1 ht2 =>
      acn08_lp_pivot_five_halves_triangle s0 s1 s2 t0 t1 t2 h0l h0u h1l h1u h2l h2u ht0 ht1 ht2)
    hx Finset.univ

/-- Certified exact `5/2` bottleneck witness for `ACN '08` LP-pivot on `(+, +, -)` at
`(1/2, 1/2, 1)`: `triAlgCost = 5/4`, `triLPCost = 1/2`, ratio `= 5/2`! -/
theorem witness_acn08_five_halves_bottleneck :
    triAlgCost true true false (1 / 2) (1 / 2) 1 = 5 / 4 ∧
    triLPCost true true false (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) 1 = 1 / 2 ∧
    triAlgCost true true false (1 / 2) (1 / 2) 1 =
      (5 / 2 : ℝ) * triLPCost true true false (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) 1 := by
  unfold triAlgCost triLPCost pivotEdgeLP pivotOppCost
  norm_num

/-! ## Section 4: `+`-Star `K_{1, n-1}` `2 - 2/(n-1)` Gap, Cluster LP Exactness, & Non-Metric Collapse -/

/-- The `+`-star graph `K_{1, n-1}` on `Fin n`: vertex `0` has `+`-edges to all `1 ≤ i < n`,
and all leaf-to-leaf edges `{i, j}` (`1 ≤ i < j < n`) are `-`. -/
def starGraph (n : ℕ) : SignedCompleteGraph n where
  plus u v := (u.val == 0 && v.val != 0) || (v.val == 0 && u.val != 0)
  plus_symm u v := by
    cases h1 : (u.val == 0) <;> cases h2 : (v.val == 0) <;> simp [bne, h1, h2]
  plus_irrefl u := by cases h : (u.val == 0) <;> simp [bne, h]

/-- Exact integral optimum on `K_{1, n-1}` (`n ≥ 3`): **`optDisagree (starGraph n) = n - 2`**. -/
theorem starGraph_optDisagree {n : ℕ} (hn : 3 ≤ n) :
    optDisagree (starGraph n) = n - 2 := by
  have hn0 : 0 < n := by omega
  let v0 : Fin n := ⟨0, hn0⟩
  let v1 : Fin n := ⟨1, by omega⟩
  -- Upper bound: cluster `{0, 1}` together and leave `{2, ..., n-1}` as singletons -> cost `n - 2`!
  let cOpt : Clustering n := fun v => if v = v1 then v0 else v
  have hub : disagreeCount (starGraph n) cOpt = n - 2 := by
    unfold disagreeCount
    have hset : ((unorderedPairs n).filter fun e => isDisagreeEdge (starGraph n) cOpt e = true) =
        (Finset.univ.filter fun v : Fin n => 2 ≤ v.val).image (fun v => (v0, v)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, unorderedPairs,
        isDisagreeEdge, starGraph, cOpt, v0, v1]
      constructor
      · rintro ⟨hlt, hdis⟩
        have hltv : e.1.val < e.2.val := hlt
        by_cases h1 : e.1.val = 0
        · have h20 : e.2.val ≠ 0 := by omega
          by_cases h21 : e.2.val = 1
          · have he1 : e.1 = ⟨0, hn0⟩ := Fin.ext h1
            have he2 : e.2 = ⟨1, by omega⟩ := Fin.ext h21
            simp [he1, he2] at hdis
          · refine ⟨e.2, by omega, Prod.ext (Fin.ext h1.symm) rfl⟩
        · have h20 : e.2.val ≠ 0 := by omega
          have he2ne : e.2 ≠ ⟨0, hn0⟩ := fun h => h20 (congrArg Fin.val h)
          have he2ne1 : e.2 ≠ ⟨1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne12 : e.1 ≠ e.2 := ne_of_lt hlt
          by_cases h11 : e.1 = ⟨1, by omega⟩
          · simp [h20, h11, he2ne1, he2ne.symm] at hdis
          · simp [h1, h20, h11, he2ne1, hne12] at hdis
      · rintro ⟨v, hv2, rfl⟩
        have hv0 : v.val ≠ 0 := by omega
        have hv1 : v ≠ ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have h0ne1 : (⟨0, hn0⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this
        have h0nev : (⟨0, hn0⟩ : Fin n) ≠ v := fun h => hv0 (congrArg Fin.val h).symm
        refine ⟨by change 0 < v.val; omega, ?_⟩
        simp [hv0, hv1, h0ne1, h0nev]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    have hcomp : (Finset.univ.filter fun x : Fin n => 2 ≤ x.val).card +
        ({v0, v1} : Finset (Fin n)).card = n := by
      have hun : (Finset.univ.filter fun x : Fin n => 2 ≤ x.val) ∪ {v0, v1} = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, v0, v1, iff_true]
        by_cases h2 : 2 ≤ x.val
        · exact Or.inl h2
        · right; by_cases h0 : x.val = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (by change x.val = 1; omega)
      have hdisj : Disjoint (Finset.univ.filter fun x : Fin n => 2 ≤ x.val) {v0, v1} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, v0, v1] at hx1 hx2
        rcases hx2 with rfl | rfl <;> simp at hx1
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    have hp2 : ({v0, v1} : Finset (Fin n)).card = 2 :=
      Finset.card_pair (by intro h; have := congrArg Fin.val h; simp [v0, v1] at this)
    omega
  -- Lower bound: for ANY clustering `c`, let `L` be the leaves in `0`'s cluster (`k = L.card`)!
  have hlb : ∀ c : Clustering n, n - 2 ≤ disagreeCount (starGraph n) c := by
    intro c
    let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => v ≠ v0 ∧ c v = c v0
    let Lout : Finset (Fin n) := Finset.univ.filter fun v : Fin n => v ≠ v0 ∧ c v ≠ c v0
    have hsumL : L.card + Lout.card = n - 1 := by
      have hun : L ∪ Lout = Finset.univ.erase v0 := by
        ext v; simp only [L, Lout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        by_cases hc : c v = c v0 <;> simp [hc]
      have hdisj : Disjoint L Lout := by
        rw [Finset.disjoint_left]; intro v h1 h2; simp [L, Lout] at h1 h2; exact h2.2 h1.2
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    let Dcut := Lout.image (fun v => (v0, v))
    let Din := unorderedPairsIn L
    have hdisj : Disjoint Dcut Din := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
      have hv0L : v0 ∈ L := (Finset.mem_filter.mp h2).2.1
      simp [L] at hv0L
    have hsub : Dcut ∪ Din ⊆ (unorderedPairs n).filter fun e => isDisagreeEdge (starGraph n) c e = true := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
        simp only [Lout, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hv0 : v.val ≠ 0 := fun h => hv.1 (Fin.ext h)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < v.val; omega⟩, ?_⟩
        simp [isDisagreeEdge, starGraph, v0, hv0, Ne.symm hv.2]
      · simp only [Din, unorderedPairsIn, unorderedPairs, Finset.mem_filter, Finset.mem_univ,
          true_and, L] at h2
        have h10 : e.1.val ≠ 0 := fun h => h2.2.1.1 (Fin.ext h)
        have h20 : e.2.val ≠ 0 := fun h => h2.2.2.1 (Fin.ext h)
        have hcc : c e.1 = c e.2 := h2.2.1.2.trans h2.2.2.2.symm
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1⟩, ?_⟩
        simp [isDisagreeEdge, starGraph, h10, h20, hcc]
    have hDcut_c : Dcut.card = Lout.card :=
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hDin_2c : 2 * Din.card = L.card * (L.card - 1) := by
      have hp := two_mul_clusterPairs_eq (starGraph n) L
      have hsp : clusterPlusEdges (starGraph n) L + clusterMinusEdges (starGraph n) L = Din.card := by
        unfold clusterPlusEdges clusterMinusEdges Din unorderedPairsIn
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
          cases (starGraph n).plus e.1 e.2 <;> tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2.2] at h2; cases h2.2.2.2
      rw [← hsp]; exact hp
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hDcut_c] at hcard_le
    change Lout.card + Din.card ≤ disagreeCount (starGraph n) c at hcard_le
    -- Arithmetic: `2 * (n - 2) ≤ 2 * (n - 1 - k) + k * (k - 1)` because `(k - 1) * (k - 2) ≥ 0`!
    cases hk : L.card with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ k'' =>
        have hmul : 2 * (k'' + 1) ≤ (k'' + 2) * (k'' + 1) := by nlinarith
        rw [hk] at hDin_2c hsumL
        simp only [Nat.add_sub_cancel] at hDin_2c
        have hDin_ge : k'' + 1 ≤ Din.card := by linarith
        omega
  obtain ⟨c, hc⟩ := exists_optDisagree (starGraph n)
  exact le_antisymm (hub ▸ optDisagree_le _ cOpt) (hc ▸ hlb c)

/-- Half-integral feasible pairwise LP solution on `K_{1, n-1}`: `x(0, i) = 1/2` for `i ≥ 1`,
`x(i, j) = 1` for `1 ≤ i < j < n`. -/
noncomputable def starHalfLP {n : ℕ} : Fin n → Fin n → ℝ := fun u v =>
  if u = v then 0
  else if u.val = 0 ∨ v.val = 0 then 1 / 2
  else 1

/-- **`ACN '08` Exact Pairwise-LP Optimum on `K_{1, n-1}` (`starGraph_pairwiseLP_opt`):**
For every `n ≥ 3`:
1. `starHalfLP` is feasible for `PairwiseLPFeasible` with exact value `((n : ℝ) - 1) / 2`;
2. Every feasible pairwise metric LP solution `x` satisfies `((n : ℝ) - 1) / 2 ≤ pairwiseLPVal (starGraph n) x`! -/
theorem starGraph_pairwiseLP_opt {n : ℕ} (hn : 3 ≤ n) :
    PairwiseLPFeasible (starHalfLP (n := n)) ∧
    pairwiseLPVal (starGraph n) (starHalfLP (n := n)) = ((n : ℝ) - 1) / 2 ∧
    ∀ x : Fin n → Fin n → ℝ, PairwiseLPFeasible x →
      ((n : ℝ) - 1) / 2 ≤ pairwiseLPVal (starGraph n) x := by
  have hn0 : 0 < n := by omega
  let v0 : Fin n := ⟨0, hn0⟩
  have hfeas : PairwiseLPFeasible (starHalfLP (n := n)) :=
    { nonneg := fun u v => by unfold starHalfLP; split_ifs <;> norm_num
      le_one := fun u v => by unfold starHalfLP; split_ifs <;> norm_num
      diag := fun u => by simp [starHalfLP]
      symm := fun u v => by
        unfold starHalfLP; by_cases h : u = v
        · subst h; simp
        · simp [h, Ne.symm h, or_comm]
      tri := fun u v w => by
        unfold starHalfLP
        by_cases h1 : u = w
        · subst h1
          by_cases h2 : u = v
          · subst h2; simp
          · simp [h2, Ne.symm h2]; split_ifs <;> norm_num
        · by_cases h2 : u = v
          · subst h2; simp [h1]
          · by_cases h3 : v = w
            · subst h3; simp [h1]
            · simp only [h1, h2, h3, ↓reduceIte]
              by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0 <;> by_cases hw : w.val = 0 <;>
                (simp [hu, hv, hw]; try norm_num) }
  -- Helper: split `unorderedPairs n` into star edges `(0, i)` (`i ≥ 1`) and leaf pairs `(i, j)` (`1 ≤ i < j`)!
  let leaves : Finset (Fin n) := Finset.univ.erase v0
  let starE : Finset (Fin n × Fin n) := leaves.image (fun i => (v0, i))
  let leafE : Finset (Fin n × Fin n) := unorderedPairsIn leaves
  have hdisj : Disjoint starE leafE := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp h2).2.1).1 rfl
  have hunion : starE ∪ leafE = unorderedPairs n := by
    ext e; simp only [Finset.mem_union, starE, leafE, Finset.mem_image, unorderedPairsIn,
      unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, and_true, leaves,
      Finset.mem_erase]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨hlt, _, _⟩)
      · change 0 < i.val; have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega
      · exact hlt
    · intro hlt
      by_cases h1 : e.1 = v0
      · left; refine ⟨e.2, fun h => by rw [h1, h] at hlt; exact lt_irrefl _ hlt, Prod.ext h1.symm rfl⟩
      · right; refine ⟨hlt, h1, fun h2 => by rw [h2] at hlt; exact absurd hlt (not_lt.mpr (Nat.zero_le _))⟩
  have hval_split : ∀ x : Fin n → Fin n → ℝ,
      pairwiseLPVal (starGraph n) x =
        (∑ i ∈ leaves, x v0 i) + (∑ e ∈ leafE, (1 - x e.1 e.2)) := by
    intro x
    unfold pairwiseLPVal lpBudget
    have huniv : unorderedPairsIn (Finset.univ : Finset (Fin n)) = unorderedPairs n := by
      ext e; simp [unorderedPairsIn]
    rw [huniv, ← hunion, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [lpEdgeCost, starGraph, v0, hi0]
    · refine Finset.sum_congr rfl fun e he => ?_
      have h10 : e.1.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp he).2.1).1 (Fin.ext h)
      have h20 : e.2.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp he).2.2).1 (Fin.ext h)
      simp [lpEdgeCost, starGraph, h10, h20]
  have hleaves_card : leaves.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hhalf_val : pairwiseLPVal (starGraph n) (starHalfLP (n := n)) = ((n : ℝ) - 1) / 2 := by
    rw [hval_split]
    have h1 : ∑ i ∈ leaves, starHalfLP v0 i = ((n : ℝ) - 1) / 2 := by
      have : ∀ i ∈ leaves, starHalfLP v0 i = 1 / 2 := fun i hi => by
        have hne : v0 ≠ i := (Finset.mem_erase.mp hi).1.symm
        simp [starHalfLP, hne, v0]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hleaves_card, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
    have h2 : ∑ e ∈ leafE, (1 - starHalfLP e.1 e.2) = 0 := by
      apply Finset.sum_eq_zero; intro e he
      have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have h10 : e.1.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp he).2.1).1 (Fin.ext h)
      have h20 : e.2.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp he).2.2).1 (Fin.ext h)
      simp [starHalfLP, hne, h10, h20]
    rw [h1, h2, add_zero]
  refine ⟨hfeas, hhalf_val, fun x hx => ?_⟩
  rw [hval_split]
  -- Sum triangle inequality `x v0 e.1 + x v0 e.2 + (1 - x e.1 e.2) ≥ 1` over all `e ∈ leafE`!
  have htri_sum : (leafE.card : ℝ) ≤
      ∑ e ∈ leafE, (x v0 e.1 + x v0 e.2 + (1 - x e.1 e.2)) := by
    calc (leafE.card : ℝ) = ∑ _e ∈ leafE, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ leafE, (x v0 e.1 + x v0 e.2 + (1 - x e.1 e.2)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have := hx.tri e.1 v0 e.2
        rw [hx.symm e.1 v0] at this; linarith
  -- Double-count `∑ e ∈ leafE, (x v0 e.1 + x v0 e.2) = (n - 2) * ∑ i ∈ leaves, x v0 i`!
  have hstar_cnt : ∑ e ∈ leafE, (x v0 e.1 + x v0 e.2) =
      ((n : ℝ) - 2) * ∑ i ∈ leaves, x v0 i := by
    have h1 : ∑ e ∈ leafE, (x v0 e.1 + x v0 e.2) =
        ∑ i ∈ leaves, ∑ e ∈ leafE, if i = e.1 ∨ i = e.2 then x v0 i else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      have h1L : e.1 ∈ leaves := (Finset.mem_filter.mp he).2.1
      have h2L : e.2 ∈ leaves := (Finset.mem_filter.mp he).2.2
      have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      rw [← Finset.sum_filter]
      have hpair : leaves.filter (fun i => i = e.1 ∨ i = e.2) = {e.1, e.2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl) <;> [exact ⟨h1L, Or.inl rfl⟩; exact ⟨h2L, Or.inr rfl⟩]
      rw [hpair, Finset.sum_pair hne]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdeg : (leafE.filter fun e => i = e.1 ∨ i = e.2).card = n - 2 := by
      have hbij : (leafE.filter fun e => i = e.1 ∨ i = e.2).card = (leaves.erase i).card := by
        refine Finset.card_bij (fun e _ => if e.1 = i then e.2 else e.1) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, leafE, unorderedPairsIn, unorderedPairs, Finset.mem_univ,
            true_and] at he
          have hne : e.1 ≠ e.2 := ne_of_lt he.1.1
          rcases he.2 with rfl | rfl
          · simp [Finset.mem_erase, hne.symm, he.1.2.2]
          · simp [Finset.mem_erase, hne, he.1.2.1]
        · intro e₁ he₁ e₂ he₂ hEq
          simp only [Finset.mem_filter, leafE, unorderedPairsIn, unorderedPairs, Finset.mem_univ,
            true_and] at he₁ he₂
          have hlt1 := he₁.1.1; have hlt2 := he₂.1.1
          rcases he₁.2 with h1 | h1 <;> rcases he₂.2 with h2 | h2
          · rw [ite_of_pos h1.symm, ite_of_pos h2.symm] at hEq
            exact Prod.ext (h1.symm.trans h2) hEq
          · have hne2 : e₂.1 ≠ i := h2 ▸ ne_of_lt hlt2
            rw [ite_of_pos h1.symm, ite_of_neg hne2] at hEq
            have ha : e₂.2 < e₁.2 := by rw [← h2, h1]; exact hlt1
            have hb : e₁.2 < e₂.2 := by rw [hEq]; exact hlt2
            exact False.elim (lt_asymm ha hb)
          · have hne1 : e₁.1 ≠ i := h1 ▸ ne_of_lt hlt1
            rw [ite_of_neg hne1, ite_of_pos h2.symm] at hEq
            have ha : e₁.2 < e₂.2 := by rw [← h1, h2]; exact hlt2
            have hb : e₂.2 < e₁.2 := by rw [← hEq]; exact hlt1
            exact False.elim (lt_asymm ha hb)
          · have hne1 : e₁.1 ≠ i := h1 ▸ ne_of_lt hlt1
            have hne2 : e₂.1 ≠ i := h2 ▸ ne_of_lt hlt2
            rw [ite_of_neg hne1, ite_of_neg hne2] at hEq
            exact Prod.ext hEq (h1.symm.trans h2)
        · intro j hj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjL : j ∈ leaves := (Finset.mem_erase.mp hj).2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨(j, i), by simp [leafE, unorderedPairsIn, unorderedPairs, hlt, hjL, hi],
              by simp [hne]⟩
          · refine ⟨(i, j), by simp [leafE, unorderedPairsIn, unorderedPairs, hgt, hjL, hi],
              by simp⟩
      rw [hbij, Finset.card_erase_of_mem hi, hleaves_card]; omega
    rw [hdeg, Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  have hleafE_card : 2 * leafE.card = (n - 1) * (n - 2) := by
    have hp := two_mul_clusterPairs_eq (starGraph n) leaves
    have hsp : clusterPlusEdges (starGraph n) leaves + clusterMinusEdges (starGraph n) leaves =
        leafE.card := by
      unfold clusterPlusEdges clusterMinusEdges leafE unorderedPairsIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
        cases (starGraph n).plus e.1 e.2 <;> tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2.2] at h2; cases h2.2.2.2
    rw [hsp, hleaves_card] at hp
    have h12 : n - 1 - 1 = n - 2 := by omega
    rwa [h12] at hp
  have hleafE_R : (leafE.card : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
    have hR : 2 * (leafE.card : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast hleafE_card
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hR
    push_cast at hR; linarith
  have hnm2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnm2_ge1 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hminus_nn : 0 ≤ ∑ e ∈ leafE, (1 - x e.1 e.2) :=
    Finset.sum_nonneg fun e _ => sub_nonneg.mpr (hx.le_one _ _)
  rw [Finset.sum_add_distrib, hstar_cnt, hleafE_R] at htri_sum
  have hcomb : ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 ≤
      ((n : ℝ) - 2) * ((∑ i ∈ leaves, x v0 i) + ∑ e ∈ leafE, (1 - x e.1 e.2)) := by
    nlinarith
  nlinarith

/-- **Exact `+`-Star Pairwise-LP Integrality Gap `2 - 2 / (n - 1)` (`starGraph_integrality_gap_eq`):**
For every `n ≥ 3`, `OPT_int(K_{1, n-1}) / OPT_PairwiseLP(K_{1, n-1}) = 2 - 2 / (n - 1)`. -/
theorem starGraph_integrality_gap_eq {n : ℕ} (hn : 3 ≤ n) :
    ((optDisagree (starGraph n) : ℝ)) / pairwiseLPVal (starGraph n) (starHalfLP (n := n)) =
      2 - 2 / ((n : ℝ) - 1) := by
  rw [starGraph_optDisagree hn, (starGraph_pairwiseLP_opt hn).2.1,
    Nat.cast_sub (by omega : 2 ≤ n)]
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  push_cast
  field_simp [hpos.ne']
  ring

/-- Exponential-size Cluster LP feasibility (`z : Finset (Fin n) → ℝ`): nonnegative weights over all
subsets `S ⊆ Fin n` covering every vertex with total fractional weight `1`. -/
structure ClusterLPFeasible {n : ℕ} (z : Finset (Fin n) → ℝ) : Prop where
  -- Nonnegativity of every cluster weight `z S ≥ 0`.
  nonneg : ∀ S : Finset (Fin n), 0 ≤ z S
  -- Every vertex is fractionally covered to exact total weight `1`.
  cover : ∀ v : Fin n, ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => v ∈ S), z S = 1

/-- Cluster LP objective value: internal `-`-edges inside each cluster `S` plus half of each
`+`-edge crossing the boundary of `S` (so every cut `+`-edge is counted `1/2 + 1/2 = 1`). -/
noncomputable def clusterLPVal {n : ℕ} (G : SignedCompleteGraph n) (z : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), z S *
    ((clusterMinusEdges G S : ℝ) +
      (1 / 2 : ℝ) * (((unorderedPairs n).filter fun e =>
        G.plus e.1 e.2 = true ∧ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card : ℝ))

/-- **Polyhedral Separation: Exponential-Size Cluster LP is EXACT on `K_{1, n-1}`
(`starGraph_clusterLP_exact`):**
For every `n ≥ 3` and every feasible Cluster LP solution `z`,
**`(n - 2 : ℝ) = optDisagree (starGraph n) ≤ clusterLPVal (starGraph n) z`**, and this bound is
attained by the integral optimal clustering — proving `OPT_ClusterLP = OPT_int = n - 2` (`gap = 1`)
in sharp contrast to `OPT_PairwiseLP = (n - 1) / 2` (`gap = 2 - 2 / (n - 1)`)! -/
theorem starGraph_clusterLP_exact {n : ℕ} (hn : 3 ≤ n) :
    (∀ z : Finset (Fin n) → ℝ, ClusterLPFeasible z →
      ((optDisagree (starGraph n) : ℝ)) ≤ clusterLPVal (starGraph n) z) ∧
    (∃ z : Finset (Fin n) → ℝ, ClusterLPFeasible z ∧
      clusterLPVal (starGraph n) z = (optDisagree (starGraph n) : ℝ)) := by
  have hn0 : 0 < n := by omega
  let v0 : Fin n := ⟨0, hn0⟩
  let leaves : Finset (Fin n) := Finset.univ.erase v0
  have hleaves_card : leaves.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  -- Exact boundary `+`-edge count of any subset `S` in `K_{1, n-1}`:
  -- - If `v0 ∈ S`: cut `+`-edges = `|leaves \ S| = (n - 1) - (|S| - 1)`!
  -- - If `v0 ∉ S`: cut `+`-edges = `|S|`!
  have hcut_eq : ∀ S : Finset (Fin n),
      (((unorderedPairs n).filter fun e =>
        (starGraph n).plus e.1 e.2 = true ∧ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card : ℝ) =
        if v0 ∈ S then ((n : ℝ) - 1) - ((S.card : ℝ) - 1) else (S.card : ℝ) := by
    intro S
    by_cases h0 : v0 ∈ S
    · rw [ite_of_pos h0]
      have hbij : ((unorderedPairs n).filter fun e =>
          (starGraph n).plus e.1 e.2 = true ∧
            ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card = (leaves \ S).card := by
        refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
        · intro e he
          rw [Finset.mem_filter, unorderedPairs, Finset.mem_filter] at he
          have hlt : e.1 < e.2 := he.1.2
          have h10 : e.1 = v0 := by
            have hltv : e.1.val < e.2.val := hlt
            rcases Bool.or_eq_true_iff.mp he.2.1 with h | h
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact Fin.ext h.1
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
          have h2ne : e.2 ≠ v0 := by rw [← h10]; exact ne_of_gt hlt
          have h2nS : e.2 ∉ S := by
            rcases he.2.2 with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · rw [h10] at h; exact absurd h0 h
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2ne, Finset.mem_univ _⟩, h2nS⟩
        · intro e₁ he₁ e₂ he₂ h2eq
          rw [Finset.mem_filter, unorderedPairs, Finset.mem_filter] at he₁ he₂
          have ha : e₁.1 = v0 := by
            have hlt : e₁.1.val < e₁.2.val := he₁.1.2
            rcases Bool.or_eq_true_iff.mp he₁.2.1 with h | h
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact Fin.ext h.1
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
          have hb : e₂.1 = v0 := by
            have hlt : e₂.1.val < e₂.2.val := he₂.1.2
            rcases Bool.or_eq_true_iff.mp he₂.2.1 with h | h
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact Fin.ext h.1
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
          exact Prod.ext (ha.trans hb.symm) h2eq
        · intro i hi
          rcases Finset.mem_sdiff.mp hi with ⟨hiL, hinS⟩
          have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hiL).1 (Fin.ext h)
          refine ⟨(v0, i), ?_, rfl⟩
          rw [Finset.mem_filter, unorderedPairs, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, by change 0 < i.val; omega⟩,
            by simp [starGraph, v0, hi0, bne], Or.inl ⟨h0, hinS⟩⟩
      rw [hbij]
      have hcard_sd : (leaves \ S).card + (S.card - 1) = n - 1 := by
        have h1 : leaves \ S = leaves \ (S.erase v0) := by
          ext x; simp only [Finset.mem_sdiff, leaves, Finset.mem_erase, Finset.mem_univ]
          by_cases hx : x = v0 <;> simp [hx]
        have hsub : S.erase v0 ⊆ leaves := fun x hx =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
        rw [h1, Finset.card_sdiff_of_subset hsub, hleaves_card, Finset.card_erase_of_mem h0]
        have : S.card - 1 ≤ n - 1 := by have := Finset.card_le_univ S; simp at this; omega
        omega
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v0, h0⟩
      have hR : ((leaves \ S).card : ℝ) + ((S.card - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_sd
      rw [Nat.cast_sub hS1, Nat.cast_sub (by omega : 1 ≤ n)] at hR
      push_cast at hR; linarith
    · rw [ite_of_neg h0]
      have hbij : ((unorderedPairs n).filter fun e =>
          (starGraph n).plus e.1 e.2 = true ∧
            ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card = S.card := by
        refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
        · intro e he
          rw [Finset.mem_filter, unorderedPairs, Finset.mem_filter] at he
          have h10 : e.1 = v0 := by
            have hlt : e.1.val < e.2.val := he.1.2
            rcases Bool.or_eq_true_iff.mp he.2.1 with h | h
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact Fin.ext h.1
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
          rcases he.2.2 with ⟨h, _⟩ | ⟨_, h⟩
          · rw [h10] at h; exact absurd h h0
          · exact h
        · intro e₁ he₁ e₂ he₂ h2eq
          rw [Finset.mem_filter, unorderedPairs, Finset.mem_filter] at he₁ he₂
          have ha : e₁.1 = v0 := by
            have hlt : e₁.1.val < e₁.2.val := he₁.1.2
            rcases Bool.or_eq_true_iff.mp he₁.2.1 with h | h
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact Fin.ext h.1
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
          have hb : e₂.1 = v0 := by
            have hlt : e₂.1.val < e₂.2.val := he₂.1.2
            rcases Bool.or_eq_true_iff.mp he₂.2.1 with h | h
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact Fin.ext h.1
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
          exact Prod.ext (ha.trans hb.symm) h2eq
        · intro i hi
          have hi0 : i.val ≠ 0 := fun h => h0 ((Fin.ext h : i = v0) ▸ hi)
          refine ⟨(v0, i), ?_, rfl⟩
          rw [Finset.mem_filter, unorderedPairs, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, by change 0 < i.val; omega⟩,
            by simp [starGraph, v0, hi0, bne], Or.inr ⟨h0, hi⟩⟩
      rw [hbij]
  -- Exact internal `-`-edge count of any subset `S` in `K_{1, n-1}`:
  -- if `v0 ∈ S`, `(|S| - 1) * (|S| - 2) / 2`!
  have hminus_eq : ∀ S : Finset (Fin n), v0 ∈ S →
      2 * (clusterMinusEdges (starGraph n) S : ℝ) = ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) := by
    intro S h0
    let L := S.erase v0
    have hLcard : L.card = S.card - 1 := Finset.card_erase_of_mem h0
    have heq : clusterMinusEdges (starGraph n) S = (unorderedPairsIn L).card := by
      unfold clusterMinusEdges unorderedPairsIn
      congr 1; ext e
      simp only [Finset.mem_filter, L, Finset.mem_erase]
      constructor
      · rintro ⟨heU, h1, h2, hpl⟩
        have h1ne : e.1 ≠ v0 := by
          intro h
          have h2ne : e.2.val ≠ 0 := by
            have hlt : e.1 < e.2 := (Finset.mem_filter.mp heU).2
            rw [h] at hlt; change 0 < e.2.val at hlt; omega
          rw [h] at hpl; simp [starGraph, v0, h2ne, bne] at hpl
        have h2ne : e.2 ≠ v0 := by
          intro h; have hlt : e.1 < e.2 := (Finset.mem_filter.mp heU).2
          rw [h] at hlt; have hltv : e.1.val < 0 := hlt; omega
        exact ⟨heU, ⟨h1ne, h1⟩, ⟨h2ne, h2⟩⟩
      · rintro ⟨heU, ⟨h1ne, h1⟩, ⟨h2ne, h2⟩⟩
        have h10 : e.1.val ≠ 0 := fun h => h1ne (Fin.ext h)
        have h20 : e.2.val ≠ 0 := fun h => h2ne (Fin.ext h)
        exact ⟨heU, h1, h2, by simp [starGraph, h10, h20]⟩
    have h2 := two_mul_clusterPairs_eq (starGraph n) L
    have hsp : clusterPlusEdges (starGraph n) L + clusterMinusEdges (starGraph n) L =
        (unorderedPairsIn L).card := by
      unfold clusterPlusEdges clusterMinusEdges unorderedPairsIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
        cases (starGraph n).plus e.1 e.2 <;> tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2.2] at h2; cases h2.2.2.2
    rw [heq, ← hsp]
    have hR : 2 * ((clusterPlusEdges (starGraph n) L + clusterMinusEdges (starGraph n) L : ℕ) : ℝ) =
        ((L.card * (L.card - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [hR, hLcard]
    have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v0, h0⟩
    cases hSc : S.card with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp
      | succ k =>
        have hk1 : k + 1 + 1 - 1 = k + 1 := by omega
        have hk2 : k + 1 - 1 = k := by omega
        rw [hk1, hk2]; push_cast; ring
  constructor
  · intro z hz
    rw [starGraph_optDisagree hn, Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    unfold clusterLPVal
    -- Let `k(S) := (S \ {v0}).card`. Then `∑_S z_S * k(S) = ∑_{i ∈ leaves} ∑_{S ∋ i} z_S = n - 1`.
    -- Compare `neg(S) + (1/2) cut(S)` against `(if v0 ∈ S then (n - 3)/2 else 0) + (1/2) * k(S)`:
    -- - If `v0 ∉ S`, then `neg(S) + (1/2) |S| ≥ (1/2) k(S)`.
    -- - If `v0 ∈ S` (`k = |S| - 1`), the difference equals `(k - 1)(k - 2) / 2 ≥ 0` for all `k ∈ ℕ`.
    -- Summing over `S` yields `clusterLPVal ≥ (n - 3)/2 + (n - 1)/2 = n - 2`.
    have hsum_k :
        ∑ S : Finset (Fin n), z S * ((S.erase v0).card : ℝ) = (n : ℝ) - 1 := by
      have h1 : ∀ S : Finset (Fin n),
          z S * ((S.erase v0).card : ℝ) = ∑ i ∈ leaves, if i ∈ S then z S else 0 := by
        intro S
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have heq : leaves.filter (fun i => i ∈ S) = S.erase v0 := by
          ext i; simp [leaves, Finset.mem_erase, and_comm]
        rw [heq]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hcov : ∀ i ∈ leaves, ∑ S : Finset (Fin n), (if i ∈ S then z S else 0) = 1 := by
        intro i _
        rw [← Finset.sum_filter]
        exact hz.cover i
      rw [Finset.sum_congr rfl hcov, Finset.sum_const, hleaves_card, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; rfl
    have hsum_v0 : ∑ S : Finset (Fin n), (if v0 ∈ S then z S else 0) = 1 := by
      rw [← Finset.sum_filter]; exact hz.cover v0
    have hpt : ∀ S : Finset (Fin n),
        (if v0 ∈ S then z S * (((n : ℝ) - 3) / 2) else 0) + (1 / 2 : ℝ) * (z S * ((S.erase v0).card : ℝ)) ≤
        z S * ((clusterMinusEdges (starGraph n) S : ℝ) +
          (1 / 2 : ℝ) * (((unorderedPairs n).filter fun e =>
            (starGraph n).plus e.1 e.2 = true ∧ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card : ℝ)) := by
      intro S
      rw [hcut_eq S]
      have hzS := hz.nonneg S
      by_cases h0 : v0 ∈ S
      · rw [ite_of_pos h0, ite_of_pos h0]
        have hm := hminus_eq S h0
        have hSc : ((S.erase v0).card : ℝ) = (S.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem h0, Nat.cast_sub (Finset.card_pos.mpr ⟨v0, h0⟩)]; simp
        rw [hSc]
        -- `(k - 1)(k - 2) ≥ 0` for `k = S.card - 1 : ℕ`!
        have hk_int : (0 : ℝ) ≤ ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3) := by
          have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v0, h0⟩
          cases hSc' : S.card with
          | zero => omega
          | succ m =>
            cases m with
            | zero => norm_num
            | succ k' =>
              cases k' with
              | zero => norm_num
              | succ k'' =>
                have : (3 : ℝ) ≤ (k'' + 3 : ℕ) := by exact_mod_cast (show 3 ≤ k'' + 3 by omega)
                push_cast at this ⊢; nlinarith
        nlinarith
      · rw [ite_of_neg h0, ite_of_neg h0, zero_add]
        have hSc : (S.erase v0).card = S.card := by rw [Finset.erase_eq_of_notMem h0]
        rw [hSc]
        have hm_nn : (0 : ℝ) ≤ (clusterMinusEdges (starGraph n) S : ℝ) := Nat.cast_nonneg _
        nlinarith
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Fin n)))) fun S _ => hpt S
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_k] at htot
    have hv0_fac : ∑ S : Finset (Fin n), (if v0 ∈ S then z S * (((n : ℝ) - 3) / 2) else 0) =
        ((n : ℝ) - 3) / 2 := by
      have : ∀ S : Finset (Fin n),
          (if v0 ∈ S then z S * (((n : ℝ) - 3) / 2) else 0) =
            (if v0 ∈ S then z S else 0) * (((n : ℝ) - 3) / 2) := fun S => by split_ifs <;> ring
      simp_rw [this, ← Finset.sum_mul, hsum_v0, one_mul]
    rw [hv0_fac] at htot
    linarith
  · -- Attainment by the integral optimal clustering `{{v0, v1}} ∪ {{v} | v ≥ 2}`!
    let v1 : Fin n := ⟨1, by omega⟩
    let zOpt : Finset (Fin n) → ℝ := fun S =>
      if S = {v0, v1} then 1
      else if ∃ v : Fin n, 2 ≤ v.val ∧ S = {v} then 1
      else 0
    have hfeasZ : ClusterLPFeasible zOpt :=
      { nonneg := fun S => by dsimp only [zOpt]; split_ifs <;> norm_num
        cover := fun v => by
          by_cases h2 : 2 ≤ v.val
          · have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => v ∈ S).filter
                (fun S => zOpt S ≠ 0) = {{v}} := by
              ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, zOpt]
              constructor
              · rintro ⟨hvS, hnz⟩
                split_ifs at hnz with h01 hsing
                · subst h01; simp [v0, v1] at hvS; rcases hvS with rfl | rfl <;> simp at h2
                · rcases hsing with ⟨w, _, rfl⟩
                  have : v = w := Finset.mem_singleton.mp hvS
                  subst this; rfl
                · exact absurd rfl hnz
              · rintro rfl; refine ⟨Finset.mem_singleton_self v, ?_⟩
                have hne : ({v} : Finset (Fin n)) ≠ {v0, v1} := by
                  intro h; have : v0 ∈ ({v} : Finset (Fin n)) := h ▸ by simp
                  have := Finset.mem_singleton.mp this; subst this; simp [v0] at h2
                simp [hne]; exact h2
            rw [← Finset.sum_filter_ne_zero, hfilt, Finset.sum_singleton]
            have hne : ({v} : Finset (Fin n)) ≠ {v0, v1} := by
              intro h; have : v0 ∈ ({v} : Finset (Fin n)) := h ▸ by simp
              have := Finset.mem_singleton.mp this; subst this; simp [v0] at h2
            simp [zOpt, hne]; exact h2
          · have hv01 : v = v0 ∨ v = v1 := by
              by_cases h0 : v.val = 0
              · left; exact Fin.ext h0
              · right; exact Fin.ext (by change v.val = 1; omega)
            have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => v ∈ S).filter
                (fun S => zOpt S ≠ 0) = {{v0, v1}} := by
              ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, zOpt]
              constructor
              · rintro ⟨hvS, hnz⟩
                split_ifs at hnz with h01 hsing
                · exact h01
                · rcases hsing with ⟨w, hw2, rfl⟩
                  have : v = w := Finset.mem_singleton.mp hvS
                  subst this; omega
                · exact absurd rfl hnz
              · rintro rfl
                refine ⟨by rcases hv01 with rfl | rfl <;> simp, by simp⟩
            rw [← Finset.sum_filter_ne_zero, hfilt, Finset.sum_singleton]
            simp [zOpt] }
    refine ⟨zOpt, hfeasZ, ?_⟩
    rw [starGraph_optDisagree hn, Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    unfold clusterLPVal
    -- Sum only over the nonzero terms `{v0, v1}` and `{v}` (`v ≥ 2`)!
    let V2 : Finset (Fin n) := Finset.univ.filter fun v : Fin n => 2 ≤ v.val
    let supp : Finset (Finset (Fin n)) := insert {v0, v1} (V2.image fun v => {v})
    have hsupp : ∀ S : Finset (Fin n), S ∉ supp → zOpt S = 0 := by
      intro S hns; dsimp only [zOpt]; split_ifs with h1 h2
      · exfalso; apply hns; rw [h1]; exact Finset.mem_insert_self _ _
      · exfalso; apply hns; rcases h2 with ⟨v, hv2, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [V2, hv2]))
      · rfl
    rw [← Finset.sum_subset (Finset.subset_univ supp) (fun S _ hns => by rw [hsupp S hns, zero_mul])]
    have h01_nmem : ({v0, v1} : Finset (Fin n)) ∉ V2.image (fun v => {v}) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨v, hv, hEq⟩
      have : v0 ∈ ({v} : Finset (Fin n)) := hEq ▸ by simp
      have hv0eq := Finset.mem_singleton.mp this; subst hv0eq
      simp [V2, v0] at hv
    rw [Finset.sum_insert h01_nmem, Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    have hpair_val : zOpt {v0, v1} * ((clusterMinusEdges (starGraph n) {v0, v1} : ℝ) +
        (1 / 2 : ℝ) * (((unorderedPairs n).filter fun e =>
          (starGraph n).plus e.1 e.2 = true ∧
            ((e.1 ∈ ({v0, v1} : Finset (Fin n)) ∧ e.2 ∉ ({v0, v1} : Finset (Fin n))) ∨
             (e.1 ∉ ({v0, v1} : Finset (Fin n)) ∧ e.2 ∈ ({v0, v1} : Finset (Fin n))))).card : ℝ)) =
        ((n : ℝ) - 2) / 2 := by
      rw [hcut_eq {v0, v1}, ite_of_pos (by simp)]
      have hc2 : ({v0, v1} : Finset (Fin n)).card = 2 :=
        Finset.card_pair (by intro h; have := congrArg Fin.val h; simp [v0, v1] at this)
      have hm0 := hminus_eq {v0, v1} (by simp)
      rw [hc2] at hm0 ⊢
      have hz1 : zOpt {v0, v1} = 1 := by simp [zOpt]
      rw [hz1]; push_cast at hm0 ⊢; linarith
    have hsing_val : ∀ v ∈ V2,
        zOpt {v} * ((clusterMinusEdges (starGraph n) {v} : ℝ) +
          (1 / 2 : ℝ) * (((unorderedPairs n).filter fun e =>
            (starGraph n).plus e.1 e.2 = true ∧
              ((e.1 ∈ ({v} : Finset (Fin n)) ∧ e.2 ∉ ({v} : Finset (Fin n))) ∨
               (e.1 ∉ ({v} : Finset (Fin n)) ∧ e.2 ∈ ({v} : Finset (Fin n))))).card : ℝ)) =
          1 / 2 := by
      intro v hv
      have hv2 : 2 ≤ v.val := (Finset.mem_filter.mp hv).2
      have hvne0 : v0 ∉ ({v} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]; intro h; subst h; simp [v0] at hv2
      have hne01 : ({v} : Finset (Fin n)) ≠ {v0, v1} := fun h => hvne0 (h ▸ by simp)
      have hz1 : zOpt {v} = 1 := by simp [zOpt, hne01]; exact hv2
      have hm0 : clusterMinusEdges (starGraph n) {v} = 0 := by
        have hp := two_mul_clusterPairs_eq (starGraph n) {v}; simp at hp; omega
      rw [hcut_eq {v}, ite_of_neg hvne0, hz1, hm0]; simp
    have hV2_card : V2.card = n - 2 := by
      have hun : V2 ∪ {v0, v1} = Finset.univ := by
        ext x; simp only [V2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, v0, v1, iff_true]
        by_cases h2 : 2 ≤ x.val
        · exact Or.inl h2
        · right; by_cases h0 : x.val = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (by change x.val = 1; omega)
      have hd : Disjoint V2 {v0, v1} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [V2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, v0, v1] at hx1 hx2
        rcases hx2 with rfl | rfl <;> simp at hx1
      have hc2 : ({v0, v1} : Finset (Fin n)).card = 2 :=
        Finset.card_pair (by intro h; have := congrArg Fin.val h; simp [v0, v1] at this)
      have := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hd, hc2, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [hpair_val, Finset.sum_congr rfl hsing_val, Finset.sum_const, hV2_card, nsmul_eq_mul,
      Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast; ring

/-- **Collapse to `0` When Triangle Inequality (Metricity) is Dropped (`starGraph_nonmetric_lp_zero`):**
Without the triangle inequality, setting `x(0, i) = 0` (`+`-edges) and `x(i, j) = 1` (`-`-edges)
satisfies `NonMetricLPFeasible` with exact objective **`pairwiseLPVal (starGraph n) x = 0`**
(unbounded integrality gap for all `n ≥ 3` since `optDisagree (starGraph n) = n - 2 ≥ 1`)! -/
theorem starGraph_nonmetric_lp_zero {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : Fin n → Fin n → ℝ,
      NonMetricLPFeasible x ∧
      pairwiseLPVal (starGraph n) x = 0 ∧
      1 ≤ optDisagree (starGraph n) := by
  let x : Fin n → Fin n → ℝ := fun u v =>
    if u = v then 0 else if (starGraph n).plus u v then 0 else 1
  refine ⟨x, ?_, ?_, by rw [starGraph_optDisagree hn]; omega⟩
  · exact
      { nonneg := fun u v => by dsimp only [x]; split_ifs <;> norm_num
        le_one := fun u v => by dsimp only [x]; split_ifs <;> norm_num
        diag := fun u => by simp [x]
        symm := fun u v => by
          dsimp only [x]; by_cases h : u = v
          · subst h; simp
          · simp [h, Ne.symm h, (starGraph n).plus_symm] }
  · unfold pairwiseLPVal lpBudget
    apply Finset.sum_eq_zero; intro e he
    have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    unfold lpEdgeCost; dsimp only [x]
    cases (starGraph n).plus e.1 e.2 <;> simp [hne]

/-- Machine-checked rational witness for the `+`-star `K_{1, n-1}` polyhedral separation at `n = 11`:
`OPT_int = OPT_ClusterLP = 9`, `OPT_PairwiseLP = 5`, ratio `9 / 5 = 2 - 2 / 10`. -/
theorem witness_acn08_star_gap_n11 :
    optDisagree (starGraph 11) = 9 ∧
    pairwiseLPVal (starGraph 11) (starHalfLP (n := 11)) = 5 ∧
    ((optDisagree (starGraph 11) : ℝ)) / pairwiseLPVal (starGraph 11) (starHalfLP (n := 11)) =
      9 / 5 := by
  refine ⟨starGraph_optDisagree (by decide), ?_, ?_⟩
  · rw [(starGraph_pairwiseLP_opt (by decide)).2.1]; norm_num
  · rw [starGraph_integrality_gap_eq (by decide)]; norm_num

end PNP.ACN08KwikClusterAndTriangleLPGapCore

