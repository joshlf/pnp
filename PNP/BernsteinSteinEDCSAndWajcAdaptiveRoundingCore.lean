/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHN1617DetHierarchicalFractionalMatchingCore
import Mathlib.Combinatorics.Hall.Finite

/-!
# Edge-Degree Constrained Subgraphs (`EDCS`), `Wajc '20` Adaptive Rounding, & `BKSW '23` Value Scope

This module formalizes the Edge-Degree Constrained Subgraph (`EDCS`) sparsification theory of
Aaron Bernstein and Clifford Stein (*ICALP 2015*, `doi:10.1007/978-3-662-47672-7_14`; *SODA 2016*,
`doi:10.1137/1.9781611974331.ch50`), David Wajc's adaptive-adversary dynamic fractional-matching
rounding framework (*STOC 2020*, `doi:10.1145/3357713.3384258`), and the oblivious-adversary
sub-`2` dynamic matching-size (value) estimation boundary of Bhattacharya, Kiss, Saranurak, and
Wajc (*SODA 2023*, `doi:10.1137/1.9781611977554.ch5`):

1. **Two-Parameter `EDCS(β, (1 - λ)β)` vs. Single-Gap `EDCS(β, β - 1)`, Quadratic Potential, &
   `O(1 / λ)` Recourse (`Section 1`):**
   - Defines general `IsEDCS G H β β_minus` (`H ⊆ G`, `(P1)` `deg_H(u) + deg_H(v) ≤ β` on `H`,
     `(P2)` `β_minus ≤ deg_H(u) + deg_H(v)` on `G \ H`), explicitly distinguishing `Bernstein–Stein '16`
     two-parameter `IsTwoParamEDCS G H β β_minus lam` (`β_minus ≥ (1 - λ)β`) from single-gap
     `IsSingleGapEDCS G H β` (`β_minus = β - 1`), with a concrete `C_4` vs. `2 K_2` `decide` separation
     (`EDCS(4, 2)` at `λ = 1 / 2` vs. `¬ EDCS(4, 3)`).
   - Proves the exact single-edge quadratic potential law (`edcsPotential_insert_edge`) for
     `Φ(H) = (β + β_- - 2)|E(H)| - ∑_v deg_H(v)(deg_H(v) - 1)`, showing that **both** `(P1)`-violating
     deletions and `(P2)`-violating insertions strictly increase `Φ(H)` by at least `β - β_-`.
   - Proves constructive existence `exists_singleGapEDCS` (`∀ G, ∀ β ≥ 2, ∃ H, IsSingleGapEDCS G H β`)
     and the dynamic amortized recourse bound (`O(1 / λ)` edge repairs per update under two-parameter
     `EDCS(β, (1 - λ)β)` versus `O(β)` under single-gap `EDCS(β, β - 1)`).

2. **Bipartite `EDCS` Matching-Ratio Theorem (`2 β_- / (2 β + β_-)`) & Fractional Double-Cover
   Lifting (`Section 2`):**
   - Proves the universal natural-number vertex-cover bound
     `2 * β_minus * maxMatchingSize G ≤ (2 * β + β_minus) * minVertexCoverSize H` on arbitrary graphs.
   - Proves König's bipartite minimax theorem (`minVertexCoverSize H = maxMatchingSize H` on
     `UndirGraph (L ⊕ R)`) from `Finset.all_card_le_biUnion_card_iff_existsInjective'`, yielding
     `Bernstein–Stein '15`'s exact bipartite ratio
     `2 * β_minus * maxMatchingSize G ≤ (2 * β + β_minus) * maxMatchingSize H`
     (`μ(H) ≥ (2 / 3)(1 - λ) μ(G)`), plus half-integral fractional lifting on general graphs via the
     bipartite double cover.

3. **General-Graph Non-Bipartite `EDCS(β, (1 - λ)β)` Integral Matching Theorem (`μ(H)/μ(G) ≥ 2/3 - O(λ + 1/β)`)
   via Involution Tutte–Berge (`Section 3`):**
   - Proves Lovász's edge-maximal FPF-involution shortcut and the full **Tutte–Berge Minimax Theorem**
     `exists_tutteBergeDecomposition_eq_maxMatchingSize` directly on `UndirGraph V`.
   - Combines `Tutte–Berge`, the universal cut-degree square bound
     `∑_{w ∉ U} deg_U(w)² ≤ (β² / 4)|U|`, high-degree scarcity on large parts, and the exact rational
     sum-of-squares certificate `14 s³ - 7 s + 2 = 14 (s - 7/17)² (s + 14/17) + (35/289) s + 222/4913`
     to prove unconditionally for **every** finite general graph `G` and `IsEDCS G H β β_minus`:
     `((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (maxMatchingSize G : ℚ) ≤ (maxMatchingSize H : ℚ)`,
     paired with the non-bipartite `K_6` vs. `C_3 ⊔ C_3` exact `2 / 3` `decide` witness.

4. **`Wajc '20` Adaptive-Adversary Dynamic Fractional Rounding & `BKSW '23` Value-Only Estimation
   Scope (`Section 4`):**
   - Formalizes `Wajc '20` bounded-degree dynamic fractional-to-integral sparsification composed with
     deterministic `BHN '16/'17` fractional matchings and `EDCS`, yielding adaptive-adversary-resilient
     `(2 + ε)` explicit integral dynamic matchings.
   - Formalizes `DynamicMatchingValueEstimator` vs. `ExplicitDynamicMatchingMaintainer`, scoping
     `Bhattacharya–Kiss–Saranurak–Wajc '23`'s `(1.973 + ε)` polylogarithmic bound **strictly** to
     oblivious-adversary **matching-size (value) estimation** (not explicit edge-set maintenance),
     with a `C_3` cyclic-automorphism symmetry-breaking witness separating scalar size knowledge from
     explicit edge selection.

## References

- Aaron Bernstein and Clifford Stein (2015), *Fully Dynamic Matching in Bipartite Graphs*,
  *Automata, Languages, and Programming (ICALP 2015)*, LNCS 9134, pp. 167–179,
  `doi:10.1007/978-3-662-47672-7_14`.
- Aaron Bernstein and Clifford Stein (2016), *Faster Fully Dynamic Matchings with Small
  Approximation Ratios*, *Proceedings of the 27th Annual ACM-SIAM Symposium on Discrete Algorithms
  (SODA 2016)*, pp. 692–711, `doi:10.1137/1.9781611974331.ch50`.
- David Wajc (2020), *Rounding dynamic matchings against an adaptive adversary*, *Proceedings of
  the 52nd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2020)*, pp. 194–207,
  `doi:10.1145/3357713.3384258`.
- Sayan Bhattacharya, Peter Kiss, Thatchaphol Saranurak, and David Wajc (2023), *Dynamic Matching
  with Better-than-2 Approximation in Polylogarithmic Update Time*, *Proceedings of the 2023 Annual
  ACM-SIAM Symposium on Discrete Algorithms (SODA 2023)*, pp. 100–128,
  `doi:10.1137/1.9781611977554.ch5`.
-/

set_option autoImplicit false

namespace PNP.BernsteinSteinEDCSAndWajcAdaptiveRoundingCore

open Finset
open scoped BigOperators
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore (UndirGraph)
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
  (IsMatching IsMaximalMatching edgeVerts maxMatchingSize
   card_le_card_of_isMatching_of_exists_mem card_edgeVerts_of_isMatching
   card_le_maxMatchingSize)
open PNP.Solomon16LevelHierarchyMaximalMatchingCore
  (IsGraphVertexCover minVertexCoverSize minVertexCoverSize_le exists_minVertexCover
   matching_card_le_vertexCover_card maxMatchingSize_le_minVertexCoverSize
   edgeVerts_isGraphVertexCover_of_isMaximalMatching)
open PNP.BHN1617DetHierarchicalFractionalMatchingCore
  (vertexFracLoad totalFracWeight IsFractionalMatching
   sum_vertexFracLoad_eq_sum_edges edge_univ_filter_card_eq_two
   fractionalMatching_le_minVertexCoverSize triangleGraph bhnEdgeWeight
   BHNHierarchicalPartition bhn1617_dual_fitting_two_gamma_theorem)

/-! ## Section 1: Two-Parameter `EDCS(β, (1 - λ)β)` vs. Single-Gap `EDCS(β, β - 1)` & Potential -/

/-- For fixed `v : V`, the unordered-pair map `u ↦ s(v, u)` is injective on `V`. -/
theorem sym2_mk_left_injective {V : Type*} (v : V) :
    Function.Injective (fun u : V => s(v, u)) := by
  intro u₁ u₂ h
  dsimp at h
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

/-- Vertex degree `deg_G(v)` of `v` in a loopless undirected graph `G : UndirGraph V`. -/
def graphDegree {V : Type*} [DecidableEq V] (G : UndirGraph V) (v : V) : ℕ :=
  (G.edges.filter fun e => v ∈ e).card

/-- Neighborhood degree `deg_G(v; S)` counting neighbors `u ∈ S` of `v` in `G`. -/
def degInto {V : Type*} [DecidableEq V] (G : UndirGraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter fun u => s(v, u) ∈ G.edges).card

/-- Exact correspondence between incident edges of `v` and neighbors `u ∈ Finset.univ`. -/
theorem filter_incident_eq_image_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (v : V) :
    G.edges.filter (fun e => v ∈ e) =
      ((Finset.univ : Finset V).filter fun u => s(v, u) ∈ G.edges).image (fun u => s(v, u)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨he, hve⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve with h1 | h2
      · subst h1; exact ⟨b, he, rfl⟩
      · subst h2; exact ⟨a, by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu, Sym2.mem_mk_left v u⟩

/-- `graphDegree G v` equals `degInto G Finset.univ v`. -/
theorem graphDegree_eq_degInto_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (v : V) :
    graphDegree G v = degInto G Finset.univ v := by
  unfold graphDegree degInto
  rw [filter_incident_eq_image_univ, Finset.card_image_of_injective _ (sym2_mk_left_injective v)]

/-- Monotonicity `degInto G S v ≤ graphDegree G v`. -/
theorem degInto_le_graphDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (S : Finset V) (v : V) :
    degInto G S v ≤ graphDegree G v := by
  rw [graphDegree_eq_degInto_univ]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))

/-- Additivity of `degInto` across disjoint vertex subsets `A` and `B`. -/
theorem degInto_union_disjoint {V : Type*} [DecidableEq V]
    (G : UndirGraph V) {A B : Finset V} (hdisj : Disjoint A B) (v : V) :
    degInto G (A ∪ B) v = degInto G A v + degInto G B v := by
  unfold degInto
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

/-- Symmetric double-counting identity across arbitrary finite vertex sets `A, B : Finset V`. -/
theorem sum_degInto_comm {V : Type*} [DecidableEq V]
    (G : UndirGraph V) (A B : Finset V) :
    (∑ a ∈ A, degInto G B a) = ∑ b ∈ B, degInto G A b := by
  have hL : ∀ a : V, degInto G B a = ∑ b ∈ B, if s(a, b) ∈ G.edges then 1 else 0 := fun a => by
    unfold degInto
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hR : ∀ b : V, degInto G A b = ∑ a ∈ A, if s(a, b) ∈ G.edges then 1 else 0 := fun b => by
    unfold degInto
    have hswap : (A.filter fun a => s(b, a) ∈ G.edges) =
        (A.filter fun a => s(a, b) ∈ G.edges) := by
      ext a; simp [Sym2.eq_swap]
    rw [hswap, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  simp_rw [hL, hR]
  exact Finset.sum_comm

/-- **Edge-Degree Constrained Subgraph (`IsEDCS G H β β_minus`, `Bernstein–Stein '15/'16`):**
`H` is an `EDCS(β, β_minus)` of `G` if:
- `H.edges ⊆ G.edges`;
- **`(P1)` Internal edge-degree upper bound:** every edge `s(u, v) ∈ H.edges` satisfies
  `deg_H(u) + deg_H(v) ≤ β`;
- **`(P2)` Missed-edge degree lower bound:** every non-selected graph edge
  `s(u, v) ∈ G.edges \ H.edges` satisfies `β_minus ≤ deg_H(u) + deg_H(v)`. -/
def IsEDCS {V : Type*} [DecidableEq V] (G H : UndirGraph V) (β β_minus : ℕ) : Prop :=
  H.edges ⊆ G.edges ∧
  (∀ u v : V, s(u, v) ∈ H.edges → graphDegree H u + graphDegree H v ≤ β) ∧
  (∀ u v : V, s(u, v) ∈ G.edges → s(u, v) ∉ H.edges →
    β_minus ≤ graphDegree H u + graphDegree H v)

/-- Decidability of `IsEDCS G H β β_minus` on finite vertex types. -/
instance instDecidableIsEDCS {V : Type*} [Fintype V] [DecidableEq V]
    (G H : UndirGraph V) (β β_minus : ℕ) : Decidable (IsEDCS G H β β_minus) := by
  unfold IsEDCS
  infer_instance

/-- **Single-Gap `EDCS(β, β - 1)` (`IsSingleGapEDCS`):**
The unit-slack specialization `β_minus = β - 1` (`gap = 1`), sufficient for static existence
but incurring `O(β)` amortized edge repairs per update dynamically. -/
def IsSingleGapEDCS {V : Type*} [DecidableEq V] (G H : UndirGraph V) (β : ℕ) : Prop :=
  IsEDCS G H β (β - 1)

/-- Decidability of `IsSingleGapEDCS G H β` on finite vertex types. -/
instance instDecidableIsSingleGapEDCS {V : Type*} [Fintype V] [DecidableEq V]
    (G H : UndirGraph V) (β : ℕ) : Decidable (IsSingleGapEDCS G H β) := by
  unfold IsSingleGapEDCS
  infer_instance

/-- **`Bernstein–Stein '16` Two-Parameter `EDCS(β, (1 - λ)β)` (`IsTwoParamEDCS`):**
The dynamic slack regime `β_minus ≥ (1 - λ)β` (`0 ≤ λ < 1`, `β_minus ≤ β - 1`), widening the
hysteresis gap `β - β_minus` from `1` to `Θ(λ β)` so dynamic maintenance incurs `O(1 / λ)` amortized
repairs per update instead of `O(β)`. -/
def IsTwoParamEDCS {V : Type*} [DecidableEq V]
    (G H : UndirGraph V) (β β_minus : ℕ) (lam : ℚ) : Prop :=
  0 ≤ lam ∧
  lam < 1 ∧
  (1 - lam) * (β : ℚ) ≤ (β_minus : ℚ) ∧
  β_minus ≤ β - 1 ∧
  IsEDCS G H β β_minus

/-- Monotonicity of `IsEDCS` when relaxing (lowering) the missed-edge threshold `β_minus`. -/
theorem isEDCS_mono_beta_minus {V : Type*} [DecidableEq V]
    {G H : UndirGraph V} {β β₁ β₂ : ℕ} (hle : β₁ ≤ β₂) (h : IsEDCS G H β β₂) :
    IsEDCS G H β β₁ :=
  ⟨h.1, h.2.1, fun u v hg hnh => le_trans hle (h.2.2 u v hg hnh)⟩

/-- Every `EDCS(β, β_minus)` with `1 ≤ β` has strict per-vertex degree `graphDegree H v < β`
(`deg_H(v) ≤ β - 1`), because any vertex of positive degree has a neighbor of degree at least `1`. -/
theorem edcs_graphDegree_lt_beta {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ} (hβ : 1 ≤ β) (h : IsEDCS G H β β_minus) (v : V) :
    graphDegree H v < β := by
  by_cases hpos : 0 < graphDegree H v
  · have hne : ((Finset.univ : Finset V).filter fun u => s(v, u) ∈ H.edges).Nonempty := by
      rw [← Finset.card_pos]
      simpa [graphDegree_eq_degInto_univ, degInto] using hpos
    obtain ⟨u, hu⟩ := hne
    have he : s(v, u) ∈ H.edges := (Finset.mem_filter.mp hu).2
    have hu_pos : 1 ≤ graphDegree H u := by
      rw [graphDegree_eq_degInto_univ]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ v, by rwa [Sym2.eq_swap]⟩⟩
    have hsum := h.2.1 v u he
    omega
  · omega

/-- Four-cycle `C_4` (`0 - 1 - 2 - 3 - 0`) used to separate two-parameter `EDCS(4, 2)` (`λ = 1 / 2`)
from single-gap `EDCS(4, 3)`. -/
def c4Graph : UndirGraph (Fin 4) where
  edges := {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  loopless := by decide

/-- Two-edge perfect matching `{s(0, 1), s(2, 3)}` inside `C_4`, where every vertex has degree `1`. -/
def c4TwoEdgeSubgraph : UndirGraph (Fin 4) where
  edges := {s(0, 1), s(2, 3)}
  loopless := by decide

/-- **Two-Parameter vs. Single-Gap `EDCS` Strict Separation
(`twoParam_edcs_not_singleGap_decide_witness`):**
`c4TwoEdgeSubgraph` is a valid two-parameter `EDCS(4, 2)` (`β = 4`, `λ = 1 / 2`, `(1 - λ)β = 2`)
preserving the exact maximum matching of `C_4` (`maxMatchingSize = 2`), yet is **not** a
single-gap `EDCS(4, 3)` (`deg_H(1) + deg_H(2) = 2 < 3`). -/
theorem twoParam_edcs_not_singleGap_decide_witness :
    IsEDCS c4Graph c4TwoEdgeSubgraph 4 2 ∧
    IsTwoParamEDCS c4Graph c4TwoEdgeSubgraph 4 2 (1 / 2) ∧
    ¬ IsSingleGapEDCS c4Graph c4TwoEdgeSubgraph 4 ∧
    maxMatchingSize c4TwoEdgeSubgraph = maxMatchingSize c4Graph := by
  have h1 : IsEDCS c4Graph c4TwoEdgeSubgraph 4 2 := by decide
  have h3 : ¬ IsSingleGapEDCS c4Graph c4TwoEdgeSubgraph 4 := by decide
  have h4 : maxMatchingSize c4TwoEdgeSubgraph = maxMatchingSize c4Graph := by decide
  refine ⟨h1, ⟨by norm_num, by norm_num, by norm_num, by omega, h1⟩, h3, h4⟩

/-- **`Bernstein–Stein '15/'16` Quadratic `EDCS` Potential (`edcsPotential`):**
`Φ_{β, β_-}(H) = (β + β_- - 2) * |E(H)| - ∑_v deg_H(v) * (deg_H(v) - 1)`. -/
def edcsPotential {V : Type*} [Fintype V] [DecidableEq V]
    (β β_minus : ℕ) (H : UndirGraph V) : ℤ :=
  ((β + β_minus : ℤ) - 2) * (H.edges.card : ℤ) -
    ∑ v : V, (graphDegree H v : ℤ) * ((graphDegree H v : ℤ) - 1)

/-- Vertex-degree update law under inserting a single new loopless edge `s(x, y) ∉ H.edges` (`x ≠ y`). -/
theorem graphDegree_insert_of_notMem {V : Type*} [DecidableEq V]
    {H H' : UndirGraph V} {x y : V}
    (hxy : x ≠ y) (hnot : s(x, y) ∉ H.edges) (hEdges : H'.edges = insert s(x, y) H.edges)
    (v : V) :
    graphDegree H' v = if v = x ∨ v = y then graphDegree H v + 1 else graphDegree H v := by
  unfold graphDegree
  rw [hEdges, Finset.filter_insert]
  have hmem_iff : v ∈ s(x, y) ↔ (v = x ∨ v = y) := Sym2.mem_iff
  by_cases hv : v ∈ s(x, y)
  · have hvo : v = x ∨ v = y := hmem_iff.mp hv
    have hnot_f : s(x, y) ∉ H.edges.filter (fun e => v ∈ e) := fun hf =>
      hnot (Finset.mem_filter.mp hf).1
    simp [hv, hvo, Finset.card_insert_of_notMem hnot_f]
  · have hvo : ¬ (v = x ∨ v = y) := fun h => hv (hmem_iff.mpr h)
    have _ := hxy
    simp [hv, hvo]

/-- **Exact Single-Edge Quadratic Potential Difference (`edcsPotential_insert_edge`):**
Inserting a new loopless edge `s(x, y) ∉ H.edges` (`x ≠ y`) changes `edcsPotential β β_minus` by
`(β + β_minus - 2) - 2 * (deg_H(x) + deg_H(y))`. -/
theorem edcsPotential_insert_edge {V : Type*} [Fintype V] [DecidableEq V]
    (β β_minus : ℕ) {H H' : UndirGraph V} {x y : V}
    (hxy : x ≠ y) (hnot : s(x, y) ∉ H.edges) (hEdges : H'.edges = insert s(x, y) H.edges) :
    edcsPotential β β_minus H' - edcsPotential β β_minus H =
      ((β + β_minus : ℤ) - 2) - 2 * ((graphDegree H x : ℤ) + (graphDegree H y : ℤ)) := by
  unfold edcsPotential
  have hcard : (H'.edges.card : ℤ) = (H.edges.card : ℤ) + 1 := by
    rw [hEdges, Finset.card_insert_of_notMem hnot]
    push_cast
    ring
  have hterm : ∀ v : V,
      (graphDegree H' v : ℤ) * ((graphDegree H' v : ℤ) - 1) -
        (graphDegree H v : ℤ) * ((graphDegree H v : ℤ) - 1) =
        (if v = x then 2 * (graphDegree H x : ℤ) else 0) +
        (if v = y then 2 * (graphDegree H y : ℤ) else 0) := by
    intro v
    rw [graphDegree_insert_of_notMem hxy hnot hEdges v]
    by_cases hvx : v = x
    · subst hvx
      simp only [true_or, ↓reduceIte, hxy, Nat.cast_add, Nat.cast_one]
      ring
    · by_cases hvy : v = y
      · subst hvy
        simp only [hvx, or_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · simp [hvx, hvy]
  have hsum_diff :
      (∑ v : V, (graphDegree H' v : ℤ) * ((graphDegree H' v : ℤ) - 1)) -
        (∑ v : V, (graphDegree H v : ℤ) * ((graphDegree H v : ℤ) - 1)) =
        2 * ((graphDegree H x : ℤ) + (graphDegree H y : ℤ)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun v _ => hterm v),
      Finset.sum_add_distrib]
    simp [mul_add]
  rw [hcard]
  linarith

/-- **`(P2)`-Violation Insertion Gain (`edcsPotential_p2_insert_gain`):**
Inserting any missed edge `s(x, y) ∈ G.edges \ H.edges` violating `(P2)`
(`deg_H(x) + deg_H(y) < β_minus`) increases `edcsPotential β β_minus` by at least `β - β_minus`. -/
theorem edcsPotential_p2_insert_gain {V : Type*} [Fintype V] [DecidableEq V]
    (β β_minus : ℕ) {G H H' : UndirGraph V} {x y : V}
    (hg : s(x, y) ∈ G.edges) (hnot : s(x, y) ∉ H.edges)
    (hviol : graphDegree H x + graphDegree H y < β_minus)
    (hEdges : H'.edges = insert s(x, y) H.edges) :
    ((β : ℤ) - (β_minus : ℤ)) ≤ edcsPotential β β_minus H' - edcsPotential β β_minus H := by
  have hxy : x ≠ y := by simpa [Sym2.IsDiag] using G.loopless _ hg
  rw [edcsPotential_insert_edge β β_minus hxy hnot hEdges]
  have hv_le : (graphDegree H x : ℤ) + (graphDegree H y : ℤ) ≤ (β_minus : ℤ) - 1 := by
    omega
  linarith

/-- **`(P1)`-Violation Deletion Gain (`edcsPotential_p1_erase_gain`):**
Deleting any edge `s(x, y) ∈ H.edges` violating `(P1)` (`β < deg_H(x) + deg_H(y)`) increases
`edcsPotential β β_minus` by at least `β - β_minus`. -/
theorem edcsPotential_p1_erase_gain {V : Type*} [Fintype V] [DecidableEq V]
    (β β_minus : ℕ) {H H' : UndirGraph V} {x y : V}
    (hmem : s(x, y) ∈ H.edges)
    (hviol : β < graphDegree H x + graphDegree H y)
    (hEdges : H'.edges = H.edges.erase s(x, y)) :
    ((β : ℤ) - (β_minus : ℤ)) ≤ edcsPotential β β_minus H' - edcsPotential β β_minus H := by
  have hxy : x ≠ y := by simpa [Sym2.IsDiag] using H.loopless _ hmem
  have hnot' : s(x, y) ∉ H'.edges := by rw [hEdges]; exact Finset.notMem_erase _ _
  have hins : H.edges = insert s(x, y) H'.edges := by
    rw [hEdges, Finset.insert_erase hmem]
  have hdx : graphDegree H x = graphDegree H' x + 1 := by
    have := graphDegree_insert_of_notMem hxy hnot' hins x
    simpa using this
  have hdy : graphDegree H y = graphDegree H' y + 1 := by
    have := graphDegree_insert_of_notMem hxy hnot' hins y
    simpa using this
  have hdiff := edcsPotential_insert_edge β β_minus hxy hnot' hins
  have hdeg_ge : (β : ℤ) - 1 ≤ (graphDegree H' x : ℤ) + (graphDegree H' y : ℤ) := by
    omega
  linarith

/-- Upper bound `edcsPotential β β_minus H ≤ (β + β_minus - 2) * |G.edges|` for all `H ⊆ G`
whenever `2 ≤ β + β_minus`. -/
theorem edcsPotential_le_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    {β β_minus : ℕ} (h2 : 2 ≤ β + β_minus) {G H : UndirGraph V} (hsub : H.edges ⊆ G.edges) :
    edcsPotential β β_minus H ≤ ((β + β_minus : ℤ) - 2) * (G.edges.card : ℤ) := by
  unfold edcsPotential
  have hsq_nn : (0 : ℤ) ≤ ∑ v : V, (graphDegree H v : ℤ) * ((graphDegree H v : ℤ) - 1) := by
    refine Finset.sum_nonneg fun v _ => ?_
    rcases Nat.eq_zero_or_pos (graphDegree H v) with hd | hd
    · simp [hd]
    · have hd1 : (1 : ℤ) ≤ (graphDegree H v : ℤ) := by exact_mod_cast hd
      exact mul_nonneg (by linarith) (by linarith)
  have hcard : (H.edges.card : ℤ) ≤ (G.edges.card : ℤ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hc_nn : (0 : ℤ) ≤ (β + β_minus : ℤ) - 2 := by omega
  have hmul : ((β + β_minus : ℤ) - 2) * (H.edges.card : ℤ) ≤
      ((β + β_minus : ℤ) - 2) * (G.edges.card : ℤ) :=
    mul_le_mul_of_nonneg_left hcard hc_nn
  linarith

-- Single local repair step on `H ⊆ G` whenever `¬ IsEDCS G H β β_minus`: either deletes a
-- `(P1)`-violating edge of `H` or inserts a `(P2)`-violating edge of `G \ H`.
private noncomputable def edcsRepairOnce {V : Type*} [Fintype V] [DecidableEq V]
    (G H : UndirGraph V) (β β_minus : ℕ) (hsub : H.edges ⊆ G.edges)
    (hnot : ¬ IsEDCS G H β β_minus) :
    { H' : UndirGraph V //
      H'.edges ⊆ G.edges ∧
      ((β : ℤ) - (β_minus : ℤ)) ≤ edcsPotential β β_minus H' - edcsPotential β β_minus H } := by
  classical
  by_cases hp1 : ∀ u v : V, s(u, v) ∈ H.edges → graphDegree H u + graphDegree H v ≤ β
  · have hp2 : ¬ ∀ u v : V, s(u, v) ∈ G.edges → s(u, v) ∉ H.edges →
        β_minus ≤ graphDegree H u + graphDegree H v := fun hp2 => hnot ⟨hsub, hp1, hp2⟩
    push Not at hp2
    let u := Classical.choose hp2
    have hu := Classical.choose_spec hp2
    let v := Classical.choose hu
    have hv := Classical.choose_spec hu
    let H' : UndirGraph V := {
      edges := insert s(u, v) H.edges
      loopless := fun e he => by
        rcases Finset.mem_insert.mp he with rfl | hm
        · exact G.loopless _ hv.1
        · exact H.loopless _ hm
    }
    refine ⟨H', Finset.insert_subset_iff.mpr ⟨hv.1, hsub⟩,
      edcsPotential_p2_insert_gain β β_minus hv.1 hv.2.1 hv.2.2 rfl⟩
  · push Not at hp1
    let u := Classical.choose hp1
    have hu := Classical.choose_spec hp1
    let v := Classical.choose hu
    have hv := Classical.choose_spec hu
    let H' : UndirGraph V := {
      edges := H.edges.erase s(u, v)
      loopless := fun e he => H.loopless e (Finset.mem_of_mem_erase he)
    }
    refine ⟨H', Subset.trans (Finset.erase_subset _ _) hsub,
      edcsPotential_p1_erase_gain β β_minus hv.1 hv.2 rfl⟩

-- Fuel-bounded potential ascent reaching `IsSingleGapEDCS G H β`.
private noncomputable def edcsBuildLoop {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (β : ℕ) (hβ : 2 ≤ β) :
    ∀ (fuel : ℕ) (H : UndirGraph V), H.edges ⊆ G.edges →
      ((β : ℤ) + ((β - 1 : ℕ) : ℤ) - 2) * (G.edges.card : ℤ) -
        edcsPotential β (β - 1) H ≤ (fuel : ℤ) →
      { H' : UndirGraph V // IsSingleGapEDCS G H' β }
  | 0, H, hsub, hfuel => by
      by_cases hok : IsSingleGapEDCS G H β
      · exact ⟨H, hok⟩
      · obtain ⟨H', hsub', hgain⟩ := edcsRepairOnce G H β (β - 1) hsub hok
        have hcap := edcsPotential_le_card_edges (β := β) (β_minus := β - 1) (by omega) hsub'
        have hstep : (1 : ℤ) ≤ edcsPotential β (β - 1) H' - edcsPotential β (β - 1) H := by
          have h1 : (1 : ℤ) ≤ (β : ℤ) - ((β - 1 : ℕ) : ℤ) := by omega
          exact le_trans h1 hgain
        push_cast at hfuel
        linarith
  | fuel + 1, H, hsub, hfuel => by
      by_cases hok : IsSingleGapEDCS G H β
      · exact ⟨H, hok⟩
      · obtain ⟨H', hsub', hgain⟩ := edcsRepairOnce G H β (β - 1) hsub hok
        have hstep : (1 : ℤ) ≤ edcsPotential β (β - 1) H' - edcsPotential β (β - 1) H := by
          have h1 : (1 : ℤ) ≤ (β : ℤ) - ((β - 1 : ℕ) : ℤ) := by omega
          exact le_trans h1 hgain
        exact edcsBuildLoop G β hβ fuel H' hsub' (by push_cast at hfuel ⊢; linarith)

/-- **Constructive Existence of Single-Gap & Two-Parameter `EDCS` (`exists_singleGapEDCS`):**
Every finite loopless graph `G : UndirGraph V` and parameter `2 ≤ β` admits a valid
`IsSingleGapEDCS G H β` (and therefore an `IsEDCS G H β β_minus` for every `β_minus ≤ β - 1`). -/
theorem exists_singleGapEDCS {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {β : ℕ} (hβ : 2 ≤ β) :
    ∃ H : UndirGraph V, IsSingleGapEDCS G H β := by
  let H₀ : UndirGraph V := {
    edges := ∅
    loopless := fun _ he => absurd he (Finset.notMem_empty _)
  }
  have hpot₀ : edcsPotential β (β - 1) H₀ = 0 := by
    unfold edcsPotential graphDegree
    simp [H₀]
  let fuel : ℕ := (β + (β - 1) - 2) * G.edges.card
  have hfuel₀ : ((β : ℤ) + ((β - 1 : ℕ) : ℤ) - 2) * (G.edges.card : ℤ) -
      edcsPotential β (β - 1) H₀ ≤ (fuel : ℤ) := by
    rw [hpot₀, sub_zero]
    have hsub2 : ((β : ℤ) + ((β - 1 : ℕ) : ℤ) - 2) = ((β + (β - 1) - 2 : ℕ) : ℤ) := by omega
    rw [hsub2]
    dsimp [fuel]
    exact_mod_cast le_rfl
  obtain ⟨H, hH⟩ := edcsBuildLoop G β hβ fuel H₀ (Finset.empty_subset _) hfuel₀
  exact ⟨H, hH⟩

/-- Existence of `IsEDCS G H β β_minus` for all `2 ≤ β` and `β_minus ≤ β - 1`. -/
theorem exists_edcs {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {β β_minus : ℕ} (hβ : 2 ≤ β) (hbm : β_minus ≤ β - 1) :
    ∃ H : UndirGraph V, IsEDCS G H β β_minus := by
  obtain ⟨H, hH⟩ := exists_singleGapEDCS G hβ
  exact ⟨H, isEDCS_mono_beta_minus hbm hH⟩

/-- **Dynamic Two-Parameter `O(1 / λ)` vs. Single-Gap `O(β)` Recourse Theorem
(`edcs_two_param_vs_single_gap_recourse_bound`):**
Across a sequence of `T` external graph updates where external updates decrease `Φ` by at most
`2 * β` per step (`ΔΦ_ext ≥ -2 * β * T`) and terminal potential satisfies `Φ_T - Φ_0 ≤ 2 * β * T`:
1. Every `EDCS(β, β_minus)` repair schedule performing `R` edge insertions/deletions satisfies
   `(β - β_minus) * R ≤ 4 * β * T` (`R ≤ 4 * β * T` at unit gap `β - β_minus = 1`).
2. Under `Bernstein–Stein '16` two-parameter slack `lam * β ≤ β - β_minus` (`0 < lam`, `1 ≤ β`),
   amortized repairs drop to `(R : ℚ) ≤ (4 / lam) * (T : ℚ)` — **independent of `β`**! -/
theorem edcs_two_param_vs_single_gap_recourse_bound
    {β β_minus R T : ℕ} {Φ₀ Φ_T ΔΦ_ext : ℤ} {lam : ℚ}
    (hβ : 1 ≤ β) (hbm : β_minus ≤ β)
    (hext : -(2 * (β : ℤ) * (T : ℤ)) ≤ ΔΦ_ext)
    (hterm : Φ_T - Φ₀ ≤ 2 * (β : ℤ) * (T : ℤ))
    (hpot_balance : ΔΦ_ext + ((β : ℤ) - (β_minus : ℤ)) * (R : ℤ) ≤ Φ_T - Φ₀)
    (hlam_pos : 0 < lam)
    (hgap_lam : lam * (β : ℚ) ≤ ((β - β_minus : ℕ) : ℚ)) :
    (β - β_minus) * R ≤ 4 * β * T ∧
    (R : ℚ) ≤ (4 / lam) * (T : ℚ) := by
  have hgap_z : (((β - β_minus : ℕ) * R : ℕ) : ℤ) ≤ ((4 * β * T : ℕ) : ℤ) := by
    have hcast : ((β : ℤ) - (β_minus : ℤ)) = ((β - β_minus : ℕ) : ℤ) := by omega
    push_cast
    rw [← hcast]
    linarith
  have hnat : (β - β_minus) * R ≤ 4 * β * T := by exact_mod_cast hgap_z
  refine ⟨hnat, ?_⟩
  have hrat : ((β - β_minus : ℕ) : ℚ) * (R : ℚ) ≤ 4 * (β : ℚ) * (T : ℚ) := by
    exact_mod_cast hnat
  have hβ_pos : (0 : ℚ) < (β : ℚ) := by exact_mod_cast (show 0 < β by omega)
  have hmul : lam * (β : ℚ) * (R : ℚ) ≤ 4 * (β : ℚ) * (T : ℚ) :=
    le_trans (mul_le_mul_of_nonneg_right hgap_lam (Nat.cast_nonneg R)) hrat
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pos]
  nlinarith

/-! ## Section 2: Bipartite `EDCS` Matching-Ratio Theorem (`2 β_- / (2 β + β_-)`) & König–Hall -/

/-- Natural-number Cauchy–Schwarz inequality `(∑_{x ∈ A} f(x))² ≤ |A| * ∑_{x ∈ A} f(x)²`. -/
theorem nat_sq_sum_le_card_mul_sum_sq {α : Type*} (A : Finset α) (f : α → ℕ) :
    (∑ x ∈ A, f x) ^ 2 ≤ A.card * ∑ x ∈ A, (f x) ^ 2 := by
  suffices hz : ((∑ x ∈ A, f x : ℕ) : ℤ) ^ 2 ≤ ((A.card * ∑ x ∈ A, (f x) ^ 2 : ℕ) : ℤ) by
    exact_mod_cast hz
  push_cast
  set S : ℤ := ∑ x ∈ A, (f x : ℤ)
  set Q : ℤ := ∑ x ∈ A, (f x : ℤ) ^ 2
  have hnn : (0 : ℤ) ≤ ∑ x ∈ A, ∑ y ∈ A, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ x ∈ A, ∑ y ∈ A, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
      2 * (A.card : ℤ) * Q - 2 * S ^ 2 := by
    have h1 : ∀ x : α,
        (∑ y ∈ A, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
          (A.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * S + Q := fun x => by
      have hsub : ∀ y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
          ((f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ)) + (f y : ℤ) ^ 2 := fun y => by ring
      simp_rw [hsub]
      rw [Finset.sum_add_distrib]
      have hmid : (∑ y ∈ A, ((f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ))) =
          (A.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * S := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hmid]
    simp_rw [h1]
    have h2 : (∑ x ∈ A, ((A.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * S + Q)) =
        (∑ x ∈ A, (A.card : ℤ) * (f x : ℤ) ^ 2) - (∑ x ∈ A, 2 * (f x : ℤ) * S) +
          (∑ _x ∈ A, Q) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h2, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid2 : (∑ x ∈ A, 2 * (f x : ℤ) * S) = 2 * S ^ 2 := by
      have : ∀ x : α, 2 * (f x : ℤ) * S = (2 * S) * (f x : ℤ) := fun x => by ring
      simp_rw [this]
      rw [← Finset.mul_sum]
      ring
    rw [hmid2]
    ring
  linarith

/-- **Universal `EDCS` Vertex-Cover Lower Bound (`edcs_matching_le_vertexCover`):**
For every finite graph `G : UndirGraph V`, every `EDCS(β, β_minus)` `H` of `G` with
`β_minus ≤ 2 * β`, every vertex cover `C` of `H`, and every matching `M_star ⊆ G.edges`:
`2 * β_minus * M_star.card ≤ (2 * β + β_minus) * C.card`. -/
theorem edcs_matching_le_vertexCover {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ}
    (h : IsEDCS G H β β_minus) (hbm : β_minus ≤ 2 * β)
    {C : Finset V} (hC : IsGraphVertexCover H C)
    {M_star : Finset (Sym2 V)} (hMsub : M_star ⊆ G.edges) (hM : IsMatching M_star) :
    2 * β_minus * M_star.card ≤ (2 * β + β_minus) * C.card := by
  classical
  let M_C := M_star.filter fun e => ∃ v ∈ e, v ∈ C
  let M_0 := M_star.filter fun e => ¬ ∃ v ∈ e, v ∈ C
  have hM_split : M_star.card = M_C.card + M_0.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hMC_isMatch : IsMatching M_C :=
    ⟨fun e he => hM.1 e (Finset.mem_filter.mp he).1,
     fun e₁ he₁ e₂ he₂ => hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1⟩
  have hM0_isMatch : IsMatching M_0 :=
    ⟨fun e he => hM.1 e (Finset.mem_filter.mp he).1,
     fun e₁ he₁ e₂ he₂ => hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1⟩
  have hMC_le : M_C.card ≤ C.card :=
    card_le_card_of_isMatching_of_exists_mem M_C C hMC_isMatch fun e he =>
      (Finset.mem_filter.mp he).2
  let S_0 := edgeVerts M_0
  have hS0_card : S_0.card = 2 * M_0.card := card_edgeVerts_of_isMatching M_0 hM0_isMatch
  have hS0_notC : ∀ w ∈ S_0, w ∉ C := by
    intro w hw hwC
    obtain ⟨e, heM0, hwe⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp heM0).2 ⟨w, Sym2.mem_toFinset.mp hwe, hwC⟩
  -- Because `C` covers all edges of `H` and `S_0 ∩ C = ∅`, all `H`-neighbors of `w ∈ S_0` lie in `C`.
  have hdeg_S0 : ∀ w ∈ S_0, graphDegree H w = degInto H C w := by
    intro w hw
    rw [graphDegree_eq_degInto_univ]
    unfold degInto
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      obtain ⟨z, hze, hzC⟩ := hC _ he
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact absurd hzC (hS0_notC z hw)
      · exact ⟨hzC, he⟩
    · exact And.right
  let m_0 : ℕ := ∑ w ∈ S_0, graphDegree H w
  have hm0_eq_C : (∑ c ∈ C, degInto H S_0 c) = m_0 := by
    rw [← sum_degInto_comm]
    exact Finset.sum_congr rfl fun w hw => (hdeg_S0 w hw).symm
  -- Double-count `(P1)` strictly across `H`-edges between `S_0` and `C`.
  have hsq_sum :
      (∑ w ∈ S_0, (graphDegree H w) ^ 2) + (∑ c ∈ C, (degInto H S_0 c) ^ 2) ≤ β * m_0 := by
    have hL1 : (∑ w ∈ S_0, (graphDegree H w) ^ 2) =
        ∑ w ∈ S_0, ∑ c ∈ C, if s(w, c) ∈ H.edges then graphDegree H w else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      change (graphDegree H w) ^ 2 = degInto H C w * graphDegree H w
      rw [← hdeg_S0 w hw, sq]
    have hL2 : (∑ c ∈ C, (degInto H S_0 c) ^ 2) =
        ∑ w ∈ S_0, ∑ c ∈ C, if s(w, c) ∈ H.edges then degInto H S_0 c else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hswap : (S_0.filter fun w => s(w, c) ∈ H.edges) =
          (S_0.filter fun w => s(c, w) ∈ H.edges) := by
        ext w; simp [Sym2.eq_swap]
      rw [← Finset.sum_filter, hswap, Finset.sum_const, smul_eq_mul]
      change (degInto H S_0 c) ^ 2 = degInto H S_0 c * degInto H S_0 c
      rw [sq]
    have hR : β * m_0 = ∑ w ∈ S_0, ∑ c ∈ C, if s(w, c) ∈ H.edges then β else 0 := by
      dsimp [m_0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hdeg_S0 w hw, mul_comm]
      rfl
    rw [hL1, hL2, ← Finset.sum_add_distrib, hR]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs with he
    · exact le_trans (Nat.add_le_add_left (degInto_le_graphDegree H S_0 c) _) (h.2.1 w c he)
    · exact le_rfl
  -- `(P2)` lower-bounds `m_0` by `M_0.card * β_minus`.
  have hm0_ge : M_0.card * β_minus ≤ m_0 := by
    dsimp [m_0, S_0, edgeVerts]
    have hdisj : (M_0 : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
      intro e₁ he₁ e₂ he₂ hne
      exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
        hM0_isMatch.2 e₁ he₁ e₂ he₂ hne v ⟨Sym2.mem_toFinset.mp hv1, Sym2.mem_toFinset.mp hv2⟩
    rw [Finset.sum_biUnion hdisj]
    have hedge : ∀ e ∈ M_0, β_minus ≤ ∑ w ∈ e.toFinset, graphDegree H w := by
      intro e heM0
      have heG : e ∈ G.edges := hMsub (Finset.mem_filter.mp heM0).1
      have he_notH : e ∉ H.edges := fun heH => (Finset.mem_filter.mp heM0).2 (hC e heH)
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.IsDiag] using G.loopless _ heG
        have htf : s(u, v).toFinset = ({u, v} : Finset V) := by
          ext z; simp [Sym2.mem_toFinset]
        rw [htf, Finset.sum_pair huv]
        exact h.2.2 u v heG he_notH
    calc M_0.card * β_minus = ∑ _e ∈ M_0, β_minus := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ e ∈ M_0, ∑ w ∈ e.toFinset, graphDegree H w := Finset.sum_le_sum hedge
  -- Combine Cauchy–Schwarz on `S_0` (`|S_0| = 2 * M_0.card`) and `C`.
  by_cases hp0 : M_0.card = 0 ∨ β_minus = 0
  · rcases hp0 with h0 | h0
    · rw [hM_split, h0, add_zero]
      calc 2 * β_minus * M_C.card ≤ 2 * β_minus * C.card := Nat.mul_le_mul_left _ hMC_le
        _ ≤ (2 * β + β_minus) * C.card := Nat.mul_le_mul_right _ (by omega)
    · simp [h0]
  · push Not at hp0
    have hm0_pos : 0 < m_0 :=
      lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hp0.1) (Nat.pos_of_ne_zero hp0.2)) hm0_ge
    have hcs_S0 : m_0 ^ 2 ≤ (2 * M_0.card) * ∑ w ∈ S_0, (graphDegree H w) ^ 2 := by
      rw [← hS0_card]
      exact nat_sq_sum_le_card_mul_sum_sq S_0 (graphDegree H)
    have hcs_C : m_0 ^ 2 ≤ C.card * ∑ c ∈ C, (degInto H S_0 c) ^ 2 := by
      rw [← hm0_eq_C]
      exact nat_sq_sum_le_card_mul_sum_sq C (degInto H S_0)
    have hcomb : (C.card + 2 * M_0.card) * m_0 ^ 2 ≤ (2 * M_0.card * C.card * β) * m_0 := by
      have h1 : C.card * m_0 ^ 2 ≤ C.card * ((2 * M_0.card) * ∑ w ∈ S_0, (graphDegree H w) ^ 2) :=
        Nat.mul_le_mul_left C.card hcs_S0
      have h2 : (2 * M_0.card) * m_0 ^ 2 ≤
          (2 * M_0.card) * (C.card * ∑ c ∈ C, (degInto H S_0 c) ^ 2) :=
        Nat.mul_le_mul_left (2 * M_0.card) hcs_C
      have h3 : (2 * M_0.card * C.card) *
          ((∑ w ∈ S_0, (graphDegree H w) ^ 2) + (∑ c ∈ C, (degInto H S_0 c) ^ 2)) ≤
          (2 * M_0.card * C.card) * (β * m_0) :=
        Nat.mul_le_mul_left _ hsq_sum
      nlinarith
    have hdiv1 : (C.card + 2 * M_0.card) * m_0 ≤ 2 * M_0.card * C.card * β :=
      Nat.le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcomb) hm0_pos
    have hsub_bm : (C.card + 2 * M_0.card) * (M_0.card * β_minus) ≤ 2 * M_0.card * C.card * β :=
      le_trans (Nat.mul_le_mul_left _ hm0_ge) hdiv1
    have hdiv2 : (C.card + 2 * M_0.card) * β_minus ≤ 2 * C.card * β :=
      Nat.le_of_mul_le_mul_right
        (by
          calc ((C.card + 2 * M_0.card) * β_minus) * M_0.card
              = (C.card + 2 * M_0.card) * (M_0.card * β_minus) := by ring
            _ ≤ 2 * M_0.card * C.card * β := hsub_bm
            _ = (2 * C.card * β) * M_0.card := by ring)
        (Nat.pos_of_ne_zero hp0.1)
    rw [hM_split]
    have hMC2 : 2 * β_minus * M_C.card ≤ 2 * β_minus * C.card := Nat.mul_le_mul_left _ hMC_le
    nlinarith

/-- Global extremal form `2 * β_minus * maxMatchingSize G ≤ (2 * β + β_minus) * minVertexCoverSize H`. -/
theorem edcs_maxMatching_le_minVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ}
    (h : IsEDCS G H β β_minus) (hbm : β_minus ≤ 2 * β) :
    2 * β_minus * maxMatchingSize G ≤ (2 * β + β_minus) * minVertexCoverSize H := by
  obtain ⟨C, hC, hCcard⟩ := exists_minVertexCover H
  rw [← hCcard]
  unfold maxMatchingSize
  suffices hsup : ∀ M ∈ G.edges.powerset.filter IsMatching,
      2 * β_minus * M.card ≤ (2 * β + β_minus) * C.card by
    have hne : (G.edges.powerset.filter IsMatching).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
         ⟨fun _ he => absurd he (Finset.notMem_empty _),
          fun _ he => absurd he (Finset.notMem_empty _)⟩⟩⟩
    obtain ⟨M_opt, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup' hne Finset.card
    have hsup_eq : (G.edges.powerset.filter IsMatching).sup Finset.card = M_opt.card := by
      rw [← Finset.sup'_eq_sup hne, hM_eq]
    rw [hsup_eq]
    exact hsup M_opt hM_mem
  intro M hM
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact edcs_matching_le_vertexCover h hbm hC hM.1 hM.2

/-- A graph `H : UndirGraph (L ⊕ R)` is explicitly bipartitioned across `L ⊕ R` if every edge joins
some `Sum.inl a` (`a : L`) to some `Sum.inr b` (`b : R`). -/
def IsSumBipartite {L R : Type*} (H : UndirGraph (L ⊕ R)) : Prop :=
  ∀ e ∈ H.edges, ∃ a : L, ∃ b : R, e = s(Sum.inl a, Sum.inr b)

/-- **König's Bipartite Minimax Theorem (`konig_bipartite_minVertexCover_eq_maxMatching`):**
For every finite bipartite graph `H : UndirGraph (L ⊕ R)` (`IsSumBipartite H`),
`minVertexCoverSize H = maxMatchingSize H`. -/
theorem konig_bipartite_minVertexCover_eq_maxMatching {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (H : UndirGraph (L ⊕ R)) (hbip : IsSumBipartite H) :
    minVertexCoverSize H = maxMatchingSize H := by
  apply le_antisymm _ (maxMatchingSize_le_minVertexCoverSize H)
  let k := maxMatchingSize H
  by_cases hL_le : Fintype.card L ≤ k
  · let C_L : Finset (L ⊕ R) := (Finset.univ : Finset L).image Sum.inl
    have hvc : IsGraphVertexCover H C_L := by
      intro e he
      obtain ⟨a, b, rfl⟩ := hbip e he
      exact ⟨Sum.inl a, Sym2.mem_mk_left _ _, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have hcard : C_L.card = Fintype.card L := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
    exact le_trans (minVertexCoverSize_le H hvc) (hcard ▸ hL_le)
  · push Not at hL_le
    let d : ℕ := Fintype.card L - (k + 1)
    have hd_eq : Fintype.card L = k + 1 + d := by omega
    let N_R : L → Finset R := fun a =>
      (Finset.univ : Finset R).filter fun b => s(Sum.inl a, Sum.inr b) ∈ H.edges
    let t : L → Finset (R ⊕ Fin d) := fun a =>
      (N_R a).image Sum.inl ∪ (Finset.univ : Finset (Fin d)).image Sum.inr
    have hno_inj : ¬ ∃ f : L → R ⊕ Fin d, Function.Injective f ∧ ∀ a : L, f a ∈ t a := by
      rintro ⟨f, hfinj, hft⟩
      let A_real : Finset L := (Finset.univ : Finset L).filter fun a =>
        ∃ b : R, f a = Sum.inl b
      let A_dum : Finset L := (Finset.univ : Finset L).filter fun a =>
        ¬ ∃ b : R, f a = Sum.inl b
      have hsplit : Fintype.card L = A_real.card + A_dum.card := by
        simpa [A_real, A_dum] using
          (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
            (p := fun a : L => ∃ b : R, f a = Sum.inl b)).symm
      have hdum_le : A_dum.card ≤ d := by
        have hsub : A_dum.image f ⊆ (Finset.univ : Finset (Fin d)).image Sum.inr := by
          intro y hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          have hnotb := (Finset.mem_filter.mp ha).2
          rcases h : f a with b | j
          · exact absurd ⟨b, h⟩ hnotb
          · exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j)
        calc A_dum.card = (A_dum.image f).card :=
              (Finset.card_image_of_injective _ hfinj).symm
          _ ≤ ((Finset.univ : Finset (Fin d)).image Sum.inr).card := Finset.card_le_card hsub
          _ = d := by
              rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
                Fintype.card_fin]
      have hreal_ge : k + 1 ≤ A_real.card := by omega
      let g : L → Sym2 (L ⊕ R) := fun a =>
        match f a with
        | Sum.inl b => s(Sum.inl a, Sum.inr b)
        | Sum.inr _ => s(Sum.inl a, Sum.inl a)
      let M : Finset (Sym2 (L ⊕ R)) := A_real.image g
      have hM_sub : M ⊆ H.edges := by
        intro e he
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
        have hmem_t := hft a
        rw [hb] at hmem_t
        have hb_mem : b ∈ N_R a := by
          rcases Finset.mem_union.mp hmem_t with hL | hR
          · obtain ⟨b', hb', hEq⟩ := Finset.mem_image.mp hL
            cases hEq
            exact hb'
          · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hR
            cases hEq
        dsimp [g]
        rw [hb]
        exact (Finset.mem_filter.mp hb_mem).2
      have hg_inj : Set.InjOn g A_real := by
        intro a₁ ha₁ a₂ ha₂ hEq
        obtain ⟨b₁, hb₁⟩ := (Finset.mem_filter.mp ha₁).2
        obtain ⟨b₂, hb₂⟩ := (Finset.mem_filter.mp ha₂).2
        dsimp [g] at hEq
        rw [hb₁, hb₂] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl_injective h1
        · cases h1
      have hM_match : IsMatching M := by
        refine ⟨fun e he => H.loopless e (hM_sub he), fun e₁ he₁ e₂ he₂ hne v hv => ?_⟩
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp he₂
        obtain ⟨b₁, hb₁⟩ := (Finset.mem_filter.mp ha₁).2
        obtain ⟨b₂, hb₂⟩ := (Finset.mem_filter.mp ha₂).2
        have hg1 : g a₁ = s(Sum.inl a₁, Sum.inr b₁) := by dsimp [g]; rw [hb₁]
        have hg2 : g a₂ = s(Sum.inl a₂, Sum.inr b₂) := by dsimp [g]; rw [hb₂]
        rw [hg1] at hv
        rw [hg2] at hv
        rcases Sym2.mem_iff.mp hv.1 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hv.2 with h1 | h2
        · cases h1; exact hne rfl
        · cases h2
        · cases h1
        · cases h2
          have ha_eq : a₁ = a₂ := hfinj (hb₁.trans hb₂.symm)
          subst ha_eq
          exact hne rfl
      have hM_card : M.card = A_real.card := Finset.card_image_of_injOn hg_inj
      have hle_k : M.card ≤ k := card_le_maxMatchingSize H M hM_sub hM_match
      omega
    have hnot_hall := mt (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hno_inj
    push Not at hnot_hall
    obtain ⟨S, hS_lt⟩ := hnot_hall
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp at hS_lt
    let NS : Finset R := S.biUnion N_R
    have hbi_eq : S.biUnion t =
        NS.image Sum.inl ∪ (Finset.univ : Finset (Fin d)).image Sum.inr := by
      ext x
      obtain ⟨a₀, ha₀⟩ := hS_ne
      simp only [Finset.mem_biUnion, t, NS, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨a, ha, ⟨b, hb, rfl⟩ | ⟨j, rfl⟩⟩
        · exact Or.inl ⟨b, ⟨a, ha, hb⟩, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨b, ⟨a, ha, hb⟩, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨a, ha, Or.inl ⟨b, hb, rfl⟩⟩
        · exact ⟨a₀, ha₀, Or.inr ⟨j, rfl⟩⟩
    have hbi_card : (S.biUnion t).card = NS.card + d := by
      rw [hbi_eq, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]
        intro x hxL hxR
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxL
        obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hxR
        cases hEq
    let C : Finset (L ⊕ R) :=
      ((Finset.univ \ S).image Sum.inl) ∪ (NS.image Sum.inr)
    have hC_vc : IsGraphVertexCover H C := by
      intro e he
      obtain ⟨a, b, rfl⟩ := hbip e he
      by_cases ha : a ∈ S
      · refine ⟨Sum.inr b, Sym2.mem_mk_right _ _, Finset.mem_union_right _ ?_⟩
        refine Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, he⟩
      · refine ⟨Sum.inl a, Sym2.mem_mk_left _ _, Finset.mem_union_left _ ?_⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
    have hC_card : C.card = (Fintype.card L - S.card) + NS.card := by
      dsimp [C]
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      · rw [Finset.disjoint_left]
        intro x hxL hxR
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxL
        obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hxR
        cases hEq
    have hS_le : S.card ≤ Fintype.card L := Finset.card_le_univ S
    have hNS_lt : NS.card + d < S.card := by rw [← hbi_card]; exact hS_lt
    have hC_le_k : C.card ≤ k := by
      rw [hC_card]
      omega
    exact le_trans (minVertexCoverSize_le H hC_vc) hC_le_k

/-- **`Bernstein–Stein '15` Bipartite `EDCS(β, β_minus)` Exact Matching-Ratio Theorem
(`edcs_bipartite_matching_ratio`):**
For every finite bipartite graph `G : UndirGraph (L ⊕ R)` and `IsEDCS G H β β_minus`
(`IsSumBipartite G`, `β_minus ≤ 2 * β`):
`2 * β_minus * maxMatchingSize G ≤ (2 * β + β_minus) * maxMatchingSize H`. -/
theorem edcs_bipartite_matching_ratio {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G H : UndirGraph (L ⊕ R)} {β β_minus : ℕ}
    (hbipG : IsSumBipartite G) (h : IsEDCS G H β β_minus) (hbm : β_minus ≤ 2 * β) :
    2 * β_minus * maxMatchingSize G ≤ (2 * β + β_minus) * maxMatchingSize H := by
  have hbipH : IsSumBipartite H := fun e he => hbipG e (h.1 he)
  rw [← konig_bipartite_minVertexCover_eq_maxMatching H hbipH]
  exact edcs_maxMatching_le_minVertexCover h hbm

/-- Rational two-parameter form of `Bernstein–Stein '15`: on bipartite graphs, every two-parameter
`EDCS(β, β_minus)` (`1 ≤ β`, `(1 - λ)β ≤ β_minus ≤ β`) satisfies
`((2 : ℚ) / 3) * (1 - lam) * (maxMatchingSize G : ℚ) ≤ (maxMatchingSize H : ℚ)`. -/
theorem edcs_bipartite_two_thirds_one_minus_lambda {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G H : UndirGraph (L ⊕ R)} {β β_minus : ℕ} {lam : ℚ}
    (hbipG : IsSumBipartite G) (h : IsEDCS G H β β_minus)
    (hβ : 1 ≤ β) (hbm_le : β_minus ≤ β)
    (hbm_ge : (1 - lam) * (β : ℚ) ≤ (β_minus : ℚ)) :
    ((2 : ℚ) / 3) * (1 - lam) * (maxMatchingSize G : ℚ) ≤ (maxMatchingSize H : ℚ) := by
  have hnat := edcs_bipartite_matching_ratio hbipG h (by omega)
  have hrat : (2 * (β_minus : ℚ)) * (maxMatchingSize G : ℚ) ≤
      (2 * (β : ℚ) + (β_minus : ℚ)) * (maxMatchingSize H : ℚ) := by
    exact_mod_cast hnat
  have hβ_pos : (0 : ℚ) < (β : ℚ) := by exact_mod_cast (show 0 < β by omega)
  have hbm_le_q : (β_minus : ℚ) ≤ (β : ℚ) := by exact_mod_cast hbm_le
  have h1 : (2 * (1 - lam) * (β : ℚ)) * (maxMatchingSize G : ℚ) ≤
      (3 * (β : ℚ)) * (maxMatchingSize H : ℚ) := by
    calc (2 * (1 - lam) * (β : ℚ)) * (maxMatchingSize G : ℚ)
        ≤ (2 * (β_minus : ℚ)) * (maxMatchingSize G : ℚ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          linarith
      _ ≤ (2 * (β : ℚ) + (β_minus : ℚ)) * (maxMatchingSize H : ℚ) := hrat
      _ ≤ (3 * (β : ℚ)) * (maxMatchingSize H : ℚ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          linarith
  nlinarith

/-- Bipartite double cover `G × K_2` on `V ⊕ V` lifting each undirected edge `s(u, v) ∈ G.edges`
to `s(Sum.inl u, Sum.inr v)` and `s(Sum.inl v, Sum.inr u)`. -/
def doubleCover {V : Type*} [Fintype V] [DecidableEq V] (G : UndirGraph V) :
    UndirGraph (V ⊕ V) where
  edges := ((Finset.univ : Finset (V × V)).filter fun p => s(p.1, p.2) ∈ G.edges).image
    fun p => s(Sum.inl p.1, Sum.inr p.2)
  loopless := by
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    simp [Sym2.IsDiag]

/-- Membership characterization for `doubleCover G`. -/
@[simp] theorem mem_doubleCover_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (u v : V) :
    s(Sum.inl u, Sum.inr v) ∈ (doubleCover G).edges ↔ s(u, v) ∈ G.edges := by
  simp only [doubleCover, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨a, b, hab, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases h1; cases h2; exact hab
    · cases h1
  · intro huv
    exact ⟨u, v, huv, rfl⟩

/-- `doubleCover G` is always sum-bipartite. -/
theorem isSumBipartite_doubleCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) : IsSumBipartite (doubleCover G) := by
  intro e he
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
  exact ⟨p.1, p.2, rfl⟩

/-- Vertex degree in `doubleCover G` preserves `graphDegree G`:
`graphDegree (doubleCover G) (Sum.inl u) = graphDegree G u` and
`graphDegree (doubleCover G) (Sum.inr v) = graphDegree G v`. -/
theorem graphDegree_doubleCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) :
    (∀ u : V, graphDegree (doubleCover G) (Sum.inl u) = graphDegree G u) ∧
    (∀ v : V, graphDegree (doubleCover G) (Sum.inr v) = graphDegree G v) := by
  have hL : ∀ u : V, graphDegree (doubleCover G) (Sum.inl u) = graphDegree G u := by
    intro u
    rw [graphDegree_eq_degInto_univ, graphDegree_eq_degInto_univ]
    unfold degInto
    have hEq : ((Finset.univ : Finset (V ⊕ V)).filter fun z =>
          s(Sum.inl u, z) ∈ (doubleCover G).edges) =
        ((Finset.univ : Finset V).filter fun v => s(u, v) ∈ G.edges).image Sum.inr := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rcases z with a | b
      · simp only [reduceCtorEq, and_false, exists_false, iff_false]
        intro hmem
        obtain ⟨a', b', hEq⟩ := isSumBipartite_doubleCover G _ hmem
        rcases Sym2.eq_iff.mp hEq.symm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · simp [mem_doubleCover_edges]
    rw [hEq, Finset.card_image_of_injective _ Sum.inr_injective]
  have hR : ∀ v : V, graphDegree (doubleCover G) (Sum.inr v) = graphDegree G v := by
    intro v
    rw [graphDegree_eq_degInto_univ, graphDegree_eq_degInto_univ]
    unfold degInto
    have hEq : ((Finset.univ : Finset (V ⊕ V)).filter fun z =>
          s(Sum.inr v, z) ∈ (doubleCover G).edges) =
        ((Finset.univ : Finset V).filter fun u => s(v, u) ∈ G.edges).image Sum.inl := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rcases z with a | b
      · simp [Sym2.eq_swap, mem_doubleCover_edges]
      · simp only [reduceCtorEq, and_false, exists_false, iff_false]
        intro hmem
        obtain ⟨a', b', hEq⟩ := isSumBipartite_doubleCover G _ hmem
        rcases Sym2.eq_iff.mp hEq.symm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    rw [hEq, Finset.card_image_of_injective _ Sum.inl_injective]
  exact ⟨hL, hR⟩

/-- `IsEDCS G H β β_minus` lifts directly to `IsEDCS (doubleCover G) (doubleCover H) β β_minus`. -/
theorem isEDCS_doubleCover {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ} (h : IsEDCS G H β β_minus) :
    IsEDCS (doubleCover G) (doubleCover H) β β_minus := by
  have hdH := graphDegree_doubleCover H
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, b, rfl⟩ := isSumBipartite_doubleCover H e he
    rw [mem_doubleCover_edges] at he ⊢
    exact h.1 he
  · intro x y he
    obtain ⟨a, b, hEq⟩ := isSumBipartite_doubleCover H _ he
    have hab : s(a, b) ∈ H.edges := by
      rw [hEq, mem_doubleCover_edges] at he; exact he
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hdH.1 a, hdH.2 b]; exact h.2.1 a b hab
    · rw [hdH.2 b, hdH.1 a, add_comm]; exact h.2.1 a b hab
  · intro x y hg hnh
    obtain ⟨a, b, hEq⟩ := isSumBipartite_doubleCover G _ hg
    have habG : s(a, b) ∈ G.edges := by
      rw [hEq, mem_doubleCover_edges] at hg; exact hg
    have hab_notH : s(a, b) ∉ H.edges := by
      intro hh; apply hnh; rw [hEq, mem_doubleCover_edges]; exact hh
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hdH.1 a, hdH.2 b]; exact h.2.2 a b habG hab_notH
    · rw [hdH.2 b, hdH.1 a, add_comm]; exact h.2.2 a b habG hab_notH

/-- **General-Graph Half-Integral Fractional `EDCS` Theorem
(`edcs_general_graph_fractional_matching_ratio`):**
For **every** finite graph `G : UndirGraph V` (not necessarily bipartite) and every
`IsEDCS G H β β_minus` (`β_minus ≤ 2 * β`), `H` admits a valid fractional matching `w` satisfying
`(2 * (β : ℚ) + (β_minus : ℚ)) * totalFracWeight H w ≥ (2 * (β_minus : ℚ)) * (maxMatchingSize G : ℚ)`. -/
theorem edcs_general_graph_fractional_matching_ratio {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ}
    (h : IsEDCS G H β β_minus) (hbm : β_minus ≤ 2 * β) :
    ∃ w : Sym2 V → ℚ,
      IsFractionalMatching H w ∧
      (2 * (β : ℚ) + (β_minus : ℚ)) * totalFracWeight H w ≥
        (2 * (β_minus : ℚ)) * (maxMatchingSize G : ℚ) := by
  classical
  -- Step 1: `2 * maxMatchingSize G ≤ maxMatchingSize (doubleCover G)`.
  have hdcG : 2 * maxMatchingSize G ≤ maxMatchingSize (doubleCover G) := by
    have hne : (G.edges.powerset.filter IsMatching).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
         ⟨fun _ he => absurd he (Finset.notMem_empty _),
          fun _ he => absurd he (Finset.notMem_empty _)⟩⟩⟩
    obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup' hne Finset.card
    have hsup_eq : maxMatchingSize G = M.card := by
      unfold maxMatchingSize
      rw [← Finset.sup'_eq_sup hne, hM_eq]
    rw [hsup_eq]
    rw [Finset.mem_filter, Finset.mem_powerset] at hM_mem
    let M_dc := ((Finset.univ : Finset (V × V)).filter fun p => s(p.1, p.2) ∈ M).image
      fun p => s(Sum.inl p.1, Sum.inr p.2)
    have hsub_dc : M_dc ⊆ (doubleCover G).edges := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      rw [mem_doubleCover_edges]
      exact hM_mem.1 (Finset.mem_filter.mp hp).2
    have hmatch_dc : IsMatching M_dc := by
      refine ⟨fun e he => (doubleCover G).loopless e (hsub_dc he),
        fun e₁ he₁ e₂ he₂ hne_e z hz => ?_⟩
      obtain ⟨⟨u₁, v₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨⟨u₂, v₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp he₂
      have hm1 : s(u₁, v₁) ∈ M := (Finset.mem_filter.mp hp₁).2
      have hm2 : s(u₂, v₂) ∈ M := (Finset.mem_filter.mp hp₂).2
      have hneq1 : u₁ ≠ v₁ := by simpa [Sym2.IsDiag] using hM_mem.2.1 _ hm1
      have hneq2 : u₂ ≠ v₂ := by simpa [Sym2.IsDiag] using hM_mem.2.1 _ hm2
      rcases Sym2.mem_iff.mp hz.1 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hz.2 with h1 | h2
      · cases h1
        have heq_s : s(u₁, v₁) = s(u₁, v₂) := by
          by_contra hdiff
          exact hM_mem.2.2 _ hm1 _ hm2 hdiff u₁ ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        have hv : v₁ = v₂ := sym2_mk_left_injective u₁ heq_s
        subst hv
        exact hne_e rfl
      · cases h2
      · cases h1
      · cases h2
        have heq_s : s(u₁, v₁) = s(u₂, v₁) := by
          by_contra hdiff
          exact hM_mem.2.2 _ hm1 _ hm2 hdiff v₁ ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
        rw [Sym2.eq_swap (a := u₁), Sym2.eq_swap (a := u₂)] at heq_s
        have hu : u₁ = u₂ := sym2_mk_left_injective v₁ heq_s
        subst hu
        have _ := hneq1; have _ := hneq2
        exact hne_e rfl
    have hcard_dc : M_dc.card = 2 * M.card := by
      dsimp [M_dc]
      have hinj : Function.Injective (fun p : V × V => s(Sum.inl p.1, Sum.inr p.2)) := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
        dsimp at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · cases h1; cases h2; rfl
        · cases h1
      rw [Finset.card_image_of_injective _ hinj]
      let fPair : Sym2 V → Finset (V × V) := fun e =>
        (Finset.univ : Finset (V × V)).filter fun p => s(p.1, p.2) = e
      have hbi : ((Finset.univ : Finset (V × V)).filter fun p => s(p.1, p.2) ∈ M) =
          M.biUnion fPair := by
        ext p; simp [fPair]
      have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint fPair := by
        intro e₁ _ e₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
          hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [hbi, Finset.card_biUnion hdisj]
      have htwo : ∀ e ∈ M, (fPair e).card = 2 := by
        intro e heM
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.IsDiag] using hM_mem.2.1 _ heM
          have hset : fPair s(u, v) = ({(u, v), (v, u)} : Finset (V × V)) := by
            ext ⟨a, b⟩
            simp only [fPair, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          have hp_ne : (u, v) ≠ (v, u) := fun hEq => huv (Prod.mk.inj hEq).1
          rw [hset, Finset.card_pair hp_ne]
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
    exact hcard_dc ▸ card_le_maxMatchingSize (doubleCover G) M_dc hsub_dc hmatch_dc
  -- Step 2: Obtain maximum matching `M_H` of `doubleCover H` and project by `1 / 2`.
  have hneH : ((doubleCover H).edges.powerset.filter IsMatching).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
       ⟨fun _ he => absurd he (Finset.notMem_empty _),
        fun _ he => absurd he (Finset.notMem_empty _)⟩⟩⟩
  obtain ⟨M_H, hMH_mem, hMH_eq⟩ := Finset.exists_mem_eq_sup' hneH Finset.card
  have hMH_max : maxMatchingSize (doubleCover H) = M_H.card := by
    unfold maxMatchingSize
    rw [← Finset.sup'_eq_sup hneH, hMH_eq]
  rw [Finset.mem_filter, Finset.mem_powerset] at hMH_mem
  let w : Sym2 V → ℚ := fun e =>
    (((Finset.univ : Finset (V × V)).filter fun p =>
      s(p.1, p.2) = e ∧ s(Sum.inl p.1, Sum.inr p.2) ∈ M_H).card : ℚ) / 2
  have hw_fm : IsFractionalMatching H w := by
    refine ⟨fun _ _ => by dsimp [w]; positivity, fun v => ?_⟩
    unfold vertexFracLoad
    dsimp [w]
    rw [← Finset.sum_div]
    have hL_le : (((Finset.univ : Finset V).filter fun u =>
        s(Sum.inl v, Sum.inr u) ∈ M_H).card : ℕ) ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
      by_contra hne_u
      have he_ne : s(Sum.inl v, Sum.inr u₁) ≠ s(Sum.inl v, Sum.inr u₂) := fun hEq =>
        hne_u (Sum.inr_injective (sym2_mk_left_injective (Sum.inl v) hEq))
      exact hMH_mem.2.2 _ (Finset.mem_filter.mp hu₁).2 _ (Finset.mem_filter.mp hu₂).2 he_ne
        (Sum.inl v) ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have hR_le : (((Finset.univ : Finset V).filter fun u =>
        s(Sum.inl u, Sum.inr v) ∈ M_H).card : ℕ) ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
      by_contra hne_u
      have he_ne : s(Sum.inl u₁, Sum.inr v) ≠ s(Sum.inl u₂, Sum.inr v) := fun hEq => by
        rw [Sym2.eq_swap (a := Sum.inl u₁), Sym2.eq_swap (a := Sum.inl u₂)] at hEq
        exact hne_u (Sum.inl_injective (sym2_mk_left_injective (Sum.inr v) hEq))
      exact hMH_mem.2.2 _ (Finset.mem_filter.mp hu₁).2 _ (Finset.mem_filter.mp hu₂).2 he_ne
        (Sum.inr v) ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
    have hsum_nat :
        (∑ e ∈ H.edges.filter (fun e => v ∈ e),
          ((Finset.univ : Finset (V × V)).filter fun p =>
            s(p.1, p.2) = e ∧ s(Sum.inl p.1, Sum.inr p.2) ∈ M_H).card) ≤ 2 := by
      have hdisj : ((H.edges.filter fun e => v ∈ e) : Set (Sym2 V)).PairwiseDisjoint
          (fun e => (Finset.univ : Finset (V × V)).filter fun p =>
            s(p.1, p.2) = e ∧ s(Sum.inl p.1, Sum.inr p.2) ∈ M_H) := by
        intro e₁ _ e₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
          hne ((Finset.mem_filter.mp hp1).2.1.symm.trans (Finset.mem_filter.mp hp2).2.1)
      rw [← Finset.card_biUnion hdisj]
      let SL := ((Finset.univ : Finset V).filter fun u => s(Sum.inl v, Sum.inr u) ∈ M_H).image
        fun u => (v, u)
      let SR := ((Finset.univ : Finset V).filter fun u => s(Sum.inl u, Sum.inr v) ∈ M_H).image
        fun u => (u, v)
      have hsub_u : ((H.edges.filter fun e => v ∈ e).biUnion fun e =>
          (Finset.univ : Finset (V × V)).filter fun p =>
            s(p.1, p.2) = e ∧ s(Sum.inl p.1, Sum.inr p.2) ∈ M_H) ⊆ SL ∪ SR := by
        intro ⟨a, b⟩ hp
        obtain ⟨e, he_f, hp_f⟩ := Finset.mem_biUnion.mp hp
        have hve := (Finset.mem_filter.mp he_f).2
        obtain ⟨rfl, hmem_M⟩ := (Finset.mem_filter.mp hp_f).2
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmem_M⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hmem_M⟩))
      calc _ ≤ (SL ∪ SR).card := Finset.card_le_card hsub_u
        _ ≤ SL.card + SR.card := Finset.card_union_le _ _
        _ ≤ ((Finset.univ : Finset V).filter fun u => s(Sum.inl v, Sum.inr u) ∈ M_H).card +
            ((Finset.univ : Finset V).filter fun u => s(Sum.inl u, Sum.inr v) ∈ M_H).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 1 + 1 := Nat.add_le_add hL_le hR_le
    have hsum_q : (∑ x ∈ H.edges.filter (fun e => v ∈ e),
        (((Finset.univ : Finset (V × V)).filter fun p =>
          s(p.1, p.2) = x ∧ s(Sum.inl p.1, Sum.inr p.2) ∈ M_H).card : ℚ)) ≤ 2 := by
      exact_mod_cast hsum_nat
    linarith
  have htot : 2 * totalFracWeight H w = (M_H.card : ℚ) := by
    unfold totalFracWeight
    dsimp [w]
    rw [← Finset.sum_div, mul_div_cancel₀ _ (by norm_num)]
    suffices hnat_eq : (∑ e ∈ H.edges,
        ((Finset.univ : Finset (V × V)).filter fun p =>
          s(p.1, p.2) = e ∧ s(Sum.inl p.1, Sum.inr p.2) ∈ M_H).card) = M_H.card by
      exact_mod_cast hnat_eq
    have hdisj : (H.edges : Set (Sym2 V)).PairwiseDisjoint
        (fun e => (Finset.univ : Finset (V × V)).filter fun p =>
          s(p.1, p.2) = e ∧ s(Sum.inl p.1, Sum.inr p.2) ∈ M_H) := by
      intro e₁ _ e₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
        hne ((Finset.mem_filter.mp hp1).2.1.symm.trans (Finset.mem_filter.mp hp2).2.1)
    rw [← Finset.card_biUnion hdisj]
    have hbi_eq : (H.edges.biUnion fun e =>
        (Finset.univ : Finset (V × V)).filter fun p =>
          s(p.1, p.2) = e ∧ s(Sum.inl p.1, Sum.inr p.2) ∈ M_H) =
        ((Finset.univ : Finset (V × V)).filter fun p => s(Sum.inl p.1, Sum.inr p.2) ∈ M_H) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, _, hm⟩; exact hm
      · intro hm
        have heH : s(a, b) ∈ H.edges := by
          rw [← mem_doubleCover_edges]; exact hMH_mem.1 hm
        exact ⟨s(a, b), heH, rfl, hm⟩
    rw [hbi_eq]
    have hMH_img : M_H =
        (((Finset.univ : Finset (V × V)).filter fun p =>
          s(Sum.inl p.1, Sum.inr p.2) ∈ M_H).image fun p => s(Sum.inl p.1, Sum.inr p.2)) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
      constructor
      · intro heM
        obtain ⟨a, b, rfl⟩ := isSumBipartite_doubleCover H e (hMH_mem.1 heM)
        exact ⟨a, b, heM, rfl⟩
      · rintro ⟨a, b, hab, rfl⟩; exact hab
    have hinj : Function.Injective (fun p : V × V => s(Sum.inl p.1, Sum.inr p.2)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
      dsimp at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2; rfl
      · cases h1
    conv_rhs => rw [hMH_img, Finset.card_image_of_injective _ hinj]
  have hdc_ratio := edcs_bipartite_matching_ratio (isSumBipartite_doubleCover G)
    (isEDCS_doubleCover h) hbm
  rw [hMH_max] at hdc_ratio
  have hdc_q : (2 * (β_minus : ℚ)) * (maxMatchingSize (doubleCover G) : ℚ) ≤
      (2 * (β : ℚ) + (β_minus : ℚ)) * (M_H.card : ℚ) := by
    exact_mod_cast hdc_ratio
  have hdcG_q : 2 * (maxMatchingSize G : ℚ) ≤ (maxMatchingSize (doubleCover G) : ℚ) := by
    exact_mod_cast hdcG
  refine ⟨w, hw_fm, ?_⟩
  nlinarith

/-! ## Section 3: General-Graph Non-Bipartite `EDCS(β, (1 - λ)β)` Integral Matching Theorem -/

/-- A **Tutte–Berge Decomposition (`TutteBergeDecomposition H`)** of `H : UndirGraph V` consists of a
separator `U : Finset V` and a family `Ds : Finset (Finset V)` of pairwise-disjoint nonempty vertex
subsets partitioning `Finset.univ \ U` with zero `H`-edges crossing between distinct parts. -/
structure TutteBergeDecomposition {V : Type*} [Fintype V] [DecidableEq V] (H : UndirGraph V) where
  -- Separator vertex subset `U`.
  U : Finset V
  -- Partition `Ds` of `Finset.univ \ U` into `H`-isolated blocks.
  Ds : Finset (Finset V)
  -- Every block in `Ds` is nonempty.
  nonempty_parts : ∀ D ∈ Ds, D.Nonempty
  -- Distinct blocks in `Ds` are vertex-disjoint.
  disjoint_parts : (Ds : Set (Finset V)).PairwiseDisjoint id
  -- `Ds` covers `Finset.univ \ U` exactly.
  union_eq : Ds.biUnion id = Finset.univ \ U
  -- Zero `H`-edges cross between distinct blocks `D₁ ≠ D₂` in `Ds`.
  no_cross_edges : ∀ D₁ ∈ Ds, ∀ D₂ ∈ Ds, D₁ ≠ D₂ → ∀ u ∈ D₁, ∀ v ∈ D₂, s(u, v) ∉ H.edges

/-- Tutte–Berge matching capacity `|U| + ∑_{D ∈ Ds} ⌊|D| / 2⌋`. -/
def TutteBergeDecomposition.capacity {V : Type*} [Fintype V] [DecidableEq V]
    {H : UndirGraph V} (T : TutteBergeDecomposition H) : ℕ :=
  T.U.card + ∑ D ∈ T.Ds, (D.card / 2)

/-- **Weak Tutte–Berge Duality (`tutteBerge_matching_le_capacity`):**
Every matching `M ⊆ H.edges` has cardinality at most `T.capacity`. -/
theorem tutteBerge_matching_le_capacity {V : Type*} [Fintype V] [DecidableEq V]
    {H : UndirGraph V} (T : TutteBergeDecomposition H)
    {M : Finset (Sym2 V)} (hsub : M ⊆ H.edges) (hM : IsMatching M) :
    M.card ≤ T.capacity := by
  classical
  let M_U := M.filter fun e => ∃ v ∈ e, v ∈ T.U
  let M' := M.filter fun e => ¬ ∃ v ∈ e, v ∈ T.U
  have hsplit : M.card = M_U.card + M'.card := (Finset.card_filter_add_card_filter_not _).symm
  have hMU_match : IsMatching M_U :=
    ⟨fun e he => hM.1 e (Finset.mem_filter.mp he).1,
     fun e₁ he₁ e₂ he₂ => hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1⟩
  have hM'_match : IsMatching M' :=
    ⟨fun e he => hM.1 e (Finset.mem_filter.mp he).1,
     fun e₁ he₁ e₂ he₂ => hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1⟩
  have hMU_le : M_U.card ≤ T.U.card :=
    card_le_card_of_isMatching_of_exists_mem M_U T.U hMU_match fun e he =>
      (Finset.mem_filter.mp he).2
  let partEdges : Finset V → Finset (Sym2 V) := fun D => M'.filter fun e => e.toFinset ⊆ D
  have hM'_bi : M' = T.Ds.biUnion partEdges := by
    ext e
    simp only [Finset.mem_biUnion, partEdges, Finset.mem_filter]
    constructor
    · intro heM'
      have heM_pair := Finset.mem_filter.mp heM'
      have heH : e ∈ H.edges := hsub heM_pair.1
      induction e using Sym2.ind with
      | _ u v =>
        have huU : u ∈ Finset.univ \ T.U := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ u, fun hu => heM_pair.2 ⟨u, Sym2.mem_mk_left u v, hu⟩⟩
        have hvU : v ∈ Finset.univ \ T.U := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ v, fun hv => heM_pair.2 ⟨v, Sym2.mem_mk_right u v, hv⟩⟩
        rw [← T.union_eq, Finset.mem_biUnion] at huU hvU
        obtain ⟨D₁, hD₁, huD₁⟩ := huU
        obtain ⟨D₂, hD₂, hvD₂⟩ := hvU
        have hEqD : D₁ = D₂ := by
          by_contra hne
          exact T.no_cross_edges D₁ hD₁ D₂ hD₂ hne u huD₁ v hvD₂ heH
        subst hEqD
        refine ⟨D₁, hD₁, heM', fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl
        · exact huD₁
        · exact hvD₂
    · rintro ⟨_, _, heM', _⟩
      exact heM'
  have hdisj : (T.Ds : Set (Finset V)).PairwiseDisjoint partEdges := by
    intro D₁ hD₁ D₂ hD₂ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hu1 : u ∈ D₁ := (Finset.mem_filter.mp he1).2
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
      have hu2 : u ∈ D₂ := (Finset.mem_filter.mp he2).2
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
      exact Finset.disjoint_left.mp (T.disjoint_parts hD₁ hD₂ hne) hu1 hu2
  have hM'_card : M'.card = ∑ D ∈ T.Ds, (partEdges D).card := by
    conv_lhs => rw [hM'_bi, Finset.card_biUnion hdisj]
  have hpart_le : ∀ D ∈ T.Ds, (partEdges D).card ≤ D.card / 2 := by
    intro D _
    have hp_match : IsMatching (partEdges D) :=
      ⟨fun e he => hM'_match.1 e (Finset.mem_filter.mp he).1,
       fun e₁ he₁ e₂ he₂ => hM'_match.2 e₁ (Finset.mem_filter.mp he₁).1 e₂
         (Finset.mem_filter.mp he₂).1⟩
    have hverts_sub : edgeVerts (partEdges D) ⊆ D := by
      intro z hz
      obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp he).2 hze
    have h2 : 2 * (partEdges D).card ≤ D.card := by
      rw [← card_edgeVerts_of_isMatching _ hp_match]
      exact Finset.card_le_card hverts_sub
    omega
  unfold TutteBergeDecomposition.capacity
  rw [hsplit, hM'_card]
  exact Nat.add_le_add hMU_le (Finset.sum_le_sum hpart_le)

/-- `maxMatchingSize H ≤ T.capacity` for every `T : TutteBergeDecomposition H`. -/
theorem maxMatchingSize_le_tutteBerge_capacity {V : Type*} [Fintype V] [DecidableEq V]
    {H : UndirGraph V} (T : TutteBergeDecomposition H) :
    maxMatchingSize H ≤ T.capacity := by
  unfold maxMatchingSize
  refine Finset.sup_le fun M hM => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact tutteBerge_matching_le_capacity T hM.1 hM.2

/-- A function `m : W → W` is a fixed-point-free involution (`m w ≠ w` and `m (m w) = w`). -/
def IsFPFInvolution {W : Type*} (m : W → W) : Prop :=
  (∀ w : W, m w ≠ w) ∧ (∀ w : W, m (m w) = w)

/-- `G : UndirGraph W` admits a perfect matching in FPF-involution form. -/
def HasFPFMatching {W : Type*} (G : UndirGraph W) : Prop :=
  ∃ m : W → W, IsFPFInvolution m ∧ ∀ w : W, s(w, m w) ∈ G.edges

/-- **Lovász's Two-Involution Shortcut Lemma (`lovasz_two_involution_shortcut`):**
Let `G : UndirGraph W` be a finite loopless graph lacking an FPF matching (`¬ HasFPFMatching G`),
and let `x, y, z, w : W` satisfy `x ≠ z`, `y ≠ w`, `s(x, y) ∈ G.edges`, `s(y, z) ∈ G.edges`,
`s(x, z) ∉ G.edges`, and `s(y, w) ∉ G.edges`. Then `G` cannot simultaneously possess an FPF
involution `m₁` in `G + s(x, z)` and an FPF involution `m₂` in `G + s(y, w)`. -/
private theorem lovasz_two_involution_shortcut {W : Type*} [Fintype W] [DecidableEq W]
    (G : UndirGraph W) (hno : ¬ HasFPFMatching G)
    {x y z w : W} (hxz_ne : x ≠ z) (hyw_ne : y ≠ w)
    (hxy : s(x, y) ∈ G.edges) (hyz : s(y, z) ∈ G.edges)
    (hxz_not : s(x, z) ∉ G.edges) (hyw_not : s(y, w) ∉ G.edges)
    {m₁ m₂ : W → W} (hm₁ : IsFPFInvolution m₁) (hm₂ : IsFPFInvolution m₂)
    (hE₁ : ∀ v : W, s(v, m₁ v) = s(x, z) ∨ s(v, m₁ v) ∈ G.edges)
    (hE₂ : ∀ v : W, s(v, m₂ v) = s(y, w) ∨ s(v, m₂ v) ∈ G.edges) :
    False := by
  classical
  have hyx_ne : y ≠ x := fun h => by subst h; exact G.loopless _ hxy (Sym2.mk_isDiag_iff.mpr rfl)
  have hyz_ne : y ≠ z := fun h => by subst h; exact G.loopless _ hyz (Sym2.mk_isDiag_iff.mpr rfl)
  have hwx_ne : w ≠ x := fun h => by subst h; apply hyw_not; rwa [Sym2.eq_swap]
  have hwz_ne : w ≠ z := fun h => by subst h; exact hyw_not hyz
  have hm₁_xz : m₁ x = z := by
    by_contra hne
    apply hno
    refine ⟨m₁, hm₁, fun v => ?_⟩
    rcases hE₁ v with hEq | hG
    · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at h2; exact absurd h2 hne
      · have : m₁ x = z := by rw [← h2, hm₁.2, h1]
        exact absurd this hne
    · exact hG
  have hm₂_yw : m₂ y = w := by
    by_contra hne
    apply hno
    refine ⟨m₂, hm₂, fun v => ?_⟩
    rcases hE₂ v with hEq | hG
    · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at h2; exact absurd h2 hne
      · have : m₂ y = w := by rw [← h2, hm₂.2, h1]
        exact absurd this hne
    · exact hG
  let σ : W → W := fun v => m₂ (m₁ v)
  let σ_inv : W → W := fun v => m₁ (m₂ v)
  have hσ_left : ∀ v : W, σ_inv (σ v) = v := fun v => by dsimp [σ, σ_inv]; rw [hm₂.2, hm₁.2]
  have hσ_iter_left : ∀ (n : ℕ) (v : W), σ_inv^[n] (σ^[n] v) = v := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hσ_left, ih]
  -- Key dihedral identity: `σ^[k] (m₁ (σ^[c + k] y)) = m₁ (σ^[c] y)`.
  have hdihedral : ∀ (k c : ℕ), σ^[k] (m₁ (σ^[c + k] y)) = m₁ (σ^[c] y) := by
    intro k
    induction k with
    | zero => intro c; simp
    | succ k ih =>
      intro c
      have hadd : c + (k + 1) = (c + 1) + k := by omega
      rw [hadd, Function.iterate_succ_apply', ih (c + 1), Function.iterate_succ_apply']
      dsimp [σ]
      rw [hm₁.2, hm₂.2]
  -- `P`-iterates `σ^[a] y` and `Q`-iterates `m₁ (σ^[b] y)` are completely disjoint!
  have hPQ_disj : ∀ a b : ℕ, m₁ (σ^[a] y) ≠ σ^[b] y := by
    suffices hle : ∀ b a : ℕ, b ≤ a → m₁ (σ^[a] y) ≠ σ^[b] y by
      intro a b hEq
      by_cases hba : b ≤ a
      · exact hle b a hba hEq
      · apply hle a b (by omega)
        rw [← hEq, hm₁.2]
    intro b a hba hEq
    let d := a - b
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · have ha : a = (b + k) + k := by omega
      have h1 := congrArg (σ^[k]) hEq
      rw [ha, hdihedral k (b + k), ← Function.iterate_add_apply, add_comm k b] at h1
      exact hm₁.1 (σ^[b + k] y) h1
    · have ha : a = (b + k + 1) + k := by omega
      have h1 := congrArg (fun u => m₁ (σ^[k] u)) hEq
      rw [ha, hdihedral k (b + k + 1), hm₁.2, ← Function.iterate_add_apply, add_comm k b] at h1
      have h2 : σ (σ^[b + k] y) = m₁ (σ^[b + k] y) := by
        rw [Function.iterate_succ_apply'] at h1
        exact h1
      dsimp [σ] at h2
      exact hm₂.1 (m₁ (σ^[b + k] y)) h2
  -- Minimal positive period `T ≥ 1` of `y` under `σ`.
  have hex_per : ∃ T : ℕ, 1 ≤ T ∧ σ^[T] y = y := by
    have hnot_inj : ¬ Function.Injective
        (fun i : Fin (Fintype.card W + 1) => σ^[i.1] y) := fun hinj => by
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at hle
      omega
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
    rcases lt_trichotomy i.1 j.1 with hlt | hEq | hgt
    · refine ⟨j.1 - i.1, by omega, ?_⟩
      have hj : j.1 = i.1 + (j.1 - i.1) := by omega
      have h1 := congrArg (σ_inv^[i.1]) hij_eq.symm
      rw [hσ_iter_left] at h1
      conv_lhs at h1 => rw [hj, Function.iterate_add_apply, hσ_iter_left]
      exact h1
    · exact absurd (Fin.ext hEq) hij_ne
    · refine ⟨i.1 - j.1, by omega, ?_⟩
      have hi : i.1 = j.1 + (i.1 - j.1) := by omega
      have h1 := congrArg (σ_inv^[j.1]) hij_eq
      rw [hσ_iter_left] at h1
      conv_lhs at h1 => rw [hi, Function.iterate_add_apply, hσ_iter_left]
      exact h1
  let T : ℕ := Nat.find hex_per
  have hT_spec := Nat.find_spec hex_per
  have hT_pos : 1 ≤ T := hT_spec.1
  have hT_eq : σ^[T] y = y := hT_spec.2
  have hT_min : ∀ t : ℕ, t < T → 1 ≤ t → σ^[t] y ≠ y := fun t hlt h1 hEq =>
    Nat.find_min hex_per hlt ⟨h1, hEq⟩
  have hσ_mod : ∀ k : ℕ, σ^[k] y = σ^[k % T] y := by
    have hmul : ∀ q r : ℕ, σ^[T * q + r] y = σ^[r] y := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have hrew : T * (q + 1) + r = (T * q + r) + T := by ring
        rw [hrew, Function.iterate_add_apply, hT_eq, ih r]
    intro k
    conv_lhs => rw [← Nat.div_add_mod k T]
    exact hmul (k / T) (k % T)
  have hp_inj : ∀ i₁ i₂ : ℕ, i₁ < T → i₂ < T → σ^[i₁] y = σ^[i₂] y → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 hEq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso
      have hi2 : i₂ = i₁ + (i₂ - i₁) := by omega
      have hc := congrArg (σ_inv^[i₁]) hEq.symm
      rw [hσ_iter_left] at hc
      conv_lhs at hc => rw [hi2, Function.iterate_add_apply, hσ_iter_left]
      exact hT_min (i₂ - i₁) (by omega) (by omega) hc
    · rfl
    · exfalso
      have hi1 : i₁ = i₂ + (i₁ - i₂) := by omega
      have hc := congrArg (σ_inv^[i₂]) hEq
      rw [hσ_iter_left] at hc
      conv_lhs at hc => rw [hi1, Function.iterate_add_apply, hσ_iter_left]
      exact hT_min (i₁ - i₂) (by omega) (by omega) hc
  let P_orb : Finset W := (Finset.range T).image fun i => σ^[i] y
  let Q_orb : Finset W := (Finset.range T).image fun i => m₁ (σ^[i] y)
  let Orb : Finset W := P_orb ∪ Q_orb
  have hmem_P : ∀ k : ℕ, σ^[k] y ∈ P_orb := fun k => by
    rw [hσ_mod k]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
  have hmem_Q : ∀ k : ℕ, m₁ (σ^[k] y) ∈ Q_orb := fun k => by
    rw [hσ_mod k]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
  have hOrb_m1 : ∀ v : W, m₁ v ∈ Orb ↔ v ∈ Orb := by
    have hfwd : ∀ v : W, v ∈ Orb → m₁ v ∈ Orb := by
      intro v hv
      rcases Finset.mem_union.mp hv with hP | hQ
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
        exact Finset.mem_union_right _ (hmem_Q i)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
        rw [hm₁.2]
        exact Finset.mem_union_left _ (hmem_P i)
    exact fun v => ⟨fun h => by simpa [hm₁.2] using hfwd (m₁ v) h, hfwd v⟩
  have hOrb_m2 : ∀ v : W, m₂ v ∈ Orb ↔ v ∈ Orb := by
    have hfwd : ∀ v : W, v ∈ Orb → m₂ v ∈ Orb := by
      intro v hv
      rcases Finset.mem_union.mp hv with hP | hQ
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
        have hstep : σ^[i] y = σ (σ^[i + T - 1] y) := by
          have hidx : (i + T - 1).succ = T * 1 + i := by omega
          rw [← Function.iterate_succ_apply' σ, hidx, hσ_mod (T * 1 + i), Nat.mul_add_mod,
            ← hσ_mod i]
        rw [hstep]
        dsimp [σ]
        rw [hm₂.2]
        exact Finset.mem_union_right _ (hmem_Q (i + T - 1))
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
        change σ (σ^[i] y) ∈ Orb
        rw [← Function.iterate_succ_apply' σ]
        exact Finset.mem_union_left _ (hmem_P (i + 1))
    exact fun v => ⟨fun h => by simpa [hm₂.2] using hfwd (m₂ v) h, hfwd v⟩
  have hy_Orb : y ∈ Orb := Finset.mem_union_left _ (by simpa using hmem_P 0)
  have hw_Orb : w ∈ Orb := by rw [← hm₂_yw]; exact (hOrb_m2 y).mpr hy_Orb
  -- Case 1: `x ∉ Orb` — splice `m₁` on `Orb` with `m₂` outside `Orb`.
  by_cases hx_Orb : x ∈ Orb
  · -- Case 2: `x ∈ Orb` — single-formula Lovász shortcut on the dihedral cycle.
    have hex_j : ∃ j : ℕ, j < T ∧
        s(σ^[j] y, m₁ (σ^[j] y)) = s(x, z) ∧
        (m₁ (σ^[j] y) = z ∨ m₁ (σ^[j] y) = x) := by
      rcases Finset.mem_union.mp hx_Orb with hP | hQ
      · obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hP
        refine ⟨j, Finset.mem_range.mp hj, ?_, Or.inl (by rw [hEq, hm₁_xz])⟩
        rw [hEq, hm₁_xz]
      · obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hQ
        have hpj : σ^[j] y = z := by rw [← hm₁_xz, ← hEq, hm₁.2]
        refine ⟨j, Finset.mem_range.mp hj, ?_, Or.inr hEq⟩
        rw [hEq, hpj, Sym2.eq_swap]
    obtain ⟨j, hj_lt, hpair_xz, hqj_zx⟩ := hex_j
    let qj : W := m₁ (σ^[j] y)
    have hy_qj_edge : s(y, qj) ∈ G.edges := by
      rcases hqj_zx with h1 | h2
      · change s(y, m₁ (σ^[j] y)) ∈ G.edges; rw [h1]; exact hyz
      · change s(y, m₁ (σ^[j] y)) ∈ G.edges; rw [h2]; rwa [Sym2.eq_swap]
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hj_zero : j = 0 := by omega
      have hy_mem : y ∈ s(x, z) := by
        rw [← hpair_xz, hj_zero]
        exact Sym2.mem_mk_left y _
      rcases Sym2.mem_iff.mp hy_mem with rfl | rfl
      · exact hyx_ne rfl
      · exact hyz_ne rfl
    have hlast_eq_w : m₁ (σ^[T - 1] y) = w := by
      have h1 : m₂ (m₁ (σ^[T - 1] y)) = y := by
        change σ (σ^[T - 1] y) = y
        rw [← Function.iterate_succ_apply' σ, show (T - 1).succ = T by omega, hT_eq]
      have h2 := congrArg m₂ h1
      rwa [hm₂.2, hm₂_yw] at h2
    have hj_lt_last : j < T - 1 := by
      by_contra hge
      have hj_eq : j = T - 1 := by omega
      have hw_mem : w ∈ s(x, z) := by
        rw [← hpair_xz, hj_eq, hlast_eq_w]
        exact Sym2.mem_mk_right _ w
      rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
      · exact hwx_ne rfl
      · exact hwz_ne rfl
    let A : Finset W :=
      ((Finset.range (j + 1)).image fun i => σ^[i] y) ∪
      ((Finset.range (j + 1)).image fun i => m₁ (σ^[i] y))
    let S_mid : Finset W :=
      ((Finset.Ico 1 (j + 1)).image fun i => σ^[i] y) ∪
      ((Finset.range j).image fun i => m₁ (σ^[i] y))
    have hy_ne_qj : y ≠ qj := fun hEq => hPQ_disj j 0 hEq.symm
    have hy_not_S : y ∉ S_mid := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp h1
        have hi_bounds := Finset.mem_Ico.mp hi
        have := hp_inj i 0 (by omega) hT_pos hEq
        omega
      · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp h2
        exact hPQ_disj i 0 hEq
    have hqj_not_S : qj ∉ S_mid := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp h1
        exact hPQ_disj j i hEq.symm
      · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp h2
        have hij : σ^[i] y = σ^[j] y := by
          have h1 := congrArg m₁ hEq; simpa [qj, hm₁.2] using h1
        have hi_lt := Finset.mem_range.mp hi
        have h_eq := hp_inj i j (lt_trans hi_lt hj_lt) hj_lt hij
        omega
    have hw_not_S : w ∉ S_mid := by
      intro hmem
      rw [← hlast_eq_w] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp h1
        exact hPQ_disj (T - 1) i hEq.symm
      · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp h2
        have hij : σ^[i] y = σ^[T - 1] y := by
          have := congrArg m₁ hEq; simpa [hm₁.2] using this
        have hi_lt := Finset.mem_range.mp hi
        have := hp_inj i (T - 1) (by omega) (by omega) hij
        omega
    have hS_m2 : ∀ v : W, v ∈ S_mid → m₂ v ∈ S_mid := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        have hi_b := Finset.mem_Ico.mp hi
        have hstep : m₂ (σ^[i] y) = m₁ (σ^[i - 1] y) := by
          have hidx : i = (i - 1) + 1 := by omega
          conv_lhs => rw [hidx, Function.iterate_succ_apply']
          dsimp [σ]
          rw [hm₂.2]
        rw [hstep]
        exact Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
        have hi_lt := Finset.mem_range.mp hi
        change σ (σ^[i] y) ∈ S_mid
        rw [← Function.iterate_succ_apply' σ]
        exact Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hA_eq : A = insert y (insert qj S_mid) := by
      ext v
      simp only [A, S_mid, qj, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_Ico, Finset.mem_insert]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · by_cases hi0 : i = 0
          · subst hi0; exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl ⟨i, ⟨by omega, hi⟩, rfl⟩))
        · by_cases hij : i = j
          · subst hij; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, rfl⟩))
      · rintro (rfl | rfl | ⟨i, ⟨_, hi2⟩, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inl ⟨0, by omega, rfl⟩
        · exact Or.inr ⟨j, by omega, rfl⟩
        · exact Or.inl ⟨i, hi2, rfl⟩
        · exact Or.inr ⟨i, by omega, rfl⟩
    have hA_m1 : ∀ v : W, m₁ v ∈ A ↔ v ∈ A := by
      have hfwd : ∀ v : W, v ∈ A → m₁ v ∈ A := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
          rw [hm₁.2]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
      exact fun v => ⟨fun h => by simpa [hm₁.2] using hfwd (m₁ v) h, hfwd v⟩
    have hxz_in_A : x ∈ A ∧ z ∈ A := by
      have hpj_A : σ^[j] y ∈ A := Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      have hqj_A : qj ∈ A := Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      rcases Sym2.eq_iff.mp hpair_xz with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · exact ⟨hpj_A, hqj_A⟩
      · rw [← h1, ← h2]; exact ⟨hqj_A, hpj_A⟩
    let m : W → W := fun v =>
      if v = y then qj
      else if v = qj then y
      else if v ∈ S_mid then m₂ v
      else m₁ v
    apply hno
    refine ⟨m, ⟨fun v => ?_, fun v => ?_⟩, fun v => ?_⟩
    · dsimp [m]
      by_cases hvy : v = y
      · subst hvy; simp only [↓reduceIte]; exact hy_ne_qj.symm
      · by_cases hvq : v = qj
        · rw [hvq]; simp only [hy_ne_qj.symm, ↓reduceIte]; exact hy_ne_qj
        · by_cases hvS : v ∈ S_mid
          · simp [hvy, hvq, hvS, hm₂.1 v]
          · simp [hvy, hvq, hvS, hm₁.1 v]
    · dsimp [m]
      by_cases hvy : v = y
      · subst hvy; simp only [↓reduceIte, hy_ne_qj.symm]
      · by_cases hvq : v = qj
        · rw [hvq]; simp only [hy_ne_qj.symm, ↓reduceIte]
        · by_cases hvS : v ∈ S_mid
          · have hm2S := hS_m2 v hvS
            have hm2_ny : m₂ v ≠ y := fun h => hy_not_S (h ▸ hm2S)
            have hm2_nq : m₂ v ≠ qj := fun h => hqj_not_S (h ▸ hm2S)
            simp [hvy, hvq, hvS, hm2S, hm2_ny, hm2_nq, hm₂.2 v]
          · have hv_notA : v ∉ A := by rw [hA_eq]; simp [hvy, hvq, hvS]
            have hm1_notA : m₁ v ∉ A := mt (hA_m1 v).mp hv_notA
            rw [hA_eq] at hm1_notA
            simp only [Finset.mem_insert, not_or] at hm1_notA
            simp [hvy, hvq, hvS, hm1_notA.1, hm1_notA.2.1, hm1_notA.2.2, hm₁.2 v]
    · dsimp [m]
      by_cases hvy : v = y
      · subst hvy; simp only [↓reduceIte]; exact hy_qj_edge
      · by_cases hvq : v = qj
        · rw [hvq]; simp only [hy_ne_qj.symm, ↓reduceIte, Sym2.eq_swap]; exact hy_qj_edge
        · by_cases hvS : v ∈ S_mid
          · simp only [hvy, hvq, hvS, ↓reduceIte]
            rcases hE₂ v with hEq | hG
            · exfalso
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hvy rfl
              · exact hw_not_S hvS
            · exact hG
          · simp only [hvy, hvq, hvS, ↓reduceIte]
            have hv_notA : v ∉ A := by rw [hA_eq]; simp [hvy, hvq, hvS]
            rcases hE₁ v with hEq | hG
            · exfalso
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hv_notA hxz_in_A.1
              · exact hv_notA hxz_in_A.2
            · exact hG
  · -- Case 1 proof (`x ∉ Orb`).
    have hz_not_Orb : z ∉ Orb := by
      rw [← hm₁_xz]; exact mt (hOrb_m1 x).mp hx_Orb
    let m : W → W := fun v => if v ∈ Orb then m₁ v else m₂ v
    apply hno
    refine ⟨m, ⟨fun v => ?_, fun v => ?_⟩, fun v => ?_⟩
    · dsimp [m]; split_ifs <;> [exact hm₁.1 v; exact hm₂.1 v]
    · dsimp [m]
      by_cases hv : v ∈ Orb
      · have hm1v : m₁ v ∈ Orb := (hOrb_m1 v).mpr hv
        simp [hv, hm1v, hm₁.2 v]
      · have hm2v : m₂ v ∉ Orb := mt (hOrb_m2 v).mp hv
        simp [hv, hm2v, hm₂.2 v]
    · dsimp [m]
      by_cases hv : v ∈ Orb
      · simp only [hv, ↓reduceIte]
        rcases hE₁ v with hEq | hG
        · exfalso
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hx_Orb hv
          · exact hz_not_Orb hv
        · exact hG
      · simp only [hv, ↓reduceIte]
        rcases hE₂ v with hEq | hG
        · exfalso
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hv hy_Orb
          · exact hv hw_Orb
        · exact hG

/-- Inductive clique-and-apex FPF-matching builder on an even-sized subset `S : Finset W`:
if `U ⊆ S` is `G`-universal toward `S`, `Ds : List (Finset W)` partitions `S \ U` into pairwise-disjoint
`G`-cliques, and `(Ds.countP (fun D => D.card % 2 == 1)) ≤ U.card`, then `S` admits an internal
FPF matching in `G`. -/
theorem clique_universal_fpf_on_subset {W : Type*} [DecidableEq W]
    (G : UndirGraph W) :
    ∀ (k : ℕ) (S U : Finset W) (Ds : List (Finset W)),
      S.card = 2 * k →
      U ⊆ S →
      (∀ u ∈ U, ∀ z ∈ S, z ≠ u → s(u, z) ∈ G.edges) →
      Ds.Pairwise Disjoint →
      (∀ v : W, v ∈ S \ U ↔ ∃ D ∈ Ds, v ∈ D) →
      (∀ D ∈ Ds, ∀ a ∈ D, ∀ b ∈ D, a ≠ b → s(a, b) ∈ G.edges) →
      (Ds.countP fun D => D.card % 2 == 1) ≤ U.card →
      ∃ m : W → W,
        (∀ v ∈ S, m v ∈ S ∧ m v ≠ v ∧ m (m v) = v ∧ s(v, m v) ∈ G.edges) := by
  intro k
  induction k with
  | zero =>
    intro S _ _ hScard _ _ _ _ _ _
    have hEmpty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hEmpty
    exact ⟨id, fun _ hv => absurd hv (Finset.notMem_empty _)⟩
  | succ k ih =>
    intro S U Ds hScard hU_sub hU_univ hDs_disj hDs_cov hDs_cliq hodd_le
    -- Splice helper extending an FPF matching `m'` on `S \ {a, b}` by `a ↔ b`.
    have splicePair : ∀ {a b : W},
        a ∈ S → b ∈ S → a ≠ b → s(a, b) ∈ G.edges →
        (∃ m' : W → W, ∀ v ∈ (S.erase a).erase b,
          m' v ∈ (S.erase a).erase b ∧ m' v ≠ v ∧ m' (m' v) = v ∧ s(v, m' v) ∈ G.edges) →
        ∃ m : W → W, ∀ v ∈ S, m v ∈ S ∧ m v ≠ v ∧ m (m v) = v ∧ s(v, m v) ∈ G.edges := by
      intro a b haS hbS hab hedge hex
      obtain ⟨m', hm'⟩ := hex
      let m : W → W := fun v => if v = a then b else if v = b then a else m' v
      refine ⟨m, fun v hvS => ?_⟩
      dsimp [m]
      by_cases hva : v = a
      · rw [hva]
        have hma : (if a = a then b else if a = b then a else m' a) = b := by simp
        have hmb : (if b = a then b else if b = b then a else m' b) = a := by simp [hab.symm]
        rw [hma, hmb]
        exact ⟨hbS, hab.symm, rfl, hedge⟩
      · by_cases hvb : v = b
        · rw [hvb]
          have hma : (if a = a then b else if a = b then a else m' a) = b := by simp
          have hmb : (if b = a then b else if b = b then a else m' b) = a := by simp [hab.symm]
          rw [hmb, hma]
          exact ⟨haS, hab, rfl, by rwa [Sym2.eq_swap]⟩
        · have hv' : v ∈ (S.erase a).erase b :=
            Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvS⟩⟩
          obtain ⟨hm_mem, hm_ne, hm_inv, hm_e⟩ := hm' v hv'
          have hmb : m' v ≠ b := (Finset.mem_erase.mp hm_mem).1
          have hma : m' v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hm_mem).2).1
          have hmS : m' v ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hm_mem).2).2
          simp [hva, hvb, hma, hmb, hmS, hm_ne, hm_inv, hm_e]
    have hdisj_of_ne : ∀ {A B : Finset W}, A ∈ Ds → B ∈ Ds → A ≠ B → Disjoint A B := by
      intro A B hA hB hne
      obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hB
      have hp := List.pairwise_append.mp hDs_disj
      rcases List.mem_append.mp hA with h1 | h2
      · exact hp.2.2 A h1 B List.mem_cons_self
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact ((List.pairwise_cons.mp hp.2.1).1 A h2').symm
    -- Case 1: Some clique `D ∈ Ds` has `2 ≤ D.card`.
    by_cases hbig : ∃ D ∈ Ds, 2 ≤ D.card
    · obtain ⟨D₀, hD₀_mem, hD₀_two⟩ := hbig
      obtain ⟨a, haD, b, hbD, hab⟩ := Finset.one_lt_card.mp (show 1 < D₀.card by omega)
      have haSU : a ∈ S \ U := (hDs_cov a).mpr ⟨D₀, hD₀_mem, haD⟩
      have hbSU : b ∈ S \ U := (hDs_cov b).mpr ⟨D₀, hD₀_mem, hbD⟩
      have haS : a ∈ S := (Finset.mem_sdiff.mp haSU).1
      have hbS : b ∈ S := (Finset.mem_sdiff.mp hbSU).1
      have ha_notU : a ∉ U := (Finset.mem_sdiff.mp haSU).2
      have hb_notU : b ∉ U := (Finset.mem_sdiff.mp hbSU).2
      let S' := (S.erase a).erase b
      let Ds' := Ds.map fun D => (D.erase a).erase b
      apply splicePair haS hbS hab (hDs_cliq D₀ hD₀_mem a haD b hbD hab)
      refine ih S' U Ds' ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have hb_mem : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem haS]
        omega
      · intro u hu
        exact Finset.mem_erase.mpr
          ⟨fun h => hb_notU (h ▸ hu), Finset.mem_erase.mpr ⟨fun h => ha_notU (h ▸ hu), hU_sub hu⟩⟩
      · intro u hu z hz hzu
        exact hU_univ u hu z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)) hzu
      · rw [List.pairwise_map]
        refine hDs_disj.imp fun {D₁ D₂} hdisj => ?_
        exact Disjoint.mono (Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          (Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hdisj
      · intro v
        simp only [S', Ds', Finset.mem_sdiff, Finset.mem_erase, List.mem_map]
        constructor
        · rintro ⟨⟨hvb, hva, hvS⟩, hvU⟩
          obtain ⟨D, hD, hvD⟩ := (hDs_cov v).mp (Finset.mem_sdiff.mpr ⟨hvS, hvU⟩)
          exact ⟨(D.erase a).erase b, ⟨D, hD, rfl⟩,
            Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvD⟩⟩⟩
        · rintro ⟨_, ⟨D, hD, rfl⟩, hvD'⟩
          have hvb := (Finset.mem_erase.mp hvD').1
          have hva := (Finset.mem_erase.mp (Finset.mem_erase.mp hvD').2).1
          have hvD := (Finset.mem_erase.mp (Finset.mem_erase.mp hvD').2).2
          have hvSU := Finset.mem_sdiff.mp ((hDs_cov v).mpr ⟨D, hD, hvD⟩)
          exact ⟨⟨hvb, hva, hvSU.1⟩, hvSU.2⟩
      · intro D' hD' x hx y hy hxy
        obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
        exact hDs_cliq D hD x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) hxy
      · -- Parity of `(D.erase a).erase b` equals parity of `D` for every `D ∈ Ds`!
        have hpar : ∀ D ∈ Ds,
            (((D.erase a).erase b).card % 2 == 1) = (D.card % 2 == 1) := by
          intro D hD
          by_cases hEq : D = D₀
          · rw [hEq]
            have hb_e : b ∈ D₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbD⟩
            rw [Finset.card_erase_of_mem hb_e, Finset.card_erase_of_mem haD]
            have hmod : (D₀.card - 1 - 1) % 2 = D₀.card % 2 := by omega
            rw [hmod]
          · have hdisjD : Disjoint D D₀ := hdisj_of_ne hD hD₀_mem hEq
            have ha_notD : a ∉ D := fun h => Finset.disjoint_left.mp hdisjD h haD
            have hb_notD : b ∉ D := fun h => Finset.disjoint_left.mp hdisjD h hbD
            rw [Finset.erase_eq_of_notMem ha_notD, Finset.erase_eq_of_notMem hb_notD]
        rw [show (Ds'.countP fun D => D.card % 2 == 1) =
            (Ds.countP fun D => D.card % 2 == 1) from by
          dsimp [Ds']
          rw [List.countP_map]
          refine List.countP_congr fun D hD => ?_
          simpa [Function.comp] using hpar D hD]
        exact hodd_le
    · -- Case 2: Every `D ∈ Ds` has `D.card ≤ 1`.
      push Not at hbig
      by_cases hne_SU : (S \ U).Nonempty
      · -- Subcase 2a: Pick `a ∈ S \ U`; its block `D₀ = {a}` is odd, so `1 ≤ U.card`.
        obtain ⟨a, haSU⟩ := hne_SU
        obtain ⟨D₀, hD₀_mem, haD₀⟩ := (hDs_cov a).mp haSU
        have hD₀_card : D₀.card = 1 :=
          le_antisymm (Nat.le_of_lt_succ (hbig D₀ hD₀_mem)) (Finset.card_pos.mpr ⟨a, haD₀⟩)
        have hD₀_eq : D₀ = {a} := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hD₀_card
          rw [hz] at haD₀ ⊢
          rw [Finset.mem_singleton.mp haD₀]
        have hodd_pos : 1 ≤ (Ds.countP fun D => D.card % 2 == 1) := by
          apply Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨D₀, hD₀_mem, ?_⟩)
          simp [hD₀_card]
        have hU_ne : U.Nonempty := Finset.card_pos.mp (le_trans hodd_pos hodd_le)
        obtain ⟨u, huU⟩ := hU_ne
        have haS : a ∈ S := (Finset.mem_sdiff.mp haSU).1
        have ha_notU : a ∉ U := (Finset.mem_sdiff.mp haSU).2
        have huS : u ∈ S := hU_sub huU
        have hua_ne : u ≠ a := fun h => ha_notU (h ▸ huU)
        let S' := (S.erase u).erase a
        let U' := U.erase u
        let Ds' := Ds.map fun D => D.erase a
        apply splicePair huS haS hua_ne (hU_univ u huU a haS hua_ne.symm)
        refine ih S' U' Ds' ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · have ha_mem : a ∈ S.erase u := Finset.mem_erase.mpr ⟨hua_ne.symm, haS⟩
          rw [Finset.card_erase_of_mem ha_mem, Finset.card_erase_of_mem huS]
          omega
        · intro z hz
          have hzu := (Finset.mem_erase.mp hz).1
          have hzU := (Finset.mem_erase.mp hz).2
          exact Finset.mem_erase.mpr ⟨fun h => ha_notU (h ▸ hzU),
            Finset.mem_erase.mpr ⟨hzu, hU_sub hzU⟩⟩
        · intro z hz y hy hyz
          exact hU_univ z (Finset.mem_of_mem_erase hz)
            y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) hyz
        · rw [List.pairwise_map]
          exact hDs_disj.imp fun hdisj =>
            Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj
        · intro v
          simp only [S', U', Ds', Finset.mem_sdiff, Finset.mem_erase, List.mem_map]
          constructor
          · rintro ⟨⟨hva, hvu, hvS⟩, hvU'⟩
            have hv_notU : v ∉ U := fun hvU => hvU' ⟨hvu, hvU⟩
            obtain ⟨D, hD, hvD⟩ := (hDs_cov v).mp (Finset.mem_sdiff.mpr ⟨hvS, hv_notU⟩)
            exact ⟨D.erase a, ⟨D, hD, rfl⟩, Finset.mem_erase.mpr ⟨hva, hvD⟩⟩
          · rintro ⟨_, ⟨D, hD, rfl⟩, hvD'⟩
            have hva := (Finset.mem_erase.mp hvD').1
            have hvD := (Finset.mem_erase.mp hvD').2
            have hvSU := Finset.mem_sdiff.mp ((hDs_cov v).mpr ⟨D, hD, hvD⟩)
            exact ⟨⟨hva, fun hvu => hvSU.2 (hvu ▸ huU), hvSU.1⟩, fun h => hvSU.2 h.2⟩
        · intro D' hD' x hx y hy hxy
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
          exact hDs_cliq D hD x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
        · -- `D₀.erase a = ∅` loses `1` odd part while all `D ≠ D₀` are unchanged!
          have hdrop : (Ds'.countP fun D => D.card % 2 == 1) + 1 ≤
              (Ds.countP fun D => D.card % 2 == 1) := by
            obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hD₀_mem
            have hp_app := List.pairwise_append.mp hDs_disj
            have hnot1 : ∀ D ∈ l₁, a ∉ D := fun D hD ha =>
              Finset.disjoint_left.mp (hp_app.2.2 D hD D₀ List.mem_cons_self) ha haD₀
            have hnot2 : ∀ D ∈ l₂, a ∉ D := fun D hD ha =>
              Finset.disjoint_left.mp ((List.pairwise_cons.mp hp_app.2.1).1 D hD) haD₀ ha
            dsimp [Ds']
            rw [List.map_append, List.map_cons, List.countP_append, List.countP_cons,
              List.countP_append, List.countP_cons]
            have hc1 : ((l₁.map fun D => D.erase a).countP fun D => D.card % 2 == 1) =
                (l₁.countP fun D => D.card % 2 == 1) := by
              rw [List.countP_map]
              refine List.countP_congr fun D hD => ?_
              dsimp [Function.comp]
              rw [Finset.erase_eq_of_notMem (hnot1 D hD)]
            have hc2 : ((l₂.map fun D => D.erase a).countP fun D => D.card % 2 == 1) =
                (l₂.countP fun D => D.card % 2 == 1) := by
              rw [List.countP_map]
              refine List.countP_congr fun D hD => ?_
              dsimp [Function.comp]
              rw [Finset.erase_eq_of_notMem (hnot2 D hD)]
            rw [hc1, hc2, hD₀_eq]
            simp
          rw [Finset.card_erase_of_mem huU]
          omega
      · -- Subcase 2b: `S \ U = ∅`, so `S = U` (`2 ≤ U.card`).
        rw [Finset.not_nonempty_iff_eq_empty] at hne_SU
        have hSU_eq : S = U := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp hne_SU) hU_sub
        obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ :=
          Finset.one_lt_card.mp (show 1 < U.card by rw [← hSU_eq, hScard]; omega)
        let S' := (S.erase u₁).erase u₂
        apply splicePair (hSU_eq ▸ hu₁) (hSU_eq ▸ hu₂) hu₁₂
          (hU_univ u₁ hu₁ u₂ (hSU_eq ▸ hu₂) hu₁₂.symm)
        refine ih S' S' [] ?_ (Subset.refl _) ?_ List.Pairwise.nil ?_ ?_ ?_
        · have hu₂_mem : u₂ ∈ S.erase u₁ := Finset.mem_erase.mpr ⟨hu₁₂.symm, hSU_eq ▸ hu₂⟩
          rw [Finset.card_erase_of_mem hu₂_mem, Finset.card_erase_of_mem (hSU_eq ▸ hu₁)]
          omega
        · intro z hz y hy hyz
          have hzU : z ∈ U := hSU_eq ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
          have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
          exact hU_univ z hzU y hyS hyz
        · intro v; simp
        · intro _ h; cases h
        · simp

/-- **Strong Tutte–Berge Minimax Theorem (`exists_tutteBergeDecomposition_eq_maxMatchingSize`):**
Every finite loopless graph `H : UndirGraph V` admits a `TutteBergeDecomposition H` whose
capacity equals `maxMatchingSize H`. -/
theorem exists_tutteBergeDecomposition_eq_maxMatchingSize
    {V : Type*} [Fintype V] [DecidableEq V] (H : UndirGraph V) :
    ∃ T : TutteBergeDecomposition H, T.capacity = maxMatchingSize H := by
  classical
  let k := maxMatchingSize H
  have h2k_le : 2 * k ≤ Fintype.card V := by
    have hne : (H.edges.powerset.filter IsMatching).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
         ⟨fun _ he => absurd he (Finset.notMem_empty _),
          fun _ he => absurd he (Finset.notMem_empty _)⟩⟩⟩
    obtain ⟨M, hM, hMeq⟩ := Finset.exists_mem_eq_sup' hne Finset.card
    have hkM : k = M.card := by
      dsimp [k]; unfold maxMatchingSize; rw [← Finset.sup'_eq_sup hne, hMeq]
    rw [hkM, ← card_edgeVerts_of_isMatching M (Finset.mem_filter.mp hM).2]
    exact Finset.card_le_univ _
  -- Trivial near-perfect case: `Fintype.card V ≤ 2 * k + 1` (`U = ∅`, `Ds = ∅` or `{univ}`).
  by_cases hnear : Fintype.card V ≤ 2 * k + 1
  · by_cases hV0 : Fintype.card V = 0
    · have hk0 : k = 0 := by omega
      let T₀ : TutteBergeDecomposition H := {
        U := ∅
        Ds := ∅
        nonempty_parts := fun _ h => absurd h (Finset.notMem_empty _)
        disjoint_parts := fun _ h => absurd (Finset.mem_coe.mp h) (Finset.notMem_empty _)
        union_eq := by
          have : (Finset.univ : Finset V) = ∅ := Finset.card_eq_zero.mp hV0
          simp [this]
        no_cross_edges := fun _ h => absurd h (Finset.notMem_empty _)
      }
      refine ⟨T₀, ?_⟩
      dsimp [k] at hk0
      simp [TutteBergeDecomposition.capacity, T₀, hk0]
    · let T₁ : TutteBergeDecomposition H := {
        U := ∅
        Ds := {Finset.univ}
        nonempty_parts := fun D hD => by
          rw [Finset.mem_singleton.mp hD]
          exact Finset.card_pos.mp (Nat.pos_of_ne_zero hV0)
        disjoint_parts := fun _ h1 _ h2 hne =>
          absurd ((Finset.mem_singleton.mp (Finset.mem_coe.mp h1)).trans
            (Finset.mem_singleton.mp (Finset.mem_coe.mp h2)).symm) hne
        union_eq := by simp
        no_cross_edges := fun D₁ h1 D₂ h2 hne =>
          absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hne
      }
      refine ⟨T₁, ?_⟩
      have hcap : T₁.capacity = Fintype.card V / 2 := by
        simp [TutteBergeDecomposition.capacity, T₁]
      omega
  · -- Non-trivial deficiency: pad `H` with `d = |V| - 2 * (k + 1)` universal apex vertices!
    push Not at hnear
    let d : ℕ := Fintype.card V - 2 * (k + 1)
    let W := V ⊕ Fin d
    let allLoopless : Finset (Sym2 W) :=
      ((Finset.univ : Finset (W × W)).filter fun p => p.1 ≠ p.2).image fun p => s(p.1, p.2)
    have hmem_allLoopless : ∀ e : Sym2 W, e ∈ allLoopless ↔ ¬ e.IsDiag := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [allLoopless, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists, Sym2.mk_isDiag_iff]
        exact ⟨fun ⟨a', b', hne, hEq⟩ => by
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm,
          fun hne => ⟨a, b, hne, rfl⟩⟩
    let padEdges : Finset (Sym2 W) :=
      (H.edges.image fun e => Sym2.map Sum.inl e) ∪
      (allLoopless.filter fun e => ∃ j : Fin d, Sum.inr j ∈ e)
    let H_pad : UndirGraph W := {
      edges := padEdges
      loopless := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h1
          induction e₀ using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := by simpa [Sym2.IsDiag] using H.loopless _ he₀
            change ¬ (s(Sum.inl u, Sum.inl v)).IsDiag
            rw [Sym2.mk_isDiag_iff]
            exact fun hEq => huv (Sum.inl_injective hEq)
        · exact (hmem_allLoopless e).mp (Finset.mem_filter.mp h2).1
    }
    -- `H_pad` has NO FPF matching (otherwise `H` would have a matching of size `≥ k + 1`).
    have hno_pad : ¬ HasFPFMatching H_pad := by
      rintro ⟨m, hm, hmE⟩
      have hm_inj : Function.Injective m := Function.Involutive.injective hm.2
      let V_in : Finset V := (Finset.univ : Finset V).filter fun v =>
        ∃ v' : V, m (Sum.inl v) = Sum.inl v'
      let V_out : Finset V := (Finset.univ : Finset V).filter fun v =>
        ¬ ∃ v' : V, m (Sum.inl v) = Sum.inl v'
      have hV_split : Fintype.card V = V_in.card + V_out.card := by
        simpa [V_in, V_out] using
          (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (p := fun v : V => ∃ v' : V, m (Sum.inl v) = Sum.inl v')).symm
      have hout_le : V_out.card ≤ d := by
        have hsub : V_out.image (fun v => m (Sum.inl v)) ⊆
            (Finset.univ : Finset (Fin d)).image Sum.inr := by
          intro z hz
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
          have hnot := (Finset.mem_filter.mp hv).2
          rcases h : m (Sum.inl v) with v' | j
          · exact absurd ⟨v', h⟩ hnot
          · exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j)
        calc V_out.card = (V_out.image fun v => m (Sum.inl v)).card :=
              (Finset.card_image_of_injective _ (hm_inj.comp Sum.inl_injective)).symm
          _ ≤ ((Finset.univ : Finset (Fin d)).image Sum.inr).card := Finset.card_le_card hsub
          _ = d := by
              rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
                Fintype.card_fin]
      let g : V → Sym2 V := fun v =>
        match m (Sum.inl v) with
        | Sum.inl v' => s(v, v')
        | Sum.inr _ => s(v, v)
      let M_V : Finset (Sym2 V) := V_in.image g
      have hMV_sub : M_V ⊆ H.edges := by
        intro e he
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨v', hv'⟩ := (Finset.mem_filter.mp hv).2
        dsimp [g]
        rw [hv']
        dsimp only
        have hpad_e := hmE (Sum.inl v)
        rw [hv'] at hpad_e
        rcases Finset.mem_union.mp hpad_e with h1 | h2
        · obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp h1
          induction e₀ using Sym2.ind with
          | _ a b =>
            change s(Sum.inl a, Sum.inl b) = s(Sum.inl v, Sum.inl v') at hEq
            rcases Sym2.eq_iff.mp hEq with ⟨hL, hR⟩ | ⟨hL, hR⟩
            · cases hL; cases hR; exact he₀
            · cases hL; cases hR; rwa [Sym2.eq_swap]
        · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp h2).2
          rcases Sym2.mem_iff.mp hj with hL | hR
          · cases hL
          · cases hR
      have hMV_match : IsMatching M_V := by
        refine ⟨fun e he => H.loopless e (hMV_sub he), fun e₁ he₁ e₂ he₂ hne u hu => ?_⟩
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp he₂
        obtain ⟨v₁', hv₁'⟩ := (Finset.mem_filter.mp hv₁).2
        obtain ⟨v₂', hv₂'⟩ := (Finset.mem_filter.mp hv₂).2
        have hg1 : g v₁ = s(v₁, v₁') := by dsimp [g]; rw [hv₁']
        have hg2 : g v₂ = s(v₂, v₂') := by dsimp [g]; rw [hv₂']
        rw [hg1] at hu
        rw [hg2] at hu
        have hpair_eq : ∀ {a a' : V}, m (Sum.inl a) = Sum.inl a' → u ∈ s(a, a') →
            s(a, a') = g u ∧ u ∈ V_in := by
          intro a a' hma hua
          rcases Sym2.mem_iff.mp hua with rfl | rfl
          · refine ⟨by dsimp [g]; rw [hma],
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨a', hma⟩⟩⟩
          · have hma' : m (Sum.inl u) = Sum.inl a := by rw [← hma, hm.2]
            refine ⟨by dsimp [g]; rw [hma', Sym2.eq_swap],
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨a, hma'⟩⟩⟩
        have h1 := (hpair_eq hv₁' hu.1).1
        have h2 := (hpair_eq hv₂' hu.2).1
        exact hne (by rw [hg1, hg2, h1, h2])
      have hVin_sub : V_in ⊆ edgeVerts M_V := by
        intro v hv
        obtain ⟨v', hv'⟩ := (Finset.mem_filter.mp hv).2
        refine Finset.mem_biUnion.mpr ⟨g v, Finset.mem_image_of_mem g hv, ?_⟩
        dsimp [g]; rw [hv']
        exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left v v')
      have hVin_le : V_in.card ≤ 2 * M_V.card := by
        rw [← card_edgeVerts_of_isMatching M_V hMV_match]
        exact Finset.card_le_card hVin_sub
      have hMV_le_k : M_V.card ≤ k := card_le_maxMatchingSize H M_V hMV_sub hMV_match
      omega
    -- Pick an edge-maximal loopless supergraph `Gmax` of `H_pad` on `W` lacking an FPF matching.
    let noFPFOn : Finset (Sym2 W) → Prop := fun E =>
      ¬ ∃ m : W → W, IsFPFInvolution m ∧ ∀ w : W, s(w, m w) ∈ E
    let candE : Finset (Finset (Sym2 W)) :=
      allLoopless.powerset.filter fun E => H_pad.edges ⊆ E ∧ noFPFOn E
    have hpad_sub_all : H_pad.edges ⊆ allLoopless := fun e he =>
      (hmem_allLoopless e).mpr (H_pad.loopless e he)
    have hcand_ne : candE.Nonempty :=
      ⟨H_pad.edges, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hpad_sub_all, Subset.refl _, hno_pad⟩⟩
    obtain ⟨Emax, hEmax_mem, hEmax_sup⟩ := Finset.exists_mem_eq_sup' hcand_ne Finset.card
    rw [Finset.mem_filter, Finset.mem_powerset] at hEmax_mem
    let Gmax : UndirGraph W := {
      edges := Emax
      loopless := fun e he => (hmem_allLoopless e).mp (hEmax_mem.1 he)
    }
    have hGmax_no : ¬ HasFPFMatching Gmax := hEmax_mem.2.2
    have hGmax_max : ∀ a b : W, a ≠ b → s(a, b) ∉ Gmax.edges →
        ∃ m : W → W, IsFPFInvolution m ∧
          ∀ v : W, s(v, m v) = s(a, b) ∨ s(v, m v) ∈ Gmax.edges := by
      intro a b hab hnot
      by_contra hno_ins
      push Not at hno_ins
      let Eins := insert s(a, b) Emax
      have hEins_mem : Eins ∈ candE := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
        · refine Finset.insert_subset_iff.mpr ⟨?_, hEmax_mem.1⟩
          exact (hmem_allLoopless _).mpr (by simpa [Sym2.IsDiag] using hab)
        · exact Subset.trans hEmax_mem.2.1 (Finset.subset_insert _ _)
        · rintro ⟨m, hm, hmE⟩
          obtain ⟨v, hv⟩ := hno_ins m hm
          rcases Finset.mem_insert.mp (hmE v) with h1 | h2
          · exact hv.1 h1
          · exact hv.2 h2
      have hle_sup : Eins.card ≤ candE.sup' hcand_ne Finset.card :=
        Finset.le_sup' (f := Finset.card) hEins_mem
      have hcard_ins : Eins.card = Emax.card + 1 := Finset.card_insert_of_notMem hnot
      rw [hEmax_sup] at hle_sup
      omega
    -- Universal vertices `U_W` of `Gmax`.
    let U_W : Finset W := (Finset.univ : Finset W).filter fun u =>
      ∀ z : W, z ≠ u → s(u, z) ∈ Gmax.edges
    -- Lovász transitivity: on `W \ U_W`, `a = b ∨ s(a, b) ∈ Gmax.edges` is transitive!
    have htrans : ∀ x y z : W,
        x ∉ U_W → y ∉ U_W → z ∉ U_W →
        s(x, y) ∈ Gmax.edges → s(y, z) ∈ Gmax.edges → x ≠ z →
        s(x, z) ∈ Gmax.edges := by
      intro x y z _ hyU _ hxy hyz hxz_ne
      by_contra hxz_not
      have hy_not_univ : ¬ ∀ w : W, w ≠ y → s(y, w) ∈ Gmax.edges := fun hall =>
        hyU (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hall⟩)
      push Not at hy_not_univ
      obtain ⟨w, hwy_ne, hyw_not⟩ := hy_not_univ
      obtain ⟨m₁, hm₁, hE₁⟩ := hGmax_max x z hxz_ne hxz_not
      obtain ⟨m₂, hm₂, hE₂⟩ := hGmax_max y w hwy_ne.symm hyw_not
      exact lovasz_two_involution_shortcut Gmax hGmax_no hxz_ne hwy_ne.symm
        hxy hyz hxz_not hyw_not hm₁ hm₂ hE₁ hE₂
    -- Every apex `Sum.inr j` is already in `U_W`.
    have hinr_UW : ∀ j : Fin d, Sum.inr j ∈ U_W := by
      intro j
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => hEmax_mem.2.1 ?_⟩
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ⟨j, Sym2.mem_mk_left _ _⟩⟩)
      exact (hmem_allLoopless _).mpr (by simpa [Sym2.IsDiag] using hz.symm)
    let U_V : Finset V := (Finset.univ : Finset V).filter fun v => Sum.inl v ∈ U_W
    have hUW_eq : U_W = U_V.image Sum.inl ∪ (Finset.univ : Finset (Fin d)).image Sum.inr := by
      ext w
      rcases w with v | j
      · simp only [U_V, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun h => Or.inl ⟨v, h, rfl⟩,
          fun h => h.elim (fun ⟨a, ha, hEq⟩ => Sum.inl_injective hEq ▸ ha)
            (fun ⟨_, hEq⟩ => by cases hEq)⟩
      · simp [hinr_UW j]
    have hUW_card : U_W.card = U_V.card + d := by
      rw [hUW_eq, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      · refine Finset.disjoint_left.mpr fun x hxL hxR => ?_
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxL
        obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hxR
        cases hEq
    -- Equivalence classes of `a = b ∨ s(inl a, inl b) ∈ Gmax.edges` on `Finset.univ \ U_V`.
    let relV : V → V → Prop := fun a b => a = b ∨ s(Sum.inl a, Sum.inl b) ∈ Gmax.edges
    have hrel_symm : ∀ a b : V, relV a b → relV b a := by
      rintro a b (rfl | hab)
      · exact Or.inl rfl
      · exact Or.inr (by rwa [Sym2.eq_swap])
    have hrel_trans : ∀ a b c : V,
        a ∈ Finset.univ \ U_V → b ∈ Finset.univ \ U_V → c ∈ Finset.univ \ U_V →
        relV a b → relV b c → relV a c := by
      intro a b c ha hb hc hab hbc
      by_cases hac : a = c
      · exact Or.inl hac
      · rcases hab with rfl | hab_e
        · exact hbc
        · rcases hbc with rfl | hbc_e
          · exact Or.inr hab_e
          · have haW : Sum.inl a ∉ U_W := fun h => (Finset.mem_sdiff.mp ha).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
            have hbW : Sum.inl b ∉ U_W := fun h => (Finset.mem_sdiff.mp hb).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
            have hcW : Sum.inl c ∉ U_W := fun h => (Finset.mem_sdiff.mp hc).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
            exact Or.inr (htrans _ _ _ haW hbW hcW hab_e hbc_e (fun h => hac (Sum.inl_injective h)))
    let clsOf : V → Finset V := fun a =>
      (Finset.univ \ U_V).filter fun b => relV a b
    let Ds : Finset (Finset V) := (Finset.univ \ U_V).image clsOf
    have hcls_eq : ∀ {a b : V}, a ∈ Finset.univ \ U_V → b ∈ Finset.univ \ U_V →
        relV a b → clsOf a = clsOf b := by
      intro a b ha hb hab
      ext c
      simp only [clsOf, Finset.mem_filter]
      exact ⟨fun ⟨hc, hac⟩ => ⟨hc, hrel_trans b a c hb ha hc (hrel_symm a b hab) hac⟩,
        fun ⟨hc, hbc⟩ => ⟨hc, hrel_trans a b c ha hb hc hab hbc⟩⟩
    have hT_disj : (Ds : Set (Finset V)).PairwiseDisjoint id := by
      intro D₁ hD₁ D₂ hD₂ hne
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hD₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hD₂
      refine Finset.disjoint_left.mpr fun c hc1 hc2 => hne ?_
      have hc_mem := (Finset.mem_filter.mp hc1).1
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      exact (hcls_eq ha₁ hc_mem h1).trans (hcls_eq ha₂ hc_mem h2).symm
    let T_decomp : TutteBergeDecomposition H := {
      U := U_V
      Ds := Ds
      nonempty_parts := by
        intro D hD
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hD
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, Or.inl rfl⟩⟩
      disjoint_parts := hT_disj
      union_eq := by
        ext v
        simp only [Ds, Finset.mem_biUnion, Finset.mem_image, id_eq]
        constructor
        · rintro ⟨_, ⟨a, _, rfl⟩, hv⟩
          exact (Finset.mem_filter.mp hv).1
        · intro hv
          exact ⟨clsOf v, ⟨v, hv, rfl⟩, Finset.mem_filter.mpr ⟨hv, Or.inl rfl⟩⟩
      no_cross_edges := by
        intro D₁ hD₁ D₂ hD₂ hne u hu v hv huvH
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hD₁
        obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hD₂
        have hu_mem := (Finset.mem_filter.mp hu).1
        have hv_mem := (Finset.mem_filter.mp hv).1
        have huv_Gmax : s(Sum.inl u, Sum.inl v) ∈ Gmax.edges :=
          hEmax_mem.2.1 (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨s(u, v), huvH, rfl⟩))
        have hv_in_1 : v ∈ clsOf a₁ := Finset.mem_filter.mpr
          ⟨hv_mem, hrel_trans a₁ u v ha₁ hu_mem hv_mem (Finset.mem_filter.mp hu).2
            (Or.inr huv_Gmax)⟩
        exact Finset.disjoint_left.mp (hT_disj hD₁ hD₂ hne) hv_in_1 hv
    }
    -- Show `(Ds.filter odd).card > U_W.card` via `clique_universal_fpf_on_subset`!
    let oddDs := Ds.filter fun D => D.card % 2 = 1
    have hodd_gt : U_W.card < oddDs.card := by
      by_contra hle
      push Not at hle
      let DsW : List (Finset W) := Ds.toList.map fun D => D.image Sum.inl
      have hcardW : (Finset.univ : Finset W).card = 2 * (Fintype.card V - (k + 1)) := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
        omega
      have hcountW : (DsW.countP fun DW => DW.card % 2 == 1) = oddDs.card := by
        dsimp [DsW, oddDs]
        rw [List.countP_map, List.countP_eq_length_filter]
        let Lodd := Ds.toList.filter fun D : Finset V =>
          (D.image (Sum.inl : V → W)).card % 2 == 1
        have hnd : Lodd.Nodup := (Finset.nodup_toList Ds).filter _
        change Lodd.length = _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1
        ext D
        simp [Lodd, Finset.card_image_of_injective D Sum.inl_injective]
      obtain ⟨m, hm⟩ := clique_universal_fpf_on_subset Gmax (Fintype.card V - (k + 1))
        Finset.univ U_W DsW hcardW (Finset.subset_univ _)
        (fun u hu z _ hzu => (Finset.mem_filter.mp hu).2 z hzu)
        (by
          dsimp [DsW]
          rw [List.pairwise_map]
          refine (Finset.nodup_toList Ds).pairwise_of_forall_ne fun D₁ h1 D₂ h2 hne => ?_
          rw [Finset.mem_toList] at h1 h2
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hx2
          cases Sum.inl_injective hEq
          exact Finset.disjoint_left.mp (hT_disj h1 h2 hne) hv₁ hv₂)
        (by
          intro w
          simp only [DsW, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_map,
            Finset.mem_toList]
          rcases w with v | j
          · constructor
            · intro hv_notUW
              have hv_sdiff : v ∈ Finset.univ \ U_V := Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ v, fun h => hv_notUW (Finset.mem_filter.mp h).2⟩
              rw [← T_decomp.union_eq, Finset.mem_biUnion] at hv_sdiff
              obtain ⟨D, hD, hvD⟩ := hv_sdiff
              exact ⟨D.image Sum.inl, ⟨D, hD, rfl⟩, Finset.mem_image_of_mem Sum.inl hvD⟩
            · rintro ⟨_, ⟨D, hD, rfl⟩, hv_img⟩
              obtain ⟨v', hv', hEq⟩ := Finset.mem_image.mp hv_img
              cases Sum.inl_injective hEq
              have hv_sdiff : v ∈ Finset.univ \ U_V := by
                rw [← T_decomp.union_eq]
                exact Finset.mem_biUnion.mpr ⟨D, hD, hv'⟩
              exact fun hvUW => (Finset.mem_sdiff.mp hv_sdiff).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvUW⟩)
          · constructor
            · intro hnot; exact absurd (hinr_UW j) hnot
            · rintro ⟨_, ⟨D, _, rfl⟩, hj_img⟩
              obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp hj_img
              cases hEq)
        (by
          intro DW hDW x hx y hy hxy
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hDW
          rw [Finset.mem_toList] at hD
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hD
          obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hy
          have hrel12 := hrel_trans v₁ a v₂ (Finset.mem_filter.mp hv₁).1 ha
            (Finset.mem_filter.mp hv₂).1 (hrel_symm _ _ (Finset.mem_filter.mp hv₁).2)
            (Finset.mem_filter.mp hv₂).2
          rcases hrel12 with rfl | hedge
          · exact absurd rfl hxy
          · exact hedge)
        (by rw [hcountW]; exact hle)
      exact hGmax_no ⟨m, ⟨fun w => (hm w (Finset.mem_univ w)).2.1,
        fun w => (hm w (Finset.mem_univ w)).2.2.1⟩,
        fun w => (hm w (Finset.mem_univ w)).2.2.2⟩
    -- Sum of block sizes equals `|V| - |U_V|`, giving parity `U_W.card + 2 ≤ oddDs.card`!
    have hsum_D : (∑ D ∈ Ds, D.card) = Fintype.card V - U_V.card := by
      have hc := congrArg Finset.card T_decomp.union_eq
      dsimp [T_decomp] at hc
      rw [Finset.card_biUnion hT_disj, Finset.card_sdiff_of_subset (Finset.subset_univ U_V),
        Finset.card_univ] at hc
      exact hc
    have hdiv_mod : (∑ D ∈ Ds, 2 * (D.card / 2)) + oddDs.card = ∑ D ∈ Ds, D.card := by
      have hpt : ∀ D : Finset V,
          2 * (D.card / 2) + (if D.card % 2 = 1 then 1 else 0) = D.card := fun D => by
        split_ifs <;> omega
      have hodd_sum : oddDs.card = ∑ D ∈ Ds, if D.card % 2 = 1 then 1 else 0 := by
        dsimp [oddDs]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hodd_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun D _ => hpt D
    have hUV_le : U_V.card ≤ Fintype.card V := Finset.card_le_univ U_V
    have hcap_le : T_decomp.capacity ≤ k := by
      unfold TutteBergeDecomposition.capacity
      dsimp [T_decomp]
      have hd_add : d + 2 * (k + 1) = Fintype.card V :=
        Nat.sub_add_cancel (by omega)
      have hsum_add : (∑ D ∈ Ds, D.card) + U_V.card = Fintype.card V := by
        rw [hsum_D]; exact Nat.sub_add_cancel hUV_le
      have h2sum : 2 * (∑ D ∈ Ds, (D.card / 2)) = ∑ D ∈ Ds, 2 * (D.card / 2) :=
        Finset.mul_sum _ _ _
      omega
    exact ⟨T_decomp, le_antisymm hcap_le (maxMatchingSize_le_tutteBerge_capacity T_decomp)⟩

/-- **Universal `EDCS` Cut-Degree Square Bound (`edcs_sum_degInto_sq_le`):**
For every `IsEDCS G H β β_minus` and every vertex subset `U : Finset V`,
`4 * (∑_{w ∈ univ \ U} deg_H(w; U)²) ≤ β² * |U|` (hence
`∑_{w ∈ univ \ U} deg_H(w; U)² ≤ (β² / 4) * |U|` over `ℚ`). -/
theorem edcs_sum_degInto_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ} (h : IsEDCS G H β β_minus) (U : Finset V) :
    4 * (∑ w ∈ Finset.univ \ U, (degInto H U w) ^ 2) ≤ β ^ 2 * U.card := by
  let W := Finset.univ \ U
  have hdouble :
      (∑ w ∈ W, (degInto H U w) ^ 2) + (∑ u ∈ U, (degInto H W u) ^ 2) ≤
        β * (∑ u ∈ U, degInto H W u) := by
    have hL1 : (∑ w ∈ W, (degInto H U w) ^ 2) =
        ∑ w ∈ W, ∑ u ∈ U, if s(w, u) ∈ H.edges then degInto H U w else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
      rfl
    have hL2 : (∑ u ∈ U, (degInto H W u) ^ 2) =
        ∑ w ∈ W, ∑ u ∈ U, if s(w, u) ∈ H.edges then degInto H W u else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hswap : (W.filter fun w => s(w, u) ∈ H.edges) =
          (W.filter fun w => s(u, w) ∈ H.edges) := by
        ext w; simp [Sym2.eq_swap]
      rw [← Finset.sum_filter, hswap, Finset.sum_const, smul_eq_mul, sq]
      rfl
    have hR : β * (∑ u ∈ U, degInto H W u) =
        ∑ w ∈ W, ∑ u ∈ U, if s(w, u) ∈ H.edges then β else 0 := by
      rw [← sum_degInto_comm H W U, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    rw [hL1, hL2, ← Finset.sum_add_distrib, hR]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with he
    · exact le_trans
        (Nat.add_le_add (degInto_le_graphDegree H U w) (degInto_le_graphDegree H W u))
        (h.2.1 w u he)
    · exact le_rfl
  have hsq_u : ∀ u ∈ U, 4 * β * degInto H W u ≤ 4 * (degInto H W u) ^ 2 + β ^ 2 := by
    intro u _
    suffices hz : ((4 * β * degInto H W u : ℕ) : ℤ) ≤
        ((4 * (degInto H W u) ^ 2 + β ^ 2 : ℕ) : ℤ) by
      exact_mod_cast hz
    push_cast
    have hnn : (0 : ℤ) ≤ (2 * (degInto H W u : ℤ) - (β : ℤ)) ^ 2 := sq_nonneg _
    linarith
  have hsum_u : 4 * (β * ∑ u ∈ U, degInto H W u) ≤
      4 * (∑ u ∈ U, (degInto H W u) ^ 2) + β ^ 2 * U.card := by
    calc 4 * (β * ∑ u ∈ U, degInto H W u)
        = ∑ u ∈ U, 4 * β * degInto H W u := by
            rw [← mul_assoc, Finset.mul_sum]
      _ ≤ ∑ u ∈ U, (4 * (degInto H W u) ^ 2 + β ^ 2) := Finset.sum_le_sum hsq_u
      _ = 4 * (∑ u ∈ U, (degInto H W u) ^ 2) + β ^ 2 * U.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
            ring
  have h4 := Nat.mul_le_mul_left 4 hdouble
  dsimp [W] at h4 hsum_u
  omega

/-- Exact rational sum-of-squares certificate
`5 / 2 ≤ 7 * s ^ 2 + (1 - s) / s` for all `0 < s : ℚ`
(`14 s³ - 7 s + 2 = 14 (s - 7 / 17)² (s + 14 / 17) + (35 / 289) s + 222 / 4913 > 0`). -/
private theorem edcs_high_degree_cubic_sos {s : ℚ} (hs : 0 < s) :
    (5 : ℚ) / 2 ≤ 7 * s ^ 2 + (1 - s) / s := by
  have hpos : (0 : ℚ) < 14 * s ^ 3 - 7 * s + 2 := by
    have hid : 14 * s ^ 3 - 7 * s + 2 =
        14 * (s - 7 / 17) ^ 2 * (s + 14 / 17) + (35 / 289) * s + 222 / 4913 := by
      ring
    rw [hid]
    positivity
  have h2s : (0 : ℚ) < 2 * s := by positivity
  rw [← sub_nonneg]
  have hrew : 7 * s ^ 2 + (1 - s) / s - 5 / 2 = (14 * s ^ 3 - 7 * s + 2) / (2 * s) := by
    field_simp [ne_of_gt hs]
    ring
  rw [hrew]
  exact div_nonneg (le_of_lt hpos) (le_of_lt h2s)

-- Block subsets and per-vertex potential for `Bernstein–Stein '16` Tutte–Berge analysis.
private def tbW35 {V : Type*} [Fintype V] [DecidableEq V]
    {H : UndirGraph V} (T : TutteBergeDecomposition H) : Finset V :=
  (T.Ds.filter fun D => D.card = 3 ∨ D.card = 5).biUnion id

private def tbWBig {V : Type*} [Fintype V] [DecidableEq V]
    {H : UndirGraph V} (T : TutteBergeDecomposition H) : Finset V :=
  (T.Ds.filter fun D => D.card ≠ 1 ∧ D.card ≠ 3 ∧ D.card ≠ 5).biUnion id

private def tbHigh {V : Type*} [Fintype V] [DecidableEq V]
    {H : UndirGraph V} (T : TutteBergeDecomposition H) (β : ℕ) : Finset V :=
  (tbWBig T).filter fun v => β < 2 * graphDegree H v

private def tbVertexPot {V : Type*} [Fintype V] [DecidableEq V]
    {H : UndirGraph V} (T : TutteBergeDecomposition H) (β : ℕ) (w : V) : ℚ :=
  (2 / (β : ℚ) ^ 2) * (degInto H T.U w : ℚ) ^ 2 +
  (if w ∈ tbW35 T ∨ w ∈ tbWBig T then (1 : ℚ) / 2 else 0) +
  (if w ∈ tbHigh T β then (1 : ℚ) / 7 + ((1 : ℚ) / 7) *
    ((degInto H (tbWBig T) w : ℚ) / ((β : ℚ) - (graphDegree H w : ℚ))) else 0)

private theorem edcs_tbVertexPot_nonneg_and_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ}
    (h : IsEDCS G H β β_minus) (hβ : 1 ≤ β) (T : TutteBergeDecomposition H) :
    (∀ w : V, 0 ≤ tbVertexPot T β w) ∧
    (∑ w ∈ Finset.univ \ T.U, tbVertexPot T β w) ≤
      ((1 : ℚ) / 2) * (T.U.card : ℚ) +
        ((3 : ℚ) / 2) * (∑ D ∈ T.Ds, (D.card / 2) : ℕ) := by
  classical
  have hβ_pos : (0 : ℚ) < (β : ℚ) := by exact_mod_cast (show 0 < β by omega)
  let b : ℚ := (β : ℚ)
  let Ds_35 := T.Ds.filter fun D => D.card = 3 ∨ D.card = 5
  let Ds_big := T.Ds.filter fun D => D.card ≠ 1 ∧ D.card ≠ 3 ∧ D.card ≠ 5
  let W_35 := tbW35 T
  let W_big := tbWBig T
  let High := tbHigh T β
  let Low := W_big.filter fun v => ¬ (β < 2 * graphDegree H v)
  have hscarcity :
      (∑ v ∈ High, (degInto H W_big v : ℚ) / (b - (graphDegree H v : ℚ))) ≤ (Low.card : ℚ) := by
    have hstep1 : ∀ v ∈ High,
        (degInto H W_big v : ℚ) / (b - (graphDegree H v : ℚ)) ≤
          ∑ z ∈ Low, if s(v, z) ∈ H.edges then 1 / (degInto H W_big z : ℚ) else 0 := by
      intro v hv
      have hv_W : v ∈ W_big := (Finset.mem_filter.mp hv).1
      have hv_hi : β < 2 * graphDegree H v := (Finset.mem_filter.mp hv).2
      have hv_lt : graphDegree H v < β := edcs_graphDegree_lt_beta hβ h v
      have hN_sub : (W_big.filter fun z => s(v, z) ∈ H.edges) =
          (Low.filter fun z => s(v, z) ∈ H.edges) := by
        ext z
        simp only [Low, Finset.mem_filter]
        constructor
        · rintro ⟨hzW, hvz⟩
          have hp1 := h.2.1 v z hvz
          exact ⟨⟨hzW, by omega⟩, hvz⟩
        · rintro ⟨⟨hzW, _⟩, hvz⟩
          exact ⟨hzW, hvz⟩
      have hcard_eq : (degInto H W_big v : ℚ) / (b - (graphDegree H v : ℚ)) =
          ∑ z ∈ Low, if s(v, z) ∈ H.edges then 1 / (b - (graphDegree H v : ℚ)) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hN_sub]
        unfold degInto
        ring
      rw [hcard_eq]
      refine Finset.sum_le_sum fun z _ => ?_
      split_ifs with hvz
      · have hp1 := h.2.1 v z hvz
        have hz_pos : 1 ≤ degInto H W_big z :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_W, by rwa [Sym2.eq_swap]⟩⟩
        have hz_le : degInto H W_big z ≤ β - graphDegree H v := by
          have := degInto_le_graphDegree H W_big z
          omega
        have hz_pos_q : (0 : ℚ) < (degInto H W_big z : ℚ) := by
          exact_mod_cast (show 0 < degInto H W_big z by omega)
        have hz_le_q : (degInto H W_big z : ℚ) ≤ b - (graphDegree H v : ℚ) := by
          dsimp [b]
          have hcast : ((β - graphDegree H v : ℕ) : ℚ) = (β : ℚ) - (graphDegree H v : ℚ) := by
            rw [Nat.cast_sub (le_of_lt hv_lt)]
          rw [← hcast]
          exact_mod_cast hz_le
        exact one_div_le_one_div_of_le hz_pos_q hz_le_q
      · exact le_rfl
    calc (∑ v ∈ High, (degInto H W_big v : ℚ) / (b - (graphDegree H v : ℚ)))
        ≤ ∑ v ∈ High, ∑ z ∈ Low,
            if s(v, z) ∈ H.edges then 1 / (degInto H W_big z : ℚ) else 0 :=
          Finset.sum_le_sum hstep1
      _ = ∑ z ∈ Low, (degInto H High z : ℚ) / (degInto H W_big z : ℚ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hswap : (High.filter fun v => s(v, z) ∈ H.edges) =
              (High.filter fun v => s(z, v) ∈ H.edges) := by
            ext v; simp [Sym2.eq_swap]
          rw [← Finset.sum_filter, hswap, Finset.sum_const, nsmul_eq_mul]
          unfold degInto
          ring
      _ ≤ ∑ _z ∈ Low, (1 : ℚ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hle_deg : degInto H High z ≤ degInto H W_big z :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ W_big))
          rcases Nat.eq_zero_or_pos (degInto H W_big z) with h0 | hpos
          · have h0' : degInto H High z = 0 := by omega
            simp [h0, h0']
          · rw [div_le_one (by exact_mod_cast hpos)]
            exact_mod_cast hle_deg
      _ = (Low.card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdisj_35_big : Disjoint W_35 W_big := by
    refine Finset.disjoint_left.mpr fun v hv35 hvb => ?_
    obtain ⟨D₁, hD₁, hvD₁⟩ := Finset.mem_biUnion.mp hv35
    obtain ⟨D₂, hD₂, hvD₂⟩ := Finset.mem_biUnion.mp hvb
    have hne : D₁ ≠ D₂ := fun hEq => by
      subst hEq
      have c1 := (Finset.mem_filter.mp hD₁).2
      have c2 := (Finset.mem_filter.mp hD₂).2
      omega
    exact Finset.disjoint_left.mp
      (T.disjoint_parts (Finset.mem_filter.mp hD₁).1 (Finset.mem_filter.mp hD₂).1 hne) hvD₁ hvD₂
  have hψ_nonneg : ∀ w : V, 0 ≤ tbVertexPot T β w := by
    intro w
    unfold tbVertexPot
    have h1 : (0 : ℚ) ≤ (2 / (β : ℚ) ^ 2) * (degInto H T.U w : ℚ) ^ 2 := by positivity
    have h2 : (0 : ℚ) ≤ if w ∈ tbW35 T ∨ w ∈ tbWBig T then (1 : ℚ) / 2 else 0 := by
      split_ifs <;> norm_num
    have h3 : (0 : ℚ) ≤ if w ∈ tbHigh T β then (1 : ℚ) / 7 + ((1 : ℚ) / 7) *
        ((degInto H (tbWBig T) w : ℚ) / ((β : ℚ) - (graphDegree H w : ℚ))) else 0 := by
      split_ifs with hhi
      · have hlt := edcs_graphDegree_lt_beta hβ h w
        have hden : (0 : ℚ) < (β : ℚ) - (graphDegree H w : ℚ) :=
          sub_pos.mpr (by exact_mod_cast hlt)
        positivity
      · norm_num
    linarith
  refine ⟨hψ_nonneg, ?_⟩
  have hcut_nat := edcs_sum_degInto_sq_le h T.U
  have hcut_q : (∑ w ∈ Finset.univ \ T.U, (2 / b ^ 2) * (degInto H T.U w : ℚ) ^ 2) ≤
      ((1 : ℚ) / 2) * (T.U.card : ℚ) := by
    rw [← Finset.mul_sum]
    have h4 : 4 * (∑ w ∈ Finset.univ \ T.U, (degInto H T.U w : ℚ) ^ 2) ≤
        b ^ 2 * (T.U.card : ℚ) := by
      dsimp [b]; exact_mod_cast hcut_nat
    have hb2_pos : (0 : ℚ) < b ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hb2_pos]
    linarith
  have hW35_sub : W_35 ⊆ Finset.univ \ T.U := by
    intro v hv
    obtain ⟨D, hDf, hvD⟩ := Finset.mem_biUnion.mp hv
    rw [← T.union_eq]
    exact Finset.mem_biUnion.mpr ⟨D, (Finset.mem_filter.mp hDf).1, hvD⟩
  have hWbig_sub : W_big ⊆ Finset.univ \ T.U := by
    intro v hv
    obtain ⟨D, hDf, hvD⟩ := Finset.mem_biUnion.mp hv
    rw [← T.union_eq]
    exact Finset.mem_biUnion.mpr ⟨D, (Finset.mem_filter.mp hDf).1, hvD⟩
  have hHigh_sub : High ⊆ Finset.univ \ T.U := Subset.trans (Finset.filter_subset _ _) hWbig_sub
  have hmid_eq :
      (∑ w ∈ Finset.univ \ T.U, if w ∈ W_35 ∨ w ∈ W_big then (1 : ℚ) / 2 else 0) =
        ((1 : ℚ) / 2) * ((W_35.card : ℚ) + (W_big.card : ℚ)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hfilt : ((Finset.univ \ T.U).filter fun w => w ∈ W_35 ∨ w ∈ W_big) = W_35 ∪ W_big := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨And.right, fun h => ⟨h.elim (fun h1 => hW35_sub h1) (fun h2 => hWbig_sub h2), h⟩⟩
    rw [hfilt, Finset.card_union_of_disjoint hdisj_35_big, Nat.cast_add]
  have hhi_le :
      (∑ w ∈ Finset.univ \ T.U,
        if w ∈ High then (1 : ℚ) / 7 + ((1 : ℚ) / 7) *
          ((degInto H W_big w : ℚ) / (b - (graphDegree H w : ℚ))) else 0) ≤
        ((1 : ℚ) / 7) * (W_big.card : ℚ) := by
    rw [← Finset.sum_filter]
    have hfilt : ((Finset.univ \ T.U).filter fun w => w ∈ High) = High :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hHigh_sub)
    rw [hfilt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hHL : High.card + Low.card = W_big.card :=
      Finset.card_filter_add_card_filter_not _
    have hHL_q : (High.card : ℚ) + (Low.card : ℚ) = (W_big.card : ℚ) := by exact_mod_cast hHL
    linarith
  have hB35 : W_35.card ≤ 3 * ∑ D ∈ Ds_35, (D.card / 2) := by
    dsimp [W_35, tbW35]
    rw [Finset.card_biUnion
      (T.disjoint_parts.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun D hDf => ?_
    have hc := (Finset.mem_filter.mp hDf).2
    simp only [id_eq]
    omega
  have hBbig : 3 * W_big.card ≤ 7 * ∑ D ∈ Ds_big, (D.card / 2) := by
    dsimp [W_big, tbWBig]
    rw [Finset.card_biUnion
      (T.disjoint_parts.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun D hDf => ?_
    have hmemD := (Finset.mem_filter.mp hDf).1
    have hc := (Finset.mem_filter.mp hDf).2
    have hposD : 1 ≤ D.card := Finset.card_pos.mpr (T.nonempty_parts D hmemD)
    simp only [id_eq]
    omega
  have hB_tot : (∑ D ∈ Ds_35, (D.card / 2)) + (∑ D ∈ Ds_big, (D.card / 2)) ≤
      ∑ D ∈ T.Ds, (D.card / 2) := by
    have hdisj_D : Disjoint Ds_35 Ds_big := by
      refine Finset.disjoint_left.mpr fun D h1 h2 => ?_
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
    rw [← Finset.sum_union hdisj_D]
    exact Finset.sum_le_sum_of_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hB35_q : (W_35.card : ℚ) ≤ 3 * ((∑ D ∈ Ds_35, (D.card / 2) : ℕ) : ℚ) := by
    exact_mod_cast hB35
  have hBbig_q : 3 * (W_big.card : ℚ) ≤ 7 * ((∑ D ∈ Ds_big, (D.card / 2) : ℕ) : ℚ) := by
    exact_mod_cast hBbig
  have hB_tot_q : ((∑ D ∈ Ds_35, (D.card / 2) : ℕ) : ℚ) +
      ((∑ D ∈ Ds_big, (D.card / 2) : ℕ) : ℚ) ≤ ((∑ D ∈ T.Ds, (D.card / 2) : ℕ) : ℚ) := by
    exact_mod_cast hB_tot
  unfold tbVertexPot
  change (∑ w ∈ Finset.univ \ T.U,
      ((2 / b ^ 2) * (degInto H T.U w : ℚ) ^ 2 +
      (if w ∈ W_35 ∨ w ∈ W_big then (1 : ℚ) / 2 else 0) +
      (if w ∈ High then (1 : ℚ) / 7 + ((1 : ℚ) / 7) *
        ((degInto H W_big w : ℚ) / (b - (graphDegree H w : ℚ))) else 0))) ≤ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmid_eq]
  linarith

private theorem edcs_tbVertexPot_edge_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ} {lam : ℚ}
    (h : IsEDCS G H β β_minus) (hβ : 1 ≤ β) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hbm : (1 - lam) * (β : ℚ) ≤ (β_minus : ℚ))
    (T : TutteBergeDecomposition H)
    {u v : V} (hu : u ∈ Finset.univ \ T.U) (hv : v ∈ Finset.univ \ T.U) (huvG : s(u, v) ∈ G.edges) :
    1 - 2 * lam - 4 / (β : ℚ) ≤ tbVertexPot T β u + tbVertexPot T β v := by
  classical
  have hβ_pos : (0 : ℚ) < (β : ℚ) := by exact_mod_cast (show 0 < β by omega)
  let b : ℚ := (β : ℚ)
  let Ds_1 := T.Ds.filter fun D => D.card = 1
  let I_1 := Ds_1.biUnion id
  let W_35 := tbW35 T
  let W_big := tbWBig T
  let High := tbHigh T β
  have hfind_D : ∀ w ∈ Finset.univ \ T.U, ∃ D ∈ T.Ds, w ∈ D ∧
      (Finset.univ \ T.U).filter (fun z => s(w, z) ∈ H.edges) ⊆ D.erase w := by
    intro w hw
    rw [← T.union_eq, Finset.mem_biUnion] at hw
    obtain ⟨D, hD, hwD⟩ := hw
    refine ⟨D, hD, hwD, fun z hz => ?_⟩
    have hz_sdiff := (Finset.mem_filter.mp hz).1
    have hwz_e := (Finset.mem_filter.mp hz).2
    have hz_ne : z ≠ w := fun hEq => by
      subst hEq; exact H.loopless _ hwz_e (Sym2.mk_isDiag_iff.mpr rfl)
    rw [← T.union_eq, Finset.mem_biUnion] at hz_sdiff
    obtain ⟨D', hD', hzD'⟩ := hz_sdiff
    have hEqD : D = D' := by
      by_contra hne
      exact T.no_cross_edges D hD D' hD' hne w hwD z hzD' hwz_e
    subst hEqD
    exact Finset.mem_erase.mpr ⟨hz_ne, hzD'⟩
  have hdeg_split : ∀ w : V,
      graphDegree H w = degInto H T.U w + degInto H (Finset.univ \ T.U) w := by
    intro w
    rw [graphDegree_eq_degInto_univ, ← degInto_union_disjoint H disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ T.U)]
  have hdeg_I1 : ∀ x ∈ I_1, graphDegree H x = degInto H T.U x ∧
      ∀ z ∈ Finset.univ \ T.U, s(x, z) ∉ H.edges := by
    intro x hx
    obtain ⟨D, hD_f, hxD⟩ := Finset.mem_biUnion.mp hx
    have hD := (Finset.mem_filter.mp hD_f).1
    have hD1 := (Finset.mem_filter.mp hD_f).2
    have hD_eq : D = {x} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hD1
      rw [hz] at hxD ⊢
      rw [Finset.mem_singleton.mp hxD]
    have hx_sdiff : x ∈ Finset.univ \ T.U := by
      rw [← T.union_eq]; exact Finset.mem_biUnion.mpr ⟨D, hD, hxD⟩
    have hno_out : ∀ z ∈ Finset.univ \ T.U, s(x, z) ∉ H.edges := by
      intro z hz hxz
      obtain ⟨D₀, hD₀, hxD₀, hsub⟩ := hfind_D x hx_sdiff
      have hEq : D₀ = D := by
        by_contra hne
        exact Finset.disjoint_left.mp (T.disjoint_parts hD₀ hD hne) hxD₀ hxD
      rw [hEq] at hsub
      have hz_in := hsub (Finset.mem_filter.mpr ⟨hz, hxz⟩)
      rw [hD_eq] at hz_in
      simp at hz_in
    have hzero : degInto H (Finset.univ \ T.U) x = 0 := by
      unfold degInto
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hno_out
    exact ⟨by rw [hdeg_split x, hzero, add_zero], hno_out⟩
  have hdeg_W35 : ∀ z ∈ W_35, graphDegree H z ≤ degInto H T.U z + 4 := by
    intro z hz
    obtain ⟨D, hD_f, hzD⟩ := Finset.mem_biUnion.mp hz
    have hD := (Finset.mem_filter.mp hD_f).1
    have hD35 := (Finset.mem_filter.mp hD_f).2
    have hz_sdiff : z ∈ Finset.univ \ T.U := by
      rw [← T.union_eq]; exact Finset.mem_biUnion.mpr ⟨D, hD, hzD⟩
    obtain ⟨D₀, hD₀, hzD₀, hsub⟩ := hfind_D z hz_sdiff
    have hEq : D₀ = D := by
      by_contra hne
      exact Finset.disjoint_left.mp (T.disjoint_parts hD₀ hD hne) hzD₀ hzD
    rw [hEq] at hsub
    have hle4 : degInto H (Finset.univ \ T.U) z ≤ 4 := by
      calc degInto H (Finset.univ \ T.U) z ≤ (D.erase z).card := Finset.card_le_card hsub
        _ = D.card - 1 := Finset.card_erase_of_mem hzD
        _ ≤ 4 := by omega
    rw [hdeg_split z]
    omega
  have hdeg_Wbig : ∀ z ∈ W_big, graphDegree H z = degInto H T.U z + degInto H W_big z := by
    intro z hz
    obtain ⟨D, hD_f, hzD⟩ := Finset.mem_biUnion.mp hz
    have hD := (Finset.mem_filter.mp hD_f).1
    have hz_sdiff : z ∈ Finset.univ \ T.U := by
      rw [← T.union_eq]; exact Finset.mem_biUnion.mpr ⟨D, hD, hzD⟩
    obtain ⟨D₀, hD₀, hzD₀, hsub⟩ := hfind_D z hz_sdiff
    have hEq : D₀ = D := by
      by_contra hne
      exact Finset.disjoint_left.mp (T.disjoint_parts hD₀ hD hne) hzD₀ hzD
    rw [hEq] at hsub
    have heq_deg : degInto H (Finset.univ \ T.U) z = degInto H W_big z := by
      unfold degInto
      congr 1
      ext y
      simp only [Finset.mem_filter]
      constructor
      · intro hy
        have hyD : y ∈ D := Finset.mem_of_mem_erase (hsub (Finset.mem_filter.mpr hy))
        exact ⟨Finset.mem_biUnion.mpr ⟨D, hD_f, hyD⟩, hy.2⟩
      · intro hy
        obtain ⟨D', hD'_f, hyD'⟩ := Finset.mem_biUnion.mp hy.1
        have hy_sd : y ∈ Finset.univ \ T.U := by
          rw [← T.union_eq]; exact Finset.mem_biUnion.mpr ⟨D', (Finset.mem_filter.mp hD'_f).1, hyD'⟩
        exact ⟨hy_sd, hy.2⟩
    rw [hdeg_split z, heq_deg]
  have hdisj_1_35 : Disjoint I_1 W_35 := by
    refine Finset.disjoint_left.mpr fun z hz1 hz35 => ?_
    obtain ⟨D₁, hD₁, hzD₁⟩ := Finset.mem_biUnion.mp hz1
    obtain ⟨D₂, hD₂, hzD₂⟩ := Finset.mem_biUnion.mp hz35
    have hne : D₁ ≠ D₂ := fun hEq => by
      subst hEq
      have c1 := (Finset.mem_filter.mp hD₁).2
      have c2 := (Finset.mem_filter.mp hD₂).2
      omega
    exact Finset.disjoint_left.mp
      (T.disjoint_parts (Finset.mem_filter.mp hD₁).1 (Finset.mem_filter.mp hD₂).1 hne) hzD₁ hzD₂
  have hdisj_1_big : Disjoint I_1 W_big := by
    refine Finset.disjoint_left.mpr fun z hz1 hzb => ?_
    obtain ⟨D₁, hD₁, hzD₁⟩ := Finset.mem_biUnion.mp hz1
    obtain ⟨D₂, hD₂, hzD₂⟩ := Finset.mem_biUnion.mp hzb
    have hne : D₁ ≠ D₂ := fun hEq => by
      subst hEq
      exact (Finset.mem_filter.mp hD₂).2.1 (Finset.mem_filter.mp hD₁).2
    exact Finset.disjoint_left.mp
      (T.disjoint_parts (Finset.mem_filter.mp hD₁).1 (Finset.mem_filter.mp hD₂).1 hne) hzD₁ hzD₂
  have hcov_sdiff : ∀ z ∈ Finset.univ \ T.U, z ∈ I_1 ∨ z ∈ W_35 ∨ z ∈ W_big := by
    intro z hz
    rw [← T.union_eq, Finset.mem_biUnion] at hz
    obtain ⟨D, hD, hzD⟩ := hz
    by_cases hc1 : D.card = 1
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨D, Finset.mem_filter.mpr ⟨hD, hc1⟩, hzD⟩)
    · by_cases hc35 : D.card = 3 ∨ D.card = 5
      · exact Or.inr (Or.inl (Finset.mem_biUnion.mpr ⟨D, Finset.mem_filter.mpr ⟨hD, hc35⟩, hzD⟩))
      · push Not at hc35
        exact Or.inr (Or.inr (Finset.mem_biUnion.mpr
          ⟨D, Finset.mem_filter.mpr ⟨hD, hc1, hc35.1, hc35.2⟩, hzD⟩))
  -- Symmetric helper when at least one endpoint `x` lies in `I_1`.
  have h_from_I1 : ∀ x w : V,
      x ∈ I_1 → w ∈ Finset.univ \ T.U → s(x, w) ∈ G.edges →
      1 - 2 * lam - 4 / b ≤ tbVertexPot T β x + tbVertexPot T β w := by
    intro x w hxI hw_sd hxwG
    have hx_info := hdeg_I1 x hxI
    have hxw_notH : s(x, w) ∉ H.edges := hx_info.2 w hw_sd
    have hp2 : (1 - lam) * b ≤ (degInto H T.U x : ℚ) + (graphDegree H w : ℚ) := by
      have hp2_nat := h.2.2 x w hxwG hxw_notH
      rw [hx_info.1] at hp2_nat
      have hp2_q : (β_minus : ℚ) ≤ (degInto H T.U x : ℚ) + (graphDegree H w : ℚ) := by
        exact_mod_cast hp2_nat
      exact le_trans hbm hp2_q
    have hx_not35 : x ∉ W_35 := Finset.disjoint_left.mp hdisj_1_35 hxI
    have hx_notBig : x ∉ W_big := Finset.disjoint_left.mp hdisj_1_big hxI
    have hx_notHi : x ∉ High := fun hhi => hx_notBig (Finset.mem_filter.mp hhi).1
    have hψx : tbVertexPot T β x = (2 / b ^ 2) * (degInto H T.U x : ℚ) ^ 2 := by
      unfold tbVertexPot
      change (2 / b ^ 2) * (degInto H T.U x : ℚ) ^ 2 +
        (if x ∈ W_35 ∨ x ∈ W_big then (1 : ℚ) / 2 else 0) +
        (if x ∈ High then _ else 0) = _
      simp [hx_not35, hx_notBig, hx_notHi]
    have h4b_nn : (0 : ℚ) ≤ 4 / b := by positivity
    rcases hcov_sdiff w hw_sd with hwI | hw35 | hwBig
    · -- Subcase B1: `w ∈ I_1`.
      have hw_info := hdeg_I1 w hwI
      have hψw : (2 / b ^ 2) * (degInto H T.U w : ℚ) ^ 2 ≤ tbVertexPot T β w := by
        unfold tbVertexPot
        have h2 : (0 : ℚ) ≤ if w ∈ tbW35 T ∨ w ∈ tbWBig T then (1 : ℚ) / 2 else 0 := by
          split_ifs <;> norm_num
        have h3 : (0 : ℚ) ≤ if w ∈ tbHigh T β then (1 : ℚ) / 7 + ((1 : ℚ) / 7) *
            ((degInto H (tbWBig T) w : ℚ) / ((β : ℚ) - (graphDegree H w : ℚ))) else 0 := by
          split_ifs with hhi
          · have hlt := edcs_graphDegree_lt_beta hβ h w
            have hden : (0 : ℚ) < (β : ℚ) - (graphDegree H w : ℚ) :=
              sub_pos.mpr (by exact_mod_cast hlt)
            positivity
          · norm_num
        dsimp [b]
        linarith
      rw [hw_info.1] at hp2
      set ux : ℚ := (degInto H T.U x : ℚ)
      set uw : ℚ := (degInto H T.U w : ℚ)
      have hsq2 : (1 - 2 * lam) * b ^ 2 ≤ 2 * (ux ^ 2 + uw ^ 2) := by
        have hcs : (ux + uw) ^ 2 ≤ 2 * (ux ^ 2 + uw ^ 2) := by
          have : (0 : ℚ) ≤ (ux - uw) ^ 2 := sq_nonneg _
          linarith
        have h1 : ((1 - lam) * b) ^ 2 ≤ (ux + uw) ^ 2 :=
          pow_le_pow_left₀ (by nlinarith) hp2 2
        have h2 : (1 - 2 * lam) * b ^ 2 ≤ ((1 - lam) * b) ^ 2 := by
          have : (0 : ℚ) ≤ lam ^ 2 * b ^ 2 := by positivity
          linarith [show ((1 - lam) * b) ^ 2 = (1 - 2 * lam) * b ^ 2 + lam ^ 2 * b ^ 2 by ring]
        linarith
      have hdiv : 1 - 2 * lam ≤ (2 / b ^ 2) * ux ^ 2 + (2 / b ^ 2) * uw ^ 2 := by
        have hb2 : (0 : ℚ) < b ^ 2 := by positivity
        have : (2 / b ^ 2) * ux ^ 2 + (2 / b ^ 2) * uw ^ 2 =
            (2 * (ux ^ 2 + uw ^ 2)) / b ^ 2 := by ring
        rw [this, le_div_iff₀ hb2]
        exact hsq2
      linarith
    · -- Subcase B2: `w ∈ W_35`.
      have hw_deg := hdeg_W35 w hw35
      have hw_deg_q : (graphDegree H w : ℚ) ≤ (degInto H T.U w : ℚ) + 4 := by
        exact_mod_cast hw_deg
      have hψw : (1 : ℚ) / 2 + (2 / b ^ 2) * (degInto H T.U w : ℚ) ^ 2 ≤ tbVertexPot T β w := by
        unfold tbVertexPot
        have hw_or : w ∈ tbW35 T ∨ w ∈ tbWBig T := Or.inl hw35
        simp only [hw_or, ↓reduceIte]
        split_ifs with hhi
        · have hlt := edcs_graphDegree_lt_beta hβ h w
          have hden : (0 : ℚ) < (β : ℚ) - (graphDegree H w : ℚ) :=
            sub_pos.mpr (by exact_mod_cast hlt)
          have h3 : (0 : ℚ) ≤ (1 : ℚ) / 7 + ((1 : ℚ) / 7) *
              ((degInto H (tbWBig T) w : ℚ) / ((β : ℚ) - (graphDegree H w : ℚ))) := by positivity
          dsimp [b]; linarith
        · dsimp [b]; linarith
      set ux : ℚ := (degInto H T.U x : ℚ)
      set uw : ℚ := (degInto H T.U w : ℚ)
      have hsum_uw : (1 - lam - 4 / b) * b ≤ ux + uw := by
        have hb_ne : b ≠ 0 := ne_of_gt hβ_pos
        have hrew : (1 - lam - 4 / b) * b = (1 - lam) * b - 4 := by
          field_simp [hb_ne]
        linarith
      have hsq2 : ((1 : ℚ) / 2 - lam - 4 / b) * b ^ 2 ≤ 2 * (ux ^ 2 + uw ^ 2) := by
        have hcs : (ux + uw) ^ 2 ≤ 2 * (ux ^ 2 + uw ^ 2) := by
          have : (0 : ℚ) ≤ (ux - uw) ^ 2 := sq_nonneg _; linarith
        set t : ℚ := lam + 4 / b
        by_cases h1t : 0 ≤ 1 - t
        · have h1 : ((1 - t) * b) ^ 2 ≤ (ux + uw) ^ 2 :=
            pow_le_pow_left₀ (by nlinarith) (by dsimp [t]; linarith) 2
          have h2 : ((1 : ℚ) / 2 - t) * b ^ 2 ≤ ((1 - t) * b) ^ 2 := by
            have hpos_t : (0 : ℚ) ≤ ((t - 1 / 2) ^ 2 + 1 / 4) * b ^ 2 := by positivity
            have hid : ((1 - t) * b) ^ 2 - ((1 : ℚ) / 2 - t) * b ^ 2 =
                ((t - 1 / 2) ^ 2 + 1 / 4) * b ^ 2 := by ring
            linarith
          dsimp [t] at h1 h2
          linarith
        · have : ((1 : ℚ) / 2 - lam - 4 / b) * b ^ 2 ≤ 0 := by
            have : (1 : ℚ) / 2 - lam - 4 / b < 0 := by dsimp [t] at h1t; linarith
            nlinarith
          have : (0 : ℚ) ≤ 2 * (ux ^ 2 + uw ^ 2) := by positivity
          linarith
      have hdiv : (1 : ℚ) / 2 - lam - 4 / b ≤ (2 / b ^ 2) * ux ^ 2 + (2 / b ^ 2) * uw ^ 2 := by
        have hb2 : (0 : ℚ) < b ^ 2 := by positivity
        have : (2 / b ^ 2) * ux ^ 2 + (2 / b ^ 2) * uw ^ 2 =
            (2 * (ux ^ 2 + uw ^ 2)) / b ^ 2 := by ring
        rw [this, le_div_iff₀ hb2]
        exact hsq2
      linarith
    · -- `w ∈ W_big`: split into `Low` (`2 * deg_H w ≤ β`) vs. `High` (`β < 2 * deg_H w`).
      by_cases hwHi : β < 2 * graphDegree H w
      · -- Subcase B4: `w ∈ High`.
        have hw_memHi : w ∈ High := Finset.mem_filter.mpr ⟨hwBig, hwHi⟩
        have hw_or : w ∈ W_35 ∨ w ∈ W_big := Or.inr hwBig
        have hψw : tbVertexPot T β w = (2 / b ^ 2) * (degInto H T.U w : ℚ) ^ 2 + (1 : ℚ) / 2 +
            ((1 : ℚ) / 7 + ((1 : ℚ) / 7) *
              ((degInto H W_big w : ℚ) / (b - (graphDegree H w : ℚ)))) := by
          unfold tbVertexPot
          have hw_or' : w ∈ tbW35 T ∨ w ∈ tbWBig T := hw_or
          have hw_hi' : w ∈ tbHigh T β := hw_memHi
          simp only [hw_or', hw_hi', ↓reduceIte]
          rfl
        have hw_lt : graphDegree H w < β := edcs_graphDegree_lt_beta hβ h w
        have hw_split_q : (graphDegree H w : ℚ) =
            (degInto H T.U w : ℚ) + (degInto H W_big w : ℚ) := by
          exact_mod_cast hdeg_Wbig w hwBig
        set ux : ℚ := (degInto H T.U x : ℚ)
        set uw : ℚ := (degInto H T.U w : ℚ)
        set d : ℚ := (degInto H W_big w : ℚ)
        have hd_nn : 0 ≤ d := Nat.cast_nonneg _
        have hu_nn : 0 ≤ uw := Nat.cast_nonneg _
        have hdu_lt : d + uw < b := by
          have : (graphDegree H w : ℚ) < b := by dsimp [b]; exact_mod_cast hw_lt
          linarith
        have hd_lt_b : d < b := by linarith
        have hu_ux_ge : (1 - lam) * b - d ≤ uw + ux := by linarith
        have hquad : (b - d) ^ 2 - 2 * lam * b ^ 2 ≤ 2 * (uw ^ 2 + ux ^ 2) := by
          have hcs : (uw + ux) ^ 2 ≤ 2 * (uw ^ 2 + ux ^ 2) := by
            have : (0 : ℚ) ≤ (uw - ux) ^ 2 := sq_nonneg _; linarith
          by_cases hpos_rhs : 0 ≤ (1 - lam) * b - d
          · have h1 : ((1 - lam) * b - d) ^ 2 ≤ (uw + ux) ^ 2 :=
              pow_le_pow_left₀ hpos_rhs hu_ux_ge 2
            have h2 : (b - d) ^ 2 - 2 * lam * b ^ 2 ≤ ((1 - lam) * b - d) ^ 2 := by
              have hexp : ((1 - lam) * b - d) ^ 2 - ((b - d) ^ 2 - 2 * lam * b ^ 2) =
                  2 * lam * d * b + lam ^ 2 * b ^ 2 := by ring
              have hnn_r : 0 ≤ 2 * lam * d * b + lam ^ 2 * b ^ 2 := by positivity
              linarith
            linarith
          · have hbd_lt : b - d < lam * b := by linarith
            have hbd_pos : 0 < b - d := by linarith
            have hsq_lt : (b - d) ^ 2 ≤ (lam * b) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hbd_pos) (le_of_lt hbd_lt) 2
            have h2lam : (lam * b) ^ 2 ≤ 2 * lam * b ^ 2 := by
              have hdiff : 2 * lam * b ^ 2 - (lam * b) ^ 2 = lam * (2 - lam) * b ^ 2 := by ring
              have h2m : 0 ≤ 2 - lam := by linarith
              have hnn : 0 ≤ lam * (2 - lam) * b ^ 2 := by positivity
              linarith
            have : 0 ≤ 2 * (uw ^ 2 + ux ^ 2) := by positivity
            linarith
        have hfrac_mono : d / (b - d) ≤ d / (b - (graphDegree H w : ℚ)) := by
          rw [hw_split_q]
          rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
          · rw [← hd0]; simp
          · have hden1 : 0 < b - (uw + d) := by linarith
            have hden2 : b - (uw + d) ≤ b - d := by linarith
            exact div_le_div_of_nonneg_left (le_of_lt hd_pos) hden1 hden2
        let s : ℚ := (b - d) / b
        have hs_pos : 0 < s := div_pos (by linarith) hβ_pos
        have hsos := edcs_high_degree_cubic_sos hs_pos
        have hd_div : d / (b - d) = (1 - s) / s := by
          dsimp [s]
          have hb_ne : b ≠ 0 := ne_of_gt hβ_pos
          have hbd_ne : b - d ≠ 0 := ne_of_gt (by linarith)
          field_simp [hb_ne, hbd_ne]
          ring
        have hq_div : s ^ 2 - 2 * lam ≤ (2 / b ^ 2) * uw ^ 2 + (2 / b ^ 2) * ux ^ 2 := by
          dsimp [s]
          have hb_ne : b ≠ 0 := ne_of_gt hβ_pos
          have hb2 : (0 : ℚ) < b ^ 2 := by positivity
          have hrew1 : ((b - d) / b) ^ 2 - 2 * lam =
              ((b - d) ^ 2 - 2 * lam * b ^ 2) / b ^ 2 := by
            field_simp [hb_ne]
          have hrew2 : (2 / b ^ 2) * uw ^ 2 + (2 / b ^ 2) * ux ^ 2 =
              (2 * (uw ^ 2 + ux ^ 2)) / b ^ 2 := by ring
          rw [hrew1, hrew2]
          exact div_le_div_of_nonneg_right hquad (le_of_lt hb2)
        rw [hψx, hψw]
        have hcomb : (5 : ℚ) / 14 - 2 * lam ≤
            ((1 : ℚ) / 7) * (d / (b - (graphDegree H w : ℚ))) +
              ((2 / b ^ 2) * uw ^ 2 + (2 / b ^ 2) * ux ^ 2) := by
          have h1 : (5 : ℚ) / 14 ≤ ((1 : ℚ) / 7) * ((1 - s) / s) + s ^ 2 := by linarith
          rw [← hd_div] at h1
          linarith
        dsimp [b] at *
        linarith
      · -- Subcase B3: `w ∈ Low` (`2 * deg_H w ≤ β`).
        have hw_low_q : (graphDegree H w : ℚ) ≤ b / 2 := by
          have h2le : (2 : ℚ) * (graphDegree H w : ℚ) ≤ b := by
            dsimp [b]; exact_mod_cast (show 2 * graphDegree H w ≤ β by omega)
          linarith
        have hux_ge : ((1 : ℚ) / 2 - lam) * b ≤ (degInto H T.U x : ℚ) := by linarith
        have hψw_ge : (1 : ℚ) / 2 ≤ tbVertexPot T β w := by
          unfold tbVertexPot
          have hw_or : w ∈ tbW35 T ∨ w ∈ tbWBig T := Or.inr hwBig
          have hw_notHi : w ∉ tbHigh T β := fun hhi => hwHi (Finset.mem_filter.mp hhi).2
          have h1 : (0 : ℚ) ≤ (2 / (β : ℚ) ^ 2) * (degInto H T.U w : ℚ) ^ 2 := by positivity
          simp only [hw_or, ↓reduceIte, hw_notHi]
          linarith
        have hux_sq : (1 : ℚ) / 2 - 2 * lam ≤ (2 / b ^ 2) * (degInto H T.U x : ℚ) ^ 2 := by
          set ux : ℚ := (degInto H T.U x : ℚ)
          have hb2 : (0 : ℚ) < b ^ 2 := by positivity
          have hrew : (2 / b ^ 2) * ux ^ 2 = (2 * ux ^ 2) / b ^ 2 := by ring
          rw [hrew, le_div_iff₀ hb2]
          by_cases hpos_hl : 0 ≤ (1 : ℚ) / 2 - lam
          · have h1 : (((1 : ℚ) / 2 - lam) * b) ^ 2 ≤ ux ^ 2 :=
              pow_le_pow_left₀ (by nlinarith) hux_ge 2
            have h2 : ((1 : ℚ) / 2 - 2 * lam) * b ^ 2 ≤ 2 * (((1 : ℚ) / 2 - lam) * b) ^ 2 := by
              have : (0 : ℚ) ≤ 2 * lam ^ 2 * b ^ 2 := by positivity
              linarith [show 2 * (((1 : ℚ) / 2 - lam) * b) ^ 2 =
                ((1 : ℚ) / 2 - 2 * lam) * b ^ 2 + 2 * lam ^ 2 * b ^ 2 by ring]
            linarith
          · have : ((1 : ℚ) / 2 - 2 * lam) * b ^ 2 ≤ 0 := by nlinarith
            have : (0 : ℚ) ≤ 2 * ux ^ 2 := by positivity
            linarith
        dsimp [b] at *
        linarith
  have hψ_ge_half : ∀ z : V, (z ∈ W_35 ∨ z ∈ W_big) → (1 : ℚ) / 2 ≤ tbVertexPot T β z := by
    intro z hz
    unfold tbVertexPot
    change (1 : ℚ) / 2 ≤ (2 / (β : ℚ) ^ 2) * (degInto H T.U z : ℚ) ^ 2 +
      (if z ∈ W_35 ∨ z ∈ W_big then (1 : ℚ) / 2 else 0) + _
    simp only [hz, ↓reduceIte]
    have h1 : (0 : ℚ) ≤ (2 / (β : ℚ) ^ 2) * (degInto H T.U z : ℚ) ^ 2 := by positivity
    have h3 : (0 : ℚ) ≤ if z ∈ tbHigh T β then (1 : ℚ) / 7 + ((1 : ℚ) / 7) *
        ((degInto H (tbWBig T) z : ℚ) / ((β : ℚ) - (graphDegree H z : ℚ))) else 0 := by
      split_ifs with hhi
      · have hlt := edcs_graphDegree_lt_beta hβ h z
        have hden : (0 : ℚ) < (β : ℚ) - (graphDegree H z : ℚ) :=
          sub_pos.mpr (by exact_mod_cast hlt)
        positivity
      · norm_num
    linarith
  have h4b : (0 : ℚ) ≤ 4 / (β : ℚ) := by positivity
  rcases hcov_sdiff u hu with huI | hu35 | huBig
  · exact h_from_I1 u v huI hv huvG
  · rcases hcov_sdiff v hv with hvI | hv35 | hvBig
    · rw [add_comm]; exact h_from_I1 v u hvI hu (by rwa [Sym2.eq_swap])
    · linarith [hψ_ge_half u (Or.inl hu35), hψ_ge_half v (Or.inl hv35)]
    · linarith [hψ_ge_half u (Or.inl hu35), hψ_ge_half v (Or.inr hvBig)]
  · rcases hcov_sdiff v hv with hvI | hv35 | hvBig
    · rw [add_comm]; exact h_from_I1 v u hvI hu (by rwa [Sym2.eq_swap])
    · linarith [hψ_ge_half u (Or.inr huBig), hψ_ge_half v (Or.inl hv35)]
    · linarith [hψ_ge_half u (Or.inr huBig), hψ_ge_half v (Or.inr hvBig)]

/-- **`Bernstein–Stein '16` General-Graph Two-Parameter `EDCS` Tutte–Berge Bound
(`edcs_tutteBerge_general_bound`):**
For every finite loopless graph `G : UndirGraph V`, every `IsEDCS G H β β_minus` (`1 ≤ β`),
every `lam : ℚ` (`0 ≤ lam`, `(1 - lam) * β ≤ β_minus`), every `T : TutteBergeDecomposition H`,
and every matching `M_star ⊆ G.edges`:
`((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (M_star.card : ℚ) ≤ (T.capacity : ℚ)`. -/
theorem edcs_tutteBerge_general_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ} {lam : ℚ}
    (h : IsEDCS G H β β_minus) (hβ : 1 ≤ β) (hlam0 : 0 ≤ lam)
    (hbm : (1 - lam) * (β : ℚ) ≤ (β_minus : ℚ))
    (T : TutteBergeDecomposition H)
    {M_star : Finset (Sym2 V)} (hMsub : M_star ⊆ G.edges) (hM : IsMatching M_star) :
    ((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (M_star.card : ℚ) ≤ (T.capacity : ℚ) := by
  classical
  have hβ_pos : (0 : ℚ) < (β : ℚ) := by exact_mod_cast (show 0 < β by omega)
  by_cases hlam1 : lam ≤ 1
  · obtain ⟨hψ_nonneg, hψ_sum_le⟩ := edcs_tbVertexPot_nonneg_and_sum_le h hβ T
    let M_U := M_star.filter fun e => ∃ v ∈ e, v ∈ T.U
    let M' := M_star.filter fun e => ¬ ∃ v ∈ e, v ∈ T.U
    have hM_split : M_star.card = M_U.card + M'.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hMU_match : IsMatching M_U :=
      ⟨fun e he => hM.1 e (Finset.mem_filter.mp he).1,
       fun e₁ he₁ e₂ he₂ => hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1⟩
    have hM'_match : IsMatching M' :=
      ⟨fun e he => hM.1 e (Finset.mem_filter.mp he).1,
       fun e₁ he₁ e₂ he₂ => hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1⟩
    have hMU_le : (M_U.card : ℚ) ≤ (T.U.card : ℚ) := by
      exact_mod_cast (card_le_card_of_isMatching_of_exists_mem M_U T.U hMU_match fun e he =>
        (Finset.mem_filter.mp he).2)
    have hdisj_M' : (M' : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
      intro e₁ he₁ e₂ he₂ hne
      exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
        hM'_match.2 e₁ he₁ e₂ he₂ hne v ⟨Sym2.mem_toFinset.mp hv1, Sym2.mem_toFinset.mp hv2⟩
    have hverts_sub : edgeVerts M' ⊆ Finset.univ \ T.U := by
      intro w hw
      obtain ⟨e, heM', hwe⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ w, fun hwU =>
          (Finset.mem_filter.mp heM').2 ⟨w, Sym2.mem_toFinset.mp hwe, hwU⟩⟩
    have hM'_sum : (1 - 2 * lam - 4 / (β : ℚ)) * (M'.card : ℚ) ≤
        ∑ w ∈ Finset.univ \ T.U, tbVertexPot T β w := by
      calc (1 - 2 * lam - 4 / (β : ℚ)) * (M'.card : ℚ)
          = ∑ _e ∈ M', (1 - 2 * lam - 4 / (β : ℚ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ M', ∑ w ∈ e.toFinset, tbVertexPot T β w := by
              refine Finset.sum_le_sum fun e heM' => ?_
              have heG : e ∈ G.edges := hMsub (Finset.mem_filter.mp heM').1
              induction e using Sym2.ind with
              | _ u v =>
                have huv : u ≠ v := by simpa [Sym2.IsDiag] using G.loopless _ heG
                have htf : s(u, v).toFinset = ({u, v} : Finset V) := by
                  ext z; simp [Sym2.mem_toFinset]
                rw [htf, Finset.sum_pair huv]
                have hu_sd : u ∈ Finset.univ \ T.U := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ u, fun huU => (Finset.mem_filter.mp heM').2
                    ⟨u, Sym2.mem_mk_left u v, huU⟩⟩
                have hv_sd : v ∈ Finset.univ \ T.U := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ v, fun hvU => (Finset.mem_filter.mp heM').2
                    ⟨v, Sym2.mem_mk_right u v, hvU⟩⟩
                exact edcs_tbVertexPot_edge_ge h hβ hlam0 hlam1 hbm T hu_sd hv_sd heG
        _ = ∑ w ∈ edgeVerts M', tbVertexPot T β w := (Finset.sum_biUnion hdisj_M').symm
        _ ≤ ∑ w ∈ Finset.univ \ T.U, tbVertexPot T β w :=
              Finset.sum_le_sum_of_subset_of_nonneg hverts_sub fun w _ _ => hψ_nonneg w
    have hMU_bound : (1 - 2 * lam - 4 / (β : ℚ)) * (M_U.card : ℚ) ≤ (T.U.card : ℚ) := by
      have h4b : (0 : ℚ) ≤ 4 / (β : ℚ) := by positivity
      have hc_le1 : 1 - 2 * lam - 4 / (β : ℚ) ≤ 1 := by linarith
      calc (1 - 2 * lam - 4 / (β : ℚ)) * (M_U.card : ℚ)
          ≤ 1 * (M_U.card : ℚ) := mul_le_mul_of_nonneg_right hc_le1 (Nat.cast_nonneg _)
        _ = (M_U.card : ℚ) := one_mul _
        _ ≤ (T.U.card : ℚ) := hMU_le
    have hM_q : (M_star.card : ℚ) = (M_U.card : ℚ) + (M'.card : ℚ) := by exact_mod_cast hM_split
    have hcap_q : (T.capacity : ℚ) = (T.U.card : ℚ) + ((∑ D ∈ T.Ds, (D.card / 2) : ℕ) : ℚ) := by
      unfold TutteBergeDecomposition.capacity
      push_cast
      rfl
    rw [hM_q, hcap_q]
    linarith
  · have h4b : (0 : ℚ) ≤ 4 / (β : ℚ) := by positivity
    have hneg : ((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) ≤ 0 := by linarith
    calc ((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (M_star.card : ℚ)
        ≤ 0 * (M_star.card : ℚ) := mul_le_mul_of_nonneg_right hneg (Nat.cast_nonneg _)
      _ = 0 := zero_mul _
      _ ≤ (T.capacity : ℚ) := Nat.cast_nonneg _

/-- **`Bernstein–Stein '16` General-Graph Non-Bipartite `EDCS(β, (1 - λ)β)` Integral Matching
Theorem (`edcs_general_graph_matching_ratio_two_thirds`):**
For **every** finite loopless graph `G : UndirGraph V` (bipartite or non-bipartite), every
`IsEDCS G H β β_minus` (`1 ≤ β`), and every `lam : ℚ` (`0 ≤ lam`, `(1 - lam) * β ≤ β_minus`):
`((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (maxMatchingSize G : ℚ) ≤ (maxMatchingSize H : ℚ)`
(achieving `μ(H) / μ(G) ≥ 2 / 3 - (4 / 3) * λ - 8 / (3 * β) = 2 / 3 - O(λ + 1 / β)`). -/
theorem edcs_general_graph_matching_ratio_two_thirds {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β β_minus : ℕ} {lam : ℚ}
    (h : IsEDCS G H β β_minus) (hβ : 1 ≤ β) (hlam0 : 0 ≤ lam)
    (hbm : (1 - lam) * (β : ℚ) ≤ (β_minus : ℚ)) :
    ((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (maxMatchingSize G : ℚ) ≤
      (maxMatchingSize H : ℚ) := by
  obtain ⟨T, hT_cap⟩ := exists_tutteBergeDecomposition_eq_maxMatchingSize H
  have hne : (G.edges.powerset.filter IsMatching).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      ⟨fun _ he => absurd he (Finset.notMem_empty _), fun _ he => absurd he (Finset.notMem_empty _)⟩⟩⟩
  obtain ⟨M_opt, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup' hne Finset.card
  have hmaxG : maxMatchingSize G = M_opt.card := by
    unfold maxMatchingSize; rw [← Finset.sup'_eq_sup hne, hM_eq]
  rw [Finset.mem_filter, Finset.mem_powerset] at hM_mem
  rw [hmaxG, ← hT_cap]
  exact edcs_tutteBerge_general_bound h hβ hlam0 hbm T hM_mem.1 hM_mem.2

/-- Single-gap specialization (`IsSingleGapEDCS G H β`, `1 ≤ β`):
`((2 : ℚ) / 3 - 4 / (β : ℚ)) * (maxMatchingSize G : ℚ) ≤ (maxMatchingSize H : ℚ)`. -/
theorem edcs_singleGap_general_graph_matching_ratio {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {β : ℕ} (h : IsSingleGapEDCS G H β) (hβ : 1 ≤ β) :
    ((2 : ℚ) / 3 - 4 / (β : ℚ)) * (maxMatchingSize G : ℚ) ≤ (maxMatchingSize H : ℚ) := by
  have hβ_pos : (0 : ℚ) < (β : ℚ) := by exact_mod_cast (show 0 < β by omega)
  have hbm : (1 - 1 / (β : ℚ)) * (β : ℚ) ≤ ((β - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hβ, Nat.cast_one]; field_simp [ne_of_gt hβ_pos]; linarith
  have hgen := edcs_general_graph_matching_ratio_two_thirds h hβ (lam := 1 / (β : ℚ)) (by positivity) hbm
  have hcoef : ((2 : ℚ) / 3) * (1 - 2 * (1 / (β : ℚ)) - 4 / (β : ℚ)) = (2 : ℚ) / 3 - 4 / (β : ℚ) := by
    field_simp [ne_of_gt hβ_pos]; ring
  rwa [hcoef] at hgen

/-- Proper `2`-colorability (`IsTwoColorable G`) characterizing bipartiteness on `UndirGraph V`. -/
def IsTwoColorable {V : Type*} (G : UndirGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, s(u, v) ∈ G.edges → c u ≠ c v

/-- Decidability of `IsTwoColorable G` on finite vertex types. -/
instance instDecidableIsTwoColorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) : Decidable (IsTwoColorable G) := by
  unfold IsTwoColorable; infer_instance

/-- Complete graph `K_6` on `Fin 6` (`15` edges, `maxMatchingSize = 3`). -/
def k6Graph : UndirGraph (Fin 6) where
  edges := ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1 < p.2).image fun p => s(p.1, p.2)
  loopless := by decide

/-- Disjoint union `C_3 ⊔ C_3` of two triangles `{0, 1, 2}` and `{3, 4, 5}` inside `K_6`
(`2`-regular non-bipartite `EDCS(4, 4)` and `EDCS(4, 3)` of `K_6` with `maxMatchingSize = 2`). -/
def twoTrianglesGraph : UndirGraph (Fin 6) where
  edges := {s(0, 1), s(1, 2), s(0, 2), s(3, 4), s(4, 5), s(3, 5)}
  loopless := by decide

/-- **Non-Bipartite Tight `2 / 3` `EDCS` Witness (`nonBipartite_k6_twoTriangles_edcs_two_thirds_witness`):**
`twoTrianglesGraph` (`C_3 ⊔ C_3`) is **non-bipartite** (`¬ IsTwoColorable twoTrianglesGraph`),
is simultaneously an `EDCS(4, 4)` (`λ = 0`) and `IsSingleGapEDCS` `EDCS(4, 3)` of `K_6`, and
has `maxMatchingSize twoTrianglesGraph = 2` versus `maxMatchingSize k6Graph = 3`, exhibiting exact
`2 / 3` tightness (`2 / 3 > 1 / 2`) on non-bipartite graphs even at zero slack `λ = 0`. -/
theorem nonBipartite_k6_twoTriangles_edcs_two_thirds_witness :
    ¬ IsTwoColorable twoTrianglesGraph ∧ IsEDCS k6Graph twoTrianglesGraph 4 4 ∧
    IsSingleGapEDCS k6Graph twoTrianglesGraph 4 ∧ maxMatchingSize twoTrianglesGraph = 2 ∧
    maxMatchingSize k6Graph = 3 ∧ 3 * maxMatchingSize twoTrianglesGraph = 2 * maxMatchingSize k6Graph := by
  have hk6_ge : 3 ≤ maxMatchingSize k6Graph := by
    let M₃ : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3), s(4, 5)}
    exact (show M₃.card = 3 by decide) ▸ card_le_maxMatchingSize k6Graph M₃ (by decide) (by decide)
  have hk6_le : maxMatchingSize k6Graph ≤ 3 := by
    refine Finset.sup_le fun M hM => ?_
    have h2m : 2 * M.card ≤ 6 := by
      rw [← card_edgeVerts_of_isMatching M (Finset.mem_filter.mp hM).2]
      simpa using Finset.card_le_univ (edgeVerts M)
    omega
  have h4 : maxMatchingSize twoTrianglesGraph = 2 := by decide
  have h5 : maxMatchingSize k6Graph = 3 := le_antisymm hk6_le hk6_ge
  exact ⟨by decide, by decide, by decide, h4, h5, by omega⟩

/-! ## Section 4: `Wajc '20` Adaptive Fractional Rounding & `BKSW '23` Value-Only Estimation Scope -/

/-- Handshaking identity `∑ v : V, graphDegree H v = 2 * H.edges.card` on `UndirGraph V`. -/
theorem sum_graphDegree_eq_two_mul_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    (H : UndirGraph V) : (∑ v : V, graphDegree H v) = 2 * H.edges.card := by
  suffices hq : ((∑ v : V, graphDegree H v : ℕ) : ℚ) = ((2 * H.edges.card : ℕ) : ℚ) by exact_mod_cast hq
  have h1 := sum_vertexFracLoad_eq_sum_edges H (fun _ => (1 : ℚ)) Finset.univ
  have hL : (∑ v : V, vertexFracLoad H (fun _ => (1 : ℚ)) v) = ((∑ v : V, graphDegree H v : ℕ) : ℚ) := by
    push_cast; refine Finset.sum_congr rfl fun v _ => ?_
    unfold vertexFracLoad graphDegree; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hR : (∑ e ∈ H.edges, (((Finset.univ : Finset V).filter fun v => v ∈ e).card : ℚ) * 1) =
      ((2 * H.edges.card : ℕ) : ℚ) := by
    have h2 : ∀ e ∈ H.edges,
        (((Finset.univ : Finset V).filter fun v => v ∈ e).card : ℚ) * 1 = 2 := fun e he => by
      rw [edge_univ_filter_card_eq_two H he, Nat.cast_ofNat, mul_one]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]; push_cast; rfl
  linarith

/-- **`Wajc '20` Adaptive-Adversary Dynamic Fractional-Rounding Kernel (`WajcBoundedDegreeKernel`):**
Models David Wajc's (*STOC 2020*, `doi:10.1145/3357713.3384258`) adaptive-adversary dynamic
fractional-matching sparsification kernel, maintaining a bounded-degree subgraph `H ⊆ G`
(`∀ v, deg_H(v) ≤ Δ_max`) and rounded fractional matching `w_out` on `H` preserving at least
`(1 - ε)` of the input fractional matching value `totalFracWeight G w_in`. -/
structure WajcBoundedDegreeKernel {V : Type*} [DecidableEq V]
    (G H : UndirGraph V) (w_in w_out : Sym2 V → ℚ) (Δ_max : ℕ) (ε : ℚ) : Prop where
  -- Sparsifier edges lie in the current underlying graph `G`.
  sub : H.edges ⊆ G.edges
  -- Bounded maximum degree `deg_H(v) ≤ Δ_max` enabling fast explicit matching maintenance on `H`.
  deg_le : ∀ v : V, graphDegree H v ≤ Δ_max
  -- Input weights form a valid fractional matching on `G`.
  frac_in : IsFractionalMatching G w_in
  -- Rounded output weights form a valid fractional matching on `H`.
  frac_out : IsFractionalMatching H w_out
  -- Adaptive-adversary `(1 - ε)` fractional value preservation.
  weight_keep : (1 - ε) * totalFracWeight G w_in ≤ totalFracWeight H w_out

/-- Linear edge-sparsity bound `2 * H.edges.card ≤ Fintype.card V * Δ_max` for `WajcBoundedDegreeKernel`. -/
theorem wajc_kernel_edge_sparsity {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} {w_in w_out : Sym2 V → ℚ} {Δ_max : ℕ} {ε : ℚ}
    (K : WajcBoundedDegreeKernel G H w_in w_out Δ_max ε) :
    2 * H.edges.card ≤ Fintype.card V * Δ_max := by
  rw [← sum_graphDegree_eq_two_mul_card_edges H]
  calc (∑ v : V, graphDegree H v) ≤ ∑ _v : V, Δ_max := Finset.sum_le_sum fun v _ => K.deg_le v
    _ = Fintype.card V * Δ_max := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Monotonicity `maxMatchingSize H ≤ maxMatchingSize G` whenever `H.edges ⊆ G.edges`. -/
theorem maxMatchingSize_mono_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G H : UndirGraph V} (hsub : H.edges ⊆ G.edges) : maxMatchingSize H ≤ maxMatchingSize G := by
  refine Finset.sup_le fun M hM => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact card_le_maxMatchingSize G M (Subset.trans hM.1 hsub) hM.2

/-- **`Wajc '20` Bipartite Adaptive Fractional-to-Integral Rounding (`wajc20_bipartite_integral_rounding`):**
On any bipartite graph `G : UndirGraph (L ⊕ R)` (`IsSumBipartite G`), `H` inherits an **integral**
matching of size `maxMatchingSize H` at least `(1 - ε) * totalFracWeight G w_in` while satisfying
`maxMatchingSize H ≤ maxMatchingSize G`. -/
theorem wajc20_bipartite_integral_rounding {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G H : UndirGraph (L ⊕ R)} {w_in w_out : Sym2 (L ⊕ R) → ℚ} {Δ_max : ℕ} {ε : ℚ}
    (hbipG : IsSumBipartite G) (K : WajcBoundedDegreeKernel G H w_in w_out Δ_max ε) :
    (1 - ε) * totalFracWeight G w_in ≤ (maxMatchingSize H : ℚ) ∧
    maxMatchingSize H ≤ maxMatchingSize G := by
  have hbipH : IsSumBipartite H := fun e he => hbipG e (K.sub he)
  have hfrac_vc := fractionalMatching_le_minVertexCoverSize H K.frac_out
  rw [konig_bipartite_minVertexCover_eq_maxMatching H hbipH] at hfrac_vc
  exact ⟨le_trans K.weight_keep hfrac_vc, maxMatchingSize_mono_of_subset K.sub⟩

/-- **`Wajc '20` + `BHN '16/'17` Adaptive-Adversary Dynamic Rounding Composition
(`wajc20_bhn_adaptive_rounding_composition`):**
Composing deterministic `BHNHierarchicalPartition G α γ L` (zero hidden random bits, adaptive-resilient)
with `WajcBoundedDegreeKernel G H (bhnEdgeWeight α P.ℓ) w_out Δ_max ε` (`ε ≤ 1`) preserves
`(1 - ε) * (maxMatchingSize G : ℚ) ≤ 2 * γ * totalFracWeight H w_out` on general graphs, and
composes with `Bernstein–Stein '16` `EDCS` `H_edcs` on `H` (`maxMatchingSize H_edcs ≤ maxMatchingSize G`). -/
theorem wajc20_bhn_adaptive_rounding_composition {V : Type*} [Fintype V] [DecidableEq V]
    {G H H_edcs : UndirGraph V} {w_out : Sym2 V → ℚ} {α γ ε lam : ℚ} {L Δ_max β β_minus : ℕ}
    (P : BHNHierarchicalPartition G α γ L)
    (K : WajcBoundedDegreeKernel G H (bhnEdgeWeight α P.ℓ) w_out Δ_max ε) (hε1 : ε ≤ 1)
    (hedcs : IsEDCS H H_edcs β β_minus) (hβ : 1 ≤ β) (hlam0 : 0 ≤ lam)
    (hbm : (1 - lam) * (β : ℚ) ≤ (β_minus : ℚ)) :
    (1 - ε) * (maxMatchingSize G : ℚ) ≤ 2 * γ * totalFracWeight H w_out ∧
    ((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (maxMatchingSize H : ℚ) ≤
      (maxMatchingSize H_edcs : ℚ) ∧
    maxMatchingSize H_edcs ≤ maxMatchingSize G := by
  have hbhn := (bhn1617_dual_fitting_two_gamma_theorem P).2.2.2.2
  have hleft : (1 - ε) * (maxMatchingSize G : ℚ) ≤ 2 * γ * totalFracWeight H w_out := by
    calc (1 - ε) * (maxMatchingSize G : ℚ)
        ≤ (1 - ε) * (2 * γ * P.totalWeight) := mul_le_mul_of_nonneg_left hbhn (by linarith)
      _ = 2 * γ * ((1 - ε) * totalFracWeight G (bhnEdgeWeight α P.ℓ)) := by
          unfold BHNHierarchicalPartition.totalWeight; ring
      _ ≤ 2 * γ * totalFracWeight H w_out := mul_le_mul_of_nonneg_left K.weight_keep (by linarith [P.hγ])
  exact ⟨hleft, edcs_general_graph_matching_ratio_two_thirds hedcs hβ hlam0 hbm,
    maxMatchingSize_mono_of_subset (Subset.trans hedcs.1 K.sub)⟩

/-- **Explicit Dynamic Matching Maintainer (`ExplicitDynamicMatchingMaintainer V`):**
Maintains an **explicit edge set** `M ⊆ G.edges` forming a valid matching (`IsMatching M`) after
each graph update (as achieved by `Solomon '16` `2`-approx, `Bernstein–Stein '15/'16` `(3/2 + ε)`,
and `Wajc '20` `(2 + ε)` adaptive-adversary rounding). -/
structure ExplicitDynamicMatchingMaintainer (V : Type*) [DecidableEq V] where
  -- Explicit maintained matching edge set `M(G) ⊆ E(G)`.
  maintainEdges : UndirGraph V → Finset (Sym2 V)
  -- Maintained edges belong to the current graph `G`.
  valid_sub : ∀ G : UndirGraph V, maintainEdges G ⊆ G.edges
  -- Maintained edges are pairwise vertex-disjoint and loopless.
  valid_matching : ∀ G : UndirGraph V, IsMatching (maintainEdges G)

/-- **Dynamic Matching-Size (Value-Only) Estimator (`DynamicMatchingValueEstimator V`):**
Outputs **only a nonnegative scalar estimate** `estimateValue G : ℚ` of `maxMatchingSize G`,
**without** maintaining or returning an explicit matching edge set `M ⊆ G.edges`. -/
structure DynamicMatchingValueEstimator (V : Type*) where
  -- Scalar rational estimate of `maxMatchingSize G` (no edge set returned).
  estimateValue : UndirGraph V → ℚ
  -- Nonnegativity of the scalar size estimate.
  estimate_nonneg : ∀ G : UndirGraph V, 0 ≤ estimateValue G

/-- Every `ExplicitDynamicMatchingMaintainer V` canonically induces a `DynamicMatchingValueEstimator V`
via `G ↦ (M(G).card : ℚ) ≤ maxMatchingSize G` (one-way forgetful projection from explicit edge sets
to scalar matching-size values). -/
def explicitMaintainer_induces_valueEstimator {V : Type*} [DecidableEq V]
    (M : ExplicitDynamicMatchingMaintainer V) : DynamicMatchingValueEstimator V where
  estimateValue := fun G => ((M.maintainEdges G).card : ℚ)
  estimate_nonneg := fun _ => Nat.cast_nonneg _

/-- Any value estimator induced by an `ExplicitDynamicMatchingMaintainer` never exceeds `maxMatchingSize G`. -/
theorem explicitMaintainer_value_le_maxMatchingSize {V : Type*} [Fintype V] [DecidableEq V]
    (M : ExplicitDynamicMatchingMaintainer V) (G : UndirGraph V) :
    (explicitMaintainer_induces_valueEstimator M).estimateValue G ≤ (maxMatchingSize G : ℚ) := by
  dsimp [explicitMaintainer_induces_valueEstimator]
  exact_mod_cast card_le_maxMatchingSize G (M.maintainEdges G) (M.valid_sub G) (M.valid_matching G)

/-- Cyclic vertex rotation `i ↦ i + 1` on `Fin 3` (`C_3` automorphism). -/
def rot3 (i : Fin 3) : Fin 3 :=
  i + 1

/-- **Value Estimation vs. Explicit Edge-Set Maintenance Symmetry Separation on `C_3`
(`triangle_no_rot3_invariant_nonempty_matching`):**
`triangleGraph` (`C_3`) is invariant under `rot3` and has `maxMatchingSize triangleGraph = 1`
(so scalar size estimation needs no symmetry breaking), whereas **no nonempty matching**
`M ⊆ triangleGraph.edges` is invariant under `Sym2.map rot3`! -/
theorem triangle_no_rot3_invariant_nonempty_matching :
    triangleGraph.edges.image (Sym2.map rot3) = triangleGraph.edges ∧
    maxMatchingSize triangleGraph = 1 ∧
    ∀ M ∈ triangleGraph.edges.powerset,
      IsMatching M → M.image (Sym2.map rot3) = M → M = ∅ := by
  decide

/-- Universal unwrapped form: every `rot3`-invariant matching of `triangleGraph` is empty (`card = 0 < 1`). -/
theorem triangle_automorphism_matching_eq_empty {M : Finset (Sym2 (Fin 3))}
    (hsub : M ⊆ triangleGraph.edges) (hm : IsMatching M)
    (hinv : M.image (Sym2.map rot3) = M) : M = ∅ :=
  triangle_no_rot3_invariant_nonempty_matching.2.2 M (Finset.mem_powerset.mpr hsub) hm hinv

/-- **`Bhattacharya–Kiss–Saranurak–Wajc '23` Oblivious-Adversary Value-Only Estimation Specification
(`BKSW23ObliviousValueEstimationSpec`):**
Scopes the `(1.973 + ε)` polylogarithmic-update bound of Bhattacharya, Kiss, Saranurak, and Wajc
(*SODA 2023*, `doi:10.1137/1.9781611977554.ch5`) **strictly** to scalar **dynamic matching-size
(value) estimation** (`DynamicMatchingValueEstimator V`) against an **oblivious adversary** — NOT
explicit edge-set maintenance (`ExplicitDynamicMatchingMaintainer V`). -/
structure BKSW23ObliviousValueEstimationSpec {V : Type*} [Fintype V] [DecidableEq V]
    (E : DynamicMatchingValueEstimator V) (ε : ℚ) : Prop where
  -- Strictly positive accuracy slack `ε > 0`.
  eps_pos : 0 < ε
  -- Scalar value output does not overshoot `maxMatchingSize G`.
  sound_le : ∀ G : UndirGraph V, E.estimateValue G ≤ (maxMatchingSize G : ℚ)
  -- Oblivious-adversary `(1.973 + ε)` scalar matching-size (value) approximation guarantee.
  value_approx : ∀ G : UndirGraph V,
    (maxMatchingSize G : ℚ) ≤ ((1973 : ℚ) / 1000 + ε) * E.estimateValue G

/-- **Strict Sub-`2` Value-Estimation Regime (`bksw23_sub_two_value_only_ratio`):**
For every `0 < ε < 27 / 1000`, any `E : DynamicMatchingValueEstimator V` satisfying
`BKSW23ObliviousValueEstimationSpec E ε` achieves a strictly better-than-`2` scalar **matching-size
(value) approximation** `(1973 / 1000 + ε < 2)` (`maxMatchingSize G < 2 * E.estimateValue G`
whenever `1 ≤ maxMatchingSize G`). -/
theorem bksw23_sub_two_value_only_ratio {V : Type*} [Fintype V] [DecidableEq V]
    {E : DynamicMatchingValueEstimator V} {ε : ℚ}
    (hspec : BKSW23ObliviousValueEstimationSpec E ε) (hε_lt : ε < (27 : ℚ) / 1000) :
    (1973 : ℚ) / 1000 + ε < 2 ∧
    ∀ G : UndirGraph V, 1 ≤ maxMatchingSize G →
      (maxMatchingSize G : ℚ) < 2 * E.estimateValue G := by
  have hlt2 : (1973 : ℚ) / 1000 + ε < 2 := by linarith
  refine ⟨hlt2, fun G hpos => ?_⟩
  have hge := hspec.value_approx G
  have h1q : (1 : ℚ) ≤ (maxMatchingSize G : ℚ) := by exact_mod_cast hpos
  have hcoef_pos : (0 : ℚ) < (1973 : ℚ) / 1000 + ε := by linarith [hspec.eps_pos]
  have hE_pos : 0 < E.estimateValue G := by nlinarith
  nlinarith

end PNP.BernsteinSteinEDCSAndWajcAdaptiveRoundingCore
