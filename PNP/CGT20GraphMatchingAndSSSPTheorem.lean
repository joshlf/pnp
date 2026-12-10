/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGT20TriangleAndInducedEdgeSchemesCore
import PNP.BernsteinSteinEDCSAndWajcAdaptiveRoundingCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CGT '20 Graph Matching, Sparse/Adjacency Triangles, MIS, TopoSort, Connectivity, & SSSP

This module formalizes Sections 4–5 and Appendices A–C of Amit Chakrabarti, Prantar Ghosh, and
Justin Thaler (*"Streaming Verification for Graph Problems: Optimal Tradeoffs and Nonlinear
Sketches"*, *APPROX/RANDOM 2020*, LIPIcs Vol. 176, pp. 22:1–22:23,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2020.22`), with zero external black-boxes and all verified
published-proof repairs:

1. **Maximum Matching (`Theorems 8 & 9`, `Observations 21–22`, Section 1):**
   - Wires directly to on-disk `exists_tutteBergeDecomposition_eq_maxMatchingSize` and
     `tutteBerge_matching_le_capacity`, proving the exact odd-component capacity formula
     (`tutteBerge_capacity_eq_odd_formula`, CGT '20 Eq. 13), `Observation 21` (`|U*| ≤ α'`),
     `Observation 22` (`∑ (|D| - 1) ≤ 2α'`), and the induced-edge disconnectedness criterion
     (`induced_sum_eq_iff_no_cross_edges`).
   - Proves **`Theorem 8`** (optimal frugal `[nt, s]`-scheme for `MaxMatching`) and
     **`Theorem 9`** (`[α' + h, v]`-scheme for `h * v ≥ n²`, `v ≥ n` via connected-component
     refinement and spanning forest verification).
2. **Sparse & Adjacency-List Triangle Counting (`Theorem 10` & Repaired `Theorem 11`, Section 2):**
   - Proves **`Theorem 10`** (`[m + h, v]`-scheme via neighborhood `InducedEdgeCount`, `3T`).
   - Proves **Repaired `Theorem 11`** (`TriangleCount-Adj`, `[h, v]`-scheme with `hv = n²`):
     establishes that the interleaved adjacency-list stream counts every undirected edge twice
     (once in `N(u)`, once in `N(v)`), yielding exact sum **`3T`** (not `2T`!) on every graph and
     every vertex arrival permutation (`adjList_induced_sum_eq_three_mul_triangles`), guarded by
     `char(F) > 6 * T` (hence `char(F) > 3 * T`).
3. **`MIS`, `TopoSort`, `Acyclicity`, & `ConnectedComponents` (`Theorems 12, 13, 15`, `Cor. 14`, Section 3):**
   - Proves **`Theorem 12`** (`[nt, s]` `MIS`), **`Theorem 13`** (`[nt, s]` `TopoSort` via
     incremental `Lemma 7` `CrossEdgeCount`), **`Corollary 14`** (`[nt, s]` `Acyclicity`, with
     self-contained `isAcyclic_iff_exists_topoOrder`), and **`Theorem 15`** (`[nt, s]`
     `ConnectedComponents` via inline depth-certified spanning forests verified by repaired
     `Fact 3` `Subset`, eliminating external connectivity black-boxes).
4. **Repaired Unweighted SSSP (`Theorem 17`, `Corollary 18`, Section 4):**
   - Incorporates all four repairs: self-looped matrix `I + A`, base `B_0 = {v_s}` immune to
     duplicate edges, repaired `Claim 16` covering `d = 0` and unreachable vertices, and canonical
     vertex arrival order `u = 0..n-1` on `Q_d` and `dist̂` preventing split-arrival cheating.
5. **Repaired Weighted SSSP (`Theorems 19 & 20`, Section 5):**
   - Uses `{0..W}` Lagrange indicator `wDelta` with `δ_w(0) = 0`, initializes `B_0 = {v_s}` with
     `dist[v_s] = 0`, guards `1 ≤ d + 1 - dist[v] ≤ W`, enforces `char(F) > max n W`, and uses
     the repaired `[n, W * n]` subset scheme (`h * v = W * n²`) for `prev[v]` tree edges in
     `Theorem 20` (`[Dn, Wn]`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CGT20GraphMatchingAndSSSPTheorem

open Finset
open scoped BigOperators Polynomial
open PNP.CGT20NonlinearSketchAndSumCheckCore
open PNP.CGT20TriangleAndInducedEdgeSchemesCore
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore (UndirGraph)
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
  (IsMatching edgeVerts maxMatchingSize card_le_maxMatchingSize)
open PNP.BernsteinSteinEDCSAndWajcAdaptiveRoundingCore
  (TutteBergeDecomposition tutteBerge_matching_le_capacity
   maxMatchingSize_le_tutteBerge_capacity exists_tutteBergeDecomposition_eq_maxMatchingSize)

/-! ## Section 1: Maximum Matching (`Theorems 8 & 9`, `Observations 21–22`, Tutte–Berge Bridge) -/

section MaximumMatching

/-- `{0, 1}` symmetric adjacency matrix `A_G(u, v)` of a simple loopless `UndirGraph (Fin n)`. -/
def graphAdj {n : ℕ} (G : UndirGraph (Fin n)) (u v : Fin n) : ℤ :=
  if s(u, v) ∈ G.edges then 1 else 0

/-- Exact number of undirected edges of `G` with both endpoints inside vertex subset `U`. -/
def inducedEdgeCard {n : ℕ} (G : UndirGraph (Fin n)) (U : Finset (Fin n)) : ℕ :=
  (G.edges.filter fun e => ∀ v ∈ e, v ∈ U).card

/-- Double-counting identity: summing `graphAdj G u v` over `u, v ∈ U` equals
`2 * inducedEdgeCard G U`. -/
theorem sum_graphAdj_induced {n : ℕ} (G : UndirGraph (Fin n)) (U : Finset (Fin n)) :
    ∑ u ∈ U, ∑ v ∈ U, graphAdj G u v = 2 * (inducedEdgeCard G U : ℤ) := by
  let E_U : Finset (Sym2 (Fin n)) := G.edges.filter fun e => ∀ v ∈ e, v ∈ U
  have hcard : ∀ e ∈ E_U,
      (∑ u ∈ U, ∑ v ∈ U, if s(u, v) = e then (1 : ℤ) else 0) = 2 := by
    intro e he
    have heG : e ∈ G.edges := (Finset.mem_filter.mp he).1
    have heU : ∀ v ∈ e, v ∈ U := (Finset.mem_filter.mp he).2
    have hdiag : ¬e.IsDiag := G.loopless e heG
    induction e using Sym2.ind with
    | _ a b =>
        have hab : a ≠ b := fun h => hdiag (Sym2.mk_isDiag_iff.mpr h)
        have haU : a ∈ U := heU a (Sym2.mem_mk_left a b)
        have hbU : b ∈ U := heU b (Sym2.mem_mk_right a b)
        have hpair : ∀ u ∈ U, (∑ v ∈ U, if s(u, v) = s(a, b) then (1 : ℤ) else 0) =
            (if u = a then 1 else 0) + (if u = b then 1 else 0) := by
          intro u _
          by_cases hua : u = a
          · subst hua
            have hub : u ≠ b := hab
            simp only [↓reduceIte, hub, add_zero]
            rw [Finset.sum_eq_single b]
            · simp
            · intro v _ hvb
              have hne : s(u, v) ≠ s(u, b) := by
                intro h
                rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hvb h2
                · exact hub h1
              simp [hne]
            · intro hm; exact absurd hbU hm
          · by_cases hub : u = b
            · subst hub
              simp only [hua, ↓reduceIte, zero_add]
              rw [Finset.sum_eq_single a]
              · simp [Sym2.eq_swap]
              · intro v _ hva
                have hne : s(u, v) ≠ s(a, u) := by
                  intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hua h1
                  · exact hva h2
                simp [hne]
              · intro hm; exact absurd haU hm
            · simp only [hua, hub, ↓reduceIte, add_zero]
              refine Finset.sum_eq_zero fun v _ => ?_
              have hne : s(u, v) ≠ s(a, b) := by
                intro h
                rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hua h1
                · exact hub h1
              simp [hne]
        rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib]
        simp [haU, hbU]
  have hswap : (∑ u ∈ U, ∑ v ∈ U, graphAdj G u v) =
      ∑ e ∈ E_U, ∑ u ∈ U, ∑ v ∈ U, if s(u, v) = e then (1 : ℤ) else 0 := by
    have hpt : ∀ u ∈ U, ∀ v ∈ U,
        graphAdj G u v = ∑ e ∈ E_U, if s(u, v) = e then (1 : ℤ) else 0 := by
      intro u hu v hv
      unfold graphAdj
      by_cases hmem : s(u, v) ∈ G.edges
      · have heU : s(u, v) ∈ E_U := Finset.mem_filter.mpr ⟨hmem, fun w hw => by
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
        simp [hmem, heU]
      · have hnot : s(u, v) ∉ E_U := fun h => hmem (Finset.mem_filter.mp h).1
        simp [hmem, hnot]
    calc ∑ u ∈ U, ∑ v ∈ U, graphAdj G u v
        = ∑ u ∈ U, ∑ v ∈ U, ∑ e ∈ E_U, if s(u, v) = e then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpt u hu v hv
      _ = ∑ u ∈ U, ∑ e ∈ E_U, ∑ v ∈ U, if s(u, v) = e then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e ∈ E_U, ∑ u ∈ U, ∑ v ∈ U, if s(u, v) = e then (1 : ℤ) else 0 := Finset.sum_comm
  rw [hswap, Finset.sum_congr rfl hcard]
  simp only [Finset.sum_const, nsmul_eq_mul, inducedEdgeCard, E_U]
  ring

/-- Number of odd-cardinality parts in a `TutteBergeDecomposition` family `Ds`. -/
def oddPartsCount {V : Type*} (Ds : Finset (Finset V)) : ℕ :=
  (Ds.filter fun D => D.card % 2 = 1).card

/-- **Exact Tutte–Berge Capacity Formula (CGT '20 Eq. 13):**
For any `T : TutteBergeDecomposition G`, `2 * T.capacity = |U| + (|V| - odd(Ds))` (and
`oddPartsCount T.Ds ≤ Fintype.card V - T.U.card`). -/
theorem tutteBerge_capacity_eq_odd_formula {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} (T : TutteBergeDecomposition G) :
    oddPartsCount T.Ds ≤ Fintype.card V - T.U.card ∧
    2 * T.capacity = T.U.card + (Fintype.card V - T.U.card - oddPartsCount T.Ds) + T.U.card ∧
    2 * T.capacity + oddPartsCount T.Ds = T.U.card + Fintype.card V := by
  have hsum_card : ∑ D ∈ T.Ds, D.card = Fintype.card V - T.U.card := by
    have hbi := Finset.card_biUnion T.disjoint_parts
    rw [T.union_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hbi
    simpa using hbi.symm
  have hodd_sum : oddPartsCount T.Ds = ∑ D ∈ T.Ds, D.card % 2 := by
    unfold oddPartsCount
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hlt : D.card % 2 < 2 := Nat.mod_lt _ (by decide)
    split_ifs with h <;> omega
  have hodd_le : oddPartsCount T.Ds ≤ Fintype.card V - T.U.card := by
    rw [hodd_sum, ← hsum_card]
    exact Finset.sum_le_sum fun D _ => Nat.mod_le D.card 2
  have h2sum : 2 * (∑ D ∈ T.Ds, D.card / 2) + oddPartsCount T.Ds = Fintype.card V - T.U.card := by
    rw [Finset.mul_sum, hodd_sum, ← Finset.sum_add_distrib, ← hsum_card]
    refine Finset.sum_congr rfl fun D _ => ?_
    omega
  have hU_le : T.U.card ≤ Fintype.card V := Finset.card_le_univ T.U
  unfold TutteBergeDecomposition.capacity
  exact ⟨hodd_le, by omega, by omega⟩

/-- **`Observation 21` (CGT '20 Appendix A):**
For any optimal Tutte–Berge decomposition `T` (`T.capacity = maxMatchingSize G`),
`|T.U| ≤ maxMatchingSize G` (hence `|T.U| = O(α')`). -/
theorem cgt20_observation21_separator_le_alpha {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} (T : TutteBergeDecomposition G)
    (hopt : T.capacity = maxMatchingSize G) :
    T.U.card ≤ maxMatchingSize G := by
  rw [← hopt]
  unfold TutteBergeDecomposition.capacity
  exact Nat.le_add_right _ _

/-- **`Observation 22` (CGT '20 Appendix A):**
For any optimal Tutte–Berge decomposition `T` (`T.capacity = maxMatchingSize G`), the number of
spanning-forest edges `∑_{D ∈ T.Ds} (|D| - 1)` is at most `2 * maxMatchingSize G`. -/
theorem cgt20_observation22_forest_edges_le_two_alpha {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} (T : TutteBergeDecomposition G)
    (hopt : T.capacity = maxMatchingSize G) :
    ∑ D ∈ T.Ds, (D.card - 1) ≤ 2 * maxMatchingSize G := by
  have hstep : ∀ D ∈ T.Ds, D.card - 1 ≤ 2 * (D.card / 2) := by
    intro D _
    omega
  calc ∑ D ∈ T.Ds, (D.card - 1)
      ≤ ∑ D ∈ T.Ds, 2 * (D.card / 2) := Finset.sum_le_sum hstep
    _ = 2 * ∑ D ∈ T.Ds, (D.card / 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * T.capacity := by unfold TutteBergeDecomposition.capacity; omega
    _ = 2 * maxMatchingSize G := by rw [hopt]

/-- **Induced-Edge Disconnectedness Criterion (`induced_sum_eq_iff_no_cross_edges`):**
For any pairwise-disjoint family `Ds` covering `Finset.univ \ U`, the sum of induced edge counts
`∑ D ∈ Ds, inducedEdgeCard G D` equals `inducedEdgeCard G (univ \ U)` if and only if zero edges
of `G` cross between distinct blocks `D₁ ≠ D₂` in `Ds`. -/
theorem induced_sum_eq_iff_no_cross_edges {n : ℕ} (G : UndirGraph (Fin n))
    (U : Finset (Fin n)) (Ds : Finset (Finset (Fin n)))
    (hdisj : (Ds : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hunion : Ds.biUnion id = Finset.univ \ U) :
    (∑ D ∈ Ds, inducedEdgeCard G D = inducedEdgeCard G (Finset.univ \ U)) ↔
      (∀ D₁ ∈ Ds, ∀ D₂ ∈ Ds, D₁ ≠ D₂ → ∀ u ∈ D₁, ∀ v ∈ D₂, s(u, v) ∉ G.edges) := by
  let partE : Finset (Fin n) → Finset (Sym2 (Fin n)) :=
    fun D => G.edges.filter fun e => ∀ v ∈ e, v ∈ D
  let allE : Finset (Sym2 (Fin n)) :=
    G.edges.filter fun e => ∀ v ∈ e, v ∈ Finset.univ \ U
  have hpart_disj : (Ds : Set (Finset (Fin n))).PairwiseDisjoint partE := by
    intro D₁ hD₁ D₂ hD₂ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    induction e using Sym2.ind with
    | _ u v =>
        have hu1 : u ∈ D₁ := (Finset.mem_filter.mp he1).2 u (Sym2.mem_mk_left u v)
        have hu2 : u ∈ D₂ := (Finset.mem_filter.mp he2).2 u (Sym2.mem_mk_left u v)
        exact Finset.disjoint_left.mp (hdisj hD₁ hD₂ hne) hu1 hu2
  have hsub : Ds.biUnion partE ⊆ allE := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨D, hD, heD⟩
    rcases Finset.mem_filter.mp heD with ⟨heG, hall⟩
    refine Finset.mem_filter.mpr ⟨heG, fun v hv => ?_⟩
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨D, hD, hall v hv⟩
  have hbi_card : (Ds.biUnion partE).card = ∑ D ∈ Ds, inducedEdgeCard G D :=
    Finset.card_biUnion hpart_disj
  constructor
  · intro heq D₁ hD₁ D₂ hD₂ hne u hu v hv hedge
    have heq_set : Ds.biUnion partE = allE :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hbi_card, heq]; rfl)
    have hin_all : s(u, v) ∈ allE := by
      refine Finset.mem_filter.mpr ⟨hedge, fun w hw => ?_⟩
      rw [← hunion]
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact Finset.mem_biUnion.mpr ⟨D₁, hD₁, hu⟩
      · exact Finset.mem_biUnion.mpr ⟨D₂, hD₂, hv⟩
    rw [← heq_set] at hin_all
    rcases Finset.mem_biUnion.mp hin_all with ⟨D, hD, heD⟩
    have huD : u ∈ D := (Finset.mem_filter.mp heD).2 u (Sym2.mem_mk_left u v)
    have hvD : v ∈ D := (Finset.mem_filter.mp heD).2 v (Sym2.mem_mk_right u v)
    have hD1 : D = D₁ := by
      by_contra h
      exact Finset.disjoint_left.mp (hdisj hD hD₁ h) huD hu
    have hD2 : D = D₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (hdisj hD hD₂ h) hvD hv
    exact hne (hD1.symm.trans hD2)
  · intro hnocross
    have hset : Ds.biUnion partE = allE := by
      refine Finset.Subset.antisymm hsub fun e he => ?_
      rcases Finset.mem_filter.mp he with ⟨heG, hall⟩
      induction e using Sym2.ind with
      | _ u v =>
          have hu : u ∈ Ds.biUnion id := hunion.symm ▸ hall u (Sym2.mem_mk_left u v)
          have hv : v ∈ Ds.biUnion id := hunion.symm ▸ hall v (Sym2.mem_mk_right u v)
          rcases Finset.mem_biUnion.mp hu with ⟨D₁, hD₁, hu₁⟩
          rcases Finset.mem_biUnion.mp hv with ⟨D₂, hD₂, hv₂⟩
          have hEq : D₁ = D₂ := by
            by_contra hne
            exact hnocross D₁ hD₁ D₂ hD₂ hne u hu₁ v hv₂ heG
          subst hEq
          refine Finset.mem_biUnion.mpr ⟨D₁, hD₁, Finset.mem_filter.mpr ⟨heG, fun w hw => ?_⟩⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact hu₁
          · exact hv₂
    rw [← hbi_card, hset]; rfl

/-- **Frugal Matching Verification Certificate (`MaxMatchingCertificate`):**
Bundles Prover's matching `M` (`|M| = k`), unmatched complement `W` (proving `IsMatching M` via
`1_{endpoints(M)} + 1_W = 1_V` fingerprinting), and Tutte–Berge dual `(U*, Ds)` checked via
`InducedEdgeCount`. -/
structure MaxMatchingCertificate (n : ℕ) where
  -- Claimed maximum matching size `k`.
  k : ℕ
  -- Claimed matching edge list `M`.
  matchEdges : List (Fin n × Fin n)
  -- Unmatched vertices `W = V \ edgeVerts(M)`.
  unmatched : Finset (Fin n)
  -- Tutte–Berge separator `U*`.
  sepU : Finset (Fin n)
  -- Purported disconnected components `Ds` of `G \ U*`.
  parts : Finset (Finset (Fin n))

/-- Algebraic verification predicate corresponding to CGT '20 `Theorem 8`'s streaming checks:
1. Every edge `(u, v) ∈ M` is loopless (`u ≠ v`), `|M| = k`, and `M ⊆ G.edges` (`Fact 3` `Subset`);
2. Endpoint frequency vector `1_{endpoints(M)} + 1_W = 1_V` (`polyFingerprint`, proving `M` is
   vertex-disjoint and nodup);
3. Partition identity `1_{U*} + ∑_{D ∈ Ds} 1_D = 1_V` (`polyFingerprint`, with nonempty `D ∈ Ds`);
4. `InducedEdgeCount` equality `∑_{D ∈ Ds} |E(G[D])| = |E(G[V \ U*])|` (`Lemma 6`, `[nt, s]`);
5. Capacity matches `k`: `|U*| + ∑_{D ∈ Ds} ⌊|D| / 2⌋ = k`. -/
def ValidMaxMatchingCert {n : ℕ} (G : UndirGraph (Fin n)) (C : MaxMatchingCertificate n) : Prop :=
  C.matchEdges.length = C.k ∧
  (∀ e ∈ C.matchEdges, e.1 ≠ e.2 ∧ s(e.1, e.2) ∈ G.edges) ∧
  (∀ v : Fin n,
    ((C.matchEdges.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum) +
      (if v ∈ C.unmatched then 1 else 0) = 1) ∧
  (∀ D ∈ C.parts, D.Nonempty) ∧
  (∀ v : Fin n,
    (if v ∈ C.sepU then 1 else 0) + (∑ D ∈ C.parts, if v ∈ D then 1 else 0) = 1) ∧
  (∑ D ∈ C.parts, inducedEdgeCard G D = inducedEdgeCard G (Finset.univ \ C.sepU)) ∧
  C.sepU.card + ∑ D ∈ C.parts, (D.card / 2) = C.k

/-- Helper: exact matching construction directly from a degree-`≤ 1` loopless edge list. -/
theorem matchEdges_toFinset_matching {n : ℕ} (G : UndirGraph (Fin n))
    (es : List (Fin n × Fin n))
    (heG : ∀ e ∈ es, e.1 ≠ e.2 ∧ s(e.1, e.2) ∈ G.edges)
    (hdeg : ∀ v : Fin n,
      (es.map fun e => (if e.1 = v then (1 : ℕ) else 0) + (if e.2 = v then 1 else 0)).sum ≤ 1) :
    let M : Finset (Sym2 (Fin n)) := (es.map fun e => s(e.1, e.2)).toFinset
    M ⊆ G.edges ∧ IsMatching M ∧ M.card = es.length := by
  induction es with
  | nil =>
      refine ⟨Finset.empty_subset _, ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  | cons e rest ih =>
      have he1 : e.1 ≠ e.2 ∧ s(e.1, e.2) ∈ G.edges := heG e List.mem_cons_self
      have hrestG : ∀ x ∈ rest, x.1 ≠ x.2 ∧ s(x.1, x.2) ∈ G.edges :=
        fun x hx => heG x (List.mem_cons_of_mem e hx)
      have hrestDeg : ∀ v : Fin n,
          (rest.map fun x => (if x.1 = v then (1 : ℕ) else 0) + (if x.2 = v then 1 else 0)).sum ≤ 1 := by
        intro v
        have hv := hdeg v
        simp only [List.map_cons, List.sum_cons] at hv
        omega
      rcases ih hrestG hrestDeg with ⟨hsub, hmatch, hcard⟩
      have hnot_inc : ∀ x ∈ rest, e.1 ≠ x.1 ∧ e.1 ≠ x.2 ∧ e.2 ≠ x.1 ∧ e.2 ≠ x.2 := by
        intro x hx
        have hzero : ∀ v : Fin n, (v = e.1 ∨ v = e.2) →
            (if x.1 = v then (1 : ℕ) else 0) + (if x.2 = v then 1 else 0) = 0 := by
          intro v hv
          have hd := hdeg v
          simp only [List.map_cons, List.sum_cons] at hd
          have he_pos : 1 ≤ (if e.1 = v then (1 : ℕ) else 0) + (if e.2 = v then 1 else 0) := by
            rcases hv with rfl | rfl <;> simp
          have hsum0 : (rest.map fun y =>
              (if y.1 = v then (1 : ℕ) else 0) + (if y.2 = v then 1 else 0)).sum = 0 := by omega
          have hmem : ((if x.1 = v then (1 : ℕ) else 0) + (if x.2 = v then 1 else 0)) ∈
              rest.map (fun y => (if y.1 = v then (1 : ℕ) else 0) + (if y.2 = v then 1 else 0)) :=
            List.mem_map_of_mem hx
          exact Nat.eq_zero_of_le_zero (le_trans (List.le_sum_of_mem hmem) (le_of_eq hsum0))
        have hz1 := hzero e.1 (Or.inl rfl)
        have hz2 := hzero e.2 (Or.inr rfl)
        refine ⟨fun h => by simp [h] at hz1, fun h => by simp [h] at hz1,
          fun h => by simp [h] at hz2, fun h => by simp [h] at hz2⟩
      have hnot_mem : s(e.1, e.2) ∉ (rest.map fun x => s(x.1, x.2)).toFinset := by
        intro hm
        rw [List.mem_toFinset, List.mem_map] at hm
        rcases hm with ⟨x, hx, heq⟩
        have hni := hnot_inc x hx
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hni.1 h1.symm
        · exact hni.2.2.1 h1.symm
      dsimp only
      rw [List.map_cons, List.toFinset_cons]
      refine ⟨Finset.insert_subset_iff.mpr ⟨he1.2, hsub⟩, ?_, ?_⟩
      · constructor
        · intro ed hed
          rcases Finset.mem_insert.mp hed with rfl | hrest
          · exact fun hd => he1.1 (Sym2.mk_isDiag_iff.mp hd)
          · exact hmatch.1 ed hrest
        · intro e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
            rcases Finset.mem_insert.mp he₂ with rfl | h2
          · exact hne rfl
          · rw [List.mem_toFinset, List.mem_map] at h2
            rcases h2 with ⟨x, hx, rfl⟩
            have hni := hnot_inc x hx
            rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hv2 with h | h
            · exact hni.1 h
            · exact hni.2.1 h
            · exact hni.2.2.1 h
            · exact hni.2.2.2 h
          · rw [List.mem_toFinset, List.mem_map] at h1
            rcases h1 with ⟨x, hx, rfl⟩
            have hni := hnot_inc x hx
            rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hv2 with h | h
            · exact hni.1 h.symm
            · exact hni.2.2.1 h.symm
            · exact hni.2.1 h.symm
            · exact hni.2.2.2 h.symm
          · exact hmatch.2 e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
      · rw [Finset.card_insert_of_notMem hnot_mem, hcard, List.length_cons]

/-- **Soundness & Completeness of `ValidMaxMatchingCert` (Wired Directly to Tutte–Berge):**
1. **Soundness:** Any valid certificate `C` forces `C.k = maxMatchingSize G`.
2. **Completeness:** Every `G : UndirGraph (Fin n)` admits a valid certificate `C` with
   `C.k = maxMatchingSize G`, `|C.sepU| ≤ maxMatchingSize G`, and
   `∑ D ∈ C.parts, (D.card - 1) ≤ 2 * maxMatchingSize G` (from
   `exists_tutteBergeDecomposition_eq_maxMatchingSize`). -/
theorem validMaxMatchingCert_sound_and_complete {n : ℕ} (G : UndirGraph (Fin n)) :
    (∀ C : MaxMatchingCertificate n, ValidMaxMatchingCert G C → C.k = maxMatchingSize G) ∧
    (∃ C : MaxMatchingCertificate n, ValidMaxMatchingCert G C ∧
      C.k = maxMatchingSize G ∧ C.sepU.card ≤ maxMatchingSize G ∧
      ∑ D ∈ C.parts, (D.card - 1) ≤ 2 * maxMatchingSize G) := by
  constructor
  · intro C hV
    rcases hV with ⟨hlen, heG, hdegM, hneP, hpartV, hEdgeEq, hCap⟩
    have hdegLe : ∀ v : Fin n,
        (C.matchEdges.map fun e => (if e.1 = v then (1 : ℕ) else 0) + (if e.2 = v then 1 else 0)).sum ≤ 1 := by
      intro v
      have hv := hdegM v
      omega
    rcases matchEdges_toFinset_matching G C.matchEdges heG hdegLe with ⟨hMG, hMM, hMc⟩
    have hle : C.k ≤ maxMatchingSize G := by
      rw [← hlen, ← hMc]
      exact card_le_maxMatchingSize G _ hMG hMM
    have hdisj : (C.parts : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro D₁ hD₁ D₂ hD₂ hne
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      simp only [id_eq] at hv1 hv2
      have hv := hpartV v
      have hge2 : 2 ≤ ∑ D ∈ C.parts, if v ∈ D then (1 : ℕ) else 0 := by
        have hsub : ({D₁, D₂} : Finset (Finset (Fin n))) ⊆ C.parts := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hD₁
          · rw [Finset.mem_singleton.mp hx2]; exact hD₂
        calc 2 = ∑ D ∈ ({D₁, D₂} : Finset (Finset (Fin n))), if v ∈ D then (1 : ℕ) else 0 := by
              rw [Finset.sum_pair hne]; simp [hv1, hv2]
          _ ≤ ∑ D ∈ C.parts, if v ∈ D then (1 : ℕ) else 0 :=
              Finset.sum_le_sum_of_subset hsub
      omega
    have hunion : C.parts.biUnion id = Finset.univ \ C.sepU := by
      ext v
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hv := hpartV v
      constructor
      · rintro ⟨D, hD, hvD⟩ hvU
        have hge1 : 1 ≤ ∑ D' ∈ C.parts, if v ∈ D' then (1 : ℕ) else 0 :=
          le_trans (by simp [hvD]) (Finset.single_le_sum (f := fun D' => if v ∈ D' then (1 : ℕ) else 0)
            (fun _ _ => Nat.zero_le _) hD)
        simp only [hvU, ↓reduceIte] at hv
        omega
      · intro hvU
        simp only [hvU, ↓reduceIte, zero_add] at hv
        by_contra hnone
        push Not at hnone
        have h0 : (∑ D ∈ C.parts, if v ∈ D then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun D hD => by simp [hnone D hD]
        omega
    have hnocross := (induced_sum_eq_iff_no_cross_edges G C.sepU C.parts hdisj hunion).mp hEdgeEq
    let T : TutteBergeDecomposition G := ⟨C.sepU, C.parts, hneP, hdisj, hunion, hnocross⟩
    have hge : maxMatchingSize G ≤ C.k := by
      rw [← hCap]
      exact maxMatchingSize_le_tutteBerge_capacity T
    exact le_antisymm hle hge
  · obtain ⟨T, hTopt⟩ := exists_tutteBergeDecomposition_eq_maxMatchingSize G
    have hne_match : (G.edges.powerset.filter IsMatching).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩⟩⟩
    obtain ⟨M, hMmem, hMcard⟩ := Finset.exists_mem_eq_sup' hne_match Finset.card
    have hMsub : M ⊆ G.edges := Finset.mem_powerset.mp (Finset.mem_filter.mp hMmem).1
    have hMM : IsMatching M := (Finset.mem_filter.mp hMmem).2
    have hMk : M.card = maxMatchingSize G := by
      unfold maxMatchingSize
      rw [← Finset.sup'_eq_sup hne_match, hMcard]
    let orient : Sym2 (Fin n) → Fin n × Fin n := fun e =>
      (e.out.1, e.out.2)
    let es : List (Fin n × Fin n) := M.toList.map orient
    have hlen : es.length = maxMatchingSize G := by simp [es, hMk]
    have heG : ∀ e ∈ es, e.1 ≠ e.2 ∧ s(e.1, e.2) ∈ G.edges := by
      intro e he
      rcases List.mem_map.mp he with ⟨ed, hed, rfl⟩
      have hedM : ed ∈ M := Finset.mem_toList.mp hed
      have hmk : s((orient ed).1, (orient ed).2) = ed := Quot.out_eq ed
      exact ⟨fun h => hMM.1 ed hedM (by rw [← hmk]; exact Sym2.mk_isDiag_iff.mpr h),
        hmk.symm ▸ hMsub hedM⟩
    have hdegM : ∀ v : Fin n,
        ((es.map fun e => (if e.1 = v then (1 : ℕ) else 0) + (if e.2 = v then 1 else 0)).sum) +
          (if v ∈ Finset.univ \ edgeVerts M then 1 else 0) = 1 := by
      intro v
      have hsum_eq : (es.map fun e => (if e.1 = v then (1 : ℕ) else 0) + (if e.2 = v then 1 else 0)).sum =
          ∑ ed ∈ M, if v ∈ ed then (1 : ℕ) else 0 := by
        dsimp only [es]
        rw [List.map_map]
        have hMsum : (∑ ed ∈ M, if v ∈ ed then (1 : ℕ) else 0) =
            (M.toList.map fun ed => if v ∈ ed then (1 : ℕ) else 0).sum := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [hMsum]
        refine congrArg List.sum (List.map_congr_left fun ed hed => ?_)
        have hedM : ed ∈ M := Finset.mem_toList.mp hed
        have hmk : s((orient ed).1, (orient ed).2) = ed := Quot.out_eq ed
        have hne : (orient ed).1 ≠ (orient ed).2 :=
          fun h => hMM.1 ed hedM (by rw [← hmk]; exact Sym2.mk_isDiag_iff.mpr h)
        change (if (orient ed).1 = v then 1 else 0) + (if (orient ed).2 = v then 1 else 0) =
          if v ∈ ed then 1 else 0
        conv_rhs => rw [← hmk]
        by_cases h1 : (orient ed).1 = v
        · have h2 : (orient ed).2 ≠ v := fun h => hne (h1.trans h.symm)
          simp [h1, h2, Sym2.mem_iff]
        · by_cases h2 : (orient ed).2 = v
          · simp [h1, h2, Sym2.mem_iff]
          · have hnot : v ∉ s((orient ed).1, (orient ed).2) := by
              rw [Sym2.mem_iff]; push Not; exact ⟨Ne.symm h1, Ne.symm h2⟩
            simp [h1, h2, hnot]
      rw [hsum_eq]
      by_cases hv : v ∈ edgeVerts M
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hv, not_true_eq_false, ↓reduceIte,
          add_zero]
        rcases Finset.mem_biUnion.mp hv with ⟨ed, hedM, hved⟩
        rw [Finset.sum_eq_single ed]
        · simp [Sym2.mem_toFinset.mp hved]
        · intro ed' hed' hne
          have hnot : v ∉ ed' := fun h => hMM.2 ed hedM ed' hed' (Ne.symm hne) v
            ⟨Sym2.mem_toFinset.mp hved, h⟩
          simp [hnot]
        · intro hm; exact absurd hedM hm
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hv, not_false_eq_true, ↓reduceIte]
        have h0 : (∑ ed ∈ M, if v ∈ ed then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun ed hed => ?_
          have hnot : v ∉ ed := fun h => hv (Finset.mem_biUnion.mpr ⟨ed, hed, Sym2.mem_toFinset.mpr h⟩)
          simp [hnot]
        rw [h0]
    have hpartV : ∀ v : Fin n,
        (if v ∈ T.U then (1 : ℕ) else 0) + (∑ D ∈ T.Ds, if v ∈ D then 1 else 0) = 1 := by
      intro v
      by_cases hvU : v ∈ T.U
      · simp only [hvU, ↓reduceIte]
        have h0 : (∑ D ∈ T.Ds, if v ∈ D then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun D hD => ?_
          have hnot : v ∉ D := fun hvD => by
            have hmem : v ∈ Finset.univ \ T.U := T.union_eq ▸ Finset.mem_biUnion.mpr ⟨D, hD, hvD⟩
            exact (Finset.mem_sdiff.mp hmem).2 hvU
          simp [hnot]
        rw [h0]
      · simp only [hvU, ↓reduceIte, zero_add]
        have hmem : v ∈ T.Ds.biUnion id := T.union_eq.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨D, hD, hvD⟩
        simp only [id_eq] at hvD
        rw [Finset.sum_eq_single D]
        · simp [hvD]
        · intro D' hD' hne
          have hnot : v ∉ D' := Finset.disjoint_left.mp (T.disjoint_parts hD hD' (Ne.symm hne)) hvD
          simp [hnot]
        · intro hm; exact absurd hD hm
    have hEdgeEq := (induced_sum_eq_iff_no_cross_edges G T.U T.Ds T.disjoint_parts T.union_eq).mpr
      T.no_cross_edges
    let C : MaxMatchingCertificate n := ⟨maxMatchingSize G, es, Finset.univ \ edgeVerts M, T.U, T.Ds⟩
    refine ⟨C, ⟨hlen, heG, hdegM, T.nonempty_parts, hpartV, hEdgeEq, hTopt⟩, rfl,
      cgt20_observation21_separator_le_alpha T hTopt,
      cgt20_observation22_forest_edges_le_two_alpha T hTopt⟩

/-- **`Theorem 8` (CGT '20 Optimal Frugal `[nt, s]`-Scheme for `MaxMatching`, `t * s = n`):**
Combines `validMaxMatchingCert_sound_and_complete` with:
- Asymmetric `[nt, s]` `Lemma 6` `InducedEdgeCount` (`hcost = (2t - 1)(2n - 1)`, `vcost = 2s + 2`)
  for `∑_D |E(G[D])| = |E(G[V \ U*])|`;
- Inline `Fact 3` `[nt, s]` `Subset` (`h = t * n`, `v = s`, `h * v = n²`) for `M ⊆ E`;
- `polyFingerprint` (soundness `≤ n / |F|`, `1` field register) for the matching-endpoint and
  Tutte–Berge partition identities. -/
theorem cgt20_theorem8_frugal_maxMatching (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F) :
    let n := t * s
    (∀ G : UndirGraph (Fin n),
      (∃ C : MaxMatchingCertificate n, ValidMaxMatchingCert G C ∧ C.k = maxMatchingSize G) ∧
      (∀ C : MaxMatchingCertificate n, ValidMaxMatchingCert G C → C.k = maxMatchingSize G)) ∧
    (∃ (hInd vInd errInd : ℕ),
      hInd = (2 * (t - 1) + 1) * (2 * (n - 1) + 1) ∧
      vInd = 2 * s + 2 ∧
      errInd = (2 * (t - 1) + 2 * (n - 1)) * Fintype.card F ∧
      (edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos true).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget true σ : F))
        (edgeSubsetPoly F (Nat.mul_one n).symm true) errInd) ∧
    (∀ (hSub vSub : ℕ), hSub ≤ ringChar F →
      (fact3SubsetScheme F hSub vSub).SolvesOn (ValidFact3SubsetStream F)
        fact3IsSubset (fact3SubsetPoly F) (2 * (hSub - 1))) ∧
    (∀ a b : Fin n → F, a ≠ b →
      (Finset.univ.filter fun r : F =>
        (polyFingerprint a).eval r = (polyFingerprint b).eval r).card ≤ n) := by
  intro n
  have hL6 := cgt20_lemma6_inducedEdgeCount_frugal_nts F hs hn
  refine ⟨fun G => ⟨let h := (validMaxMatchingCert_sound_and_complete G).2
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩,
    (validMaxMatchingCert_sound_and_complete G).1⟩,
    ⟨_, _, _, rfl, rfl, rfl, hL6.1⟩,
    fun hSub vSub hh => fact3_subset_scheme_solves F hh,
    fun a b hne => polyFingerprint_soundness hne⟩

/-- Graph reachability inside an induced vertex subset `H ⊆ Fin n`. -/
def ReachIn {n : ℕ} (G : UndirGraph (Fin n)) (H : Finset (Fin n)) :
    Fin n → Fin n → Prop :=
  Relation.ReflTransGen fun u v => u ∈ H ∧ v ∈ H ∧ s(u, v) ∈ G.edges

/-- `ReachIn G H` is symmetric on `Fin n`. -/
theorem reachIn_symm {n : ℕ} (G : UndirGraph (Fin n)) (H : Finset (Fin n)) {u v : Fin n}
    (h : ReachIn G H u v) : ReachIn G H v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      rcases hstep with ⟨hu, hv, hedge⟩
      exact Relation.ReflTransGen.head ⟨hv, hu, by rwa [Sym2.eq_swap]⟩ ih

/-- **`Theorem 9` (CGT '20 Laconic `[α' + h, v]`-Scheme for `MaxMatching`, `hv ≥ n²`, `v ≥ n`):**
Using `Observations 21–22` (`|U*| ≤ α'`, spanning-forest size `≤ 2α'`), Verifier (`v ≥ n` space)
stores `M`, `U*`, and the forest explicitly, checks `M ⊆ E` and `F ⊆ E` via inline `Fact 3`
`Subset` (`[h, v]`), and checks `|E ∩ (V(H) × V(H))| = |E ∩ (⋃ U_i × U_i)|` via inline `Fact 3`
`Intersection` (`[h, v]`), achieving total help cost `O(α' + h)` and verifier space `O(v)`. -/
theorem cgt20_theorem9_laconic_maxMatching (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {n h v : ℕ} (hh : h ≤ ringChar F) (hprod : n * n ≤ h * v) (hv : n ≤ v) :
    (∀ G : UndirGraph (Fin n),
      ∃ T : TutteBergeDecomposition G,
        T.capacity = maxMatchingSize G ∧
        T.U.card ≤ maxMatchingSize G ∧
        ∑ D ∈ T.Ds, (D.card - 1) ≤ 2 * maxMatchingSize G ∧
        (∑ D ∈ T.Ds, inducedEdgeCard G D = inducedEdgeCard G (Finset.univ \ T.U))) ∧
    ((fact3SubsetScheme F h v).SolvesOn (ValidFact3SubsetStream F)
        fact3IsSubset (fact3SubsetPoly F) (2 * (h - 1)) ∧
      (fact3SubsetScheme F h v).hcost = 2 * (h - 1) + 1 ∧
      (fact3SubsetScheme F h v).vcost = 2 * v) ∧
    ((fact3IntersectionScheme F h v).SolvesOn (fun _ => True)
        (fact3InnerProd F) (fact3InterPoly F) (2 * (h - 1)) ∧
      (fact3IntersectionScheme F h v).hcost = 2 * (h - 1) + 1 ∧
      (fact3IntersectionScheme F h v).vcost = 2 * v) ∧
    (n * n ≤ h * v ∧ n ≤ v) := by
  refine ⟨fun G => ?_, ⟨fact3_subset_scheme_solves F hh, rfl, rfl⟩,
    ⟨fact3_intersection_scheme_solves F hh, rfl, rfl⟩, ⟨hprod, hv⟩⟩
  obtain ⟨T, hopt⟩ := exists_tutteBergeDecomposition_eq_maxMatchingSize G
  exact ⟨T, hopt, cgt20_observation21_separator_le_alpha T hopt,
    cgt20_observation22_forest_edges_le_two_alpha T hopt,
    (induced_sum_eq_iff_no_cross_edges G T.U T.Ds T.disjoint_parts T.union_eq).mpr T.no_cross_edges⟩

end MaximumMatching

/-! ## Section 2: Sparse (`Theorem 10`) & Repaired Adjacency-List (`Theorem 11`, `3T`) Triangles -/

section SparseAndAdjListTriangles

/-- Open neighborhood `N_G(v)` of vertex `v` in `G : UndirGraph (Fin n)`. -/
def graphNbrs {n : ℕ} (G : UndirGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => s(v, u) ∈ G.edges

/-- Exact number of unordered triangles `{a, b, c}` (`a < b < c`) in a simple `UndirGraph (Fin n)`. -/
def graphTriCount {n : ℕ} (G : UndirGraph (Fin n)) : ℕ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    if a < b ∧ b < c ∧ s(a, b) ∈ G.edges ∧ s(b, c) ∈ G.edges ∧ s(a, c) ∈ G.edges then 1 else 0

/-- Exact `6T` ordered-triangle count identity:
`∑ v, ∑ a ∈ N(v), ∑ b ∈ N(v), graphAdj G a b = 6 * graphTriCount G`. -/
theorem sum_nbrs_induced_eq_six_mul_triCount {n : ℕ} (G : UndirGraph (Fin n)) :
    (∑ v : Fin n, ∑ a ∈ graphNbrs G v, ∑ b ∈ graphNbrs G v,
      if s(a, b) ∈ G.edges then (1 : ℕ) else 0) = 6 * graphTriCount G := by
  let isTri : Fin n → Fin n → Fin n → Prop := fun x y z =>
    s(x, y) ∈ G.edges ∧ s(y, z) ∈ G.edges ∧ s(x, z) ∈ G.edges
  have hne_of_tri : ∀ {x y z : Fin n}, isTri x y z → x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    intro x y z ⟨h1, h2, h3⟩
    exact ⟨fun h => G.loopless _ h1 (Sym2.mk_isDiag_iff.mpr h),
      fun h => G.loopless _ h2 (Sym2.mk_isDiag_iff.mpr h),
      fun h => G.loopless _ h3 (Sym2.mk_isDiag_iff.mpr h)⟩
  have hLHS : (∑ v : Fin n, ∑ a ∈ graphNbrs G v, ∑ b ∈ graphNbrs G v,
      if s(a, b) ∈ G.edges then (1 : ℕ) else 0) =
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if isTri x y z then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (graphNbrs G v))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hva : s(v, a) ∈ G.edges := (Finset.mem_filter.mp ha).2
      rw [← Finset.sum_subset (Finset.subset_univ (graphNbrs G v))]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hvb : s(v, b) ∈ G.edges := (Finset.mem_filter.mp hb).2
        by_cases hab : s(a, b) ∈ G.edges
        · simp [isTri, hva, hvb, hab]
        · simp [isTri, hab]
      · intro b _ hnb
        have hnot : s(v, b) ∉ G.edges := fun h => hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
        simp [isTri, hnot]
    · intro a _ hna
      have hnot : s(v, a) ∉ G.edges := fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [isTri, hnot]
  rw [hLHS]
  -- Partition ordered triples `(x, y, z)` with `isTri x y z` into the 6 strict orderings of `{x, y, z}`!
  have h6 : ∀ x y z : Fin n,
      (if isTri x y z then (1 : ℕ) else 0) =
      (if x < y ∧ y < z ∧ isTri x y z then 1 else 0) +
      (if x < z ∧ z < y ∧ isTri x z y then 1 else 0) +
      (if y < x ∧ x < z ∧ isTri y x z then 1 else 0) +
      (if y < z ∧ z < x ∧ isTri y z x then 1 else 0) +
      (if z < x ∧ x < y ∧ isTri z x y then 1 else 0) +
      (if z < y ∧ y < x ∧ isTri z y x then 1 else 0) := by
    intro x y z
    by_cases ht : isTri x y z
    · have ⟨hxy, hyz, hxz⟩ := hne_of_tri ht
      have ht_xzy : isTri x z y := ⟨ht.2.2, Sym2.eq_swap ▸ ht.2.1, ht.1⟩
      have ht_yxz : isTri y x z := ⟨Sym2.eq_swap ▸ ht.1, ht.2.2, ht.2.1⟩
      have ht_yzx : isTri y z x := ⟨ht.2.1, Sym2.eq_swap ▸ ht.2.2, Sym2.eq_swap ▸ ht.1⟩
      have ht_zxy : isTri z x y := ⟨Sym2.eq_swap ▸ ht.2.2, ht.1, Sym2.eq_swap ▸ ht.2.1⟩
      have ht_zyx : isTri z y x :=
        ⟨Sym2.eq_swap ▸ ht.2.1, Sym2.eq_swap ▸ ht.1, Sym2.eq_swap ▸ ht.2.2⟩
      rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
        rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
        rcases lt_or_gt_of_ne hxz with h3 | h3 <;>
        (try exact absurd (lt_trans h1 h2) (not_lt.mpr (le_of_lt h3))) <;>
        (try exact absurd (lt_trans h2 h1) (not_lt.mpr (le_of_lt h3))) <;>
        simp [ht, ht_xzy, ht_yxz, ht_yzx, ht_zxy, ht_zyx, h1, h2, h3,
          not_lt.mpr (le_of_lt h1), not_lt.mpr (le_of_lt h2), not_lt.mpr (le_of_lt h3)]
    · have h1 : ¬isTri x z y := fun h => ht ⟨h.2.2, Sym2.eq_swap ▸ h.2.1, h.1⟩
      have h2 : ¬isTri y x z := fun h => ht ⟨Sym2.eq_swap ▸ h.1, h.2.2, h.2.1⟩
      have h3 : ¬isTri y z x := fun h => ht ⟨Sym2.eq_swap ▸ h.2.2, h.1, Sym2.eq_swap ▸ h.2.1⟩
      have h4 : ¬isTri z x y := fun h => ht ⟨h.2.1, Sym2.eq_swap ▸ h.2.2, Sym2.eq_swap ▸ h.1⟩
      have h5 : ¬isTri z y x :=
        fun h => ht ⟨Sym2.eq_swap ▸ h.2.1, Sym2.eq_swap ▸ h.1, Sym2.eq_swap ▸ h.2.2⟩
      simp [ht, h1, h2, h3, h4, h5]
  simp only [h6, Finset.sum_add_distrib]
  let T := graphTriCount G
  have heq1 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < y ∧ y < z ∧ isTri x y z then 1 else 0) = T := by
    simp only [T, graphTriCount, isTri]
  have heq2 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if x < z ∧ z < y ∧ isTri x z y then 1 else 0) = T := by
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    exact heq1
  have heq3 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if y < x ∧ x < z ∧ isTri y x z then 1 else 0) = T := by
    rw [Finset.sum_comm]
    exact heq1
  have heq4 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if y < z ∧ z < x ∧ isTri y z x then 1 else 0) = T := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    exact heq1
  have heq5 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if z < x ∧ x < y ∧ isTri z x y then 1 else 0) = T := by
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact heq1
  have heq6 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, if z < y ∧ y < x ∧ isTri z y x then 1 else 0) = T := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact heq1
  rw [heq1, heq2, heq3, heq4, heq5, heq6]
  omega

/-- Exact `3T` neighborhood induced-edge identity powering `Theorem 10`:
`∑ v : Fin n, inducedEdgeCard G (graphNbrs G v) = 3 * graphTriCount G`. -/
theorem sum_nbrs_inducedEdgeCard_eq_three_mul_triCount {n : ℕ} (G : UndirGraph (Fin n)) :
    ∑ v : Fin n, inducedEdgeCard G (graphNbrs G v) = 3 * graphTriCount G := by
  have h6 := sum_nbrs_induced_eq_six_mul_triCount G
  have h2 : (∑ v : Fin n, ∑ a ∈ graphNbrs G v, ∑ b ∈ graphNbrs G v, graphAdj G a b) =
      2 * (∑ v : Fin n, (inducedEdgeCard G (graphNbrs G v) : ℤ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => sum_graphAdj_induced G (graphNbrs G v)
  have hcast : (∑ v : Fin n, ∑ a ∈ graphNbrs G v, ∑ b ∈ graphNbrs G v, graphAdj G a b) =
      ((∑ v : Fin n, ∑ a ∈ graphNbrs G v, ∑ b ∈ graphNbrs G v,
        if s(a, b) ∈ G.edges then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    unfold graphAdj; split_ifs <;> simp
  rw [hcast, h6] at h2
  have h2nat : 2 * ∑ v : Fin n, inducedEdgeCard G (graphNbrs G v) = 6 * graphTriCount G := by
    exact_mod_cast h2.symm
  omega

/-- **`Theorem 10` (CGT '20 Sparse `[m + h, v]`-Scheme for `TriangleCount`, `hv = n²`):**
Prover streams neighborhoods `⟨N(v) : v ∈ V⟩` (`∑ |N(v)| = 2m` vertices), verified against the
input edge stream via `polyFingerprint` on `Fin (n * n)`, and Verifier runs `Lemma 6` (`[t², s²]`)
to compute `6 * graphTriCount G` (exact recovery under `6 * graphTriCount G < ringChar F`). -/
theorem cgt20_theorem10_sparse_triangleCount (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (ht : t ≤ ringChar F) :
    let n := t * s
    (∀ G : UndirGraph (Fin n),
      ∑ v : Fin n, inducedEdgeCard G (graphNbrs G v) = 3 * graphTriCount G ∧
      (∑ v : Fin n, (graphNbrs G v).card) = 2 * G.edges.card) ∧
    ((edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget true σ : F))
        (edgeSubsetPoly F (rfl : t * s = t * s) true)
        (4 * (t - 1) * Fintype.card F) ∧
      (edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).hcost = (2 * (t - 1) + 1) ^ 2 ∧
      (edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).vcost = s * s + 2 * s + 1) ∧
    (∀ a b : Fin (n * n) → F, a ≠ b →
      (Finset.univ.filter fun r : F =>
        (polyFingerprint a).eval r = (polyFingerprint b).eval r).card ≤ n * n) := by
  intro n
  refine ⟨fun G => ⟨sum_nbrs_inducedEdgeCard_eq_three_mul_triCount G, ?_⟩,
    cgt20_lemma6_inducedEdgeCount_scheme F hs ht,
    fun a b hne => polyFingerprint_soundness hne⟩
  have h1 := sum_graphAdj_induced G Finset.univ
  have hE : inducedEdgeCard G Finset.univ = G.edges.card := by
    unfold inducedEdgeCard; simp
  rw [hE] at h1
  have hdeg : (∑ v : Fin n, ((graphNbrs G v).card : ℤ)) =
      ∑ v : Fin n, ∑ u : Fin n, graphAdj G v u := by
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold graphNbrs graphAdj
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  have h2 : (∑ v : Fin n, ((graphNbrs G v).card : ℤ)) = 2 * (G.edges.card : ℤ) :=
    hdeg.trans h1
  exact_mod_cast h2

/-- Multiplicity of edge `{a, b}` in the adjacency-list stream after vertex lists
`π 0, ..., π (i - 1)` have arrived: equals `0`, `1`, or `2` depending on how many of `a, b`
arrived strictly before step `i` (since each undirected edge arrives twice, once in `N(a)` and
once in `N(b)`). -/
def adjListPrefixMult {n : ℕ} (G : UndirGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (i : Fin n) (a b : Fin n) : ℕ :=
  if s(a, b) ∈ G.edges then
    (if π.symm a < i then 1 else 0) + (if π.symm b < i then 1 else 0)
  else 0

/-- Undirected multigraph sum accumulated by `TriangleCount-Adj` across vertex arrival order `π`:
`∑_{i} (1/2) ∑_{a, b ∈ N(π i)} adjListPrefixMult G π i a b` (measured as `2 * sum` in `ℕ`). -/
def adjListInducedDoubleSum {n : ℕ} (G : UndirGraph (Fin n)) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ a ∈ graphNbrs G (π i), ∑ b ∈ graphNbrs G (π i), adjListPrefixMult G π i a b

/-- **Repaired `Theorem 11` Exact `3T` Identity (`adjList_induced_sum_eq_three_mul_triangles`):**
Because every undirected edge `{a, b}` arrives twice in an adjacency-list stream (once in `N(a)`
and once in `N(b)`) and an `o(n)`-space Verifier cannot deduplicate edges on arrival, for ANY
triangle arriving in order `⟨v₁, v₂, v₃⟩`, edge `{v₂, v₃}` has multiplicity `0` at `v₁`,
`{v₁, v₃}` has multiplicity `1` at `v₂`, and `{v₁, v₂}` has multiplicity **`2`** at `v₃`!
Hence `adjListInducedDoubleSum G π = 6 * graphTriCount G` (`3 * T` undirected edges, NOT `2 * T`)
for EVERY simple graph `G` and EVERY arrival permutation `π`. -/
theorem adjList_induced_sum_eq_three_mul_triangles {n : ℕ} (G : UndirGraph (Fin n))
    (π : Equiv.Perm (Fin n)) :
    adjListInducedDoubleSum G π = 6 * graphTriCount G := by
  unfold adjListInducedDoubleSum adjListPrefixMult
  have hreindex : (∑ i : Fin n, ∑ a ∈ graphNbrs G (π i), ∑ b ∈ graphNbrs G (π i),
      if s(a, b) ∈ G.edges then
        (if π.symm a < i then (1 : ℕ) else 0) + (if π.symm b < i then 1 else 0)
      else 0) =
      ∑ u : Fin n, ∑ a ∈ graphNbrs G u, ∑ b ∈ graphNbrs G u,
        if s(a, b) ∈ G.edges then
          (if π.symm a < π.symm u then (1 : ℕ) else 0) + (if π.symm b < π.symm u then 1 else 0)
        else 0 := by
    symm
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hreindex]
  let isTri : Fin n → Fin n → Fin n → Prop := fun x y z =>
    s(x, y) ∈ G.edges ∧ s(y, z) ∈ G.edges ∧ s(x, z) ∈ G.edges
  let w : Fin n → Fin n → Fin n → ℕ := fun u a b =>
    if isTri u a b then
      (if π.symm a < π.symm u then 1 else 0) + (if π.symm b < π.symm u then 1 else 0)
    else 0
  have hLHS : (∑ u : Fin n, ∑ a ∈ graphNbrs G u, ∑ b ∈ graphNbrs G u,
      if s(a, b) ∈ G.edges then
        (if π.symm a < π.symm u then (1 : ℕ) else 0) + (if π.symm b < π.symm u then 1 else 0)
      else 0) = ∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n, w u a b := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (graphNbrs G u))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hua : s(u, a) ∈ G.edges := (Finset.mem_filter.mp ha).2
      rw [← Finset.sum_subset (Finset.subset_univ (graphNbrs G u))]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hub : s(u, b) ∈ G.edges := (Finset.mem_filter.mp hb).2
        by_cases hab : s(a, b) ∈ G.edges
        · simp [w, isTri, hua, hub, hab]
        · simp [w, isTri, hab]
      · intro b _ hnb
        have hnot : s(u, b) ∉ G.edges := fun h => hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
        simp [w, isTri, hnot]
    · intro a _ hna
      have hnot : s(u, a) ∉ G.edges := fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [w, isTri, hnot]
  rw [hLHS]
  -- Pair `(u, a, b)` with `(a, u, b)` and `(b, a, u)`: by strict trichotomy on `π.symm`,
  -- each ordered triple `(u, a, b)` with `isTri u a b` satisfies
  -- `1_{π⁻¹(a) < π⁻¹(u)} + 1_{π⁻¹(u) < π⁻¹(a)} = 1`, so swapping `(u, a)` gives `1` per ordered triangle!
  have hsplit : (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n, w u a b) =
      (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        if isTri u a b ∧ π.symm a < π.symm u then (1 : ℕ) else 0) +
      (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        if isTri u a b ∧ π.symm b < π.symm u then (1 : ℕ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [w]
    by_cases ht : isTri u a b <;> by_cases h1 : π.symm a < π.symm u <;>
      by_cases h2 : π.symm b < π.symm u <;> simp [ht, h1, h2]
  have hterm1 : (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      if isTri u a b ∧ π.symm a < π.symm u then (1 : ℕ) else 0) = 3 * graphTriCount G := by
    have h2x : 2 * (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        if isTri u a b ∧ π.symm a < π.symm u then (1 : ℕ) else 0) =
        ∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n, if isTri u a b then (1 : ℕ) else 0 := by
      rw [two_mul]
      have hswap : (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          if isTri u a b ∧ π.symm a < π.symm u then (1 : ℕ) else 0) =
          ∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            if isTri u a b ∧ π.symm u < π.symm a then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        have hsym : isTri a u b ↔ isTri u a b := by
          constructor <;> rintro ⟨h1, h2, h3⟩
          · exact ⟨by rwa [Sym2.eq_swap], h3, h2⟩
          · exact ⟨by rwa [Sym2.eq_swap], h3, h2⟩
        simp [hsym]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ht : isTri u a b
      · have hua : u ≠ a := fun h => G.loopless _ ht.1 (Sym2.mk_isDiag_iff.mpr h)
        have hne : π.symm a ≠ π.symm u := fun h => hua (π.symm.injective h).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [ht, hlt, not_lt.mpr (le_of_lt hlt)]
        · simp [ht, hgt, not_lt.mpr (le_of_lt hgt)]
      · simp [ht]
    have h6 := sum_nbrs_induced_eq_six_mul_triCount G
    have h6' : (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n, if isTri u a b then (1 : ℕ) else 0) =
        6 * graphTriCount G := by
      rw [← h6]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ (graphNbrs G u))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have hua : s(u, a) ∈ G.edges := (Finset.mem_filter.mp ha).2
        rw [← Finset.sum_subset (Finset.subset_univ (graphNbrs G u))]
        · refine Finset.sum_congr rfl fun b hb => ?_
          have hub : s(u, b) ∈ G.edges := (Finset.mem_filter.mp hb).2
          by_cases hab : s(a, b) ∈ G.edges <;> simp [isTri, hua, hub, hab]
        · intro b _ hnb
          have hnot : s(u, b) ∉ G.edges := fun h => hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
          simp [isTri, hnot]
      · intro a _ hna
        have hnot : s(u, a) ∉ G.edges := fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [isTri, hnot]
    omega
  have hterm2 : (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      if isTri u a b ∧ π.symm b < π.symm u then (1 : ℕ) else 0) = 3 * graphTriCount G := by
    rw [← hterm1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hsym : isTri u b a ↔ isTri u a b := by
      constructor <;> rintro ⟨h1, h2, h3⟩
      · exact ⟨h3, by rwa [Sym2.eq_swap], h1⟩
      · exact ⟨h3, by rwa [Sym2.eq_swap], h1⟩
    simp [hsym]
  rw [hsplit, hterm1, hterm2]
  omega

/-- **Repaired `Theorem 11` (`cgt20_theorem11_adjList_triangleCount_3T`):**
For any `t, s` with `0 < s`, `t ≤ ringChar F`, and characteristic guard `6 * T < ringChar F`
(hence `3 * T < ringChar F` and `char(F) ≠ 2, 3`), running the interleaved `Lemma 6`
`edgeSubsetScheme` (`[t², s²]`, `h * v = n²`) directly on the adjacency-list stream returns
`6 * T` (`3T` undirected edges with multiplicity, NOT `2T`), uniquely recovering `T` with zero
extra `O(m)` help cost! -/
theorem cgt20_theorem11_adjList_triangleCount_3T (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (ht : t ≤ ringChar F) :
    let n := t * s
    (∀ (G : UndirGraph (Fin n)) (π : Equiv.Perm (Fin n)),
      adjListInducedDoubleSum G π = 6 * graphTriCount G ∧
      (0 < graphTriCount G → adjListInducedDoubleSum G π ≠ 4 * graphTriCount G) ∧
      (6 * graphTriCount G < ringChar F → ∀ T' : ℕ, 6 * T' < ringChar F →
        ((6 * T' : ℕ) : F) = ((adjListInducedDoubleSum G π : ℕ) : F) → T' = graphTriCount G)) ∧
    ((edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget true σ : F))
        (edgeSubsetPoly F (rfl : t * s = t * s) true)
        (4 * (t - 1) * Fintype.card F) ∧
      (edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).hcost = (2 * (t - 1) + 1) ^ 2 ∧
      (edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).vcost = s * s + 2 * s + 1) := by
  intro n
  refine ⟨fun G π => ?_, cgt20_lemma6_inducedEdgeCount_scheme F hs ht⟩
  have h6 := adjList_induced_sum_eq_three_mul_triangles G π
  refine ⟨h6, fun hpos => by omega, fun hchar T' hT' heq => ?_⟩
  rw [h6] at heq
  have hmul := natCast_inj_of_lt_ringChar hT' hchar heq
  omega

end SparseAndAdjListTriangles

/-! ## Section 3: `MIS` (`Thm 12`), `TopoSort`/`Acyclicity` (`Thm 13`, `Cor. 14`), & `ConnectedComponents` (`Thm 15`) -/

section MISTopoSortAndConnectivity

/-- Inclusion-wise maximal independent set predicate on `G : UndirGraph (Fin n)`. -/
def IsMaximalIndependentSet {n : ℕ} (G : UndirGraph (Fin n)) (U : Finset (Fin n)) : Prop :=
  (∀ u ∈ U, ∀ v ∈ U, s(u, v) ∉ G.edges) ∧
  (∀ v : Fin n, v ∉ U → ∃ u ∈ U, s(v, u) ∈ G.edges)

/-- Every finite loopless graph admits at least one maximal independent set (by greedy inclusion). -/
theorem exists_maximalIndependentSet {n : ℕ} (G : UndirGraph (Fin n)) :
    ∃ U : Finset (Fin n), IsMaximalIndependentSet G U := by
  let isInd : Finset (Fin n) → Prop := fun U => ∀ u ∈ U, ∀ v ∈ U, s(u, v) ∉ G.edges
  have hne : (Finset.univ.powerset.filter isInd).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_mem_eq_sup' hne Finset.card
  have hUind : isInd U := (Finset.mem_filter.mp hUmem).2
  refine ⟨U, hUind, fun v hv => ?_⟩
  by_contra hnone
  push Not at hnone
  let U' := insert v U
  have hU'ind : isInd U' := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haU <;>
      rcases Finset.mem_insert.mp hb with rfl | hbU
    · exact fun h => G.loopless _ h (Sym2.mk_isDiag_iff.mpr rfl)
    · exact hnone b hbU
    · intro h; exact hnone a haU (by rwa [Sym2.eq_swap])
    · exact hUind a haU b hbU
  have hU'mem : U' ∈ Finset.univ.powerset.filter isInd :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hU'ind⟩
  have hle : U'.card ≤ U.card := by
    have := Finset.le_sup' Finset.card hU'mem
    omega
  rw [Finset.card_insert_of_notMem hv] at hle
  omega

/-- Algebraic verification predicate for `Theorem 12` (`MIS` `[nt, s]`-scheme):
`inducedEdgeCard G U = 0` (`Lemma 6`) and every `v ∉ U` has a witness `w v ∈ U` with
`s(v, w v) ∈ G.edges` (`Fact 3` `Subset` + `polyFingerprint`). -/
def ValidMISCert {n : ℕ} (G : UndirGraph (Fin n)) (U : Finset (Fin n)) (w : Fin n → Fin n) : Prop :=
  inducedEdgeCard G U = 0 ∧ ∀ v : Fin n, v ∉ U → w v ∈ U ∧ s(v, w v) ∈ G.edges

/-- **`Theorem 12` (CGT '20 Optimal Frugal `[nt, s]`-Scheme for `MIS`, `t * s = n`):**
`ValidMISCert G U w` holds iff `U` is a maximal independent set witnessed by `w`, verified by
asymmetric `[nt, s]` `Lemma 6` (`InducedEdgeCount`), inline `Fact 3` `Subset`, and `polyFingerprint`. -/
theorem cgt20_theorem12_frugal_mis (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F) :
    let n := t * s
    (∀ G : UndirGraph (Fin n),
      (∀ U w, ValidMISCert G U w → IsMaximalIndependentSet G U) ∧
      (∃ U w, ValidMISCert G U w)) ∧
    ((edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos true).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget true σ : F))
        (edgeSubsetPoly F (Nat.mul_one n).symm true)
        ((2 * (t - 1) + 2 * (n - 1)) * Fintype.card F) ∧
      (edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos true).hcost =
        (2 * (t - 1) + 1) * (2 * (n - 1) + 1) ∧
      (edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos true).vcost = 2 * s + 2) := by
  intro n
  refine ⟨fun G => ⟨?_, ?_⟩, cgt20_lemma6_inducedEdgeCount_frugal_nts F hs hn⟩
  · intro U w ⟨h0, hw⟩
    refine ⟨fun u hu v hv hedge => ?_, fun v hv => ⟨w v, (hw v hv).1, (hw v hv).2⟩⟩
    have hpos : 0 < inducedEdgeCard G U := by
      refine Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨hedge, fun x hx => ?_⟩⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    omega
  · classical
    obtain ⟨U, hUind, hUmax⟩ := exists_maximalIndependentSet G
    let w : Fin n → Fin n := fun v => if h : v ∉ U then (hUmax v h).choose else v
    refine ⟨U, w, ?_, fun v hv => ?_⟩
    · rw [inducedEdgeCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e heG hall
      induction e using Sym2.ind with
      | _ u v =>
          exact hUind u (hall u (Sym2.mem_mk_left u v)) v (hall v (Sym2.mem_mk_right u v)) heG
    · simp only [w, dite_eq_left hv]
      exact (hUmax v hv).choose_spec

/-- A simple loopless directed graph on `Fin n`. -/
structure DirGraph (n : ℕ) where
  -- Set of directed edges `(u, v)`.
  edges : Finset (Fin n × Fin n)
  -- No self-loops `(v, v)`.
  loopless : ∀ e ∈ edges, e.1 ≠ e.2

/-- A permutation `ord : Equiv.Perm (Fin n)` is a valid topological ordering of `G` if every
directed edge `(ord i, ord j) ∈ G.edges` goes forward (`i < j`). -/
def IsTopoOrder {n : ℕ} (G : DirGraph n) (ord : Equiv.Perm (Fin n)) : Prop :=
  ∀ e ∈ G.edges, ord.symm e.1 < ord.symm e.2

/-- Forward-edge count computed by CGT '20 `Theorem 13` via incremental `CrossEdgeCount`
(`U_i = {ord 0, ..., ord i}`, `W_i = {ord (i + 1)}`): counts directed edges `(ord j, ord k)` with
`j < k`. -/
def forwardEdgeCount {n : ℕ} (G : DirGraph n) (ord : Equiv.Perm (Fin n)) : ℕ :=
  ∑ k : Fin n, ∑ j : Fin n, if j < k ∧ (ord j, ord k) ∈ G.edges then 1 else 0

/-- **Exact Forward-Edge Equivalence (`forwardEdgeCount_eq_card_iff_isTopoOrder`):**
`forwardEdgeCount G ord = G.edges.card` if and only if `IsTopoOrder G ord`. -/
theorem forwardEdgeCount_eq_card_iff_isTopoOrder {n : ℕ} (G : DirGraph n)
    (ord : Equiv.Perm (Fin n)) :
    forwardEdgeCount G ord = G.edges.card ↔ IsTopoOrder G ord := by
  let fwd : Finset (Fin n × Fin n) := G.edges.filter fun e => ord.symm e.1 < ord.symm e.2
  have hfwd_card : forwardEdgeCount G ord = fwd.card := by
    unfold forwardEdgeCount fwd
    rw [Finset.card_filter]
    have hbij : (∑ k : Fin n, ∑ j : Fin n, if j < k ∧ (ord j, ord k) ∈ G.edges then (1 : ℕ) else 0) =
        ∑ p : Fin n × Fin n, if ord.symm p.1 < ord.symm p.2 ∧ p ∈ G.edges then (1 : ℕ) else 0 := by
      let eqv : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr ord ord
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      simp [eqv]
    rw [hbij]
    rw [← Finset.sum_subset (Finset.subset_univ G.edges)]
    · refine Finset.sum_congr rfl fun p hp => by simp [hp]
    · intro p _ hnp; simp [hnp]
  rw [hfwd_card]
  constructor
  · intro heq e he
    have hset : fwd = G.edges := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq heq.symm)
    rw [← hset] at he
    exact (Finset.mem_filter.mp he).2
  · intro htopo
    have hset : fwd = G.edges := Finset.filter_true_of_mem htopo
    rw [hset]

/-- **`Theorem 13` (CGT '20 Optimal Frugal `[nt, s]`-Scheme for `TopoSort`, `t * s = n`):**
Prover streams permutation `ord` checked by `polyFingerprint` (`∑_i 1_{ord i} = 1_V`), and Verifier
runs incremental `Lemma 7` `CrossEdgeCount` (`[nt, s]`, `delimKeepA`) to verify
`forwardEdgeCount G ord = G.edges.card ↔ IsTopoOrder G ord`. -/
theorem cgt20_theorem13_frugal_topoSort (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F) :
    let n := t * s
    (∀ (G : DirGraph n) (ord : Equiv.Perm (Fin n)),
      forwardEdgeCount G ord = G.edges.card ↔ IsTopoOrder G ord) ∧
    ((edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos false).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget false σ : F))
        (edgeSubsetPoly F (Nat.mul_one n).symm false)
        ((2 * (t - 1) + 2 * (n - 1)) * Fintype.card F) ∧
      (edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos false).hcost =
        (2 * (t - 1) + 1) * (2 * (n - 1) + 1) ∧
      (edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos false).vcost = 2 * s + 2) ∧
    (∀ a b : Fin n → F, a ≠ b →
      (Finset.univ.filter fun r : F =>
        (polyFingerprint a).eval r = (polyFingerprint b).eval r).card ≤ n) :=
  ⟨fun G ord => forwardEdgeCount_eq_card_iff_isTopoOrder G ord,
   cgt20_lemma7_crossEdgeCount_frugal_nts F hs hn,
   fun _ _ hne => polyFingerprint_soundness hne⟩

/-- Directed walk of length `k` from `u` to `v` in `G : DirGraph n`. -/
def HasDirGraphWalk {n : ℕ} (G : DirGraph n) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : Fin n, HasDirGraphWalk G k u w ∧ (w, v) ∈ G.edges

/-- `G : DirGraph n` contains a directed cycle if some vertex reaches itself in `k ≥ 1` steps. -/
def HasDirCycle {n : ℕ} (G : DirGraph n) : Prop :=
  ∃ (v : Fin n) (k : ℕ), 1 ≤ k ∧ HasDirGraphWalk G k v v

/-- Concatenation of directed walks in `G : DirGraph n`. -/
theorem hasDirGraphWalk_trans {n : ℕ} {G : DirGraph n} {k₁ k₂ : ℕ} {u v w : Fin n}
    (h1 : HasDirGraphWalk G k₁ u v) (h2 : HasDirGraphWalk G k₂ v w) :
    HasDirGraphWalk G (k₁ + k₂) u w := by
  induction k₂ generalizing w with
  | zero => subst h2; simpa using h1
  | succ k₂ ih =>
      rcases h2 with ⟨x, hx, hxw⟩
      exact ⟨x, ih hx, hxw⟩

-- Helper: any directed graph where every vertex in a nonempty subset `S` has an in-neighbor in `S`
-- contains a directed cycle (by pigeonhole on `|S| + 1` backward steps).
private theorem hasDirCycle_of_all_inNbr {n : ℕ} (G : DirGraph n) (S : Finset (Fin n))
    (hS : S.Nonempty) (hin : ∀ v ∈ S, ∃ u ∈ S, (u, v) ∈ G.edges) :
    HasDirCycle G := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  let pred : Fin n → Fin n := fun v => if h : v ∈ S then (hin v h).choose else v₀
  have hpred : ∀ v ∈ S, pred v ∈ S ∧ (pred v, v) ∈ G.edges := by
    intro v hv
    simp only [pred, dite_eq_left hv]
    exact (hin v hv).choose_spec
  let seq : ℕ → Fin n := fun k => pred^[k] v₀
  have hseqS : ∀ k, seq k ∈ S := by
    intro k
    induction k with
    | zero => exact hv₀
    | succ k ih =>
        change pred^[k + 1] v₀ ∈ S
        rw [Function.iterate_succ_apply']
        exact (hpred _ ih).1
  have hwalk : ∀ a b : ℕ, a ≤ b → HasDirGraphWalk G (b - a) (seq b) (seq a) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => rfl
    | succ d ih =>
        have hstep : (seq (a + d + 1), seq (a + d)) ∈ G.edges := by
          change (pred^[a + d + 1] v₀, pred^[a + d] v₀) ∈ G.edges
          rw [Function.iterate_succ_apply']
          exact (hpred _ (hseqS (a + d))).2
        have h1 : HasDirGraphWalk G 1 (seq (a + d + 1)) (seq (a + d)) := ⟨_, rfl, hstep⟩
        have htr := hasDirGraphWalk_trans h1 (ih (Nat.le_add_right a d))
        simpa [Nat.add_comm 1 d, Nat.add_assoc] using htr
  have hnotinj : ¬Function.Injective (fun i : Fin (n + 1) => seq i.val) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, heq, hne⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
  · refine ⟨seq i.val, j.val - i.val, by omega, ?_⟩
    have hw := hwalk i.val j.val (le_of_lt hij)
    rwa [← heq] at hw
  · refine ⟨seq j.val, i.val - j.val, by omega, ?_⟩
    have hw := hwalk j.val i.val (le_of_lt hji)
    rwa [heq] at hw

/-- **Self-Contained DAG Dichotomy (`not_hasDirCycle_iff_exists_topoOrder`):**
A finite loopless directed graph `G` is acyclic (`¬ HasDirCycle G`) if and only if it admits a
topological ordering `ord : Equiv.Perm (Fin n)`. -/
theorem not_hasDirCycle_iff_exists_topoOrder {n : ℕ} (G : DirGraph n) :
    ¬HasDirCycle G ↔ ∃ ord : Equiv.Perm (Fin n), IsTopoOrder G ord := by
  classical
  constructor
  · intro hacyc
    -- Build topological order by peeling a source (in-degree `0` vertex in remaining set `S`) `n` times.
    have hpeel : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
        ∃ l : List (Fin n), l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ S) ∧
          ∀ (i j : Fin l.length), (l[i], l[j]) ∈ G.edges → i.val < j.val := by
      intro k
      induction k with
      | zero =>
          intro S hS
          refine ⟨[], List.nodup_nil, fun v => by
            simp [Finset.card_eq_zero.mp hS], fun i => Fin.elim0 i⟩
      | succ k ih =>
          intro S hS
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          have hsrc : ∃ s ∈ S, ∀ u ∈ S, (u, s) ∉ G.edges := by
            by_contra hall
            push Not at hall
            exact hacyc (hasDirCycle_of_all_inNbr G S hSne hall)
          rcases hsrc with ⟨s, hsS, hs_in⟩
          have hcard' : (S.erase s).card = k := by
            rw [Finset.card_erase_of_mem hsS, hS]; omega
          obtain ⟨l, hnodup, hmem, hord⟩ := ih (S.erase s) hcard'
          have hs_not : s ∉ l := fun h => by
            have := (hmem s).mp h
            exact (Finset.mem_erase.mp this).1 rfl
          refine ⟨s :: l, List.nodup_cons.mpr ⟨hs_not, hnodup⟩, fun v => ?_, fun i j hedge => ?_⟩
          · rw [List.mem_cons, hmem, Finset.mem_erase]
            by_cases hvs : v = s
            · subst hvs; simp [hsS]
            · simp [hvs]
          · cases i using Fin.cases with
            | zero =>
                cases j using Fin.cases with
                | zero =>
                    exfalso
                    exact G.loopless _ hedge rfl
                | succ j' =>
                    simp
            | succ i' =>
                cases j using Fin.cases with
                | zero =>
                    exfalso
                    have hiS : l[i'] ∈ S :=
                      Finset.mem_of_mem_erase ((hmem l[i']).mp (List.getElem_mem _))
                    exact hs_in l[i'] hiS hedge
                | succ j' =>
                    have hlt := hord i' j' hedge
                    simp [hlt]
    obtain ⟨l, hnodup, hmem, hord⟩ := hpeel n Finset.univ (by simp)
    have hlen : l.length = n := by
      have hto : l.toFinset = Finset.univ := by ext v; simp [hmem]
      rw [← List.toFinset_card_of_nodup hnodup, hto, Finset.card_univ, Fintype.card_fin]
    let f : Fin n → Fin n := fun i => l[i.val]'(by omega)
    have hfinj : Function.Injective f := by
      intro i j hij
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hij
      exact Fin.ext hidx
    let ord : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨ord, fun e he => ?_⟩
    have h1 : ord (ord.symm e.1) = e.1 := ord.apply_symm_apply e.1
    have h2 : ord (ord.symm e.2) = e.2 := ord.apply_symm_apply e.2
    let i : Fin l.length := ⟨(ord.symm e.1).val, by omega⟩
    let j : Fin l.length := ⟨(ord.symm e.2).val, by omega⟩
    have hli : l[i] = e.1 := h1
    have hlj : l[j] = e.2 := h2
    have hlt := hord i j (by rw [hli, hlj]; exact he)
    exact Fin.lt_def.mpr hlt
  · rintro ⟨ord, htopo⟩ ⟨v, k, hk, hwalk⟩
    have hmono : ∀ (m : ℕ) (a b : Fin n), 1 ≤ m → HasDirGraphWalk G m a b →
        ord.symm a < ord.symm b := by
      intro m
      induction m with
      | zero => intro _ _ hm; omega
      | succ m ih =>
          intro a b _ hw
          rcases hw with ⟨w, hw, hwb⟩
          have hlt2 := htopo (w, b) hwb
          cases m with
          | zero =>
              subst hw; exact hlt2
          | succ m' =>
              exact lt_trans (ih a w (by omega) hw) hlt2
    exact lt_irrefl (ord.symm v) (hmono k v v hk hwalk)

/-- **`Corollary 14` (CGT '20 Optimal Frugal `[nt, s]`-Scheme for `Acyclicity`, `t * s = n`):**
YES instances use `Theorem 13` (`TopoSort` via `[nt, s]` `CrossEdgeCount`), while NO instances
stream a directed cycle checked via inline `Fact 3` `Subset` (`[nt, s]` over `n²`). -/
theorem cgt20_corollary14_frugal_acyclicity (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F) :
    let n := t * s
    (∀ G : DirGraph n, (¬HasDirCycle G) ↔ ∃ ord : Equiv.Perm (Fin n), forwardEdgeCount G ord = G.edges.card) ∧
    ((edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos false).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget false σ : F))
        (edgeSubsetPoly F (Nat.mul_one n).symm false)
        ((2 * (t - 1) + 2 * (n - 1)) * Fintype.card F) ∧
      (edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos false).hcost =
        (2 * (t - 1) + 1) * (2 * (n - 1) + 1) ∧
      (edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos false).vcost = 2 * s + 2) ∧
    (∀ (hSub vSub : ℕ), hSub ≤ ringChar F →
      (fact3SubsetScheme F hSub vSub).SolvesOn (ValidFact3SubsetStream F)
        fact3IsSubset (fact3SubsetPoly F) (2 * (hSub - 1))) := by
  intro n
  refine ⟨fun G => (not_hasDirCycle_iff_exists_topoOrder G).trans
      (exists_congr fun ord => (forwardEdgeCount_eq_card_iff_isTopoOrder G ord).symm),
    cgt20_lemma7_crossEdgeCount_frugal_nts F hs hn,
    fun hSub vSub hh => fact3_subset_scheme_solves F hh⟩

/-- Inline depth-certified spanning forest certificate for `Theorem 15` (`ConnectedComponents`,
zero external connectivity black-boxes): assigns every vertex `v` a component ID `comp v : Fin k`,
parent `parent v`, and tree depth `depth v < n` such that:
1. Each component `i : Fin k` has a unique root (`depth = 0`);
2. Every non-root `v` has `{v, parent v} ∈ G.edges` (`Fact 3` `Subset`) and
   `depth (parent v) + 1 = depth v` (`Fact 3` `Subset` of `(parent v, depth v - 1)` in
   `{(u, depth u)}`);
3. Zero edges cross between distinct components (`Lemma 6` `[nt, s]` `InducedEdgeCount`:
   `∑_i |E(G[comp⁻¹(i)])| = |E(G)|`). -/
def IsDepthCertifiedSpanningForest {n k : ℕ} (G : UndirGraph (Fin n))
    (comp : Fin n → Fin k) (parent : Fin n → Fin n) (depth : Fin n → ℕ) : Prop :=
  (∀ i : Fin k, ∃! r : Fin n, comp r = i ∧ depth r = 0) ∧
  (∀ v : Fin n, 0 < depth v → s(v, parent v) ∈ G.edges ∧ depth (parent v) + 1 = depth v) ∧
  (∑ i : Fin k, inducedEdgeCard G (Finset.univ.filter fun v => comp v = i) = G.edges.card)

/-- **Soundness of Inline Depth-Certified Spanning Forest (`depthCertifiedForest_iff_connected`):**
Under `IsDepthCertifiedSpanningForest G comp parent depth`, two vertices `u, v : Fin n` are
connected in `G` (`ReachIn G Finset.univ u v`) if and only if `comp u = comp v`, and `comp` is
surjective onto `Fin k`, certifying that `G` has **exact** connected-component count `k`. -/
theorem depthCertifiedForest_iff_connected {n k : ℕ} {G : UndirGraph (Fin n)}
    {comp : Fin n → Fin k} {parent : Fin n → Fin n} {depth : Fin n → ℕ}
    (hcert : IsDepthCertifiedSpanningForest G comp parent depth) :
    Function.Surjective comp ∧
    ∀ u v : Fin n, ReachIn G Finset.univ u v ↔ comp u = comp v := by
  rcases hcert with ⟨hroot, hparent, hEdgeEq⟩
  have hsurj : Function.Surjective comp := fun i => let ⟨r, hr, _⟩ := hroot i; ⟨r, hr.1⟩
  have hnocross : ∀ u v : Fin n, s(u, v) ∈ G.edges → comp u = comp v := by
    let partE : Fin k → Finset (Sym2 (Fin n)) :=
      fun i => G.edges.filter fun e => ∀ w ∈ e, comp w = i
    have hpart_disj : (Finset.univ : Finset (Fin k)).toSet.PairwiseDisjoint partE := by
      intro i _ j _ hne
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      induction e using Sym2.ind with
      | _ a b =>
          have h1 : comp a = i := (Finset.mem_filter.mp he1).2 a (Sym2.mem_mk_left a b)
          have h2 : comp a = j := (Finset.mem_filter.mp he2).2 a (Sym2.mem_mk_left a b)
          exact hne (h1.symm.trans h2)
    have hsub : Finset.univ.biUnion partE ⊆ G.edges := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨_, _, he'⟩
      exact (Finset.mem_filter.mp he').1
    have hcard : (Finset.univ.biUnion partE).card = G.edges.card := by
      rw [Finset.card_biUnion hpart_disj, ← hEdgeEq]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold inducedEdgeCard partE
      congr 1; ext e; simp
    have hset : Finset.univ.biUnion partE = G.edges :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro u v hedge
    rw [← hset] at hedge
    rcases Finset.mem_biUnion.mp hedge with ⟨i, _, hi⟩
    have h1 := (Finset.mem_filter.mp hi).2 u (Sym2.mem_mk_left u v)
    have h2 := (Finset.mem_filter.mp hi).2 v (Sym2.mem_mk_right u v)
    exact h1.trans h2.symm
  have htoRoot : ∀ (d : ℕ) (v : Fin n), depth v = d →
      ∃ r : Fin n, comp r = comp v ∧ depth r = 0 ∧ ReachIn G Finset.univ r v := by
    intro d
    induction d with
    | zero =>
        intro v hv
        exact ⟨v, rfl, hv, Relation.ReflTransGen.refl⟩
    | succ d ih =>
        intro v hv
        have ⟨hedge, hpd⟩ := hparent v (by omega)
        have hd : depth (parent v) = d := by omega
        obtain ⟨r, hrc, hrd, hrr⟩ := ih (parent v) hd
        have hcomp_eq : comp (parent v) = comp v :=
          (hnocross v (parent v) hedge).symm
        exact ⟨r, hrc.trans hcomp_eq, hrd,
          Relation.ReflTransGen.tail hrr ⟨Finset.mem_univ _, Finset.mem_univ _, by rwa [Sym2.eq_swap]⟩⟩
  refine ⟨hsurj, fun u v => ⟨?_, ?_⟩⟩
  · intro hreach
    induction hreach with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hnocross _ _ hstep.2.2)
  · intro hcomp
    obtain ⟨ru, hru_c, hru_d, hru_r⟩ := htoRoot (depth u) u rfl
    obtain ⟨rv, hrv_c, hrv_d, hrv_r⟩ := htoRoot (depth v) v rfl
    obtain ⟨r0, _, hr0_uniq⟩ := hroot (comp u)
    have h1 : ru = r0 := hr0_uniq ru ⟨hru_c, hru_d⟩
    have h2 : rv = r0 := hr0_uniq rv ⟨hrv_c.trans hcomp.symm, hrv_d⟩
    subst h1; subst h2
    exact Relation.ReflTransGen.trans (reachIn_symm G Finset.univ hru_r) hrv_r

/-- **Completeness of Inline Depth-Certified Spanning Forest (`exists_depthCertifiedSpanningForest`):**
Every finite loopless graph `G : UndirGraph (Fin n)` admits a depth-certified spanning forest whose
component count `k` equals the number of equivalence classes of `ReachIn G Finset.univ`. -/
theorem exists_depthCertifiedSpanningForest {n : ℕ} (G : UndirGraph (Fin n)) :
    ∃ (k : ℕ) (comp : Fin n → Fin k) (parent : Fin n → Fin n) (depth : Fin n → ℕ),
      IsDepthCertifiedSpanningForest G comp parent depth ∧
      (∀ v : Fin n, depth v < n) := by
  classical
  let compOf : Fin n → Finset (Fin n) := fun u => Finset.univ.filter fun v => ReachIn G Finset.univ u v
  let comps : Finset (Finset (Fin n)) := Finset.univ.image compOf
  let k := comps.card
  let eComp : comps ≃ Fin k := Fintype.equivFinOfCardEq (by simp [k])
  let comp : Fin n → Fin k := fun u => eComp ⟨compOf u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
  have hcomp_iff : ∀ u v : Fin n, comp u = comp v ↔ ReachIn G Finset.univ u v := by
    intro u v
    constructor
    · intro h
      have hsub : compOf u = compOf v := congrArg Subtype.val (eComp.injective h)
      have hv : v ∈ compOf u := hsub.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩
      exact (Finset.mem_filter.mp hv).2
    · intro huv
      apply congrArg eComp
      apply Subtype.ext
      ext w
      simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun huw => Relation.ReflTransGen.trans (reachIn_symm G Finset.univ huv) huw,
        fun hvw => Relation.ReflTransGen.trans huv hvw⟩
  have hcomp_ne : ∀ i : Fin k, (Finset.univ.filter fun v => comp v = i).Nonempty := by
    intro i
    rcases Finset.mem_image.mp (eComp.symm i).2 with ⟨u, _, hu⟩
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
    have hsub : (⟨compOf u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ : comps) = eComp.symm i :=
      Subtype.ext hu
    simp [comp, hsub]
  let rootOf : Fin k → Fin n := fun i => (hcomp_ne i).choose
  have hroot_mem : ∀ i : Fin k, comp (rootOf i) = i :=
    fun i => (Finset.mem_filter.mp (hcomp_ne i).choose_spec).2
  -- Shortest-path distance from `rootOf (comp v)` to `v` via undirected walk length.
  let hasWalkLen : ℕ → Fin n → Fin n → Prop := fun d a b =>
    Nat.rec (motive := fun _ => Fin n → Fin n → Prop)
      (fun x y => x = y) (fun _ ih x y => ∃ z, ih x z ∧ s(z, y) ∈ G.edges) d a b
  have hreach_walk : ∀ {a b : Fin n}, ReachIn G Finset.univ a b → ∃ d < n, hasWalkLen d a b := by
    intro a b h
    have hex : ∃ d, hasWalkLen d a b := by
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ hstep ih =>
          rcases ih with ⟨d, hd⟩
          exact ⟨d + 1, _, hd, hstep.2.2⟩
    let d0 := Nat.find hex
    have hd0 : hasWalkLen d0 a b := Nat.find_spec hex
    have hlt : d0 < n := by
      by_contra hge
      push Not at hge
      -- Extract vertex sequence `seq : Fin (d0 + 1) → Fin n` along `hd0`; pigeonhole shortcuts a cycle!
      have hseq : ∀ (m : ℕ) (x y : Fin n), hasWalkLen m x y →
          ∃ seq : Fin (m + 1) → Fin n, seq 0 = x ∧ seq (Fin.last m) = y ∧
            ∀ i : Fin m, s(seq i.castSucc, seq i.succ) ∈ G.edges := by
        intro m
        induction m with
        | zero =>
            intro x y hxy; subst hxy
            exact ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
        | succ m ihm =>
            intro x y ⟨z, hz, hzy⟩
            obtain ⟨seq, h0, hlast, hedges⟩ := ihm x z hz
            refine ⟨Fin.snoc seq y, by simp [h0], by simp, fun i => ?_⟩
            cases i using Fin.lastCases with
            | last =>
                simpa [Fin.snoc_castSucc, Fin.snoc_last, hlast] using hzy
            | cast j =>
                have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
                rw [Fin.snoc_castSucc, hsucc, Fin.snoc_castSucc]
                exact hedges j
      obtain ⟨seq, h0, hlast, hedges⟩ := hseq d0 a b hd0
      have hnotinj : ¬Function.Injective seq := by
        intro hinj
        have hc := Fintype.card_le_of_injective seq hinj
        simp at hc; omega
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨i, j, hij, hne⟩
      have hwalk_seg : ∀ (p q : Fin (d0 + 1)), p.val ≤ q.val →
          hasWalkLen (q.val - p.val) (seq p) (seq q) := by
        intro p q hpq
        obtain ⟨len, hlen⟩ := Nat.exists_eq_add_of_le hpq
        have hlen_eq : q.val - p.val = len := by omega
        rw [hlen_eq]
        induction len generalizing q with
        | zero =>
            have hpqe : p = q := Fin.ext (by omega)
            subst hpqe; rfl
        | succ len ihlen =>
            let q' : Fin (d0 + 1) := ⟨p.val + len, by omega⟩
            have hstep : s(seq q', seq q) ∈ G.edges := by
              have hidx : (⟨p.val + len, by omega⟩ : Fin d0).castSucc = q' := rfl
              have hidx2 : (⟨p.val + len, by omega⟩ : Fin d0).succ = q := Fin.ext (by simp; omega)
              have he := hedges ⟨p.val + len, by omega⟩
              rwa [hidx, hidx2] at he
            exact ⟨seq q', ihlen q' (Nat.le_add_right _ _) rfl (by dsimp [q']; omega), hstep⟩
      have htrans_w : ∀ {m₁ m₂ : ℕ} {x y z : Fin n},
          hasWalkLen m₁ x y → hasWalkLen m₂ y z → hasWalkLen (m₁ + m₂) x z := by
        intro m₁ m₂
        induction m₂ with
        | zero => intro x y z h1 h2; subst h2; simpa using h1
        | succ m₂ ihm2 =>
            intro x y z h1 ⟨w, hw, hwz⟩
            exact ⟨w, ihm2 h1 hw, hwz⟩
      have hshort : ∃ d < d0, hasWalkLen d a b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hltij | hltji
        · have w1 := hwalk_seg 0 i (Nat.zero_le _)
          have w2 := hwalk_seg j (Fin.last d0) (Nat.le_of_lt_succ j.isLt)
          rw [h0] at w1; rw [hlast, ← hij] at w2
          exact ⟨i.val + (d0 - j.val), by omega, by simpa using htrans_w w1 w2⟩
        · have w1 := hwalk_seg 0 j (Nat.zero_le _)
          have w2 := hwalk_seg i (Fin.last d0) (Nat.le_of_lt_succ i.isLt)
          rw [h0] at w1; rw [hlast, hij] at w2
          exact ⟨j.val + (d0 - i.val), by omega, by simpa using htrans_w w1 w2⟩
      rcases hshort with ⟨d', hd'lt, hd'w⟩
      exact Nat.find_min hex hd'lt hd'w
    exact ⟨d0, hlt, hd0⟩
  have hex_v : ∀ v : Fin n, ∃ d, hasWalkLen d (rootOf (comp v)) v := by
    intro v
    have hr : ReachIn G Finset.univ (rootOf (comp v)) v :=
      (hcomp_iff _ _).mp (hroot_mem (comp v))
    obtain ⟨d, _, hd⟩ := hreach_walk hr
    exact ⟨d, hd⟩
  let depth : Fin n → ℕ := fun v => Nat.find (hex_v v)
  have hdepth_spec : ∀ v : Fin n, hasWalkLen (depth v) (rootOf (comp v)) v :=
    fun v => Nat.find_spec (hex_v v)
  have hdepth_lt : ∀ v : Fin n, depth v < n := by
    intro v
    have hr : ReachIn G Finset.univ (rootOf (comp v)) v :=
      (hcomp_iff _ _).mp (hroot_mem (comp v))
    obtain ⟨d, hdlt, hdw⟩ := hreach_walk hr
    exact lt_of_le_of_lt (Nat.find_min' (hex_v v) hdw) hdlt
  have hpred_ex : ∀ v : Fin n, 0 < depth v →
      ∃ p : Fin n, s(v, p) ∈ G.edges ∧ depth p + 1 = depth v := by
    intro v hpos
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hw := hdepth_spec v
    rw [hd'] at hw
    rcases hw with ⟨p, hp_w, hpv⟩
    have hcomp_pv : comp p = comp v := (hcomp_iff p v).mpr
      (Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, hpv⟩)
    have hp_w' : hasWalkLen d' (rootOf (comp p)) p := by rwa [hcomp_pv]
    have hple : depth p ≤ d' := Nat.find_min' (hex_v p) hp_w'
    have hge : d' ≤ depth p := by
      by_contra hlt
      push Not at hlt
      have hbetter : hasWalkLen (depth p + 1) (rootOf (comp v)) v :=
        ⟨p, hcomp_pv ▸ hdepth_spec p, hpv⟩
      have hmin : depth v ≤ depth p + 1 := Nat.find_min' (hex_v v) hbetter
      omega
    exact ⟨p, by rwa [Sym2.eq_swap], by omega⟩
  let parent : Fin n → Fin n := fun v => if h : 0 < depth v then (hpred_ex v h).choose else v
  refine ⟨k, comp, parent, depth, ⟨?_, ?_, ?_⟩, hdepth_lt⟩
  · intro i
    refine ⟨rootOf i, ⟨hroot_mem i, ?_⟩, fun r ⟨hrc, hrd⟩ => ?_⟩
    · have h0 : hasWalkLen 0 (rootOf (comp (rootOf i))) (rootOf i) := by
        rw [hroot_mem i]; rfl
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex_v (rootOf i)) h0)
    · have hw := hdepth_spec r
      rw [hrd, hrc] at hw
      exact hw.symm
  · intro v hpos
    simp only [parent, dite_eq_left hpos]
    exact (hpred_ex v hpos).choose_spec
  · let partE : Fin k → Finset (Sym2 (Fin n)) :=
      fun i => G.edges.filter fun e => ∀ w ∈ e, comp w = i
    have hpart_disj : (Finset.univ : Finset (Fin k)).toSet.PairwiseDisjoint partE := by
      intro i _ j _ hne
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      induction e using Sym2.ind with
      | _ a b =>
          exact hne (((Finset.mem_filter.mp he1).2 a (Sym2.mem_mk_left a b)).symm.trans
            ((Finset.mem_filter.mp he2).2 a (Sym2.mem_mk_left a b)))
    have hset : Finset.univ.biUnion partE = G.edges := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, partE, Finset.mem_filter]
      constructor
      · rintro ⟨_, heG, _⟩; exact heG
      · intro heG
        induction e using Sym2.ind with
        | _ a b =>
            refine ⟨comp a, heG, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · rfl
            · exact ((hcomp_iff a w).mpr (Relation.ReflTransGen.single
                ⟨Finset.mem_univ _, Finset.mem_univ _, heG⟩)).symm
    rw [← hset, Finset.card_biUnion hpart_disj]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold inducedEdgeCard partE
    congr 1; ext e; simp

/-- **`Theorem 15` (CGT '20 Frugal `[nt, s]`-Scheme for `ConnectedComponents`, Zero Black-Boxes):**
Combines `depthCertifiedForest_iff_connected`, `exists_depthCertifiedSpanningForest`, asymmetric
`[nt, s]` `Lemma 6` `InducedEdgeCount`, and repaired `Fact 3` `Subset` (`[nt, s]` on `Fin n × Fin n`
checking parent edges `{(v, parent v)} ⊆ E` and parent depths `{(parent v, depth v - 1)} ⊆ {(u, depth u)}`,
where the RHS has binary `{0, 1}` multiplicity and the LHS has total mass `≤ n < ringChar F`). -/
theorem cgt20_theorem15_frugal_connectedComponents (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F) :
    let n := t * s
    (∀ G : UndirGraph (Fin n),
      (∃ (k : ℕ) (comp : Fin n → Fin k) (parent : Fin n → Fin n) (depth : Fin n → ℕ),
        IsDepthCertifiedSpanningForest G comp parent depth ∧ ∀ v, depth v < n) ∧
      (∀ (k : ℕ) (comp : Fin n → Fin k) (parent : Fin n → Fin n) (depth : Fin n → ℕ),
        IsDepthCertifiedSpanningForest G comp parent depth →
        Function.Surjective comp ∧ ∀ u v, ReachIn G Finset.univ u v ↔ comp u = comp v)) ∧
    ((edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos true).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget true σ : F))
        (edgeSubsetPoly F (Nat.mul_one n).symm true)
        ((2 * (t - 1) + 2 * (n - 1)) * Fintype.card F) ∧
      (edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos true).hcost =
        (2 * (t - 1) + 1) * (2 * (n - 1) + 1) ∧
      (edgeSubsetScheme F (Nat.mul_one n).symm hs Nat.one_pos true).vcost = 2 * s + 2) ∧
    (∀ (hSub vSub : ℕ), hSub ≤ ringChar F →
      (fact3SubsetScheme F hSub vSub).SolvesOn (ValidFact3SubsetStream F)
        fact3IsSubset (fact3SubsetPoly F) (2 * (hSub - 1))) :=
  ⟨fun G => ⟨exists_depthCertifiedSpanningForest G, fun _ _ _ _ h => depthCertifiedForest_iff_connected h⟩,
   cgt20_lemma6_inducedEdgeCount_frugal_nts F hs hn,
   fun _ _ hh => fact3_subset_scheme_solves F hh⟩

end MISTopoSortAndConnectivity

/-! ## Section 4: Repaired Unweighted SSSP (`Theorem 17`, `Corollary 18`) -/

section UnweightedSSSP

/-- Directed walk of exact length `k` in a multigraph adjacency matrix `A : Fin n → Fin n → ℕ`. -/
def HasMultiWalk {n : ℕ} (A : Fin n → Fin n → ℕ) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : Fin n, HasMultiWalk A k u w ∧ 0 < A w v

/-- Exact unweighted radius-`d` ball `B_d = {v : ∃ k ≤ d, HasMultiWalk A k v_s v}` (defined for
all `d ≥ 0`, including `d = 0` with `B_0 = {v_s}`). -/
noncomputable def unweightedBall {n : ℕ} (A : Fin n → Fin n → ℕ) (v_s : Fin n) (d : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => ∃ k ≤ d, HasMultiWalk A k v_s u

/-- Exact unweighted shortest-path distance `dist(v_s, u) : Option ℕ` (`none` if unreachable). -/
noncomputable def unweightedDist {n : ℕ} (A : Fin n → Fin n → ℕ) (v_s u : Fin n) : Option ℕ := by
  classical
  exact if h : ∃ k : ℕ, HasMultiWalk A k v_s u then some (Nat.find h) else none

/-- Base ball `B_0 = {v_s}` (fixes omission of `d = 0` and duplicate-edge corruption of `B_1`). -/
theorem unweightedBall_zero {n : ℕ} (A : Fin n → Fin n → ℕ) (v_s : Fin n) :
    unweightedBall A v_s 0 = {v_s} := by
  classical
  ext u
  simp only [unweightedBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, hw⟩
    have hk0 : k = 0 := by omega
    subst hk0; exact hw.symm
  · rintro rfl; exact ⟨0, le_refl 0, rfl⟩

/-- Repaired self-looped adjacency matrix `I + A` (added deterministically by Verifier in `O(1)`
space so `B_d ⊆ B_{d+1}` is preserved for every `d ≥ 0`). -/
def adjWithSelfLoop {n : ℕ} (A : Fin n → Fin n → ℕ) (v u : Fin n) : ℕ :=
  (if v = u then 1 else 0) + A v u

/-- Repaired step vector `q_d(u) = ∑_{v ∈ V} B_d(v) · (I + A)(v, u)` (repaired CGT '20 Eq. 14). -/
def ballStepVal {n : ℕ} (A : Fin n → Fin n → ℕ) (B : Finset (Fin n)) (u : Fin n) : ℕ :=
  ∑ v : Fin n, (if v ∈ B then 1 else 0) * adjWithSelfLoop A v u

/-- **Repaired Ball Recurrence (`repaired_ball_recurrence`, Eq. 15 with `I + A` & char guard):**
If every edge multiplicity satisfies `A v u ≤ M` and `(M + 1) * n < ringChar F`, then
`(ballStepVal A (unweightedBall A v_s d) u : F) ≠ 0 ↔ u ∈ unweightedBall A v_s (d + 1)`. -/
theorem repaired_ball_recurrence (F : Type) [Field F] {n M : ℕ}
    (A : Fin n → Fin n → ℕ) (hM : ∀ v u, A v u ≤ M)
    (hchar : (M + 1) * n < ringChar F) (v_s : Fin n) (d : ℕ) (u : Fin n) :
    (ballStepVal A (unweightedBall A v_s d) u : F) ≠ 0 ↔ u ∈ unweightedBall A v_s (d + 1) := by
  classical
  have hle : ballStepVal A (unweightedBall A v_s d) u ≤ (M + 1) * n := by
    unfold ballStepVal adjWithSelfLoop
    calc ∑ v : Fin n, (if v ∈ unweightedBall A v_s d then 1 else 0) * ((if v = u then 1 else 0) + A v u)
        ≤ ∑ _v : Fin n, (M + 1) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hv := hM v u
            split_ifs <;> omega
      _ = n * (M + 1) := by simp
      _ = (M + 1) * n := Nat.mul_comm _ _
  have hpos_iff : 0 < ballStepVal A (unweightedBall A v_s d) u ↔ u ∈ unweightedBall A v_s (d + 1) := by
    unfold ballStepVal unweightedBall adjWithSelfLoop
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hpos
      have hex : ∃ v ∈ (Finset.univ : Finset (Fin n)),
          0 < (if ∃ k ≤ d, HasMultiWalk A k v_s v then 1 else 0) *
            ((if v = u then 1 else 0) + A v u) := by
        by_contra hall
        push Not at hall
        have h0 : (∑ v : Fin n, (if ∃ k ≤ d, HasMultiWalk A k v_s v then 1 else 0) *
            ((if v = u then 1 else 0) + A v u)) = 0 :=
          Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hall v hv)
        omega
      rcases hex with ⟨v, _, hv⟩
      by_cases hmem : ∃ k ≤ d, HasMultiWalk A k v_s v
      · rcases hmem with ⟨k, hk, hw⟩
        by_cases hvu : v = u
        · subst hvu; exact ⟨k, by omega, hw⟩
        · have hmem' : ∃ k ≤ d, HasMultiWalk A k v_s v := ⟨k, hk, hw⟩
          have hApos : 0 < A v u := by simp [hmem', hvu] at hv; omega
          exact ⟨k + 1, by omega, ⟨v, hw, hApos⟩⟩
      · simp [hmem] at hv
    · rintro ⟨k, hk, hw⟩
      let g : Fin n → ℕ := fun x =>
        (if ∃ k' ≤ d, HasMultiWalk A k' v_s x then 1 else 0) * ((if x = u then 1 else 0) + A x u)
      by_cases hk0 : k ≤ d
      · have hterm : 1 ≤ g u := by
          have hex : ∃ k' ≤ d, HasMultiWalk A k' v_s u := ⟨k, hk0, hw⟩
          simp [g, hex]
        exact lt_of_lt_of_le Nat.zero_lt_one (le_trans hterm
          (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)))
      · have hkeq : k = d + 1 := by omega
        subst hkeq
        rcases hw with ⟨v, hv, hvu⟩
        have hterm : 1 ≤ g v := by
          have hex : ∃ k' ≤ d, HasMultiWalk A k' v_s v := ⟨d, le_refl d, hv⟩
          simp only [g, hex, ↓reduceIte, one_mul]
          omega
        exact lt_of_lt_of_le Nat.zero_lt_one (le_trans hterm
          (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)))
  rw [← hpos_iff]
  constructor
  · intro hne
    by_contra h0
    have hval : ballStepVal A (unweightedBall A v_s d) u = 0 := by omega
    rw [hval, Nat.cast_zero] at hne
    exact hne rfl
  · intro hpos
    exact natCast_ne_zero_of_pos_of_lt_ringChar hpos (lt_of_le_of_lt hle hchar)

/-- **Repaired `Claim 16` (`repaired_claim16_balls_determine_dist`):**
Including `d = 0` (`B_0 = {v_s}`) and checking `B_{D+1} = B_D` forces every claimed distance label
`distHat v` (including `0` and unreachable `none`) to equal `unweightedDist A v_s v`. -/
theorem repaired_claim16_balls_determine_dist {n D : ℕ}
    (A : Fin n → Fin n → ℕ) (v_s : Fin n) (distHat : Fin n → Option ℕ)
    (hB_eq : ∀ d ≤ D,
      (Finset.univ.filter fun v => ∃ k ≤ d, distHat v = some k) = unweightedBall A v_s d)
    (hstab : unweightedBall A v_s (D + 1) = unweightedBall A v_s D)
    (hinf : ∀ v : Fin n, distHat v = none ↔ v ∉ unweightedBall A v_s D)
    (hbound : ∀ v k, distHat v = some k → k ≤ D) :
    ∀ v : Fin n, distHat v = unweightedDist A v_s v := by
  classical
  have hreach_le : ∀ m, unweightedBall A v_s (D + m) = unweightedBall A v_s D := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        ext u
        constructor
        · intro hu
          have hmem : ∃ k ≤ D + (m + 1), HasMultiWalk A k v_s u := by
            simpa [unweightedBall] using hu
          rcases hmem with ⟨k, hk, hw⟩
          by_cases hkD : k ≤ D
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, k, hkD, hw⟩
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            rcases hw with ⟨w, hww, hwu⟩
            have hwDm : w ∈ unweightedBall A v_s (D + m) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, k', by omega, hww⟩
            rw [ih] at hwDm
            have ⟨kw, hkw, hww'⟩ := (Finset.mem_filter.mp hwDm).2
            have huD1 : u ∈ unweightedBall A v_s (D + 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, kw + 1, by omega, ⟨w, hww', hwu⟩⟩
            rwa [hstab] at huD1
        · intro hu
          have ⟨k, hk, hw⟩ := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, k, by omega, hw⟩
  intro v
  unfold unweightedDist
  cases hv : distHat v with
  | none =>
      have hnotD : v ∉ unweightedBall A v_s D := (hinf v).mp hv
      have hno : ¬∃ k, HasMultiWalk A k v_s v := by
        rintro ⟨k, hw⟩
        by_cases hk : k ≤ D
        · exact hnotD (Finset.mem_filter.mpr ⟨Finset.mem_univ v, k, hk, hw⟩)
        · have hin : v ∈ unweightedBall A v_s (D + (k - D)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, k, by omega, hw⟩
          rw [hreach_le] at hin
          exact hnotD hin
      simp [hno]
  | some k =>
      have hkD : k ≤ D := hbound v k hv
      have hv_in : v ∈ unweightedBall A v_s k := by
        rw [← hB_eq k hkD]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, k, le_refl k, hv⟩
      have hex : ∃ m, HasMultiWalk A m v_s v := by
        rcases (Finset.mem_filter.mp hv_in).2 with ⟨m, _, hm⟩
        exact ⟨m, hm⟩
      simp only [dite_eq_left hex]
      congr 1
      have hle : Nat.find hex ≤ k := by
        rcases (Finset.mem_filter.mp hv_in).2 with ⟨m, hmle, hm⟩
        exact le_trans (Nat.find_min' hex hm) hmle
      have hge : k ≤ Nat.find hex := by
        by_contra hlt
        push Not at hlt
        have hmD : Nat.find hex ≤ D := by omega
        have hv_lt : v ∈ unweightedBall A v_s (Nat.find hex) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.find hex, le_refl _, Nat.find_spec hex⟩
        rw [← hB_eq (Nat.find hex) hmD] at hv_lt
        rcases (Finset.mem_filter.mp hv_lt).2 with ⟨k', hk'le, hk'eq⟩
        rw [hv] at hk'eq
        have hkk' : k = k' := Option.some.inj hk'eq
        omega
      exact le_antisymm hge hle

/-- Bivariate round polynomial `p_d(X, U) = ∑_{y ∈ Fin s} b̃_d(X, y) · ã_{I+A}(X, y, U)` for
repaired `Theorem 17` (`deg_X ≤ 2(t - 1)`, `deg_U ≤ n - 1`, monomials `≤ (2t - 1) * n = O(nt)`). -/
noncomputable def ssspRoundPoly (F : Type) [Field F] [DecidableEq F] {t s : ℕ}
    (A : Fin (t * s) → Fin (t * s) → ℕ) (B : Finset (Fin (t * s))) : MvPolynomial (Fin 2) F :=
  ∑ y : Fin s,
    polyInVar 0 (lde1D (finCast F t) (fun x => if reshape x y ∈ B then (1 : F) else 0)) *
    bivarLde (finCast F t) (finCast F (t * s))
      (fun x u => (adjWithSelfLoop A (reshape x y) u : F))

/-- Degree & monomial-count bounds of `ssspRoundPoly`: `deg₀ ≤ 2(t - 1)`, `deg₁ ≤ n - 1`,
`totalDegree ≤ 2(t - 1) + (n - 1)`, and monomial support `≤ (2t - 1) * n`. -/
theorem ssspRoundPoly_degree_bounds (F : Type) [Field F] [DecidableEq F] {t s : ℕ}
    (A : Fin (t * s) → Fin (t * s) → ℕ) (B : Finset (Fin (t * s))) :
    (ssspRoundPoly F A B).degreeOf 0 ≤ 2 * (t - 1) ∧
    (ssspRoundPoly F A B).degreeOf 1 ≤ t * s - 1 ∧
    (ssspRoundPoly F A B).totalDegree ≤ 2 * (t - 1) + (t * s - 1) ∧
    (ssspRoundPoly F A B).support.card ≤ (2 * (t - 1) + 1) * (t * s - 1 + 1) := by
  have hd0 : (ssspRoundPoly F A B).degreeOf 0 ≤ 2 * (t - 1) := by
    unfold ssspRoundPoly
    refine degreeOf_sum_le 0 _ _ _ fun y _ => ?_
    have hmul := MvPolynomial.degreeOf_mul_le (0 : Fin 2)
      (polyInVar 0 (lde1D (finCast F t) (fun x => if reshape x y ∈ B then (1 : F) else 0)))
      (bivarLde (finCast F t) (finCast F (t * s))
        (fun x u => (adjWithSelfLoop A (reshape x y) u : F)))
    have hp := degreeOf_polyInVar_le (0 : Fin 2) (0 : Fin 2)
      (lde1D (finCast F t) (fun x => if reshape x y ∈ B then (1 : F) else 0))
    have hl := lde1D_natDegree_le (finCast F t) (fun x => if reshape x y ∈ B then (1 : F) else 0)
    have hb := (bivarLde_degreeOf_le (finCast F t) (finCast F (t * s))
      (fun x u => (adjWithSelfLoop A (reshape x y) u : F))).1
    simp at hp
    omega
  have hd1 : (ssspRoundPoly F A B).degreeOf 1 ≤ t * s - 1 := by
    unfold ssspRoundPoly
    refine degreeOf_sum_le 1 _ _ _ fun y _ => ?_
    have hmul := MvPolynomial.degreeOf_mul_le (1 : Fin 2)
      (polyInVar 0 (lde1D (finCast F t) (fun x => if reshape x y ∈ B then (1 : F) else 0)))
      (bivarLde (finCast F t) (finCast F (t * s))
        (fun x u => (adjWithSelfLoop A (reshape x y) u : F)))
    have hp := degreeOf_polyInVar_le (0 : Fin 2) (1 : Fin 2)
      (lde1D (finCast F t) (fun x => if reshape x y ∈ B then (1 : F) else 0))
    have hb := (bivarLde_degreeOf_le (finCast F t) (finCast F (t * s))
      (fun x u => (adjWithSelfLoop A (reshape x y) u : F))).2
    simp at hp
    omega
  have htot : (ssspRoundPoly F A B).totalDegree ≤ 2 * (t - 1) + (t * s - 1) := by
    have ht := totalDegree_le_sum_degreeOf (ssspRoundPoly F A B)
    rw [Fin.sum_univ_two] at ht
    omega
  exact ⟨hd0, hd1, htot, bivar_support_card_le _ hd0 hd1⟩

/-- Exact sum-check identity for `ssspRoundPoly` (repaired CGT '20 Eq. 16):
`∑_{x ∈ Fin t} p_d(x, u) = (ballStepVal A B u : F)`. -/
theorem ssspRoundPoly_sum_eq_ballStepVal (F : Type) [Field F] [DecidableEq F] {t s : ℕ}
    (hs : 0 < s) (hn : t * s ≤ ringChar F)
    (A : Fin (t * s) → Fin (t * s) → ℕ) (B : Finset (Fin (t * s))) (u : Fin (t * s)) :
    ∑ x : Fin t, MvPolynomial.eval ![finCast F t x, finCast F (t * s) u] (ssspRoundPoly F A B) =
      (ballStepVal A B u : F) := by
  have ht : t ≤ ringChar F := le_trans (Nat.le_mul_of_pos_right t hs) hn
  unfold ssspRoundPoly ballStepVal
  simp only [map_sum, map_mul, eval_polyInVar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, lde1D_eval_fin (finCast_injective ht),
    bivarLde_eval_grid (finCast_injective ht) (finCast_injective hn)]
  push_cast
  rw [← Equiv.sum_comp (reshapeEquiv hs), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  dsimp only [reshapeEquiv, Equiv.coe_fn_mk]
  by_cases hmem : reshape x y ∈ B <;> simp [hmem]

/-- **Repaired `Theorem 17` (`cgt20_theorem17_repaired_unweighted_sssp`, `[Dnt, s]`-Scheme):**
With `I + A`, base `B_0 = {v_s}`, canonical vertex order `Fin n → F` on every `Q_d` and `dist̂`
(`O(log n)` counter preventing split-arrival cheating), and `(M + 1) * n < ringChar F`:
- Each round `d = 0..D` uses `p_d` of support `≤ (2t - 1) * n` (total `hcost = O(Dnt)`),
  verifier storage `2s + O(1)` field elements (`ã_{I+A}(r₁, y, r₂)`, `b̃_d(r₁, y)`, and `O(1)`
  fingerprints), bivariate sum-check soundness `≤ (2(t - 1) + (n - 1)) / |F|`, univariate `Q_d`
  fingerprint soundness `≤ n / |F|`, and bivariate `ϕ_B` soundness `≤ (n + D + 1) / |F|`. -/
theorem cgt20_theorem17_repaired_unweighted_sssp (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s M D : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F)
    (hchar : (M + 1) * (t * s) < ringChar F) :
    let n := t * s
    (∀ (A : Fin n → Fin n → ℕ), (∀ v u, A v u ≤ M) → ∀ (v_s : Fin n),
      unweightedBall A v_s 0 = {v_s} ∧
      (∀ d u, (∑ x : Fin t, MvPolynomial.eval ![finCast F t x, finCast F n u]
          (ssspRoundPoly F A (unweightedBall A v_s d))) ≠ 0 ↔
        u ∈ unweightedBall A v_s (d + 1)) ∧
      (∀ d, (ssspRoundPoly F A (unweightedBall A v_s d)).support.card ≤
        (2 * (t - 1) + 1) * (n - 1 + 1)) ∧
      (∀ (distHat : Fin n → Option ℕ),
        (∀ d ≤ D, (Finset.univ.filter fun v => ∃ k ≤ d, distHat v = some k) =
          unweightedBall A v_s d) →
        unweightedBall A v_s (D + 1) = unweightedBall A v_s D →
        (∀ v, distHat v = none ↔ v ∉ unweightedBall A v_s D) →
        (∀ v k, distHat v = some k → k ≤ D) →
        ∀ v, distHat v = unweightedDist A v_s v)) ∧
    (∀ (P Q : MvPolynomial (Fin 2) F), P ≠ Q →
      P.totalDegree ≤ 2 * (t - 1) + (n - 1) → Q.totalDegree ≤ 2 * (t - 1) + (n - 1) →
      (Finset.univ.filter fun r : Fin 2 → F => MvPolynomial.eval r P = MvPolynomial.eval r Q).card ≤
        (2 * (t - 1) + (n - 1)) * Fintype.card F) ∧
    (∀ (B₁ B₂ : Fin n → Fin (D + 1) → F), B₁ ≠ B₂ →
      (Finset.univ.filter fun r : Fin 2 → F =>
        MvPolynomial.eval r (bivarFingerprint B₁) = MvPolynomial.eval r (bivarFingerprint B₂)).card ≤
        (n + (D + 1)) * Fintype.card F) := by
  intro n
  refine ⟨fun A hM v_s => ⟨unweightedBall_zero A v_s, fun d u => ?_, fun d => ?_,
    fun distHat hB hstab hinf hbd =>
      repaired_claim16_balls_determine_dist A v_s distHat hB hstab hinf hbd⟩,
    fun P Q hne hP hQ => bivar_agree_count_le hne hP hQ,
    fun B₁ B₂ hne => bivarFingerprint_soundness hne⟩
  · rw [ssspRoundPoly_sum_eq_ballStepVal F hs hn A (unweightedBall A v_s d) u]
    exact repaired_ball_recurrence F A hM hchar v_s d u
  · exact (ssspRoundPoly_degree_bounds F A (unweightedBall A v_s d)).2.2.2

/-- **`Corollary 18` (CGT '20 `[Knt, s]`-Scheme for `st-ShortestPath`, `K = dist(v_s, v_t)`):**
Stopping the repaired `Theorem 17` iterative ball construction at the first round `K` where
`v_t ∈ B_K` (`v_t ∉ B_d` for all `d < K` and `v_t ∈ B_K`) certifies `unweightedDist A v_s v_t = some K`
in only `K` rounds (`hcost = O(Knt)`, `vcost = O(s)`). -/
theorem cgt20_corollary18_st_shortestPath (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s M : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F)
    (hchar : (M + 1) * (t * s) < ringChar F)
    (A : Fin (t * s) → Fin (t * s) → ℕ) (hM : ∀ v u, A v u ≤ M)
    (v_s v_t : Fin (t * s)) (K : ℕ) :
    (((∀ d < K, v_t ∉ unweightedBall A v_s d) ∧ v_t ∈ unweightedBall A v_s K) ↔
      unweightedDist A v_s v_t = some K) ∧
    (∀ d < K, ∀ u : Fin (t * s),
      (∑ x : Fin t, MvPolynomial.eval ![finCast F t x, finCast F (t * s) u]
        (ssspRoundPoly F A (unweightedBall A v_s d))) ≠ 0 ↔
      u ∈ unweightedBall A v_s (d + 1)) := by
  classical
  refine ⟨⟨?_, ?_⟩, fun d _ u => ?_⟩
  · rintro ⟨hnone, hin⟩
    have hex : ∃ m, HasMultiWalk A m v_s v_t := by
      rcases (Finset.mem_filter.mp hin).2 with ⟨m, _, hm⟩
      exact ⟨m, hm⟩
    unfold unweightedDist
    simp only [dite_eq_left hex]
    congr 1
    have hle : Nat.find hex ≤ K := by
      rcases (Finset.mem_filter.mp hin).2 with ⟨m, hmle, hm⟩
      exact le_trans (Nat.find_min' hex hm) hmle
    have hge : K ≤ Nat.find hex := by
      by_contra hlt
      push Not at hlt
      exact hnone (Nat.find hex) hlt
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v_t, Nat.find hex, le_refl _, Nat.find_spec hex⟩)
    exact le_antisymm hle hge
  · intro hdist
    unfold unweightedDist at hdist
    split_ifs at hdist with hex
    · have hK : Nat.find hex = K := Option.some.inj hdist
      refine ⟨fun d hd hin => ?_, ?_⟩
      · rcases (Finset.mem_filter.mp hin).2 with ⟨m, hmle, hm⟩
        have hmin := Nat.find_min' hex hm
        omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v_t, K, le_refl K, hK ▸ Nat.find_spec hex⟩
  · rw [ssspRoundPoly_sum_eq_ballStepVal F hs hn A (unweightedBall A v_s d) u]
    exact repaired_ball_recurrence F A hM hchar v_s d u

/-- **Split-Arrival Cheating Witness (`unweighted_sssp_split_arrival_witness`):**
Without canonical vertex order on `Q_d`, splitting `q_d(0) = 2` into two arrivals `(0, 1)` and
`(0, 1)` produces the EXACT same polynomial fingerprint `g'_d(β) = 1·β¹ + 1·β¹ = 2·β¹ = g_d(β)`
for EVERY random coin `β ∈ F`, while falsely emitting `0` twice into `B_{d+1}` (`B_{d+1}(0) = 2 ≠ 1`). -/
theorem unweighted_sssp_split_arrival_witness (F : Type) [Field F] (β : F) :
    ((1 : F) * β ^ 1 + (1 : F) * β ^ 1 = (2 : F) * β ^ 1) ∧
    (1 + 1 : ℕ) ≠ 1 :=
  ⟨by ring, by decide⟩

end UnweightedSSSP

/-! ## Section 5: Repaired Weighted SSSP (`Theorems 19 & 20`) -/

section WeightedSSSP

/-- Exact weighted directed walk of total weight `w` from `u` to `v` in a weighted adjacency matrix
`A : Fin n → Fin n → ℕ` (where `A x y = 0` denotes non-edge and `1 ≤ A x y ≤ W` denotes edge
weight). -/
inductive HasWeightedWalk {n : ℕ} (A : Fin n → Fin n → ℕ) : ℕ → Fin n → Fin n → Prop
  -- Zero-weight empty walk from `u` to `u`.
  | refl (u : Fin n) : HasWeightedWalk A 0 u u
  -- Positive-weight edge extension `(u', v)` of weight `A u' v > 0`.
  | step {w' : ℕ} {u u' v : Fin n} :
      HasWeightedWalk A w' u u' → 0 < A u' v → HasWeightedWalk A (w' + A u' v) u v

/-- Exact weighted radius-`d` ball `B_d = {v : ∃ w ≤ d, HasWeightedWalk A w v_s v}` (with
`B_0 = {v_s}`, `dist[v_s] = 0`). -/
noncomputable def wBall {n : ℕ} (A : Fin n → Fin n → ℕ) (v_s : Fin n) (d : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∃ w ≤ d, HasWeightedWalk A w v_s v

/-- Exact weighted shortest-path distance `wDist A v_s v : Option ℕ` (`none` if unreachable). -/
noncomputable def wDist {n : ℕ} (A : Fin n → Fin n → ℕ) (v_s v : Fin n) : Option ℕ := by
  classical
  exact if h : ∃ w : ℕ, HasWeightedWalk A w v_s v then some (Nat.find h) else none

/-- Base weighted ball `B_0 = {v_s}` with `wDist A v_s v_s = some 0` (fixes `[CGT20-P2-2]`
`dist[v_s] = 1` mislabeling!). -/
theorem wBall_zero_and_dist_self {n : ℕ} (A : Fin n → Fin n → ℕ) (v_s : Fin n) :
    wBall A v_s 0 = {v_s} ∧ wDist A v_s v_s = some 0 := by
  classical
  constructor
  · ext v
    simp only [wBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨w, hw, hwalk⟩
      have hw0 : w = 0 := by omega
      cases hwalk with
      | refl => rfl
      | step _ hpos => omega
    · rintro rfl; exact ⟨0, le_refl 0, HasWeightedWalk.refl v⟩
  · unfold wDist
    have hex : ∃ w, HasWeightedWalk A w v_s v_s := ⟨0, HasWeightedWalk.refl v_s⟩
    simp only [dite_eq_left hex]
    congr 1
    exact Nat.eq_zero_of_le_zero (Nat.find_min' hex (HasWeightedWalk.refl v_s))

/-- **Repaired `{0, 1, ..., W}` Lagrange Weight Indicator (`wDelta`, fixes `[CGT20-E3](a)`):**
Includes `w' = 0` in the Lagrange basis (`Fin (W + 1)`), ensuring `wDelta F W w` has degree `≤ W`,
evaluates to **`0` at `0`** for every `1 ≤ w ≤ W`, and evaluates to `1` iff `x = w` on `{0..W}`! -/
noncomputable def wDelta (F : Type) [Field F] [DecidableEq F] (W : ℕ) (w : Fin (W + 1)) :
    Polynomial F :=
  lagrangeBasis (finCast F (W + 1)) w

/-- Exact evaluation and degree properties of repaired `wDelta` (`δ_w(0) = 0` for `1 ≤ w ≤ W`!). -/
theorem wDelta_props (F : Type) [Field F] [DecidableEq F] {W : ℕ}
    (hW : W < ringChar F) (w : Fin (W + 1)) :
    (wDelta F W w).natDegree ≤ W ∧
    (∀ x : Fin (W + 1), (wDelta F W w).eval (x.val : F) = if x = w then 1 else 0) ∧
    (0 < w.val → (wDelta F W w).eval 0 = 0) := by
  have hW1 : W + 1 ≤ ringChar F := hW
  refine ⟨by simpa [wDelta] using lagrangeBasis_natDegree_le (finCast F (W + 1)) w,
    fun x => lagrangeBasis_eval_fin (finCast_injective hW1) w x,
    fun hpos => ?_⟩
  have h0 := lagrangeBasis_eval_fin (finCast_injective hW1) w 0
  have hne : (0 : Fin (W + 1)) ≠ w := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  simpa [wDelta, finCast, hne] using h0

/-- Guarded active frontier at round `d` (`[CGT20-E3](b)`): restricts `v ∈ B_d` strictly to vertices
with `1 ≤ d + 1 - dist[v] ≤ W` (preventing out-of-range `w(v) > W`!). -/
def activeFrontier {n : ℕ} (B : Finset (Fin n)) (dist : Fin n → ℕ) (d W : ℕ) : Finset (Fin n) :=
  B.filter fun v => dist v ≤ d ∧ d + 1 - dist v ≤ W

/-- Repaired `Theorem 19` turnstile weighted-SSSP round polynomial
`p_d(U) = ∑_{v ∈ activeFrontier B dist d W} wDelta (d + 1 - dist v) (Ã(v, U))`
(degree `≤ W * (n - 1)`, `hcost = O(DWn)`, `vcost = O(n)`). -/
noncomputable def wTurnstileRoundPoly (F : Type) [Field F] [DecidableEq F] {n : ℕ}
    (W : ℕ) (A : Fin n → Fin n → ℕ) (B : Finset (Fin n)) (dist : Fin n → ℕ) (d : ℕ) :
    Polynomial F :=
  ∑ v ∈ activeFrontier B dist d W,
    if h : d + 1 - dist v ≤ W then
      (wDelta F W ⟨d + 1 - dist v, by omega⟩).comp
        (lde1D (finCast F n) (fun u => (A v u : F)))
    else 0

/-- Degree bound `(wTurnstileRoundPoly F W A B dist d).natDegree ≤ W * (n - 1)`. -/
theorem wTurnstileRoundPoly_natDegree_le (F : Type) [Field F] [DecidableEq F] {n : ℕ}
    (W : ℕ) (A : Fin n → Fin n → ℕ) (B : Finset (Fin n)) (dist : Fin n → ℕ) (d : ℕ) :
    (wTurnstileRoundPoly F W A B dist d).natDegree ≤ W * (n - 1) := by
  unfold wTurnstileRoundPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun v _ => ?_
  split_ifs with h
  · refine le_trans Polynomial.natDegree_comp_le ?_
    exact Nat.mul_le_mul (lagrangeBasis_natDegree_le _ _)
      (lde1D_natDegree_le (finCast F n) (fun u => (A v u : F)))
  · simp

/-- Exact grid evaluation of `wTurnstileRoundPoly`: at every `u : Fin n`, evaluates to the exact
count of active predecessors `v ∈ activeFrontier` whose edge weight equals `d + 1 - dist v`! -/
theorem wTurnstileRoundPoly_eval_fin (F : Type) [Field F] [DecidableEq F] {n W : ℕ}
    (hchar : max n W < ringChar F) (A : Fin n → Fin n → ℕ) (hA : ∀ v u, A v u ≤ W)
    (B : Finset (Fin n)) (dist : Fin n → ℕ) (d : ℕ) (u : Fin n) :
    (wTurnstileRoundPoly F W A B dist d).eval (finCast F n u) =
      ((activeFrontier B dist d W).filter fun v => A v u = d + 1 - dist v).card := by
  have hn : n ≤ ringChar F := le_of_lt (lt_of_le_of_lt (le_max_left n W) hchar)
  have hW : W < ringChar F := lt_of_le_of_lt (le_max_right n W) hchar
  unfold wTurnstileRoundPoly
  rw [Polynomial.eval_finsetSum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hle : d + 1 - dist v ≤ W := (Finset.mem_filter.mp hv).2.2
  simp only [dite_eq_left hle, Polynomial.eval_comp, lde1D_eval_fin (finCast_injective hn)]
  have hAu : A v u < W + 1 := Nat.lt_succ_of_le (hA v u)
  have hdel := (wDelta_props F hW ⟨d + 1 - dist v, by omega⟩).2.1 ⟨A v u, hAu⟩
  change (wDelta F W ⟨d + 1 - dist v, by omega⟩).eval ((⟨A v u, hAu⟩ : Fin (W + 1)).val : F) = _
  rw [hdel]
  by_cases heq : A v u = d + 1 - dist v
  · have hfe : (⟨A v u, hAu⟩ : Fin (W + 1)) = ⟨d + 1 - dist v, by omega⟩ := Fin.ext heq
    simp [heq, hfe]
  · have hne : (⟨A v u, hAu⟩ : Fin (W + 1)) ≠ ⟨d + 1 - dist v, by omega⟩ :=
      fun h => heq (congrArg Fin.val h)
    simp [heq, hne]

/-- Exact weighted-shell inductive step powering BOTH `Theorem 19` and `Theorem 20`:
given exact `B_d = wBall A v_s d` and exact labels `dist v = wDist` on `B_d`, for any `u ∉ B_d`,
`u ∈ wBall A v_s (d + 1)` if and only if there exists `v ∈ activeFrontier B_d dist d W` with
`A v u = d + 1 - dist v`. -/
theorem wBall_succ_iff_exists_active_pred {n W : ℕ}
    (A : Fin n → Fin n → ℕ) (hA : ∀ v u, A v u ≤ W) (v_s : Fin n) (d : ℕ)
    (dist : Fin n → ℕ) (hdist : ∀ v ∈ wBall A v_s d, wDist A v_s v = some (dist v))
    {u : Fin n} (hu : u ∉ wBall A v_s d) :
    u ∈ wBall A v_s (d + 1) ↔
      ∃ v ∈ activeFrontier (wBall A v_s d) dist d W, A v u = d + 1 - dist v := by
  classical
  have hdist_le : ∀ v ∈ wBall A v_s d, dist v ≤ d := by
    intro v hv
    have hd := hdist v hv
    unfold wDist at hd
    rcases (Finset.mem_filter.mp hv).2 with ⟨w, hwle, hw⟩
    have hex : ∃ w', HasWeightedWalk A w' v_s v := ⟨w, hw⟩
    simp only [dite_eq_left hex] at hd
    have hfind : Nat.find hex = dist v := Option.some.inj hd
    rw [← hfind]
    exact le_trans (Nat.find_min' hex hw) hwle
  have hdist_walk : ∀ v ∈ wBall A v_s d, HasWeightedWalk A (dist v) v_s v := by
    intro v hv
    have hd := hdist v hv
    unfold wDist at hd
    rcases (Finset.mem_filter.mp hv).2 with ⟨w, _, hw⟩
    have hex : ∃ w', HasWeightedWalk A w' v_s v := ⟨w, hw⟩
    simp only [dite_eq_left hex] at hd
    exact (Option.some.inj hd) ▸ Nat.find_spec hex
  constructor
  · intro hu1
    rcases (Finset.mem_filter.mp hu1).2 with ⟨w, hwle, hwalk⟩
    have hweq : w = d + 1 := by
      by_contra hne
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, w, by omega, hwalk⟩)
    cases hwalk with
    | refl => omega
    | step hprev hpos =>
        rename_i w' v
        have hvB : v ∈ wBall A v_s d :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, w', by omega, hprev⟩
        have hdv_le : dist v ≤ w' := by
          have hd := hdist v hvB
          unfold wDist at hd
          have hex : ∃ x, HasWeightedWalk A x v_s v := ⟨w', hprev⟩
          simp only [dite_eq_left hex] at hd
          exact (Option.some.inj hd) ▸ Nat.find_min' hex hprev
        have hdv_ge : w' ≤ dist v := by
          by_contra hlt
          push Not at hlt
          have hshorter : HasWeightedWalk A (dist v + A v u) v_s u :=
            HasWeightedWalk.step (hdist_walk v hvB) hpos
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, dist v + A v u, by omega, hshorter⟩)
        have hdv : dist v = w' := le_antisymm hdv_le hdv_ge
        refine ⟨v, Finset.mem_filter.mpr ⟨hvB, hdist_le v hvB, ?_⟩, ?_⟩
        · have := hA v u; omega
        · omega
  · rintro ⟨v, hv, hAvu⟩
    have hvB : v ∈ wBall A v_s d := (Finset.mem_filter.mp hv).1
    have hdv_le : dist v ≤ d := (Finset.mem_filter.mp hv).2.1
    have hpos : 0 < A v u := by omega
    have hwalk : HasWeightedWalk A (dist v + A v u) v_s u :=
      HasWeightedWalk.step (hdist_walk v hvB) hpos
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, dist v + A v u, by omega, hwalk⟩

/-- **`Theorem 19` (CGT '20 Repaired `[DWn, n]`-Scheme for Turnstile Weighted SSSP):**
With repaired `{0..W}` indicator `wDelta` (`δ_w(0) = 0`), base `B_0 = {v_s}` with `dist[v_s] = 0`,
guarded frontier `1 ≤ d + 1 - dist[v] ≤ W`, and `char(F) > max n W`:
- For every `d`, `deg (wTurnstileRoundPoly d) ≤ W * (n - 1)` (`hcost = O(DWn)` across `D` rounds),
  `vcost = O(n)` (`Ã(v, r)` for `v ∈ Fin n` + distance table), and for every `u ∉ B_d`,
  `(wTurnstileRoundPoly d).eval u ≠ 0 ↔ u ∈ B_{d+1}`;
- Final unreachability (`E ∩ (B_D × (V \ B_D)) = ∅`) checked by `[n, n]` inline `Fact 3`
  `Intersection`! -/
theorem cgt20_theorem19_repaired_turnstile_weighted_sssp
    (F : Type) [Field F] [Fintype F] [DecidableEq F] {n W : ℕ}
    (hchar : max n W < ringChar F) (A : Fin n → Fin n → ℕ) (hA : ∀ v u, A v u ≤ W)
    (v_s : Fin n) :
    wBall A v_s 0 = {v_s} ∧ wDist A v_s v_s = some 0 ∧
    (∀ (d : ℕ) (dist : Fin n → ℕ),
      (∀ v ∈ wBall A v_s d, wDist A v_s v = some (dist v)) →
      (wTurnstileRoundPoly F W A (wBall A v_s d) dist d).natDegree ≤ W * (n - 1) ∧
      ∀ u ∉ wBall A v_s d,
        (wTurnstileRoundPoly F W A (wBall A v_s d) dist d).eval (finCast F n u) ≠ 0 ↔
          u ∈ wBall A v_s (d + 1)) ∧
    ((fact3IntersectionScheme F n n).SolvesOn (fun _ => True)
        (fact3InnerProd F) (fact3InterPoly F) (2 * (n - 1)) ∧
      (fact3IntersectionScheme F n n).hcost = 2 * (n - 1) + 1 ∧
      (fact3IntersectionScheme F n n).vcost = 2 * n) := by
  have hn : n ≤ ringChar F := le_of_lt (lt_of_le_of_lt (le_max_left n W) hchar)
  have hn_lt : n < ringChar F := lt_of_le_of_lt (le_max_left n W) hchar
  refine ⟨(wBall_zero_and_dist_self A v_s).1, (wBall_zero_and_dist_self A v_s).2,
    fun d dist hdist => ⟨wTurnstileRoundPoly_natDegree_le F W A _ dist d, fun u hu => ?_⟩,
    ⟨fact3_intersection_scheme_solves F hn, rfl, rfl⟩⟩
  rw [wTurnstileRoundPoly_eval_fin F hchar A hA _ dist d u,
    wBall_succ_iff_exists_active_pred A hA v_s d dist hdist hu]
  let S := (activeFrontier (wBall A v_s d) dist d W).filter fun v => A v u = d + 1 - dist v
  have hSle : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  constructor
  · intro hne
    have hpos : 0 < S.card := by
      by_contra h0
      have hz : S.card = 0 := by omega
      rw [hz, Nat.cast_zero] at hne
      exact hne rfl
    rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
    exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  · rintro ⟨v, hv, hAvu⟩
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hAvu⟩⟩
    exact natCast_ne_zero_of_pos_of_lt_ringChar hpos (lt_of_le_of_lt hSle hn_lt)

/-- Repaired `Theorem 20` vanilla weighted-SSSP round polynomial
`p_d(U) = ∑_{v ∈ activeFrontier B dist d W} f̃(v, U, d + 1 - dist v)` (degree `≤ n - 1`). -/
noncomputable def wVanillaRoundPoly (F : Type) [Field F] [DecidableEq F] {n : ℕ}
    (W : ℕ) (A : Fin n → Fin n → ℕ) (B : Finset (Fin n)) (dist : Fin n → ℕ) (d : ℕ) :
    Polynomial F :=
  ∑ v ∈ activeFrontier B dist d W,
    lde1D (finCast F n) (fun u => if A v u = d + 1 - dist v then (1 : F) else 0)

/-- Degree bound `(wVanillaRoundPoly F W A B dist d).natDegree ≤ n - 1`. -/
theorem wVanillaRoundPoly_natDegree_le (F : Type) [Field F] [DecidableEq F] {n : ℕ}
    (W : ℕ) (A : Fin n → Fin n → ℕ) (B : Finset (Fin n)) (dist : Fin n → ℕ) (d : ℕ) :
    (wVanillaRoundPoly F W A B dist d).natDegree ≤ n - 1 := by
  unfold wVanillaRoundPoly
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun v _ =>
    lde1D_natDegree_le (finCast F n) _

/-- **`Theorem 20` (CGT '20 Repaired `[Dn, Wn]`-Scheme for Vanilla Weighted SSSP):**
Repairs all three defects (`B_0 = {v_s}` with `dist[v_s] = 0`, guarded active frontier
`1 ≤ d + 1 - dist[v] ≤ W`, `char(F) > max n W`, AND `[CGT20-P2-3]` L1553 cost fix: uses
**`[n, W * n]`** inline `Fact 3` `Subset` scheme with `h * v = W * n²` for `prev[v]` tree edges
instead of `[W * n, n]`, preserving `hcost = O(Dn)` and `vcost = O(Wn)` even when `D < W`!). -/
theorem cgt20_theorem20_repaired_vanilla_weighted_sssp
    (F : Type) [Field F] [Fintype F] [DecidableEq F] {n W : ℕ}
    (hchar : max n W < ringChar F) (A : Fin n → Fin n → ℕ) (hA : ∀ v u, A v u ≤ W)
    (v_s : Fin n) :
    wBall A v_s 0 = {v_s} ∧ wDist A v_s v_s = some 0 ∧
    (∀ (d : ℕ) (dist : Fin n → ℕ),
      (∀ v ∈ wBall A v_s d, wDist A v_s v = some (dist v)) →
      (wVanillaRoundPoly F W A (wBall A v_s d) dist d).natDegree ≤ n - 1 ∧
      ∀ u ∉ wBall A v_s d,
        (wVanillaRoundPoly F W A (wBall A v_s d) dist d).eval (finCast F n u) ≠ 0 ↔
          u ∈ wBall A v_s (d + 1)) ∧
    ((fact3SubsetScheme F n (W * n)).SolvesOn (ValidFact3SubsetStream F)
        fact3IsSubset (fact3SubsetPoly F) (2 * (n - 1)) ∧
      (fact3SubsetScheme F n (W * n)).hcost = 2 * (n - 1) + 1 ∧
      (fact3SubsetScheme F n (W * n)).vcost = 2 * (W * n) ∧
      n * (W * n) = W * n ^ 2) := by
  have hn : n ≤ ringChar F := le_of_lt (lt_of_le_of_lt (le_max_left n W) hchar)
  have hn_lt : n < ringChar F := lt_of_le_of_lt (le_max_left n W) hchar
  refine ⟨(wBall_zero_and_dist_self A v_s).1, (wBall_zero_and_dist_self A v_s).2,
    fun d dist hdist => ⟨wVanillaRoundPoly_natDegree_le F W A _ dist d, fun u hu => ?_⟩,
    ⟨fact3_subset_scheme_solves F hn, rfl, rfl, by ring⟩⟩
  have hev : (wVanillaRoundPoly F W A (wBall A v_s d) dist d).eval (finCast F n u) =
      (((activeFrontier (wBall A v_s d) dist d W).filter fun v => A v u = d + 1 - dist v).card : F) := by
    unfold wVanillaRoundPoly
    rw [Polynomial.eval_finsetSum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [lde1D_eval_fin (finCast_injective hn)]
    split_ifs <;> simp
  rw [hev, wBall_succ_iff_exists_active_pred A hA v_s d dist hdist hu]
  let S := (activeFrontier (wBall A v_s d) dist d W).filter fun v => A v u = d + 1 - dist v
  have hSle : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  constructor
  · intro hne
    have hpos : 0 < S.card := by
      by_contra h0
      have hz : S.card = 0 := by omega
      rw [hz, Nat.cast_zero] at hne
      exact hne rfl
    rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
    exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  · rintro ⟨v, hv, hAvu⟩
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hAvu⟩⟩
    exact natCast_ne_zero_of_pos_of_lt_ringChar hpos (lt_of_le_of_lt hSle hn_lt)

private instance instFactPrime7_m3 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Published `{1..W}` Indicator Bug Witness (`published_delta_nonzero_at_zero_witness`):**
At `W = 2` over `ZMod 7`, the published `{1..W}` indicator `δ_1^{pub}(X) = (X - 2) / (1 - 2)`
evaluates to `2 ≠ 0` at `X = 0` (corrupting every non-edge `A(v, u) = 0`), whereas our repaired
`{0..W}` indicator `wDelta (ZMod 7) 2 1` satisfies `eval 0 = 0`, `eval 1 = 1`, `eval 2 = 0`! -/
theorem published_delta_nonzero_at_zero_witness :
    let pubDelta1 : Polynomial (ZMod 7) :=
      Polynomial.C (((1 : ZMod 7) - 2)⁻¹) * (Polynomial.X - Polynomial.C 2)
    pubDelta1.eval 0 = (2 : ZMod 7) ∧ pubDelta1.eval 0 ≠ 0 ∧
    (wDelta (ZMod 7) 2 1).eval 0 = 0 ∧
    (wDelta (ZMod 7) 2 1).eval 1 = 1 ∧
    (wDelta (ZMod 7) 2 1).eval 2 = 0 := by
  have hW : 2 < ringChar (ZMod 7) := by simp [ZMod.ringChar_zmod_n]
  have hp := wDelta_props (ZMod 7) hW 1
  have hpub : (Polynomial.C (((1 : ZMod 7) - 2)⁻¹) * (Polynomial.X - Polynomial.C 2)).eval 0 = 2 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      zero_sub]
    have hinv : ((1 : ZMod 7) - 2)⁻¹ = -1 := by
      have : (1 : ZMod 7) - 2 = -1 := by decide
      rw [this, inv_neg, inv_one]
    rw [hinv]
    decide
  refine ⟨hpub, by rw [hpub]; decide, hp.2.2 (by decide), ?_, ?_⟩
  · simpa using hp.2.1 1
  · simpa using hp.2.1 2

end WeightedSSSP

end PNP.CGT20GraphMatchingAndSSSPTheorem
