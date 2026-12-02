/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphKColoringCNFCore
import PNP.BSWWidthSizeAndExpanderRes
import PNP.CDCLRestartsEquivDAGRes
import PNP.AlekhnovichRazborovExpanderPC

/-!
# Beame–Culberson–Mitchell–Moore Subcritical Coloring Width Engine & `2^{Ω(n)}` Resolution LBs

Formalizes the Beame–Culberson–Mitchell–Moore (*Discrete Appl. Math.* 2005) subcritical
local-colorability Resolution width lower-bound engine for `kColorCNF G k` and `kColorFuncCNF G k`
(`k ≥ 3`), and couples it with the Ben-Sasson–Wigderson (2001) width–size trade-off and
Pipatsrisawat–Darwiche / Atserias–Fichte–Thurley `CDCL ↔ DAGRes` simulation to prove unconditional
exponential lower bounds for `DAGRes`, `TreeRes`, and `CDCL + Restarts`:

1. **Induced Edge Sparsity, Handshaking, & Subcritical `k`-Colorability (`Section 1`):**
   - Defines `inducedEdges`, `inducedEdgeCount`, and `lowDegVertices` (`deg_{G[U]}(v) < k`).
   - Proves the induced handshaking identity `∑ v ∈ U, inducedDeg G U v = 2 * inducedEdgeCount G U`
     and the low-degree counting lower bound `k * |U| ≤ k * |lowDegVertices G U k| + 2 * |E(G[U])|`.
   - Defines `IsSubcriticalEdgeSparse G s a b` (`b * |E(G[U])| ≤ a * |U|` for `1 ≤ |U| ≤ s`) and
     the abstract `IsSubcriticalKColorable G s k cNum cDen` invariant, proving that any
     `(s, a, b)`-sparse graph with `2 * a < k * b` (in particular `a = 5, b = 4` for all `k ≥ 3`)
     is locally `k`-degenerate, locally `k`-colorable up to size `s`, and guarantees linearly many
     low-degree vertices inside every induced subgraph of size `≤ s`.

2. **BCMM Subadditive Vertex-Complexity Measure & Width Lower Bound (`Section 2`):**
   - Defines `VertexSetImplies G k U c` (every proper `k`-coloring of `G[U]` satisfies `c`) and
     minimum implying vertex sets `MinImplyingVertices G k U c`.
   - Proves axiom complexity `≤ 2` (simultaneously for `kColorCNF G k` and `kColorFuncCNF G k`),
     subadditivity under weakening and resolution, and empty-clause complexity `> s`.
   - Proves `minImplying_lowDeg_mem_clause`: every vertex `v ∈ U*` with `inducedDeg G U* v < k` in
     a minimum implying set `U*` must be mentioned by at least one literal of `c` (otherwise
     removing `v` and greedily recoloring `v` to an unused color contradicts `VertexSetImplies`).
   - Deduces `bcmm_kcolor_dagRes_width_lb`: `cNum * (s / 2 + 1) ≤ cDen * π.width` for every
     `DAGResProof` of `kColorCNF G k` or `kColorFuncCNF G k` (yielding `(2 * k - 5) * (s / 2 + 1) ≤
     2 * k * π.width` under `(s, 5, 4)`-sparsity).

3. **BSW Width-to-Size `2^{Ω(n)}` `DAGRes`, `TreeRes`, & `CDCL` Lower Bounds (`Section 3`):**
   - Proves `bcmm_kcolor_width_and_size_lb` via `bsw_dag_width_to_size` and `bsw_tree_width_to_size`
     over `N = n * k` variables with initial clause width `≤ k`.
   - Proves `bcmm_sparse_family_exp_dagRes_and_cdcl_lb`: any sparse (`|E(G_n)| ≤ Δ * n`) family of
     `(n / C_s, 5, 4)`-subcritical graphs (`k ≥ 3`) forces unconditional `Ω(n)` width and
     `2^{Ω(n)}` refutation size in `DAGRes`, `TreeRes`, and `CDCL + Restarts` (`CDCLRefutation`).

## References

- Paul Beame, Joseph C. Culberson, David G. Mitchell, and Cristopher Moore (2005),
  *"The Resolution Complexity of Random Graph `k`-Colorability"*, *Discrete Applied Mathematics*
  153(1–3):25–47 (`doi:10.1016/j.dam.2005.05.004`).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  *J. ACM* 48(2):149–169 (`doi:10.1145/375827.375835`).
- Knot Pipatsrisawat and Adnan Darwiche (2011), *"The power of clause-learning SAT solvers as
  resolution engines"*, *Artif. Intell.* 175(2):512–525.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCMMSubcriticalColoringWidthLB

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BussFregePHP (cnfSize)
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.CDCLRestartsEquivDAGRes (cdcl_equiv_dagRes)
open PNP.CDCLAssertingLearningCore (CDCLRefutation)
open PNP.AlekhnovichRazborovExpanderPC (exp_lb_of_pSimulates)

/-! ## Section 1: Induced Edge Count, Handshaking Lemma, & Subcritical Sparsity Invariants -/

/-- Set of undirected edges inside the induced subgraph `G[U]`, represented canonically as ordered
pairs `(u, v)` with `u ∈ U`, `v ∈ U`, `u.val < v.val`, and `G.adj u v = true`. -/
def inducedEdges {n : Nat} (G : SimpleGraphSpec n) (U : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ∈ U ∧ p.2 ∈ U ∧ p.1.val < p.2.val ∧ G.adj p.1 p.2 = true

/-- Number of undirected edges in the induced subgraph `G[U]`. -/
def inducedEdgeCount {n : Nat} (G : SimpleGraphSpec n) (U : Finset (Fin n)) : Nat :=
  (inducedEdges G U).card

/-- `inducedEdgeCount G U` is bounded above by the total `edgeCount G`. -/
theorem inducedEdgeCount_le_edgeCount {n : Nat} (G : SimpleGraphSpec n) (U : Finset (Fin n)) :
    inducedEdgeCount G U ≤ edgeCount G := by
  classical
  have hsub : inducedEdges G U ⊆ (orderedEdges G).toFinset := by
    intro p hp
    simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [List.mem_toFinset, mem_orderedEdges_iff]
    exact ⟨hp.2.2.1, hp.2.2.2⟩
  calc inducedEdgeCount G U
      = (inducedEdges G U).card := rfl
    _ ≤ (orderedEdges G).toFinset.card := Finset.card_le_card hsub
    _ ≤ (orderedEdges G).length := List.toFinset_card_le _
    _ = edgeCount G := rfl

/-- Handshaking lemma on any induced subgraph `G[U]`: the sum of induced vertex degrees equals
twice the number of induced undirected edges. -/
theorem sum_inducedDeg_eq_two_mul_inducedEdgeCount {n : Nat} (G : SimpleGraphSpec n)
    (U : Finset (Fin n)) :
    ∑ v ∈ U, inducedDeg G U v = 2 * inducedEdgeCount G U := by
  classical
  let dirEdges : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ U ∧ p.2 ∈ U ∧ G.adj p.1 p.2 = true
  have hsum_eq : ∑ v ∈ U, inducedDeg G U v = dirEdges.card := by
    have hbi : dirEdges = U.biUnion (fun v => (U.filter fun u => G.adj v u = true).map
        ⟨fun u => (v, u), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨v, u⟩
      simp only [dirEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hv, hu, hadj⟩
        exact ⟨v, hv, u, ⟨hu, hadj⟩, rfl⟩
      · rintro ⟨a, ha, b, ⟨hb, hadj⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨ha, hb, hadj⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_map]
      rfl
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      rcases hp1 with ⟨u₁, _, rfl⟩
      rcases hp2 with ⟨u₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  let lower : Finset (Fin n × Fin n) := inducedEdges G U
  let upper : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 ∈ U ∧ p.2 ∈ U ∧ p.2.val < p.1.val ∧ G.adj p.1 p.2 = true
  have hunion : dirEdges = lower ∪ upper := by
    ext ⟨u, v⟩
    simp only [dirEdges, lower, upper, inducedEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hv, hadj⟩
      have hne : u ≠ v := fun h => by subst h; rw [G.irrefl u] at hadj; cases hadj
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact Or.inl ⟨hu, hv, hlt, hadj⟩
      · exact Or.inr ⟨hu, hv, hgt, hadj⟩
    · rintro (⟨hu, hv, _, hadj⟩ | ⟨hu, hv, _, hadj⟩) <;> exact ⟨hu, hv, hadj⟩
  have hdisj : Disjoint lower upper := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [lower, upper, inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    omega
  have hcard_upper : upper.card = lower.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [upper, lower, inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.1, by rw [G.symm]; exact hp.2.2.2⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rfl
    · intro ⟨u, v⟩ hp
      simp only [lower, inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.2.1, hp.1, hp.2.2.1, by rw [G.symm]; exact hp.2.2.2⟩
  rw [hsum_eq, hunion, Finset.card_union_of_disjoint hdisj, hcard_upper]
  dsimp only [lower, inducedEdgeCount]
  omega

/-- Vertices in `U` having induced degree strictly less than `k` in `G[U]`. -/
def lowDegVertices {n : Nat} (G : SimpleGraphSpec n) (U : Finset (Fin n)) (k : Nat) :
    Finset (Fin n) :=
  U.filter fun v => inducedDeg G U v < k

/-- Low-degree counting inequality: `k * |U| ≤ k * |lowDegVertices G U k| + 2 * |E(G[U])|`. -/
theorem lowDegVertices_card_lb {n : Nat} (G : SimpleGraphSpec n) (U : Finset (Fin n)) (k : Nat) :
    k * U.card ≤ k * (lowDegVertices G U k).card + 2 * inducedEdgeCount G U := by
  classical
  let low := lowDegVertices G U k
  let high := U.filter fun v => ¬ (inducedDeg G U v < k)
  have hpart : low.card + high.card = U.card := by
    have hdisj : Disjoint low high := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [low, high, lowDegVertices, Finset.mem_filter] at hv1 hv2
      exact hv2.2 hv1.2
    have hunion : low ∪ high = U := by
      ext v
      simp only [low, high, lowDegVertices, Finset.mem_union, Finset.mem_filter]
      by_cases h : inducedDeg G U v < k <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hhigh_sum : k * high.card ≤ ∑ v ∈ high, inducedDeg G U v := by
    calc k * high.card
        = ∑ _v ∈ high, k := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v ∈ high, inducedDeg G U v := by
          refine Finset.sum_le_sum fun v hv => ?_
          simp only [high, Finset.mem_filter] at hv
          omega
  have hsub : high ⊆ U := Finset.filter_subset _ U
  have hsum_le : ∑ v ∈ high, inducedDeg G U v ≤ ∑ v ∈ U, inducedDeg G U v :=
    Finset.sum_le_sum_of_subset hsub
  have hhand := sum_inducedDeg_eq_two_mul_inducedEdgeCount G U
  have h1 : k * high.card ≤ 2 * inducedEdgeCount G U := by omega
  have hmul : k * U.card = k * (lowDegVertices G U k).card + k * high.card := by
    change k * U.card = k * low.card + k * high.card
    rw [← hpart, Nat.mul_add]
  omega

/-- Rational edge-sparsity invariant: every nonempty subset `U ⊆ Fin n` of size `≤ s` satisfies
`b * |E(G[U])| ≤ a * |U|`. When `2 * a < k * b`, this forces both `k`-degeneracy and linearly
many `< k`-degree vertices inside every subgraph of size `≤ s`. -/
def IsSubcriticalEdgeSparse {n : Nat} (G : SimpleGraphSpec n) (s a b : Nat) : Prop :=
  ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ s → b * inducedEdgeCount G U ≤ a * U.card

/-- Abstract BCMM subcritical `k`-colorability invariant: every subgraph of size `≤ s` is
`k`-colorable, and every medium subgraph (`s / 2 < |U| ≤ s`) has at least `(cNum / cDen) * |U|`
vertices of induced degree `< k`. -/
def IsSubcriticalKColorable {n : Nat} (G : SimpleGraphSpec n) (s k cNum cDen : Nat) : Prop :=
  (∀ U : Finset (Fin n), U.card ≤ s → ∃ χ : Fin n → Fin k, IsProperOn G U χ) ∧
  (∀ U : Finset (Fin n), s / 2 < U.card → U.card ≤ s →
    cNum * U.card ≤ cDen * (lowDegVertices G U k).card)

/-- Any `(s, a, b)`-subcritical edge-sparse graph with `2 * a < k * b` is `k`-degenerate up to
scale `s` and satisfies `IsSubcriticalKColorable G s k (k * b - 2 * a) (k * b)`. -/
theorem subcriticalEdgeSparse_to_subcriticalKColorable {n s k a b : Nat} {G : SimpleGraphSpec n}
    (hk : 1 ≤ k) (hgap : 2 * a < k * b) (hsp : IsSubcriticalEdgeSparse G s a b) :
    IsKDegenerateUpTo G s k ∧ IsSubcriticalKColorable G s k (k * b - 2 * a) (k * b) := by
  have hlow_all : ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ s →
      (k * b - 2 * a) * U.card ≤ (k * b) * (lowDegVertices G U k).card := by
    intro U hU1 hUs
    have hdeg_lb := lowDegVertices_card_lb G U k
    have hedge_ub := hsp U hU1 hUs
    have hmul : b * (k * U.card) ≤ b * (k * (lowDegVertices G U k).card + 2 * inducedEdgeCount G U) :=
      Nat.mul_le_mul_left b hdeg_lb
    have h2 : 2 * (b * inducedEdgeCount G U) ≤ 2 * (a * U.card) :=
      Nat.mul_le_mul_left 2 hedge_ub
    have hcalc : (k * b) * U.card ≤ (k * b) * (lowDegVertices G U k).card + (2 * a) * U.card := by
      have hL : b * (k * U.card) = (k * b) * U.card := by ring
      have hR : b * (k * (lowDegVertices G U k).card + 2 * inducedEdgeCount G U) =
          (k * b) * (lowDegVertices G U k).card + 2 * (b * inducedEdgeCount G U) := by ring
      have hA : 2 * (a * U.card) = (2 * a) * U.card := by ring
      omega
    have hsub : (k * b - 2 * a) * U.card = (k * b) * U.card - (2 * a) * U.card :=
      Nat.sub_mul (k * b) (2 * a) U.card
    omega
  have hdeg : IsKDegenerateUpTo G s k := by
    intro U hU1 hUs
    have hpos : 0 < (lowDegVertices G U k).card := by
      have hbound := hlow_all U hU1 hUs
      have hgap1 : 1 ≤ k * b - 2 * a := by omega
      have hprod_pos : 1 ≤ (k * b - 2 * a) * U.card := Nat.mul_pos hgap1 hU1
      by_contra h0
      have hc0 : (lowDegVertices G U k).card = 0 := by omega
      rw [hc0, Nat.mul_zero] at hbound
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    simp only [lowDegVertices, Finset.mem_filter] at hv
    exact ⟨v, hv.1, hv.2⟩
  refine ⟨hdeg, kDegenerate_implies_local_kColorable hk hdeg, fun U hUgt hUs => ?_⟩
  exact hlow_all U (by omega) hUs

/-- Canonical `(5 / 4)` edge-sparsity specialization for all `k ≥ 3`: `4 * |E(G[U])| ≤ 5 * |U|`
implies `IsSubcriticalKColorable G s k (2 * k - 5) (2 * k)`. -/
theorem subcriticalEdgeSparse_5_4_to_subcriticalKColorable {n s k : Nat} {G : SimpleGraphSpec n}
    (hk : 3 ≤ k) (hsp : IsSubcriticalEdgeSparse G s 5 4) :
    IsKDegenerateUpTo G s k ∧ IsSubcriticalKColorable G s k (2 * k - 5) (2 * k) := by
  obtain ⟨hdeg, hloc, hlow⟩ := subcriticalEdgeSparse_to_subcriticalKColorable (by omega)
    (by omega : 2 * 5 < k * 4) hsp
  refine ⟨hdeg, hloc, fun U hUgt hUs => ?_⟩
  have hraw := hlow U hUgt hUs
  have hL : (k * 4 - 2 * 5) * U.card = 2 * ((2 * k - 5) * U.card) := by
    have : k * 4 - 2 * 5 = 2 * (2 * k - 5) := by omega
    rw [this, Nat.mul_assoc]
  have hR : (k * 4) * (lowDegVertices G U k).card = 2 * ((2 * k) * (lowDegVertices G U k).card) := by
    ring
  omega

/-! ## Section 2: BCMM Subadditive Vertex-Complexity Measure & Width Lower Bound -/

/-- Semantic implication from a vertex set `U : Finset (Fin n)` to a clause `c : Clause (n * k)`:
every proper `k`-coloring of the induced subgraph `G[U]` satisfies `c` under `coloringToAssign`. -/
def VertexSetImplies {n k : Nat} (G : SimpleGraphSpec n) (U : Finset (Fin n))
    (c : Clause (n * k)) : Prop :=
  ∀ χ : Fin n → Fin k, IsProperOn G U χ → c.eval (coloringToAssign χ) = true

/-- A vertex set `U` is a minimum-cardinality implying set for `c` under `G` when
`VertexSetImplies G U c` holds and no strictly smaller vertex set implies `c`. -/
def MinImplyingVertices {n k : Nat} (G : SimpleGraphSpec n) (U : Finset (Fin n))
    (c : Clause (n * k)) : Prop :=
  VertexSetImplies G U c ∧
    ∀ W : Finset (Fin n), W.card < U.card → ¬ VertexSetImplies G W c

private theorem exists_minImplyingVertices_of_le {n k s : Nat} (G : SimpleGraphSpec n)
    {c : Clause (n * k)} (hex : ∃ W : Finset (Fin n), W.card ≤ s ∧ VertexSetImplies G W c) :
    ∃ U : Finset (Fin n), U.card ≤ s ∧ MinImplyingVertices G U c := by
  classical
  let P : Nat → Prop := fun m => ∃ U : Finset (Fin n), U.card = m ∧ VertexSetImplies G U c
  have hexP : ∃ m : Nat, P m := by
    rcases hex with ⟨W, _, hW⟩
    exact ⟨W.card, W, rfl, hW⟩
  let m₀ := Nat.find hexP
  obtain ⟨U, hUcard, hUimp⟩ := Nat.find_spec hexP
  rcases hex with ⟨W₀, hW₀s, hW₀imp⟩
  have hm₀_le : m₀ ≤ W₀.card := Nat.find_min' hexP ⟨W₀, rfl, hW₀imp⟩
  refine ⟨U, by omega, hUimp, fun W hWlt hWimp => ?_⟩
  exact Nat.find_min hexP (by omega) ⟨W, rfl, hWimp⟩

/-- Every clause of `kColorFuncCNF G k` (hence also every clause of `kColorCNF G k`) is implied by
a vertex set of cardinality at most `2` (`0` for vertex/at-most-one clauses, `≤ 2` for edges). -/
theorem vertexSetImplies_of_kColorFuncCNF_axiom {n k : Nat} (G : SimpleGraphSpec n)
    {c : Clause (n * k)} (hc : c ∈ kColorFuncCNF G k) :
    ∃ U : Finset (Fin n), U.card ≤ 2 ∧ VertexSetImplies G U c := by
  classical
  rcases (mem_kColorFuncCNF_iff G k c).mp hc with hk | ⟨v, c₁, c₂, hlt, rfl⟩
  · rcases (mem_kColorCNF_iff G k c).mp hk with ⟨v, rfl⟩ | ⟨u, v, col, _, hadj, rfl⟩
    · exact ⟨∅, by simp, fun χ _ => colorTotalityClause_eval_coloringToAssign χ v⟩
    · refine ⟨{u, v}, ?_, fun χ hχ => ?_⟩
      · exact le_trans (Finset.card_insert_le u {v}) (by simp)
      · exact edgeConflictClause_eval_coloringToAssign χ
          (hχ u (by simp) v (by simp) hadj) col
  · exact ⟨∅, by simp, fun χ _ =>
      atMostOneClause_eval_coloringToAssign χ v (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))⟩

private theorem vertexSetImplies_weaken {n k : Nat} {G : SimpleGraphSpec n} {U : Finset (Fin n)}
    {c₀ c : Clause (n * k)} (hsub : c₀.all (fun lt => decide (lt ∈ c)) = true)
    (h0 : VertexSetImplies G U c₀) : VertexSetImplies G U c := by
  intro χ hχ
  obtain ⟨lt, hlt_mem, hlt_eval⟩ := (Clause.eval_eq_true_iff _ _).mp (h0 χ hχ)
  have hlt_c : lt ∈ c := of_decide_eq_true ((List.all_eq_true.mp hsub) lt hlt_mem)
  exact (Clause.eval_eq_true_iff _ _).mpr ⟨lt, hlt_c, hlt_eval⟩

private theorem vertexSetImplies_resolve {n k : Nat} {G : SimpleGraphSpec n}
    {U₁ U₂ : Finset (Fin n)} {v : Fin (n * k)} {cL cR c : Clause (n * k)}
    (hL : cL.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) = true)
    (hR : cR.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c)) = true)
    (h1 : VertexSetImplies G U₁ cL) (h2 : VertexSetImplies G U₂ cR) :
    VertexSetImplies G (U₁ ∪ U₂) c := by
  classical
  intro χ hχ
  have hχ1 : IsProperOn G U₁ χ := isProperOn_subset Finset.subset_union_left hχ
  have hχ2 : IsProperOn G U₂ χ := isProperOn_subset Finset.subset_union_right hχ
  cases hv : coloringToAssign χ v with
  | false =>
      obtain ⟨lt, hlt_mem, hlt_eval⟩ := (Clause.eval_eq_true_iff _ _).mp (h1 χ hχ1)
      have hdisj := (Bool.or_eq_true _ _).mp ((List.all_eq_true.mp hL) lt hlt_mem)
      rcases hdisj with heq | hmem
      · have heq' : lt = ⟨v, true⟩ := of_decide_eq_true heq
        subst heq'
        simp [Lit.eval, hv] at hlt_eval
      · exact (Clause.eval_eq_true_iff _ _).mpr ⟨lt, of_decide_eq_true hmem, hlt_eval⟩
  | true =>
      obtain ⟨lt, hlt_mem, hlt_eval⟩ := (Clause.eval_eq_true_iff _ _).mp (h2 χ hχ2)
      have hdisj := (Bool.or_eq_true _ _).mp ((List.all_eq_true.mp hR) lt hlt_mem)
      rcases hdisj with heq | hmem
      · have heq' : lt = ⟨v, false⟩ := of_decide_eq_true heq
        subst heq'
        simp [Lit.eval, hv] at hlt_eval
      · exact (Clause.eval_eq_true_iff _ _).mpr ⟨lt, of_decide_eq_true hmem, hlt_eval⟩

private theorem dagSteps_first_medium_vertexSet {n k s : Nat} (G : SimpleGraphSpec n)
    (hs4 : 4 ≤ s)
    (hloc : ∀ U : Finset (Fin n), U.card ≤ s → ∃ χ : Fin n → Fin k, IsProperOn G U χ)
    (π : DAGResProof (kColorFuncCNF G k)) :
    ∃ step ∈ π.steps,
      (∀ W : Finset (Fin n), W.card ≤ s / 2 → ¬ VertexSetImplies G W step.clause) ∧
      (∃ U : Finset (Fin n), U.card ≤ s ∧ VertexSetImplies G U step.clause) := by
  classical
  let Small : Clause (n * k) → Prop :=
    fun c => ∃ W : Finset (Fin n), W.card ≤ s / 2 ∧ VertexSetImplies G W c
  have hnil_not_small : ¬ Small [] := by
    rintro ⟨W, hWs, hWimp⟩
    obtain ⟨χ, hχ⟩ := hloc W (by omega)
    have ht := hWimp χ hχ
    simp [Clause.eval] at ht
  suffices hwalk : ∀ (prev : List (Clause (n * k))) (steps : List (DAGResStep (n * k))),
      dagStepsValid (kColorFuncCNF G k) prev steps = true →
      (∀ c ∈ prev, Small c) →
      (∃ step ∈ steps, ¬ Small step.clause) →
      ∃ step ∈ steps, ¬ Small step.clause ∧
        (∃ U : Finset (Fin n), U.card ≤ s ∧ VertexSetImplies G U step.clause) by
    have hex_bad : ∃ step ∈ π.steps, ¬ Small step.clause := by
      refine ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, ?_⟩
      rw [π.last_nil]
      exact hnil_not_small
    obtain ⟨step, hmem, hnotS, hexU⟩ := hwalk [] π.steps π.valid (fun _ h => by cases h) hex_bad
    exact ⟨step, hmem, fun W hW hWimp => hnotS ⟨W, hW, hWimp⟩, hexU⟩
  intro prev steps
  induction steps generalizing prev with
  | nil =>
      intro _ _ ⟨_, hmem, _⟩
      cases hmem
  | cons st ss ih =>
      intro hvalid hprev hex_bad
      simp only [dagStepsValid, Bool.and_eq_true] at hvalid
      obtain ⟨hst_v, hss_v⟩ := hvalid
      by_cases hst_small : Small st.clause
      · have hprev' : ∀ c ∈ prev ++ [st.clause], Small c := by
          intro c hc
          rcases List.mem_append.mp hc with h | h
          · exact hprev c h
          · simp only [List.mem_singleton] at h; subst h; exact hst_small
        have hex_tail : ∃ step ∈ ss, ¬ Small step.clause := by
          rcases hex_bad with ⟨step, hmem, hnot⟩
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact False.elim (hnot hst_small)
          · exact ⟨step, htail, hnot⟩
        obtain ⟨step, hmem, hnot, hexU⟩ := ih (prev ++ [st.clause]) hss_v hprev' hex_tail
        exact ⟨step, List.mem_cons_of_mem _ hmem, hnot, hexU⟩
      · refine ⟨st, List.mem_cons_self, hst_small, ?_⟩
        cases st with
        | axiomClause c =>
            simp only [DAGResStep.isValid, decide_eq_true_eq] at hst_v
            obtain ⟨U, hU2, hUimp⟩ := vertexSetImplies_of_kColorFuncCNF_axiom G hst_v
            exact False.elim (hst_small ⟨U, by omega, hUimp⟩)
        | weaken idx c =>
            simp only [DAGResStep.isValid] at hst_v
            cases hget : prev[idx]? with
            | none => rw [hget] at hst_v; cases hst_v
            | some c₀ =>
                rw [hget] at hst_v
                have hc₀_mem : c₀ ∈ prev := List.mem_of_getElem? hget
                obtain ⟨W, hWs, hWimp⟩ := hprev c₀ hc₀_mem
                exact False.elim (hst_small ⟨W, hWs, vertexSetImplies_weaken hst_v hWimp⟩)
        | resolve v iL iR c =>
            simp only [DAGResStep.isValid] at hst_v
            cases hL : prev[iL]? with
            | none => rw [hL] at hst_v; cases hst_v
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hst_v; cases hst_v
                | some cR =>
                    rw [hL, hR] at hst_v
                    simp only [Bool.and_eq_true] at hst_v
                    obtain ⟨⟨_, hsubL⟩, hsubR⟩ := hst_v
                    obtain ⟨U₁, hU₁s, hU₁imp⟩ := hprev cL (List.mem_of_getElem? hL)
                    obtain ⟨U₂, hU₂s, hU₂imp⟩ := hprev cR (List.mem_of_getElem? hR)
                    refine ⟨U₁ ∪ U₂, ?_, vertexSetImplies_resolve hsubL hsubR hU₁imp hU₂imp⟩
                    have hcard : (U₁ ∪ U₂).card ≤ U₁.card + U₂.card := Finset.card_union_le U₁ U₂
                    omega

private theorem clause_eval_recolor_irrel {n k : Nat} (c : Clause (n * k))
    (χ : Fin n → Fin k) (v : Fin n) (c₀ : Fin k)
    (hno : ∀ lt ∈ c, (decodeColorVar lt.var).1 ≠ v) :
    c.eval (coloringToAssign (fun w => if w = v then c₀ else χ w)) =
      c.eval (coloringToAssign χ) := by
  induction c with
  | nil => rfl
  | cons lt lts ih =>
      simp only [Clause.eval, List.any_cons]
      have hlt : lt.eval (coloringToAssign (fun w => if w = v then c₀ else χ w)) =
          lt.eval (coloringToAssign χ) := by
        have hne : (decodeColorVar lt.var).1 ≠ v := hno lt List.mem_cons_self
        simp [Lit.eval, coloringToAssign, hne]
      rw [hlt]
      have hrest : Clause.eval lts (coloringToAssign (fun w => if w = v then c₀ else χ w)) =
          Clause.eval lts (coloringToAssign χ) :=
        ih (fun lt' hlt' => hno lt' (List.mem_cons_of_mem _ hlt'))
      dsimp only [Clause.eval] at hrest
      rw [hrest]

/-- **BCMM Key Recoloring Lemma (`minImplying_lowDeg_mem_clause`):**
if `U` is a minimum-cardinality vertex set implying clause `c` under `G`, then every vertex
`v ∈ lowDegVertices G U k` (`deg_{G[U]}(v) < k`) MUST be mentioned by at least one literal of `c`. -/
theorem minImplying_lowDeg_mem_clause {n k : Nat} (G : SimpleGraphSpec n)
    {U : Finset (Fin n)} {c : Clause (n * k)} (hmin : MinImplyingVertices G U c)
    {v : Fin n} (hv : v ∈ lowDegVertices G U k) :
    ∃ lt ∈ c, (decodeColorVar lt.var).1 = v := by
  classical
  simp only [lowDegVertices, Finset.mem_filter] at hv
  obtain ⟨hvU, hvdeg⟩ := hv
  by_contra hno
  have hno' : ∀ lt ∈ c, (decodeColorVar lt.var).1 ≠ v := fun lt hlt heq => hno ⟨lt, hlt, heq⟩
  let U' := U.erase v
  have hU'lt : U'.card < U.card := Finset.card_erase_lt_of_mem hvU
  have hnot_imp : ¬ VertexSetImplies G U' c := hmin.2 U' hU'lt
  have hex_counter : ∃ χ : Fin n → Fin k, IsProperOn G U' χ ∧ c.eval (coloringToAssign χ) = false := by
    by_contra hnone
    apply hnot_imp
    intro χ hχ
    by_contra hc_false
    exact hnone ⟨χ, hχ, Bool.eq_false_of_not_eq_true hc_false⟩
  obtain ⟨χ, hχU', hc_false⟩ := hex_counter
  let nbrsU := U.filter fun u => G.adj v u = true
  let usedColors : Finset (Fin k) := nbrsU.image χ
  have hused_lt : usedColors.card < Fintype.card (Fin k) := by
    calc usedColors.card ≤ nbrsU.card := Finset.card_image_le
      _ = inducedDeg G U v := rfl
      _ < k := hvdeg
      _ = Fintype.card (Fin k) := (Fintype.card_fin k).symm
  have hex_free : ∃ c₀ : Fin k, c₀ ∉ usedColors := by
    by_contra hall
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ usedColors := by
      intro c₀ _
      by_contra hc₀
      exact hall ⟨c₀, hc₀⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨c₀, hc₀⟩ := hex_free
  let χ' : Fin n → Fin k := fun w => if w = v then c₀ else χ w
  have hχ'_proper : IsProperOn G U χ' := by
    intro u hu w hw hadj
    by_cases huv : u = v
    · rcases huv with rfl
      have hwv : w ≠ u := fun h => by rcases h with rfl; rw [G.irrefl w] at hadj; cases hadj
      dsimp only [χ']
      simp only [↓reduceIte, hwv]
      intro heq
      exact hc₀ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hadj⟩, heq.symm⟩)
    · by_cases hwv : w = v
      · rcases hwv with rfl
        dsimp only [χ']
        simp only [huv, ↓reduceIte]
        intro heq
        have hadj' : G.adj w u = true := by rw [G.symm]; exact hadj
        exact hc₀ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj'⟩, heq⟩)
      · dsimp only [χ']
        simp only [huv, hwv, ↓reduceIte]
        exact hχU' u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj
  have hc_true := hmin.1 χ' hχ'_proper
  rw [clause_eval_recolor_irrel c χ v c₀ hno'] at hc_true
  rw [hc_true] at hc_false
  cases hc_false

private theorem lowDegVertices_card_le_clauseWidth {n k : Nat} (G : SimpleGraphSpec n)
    (U : Finset (Fin n)) (c : Clause (n * k))
    (hcov : ∀ v ∈ lowDegVertices G U k, ∃ lt ∈ c, (decodeColorVar lt.var).1 = v) :
    (lowDegVertices G U k).card ≤ clauseWidth c := by
  classical
  have hsub : lowDegVertices G U k ⊆
      (dedupLits c).toFinset.image (fun lt => (decodeColorVar lt.var).1) := by
    intro v hv
    obtain ⟨lt, hlt, rfl⟩ := hcov v hv
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (mem_dedupLits.mpr hlt))
  calc (lowDegVertices G U k).card
      ≤ ((dedupLits c).toFinset.image (fun lt => (decodeColorVar lt.var).1)).card :=
        Finset.card_le_card hsub
    _ ≤ (dedupLits c).toFinset.card := Finset.card_image_le
    _ ≤ (dedupLits c).length := List.toFinset_card_le _
    _ = clauseWidth c := rfl

/-- **BCMM Resolution Width Lower Bound (`bcmm_kcolor_func_dagRes_width_lb`):**
for any graph `G : SimpleGraphSpec n` satisfying `IsSubcriticalKColorable G s k cNum cDen` with
`4 ≤ s`, EVERY `DAGResProof (kColorFuncCNF G k)` satisfies `cNum * (s / 2 + 1) ≤ cDen * π.width`. -/
theorem bcmm_kcolor_func_dagRes_width_lb {n s k cNum cDen : Nat} (G : SimpleGraphSpec n)
    (hs4 : 4 ≤ s) (hsub : IsSubcriticalKColorable G s k cNum cDen)
    (π : DAGResProof (kColorFuncCNF G k)) :
    cNum * (s / 2 + 1) ≤ cDen * π.width := by
  obtain ⟨step, hstep_mem, hno_small, hex_s⟩ :=
    dagSteps_first_medium_vertexSet G hs4 hsub.1 π
  obtain ⟨U, hUs, hmin⟩ := exists_minImplyingVertices_of_le G hex_s
  have hU_gt : s / 2 + 1 ≤ U.card := by
    by_contra hlt
    exact hno_small U (by omega) hmin.1
  have hcov : ∀ v ∈ lowDegVertices G U k, ∃ lt ∈ step.clause, (decodeColorVar lt.var).1 = v :=
    fun v hv => minImplying_lowDeg_mem_clause G hmin hv
  have hlow_le : (lowDegVertices G U k).card ≤ clauseWidth step.clause :=
    lowDegVertices_card_le_clauseWidth G U step.clause hcov
  have hcw_le : clauseWidth step.clause ≤ π.width := clauseWidth_le_dagStepsWidth hstep_mem
  have hlow_lb : cNum * U.card ≤ cDen * (lowDegVertices G U k).card :=
    hsub.2 U (by omega) hUs
  calc cNum * (s / 2 + 1)
      ≤ cNum * U.card := Nat.mul_le_mul_left cNum hU_gt
    _ ≤ cDen * (lowDegVertices G U k).card := hlow_lb
    _ ≤ cDen * clauseWidth step.clause := Nat.mul_le_mul_left cDen hlow_le
    _ ≤ cDen * π.width := Nat.mul_le_mul_left cDen hcw_le

/-- **BCMM Resolution Width Lower Bound on Standard `kColorCNF G k` (`bcmm_kcolor_dagRes_width_lb`):**
for any graph `G : SimpleGraphSpec n` satisfying `IsSubcriticalKColorable G s k cNum cDen` with
`4 ≤ s`, EVERY `DAGResProof (kColorCNF G k)` satisfies `cNum * (s / 2 + 1) ≤ cDen * π.width`. -/
theorem bcmm_kcolor_dagRes_width_lb {n s k cNum cDen : Nat} (G : SimpleGraphSpec n)
    (hs4 : 4 ≤ s) (hsub : IsSubcriticalKColorable G s k cNum cDen)
    (π : DAGResProof (kColorCNF G k)) :
    cNum * (s / 2 + 1) ≤ cDen * π.width := by
  have h := bcmm_kcolor_func_dagRes_width_lb G hs4 hsub (dagResProof_kColor_to_func π)
  simpa [(dagResProof_kColor_to_func_bounds π).2] using h

/-- Specialization of `bcmm_kcolor_dagRes_width_lb` to `(s, a, b)`-subcritical edge-sparse graphs
with `2 * a < k * b`: `(k * b - 2 * a) * (s / 2 + 1) ≤ (k * b) * π.width`. -/
theorem bcmm_edgeSparse_dagRes_width_lb {n s k a b : Nat} (G : SimpleGraphSpec n)
    (hk : 1 ≤ k) (hs4 : 4 ≤ s) (hgap : 2 * a < k * b)
    (hsp : IsSubcriticalEdgeSparse G s a b) :
    (∀ π : DAGResProof (kColorCNF G k), (k * b - 2 * a) * (s / 2 + 1) ≤ (k * b) * π.width) ∧
    (∀ π : DAGResProof (kColorFuncCNF G k), (k * b - 2 * a) * (s / 2 + 1) ≤ (k * b) * π.width) := by
  have hsub := (subcriticalEdgeSparse_to_subcriticalKColorable hk hgap hsp).2
  exact ⟨fun π => bcmm_kcolor_dagRes_width_lb G hs4 hsub π,
    fun π => bcmm_kcolor_func_dagRes_width_lb G hs4 hsub π⟩

/-! ## Section 3: BSW Width-to-Size `2^{Ω(n)}` `DAGRes`, `TreeRes`, & `CDCL` Lower Bounds -/

/-- **BCMM + BSW Combined Width & Exponential Size Lower Bounds (`bcmm_kcolor_width_and_size_lb`):**
for any graph `G : SimpleGraphSpec n` satisfying `IsSubcriticalKColorable G s k cNum cDen` with
`2 ≤ k`, `4 ≤ s`, and `1 ≤ cDen`, letting `w := (cNum * (s / 2 + 1)) / cDen`:
- every `DAGResProof` of `kColorCNF G k` or `kColorFuncCNF G k` has width `≥ w` and size
  `≥ 2 ^ ((w - k) ^ 2 / (8 * (n * k)))`;
- every `TreeResProof` of `kColorCNF G k` has width `≥ w` and leaves/size `≥ 2 ^ (w - k)`. -/
theorem bcmm_kcolor_width_and_size_lb {n s k cNum cDen : Nat} (G : SimpleGraphSpec n)
    (hk : 2 ≤ k) (hs4 : 4 ≤ s) (_hcDen : 1 ≤ cDen)
    (hsub : IsSubcriticalKColorable G s k cNum cDen) :
    let w := (cNum * (s / 2 + 1)) / cDen
    (∀ π : DAGResProof (kColorCNF G k),
      w ≤ π.width ∧ 2 ^ ((w - k) ^ 2 / (8 * (n * k))) ≤ π.size) ∧
    (∀ π : DAGResProof (kColorFuncCNF G k),
      w ≤ π.width ∧ 2 ^ ((w - k) ^ 2 / (8 * (n * k))) ≤ π.size) ∧
    (∀ t : TreeResProof (kColorCNF G k),
      w ≤ treeResWidth t.tree ∧ 2 ^ (w - k) ≤ t.tree.leaves ∧ 2 ^ (w - k) ≤ t.tree.size) := by
  intro w
  have hw_dag : ∀ π : DAGResProof (kColorCNF G k), w ≤ π.width := fun π =>
    Nat.div_le_of_le_mul (bcmm_kcolor_dagRes_width_lb G hs4 hsub π)
  have hw_func : ∀ π : DAGResProof (kColorFuncCNF G k), w ≤ π.width := fun π =>
    Nat.div_le_of_le_mul (bcmm_kcolor_func_dagRes_width_lb G hs4 hsub π)
  have hw_tree : ∀ t : TreeResProof (kColorCNF G k), w ≤ treeResWidth t.tree := by
    intro t
    obtain ⟨π, _, hweq⟩ := treeRes_embeds_in_dagRes t
    rw [← hweq]
    exact hw_dag π
  refine ⟨fun π => ⟨hw_dag π, ?_⟩, fun π => ⟨hw_func π, ?_⟩, fun t => ⟨hw_tree t, ?_⟩⟩
  · have hsz := bsw_dag_width_to_size hw_dag π
    have hcw : cnfWidth (kColorCNF G k) ≤ k := cnfWidth_kColorCNF_le G hk
    have hsubw : w - k ≤ w - cnfWidth (kColorCNF G k) := Nat.sub_le_sub_left hcw w
    have hsq : (w - k) ^ 2 / (8 * (n * k)) ≤ (w - cnfWidth (kColorCNF G k)) ^ 2 / (8 * (n * k)) :=
      Nat.div_le_div_right (Nat.pow_le_pow_left hsubw 2)
    exact le_trans (Nat.pow_le_pow_right (by decide) hsq) hsz
  · have hsz := bsw_dag_width_to_size hw_func π
    have hcw : cnfWidth (kColorFuncCNF G k) ≤ k := cnfWidth_kColorFuncCNF_le G hk
    have hsubw : w - k ≤ w - cnfWidth (kColorFuncCNF G k) := Nat.sub_le_sub_left hcw w
    have hsq : (w - k) ^ 2 / (8 * (n * k)) ≤
        (w - cnfWidth (kColorFuncCNF G k)) ^ 2 / (8 * (n * k)) :=
      Nat.div_le_div_right (Nat.pow_le_pow_left hsubw 2)
    exact le_trans (Nat.pow_le_pow_right (by decide) hsq) hsz
  · have hts := bsw_tree_width_to_size hw_tree t
    have hcw : cnfWidth (kColorCNF G k) ≤ k := cnfWidth_kColorCNF_le G hk
    have hsubw : w - k ≤ w - cnfWidth (kColorCNF G k) := Nat.sub_le_sub_left hcw w
    have hpow : 2 ^ (w - k) ≤ 2 ^ (w - cnfWidth (kColorCNF G k)) :=
      Nat.pow_le_pow_right (by decide) hsubw
    exact ⟨le_trans hpow hts.1, le_trans hpow hts.2.1⟩

/-- Explicit linear-radius `5/4`-subcritical exponential lower-bound theorem for a single graph
`G : SimpleGraphSpec n` (`k ≥ 3`, subcritical radius `s` with `n / C_s ≤ s` and
`48 * k * C_s ≤ n`): width `≥ n / (24 * C_s)`, `TreeRes` size `≥ 2 ^ (n / (48 * C_s))`, and
`DAGRes` size `≥ 2 ^ (n / (73728 * k * C_s ^ 2))` for both `kColorCNF G k` and
`kColorFuncCNF G k`. -/
theorem bcmm_linear_5_4_exp_lb_single {n k C_s s : Nat} (G : SimpleGraphSpec n)
    (hk : 3 ≤ k) (hCs : 1 ≤ C_s) (hs_ge : n / C_s ≤ s) (hn : 48 * k * C_s ≤ n)
    (hsp : IsSubcriticalEdgeSparse G s 5 4) :
    (∀ π : DAGResProof (kColorCNF G k),
      n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
    (∀ π : DAGResProof (kColorFuncCNF G k),
      n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
    (∀ t : TreeResProof (kColorCNF G k),
      n / (24 * C_s) ≤ treeResWidth t.tree ∧
      2 ^ (n / (48 * C_s)) ≤ t.tree.leaves ∧
      2 ^ (n / (48 * C_s)) ≤ t.tree.size) := by
  have hs4 : 4 ≤ s := by
    have h1 : 48 * k ≤ n / C_s := by
      rw [Nat.le_div_iff_mul_le hCs]
      simpa [Nat.mul_assoc] using hn
    omega
  have hsub := (subcriticalEdgeSparse_5_4_to_subcriticalKColorable hk hsp).2
  have hmain := bcmm_kcolor_width_and_size_lb G (by omega) hs4 (by omega) hsub
  set w : Nat := ((2 * k - 5) * (s / 2 + 1)) / (2 * k)
  have h6le : (s / 2 + 1) / 6 ≤ w := by
    dsimp only [w]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]
    have h6 : 6 * ((s / 2 + 1) / 6) ≤ s / 2 + 1 := Nat.mul_div_le (s / 2 + 1) 6
    have h2k : 2 * k ≤ 6 * (2 * k - 5) := by omega
    calc ((s / 2 + 1) / 6) * (2 * k)
        ≤ ((s / 2 + 1) / 6) * (6 * (2 * k - 5)) := Nat.mul_le_mul_left _ h2k
      _ = (6 * ((s / 2 + 1) / 6)) * (2 * k - 5) := by ring
      _ ≤ (s / 2 + 1) * (2 * k - 5) := Nat.mul_le_mul_right _ h6
      _ = (2 * k - 5) * (s / 2 + 1) := by ring
  have hw_lb : n / (24 * C_s) ≤ w := by
    have h1 : n / (24 * C_s) ≤ (s / 2 + 1) / 6 := by
      have hdiv1 : n / (24 * C_s) = (n / C_s) / 24 := by
        rw [Nat.mul_comm 24 C_s, Nat.div_div_eq_div_mul]
      rw [hdiv1]
      have hdiv2 : (n / C_s) / 24 ≤ s / 24 := Nat.div_le_div_right hs_ge
      have h24 : s / 24 ≤ (s / 2 + 1) / 6 := by omega
      exact le_trans hdiv2 h24
    exact le_trans h1 h6le
  have hk_le_half : k ≤ n / (48 * C_s) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 48 * C_s)]
    have : k * (48 * C_s) = 48 * k * C_s := by ring
    omega
  have hwk_lb : n / (48 * C_s) ≤ w - k := by
    have h2 : 2 * (n / (48 * C_s)) ≤ n / (24 * C_s) := by
      have : 48 * C_s = (24 * C_s) * 2 := by ring
      rw [this, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le (n / (24 * C_s)) 2
    omega
  have hsq_lb : n / (73728 * k * C_s ^ 2) ≤ (w - k) ^ 2 / (8 * (n * k)) := by
    have hden_pos : 0 < 8 * (n * k) := by
      have hn1 : 1 ≤ n := by
        have : 1 ≤ 48 * k * C_s := Nat.mul_pos (by omega) hCs
        omega
      exact Nat.mul_pos (by omega) (Nat.mul_pos hn1 (by omega))
    rw [Nat.le_div_iff_mul_le hden_pos]
    set q : Nat := n / (48 * C_s)
    have hq_pos : 1 ≤ q := by omega
    have hq_upper : n < (q + 1) * (48 * C_s) := by
      dsimp only [q]
      have h := Nat.lt_div_mul_add (a := n) (b := 48 * C_s) (by omega)
      linarith
    have hq_le_2q : q + 1 ≤ 2 * q := by omega
    have hn_le : n ≤ 96 * C_s * q := by
      calc n ≤ (q + 1) * (48 * C_s) := hq_upper.le
        _ ≤ (2 * q) * (48 * C_s) := Nat.mul_le_mul_right _ hq_le_2q
        _ = 96 * C_s * q := by ring
    have hmul_le : (n / (73728 * k * C_s ^ 2)) * (73728 * k * C_s ^ 2) ≤ n := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le n (73728 * k * C_s ^ 2)
    have hstep : (n / (73728 * k * C_s ^ 2)) * (8 * (n * k)) ≤ q ^ 2 := by
      have hcs2_pos : 0 < 9216 * C_s ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos hCs)
      have hscaled : (n / (73728 * k * C_s ^ 2)) * (8 * (n * k)) * (9216 * C_s ^ 2) ≤
          q ^ 2 * (9216 * C_s ^ 2) := by
        calc (n / (73728 * k * C_s ^ 2)) * (8 * (n * k)) * (9216 * C_s ^ 2)
            = ((n / (73728 * k * C_s ^ 2)) * (73728 * k * C_s ^ 2)) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hmul_le
          _ ≤ (96 * C_s * q) * (96 * C_s * q) := Nat.mul_le_mul hn_le hn_le
          _ = q ^ 2 * (9216 * C_s ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_right hscaled hcs2_pos
    exact le_trans hstep (Nat.pow_le_pow_left hwk_lb 2)
  refine ⟨fun π => ⟨le_trans hw_lb (hmain.1 π).1,
      le_trans (Nat.pow_le_pow_right (by decide) hsq_lb) (hmain.1 π).2⟩,
    fun π => ⟨le_trans hw_lb (hmain.2.1 π).1,
      le_trans (Nat.pow_le_pow_right (by decide) hsq_lb) (hmain.2.1 π).2⟩,
    fun t => ⟨le_trans hw_lb (hmain.2.2 t).1,
      le_trans (Nat.pow_le_pow_right (by decide) hwk_lb) (hmain.2.2 t).2.1,
      le_trans (Nat.pow_le_pow_right (by decide) hwk_lb) (hmain.2.2 t).2.2⟩⟩

/-- **BCMM Exponential `DAGRes`, `TreeRes`, & `CDCL + Restarts` Lower Bounds for Sparse Families
(`bcmm_sparse_family_exp_dagRes_and_cdcl_lb`):**
for any fixed `k ≥ 3`, `Δ ≥ 1`, `C_s ≥ 1`, and any graph family `G_fam : (n : Nat) → SimpleGraphSpec n`
that is linearly edge-sparse (`edgeCount (G_fam n) ≤ Δ * n`) and `(n / C_s, 5, 4)`-subcritical
for all `n ≥ n₀`:
1. Every `DAGResProof` of `kColorCNF (G_fam n) k` or `kColorFuncCNF (G_fam n) k` requires width
   `≥ n / (24 * C_s)` and size `≥ 2 ^ (n / (73728 * k * C_s ^ 2))`;
2. Every `TreeResProof` of `kColorCNF (G_fam n) k` requires size `≥ 2 ^ (n / (48 * C_s))`;
3. Every `CDCL + Restarts` refutation (`CDCLRefutation (kColorCNF (G_fam n) k)`) requires
   exponential size `≥ 2 ^ (n / C)` for an explicit constant `C ≥ 1` and all `n ≥ C`. -/
theorem bcmm_sparse_family_exp_dagRes_and_cdcl_lb {k Δ C_s n₀ : Nat}
    (hk : 3 ≤ k) (hCs : 1 ≤ C_s)
    (G_fam : (n : Nat) → SimpleGraphSpec n)
    (hedge : ∀ n : Nat, edgeCount (G_fam n) ≤ Δ * n)
    (hsparse : ∀ n : Nat, n₀ ≤ n → IsSubcriticalEdgeSparse (G_fam n) (n / C_s) 5 4) :
    (∀ n : Nat, max n₀ (48 * k * C_s) ≤ n →
      (∀ π : DAGResProof (kColorCNF (G_fam n) k),
        n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (kColorFuncCNF (G_fam n) k),
        n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
      (∀ t : TreeResProof (kColorCNF (G_fam n) k),
        n / (24 * C_s) ≤ treeResWidth t.tree ∧ 2 ^ (n / (48 * C_s)) ≤ t.tree.size)) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ∀ π : CDCLRefutation (kColorCNF (G_fam n) k), 2 ^ (n / C) ≤ π.size) := by
  have hmain : ∀ n : Nat, max n₀ (48 * k * C_s) ≤ n →
      (∀ π : DAGResProof (kColorCNF (G_fam n) k),
        n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (kColorFuncCNF (G_fam n) k),
        n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
      (∀ t : TreeResProof (kColorCNF (G_fam n) k),
        n / (24 * C_s) ≤ treeResWidth t.tree ∧ 2 ^ (n / (48 * C_s)) ≤ t.tree.size) := by
    intro n hn
    have h1 := bcmm_linear_5_4_exp_lb_single (G_fam n) hk hCs (Nat.le_refl _)
      (le_trans (le_max_right _ _) hn) (hsparse n (le_trans (le_max_left _ _) hn))
    exact ⟨h1.1, h1.2.1, fun t => ⟨(h1.2.2 t).1, (h1.2.2 t).2.2⟩⟩
  refine ⟨hmain, ?_⟩
  let C_sz : Nat := 73728 * k * C_s ^ 2
  have hCsz_pos : 1 ≤ C_sz := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos hCs)
  let C_lb : Nat := max (max n₀ (48 * k * C_s)) C_sz
  have hClb_pos : 1 ≤ C_lb := le_trans hCsz_pos (le_max_right _ _)
  have hV : ∀ n : Nat, n * k ≤ k * (n + 2) := fun n => by
    calc n * k = k * n := Nat.mul_comm n k
      _ ≤ k * (n + 2) := Nat.mul_le_mul_left k (by omega)
  have hcs : ∀ n : Nat, cnfSize (kColorCNF (G_fam n) k) ≤ ((k + 1) + Δ * k * 3) * (n + 2) := by
    intro n
    have h1 := cnfSize_kColorCNF_le (G_fam n) (k := k)
    have h2 : edgeCount (G_fam n) * k * 3 ≤ (Δ * n) * k * 3 :=
      Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right k (hedge n))
    have h3 : n * (k + 1) + (Δ * n) * k * 3 = ((k + 1) + Δ * k * 3) * n := by ring
    have h4 : ((k + 1) + Δ * k * 3) * n ≤ ((k + 1) + Δ * k * 3) * (n + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hdag_lb : ∀ n : Nat, C_lb ≤ n →
      ∀ π' : dagResSystem.Proof (kColorCNF (G_fam n) k),
        2 ^ (n / C_lb) ≤ dagResSystem.size π' := by
    intro n hn π'
    have hdiv : n / C_lb ≤ n / C_sz := Nat.div_le_div_left (le_max_right _ _) hCsz_pos
    have hbound := ((hmain n (le_trans (le_max_left _ _) hn)).1 π').2
    exact le_trans (Nat.pow_le_pow_right (by decide) hdiv) hbound
  exact exp_lb_of_pSimulates cdcl_equiv_dagRes.2 (fun n => n * k)
    (fun n => kColorCNF (G_fam n) k) (C_v := k) (C_s := (k + 1) + Δ * k * 3)
    (C_lb := C_lb) hClb_pos hV hcs hdag_lb

end PNP.BCMMSubcriticalColoringWidthLB
