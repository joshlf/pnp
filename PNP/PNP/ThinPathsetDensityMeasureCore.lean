/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thin Pathsets, Projection Density `μ_S(A)`, and Smallness Invariants

This module develops the pattern-graph and pathset density layer of Benjamin Rossman's
*Formulas versus Circuits for Small Distance Connectivity* (*STOC 2014*, pp. 203–212,
`doi:10.1145/2591796.2591828`; *SIAM J. Comput.* 47(5):1986–2028, 2018,
`doi:10.1137/15m1027310`).

1. **Pattern Graphs & Component Calculus (Section 1):**
   - A `PatternGraph k` is a subset of edges of the directed path `P_k` on `k + 1` vertices
     (no isolated vertices). Its vertex set is `verts G`, its component count is
     `compCount G = verts.card - G.card`, and its longest path length is `longestPath G`.
   - Proves the exact bijection between connected components and left endpoints (`leftEnds`),
     component-count additivity across `G`-respecting partitions (`compCount_add_compl`),
     the away-restriction `awayVerts` (`G ⊖ T`), the three-way component covering inequality
     (`compCount_le_three_way`), and the pigeonhole bound `G.card ≤ G.compCount * G.longestPath`.

2. **Cylinder Pathsets, Projections, Restrictions, and Density `μ_S` (Section 2):**
   - Represents a `G`-pathset as a `G.verts`-supported cylinder `CylPathset k W` inside
     `Fin (k + 1) → Fin W`. Joins are intersections (`A ∩ B`), unions are `A ∪ B`,
     projections `proj S A` recover Rossman's `π_S(A)`, fiber restrictions `restrict S z A`
     recover `A|_z^S`, and `condDensity S A` is `μ_S(A) = max_z δ(A|_z^S)`.
   - Proves exact Fubini averaging via the coordinate-swap involution (`sum_restrict_card`),
     anti-monotonicity of `μ_S` in `S` (`condDensity_anti`), sub-additivity
     (`condDensity_union_le`), the join-density inequality (`density_inter_le_mul_condDensity`),
     and the three-factor split bound (`density_inter_split`).

3. **Smallness (`IsSmall`) & Preservation Under Joins and Restrictions (Section 3):**
   - `IsSmall m G A` enforces `μ_S(A) ≤ m⁻¹ ^ compCount (G.restrict S)` across every
     `G`-respecting vertex set `S`.
   - Proves monotonicity (`isSmall_mono`), preservation under joins (`isSmall_inter`), and
     preservation under `G`-respecting fiber restrictions (`isSmall_restrict`).

4. **Concrete `L = 4, W = 3` Latin-Square Witness & Product-Measure Concentration (Section 4):**
   - Exhibits `latinOA = {(i, j, i + j) : i, j ∈ Fin 3}` of size `9` in `[3]^3`, verifies by
     `decide` that every `2`-coordinate slice has size `1` and that `3` shifts cover all `27`
     triples, and computes its exact cylinder density `1 / 3` and `1`-coordinate `μ_S = 1 / 3`.
   - Defines layered-graph edge encoding `edgeIdx`, product probability `prodProb`, canonical
     slices `canonSlice`, and critical pathsets `IsCritical`, and proves the Chebyshev
     second-moment concentration lemma `critical_chebyshev_conc` (Rossman Lemma 7.2 over `ℚ`).

5. **Random Layered Graphs, Vertex Degrees, and `Γ`-Independent Paths (Section 5):**
   - Defines vertex incidence `incidentEdges`, degree `vertexDeg`, layered reachability
     `LayeredReach`, and `Γ`-independence `IsGammaIndep`.
   - Proves the degree-bounded reachability bound (`card_reachable_le_pow_deg`), the density
     lower bound for `Γ`-independent `s-t` paths (`gammaIndep_density_ge`, Rossman Claim 6.5),
     and the random layered graph bad-event probability bound (`bad_gamma_prob_le`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ThinPathsetDensityMeasureCore

open scoped BigOperators

/-! ## Section 1: Pattern Graphs, Components, and `G`-Respecting Restrictions -/

/-- A pattern graph on the `k`-edge directed path `P_k`: a subset of edges `Fin k`, representing
the subgraph with no isolated vertices whose edges are `(i, i + 1)` for `i ∈ G`. -/
abbrev PatternGraph (k : Nat) := Finset (Fin k)

/-- The complete `k`-edge path graph `P_k`. -/
def PatternGraph.full (k : Nat) : PatternGraph k := Finset.univ

/-- The vertex set `V_G ⊆ Fin (k + 1)` of a pattern graph `G` (endpoints of edges in `G`). -/
def PatternGraph.verts {k : Nat} (G : PatternGraph k) : Finset (Fin (k + 1)) :=
  G.biUnion fun i => {i.castSucc, i.succ}

/-- Membership characterization for `PatternGraph.verts`. -/
theorem mem_verts_iff {k : Nat} {G : PatternGraph k} {v : Fin (k + 1)} :
    v ∈ G.verts ↔ ∃ i ∈ G, v = i.castSucc ∨ v = i.succ := by
  simp only [PatternGraph.verts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

/-- Vertex sets are monotone in the edge set. -/
theorem verts_mono {k : Nat} {G H : PatternGraph k} (h : G ⊆ H) : G.verts ⊆ H.verts := by
  intro v hv
  obtain ⟨i, hi, hvi⟩ := mem_verts_iff.mp hv
  exact mem_verts_iff.mpr ⟨i, h hi, hvi⟩

/-- The empty pattern graph has no vertices. -/
@[simp] theorem verts_empty {k : Nat} : (∅ : PatternGraph k).verts = ∅ := by
  simp [PatternGraph.verts]

/-- A single edge `{i}` has vertex set `{i.castSucc, i.succ}`. -/
@[simp] theorem verts_singleton {k : Nat} (i : Fin k) :
    ({i} : PatternGraph k).verts = {i.castSucc, i.succ} := by
  simp [PatternGraph.verts]

/-- Vertex set of a union of pattern graphs is the union of their vertex sets. -/
theorem verts_union {k : Nat} (G H : PatternGraph k) :
    (G ∪ H).verts = G.verts ∪ H.verts := by
  ext v
  simp only [mem_verts_iff, Finset.mem_union]
  constructor
  · rintro ⟨i, hi | hi, hvi⟩
    · exact Or.inl ⟨i, hi, hvi⟩
    · exact Or.inr ⟨i, hi, hvi⟩
  · rintro (⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩)
    · exact ⟨i, Or.inl hi, hvi⟩
    · exact ⟨i, Or.inr hi, hvi⟩

/-- Every vertex of `P_k` belongs to `verts (full k)` when `1 ≤ k`. -/
theorem verts_full {k : Nat} (hk : 1 ≤ k) :
    (PatternGraph.full k).verts = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true, mem_verts_iff, PatternGraph.full]
  by_cases hv : v.val < k
  · exact ⟨⟨v.val, hv⟩, trivial, Or.inl (Fin.ext rfl)⟩
  · have hvk : v.val = k := by omega
    refine ⟨⟨k - 1, by omega⟩, trivial, Or.inr ?_⟩
    exact Fin.ext (by simp [Fin.succ]; omega)

/-- The set of right endpoints `{i.succ : i ∈ G}` of edges in `G`. -/
def PatternGraph.rightEnds {k : Nat} (G : PatternGraph k) : Finset (Fin (k + 1)) :=
  G.image Fin.succ

/-- The set of left endpoints of connected components of `G`: vertices in `V_G` that are not the
right endpoint of any edge in `G`. -/
def PatternGraph.leftEnds {k : Nat} (G : PatternGraph k) : Finset (Fin (k + 1)) :=
  G.verts \ G.rightEnds

/-- Every right endpoint of an edge in `G` belongs to `G.verts`. -/
theorem rightEnds_subset_verts {k : Nat} (G : PatternGraph k) :
    G.rightEnds ⊆ G.verts := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
  exact mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩

/-- `rightEnds G` has the same cardinality as `G`. -/
theorem card_rightEnds {k : Nat} (G : PatternGraph k) : G.rightEnds.card = G.card :=
  Finset.card_image_of_injective G (fun _ _ h => Fin.succ_injective _ h)

/-- Number of connected components of a pattern graph: `c(G) = |V_G| - |E_G|`. -/
def PatternGraph.compCount {k : Nat} (G : PatternGraph k) : Nat :=
  G.verts.card - G.card

/-- `|E_G| ≤ |V_G|` for every pattern graph `G`. -/
theorem card_le_verts_card {k : Nat} (G : PatternGraph k) : G.card ≤ G.verts.card := by
  rw [← card_rightEnds]
  exact Finset.card_le_card (rightEnds_subset_verts G)

/-- Exact identity `compCount G = (leftEnds G).card`. -/
theorem compCount_eq_card_leftEnds {k : Nat} (G : PatternGraph k) :
    G.compCount = G.leftEnds.card := by
  rw [PatternGraph.compCount, PatternGraph.leftEnds,
    Finset.card_sdiff_of_subset (rightEnds_subset_verts G), card_rightEnds]

/-- The empty pattern graph has `0` components. -/
@[simp] theorem compCount_empty {k : Nat} : (∅ : PatternGraph k).compCount = 0 := by
  simp [PatternGraph.compCount]

/-- A single-edge pattern graph has `1` component. -/
@[simp] theorem compCount_singleton {k : Nat} (i : Fin k) :
    ({i} : PatternGraph k).compCount = 1 := by
  have hne : i.castSucc ≠ i.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  simp [PatternGraph.compCount, Finset.card_pair hne]

/-- The full path `P_k` (`k ≥ 1`) has `1` component. -/
theorem compCount_full {k : Nat} (hk : 1 ≤ k) : (PatternGraph.full k).compCount = 1 := by
  rw [PatternGraph.compCount, verts_full hk, Finset.card_univ, Fintype.card_fin]
  simp [PatternGraph.full]

/-- Membership characterization for `leftEnds G`. -/
theorem mem_leftEnds_iff {k : Nat} {G : PatternGraph k} {v : Fin (k + 1)} :
    v ∈ G.leftEnds ↔
      (∃ i ∈ G, i.castSucc = v) ∧ ∀ i ∈ G, i.succ ≠ v := by
  simp only [PatternGraph.leftEnds, Finset.mem_sdiff, mem_verts_iff, PatternGraph.rightEnds,
    Finset.mem_image, not_exists, not_and]
  constructor
  · rintro ⟨⟨i, hi, rfl | rfl⟩, hno⟩
    · exact ⟨⟨i, hi, rfl⟩, hno⟩
    · exact absurd rfl (hno i hi)
  · rintro ⟨⟨i, hi, rfl⟩, hno⟩
    exact ⟨⟨i, hi, Or.inl rfl⟩, hno⟩

/-- Every nonempty pattern graph has at least one left endpoint (its minimum vertex). -/
theorem leftEnds_nonempty_of_nonempty {k : Nat} {G : PatternGraph k} (hG : G.Nonempty) :
    G.leftEnds.Nonempty := by
  have hv : G.verts.Nonempty := by
    obtain ⟨i, hi⟩ := hG
    exact ⟨i.castSucc, mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩⟩
  refine ⟨G.verts.min' hv, ?_⟩
  rw [PatternGraph.leftEnds, Finset.mem_sdiff]
  refine ⟨Finset.min'_mem _ hv, ?_⟩
  intro hmem
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
  have hcast : i.castSucc ∈ G.verts := mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩
  have hle := Finset.min'_le G.verts i.castSucc hcast
  rw [← heq] at hle
  have hval : i.val + 1 ≤ i.val := hle
  omega

/-- Every nonempty pattern graph has at least `1` component. -/
theorem compCount_pos_of_nonempty {k : Nat} {G : PatternGraph k} (hG : G.Nonempty) :
    1 ≤ G.compCount := by
  rw [compCount_eq_card_leftEnds]
  exact Finset.card_pos.mpr (leftEnds_nonempty_of_nonempty hG)

/-- Two vertices `u, v ∈ G.verts` lie in the same connected component of `G` iff every edge
strictly between `min u v` and `max u v` belongs to `G`. -/
def PathConnected {k : Nat} (G : PatternGraph k) (u v : Fin (k + 1)) : Prop :=
  u ∈ G.verts ∧ v ∈ G.verts ∧
    ∀ i : Fin k, min u.val v.val ≤ i.val → i.val < max u.val v.val → i ∈ G

instance instDecidablePathConnected {k : Nat} (G : PatternGraph k) (u v : Fin (k + 1)) :
    Decidable (PathConnected G u v) := by
  unfold PathConnected
  infer_instance

/-- `PathConnected G` is reflexive on `G.verts`. -/
theorem pathConnected_refl {k : Nat} {G : PatternGraph k} {v : Fin (k + 1)} (hv : v ∈ G.verts) :
    PathConnected G v v :=
  ⟨hv, hv, fun _ h1 h2 => by omega⟩

/-- `PathConnected G` is symmetric. -/
theorem pathConnected_symm {k : Nat} {G : PatternGraph k} {u v : Fin (k + 1)}
    (h : PathConnected G u v) : PathConnected G v u := by
  refine ⟨h.2.1, h.1, fun i h1 h2 => h.2.2 i ?_ ?_⟩ <;> omega

/-- `PathConnected G` is transitive. -/
theorem pathConnected_trans {k : Nat} {G : PatternGraph k} {u v w : Fin (k + 1)}
    (h1 : PathConnected G u v) (h2 : PathConnected G v w) : PathConnected G u w := by
  refine ⟨h1.1, h2.2.1, fun i hlo hhi => ?_⟩
  by_cases hv : i.val < v.val
  · by_cases hu : u.val ≤ i.val
    · exact h1.2.2 i (by omega) (by omega)
    · exact h2.2.2 i (by omega) (by omega)
  · by_cases hw : i.val < w.val
    · exact h2.2.2 i (by omega) (by omega)
    · exact h1.2.2 i (by omega) (by omega)

/-- Adjacent endpoints of an edge in `G` are `PathConnected G`. -/
theorem pathConnected_edge {k : Nat} {G : PatternGraph k} {i : Fin k} (hi : i ∈ G) :
    PathConnected G i.castSucc i.succ := by
  refine ⟨mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩, mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩,
    fun j hlo hhi => ?_⟩
  have hji : j = i := Fin.ext (by simp [Fin.castSucc, Fin.succ] at hlo hhi; omega)
  exact hji ▸ hi

/-- `PathConnected` is monotone in the pattern graph `G`. -/
theorem pathConnected_mono {k : Nat} {G H : PatternGraph k} (hGH : G ⊆ H) {u v : Fin (k + 1)}
    (h : PathConnected G u v) : PathConnected H u v :=
  ⟨verts_mono hGH h.1, verts_mono hGH h.2.1, fun i h1 h2 => hGH (h.2.2 i h1 h2)⟩

/-- Every vertex `v ∈ G.verts` has a unique connected-component left endpoint `u ∈ G.leftEnds`
with `PathConnected G u v`. -/
theorem exists_unique_leftEnd {k : Nat} {G : PatternGraph k} {v : Fin (k + 1)}
    (hv : v ∈ G.verts) :
    ∃ u ∈ G.leftEnds, PathConnected G u v ∧ ∀ u' ∈ G.leftEnds, PathConnected G u' v → u' = u := by
  let C := G.verts.filter (fun w => PathConnected G w v)
  have hC : C.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, pathConnected_refl hv⟩⟩
  let u := C.min' hC
  have huC : u ∈ C := Finset.min'_mem C hC
  have huV : u ∈ G.verts := (Finset.mem_filter.mp huC).1
  have huP : PathConnected G u v := (Finset.mem_filter.mp huC).2
  have huL : u ∈ G.leftEnds := by
    rw [PatternGraph.leftEnds, Finset.mem_sdiff]
    refine ⟨huV, fun hmem => ?_⟩
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    have hci : i.castSucc ∈ C := Finset.mem_filter.mpr
      ⟨mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩,
        pathConnected_trans (heq ▸ pathConnected_edge hi) huP⟩
    have hle := Finset.min'_le C i.castSucc hci
    have hval : i.val + 1 ≤ i.val := by
      have : u.val = i.val + 1 := by rw [← heq]; rfl
      exact this ▸ hle
    omega
  refine ⟨u, huL, huP, fun u' hu'L hu'P => ?_⟩
  have hu'C : u' ∈ C := Finset.mem_filter.mpr ⟨hu'P.1, hu'P⟩
  have hle : u.val ≤ u'.val := Finset.min'_le C u' hu'C
  by_contra hne
  have hlt : u.val < u'.val := by
    have : u.val ≠ u'.val := fun h => hne (Fin.ext h.symm)
    omega
  have hconn := pathConnected_trans huP (pathConnected_symm hu'P)
  have hu'_lt : u'.val < k + 1 := u'.isLt
  let j : Fin k := ⟨u'.val - 1, by omega⟩
  have hjG : j ∈ G := hconn.2.2 j (by dsimp [j]; omega) (by dsimp [j]; omega)
  have hjs : j.succ = u' := Fin.ext (by dsimp [j, Fin.succ]; omega)
  exact (mem_leftEnds_iff.mp hu'L).2 j hjG hjs

/-- A vertex subset `S ⊆ Fin (k + 1)` is `G`-respecting if `V_G ∩ S` is a union of connected
components of `G` (equivalently, no edge of `G` crosses between `S` and `Sᶜ`). -/
def IsRespecting {k : Nat} (G : PatternGraph k) (S : Finset (Fin (k + 1))) : Prop :=
  ∀ i ∈ G, (i.castSucc ∈ S ↔ i.succ ∈ S)

instance instDecidableIsRespecting {k : Nat} (G : PatternGraph k) (S : Finset (Fin (k + 1))) :
    Decidable (IsRespecting G S) := by
  unfold IsRespecting
  infer_instance

/-- Restriction of a pattern graph `G` to the edges with both endpoints in `S`. -/
def PatternGraph.restrict {k : Nat} (G : PatternGraph k) (S : Finset (Fin (k + 1))) :
    PatternGraph k :=
  G.filter fun i => i.castSucc ∈ S ∧ i.succ ∈ S

/-- Complement preserves `IsRespecting`. -/
theorem isRespecting_compl {k : Nat} {G : PatternGraph k} {S : Finset (Fin (k + 1))}
    (h : IsRespecting G S) : IsRespecting G Sᶜ := by
  intro i hi
  simp only [Finset.mem_compl, h i hi]

/-- `IsRespecting` is inherited by subgraphs. -/
theorem isRespecting_of_subset {k : Nat} {G H : PatternGraph k} {S : Finset (Fin (k + 1))}
    (hGH : G ⊆ H) (h : IsRespecting H S) : IsRespecting G S :=
  fun i hi => h i (hGH hi)

/-- `IsRespecting` for a union equals `IsRespecting` for both pieces. -/
theorem isRespecting_union_iff {k : Nat} {G H : PatternGraph k} {S : Finset (Fin (k + 1))} :
    IsRespecting (G ∪ H) S ↔ IsRespecting G S ∧ IsRespecting H S := by
  simp only [IsRespecting, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i (hi | hi)
    · exact h1 i hi
    · exact h2 i hi

/-- `Finset.univ` is respecting for every pattern graph. -/
theorem isRespecting_univ {k : Nat} (G : PatternGraph k) : IsRespecting G Finset.univ :=
  fun _ _ => by simp

/-- `∅` is respecting for every pattern graph. -/
theorem isRespecting_empty {k : Nat} (G : PatternGraph k) : IsRespecting G ∅ :=
  fun _ _ => by simp

/-- `G.restrict S` is a subset of `G`. -/
theorem restrict_subset {k : Nat} (G : PatternGraph k) (S : Finset (Fin (k + 1))) :
    G.restrict S ⊆ G :=
  Finset.filter_subset _ _

/-- Restriction distributes over union of pattern graphs. -/
theorem patternGraph_restrict_union {k : Nat} (G H : PatternGraph k) (S : Finset (Fin (k + 1))) :
    (G ∪ H).restrict S = G.restrict S ∪ H.restrict S := by
  ext i
  simp only [PatternGraph.restrict, Finset.mem_filter, Finset.mem_union]
  tauto

/-- `PathConnected` vertices agree on membership in any `G`-respecting set `S`. -/
theorem pathConnected_mem_iff_of_respecting {k : Nat} {G : PatternGraph k}
    {S : Finset (Fin (k + 1))} (hS : IsRespecting G S) {u v : Fin (k + 1)}
    (h : PathConnected G u v) : u ∈ S ↔ v ∈ S := by
  suffices aux : ∀ a b : Nat, (ha : a < k + 1) → (hb : b < k + 1) → a ≤ b →
      (∀ i : Fin k, a ≤ i.val → i.val < b → i ∈ G) →
      ((⟨a, ha⟩ : Fin (k + 1)) ∈ S ↔ (⟨b, hb⟩ : Fin (k + 1)) ∈ S) by
    by_cases huv : u.val ≤ v.val
    · exact aux u.val v.val u.isLt v.isLt huv (fun i h1 h2 => h.2.2 i (by omega) (by omega))
    · exact (aux v.val u.val v.isLt u.isLt (by omega)
        (fun i h1 h2 => h.2.2 i (by omega) (by omega))).symm
  intro a b ha hb hab hpath
  induction b, hab using Nat.le_induction with
  | base => exact Iff.rfl
  | succ b hle ih =>
      have hb' : b < k + 1 := by omega
      have h1 := ih hb' (fun i hi1 hi2 => hpath i hi1 (by omega))
      have hb_lt : b < k := by omega
      have h2 := hS ⟨b, hb_lt⟩ (hpath ⟨b, hb_lt⟩ hle (by simp))
      exact h1.trans h2

/-- When `S` is `G`-respecting, the vertices of `G.restrict S` are exactly `G.verts ∩ S`. -/
theorem verts_restrict_of_respecting {k : Nat} {G : PatternGraph k} {S : Finset (Fin (k + 1))}
    (hS : IsRespecting G S) : (G.restrict S).verts = G.verts ∩ S := by
  ext v
  simp only [mem_verts_iff, Finset.mem_inter, PatternGraph.restrict, Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, h1, h2⟩, rfl | rfl⟩
    · exact ⟨⟨i, hi, Or.inl rfl⟩, h1⟩
    · exact ⟨⟨i, hi, Or.inr rfl⟩, h2⟩
  · rintro ⟨⟨i, hi, rfl | rfl⟩, hvS⟩
    · exact ⟨i, ⟨hi, hvS, (hS i hi).mp hvS⟩, Or.inl rfl⟩
    · exact ⟨i, ⟨hi, (hS i hi).mpr hvS, hvS⟩, Or.inr rfl⟩

/-- When `S` is `G`-respecting, `leftEnds (G.restrict S) = (leftEnds G).filter (· ∈ S)`. -/
theorem leftEnds_restrict_of_respecting {k : Nat} {G : PatternGraph k}
    {S : Finset (Fin (k + 1))} (hS : IsRespecting G S) :
    (G.restrict S).leftEnds = G.leftEnds.filter (· ∈ S) := by
  ext v
  simp only [mem_leftEnds_iff, Finset.mem_filter, PatternGraph.restrict]
  constructor
  · rintro ⟨⟨i, ⟨hi, h1, _⟩, rfl⟩, hno⟩
    refine ⟨⟨⟨i, hi, rfl⟩, fun j hj hjs => ?_⟩, h1⟩
    have hj2 : j.succ ∈ S := hjs.symm ▸ h1
    exact hno j ⟨hj, (hS j hj).mpr hj2, hj2⟩ hjs
  · rintro ⟨⟨⟨i, hi, rfl⟩, hno⟩, hvS⟩
    exact ⟨⟨i, ⟨hi, hvS, (hS i hi).mp hvS⟩, rfl⟩, fun j ⟨hj, _, _⟩ hjs => hno j hj hjs⟩

/-- Component-count additivity across any `G`-respecting partition `(S, Sᶜ)`. -/
theorem compCount_add_compl {k : Nat} {G : PatternGraph k} {S : Finset (Fin (k + 1))}
    (hS : IsRespecting G S) :
    G.compCount = (G.restrict S).compCount + (G.restrict Sᶜ).compCount := by
  rw [compCount_eq_card_leftEnds, compCount_eq_card_leftEnds, compCount_eq_card_leftEnds,
    leftEnds_restrict_of_respecting hS, leftEnds_restrict_of_respecting (isRespecting_compl hS)]
  have hcompl : G.leftEnds.filter (· ∈ Sᶜ) = G.leftEnds.filter (fun v => ¬ v ∈ S) := by
    ext v; simp
  rw [hcompl, Finset.card_filter_add_card_filter_not]

/-- The maximal `G`-respecting vertex set disjoint from `T`: all vertices of `G` whose
connected component in `G` does not meet `T`. -/
def awayVerts {k : Nat} (G : PatternGraph k) (T : Finset (Fin (k + 1))) :
    Finset (Fin (k + 1)) :=
  G.verts.filter fun u => ∀ w ∈ T, ¬ PathConnected G u w

/-- `awayVerts G T` is disjoint from `T`. -/
theorem awayVerts_disjoint {k : Nat} (G : PatternGraph k) (T : Finset (Fin (k + 1))) :
    Disjoint (awayVerts G T) T := by
  rw [Finset.disjoint_left]
  intro u hu huT
  have h := (Finset.mem_filter.mp hu).2 u huT
  exact h (pathConnected_refl (Finset.mem_filter.mp hu).1)

/-- `awayVerts G T` is `G`-respecting. -/
theorem isRespecting_awayVerts {k : Nat} (G : PatternGraph k) (T : Finset (Fin (k + 1))) :
    IsRespecting G (awayVerts G T) := by
  intro i hi
  simp only [awayVerts, Finset.mem_filter]
  have h1 : i.castSucc ∈ G.verts := mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩
  have h2 : i.succ ∈ G.verts := mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩
  have he := pathConnected_edge hi
  constructor
  · rintro ⟨_, hno⟩
    exact ⟨h2, fun w hw hpc => hno w hw (pathConnected_trans he hpc)⟩
  · rintro ⟨_, hno⟩
    exact ⟨h1, fun w hw hpc => hno w hw (pathConnected_trans (pathConnected_symm he) hpc)⟩

/-- Restriction of `G` away from a vertex set `T` (`G ⊖ T`). -/
def PatternGraph.away {k : Nat} (G : PatternGraph k) (T : Finset (Fin (k + 1))) :
    PatternGraph k :=
  G.restrict (awayVerts G T)

/-- Vertices of `G.away T` equal `awayVerts G T`. -/
theorem verts_away {k : Nat} (G : PatternGraph k) (T : Finset (Fin (k + 1))) :
    (G.away T).verts = awayVerts G T := by
  rw [PatternGraph.away, verts_restrict_of_respecting (isRespecting_awayVerts G T)]
  exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)

/-- **Two-way component bound for joins (`la:join` support):**
If `S` is `(G ∪ H)`-respecting, then `compCount ((G ∪ H).restrict S) ≤ compCount (G.restrict S) +
compCount ((H.restrict S).away G.verts)`. -/
theorem compCount_union_le_split {k : Nat} (G H : PatternGraph k)
    {S : Finset (Fin (k + 1))} (hS : IsRespecting (G ∪ H) S) :
    ((G ∪ H).restrict S).compCount ≤
      (G.restrict S).compCount + ((H.restrict S).away G.verts).compCount := by
  classical
  have hSG : IsRespecting G S := (isRespecting_union_iff.mp hS).1
  have hSH : IsRespecting H S := (isRespecting_union_iff.mp hS).2
  let GH := (G ∪ H).restrict S
  let GS := G.restrict S
  let HA := (H.restrict S).away G.verts
  let part1 := GH.leftEnds.filter (fun u => ∃ w ∈ GS.verts, PathConnected GH u w)
  let part2 := GH.leftEnds.filter (fun u => ¬ ∃ w ∈ GS.verts, PathConnected GH u w)
  have hcard : GH.compCount = part1.card + part2.card := by
    rw [compCount_eq_card_leftEnds]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have h1 : part1.card ≤ GS.compCount := by
    rw [compCount_eq_card_leftEnds]
    have hex : ∀ u ∈ part1, ∃ a ∈ GS.leftEnds, PathConnected GH u a := by
      intro u hu
      obtain ⟨w, hw, hpc⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨a, haL, haP, _⟩ := exists_unique_leftEnd hw
      have hsub : GS ⊆ GH := by
        rw [show GH = GS ∪ H.restrict S from patternGraph_restrict_union G H S]
        exact Finset.subset_union_left
      exact ⟨a, haL, pathConnected_trans hpc (pathConnected_symm (pathConnected_mono hsub haP))⟩
    choose f hfL hfP using hex
    have hinj : Set.InjOn (fun u => if h : u ∈ part1 then f u h else 0) (part1 : Set _) := by
      intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_coe] at hu1 hu2
      simp only [hu1, hu2, ↓reduceDIte] at heq
      have h1P := hfP u1 hu1
      have h2P := hfP u2 hu2
      rw [heq] at h1P
      have hconn := pathConnected_trans h1P (pathConnected_symm h2P)
      obtain ⟨u0, _, _, huniq⟩ := exists_unique_leftEnd h2P.1
      have hu1L := (Finset.mem_filter.mp hu1).1
      have hu2L := (Finset.mem_filter.mp hu2).1
      exact (huniq u1 hu1L hconn).trans (huniq u2 hu2L (pathConnected_refl h2P.1)).symm
    have hsub : part1.image (fun u => if h : u ∈ part1 then f u h else 0) ⊆ GS.leftEnds := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      simp only [hu, ↓reduceDIte]
      exact hfL u hu
    calc part1.card = (part1.image (fun u => if h : u ∈ part1 then f u h else 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ GS.leftEnds.card := Finset.card_le_card hsub
  have h2 : part2.card ≤ HA.compCount := by
    rw [compCount_eq_card_leftEnds]
    have hsub : part2 ⊆ HA.leftEnds := by
      intro u hu
      have huL : u ∈ GH.leftEnds := (Finset.mem_filter.mp hu).1
      have hno : ∀ w ∈ GS.verts, ¬ PathConnected GH u w := by
        simpa [not_exists] using (Finset.mem_filter.mp hu).2
      have hnoG : ∀ w ∈ G.verts, ¬ PathConnected GH u w := by
        intro w hwG hpc
        have huS : u ∈ S := (Finset.mem_inter.mp
          (verts_restrict_of_respecting hS ▸ hpc.1)).2
        have hwS : w ∈ S := (Finset.mem_inter.mp
          (verts_restrict_of_respecting hS ▸ hpc.2.1)).2
        exact hno w (verts_restrict_of_respecting hSG ▸ Finset.mem_inter.mpr ⟨hwG, hwS⟩) hpc
      have hHS : ∀ i ∈ GH, PathConnected GH u i.castSucc → i ∈ H.restrict S := by
        intro i hi hpc
        have hmem : i ∈ GS ∪ H.restrict S := by
          rwa [← patternGraph_restrict_union G H S]
        rcases Finset.mem_union.mp hmem with hGS | hH
        · exfalso
          exact hno i.castSucc (mem_verts_iff.mpr ⟨i, hGS, Or.inl rfl⟩) hpc
        · exact hH
      have huHS : u ∈ (H.restrict S).verts := by
        obtain ⟨i, hi, rfl⟩ := (mem_leftEnds_iff.mp huL).1
        exact mem_verts_iff.mpr ⟨i, hHS i hi (pathConnected_refl (mem_verts_iff.mpr
          ⟨i, hi, Or.inl rfl⟩)), Or.inl rfl⟩
      have huAway : u ∈ awayVerts (H.restrict S) G.verts := by
        refine Finset.mem_filter.mpr ⟨huHS, fun w hwG hpcH => ?_⟩
        have hsubH : H.restrict S ⊆ GH := by
          rw [show GH = GS ∪ H.restrict S from patternGraph_restrict_union G H S]
          exact Finset.subset_union_right
        exact hnoG w hwG (pathConnected_mono hsubH hpcH)
      rw [show HA = (H.restrict S).restrict (awayVerts (H.restrict S) G.verts) from rfl,
        leftEnds_restrict_of_respecting (isRespecting_awayVerts _ _)]
      refine Finset.mem_filter.mpr ⟨?_, huAway⟩
      rw [mem_leftEnds_iff]
      obtain ⟨⟨i, hi, rfl⟩, hnoR⟩ := mem_leftEnds_iff.mp huL
      have hiH : i ∈ H.restrict S :=
        hHS i hi (pathConnected_refl (mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩))
      refine ⟨⟨i, hiH, rfl⟩, fun j hj hjs => ?_⟩
      have hjGH : j ∈ GH := by
        rw [show GH = GS ∪ H.restrict S from patternGraph_restrict_union G H S]
        exact Finset.mem_union_right _ hj
      exact hnoR j hjGH hjs
    exact Finset.card_le_card hsub
  change GH.compCount ≤ GS.compCount + HA.compCount
  omega

/-- **Three-way component bound (Rossman Lemma 10.6):**
For `G₁, G₂ ⊆ C`, `c(C) ≤ c(G₁) + c(G₂ ⊖ G₁) + c(C ⊖ (G₁ ∪ G₂))`. -/
theorem compCount_le_three_way {k : Nat} {C G₁ G₂ : PatternGraph k}
    (h1 : G₁ ⊆ C) (h2 : G₂ ⊆ C) :
    C.compCount ≤ G₁.compCount + (G₂.away G₁.verts).compCount +
      (C.away (G₁.verts ∪ G₂.verts)).compCount := by
  classical
  let A₂ := G₂.away G₁.verts
  let A₃ := C.away (G₁.verts ∪ G₂.verts)
  let P₁ := C.leftEnds.filter (fun u => ∃ w ∈ G₁.verts, PathConnected C u w)
  let P₂ := C.leftEnds.filter (fun u =>
    (¬ ∃ w ∈ G₁.verts, PathConnected C u w) ∧ ∃ w ∈ G₂.verts, PathConnected C u w)
  let P₃ := C.leftEnds.filter (fun u =>
    (¬ ∃ w ∈ G₁.verts, PathConnected C u w) ∧ ¬ ∃ w ∈ G₂.verts, PathConnected C u w)
  have hpart : C.leftEnds.card = P₁.card + P₂.card + P₃.card := by
    let Q := C.leftEnds.filter (fun u => ¬ ∃ w ∈ G₁.verts, PathConnected C u w)
    have ha : P₁.card + Q.card = C.leftEnds.card :=
      Finset.card_filter_add_card_filter_not (s := C.leftEnds)
        (p := fun u => ∃ w ∈ G₁.verts, PathConnected C u w)
    have hb : (Q.filter (fun u => ∃ w ∈ G₂.verts, PathConnected C u w)).card +
        (Q.filter (fun u => ¬ ∃ w ∈ G₂.verts, PathConnected C u w)).card = Q.card :=
      Finset.card_filter_add_card_filter_not (s := Q)
        (p := fun u => ∃ w ∈ G₂.verts, PathConnected C u w)
    have hP2 : P₂ = Q.filter (fun u => ∃ w ∈ G₂.verts, PathConnected C u w) := by
      ext u; simp only [P₂, Q, Finset.mem_filter]; tauto
    have hP3 : P₃ = Q.filter (fun u => ¬ ∃ w ∈ G₂.verts, PathConnected C u w) := by
      ext u; simp only [P₃, Q, Finset.mem_filter]; tauto
    rw [← hP2, ← hP3] at hb
    omega
  have hcard1 : P₁.card ≤ G₁.leftEnds.card := by
    have hex : ∀ u ∈ P₁, ∃ a ∈ G₁.leftEnds, PathConnected C u a := by
      intro u hu
      obtain ⟨w, hw, hpc⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨a, haL, haP, _⟩ := exists_unique_leftEnd hw
      exact ⟨a, haL, pathConnected_trans hpc (pathConnected_symm (pathConnected_mono h1 haP))⟩
    choose f hfL hfP using hex
    have hinj : Set.InjOn (fun u => if h : u ∈ P₁ then f u h else 0) (P₁ : Set _) := by
      intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_coe] at hu1 hu2
      simp only [hu1, hu2, ↓reduceDIte] at heq
      have h1P := hfP u1 hu1
      have h2P := hfP u2 hu2
      rw [heq] at h1P
      obtain ⟨_, _, _, huniq⟩ := exists_unique_leftEnd h2P.1
      exact (huniq u1 (Finset.mem_filter.mp hu1).1
        (pathConnected_trans h1P (pathConnected_symm h2P))).trans
        (huniq u2 (Finset.mem_filter.mp hu2).1 (pathConnected_refl h2P.1)).symm
    have hsub : P₁.image (fun u => if h : u ∈ P₁ then f u h else 0) ⊆ G₁.leftEnds := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      simp only [hu, ↓reduceDIte]; exact hfL u hu
    calc P₁.card = (P₁.image (fun u => if h : u ∈ P₁ then f u h else 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ G₁.leftEnds.card := Finset.card_le_card hsub
  have hcard2 : P₂.card ≤ A₂.leftEnds.card := by
    have hex : ∀ u ∈ P₂, ∃ a ∈ A₂.leftEnds, PathConnected C u a := by
      intro u hu
      obtain ⟨hno1, w, hw, hpc⟩ := (Finset.mem_filter.mp hu).2
      have hwA : w ∈ A₂.verts := by
        rw [verts_away]
        refine Finset.mem_filter.mpr ⟨hw, fun z hz hpc2 => ?_⟩
        exact hno1 ⟨z, hz, pathConnected_trans hpc (pathConnected_mono h2 hpc2)⟩
      obtain ⟨a, haL, haP, _⟩ := exists_unique_leftEnd hwA
      have hA2C : A₂ ⊆ C := (restrict_subset G₂ _).trans h2
      exact ⟨a, haL, pathConnected_trans hpc (pathConnected_symm (pathConnected_mono hA2C haP))⟩
    choose f hfL hfP using hex
    have hinj : Set.InjOn (fun u => if h : u ∈ P₂ then f u h else 0) (P₂ : Set _) := by
      intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_coe] at hu1 hu2
      simp only [hu1, hu2, ↓reduceDIte] at heq
      have h1P := hfP u1 hu1
      have h2P := hfP u2 hu2
      rw [heq] at h1P
      obtain ⟨_, _, _, huniq⟩ := exists_unique_leftEnd h2P.1
      exact (huniq u1 (Finset.mem_filter.mp hu1).1
        (pathConnected_trans h1P (pathConnected_symm h2P))).trans
        (huniq u2 (Finset.mem_filter.mp hu2).1 (pathConnected_refl h2P.1)).symm
    have hsub : P₂.image (fun u => if h : u ∈ P₂ then f u h else 0) ⊆ A₂.leftEnds := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      simp only [hu, ↓reduceDIte]; exact hfL u hu
    calc P₂.card = (P₂.image (fun u => if h : u ∈ P₂ then f u h else 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ A₂.leftEnds.card := Finset.card_le_card hsub
  have hcard3 : P₃.card ≤ A₃.leftEnds.card := by
    have hsub : P₃ ⊆ A₃.leftEnds := by
      intro u hu
      have huL : u ∈ C.leftEnds := (Finset.mem_filter.mp hu).1
      obtain ⟨hno1, hno2⟩ := (Finset.mem_filter.mp hu).2
      rw [show A₃ = C.restrict (awayVerts C (G₁.verts ∪ G₂.verts)) from rfl,
        leftEnds_restrict_of_respecting (isRespecting_awayVerts _ _)]
      refine Finset.mem_filter.mpr ⟨huL, Finset.mem_filter.mpr ⟨?_, fun w hw hpc => ?_⟩⟩
      · exact (Finset.mem_sdiff.mp huL).1
      · rcases Finset.mem_union.mp hw with hw1 | hw2
        · exact hno1 ⟨w, hw1, hpc⟩
        · exact hno2 ⟨w, hw2, hpc⟩
    exact Finset.card_le_card hsub
  rw [compCount_eq_card_leftEnds, compCount_eq_card_leftEnds, compCount_eq_card_leftEnds,
    compCount_eq_card_leftEnds]
  change C.leftEnds.card ≤ G₁.leftEnds.card + A₂.leftEnds.card + A₃.leftEnds.card
  omega

/-- Number of edges in the connected component of `G` containing vertex `u`. -/
def compEdgeCount {k : Nat} (G : PatternGraph k) (u : Fin (k + 1)) : Nat :=
  (G.filter fun i => PathConnected G u i.castSucc).card

/-- Length of the longest connected path component of `G`. -/
def PatternGraph.longestPath {k : Nat} (G : PatternGraph k) : Nat :=
  G.leftEnds.sup (compEdgeCount G)

/-- The empty pattern graph has longest path length `0`. -/
@[simp] theorem longestPath_empty {k : Nat} : (∅ : PatternGraph k).longestPath = 0 := by
  simp [PatternGraph.longestPath, PatternGraph.leftEnds]

/-- A single-edge pattern graph has longest path length `1`. -/
@[simp] theorem longestPath_singleton {k : Nat} (i : Fin k) :
    ({i} : PatternGraph k).longestPath = 1 := by
  have hne : i.castSucc ≠ i.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hle : ({i} : PatternGraph k).leftEnds = {i.castSucc} := by
    ext v
    simp only [mem_leftEnds_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl, rfl⟩, _⟩; rfl
    · rintro rfl; exact ⟨⟨i, rfl, rfl⟩, fun j hj => hj ▸ hne.symm⟩
  rw [PatternGraph.longestPath, hle, Finset.sup_singleton, compEdgeCount]
  have hpc : PathConnected ({i} : PatternGraph k) i.castSucc i.castSucc :=
    pathConnected_refl (mem_verts_iff.mpr ⟨i, Finset.mem_singleton_self i, Or.inl rfl⟩)
  have hflt : ({i} : PatternGraph k).filter (fun j => PathConnected {i} i.castSucc j.castSucc) =
      {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hpc⟩⟩
  rw [hflt, Finset.card_singleton]

/-- When `G` is connected (`compCount G = 1`), `longestPath G = G.card`. -/
theorem longestPath_eq_card_of_compCount_one {k : Nat} {G : PatternGraph k}
    (hc : G.compCount = 1) : G.longestPath = G.card := by
  rw [compCount_eq_card_leftEnds] at hc
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
  rw [PatternGraph.longestPath, hu, Finset.sup_singleton, compEdgeCount]
  congr 1
  ext i
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hi
  obtain ⟨u', hu'L, hu'P, _⟩ := exists_unique_leftEnd (mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩)
  rw [hu, Finset.mem_singleton] at hu'L
  exact hu'L ▸ hu'P

/-- The full path `P_k` (`k ≥ 1`) has `longestPath = k`. -/
theorem longestPath_full {k : Nat} (hk : 1 ≤ k) : (PatternGraph.full k).longestPath = k := by
  rw [longestPath_eq_card_of_compCount_one (compCount_full hk)]
  simp [PatternGraph.full]

/-- Pigeonhole bound: `|E_G| ≤ c(G) * ℓ(G)`. -/
theorem card_le_compCount_mul_longestPath {k : Nat} (G : PatternGraph k) :
    G.card ≤ G.compCount * G.longestPath := by
  rw [compCount_eq_card_leftEnds]
  have hcov : G ⊆ G.leftEnds.biUnion (fun u => G.filter fun i => PathConnected G u i.castSucc) := by
    intro i hi
    obtain ⟨u, huL, huP, _⟩ := exists_unique_leftEnd (mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩)
    exact Finset.mem_biUnion.mpr ⟨u, huL, Finset.mem_filter.mpr ⟨hi, huP⟩⟩
  calc G.card
      ≤ (G.leftEnds.biUnion (fun u => G.filter fun i => PathConnected G u i.castSucc)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ u ∈ G.leftEnds, compEdgeCount G u := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ G.leftEnds, G.longestPath :=
        Finset.sum_le_sum fun u hu => Finset.le_sup (f := compEdgeCount G) hu
    _ = G.leftEnds.card * G.longestPath := by simp

/-- Longest path of a connected component restricted to `S` is at most `longestPath G`. -/
theorem longestPath_restrict_le {k : Nat} {G : PatternGraph k} {S : Finset (Fin (k + 1))}
    (hS : IsRespecting G S) : (G.restrict S).longestPath ≤ G.longestPath := by
  rw [PatternGraph.longestPath, leftEnds_restrict_of_respecting hS]
  apply Finset.sup_le
  intro u hu
  have huL : u ∈ G.leftEnds := (Finset.mem_filter.mp hu).1
  refine Nat.le_trans ?_ (Finset.le_sup (f := compEdgeCount G) huL)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiR, hpc⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨restrict_subset G S hiR, pathConnected_mono (restrict_subset G S) hpc⟩

/-- Every pattern graph `G` with `G.Nonempty` has a single-component `G`-respecting vertex set
`S` whose restricted graph has `compCount = 1` and `longestPath = G.longestPath`. -/
theorem exists_largest_comp {k : Nat} {G : PatternGraph k} (hG : G.Nonempty) :
    ∃ S : Finset (Fin (k + 1)), IsRespecting G S ∧
      (G.restrict S).compCount = 1 ∧ (G.restrict S).longestPath = G.longestPath := by
  have hne : G.leftEnds.Nonempty := leftEnds_nonempty_of_nonempty hG
  obtain ⟨u, huL, hmax⟩ := Finset.exists_mem_eq_sup G.leftEnds hne (compEdgeCount G)
  let S := G.verts.filter (fun v => PathConnected G u v)
  have hS : IsRespecting G S := by
    intro i hi
    simp only [S, Finset.mem_filter]
    have h1 : i.castSucc ∈ G.verts := mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩
    have h2 : i.succ ∈ G.verts := mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩
    have he := pathConnected_edge hi
    constructor
    · rintro ⟨_, hpc⟩; exact ⟨h2, pathConnected_trans hpc he⟩
    · rintro ⟨_, hpc⟩; exact ⟨h1, pathConnected_trans hpc (pathConnected_symm he)⟩
  have hleft : (G.restrict S).leftEnds = {u} := by
    rw [leftEnds_restrict_of_respecting hS]
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton, S]
    constructor
    · rintro ⟨hwL, _, hpc⟩
      obtain ⟨_, _, _, huniq⟩ := exists_unique_leftEnd hpc.1
      exact (huniq w hwL (pathConnected_symm hpc)).trans
        (huniq u huL (pathConnected_refl hpc.1)).symm
    · rintro rfl
      exact ⟨huL, (Finset.mem_sdiff.mp huL).1, pathConnected_refl (Finset.mem_sdiff.mp huL).1⟩
  have hcc : (G.restrict S).compCount = 1 := by
    rw [compCount_eq_card_leftEnds, hleft, Finset.card_singleton]
  have hcard : (G.restrict S).card = compEdgeCount G u := by
    unfold PatternGraph.restrict compEdgeCount
    congr 1
    ext i
    simp only [Finset.mem_filter, S]
    constructor
    · rintro ⟨hi, ⟨_, hpc⟩, _⟩; exact ⟨hi, hpc⟩
    · rintro ⟨hi, hpc⟩
      exact ⟨hi, ⟨hpc.2.1, hpc⟩, ⟨mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩,
        pathConnected_trans hpc (pathConnected_edge hi)⟩⟩
  refine ⟨S, hS, hcc, ?_⟩
  rw [longestPath_eq_card_of_compCount_one hcc, hcard, ← hmax]
  rfl

/-! ## Section 2: Cylinder Pathsets, Projections, Restrictions, and Density `μ_S` -/

/-- A full vertex assignment along the `k + 1` layers of width `W`. -/
abbrev PathTuple (k W : Nat) := Fin (k + 1) → Fin W

/-- A pathset represented as a `Finset` of full tuples (cylinder set supported on `V_G`). -/
abbrev CylPathset (k W : Nat) := Finset (PathTuple k W)

/-- `DependsOn S A`: membership in `A` depends only on the coordinates in `S`. -/
def DependsOn {k W : Nat} (S : Finset (Fin (k + 1))) (A : CylPathset k W) : Prop :=
  ∀ x y : PathTuple k W, (∀ v ∈ S, x v = y v) → (x ∈ A ↔ y ∈ A)

/-- `DependsOn` is monotone in the support set `S`. -/
theorem dependsOn_mono {k W : Nat} {S₁ S₂ : Finset (Fin (k + 1))} {A : CylPathset k W}
    (hS : S₁ ⊆ S₂) (h : DependsOn S₁ A) : DependsOn S₂ A :=
  fun x y hxy => h x y (fun v hv => hxy v (hS hv))

/-- The empty pathset depends on any support `S`. -/
theorem dependsOn_empty {k W : Nat} (S : Finset (Fin (k + 1))) :
    DependsOn S (∅ : CylPathset k W) :=
  fun _ _ _ => by simp

/-- `Finset.univ` depends on any support `S`. -/
theorem dependsOn_univ {k W : Nat} (S : Finset (Fin (k + 1))) :
    DependsOn S (Finset.univ : CylPathset k W) :=
  fun _ _ _ => by simp

/-- Union preserves `DependsOn S`. -/
theorem dependsOn_union {k W : Nat} {S : Finset (Fin (k + 1))} {A B : CylPathset k W}
    (hA : DependsOn S A) (hB : DependsOn S B) : DependsOn S (A ∪ B) := by
  intro x y hxy
  simp only [Finset.mem_union, hA x y hxy, hB x y hxy]

/-- Intersection of an `S₁`-supported pathset and an `S₂`-supported pathset depends on `S₁ ∪ S₂`. -/
theorem dependsOn_inter {k W : Nat} {S₁ S₂ : Finset (Fin (k + 1))} {A B : CylPathset k W}
    (hA : DependsOn S₁ A) (hB : DependsOn S₂ B) : DependsOn (S₁ ∪ S₂) (A ∩ B) := by
  intro x y hxy
  simp only [Finset.mem_inter,
    hA x y (fun v hv => hxy v (Finset.mem_union_left S₂ hv)),
    hB x y (fun v hv => hxy v (Finset.mem_union_right S₁ hv))]

/-- Exact rational density `δ(A) = |A| / W^{k + 1}`. -/
def density {k W : Nat} (A : CylPathset k W) : ℚ :=
  (A.card : ℚ) / (W : ℚ) ^ (k + 1)

/-- Density is nonnegative. -/
theorem density_nonneg {k W : Nat} (A : CylPathset k W) : 0 ≤ density A := by
  unfold density; positivity

/-- Density is at most `1`. -/
theorem density_le_one {k W : Nat} (hW : 1 ≤ W) (A : CylPathset k W) : density A ≤ 1 := by
  unfold density
  have hWpos : (0 : ℚ) < W := by exact_mod_cast (show 0 < W by omega)
  have hpos : (0 : ℚ) < (W : ℚ) ^ (k + 1) := pow_pos hWpos _
  rw [div_le_iff₀ hpos, one_mul]
  have hcard : A.card ≤ W ^ (k + 1) := by
    calc A.card ≤ Fintype.card (PathTuple k W) := Finset.card_le_univ A
      _ = W ^ (k + 1) := by simp
  exact_mod_cast hcard

/-- Density of `∅` is `0`. -/
@[simp] theorem density_empty {k W : Nat} : density (∅ : CylPathset k W) = 0 := by
  simp [density]

/-- Density of `Finset.univ` is `1` when `W ≥ 1`. -/
theorem density_univ {k W : Nat} (hW : 1 ≤ W) : density (Finset.univ : CylPathset k W) = 1 := by
  unfold density
  have hpos : (W : ℚ) ^ (k + 1) ≠ 0 := by positivity
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    div_self hpos]

/-- Density is monotone under subset inclusion. -/
theorem density_mono {k W : Nat} {A B : CylPathset k W} (h : A ⊆ B) : density A ≤ density B := by
  unfold density
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (by positivity)

/-- Density is sub-additive under binary union. -/
theorem density_union_le {k W : Nat} (A B : CylPathset k W) :
    density (A ∪ B) ≤ density A + density B := by
  unfold density
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_union_le A B

/-- Density is sub-additive under finite indexed union. -/
theorem density_biUnion_le {k W : Nat} {ι : Type*} (I : Finset ι) (F : ι → CylPathset k W) :
    density (I.biUnion F) ≤ ∑ i ∈ I, density (F i) := by
  unfold density
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_biUnion_le

/-- Coordinate swap: takes coordinates in `S` from `x` and coordinates outside `S` from `z`. -/
def coordSwap {k W : Nat} (S : Finset (Fin (k + 1))) (x z : PathTuple k W) : PathTuple k W :=
  fun v => if v ∈ S then x v else z v

/-- `coordSwap` agrees with `x` on `S`. -/
@[simp] theorem coordSwap_of_mem {k W : Nat} {S : Finset (Fin (k + 1))} {x z : PathTuple k W}
    {v : Fin (k + 1)} (hv : v ∈ S) : coordSwap S x z v = x v := by
  simp [coordSwap, hv]

/-- `coordSwap` agrees with `z` outside `S`. -/
@[simp] theorem coordSwap_of_notMem {k W : Nat} {S : Finset (Fin (k + 1))} {x z : PathTuple k W}
    {v : Fin (k + 1)} (hv : v ∉ S) : coordSwap S x z v = z v := by
  simp [coordSwap, hv]

/-- The pair map `(x, z) ↦ (coordSwap S x z, coordSwap S z x)` is an involution. -/
theorem coordSwap_invol {k W : Nat} (S : Finset (Fin (k + 1))) (x z : PathTuple k W) :
    coordSwap S (coordSwap S x z) (coordSwap S z x) = x ∧
      coordSwap S (coordSwap S z x) (coordSwap S x z) = z := by
  constructor <;> funext v <;> by_cases hv : v ∈ S <;> simp [coordSwap, hv]

/-- Cylinder projection onto coordinate set `S`: all tuples matching some `y ∈ A` on `S`. -/
def proj {k W : Nat} (S : Finset (Fin (k + 1))) (A : CylPathset k W) : CylPathset k W :=
  Finset.univ.filter fun x => ∃ y ∈ A, ∀ v ∈ S, x v = y v

/-- Membership characterization for `proj S A`. -/
theorem mem_proj_iff {k W : Nat} {S : Finset (Fin (k + 1))} {A : CylPathset k W}
    {x : PathTuple k W} :
    x ∈ proj S A ↔ ∃ y ∈ A, ∀ v ∈ S, x v = y v := by
  simp [proj]

/-- `proj S A` always depends only on `S`. -/
theorem dependsOn_proj {k W : Nat} (S : Finset (Fin (k + 1))) (A : CylPathset k W) :
    DependsOn S (proj S A) := by
  intro x y hxy
  simp only [mem_proj_iff]
  constructor
  · rintro ⟨w, hw, h⟩; exact ⟨w, hw, fun v hv => (hxy v hv).symm.trans (h v hv)⟩
  · rintro ⟨w, hw, h⟩; exact ⟨w, hw, fun v hv => (hxy v hv).trans (h v hv)⟩

/-- `A ⊆ proj S A` for every `S`. -/
theorem subset_proj {k W : Nat} (S : Finset (Fin (k + 1))) (A : CylPathset k W) :
    A ⊆ proj S A :=
  fun x hx => mem_proj_iff.mpr ⟨x, hx, fun _ _ => rfl⟩

/-- `proj S A = A` whenever `DependsOn S A`. -/
theorem proj_eq_self_of_dependsOn {k W : Nat} {S : Finset (Fin (k + 1))} {A : CylPathset k W}
    (h : DependsOn S A) : proj S A = A := by
  ext x
  simp only [mem_proj_iff]
  exact ⟨fun ⟨y, hy, hxy⟩ => (h x y hxy).mpr hy, fun hx => ⟨x, hx, fun _ _ => rfl⟩⟩

/-- Projection is monotone in `A`. -/
theorem proj_mono {k W : Nat} (S : Finset (Fin (k + 1))) {A B : CylPathset k W} (h : A ⊆ B) :
    proj S A ⊆ proj S B := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_proj_iff.mp hx
  exact mem_proj_iff.mpr ⟨y, h hy, hxy⟩

/-- Projection distributes over binary union. -/
theorem proj_union {k W : Nat} (S : Finset (Fin (k + 1))) (A B : CylPathset k W) :
    proj S (A ∪ B) = proj S A ∪ proj S B := by
  ext x
  simp only [mem_proj_iff, Finset.mem_union]
  constructor
  · rintro ⟨y, hy | hy, hxy⟩
    · exact Or.inl ⟨y, hy, hxy⟩
    · exact Or.inr ⟨y, hy, hxy⟩
  · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · exact ⟨y, Or.inl hy, hxy⟩
    · exact ⟨y, Or.inr hy, hxy⟩

/-- Projection of an intersection is contained in the intersection of projections. -/
theorem proj_inter_subset {k W : Nat} (S : Finset (Fin (k + 1))) (A B : CylPathset k W) :
    proj S (A ∩ B) ⊆ proj S A ∩ proj S B := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_proj_iff.mp hx
  exact Finset.mem_inter.mpr ⟨mem_proj_iff.mpr ⟨y, (Finset.mem_inter.mp hy).1, hxy⟩,
    mem_proj_iff.mpr ⟨y, (Finset.mem_inter.mp hy).2, hxy⟩⟩

/-- Nested projections satisfy `proj S₁ (proj S₂ A) = proj S₁ A` whenever `S₁ ⊆ S₂`. -/
theorem proj_proj_of_subset {k W : Nat} {S₁ S₂ : Finset (Fin (k + 1))} (h : S₁ ⊆ S₂)
    (A : CylPathset k W) : proj S₁ (proj S₂ A) = proj S₁ A := by
  ext x
  simp only [mem_proj_iff]
  constructor
  · rintro ⟨y, ⟨z, hz, hyz⟩, hxy⟩
    exact ⟨z, hz, fun v hv => (hxy v hv).trans (hyz v (h hv))⟩
  · rintro ⟨z, hz, hxz⟩
    exact ⟨z, ⟨z, hz, fun _ _ => rfl⟩, hxz⟩

/-- Projection density `π_S(A) = δ(proj S A)`. -/
def projDensity {k W : Nat} (S : Finset (Fin (k + 1))) (A : CylPathset k W) : ℚ :=
  density (proj S A)

/-- Fiber restriction `restrict S z A`: keeps coordinates in `S` free and fixes all coordinates
outside `S` to `z`, lifted to a cylinder set on `S`. -/
def restrict {k W : Nat} (S : Finset (Fin (k + 1))) (z : PathTuple k W)
    (A : CylPathset k W) : CylPathset k W :=
  Finset.univ.filter fun x => coordSwap S x z ∈ A

/-- Membership characterization for `restrict S z A`. -/
theorem mem_restrict_iff {k W : Nat} {S : Finset (Fin (k + 1))} {z : PathTuple k W}
    {A : CylPathset k W} {x : PathTuple k W} :
    x ∈ restrict S z A ↔ coordSwap S x z ∈ A := by
  simp [restrict]

/-- `restrict S z A` always depends only on `S`. -/
theorem dependsOn_restrict {k W : Nat} (S : Finset (Fin (k + 1))) (z : PathTuple k W)
    (A : CylPathset k W) : DependsOn S (restrict S z A) := by
  intro x y hxy
  simp only [mem_restrict_iff]
  have heq : coordSwap S x z = coordSwap S y z := by
    funext v
    by_cases hv : v ∈ S
    · simp [coordSwap, hv, hxy v hv]
    · simp [coordSwap, hv]
  rw [heq]

/-- `restrict` is monotone in `A`. -/
theorem restrict_mono {k W : Nat} (S : Finset (Fin (k + 1))) (z : PathTuple k W)
    {A B : CylPathset k W} (h : A ⊆ B) : restrict S z A ⊆ restrict S z B :=
  fun _ hx => mem_restrict_iff.mpr (h (mem_restrict_iff.mp hx))

/-- `restrict` distributes over union. -/
theorem restrict_union {k W : Nat} (S : Finset (Fin (k + 1))) (z : PathTuple k W)
    (A B : CylPathset k W) : restrict S z (A ∪ B) = restrict S z A ∪ restrict S z B := by
  ext x; simp [restrict]

/-- `restrict` distributes over intersection. -/
theorem restrict_inter {k W : Nat} (S : Finset (Fin (k + 1))) (z : PathTuple k W)
    (A B : CylPathset k W) : restrict S z (A ∩ B) = restrict S z A ∩ restrict S z B := by
  ext x; simp [restrict]

/-- `restrict` of `A` supported on `S` is `A` itself. -/
theorem restrict_eq_self_of_dependsOn {k W : Nat} {S : Finset (Fin (k + 1))}
    {A : CylPathset k W} (h : DependsOn S A) (z : PathTuple k W) :
    restrict S z A = A := by
  ext x
  simp only [mem_restrict_iff]
  exact h (coordSwap S x z) x (fun v hv => coordSwap_of_mem hv)

/-- `restrict` on a set `S` disjoint from `A`'s support depends only on whether `z ∈ A`. -/
theorem restrict_of_dependsOn_compl {k W : Nat} {S T : Finset (Fin (k + 1))}
    {A : CylPathset k W} (h : DependsOn T A) (hdisj : Disjoint S T) (z : PathTuple k W) :
    restrict S z A = if z ∈ A then Finset.univ else ∅ := by
  ext x
  have hEq : coordSwap S x z ∈ A ↔ z ∈ A :=
    h (coordSwap S x z) z (fun v hvT =>
      coordSwap_of_notMem (Finset.disjoint_right.mp hdisj hvT))
  by_cases hz : z ∈ A <;> simp [restrict, hEq, hz]

/-- Restricting an `S₂`-supported set on `S` depends only on `S ∩ S₂`. -/
theorem restrict_inter_support {k W : Nat} {S S₂ : Finset (Fin (k + 1))} {A : CylPathset k W}
    (h : DependsOn S₂ A) (z : PathTuple k W) :
    restrict S z A = restrict (S ∩ S₂) z A := by
  ext x
  simp only [mem_restrict_iff]
  apply h
  intro v hv
  by_cases hvS : v ∈ S <;> simp [coordSwap, hvS, hv]

/-- Nested fiber restrictions when `S₁ ⊆ S₂`. -/
theorem restrict_restrict_of_subset {k W : Nat} {S₁ S₂ : Finset (Fin (k + 1))}
    (h : S₁ ⊆ S₂) (z w : PathTuple k W) (A : CylPathset k W) :
    restrict S₁ z (restrict S₂ w A) = restrict S₁ (coordSwap S₂ z w) A := by
  ext x
  simp only [mem_restrict_iff]
  have heq : coordSwap S₂ (coordSwap S₁ x z) w = coordSwap S₁ x (coordSwap S₂ z w) := by
    funext v
    by_cases hv1 : v ∈ S₁
    · simp [coordSwap, hv1, h hv1]
    · by_cases hv2 : v ∈ S₂ <;> simp [coordSwap, hv1, hv2]
  rw [heq]

/-- **Exact Fubini identity for `restrict`:** summing `(restrict S z A).card` over all `z`
equals `W^{k + 1} * A.card`. -/
theorem sum_restrict_card {k W : Nat} (S : Finset (Fin (k + 1))) (A : CylPathset k W) :
    ∑ z : PathTuple k W, (restrict S z A).card = W ^ (k + 1) * A.card := by
  let P := (Finset.univ : Finset (PathTuple k W × PathTuple k W)).filter
    fun p => coordSwap S p.1 p.2 ∈ A
  let Q := (Finset.univ : Finset (PathTuple k W × PathTuple k W)).filter
    fun p => p.1 ∈ A
  have hP : P.card = ∑ z : PathTuple k W, (restrict S z A).card := by
    rw [Finset.card_eq_sum_ones]
    have hsum : ∑ _p ∈ P, (1 : Nat) = ∑ z : PathTuple k W, ∑ x : PathTuple k W,
        if coordSwap S x z ∈ A then (1 : Nat) else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro z _
    rw [restrict, Finset.card_filter]
  have hQ : Q.card = W ^ (k + 1) * A.card := by
    have hEq : Q = A ×ˢ (Finset.univ : Finset (PathTuple k W)) := by
      ext ⟨x, z⟩; simp [Q]
    rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.mul_comm]
  have hbij : P.card = Q.card := by
    refine Finset.card_bij (fun p _ => (coordSwap S p.1 p.2, coordSwap S p.2 p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ heq
      have h1 : coordSwap S p1.1 p1.2 = coordSwap S p2.1 p2.2 := congrArg Prod.fst heq
      have h2 : coordSwap S p1.2 p1.1 = coordSwap S p2.2 p2.1 := congrArg Prod.snd heq
      have ha1 := coordSwap_invol S p1.1 p1.2
      have ha2 := coordSwap_invol S p2.1 p2.2
      exact Prod.ext (by rw [← ha1.1, h1, h2, ha2.1]) (by rw [← ha1.2, h1, h2, ha2.2])
    · intro q hq
      refine ⟨(coordSwap S q.1 q.2, coordSwap S q.2 q.1), ?_, ?_⟩
      · simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [(coordSwap_invol S q.1 q.2).1]
        exact hq
      · exact Prod.ext (coordSwap_invol S q.1 q.2).1 (coordSwap_invol S q.1 q.2).2
  rw [← hP, hbij, hQ]

/-- Exact Fubini identity in rational density form: `density A` is the average of
`density (restrict S z A)` over all `z`. -/
theorem sum_density_restrict {k W : Nat} (hW : 1 ≤ W) (S : Finset (Fin (k + 1)))
    (A : CylPathset k W) :
    ∑ z : PathTuple k W, density (restrict S z A) = (W : ℚ) ^ (k + 1) * density A := by
  unfold density
  rw [← Finset.sum_div]
  have hpos : (W : ℚ) ^ (k + 1) ≠ 0 := by positivity
  have hcard : (∑ z : PathTuple k W, ((restrict S z A).card : ℚ)) =
      (W : ℚ) ^ (k + 1) * (A.card : ℚ) := by
    exact_mod_cast sum_restrict_card S A
  rw [hcard, mul_div_assoc]

/-- Conditional / fiber-maximum density `μ_S(A) = max_{z} δ(restrict S z A)` (Rossman's `μ_S`). -/
def condDensity {k W : Nat} (S : Finset (Fin (k + 1))) (A : CylPathset k W) : ℚ :=
  if hW : 1 ≤ W then
    Finset.univ.sup'
      ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun z => density (restrict S z A))
  else 0

/-- `density (restrict S z A) ≤ condDensity S A` for every `z`. -/
theorem density_restrict_le_condDensity {k W : Nat} (hW : 1 ≤ W)
    (S : Finset (Fin (k + 1))) (z : PathTuple k W) (A : CylPathset k W) :
    density (restrict S z A) ≤ condDensity S A := by
  simp only [condDensity, hW, ↓reduceDIte]
  exact Finset.le_sup' (fun w => density (restrict S w A)) (Finset.mem_univ z)

/-- The maximum `condDensity S A` is attained by some concrete `z`. -/
theorem exists_restrict_eq_condDensity {k W : Nat} (hW : 1 ≤ W)
    (S : Finset (Fin (k + 1))) (A : CylPathset k W) :
    ∃ z : PathTuple k W, density (restrict S z A) = condDensity S A := by
  simp only [condDensity, hW, ↓reduceDIte]
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (PathTuple k W)))
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun w => density (restrict S w A))
  exact ⟨z, hz.symm⟩

/-- Upper bound criterion for `condDensity S A`. -/
theorem condDensity_le_iff {k W : Nat} (hW : 1 ≤ W) {S : Finset (Fin (k + 1))}
    {A : CylPathset k W} {c : ℚ} :
    condDensity S A ≤ c ↔ ∀ z : PathTuple k W, density (restrict S z A) ≤ c := by
  constructor
  · intro h z
    exact le_trans (density_restrict_le_condDensity hW S z A) h
  · intro h
    obtain ⟨z, hz⟩ := exists_restrict_eq_condDensity hW S A
    rw [← hz]
    exact h z

/-- `condDensity S A` is nonnegative. -/
theorem condDensity_nonneg {k W : Nat} (S : Finset (Fin (k + 1))) (A : CylPathset k W) :
    0 ≤ condDensity S A := by
  by_cases hW : 1 ≤ W
  · exact le_trans (density_nonneg _)
      (density_restrict_le_condDensity hW S (fun _ => ⟨0, by omega⟩) A)
  · simp [condDensity, hW]

/-- `condDensity S A ≤ 1`. -/
theorem condDensity_le_one {k W : Nat} (hW : 1 ≤ W) (S : Finset (Fin (k + 1)))
    (A : CylPathset k W) : condDensity S A ≤ 1 :=
  (condDensity_le_iff hW).mpr fun _z => density_le_one hW _

/-- `condDensity S ∅ = 0`. -/
@[simp] theorem condDensity_empty {k W : Nat} (hW : 1 ≤ W) (S : Finset (Fin (k + 1))) :
    condDensity S (∅ : CylPathset k W) = 0 := by
  apply le_antisymm
  · exact (condDensity_le_iff hW).mpr fun z => by
      have : restrict S z (∅ : CylPathset k W) = ∅ := by ext x; simp [restrict]
      simp [this]
  · exact condDensity_nonneg S ∅

/-- `condDensity` is monotone in `A`. -/
theorem condDensity_mono {k W : Nat} (hW : 1 ≤ W) (S : Finset (Fin (k + 1)))
    {A B : CylPathset k W} (h : A ⊆ B) : condDensity S A ≤ condDensity S B :=
  (condDensity_le_iff hW).mpr fun z =>
    le_trans (density_mono (restrict_mono S z h)) (density_restrict_le_condDensity hW S z B)

/-- `condDensity` is sub-additive under binary union. -/
theorem condDensity_union_le {k W : Nat} (hW : 1 ≤ W) (S : Finset (Fin (k + 1)))
    (A B : CylPathset k W) :
    condDensity S (A ∪ B) ≤ condDensity S A + condDensity S B := by
  refine (condDensity_le_iff hW).mpr fun z => ?_
  rw [restrict_union]
  exact le_trans (density_union_le _ _)
    (add_le_add (density_restrict_le_condDensity hW S z A)
      (density_restrict_le_condDensity hW S z B))

/-- Global density is bounded above by every conditional density: `δ(A) ≤ μ_S(A)`. -/
theorem density_le_condDensity {k W : Nat} (hW : 1 ≤ W) (S : Finset (Fin (k + 1)))
    (A : CylPathset k W) : density A ≤ condDensity S A := by
  have hpos : (0 : ℚ) < (W : ℚ) ^ (k + 1) := by positivity
  have hsum := sum_density_restrict hW S A
  have hub : ∑ z : PathTuple k W, density (restrict S z A) ≤
      (W : ℚ) ^ (k + 1) * condDensity S A := by
    calc ∑ z : PathTuple k W, density (restrict S z A)
        ≤ ∑ _z : PathTuple k W, condDensity S A :=
          Finset.sum_le_sum fun z _ => density_restrict_le_condDensity hW S z A
      _ = (W : ℚ) ^ (k + 1) * condDensity S A := by simp
  nlinarith

/-- When `DependsOn S A`, `condDensity S A = density A`. -/
theorem condDensity_eq_density_of_dependsOn {k W : Nat} (hW : 1 ≤ W)
    {S : Finset (Fin (k + 1))} {A : CylPathset k W} (h : DependsOn S A) :
    condDensity S A = density A := by
  apply le_antisymm
  · exact (condDensity_le_iff hW).mpr fun z => by rw [restrict_eq_self_of_dependsOn h]
  · exact density_le_condDensity hW S A

/-- **Anti-monotonicity in `S` (Rossman Lemma 4.2, Eq. 1):**
`S₁ ⊆ S₂ → μ_{S₂}(A) ≤ μ_{S₁}(A)`. -/
theorem condDensity_anti {k W : Nat} (hW : 1 ≤ W) {S₁ S₂ : Finset (Fin (k + 1))}
    (h : S₁ ⊆ S₂) (A : CylPathset k W) : condDensity S₂ A ≤ condDensity S₁ A := by
  refine (condDensity_le_iff hW).mpr fun w => ?_
  calc density (restrict S₂ w A)
      ≤ condDensity S₁ (restrict S₂ w A) := density_le_condDensity hW S₁ _
    _ ≤ condDensity S₁ A := (condDensity_le_iff hW).mpr fun z => by
        rw [restrict_restrict_of_subset h]
        exact density_restrict_le_condDensity hW S₁ _ A

/-- For `DependsOn S₂ B`, `μ_S(B) = μ_{S ∩ S₂}(B)`. -/
theorem condDensity_inter_support {k W : Nat} (hW : 1 ≤ W) {S S₂ : Finset (Fin (k + 1))}
    {B : CylPathset k W} (hB : DependsOn S₂ B) :
    condDensity S B = condDensity (S ∩ S₂) B := by
  apply le_antisymm
  · exact (condDensity_le_iff hW).mpr fun z => by
      rw [restrict_inter_support hB z]
      exact density_restrict_le_condDensity hW (S ∩ S₂) z B
  · exact (condDensity_le_iff hW).mpr fun z => by
      rw [← restrict_inter_support hB z]
      exact density_restrict_le_condDensity hW S z B

/-- **Join density inequality (Rossman Lemma 4.2, Eq. 2):**
If `DependsOn S₁ A` and `DependsOn S₂ B`, then `δ(A ∩ B) ≤ δ(A) * μ_{S₂ \ S₁}(B)`. -/
theorem density_inter_le_mul_condDensity {k W : Nat} (hW : 1 ≤ W)
    {S₁ S₂ : Finset (Fin (k + 1))} {A B : CylPathset k W}
    (hA : DependsOn S₁ A) (hB : DependsOn S₂ B) :
    density (A ∩ B) ≤ density A * condDensity (S₂ \ S₁) B := by
  have hpos : (0 : ℚ) < (W : ℚ) ^ (k + 1) := by positivity
  have hsum := sum_density_restrict hW S₁ᶜ (A ∩ B)
  have hstep : ∀ z : PathTuple k W,
      density (restrict S₁ᶜ z (A ∩ B)) ≤
        if z ∈ A then condDensity (S₂ \ S₁) B else 0 := by
    intro z
    rw [restrict_inter, restrict_of_dependsOn_compl hA disjoint_compl_left z]
    by_cases hz : z ∈ A
    · simp only [hz, ↓reduceIte, Finset.univ_inter]
      have hcap : S₁ᶜ ∩ S₂ = S₂ \ S₁ := by ext v; simp [and_comm]
      rw [restrict_inter_support hB z, hcap]
      exact density_restrict_le_condDensity hW (S₂ \ S₁) z B
    · simp [hz]
  have hub : ∑ z : PathTuple k W, density (restrict S₁ᶜ z (A ∩ B)) ≤
      (A.card : ℚ) * condDensity (S₂ \ S₁) B := by
    calc ∑ z : PathTuple k W, density (restrict S₁ᶜ z (A ∩ B))
        ≤ ∑ z : PathTuple k W, (if z ∈ A then condDensity (S₂ \ S₁) B else 0) :=
          Finset.sum_le_sum fun z _ => hstep z
      _ = ∑ _z ∈ A, condDensity (S₂ \ S₁) B := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = (A.card : ℚ) * condDensity (S₂ \ S₁) B := by simp
  have hmul : (W : ℚ) ^ (k + 1) * density (A ∩ B) ≤
      (W : ℚ) ^ (k + 1) * (density A * condDensity (S₂ \ S₁) B) := by
    rw [← hsum]
    have hda : (W : ℚ) ^ (k + 1) * (density A * condDensity (S₂ \ S₁) B) =
        (A.card : ℚ) * condDensity (S₂ \ S₁) B := by
      unfold density
      field_simp
    rw [hda]
    exact hub
  nlinarith

/-- **Three-factor join-projection split (Rossman Lemma 4.2, Eq. 3 / Lemma 10.7):**
For any `A, B` and vertex sets `S₁, S₂`:
`δ(A ∩ B) ≤ π_{S₁}(A) * μ_{S₂ \ S₁}(proj S₂ B) * μ_{(S₁ ∪ S₂)ᶜ}(A ∩ B)`. -/
theorem density_inter_split {k W : Nat} (hW : 1 ≤ W) (S₁ S₂ : Finset (Fin (k + 1)))
    (A B : CylPathset k W) :
    density (A ∩ B) ≤
      projDensity S₁ A * condDensity (S₂ \ S₁) (proj S₂ B) *
        condDensity (S₁ ∪ S₂)ᶜ (A ∩ B) := by
  let P := proj S₁ A ∩ proj S₂ B
  have hsub : A ∩ B ⊆ P := fun x hx =>
    Finset.mem_inter.mpr ⟨subset_proj S₁ A (Finset.mem_inter.mp hx).1,
      subset_proj S₂ B (Finset.mem_inter.mp hx).2⟩
  have hEq : P ∩ (A ∩ B) = A ∩ B := Finset.inter_eq_right.mpr hsub
  have hPdep : DependsOn (S₁ ∪ S₂) P :=
    dependsOn_inter (dependsOn_proj S₁ A) (dependsOn_proj S₂ B)
  have h1 := density_inter_le_mul_condDensity hW hPdep (dependsOn_mono
    (Finset.subset_univ _) (fun x y hxy => by
      have : x = y := funext fun v => hxy v (Finset.mem_univ v)
      rw [this])) (A := P) (B := A ∩ B)
  rw [hEq, show (Finset.univ \ (S₁ ∪ S₂) : Finset (Fin (k + 1))) = (S₁ ∪ S₂)ᶜ by
    ext v; simp] at h1
  have h2 := density_inter_le_mul_condDensity hW (dependsOn_proj S₁ A) (dependsOn_proj S₂ B)
  calc density (A ∩ B)
      ≤ density P * condDensity (S₁ ∪ S₂)ᶜ (A ∩ B) := h1
    _ ≤ (projDensity S₁ A * condDensity (S₂ \ S₁) (proj S₂ B)) *
        condDensity (S₁ ∪ S₂)ᶜ (A ∩ B) :=
        mul_le_mul_of_nonneg_right h2 (condDensity_nonneg _ _)

/-! ## Section 3: `(m)`-Thinness (`IsSmall`) and Closure Under Joins and Restrictions -/

/-- A cylinder pathset `A` is `(m, G)`-small (Rossman Definition 5.3) if it is supported on
`G.verts` and for every `G`-respecting set `S`, `μ_S(A) ≤ m⁻¹ ^ c(G ↾ S)`. -/
def IsSmall {k W : Nat} (m : ℚ) (G : PatternGraph k) (A : CylPathset k W) : Prop :=
  DependsOn G.verts A ∧
    ∀ S : Finset (Fin (k + 1)), IsRespecting G S →
      condDensity S A ≤ m⁻¹ ^ (G.restrict S).compCount

/-- Smallness is downward-closed among `G.verts`-supported subsets. -/
theorem isSmall_mono {k W : Nat} (hW : 1 ≤ W) {m : ℚ} {G : PatternGraph k}
    {A A' : CylPathset k W} (hdep : DependsOn G.verts A') (hsub : A' ⊆ A)
    (hA : IsSmall m G A) : IsSmall m G A' :=
  ⟨hdep, fun S hS => le_trans (condDensity_mono hW S hsub) (hA.2 S hS)⟩

/-- The empty pathset is `(m, G)`-small whenever `0 ≤ m`. -/
theorem isSmall_empty {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm : 0 ≤ m) (G : PatternGraph k) :
    IsSmall m G (∅ : CylPathset k W) :=
  ⟨dependsOn_empty G.verts, fun S _ => by rw [condDensity_empty hW]; positivity⟩

/-- Every `(m, G)`-small pathset has global density `δ(A) ≤ m⁻¹ ^ c(G)`. -/
theorem isSmall_density_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} {G : PatternGraph k}
    {A : CylPathset k W} (hA : IsSmall m G A) : density A ≤ m⁻¹ ^ G.compCount := by
  have h1 := hA.2 Finset.univ (isRespecting_univ G)
  have hres : G.restrict Finset.univ = G := by ext i; simp [PatternGraph.restrict]
  rw [hres] at h1
  exact le_trans (density_le_condDensity hW Finset.univ A) h1

/-- **Smallness is preserved under joins (Rossman Lemma 5.4):**
If `1 ≤ m`, `A` is `(m, G)`-small, and `B` is `(m, H)`-small, then `A ∩ B` is `(m, G ∪ H)`-small. -/
theorem isSmall_inter {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm : 1 ≤ m)
    {G H : PatternGraph k} {A B : CylPathset k W}
    (hA : IsSmall m G A) (hB : IsSmall m H B) :
    IsSmall m (G ∪ H) (A ∩ B) := by
  refine ⟨verts_union G H ▸ dependsOn_inter hA.1 hB.1, fun S hS => ?_⟩
  have hSG : IsRespecting G S := (isRespecting_union_iff.mp hS).1
  have hSH : IsRespecting H S := (isRespecting_union_iff.mp hS).2
  let S' := S ∩ G.verts
  let S'' := awayVerts (H.restrict S) G.verts
  have hSS'' : S'' ⊆ S \ G.verts := by
    intro v hv
    have hvH : v ∈ (H.restrict S).verts := (Finset.mem_filter.mp hv).1
    have hvS : v ∈ S := (Finset.mem_inter.mp (verts_restrict_of_respecting hSH ▸ hvH)).2
    have hnotG : v ∉ G.verts := Finset.disjoint_left.mp (awayVerts_disjoint _ _) hv
    exact Finset.mem_sdiff.mpr ⟨hvS, hnotG⟩
  have hS''_resp : IsRespecting H S'' := by
    intro i hiH
    by_cases hiS : i.castSucc ∈ S
    · have hiRS : i ∈ H.restrict S :=
        Finset.mem_filter.mpr ⟨hiH, hiS, (hSH i hiH).mp hiS⟩
      exact isRespecting_awayVerts (H.restrict S) G.verts i hiRS
    · have hiS2 : i.succ ∉ S := fun h => hiS ((hSH i hiH).mpr h)
      have h1 : i.castSucc ∉ S'' := fun h => hiS (Finset.mem_sdiff.mp (hSS'' h)).1
      have h2 : i.succ ∉ S'' := fun h => hiS2 (Finset.mem_sdiff.mp (hSS'' h)).1
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hHres : H.restrict S'' = (H.restrict S).away G.verts := by
    ext i
    change i ∈ H.filter (fun j => j.castSucc ∈ S'' ∧ j.succ ∈ S'') ↔
      i ∈ (H.filter (fun j => j.castSucc ∈ S ∧ j.succ ∈ S)).filter
        (fun j => j.castSucc ∈ S'' ∧ j.succ ∈ S'')
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hiH, h1, h2⟩
      exact ⟨⟨hiH, (Finset.mem_sdiff.mp (hSS'' h1)).1, (Finset.mem_sdiff.mp (hSS'' h2)).1⟩, h1, h2⟩
    · rintro ⟨⟨hiH, _, _⟩, h1, h2⟩
      exact ⟨hiH, h1, h2⟩
  have hboundA : condDensity S A ≤ m⁻¹ ^ (G.restrict S).compCount := hA.2 S hSG
  have hboundB : condDensity S'' B ≤ m⁻¹ ^ ((H.restrict S).away G.verts).compCount := by
    rw [← hHres]
    exact hB.2 S'' hS''_resp
  have hm_inv_le : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm
  have hm_inv_nn : 0 ≤ m⁻¹ := inv_nonneg.mpr (by linarith)
  refine (condDensity_le_iff hW).mpr fun z => ?_
  rw [restrict_inter]
  have hdepA' : DependsOn (S ∩ G.verts) (restrict S z A) := by
    rw [restrict_inter_support hA.1 z]
    exact dependsOn_restrict (S ∩ G.verts) z A
  have hdepB' : DependsOn (S ∩ H.verts) (restrict S z B) := by
    rw [restrict_inter_support hB.1 z]
    exact dependsOn_restrict (S ∩ H.verts) z B
  have h1 := density_inter_le_mul_condDensity hW hdepA' hdepB'
  have hsubB : S'' ⊆ (S ∩ H.verts) \ (S ∩ G.verts) := by
    intro v hv
    have hvH : v ∈ (H.restrict S).verts := (Finset.mem_filter.mp hv).1
    rw [verts_restrict_of_respecting hSH, Finset.mem_inter] at hvH
    have hnotG : v ∉ G.verts := Finset.disjoint_left.mp (awayVerts_disjoint _ _) hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvH.2, hvH.1⟩,
      fun h => hnotG (Finset.mem_inter.mp h).2⟩
  have hBstep : condDensity ((S ∩ H.verts) \ (S ∩ G.verts)) (restrict S z B) ≤
      condDensity S'' B := by
    calc condDensity ((S ∩ H.verts) \ (S ∩ G.verts)) (restrict S z B)
        ≤ condDensity S'' (restrict S z B) := condDensity_anti hW hsubB _
      _ ≤ condDensity S'' B := (condDensity_le_iff hW).mpr fun w => by
          have hS''S : S'' ⊆ S := fun v hv => (Finset.mem_sdiff.mp (hSS'' hv)).1
          rw [restrict_restrict_of_subset hS''S]
          exact density_restrict_le_condDensity hW S'' _ B
  have hcomp := compCount_union_le_split G H hS
  calc density (restrict S z A ∩ restrict S z B)
      ≤ density (restrict S z A) *
          condDensity ((S ∩ H.verts) \ (S ∩ G.verts)) (restrict S z B) := h1
    _ ≤ condDensity S A * condDensity S'' B :=
        mul_le_mul (density_restrict_le_condDensity hW S z A) hBstep
          (condDensity_nonneg _ _) (condDensity_nonneg _ _)
    _ ≤ m⁻¹ ^ (G.restrict S).compCount * m⁻¹ ^ ((H.restrict S).away G.verts).compCount :=
        mul_le_mul hboundA hboundB (condDensity_nonneg _ _) (pow_nonneg hm_inv_nn _)
    _ = m⁻¹ ^ ((G.restrict S).compCount + ((H.restrict S).away G.verts).compCount) :=
        (pow_add _ _ _).symm
    _ ≤ m⁻¹ ^ ((G ∪ H).restrict S).compCount :=
        pow_le_pow_of_le_one hm_inv_nn hm_inv_le hcomp

/-- **Smallness is preserved under `G`-respecting fiber restrictions (Rossman Lemma 10.4):**
If `A` is `(m, G)`-small and `S` is `G`-respecting, then `restrict S z A` is
`(m, G.restrict S)`-small. -/
theorem isSmall_restrict {k W : Nat} (hW : 1 ≤ W) {m : ℚ} {G : PatternGraph k}
    {A : CylPathset k W} (hA : IsSmall m G A) {S : Finset (Fin (k + 1))}
    (hS : IsRespecting G S) (z : PathTuple k W) :
    IsSmall m (G.restrict S) (restrict S z A) := by
  refine ⟨?_, fun T hT => ?_⟩
  · rw [verts_restrict_of_respecting hS, Finset.inter_comm, restrict_inter_support hA.1 z]
    exact dependsOn_restrict (S ∩ G.verts) z A
  · let U := T ∩ S
    have hUS : U ⊆ S := Finset.inter_subset_right
    have hUT : U ⊆ T := Finset.inter_subset_left
    have hU_resp : IsRespecting G U := by
      intro i hiG
      by_cases hiS : i.castSucc ∈ S
      · have hiS2 : i.succ ∈ S := (hS i hiG).mp hiS
        have hiGS : i ∈ G.restrict S := Finset.mem_filter.mpr ⟨hiG, hiS, hiS2⟩
        simp only [U, Finset.mem_inter, hiS, hiS2, and_true, hT i hiGS]
      · have hiS2 : i.succ ∉ S := fun h => hiS ((hS i hiG).mpr h)
        simp [U, hiS, hiS2]
    have hresEq : (G.restrict S).restrict T = G.restrict U := by
      ext i
      simp only [PatternGraph.restrict, Finset.mem_filter, U, Finset.mem_inter]
      tauto
    rw [hresEq]
    have hdepS : DependsOn S (restrict S z A) := dependsOn_restrict S z A
    calc condDensity T (restrict S z A)
        = condDensity U (restrict S z A) := condDensity_inter_support hW hdepS
      _ ≤ condDensity U A := (condDensity_le_iff hW).mpr fun w => by
          rw [restrict_restrict_of_subset hUS]
          exact density_restrict_le_condDensity hW U _ A
      _ ≤ m⁻¹ ^ (G.restrict U).compCount := hA.2 U hU_resp

/-! ## Section 4: Concrete `L = 4, W = 3` Latin-Square Orthogonal Array Witness -/

/-- The `L = 4, W = 3` Latin-square orthogonal array on `3` internal layers of width `3`:
`OA = {(i, j, (i + j) mod 3) : i, j ∈ Fin 3}`. -/
def latinOA : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter fun x => x.1 + x.2.1 = x.2.2

/-- Shifted copy `OA + c = {(i, j, (i + j + c) mod 3)}`. -/
def latinOAShift (c : Fin 3) : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter fun x => x.1 + x.2.1 + c = x.2.2

/-- Size of a `2`-coordinate slice of `latinOA` fixing the two coordinates other than `idx`. -/
def latinOATwoSliceCard (idx : Fin 3) (a b : Fin 3) : Nat :=
  (latinOA.filter fun x : Fin 3 × Fin 3 × Fin 3 =>
    if idx.val = 0 then x.2.1 = a ∧ x.2.2 = b
    else if idx.val = 1 then x.1 = a ∧ x.2.2 = b
    else x.1 = a ∧ x.2.1 = b).card

/-- Exact cardinality witness: `|latinOA| = 9`. -/
theorem latinOA_card : latinOA.card = 9 := by decide

/-- Exact `2`-slice witness: every `2`-coordinate fiber of `latinOA` has size exactly `1`. -/
theorem latinOA_twoSlice_eq_one :
    ∀ (idx a b : Fin 3), latinOATwoSliceCard idx a b = 1 := by decide

/-- Exact covering witness: the `3` shifted copies of `latinOA` cover all `27` triples in `[3]^3`. -/
theorem latinOA_three_shifts_cover :
    (Finset.univ.biUnion latinOAShift : Finset (Fin 3 × Fin 3 × Fin 3)) = Finset.univ ∧
      (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).card = 27 := by decide

/-- Lifting `latinOA` to a cylinder pathset on the `3` internal vertices `{1, 2, 3}` of `P_4`. -/
def latinOACyl : CylPathset 4 3 :=
  Finset.univ.filter fun x => x 1 + x 2 = x 3

/-- Exact cardinality of `latinOACyl` in `[3]^5` is `81` (`3^4`). -/
theorem latinOACyl_card : latinOACyl.card = 81 := by
  have hbij : latinOACyl.card = (Finset.univ : Finset (Fin 4 → Fin 3)).card := by
    refine Finset.card_bij
      (fun x _ => fun i : Fin 4 => match i.val with
        | 0 => x 0 | 1 => x 1 | 2 => x 2 | _ => x 4)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x hx y hy heq
      have hx' : x 1 + x 2 = x 3 := (Finset.mem_filter.mp hx).2
      have hy' : y 1 + y 2 = y 3 := (Finset.mem_filter.mp hy).2
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      have h2 := congrFun heq 2
      have h4 := congrFun heq 3
      funext ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact hx'.symm.trans ((congrArg₂ (· + ·) h1 h2).trans hy')
      | 4, _ => exact h4
    · intro f _
      let x : PathTuple 4 3 := fun v => match v.val with
        | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 1 + f 2 | _ => f 3
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      funext ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- Exact cylinder density of `latinOACyl` is `1 / 3`. -/
theorem latinOACyl_density : density latinOACyl = 1 / 3 := by
  unfold density
  rw [latinOACyl_card]
  norm_num

private theorem fin3_add_eq_iff_left : ∀ a b c : Fin 3, a + b = c ↔ a = c - b := by decide

private theorem fin3_add_eq_iff_right : ∀ a b c : Fin 3, a + b = c ↔ b = c - a := by decide

private theorem latinOACyl_restrict_card_eq_81 (v : Fin 5) (hv : v = 1 ∨ v = 2 ∨ v = 3)
    (z : PathTuple 4 3) : (restrict ({v} : Finset (Fin 5)) z latinOACyl).card = 81 := by
  let target : Fin 3 :=
    if v = 1 then z 3 - z 2 else if v = 2 then z 3 - z 1 else z 1 + z 2
  have hiff : ∀ x : PathTuple 4 3,
      x ∈ restrict ({v} : Finset (Fin 5)) z latinOACyl ↔ x v = target := by
    intro x
    simp only [mem_restrict_iff, latinOACyl, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with rfl | rfl | rfl
    · simp only [coordSwap, Finset.mem_singleton, ↓reduceIte,
        show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide, target]
      exact fin3_add_eq_iff_left (x 1) (z 2) (z 3)
    · simp only [coordSwap, Finset.mem_singleton, ↓reduceIte,
        show (1 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 2 by decide,
        show (2 : Fin 5) ≠ 1 by decide, target]
      exact fin3_add_eq_iff_right (z 1) (x 2) (z 3)
    · simp only [coordSwap, Finset.mem_singleton, ↓reduceIte,
        show (1 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 3 by decide,
        show (3 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 2 by decide, target]
      exact eq_comm
  have hEq : restrict ({v} : Finset (Fin 5)) z latinOACyl =
      Finset.univ.filter (fun x : PathTuple 4 3 => x v = target) := by
    ext x; simp [hiff]
  rw [hEq]
  have hbij : (Finset.univ.filter (fun x : PathTuple 4 3 => x v = target)).card =
      (Finset.univ : Finset ({u : Fin 5 // u ≠ v} → Fin 3)).card := by
    refine Finset.card_bij (fun x _ u => x u.val) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x hx y hy heq
      have hxv : x v = target := (Finset.mem_filter.mp hx).2
      have hyv : y v = target := (Finset.mem_filter.mp hy).2
      funext u
      by_cases huv : u = v
      · rw [huv, hxv, hyv]
      · exact congrFun heq ⟨u, huv⟩
    · intro f _
      refine ⟨fun u => if h : u = v then target else f ⟨u, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      funext ⟨u, hu⟩
      simp [hu]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hc : Fintype.card {u : Fin 5 // u ≠ v} = 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hc]
  rfl

/-- Exact conditional density of `latinOACyl` on every single internal layer `v ∈ {1, 2, 3}` is
`1 / 3` (matching the max `2`-slice bound `1 / 3`). -/
theorem latinOACyl_condDensity_singleton :
    condDensity ({1} : Finset (Fin 5)) latinOACyl = 1 / 3 ∧
      condDensity ({2} : Finset (Fin 5)) latinOACyl = 1 / 3 ∧
      condDensity ({3} : Finset (Fin 5)) latinOACyl = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · exact (condDensity_le_iff (by decide)).mpr fun z => by
        unfold density; rw [latinOACyl_restrict_card_eq_81 1 (Or.inl rfl) z]; norm_num
    · have := density_restrict_le_condDensity (by decide) ({1} : Finset (Fin 5))
        (fun _ => 0) latinOACyl
      unfold density at this; rw [latinOACyl_restrict_card_eq_81 1 (Or.inl rfl)] at this; linarith
  · apply le_antisymm
    · exact (condDensity_le_iff (by decide)).mpr fun z => by
        unfold density; rw [latinOACyl_restrict_card_eq_81 2 (Or.inr (Or.inl rfl)) z]; norm_num
    · have := density_restrict_le_condDensity (by decide) ({2} : Finset (Fin 5))
        (fun _ => 0) latinOACyl
      unfold density at this
      rw [latinOACyl_restrict_card_eq_81 2 (Or.inr (Or.inl rfl))] at this; linarith
  · apply le_antisymm
    · exact (condDensity_le_iff (by decide)).mpr fun z => by
        unfold density; rw [latinOACyl_restrict_card_eq_81 3 (Or.inr (Or.inr rfl)) z]; norm_num
    · have := density_restrict_le_condDensity (by decide) ({3} : Finset (Fin 5))
        (fun _ => 0) latinOACyl
      unfold density at this
      rw [latinOACyl_restrict_card_eq_81 3 (Or.inr (Or.inr rfl))] at this; linarith


/-! ## Section 4: Layered Edge Indexing, Product Measure, and Critical-Pathset Concentration -/

/-- Linear index of a layered edge `(l, a, b) : Fin k × Fin W × Fin W` in `Fin (k * W * W)`. -/
def edgeIdx {k W : Nat} (l : Fin k) (a b : Fin W) : Fin (k * W * W) :=
  ⟨(l.val * W + a.val) * W + b.val, by
    have h1 : l.val * W + a.val < k * W := by
      calc l.val * W + a.val < (l.val + 1) * W := by nlinarith [a.isLt]
        _ ≤ k * W := Nat.mul_le_mul_right W l.isLt
    calc (l.val * W + a.val) * W + b.val < (l.val * W + a.val + 1) * W := by nlinarith [b.isLt]
      _ ≤ (k * W) * W := Nat.mul_le_mul_right W h1⟩

/-- Decode a linear edge index `e : Fin (k * W * W)` into `(layer, src, dst)`. -/
def edgeDecode {k W : Nat} (_hk : 1 ≤ k) (hW : 1 ≤ W) (e : Fin (k * W * W)) :
    Fin k × Fin W × Fin W :=
  let q := e.val / W
  let b := e.val % W
  let l := q / W
  let a := q % W
  have hWpos : 0 < W := by omega
  have hq : q < k * W := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using e.isLt)
  have hl : l < k := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hq)
  (⟨l, hl⟩, ⟨a, Nat.mod_lt q hWpos⟩, ⟨b, Nat.mod_lt e.val hWpos⟩)

/-- `edgeDecode` is a left inverse to `edgeIdx`. -/
theorem edgeDecode_edgeIdx {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W)
    (l : Fin k) (a b : Fin W) :
    edgeDecode hk hW (edgeIdx l a b) = (l, a, b) := by
  have hWpos : 0 < W := by omega
  have hdiv1 : ((l.val * W + a.val) * W + b.val) / W = l.val * W + a.val := by
    rw [Nat.mul_comm _ W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmod1 : ((l.val * W + a.val) * W + b.val) % W = b.val := by
    rw [Nat.mul_comm _ W, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have hdiv2 : (l.val * W + a.val) / W = l.val := by
    rw [Nat.mul_comm _ W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod2 : (l.val * W + a.val) % W = a.val := by
    rw [Nat.mul_comm _ W, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  simp only [edgeDecode, edgeIdx, Prod.mk.injEq]
  exact ⟨Fin.ext (by simp [hdiv1, hdiv2]), Fin.ext (by simp [hdiv1, hmod2]), Fin.ext (by simp [hmod1])⟩

/-- `edgeIdx` is a left inverse to `edgeDecode`. -/
theorem edgeIdx_edgeDecode {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W) (e : Fin (k * W * W)) :
    let d := edgeDecode hk hW e
    edgeIdx d.1 d.2.1 d.2.2 = e := by
  ext
  simp only [edgeDecode, edgeIdx]
  have h1 := Nat.div_add_mod (e.val / W) W
  have h2 := Nat.div_add_mod e.val W
  nlinarith

/-- `edgeIdx` is injective in all three arguments. -/
theorem edgeIdx_inj {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W)
    {l₁ l₂ : Fin k} {a₁ a₂ b₁ b₂ : Fin W}
    (h : edgeIdx l₁ a₁ b₁ = edgeIdx l₂ a₂ b₂) :
    l₁ = l₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hd := congrArg (edgeDecode hk hW) h
  rw [edgeDecode_edgeIdx, edgeDecode_edgeIdx] at hd
  exact ⟨congrArg Prod.fst hd, congrArg (fun p => p.2.1) hd, congrArg (fun p => p.2.2) hd⟩


/-- Set of layered edges of `x : PathTuple k W` selected by pattern graph `G`. -/
def pathEdges {k W : Nat} (G : PatternGraph k) (x : PathTuple k W) : Finset (Fin (k * W * W)) :=
  G.image fun i => edgeIdx i (x i.castSucc) (x i.succ)

/-- Cardinality of `pathEdges G x` equals `G.card` (edges in distinct layers are distinct). -/
theorem card_pathEdges {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W)
    (G : PatternGraph k) (x : PathTuple k W) :
    (pathEdges G x).card = G.card := by
  apply Finset.card_image_of_injective
  intro i j hEq
  exact (edgeIdx_inj hk hW hEq).1


/-- Exact rational product weight of a Boolean assignment `Γ : (Fin M → Bool)` where each coordinate
is independently `true` with probability `p` and `false` with probability `1 - p`. -/
def prodWeight {M : Nat} (p : ℚ) (Γ : (Fin M → Bool)) : ℚ :=
  ∏ e : Fin M, if Γ e then p else 1 - p

/-- Product probability of an event `P : (Fin M → Bool) → Prop` under `prodWeight p`. -/
def prodProb {M : Nat} (p : ℚ) (P : (Fin M → Bool) → Prop) [DecidablePred P] : ℚ :=
  ∑ Γ : (Fin M → Bool), if P Γ then prodWeight p Γ else 0

/-- `prodWeight p Γ ≥ 0` whenever `0 ≤ p ≤ 1`. -/
theorem prodWeight_nonneg {M : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Γ : (Fin M → Bool)) :
    0 ≤ prodWeight p Γ :=
  Finset.prod_nonneg fun e _ => by split_ifs <;> linarith

/-- Exact normalization: `∑ Γ : (Fin M → Bool), prodWeight p Γ = 1`. -/
theorem sum_prodWeight {M : Nat} (p : ℚ) :
    ∑ Γ : (Fin M → Bool), prodWeight p Γ = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => if b then p else 1 - p)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel, Finset.prod_const_one] at h
  exact h.symm

/-- `prodProb p P ≥ 0` for `0 ≤ p ≤ 1`. -/
theorem prodProb_nonneg {M : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Fin M → Bool) → Prop) [DecidablePred P] : 0 ≤ prodProb p P :=
  Finset.sum_nonneg fun Γ _ => by split_ifs; exact prodWeight_nonneg hp0 hp1 Γ; exact le_refl 0

/-- Monotonicity of `prodProb`. -/
theorem prodProb_mono {M : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : (Fin M → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ Γ, P Γ → Q Γ) : prodProb p P ≤ prodProb p Q := by
  apply Finset.sum_le_sum
  intro Γ _
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (h Γ h1) h2
  · exact prodWeight_nonneg hp0 hp1 Γ
  · exact le_refl 0

/-- Finite union bound for `prodProb`. -/
theorem prodProb_exists_le {M : Nat} {ι : Type*} (I : Finset ι) {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ι → (Fin M → Bool) → Prop)
    [∀ i, DecidablePred (P i)] [DecidablePred (fun Γ => ∃ i ∈ I, P i Γ)] :
    prodProb p (fun Γ => ∃ i ∈ I, P i Γ) ≤ ∑ i ∈ I, prodProb p (P i) := by
  unfold prodProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro Γ _
  have hw := prodWeight_nonneg hp0 hp1 Γ
  by_cases hex : ∃ i ∈ I, P i Γ
  · simp only [hex, ↓reduceIte]
    obtain ⟨i₀, hi₀, hP₀⟩ := hex
    calc prodWeight p Γ
        = (if P i₀ Γ then prodWeight p Γ else 0) := by simp [hP₀]
      _ ≤ ∑ i ∈ I, if P i Γ then prodWeight p Γ else 0 :=
          Finset.single_le_sum (f := fun i => if P i Γ then prodWeight p Γ else 0)
            (fun i _ => by split_ifs <;> linarith) hi₀
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> linarith

/-- Exact cylinder probability: `Pr[∀ e ∈ S, Γ e = true] = p ^ S.card`. -/
theorem prodProb_all_true {M : Nat} (p : ℚ) (S : Finset (Fin M)) :
    prodProb p (fun Γ => ∀ e ∈ S, Γ e = true) = p ^ S.card := by
  unfold prodProb prodWeight
  have hterm : ∀ Γ : (Fin M → Bool),
      (if ∀ e ∈ S, Γ e = true then ∏ e : Fin M, (if Γ e then p else 1 - p) else 0) =
      ∏ e : Fin M, (if e ∈ S then (if Γ e then p else 0) else (if Γ e then p else 1 - p)) := by
    intro Γ
    split_ifs with h
    · apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ S
      · simp [he, h e he]
      · simp [he]
    · push Not at h
      obtain ⟨e₀, he₀S, he₀f⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e₀)
      simp [he₀S, he₀f]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (e : Fin M) (b : Bool) =>
    if e ∈ S then (if b then p else 0) else (if b then p else 1 - p))]
  calc ∏ e : Fin M, ∑ b : Bool, (if e ∈ S then (if b then p else 0) else (if b then p else 1 - p))
      = ∏ e : Fin M, (if e ∈ S then p else 1) := by
          apply Finset.prod_congr rfl
          intro e _
          by_cases he : e ∈ S <;> simp [Fintype.sum_bool, he]
    _ = p ^ S.card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 2; ext e; simp

/-- Probability that at least `t` edges in a subset `E` are `true` is at most
`(E.card.choose t : ℚ) * p ^ t`. -/
theorem prodProb_card_filter_ge_le {M : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset (Fin M)) (t : Nat) :
    prodProb p (fun Γ => t ≤ (E.filter fun e => Γ e = true).card) ≤
      (E.card.choose t : ℚ) * p ^ t := by
  classical
  have himp : ∀ Γ : (Fin M → Bool),
      t ≤ (E.filter fun e => Γ e = true).card →
      ∃ S ∈ E.powersetCard t, ∀ e ∈ S, Γ e = true := by
    intro Γ hge
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩,
      fun e he => (Finset.mem_filter.mp (hSsub he)).2⟩
  calc prodProb p (fun Γ => t ≤ (E.filter fun e => Γ e = true).card)
      ≤ prodProb p (fun Γ => ∃ S ∈ E.powersetCard t, ∀ e ∈ S, Γ e = true) :=
        prodProb_mono hp0 hp1 himp
    _ ≤ ∑ S ∈ E.powersetCard t, prodProb p (fun Γ => ∀ e ∈ S, Γ e = true) :=
        prodProb_exists_le (E.powersetCard t) hp0 hp1 _
    _ = ∑ S ∈ E.powersetCard t, p ^ t := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [prodProb_all_true, (Finset.mem_powersetCard.mp hS).2]
    _ = (E.card.choose t : ℚ) * p ^ t := by
        simp [Finset.card_powersetCard]



/-- Canonical slice of a cylinder pathset onto `S`: fixes coordinates outside `S` to `0`. -/
def canonSlice {k W : Nat} (hW : 1 ≤ W) (S : Finset (Fin (k + 1)))
    (A : CylPathset k W) : CylPathset k W :=
  A.filter fun x => ∀ v, v ∉ S → x v = ⟨0, hW⟩

/-- For a cylinder pathset depending on `S`, `A.card = (canonSlice hW S A).card * W ^ (k + 1 - S.card)`,
so `((canonSlice hW S A).card : ℚ) = (W : ℚ) ^ S.card * density A`. -/
theorem card_canonSlice_eq_mul_density {k W : Nat} (hW : 1 ≤ W)
    {S : Finset (Fin (k + 1))} {A : CylPathset k W} (hdep : DependsOn S A) :
    ((canonSlice hW S A).card : ℚ) = (W : ℚ) ^ S.card * density A := by
  let projS (x : PathTuple k W) : PathTuple k W :=
    fun v => if v ∈ S then x v else ⟨0, hW⟩
  have hmaps : ∀ x ∈ A, projS x ∈ canonSlice hW S A := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨(hdep x (projS x) (fun v hv => by simp [projS, hv])).mp hx,
      fun v hv => by simp [projS, hv]⟩
  have hfib : ∀ y ∈ canonSlice hW S A,
      (A.filter fun x => projS x = y).card = W ^ (k + 1 - S.card) := by
    intro y hy
    have hyA := (Finset.mem_filter.mp hy).1
    let emb : ({v : Fin (k + 1) // v ∈ Sᶜ} → Fin W) → PathTuple k W := fun z v =>
      if hv : v ∈ S then y v else z ⟨v, Finset.mem_compl.mpr hv⟩
    have hinj : Function.Injective emb := by
      intro z₁ z₂ hEq
      funext ⟨v, hv⟩
      have hnot : v ∉ S := Finset.mem_compl.mp hv
      have := congrFun hEq v
      simpa [emb, hnot] using this
    have himg : A.filter (fun x => projS x = y) = Finset.univ.image emb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨_, hpr⟩
        refine ⟨fun v => x v.val, ?_⟩
        funext v
        by_cases hv : v ∈ S
        · have := congrFun hpr v; simpa [emb, projS, hv] using this.symm
        · simp [emb, hv]
      · rintro ⟨z, rfl⟩
        refine ⟨(hdep y (emb z) (fun v hv => by simp [emb, hv])).mp hyA, ?_⟩
        funext v
        by_cases hv : v ∈ S
        · simp [projS, emb, hv]
        · simp [projS, hv, (Finset.mem_filter.mp hy).2 v hv]
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  have hcardA : A.card = (canonSlice hW S A).card * W ^ (k + 1 - S.card) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := projS) (t := canonSlice hW S A) hmaps]
    calc ∑ y ∈ canonSlice hW S A, (A.filter fun x => projS x = y).card
        = ∑ _y ∈ canonSlice hW S A, W ^ (k + 1 - S.card) := Finset.sum_congr rfl hfib
      _ = (canonSlice hW S A).card * W ^ (k + 1 - S.card) := by simp
  have hWpos : (0 : ℚ) < (W : ℚ) := by exact_mod_cast (show 0 < W by omega)
  have hSle : S.card ≤ k + 1 := by simpa using Finset.card_le_univ S
  unfold density
  rw [hcardA, Nat.cast_mul, Nat.cast_pow]
  have hpow : (W : ℚ) ^ (k + 1) = (W : ℚ) ^ S.card * (W : ℚ) ^ (k + 1 - S.card) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  have hne1 : (W : ℚ) ^ S.card ≠ 0 := pow_ne_zero _ (ne_of_gt hWpos)
  have hne2 : (W : ℚ) ^ (k + 1 - S.card) ≠ 0 := pow_ne_zero _ (ne_of_gt hWpos)
  field_simp [hne1, hne2]

/-- A pathset `A : CylPathset k W` is **`G`-critical** (with parameter `m`) if it depends on
`G.verts`, violates ONLY the top density constraint `m⁻¹ ^ G.compCount < density A`, and
satisfies `condDensity (G.verts \ S) A ≤ m⁻¹ ^ (G.compCount - s)` for every nonempty proper
respecting vertex subset `S ⊂ G.verts` intersecting `s` components of `G` (equivalently:
`condDensity T A ≤ m⁻¹ ^ (G.restrict T).compCount` for every proper nonempty `G`-respecting
`T ⊂ G.verts`). -/
def IsCritical {k W : Nat} (m : ℚ) (G : PatternGraph k) (A : CylPathset k W) : Prop :=
  G.Nonempty ∧ DependsOn G.verts A ∧
  m⁻¹ ^ G.compCount < density A ∧
  ∀ T : Finset (Fin (k + 1)), IsRespecting G T → T ⊆ G.verts → T ≠ G.verts →
    condDensity T A ≤ m⁻¹ ^ (G.restrict T).compCount

/-- Edge overlap between two tuples `x, y : PathTuple k W` on pattern graph `G`. -/
def edgeOverlap {k W : Nat} (G : PatternGraph k) (x y : PathTuple k W) : PatternGraph k :=
  G.filter fun i => x i.castSucc = y i.castSucc ∧ x i.succ = y i.succ

/-- Cardinality of `pathEdges G x ∪ pathEdges G y` equals `2 * G.card - (edgeOverlap G x y).card`. -/
theorem card_pathEdges_union {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W)
    (G : PatternGraph k) (x y : PathTuple k W) :
    (pathEdges G x ∪ pathEdges G y).card = 2 * G.card - (edgeOverlap G x y).card := by
  have hinter : pathEdges G x ∩ pathEdges G y = pathEdges (edgeOverlap G x y) x := by
    ext e
    simp only [Finset.mem_inter, pathEdges, edgeOverlap, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, hEq⟩⟩
      obtain ⟨hji, ha, hb⟩ := edgeIdx_inj hk hW hEq
      subst hji
      exact ⟨j, ⟨hj, ha.symm, hb.symm⟩, rfl⟩
    · rintro ⟨i, ⟨hi, ha, hb⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, ⟨i, hi, by rw [ha, hb]⟩⟩
  have hu := Finset.card_union_add_card_inter (pathEdges G x) (pathEdges G y)
  rw [hinter, card_pathEdges hk hW, card_pathEdges hk hW, card_pathEdges hk hW] at hu
  omega

/-- Number of pairs `(x, y) ∈ (canonSlice hW G.verts A)^2` whose overlap contains `T` (so `x` and `y`
agree on `T.verts`) is at most `(canonSlice hW G.verts A).card * W ^ (G.verts.card - T.verts.card) *
condDensity (G.verts \ T.verts) A`. -/
theorem card_overlap_pairs_le {k W : Nat} (hW : 1 ≤ W)
    {G T : PatternGraph k} (hTG : T ⊆ G) {A : CylPathset k W} (hdep : DependsOn G.verts A) :
    let CA := canonSlice hW G.verts A
    (((CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = T).card : ℚ) ≤
      (CA.card : ℚ) * (W : ℚ) ^ (G.verts.card - T.verts.card) *
        condDensity (G.verts \ T.verts) A := by
  intro CA
  -- Every pair `(x, y)` with `edgeOverlap G x y = T` agrees on `S := T.verts`, so project to `S`.
  let S := T.verts
  have hSsub : S ⊆ G.verts := verts_mono hTG
  let projS (x : PathTuple k W) : PathTuple k W := fun v => if v ∈ S then x v else ⟨0, hW⟩
  let Z := CA.image projS
  have hsub_pairs : (CA ×ˢ CA).filter (fun p => edgeOverlap G p.1 p.2 = T) ⊆
      Z.biUnion fun z => (CA.filter fun x => projS x = z) ×ˢ (CA.filter fun y => projS y = z) := by
    intro p hp
    obtain ⟨hpCA, hov⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpCA
    refine Finset.mem_biUnion.mpr ⟨projS p.1, Finset.mem_image_of_mem _ hx,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, rfl⟩,
        Finset.mem_filter.mpr ⟨hy, ?_⟩⟩⟩
    funext v
    by_cases hv : v ∈ S
    · obtain ⟨i, hiT, hvi⟩ := mem_verts_iff.mp hv
      have hiOv : i ∈ edgeOverlap G p.1 p.2 := hov.symm ▸ hiT
      have hpair := (Finset.mem_filter.mp hiOv).2
      rcases hvi with rfl | rfl
      · simp [projS, hv, hpair.1]
      · simp [projS, hv, hpair.2]
    · simp [projS, hv]
  -- For each `z`, map `x ∈ CA.filter (projS · = z)` injectively into
  -- `canonSlice (G.verts \ S) (restrict (G.verts \ S) z A)`.
  have hfib_le : ∀ z : PathTuple k W,
      ((CA.filter fun x => projS x = z).card : ℚ) ≤
        (W : ℚ) ^ (G.verts.card - S.card) * condDensity (G.verts \ S) A := by
    intro z
    let shift (x : PathTuple k W) : PathTuple k W :=
      fun v => if v ∈ G.verts \ S then x v else ⟨0, hW⟩
    have hinj : Set.InjOn shift (CA.filter fun x => projS x = z) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := Finset.mem_filter.mp hx₁
      have h2 := Finset.mem_filter.mp hx₂
      have hx₁0 := (Finset.mem_filter.mp h1.1).2
      have hx₂0 := (Finset.mem_filter.mp h2.1).2
      funext v
      by_cases hvG : v ∈ G.verts
      · by_cases hvS : v ∈ S
        · have c1 := congrFun h1.2 v
          have c2 := congrFun h2.2 v
          simp only [projS, hvS, ↓reduceIte] at c1 c2
          exact c1.trans c2.symm
        · have hvD : v ∈ G.verts \ S := Finset.mem_sdiff.mpr ⟨hvG, hvS⟩
          have c := congrFun hEq v
          simp only [shift, hvD, ↓reduceIte] at c
          exact c
      · exact (hx₁0 v hvG).trans (hx₂0 v hvG).symm
    have hsub_f : (CA.filter fun x => projS x = z).image shift ⊆
        canonSlice hW (G.verts \ S) (restrict (G.verts \ S) z A) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxCA, hpr⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxA, _⟩ := Finset.mem_filter.mp hxCA
      refine Finset.mem_filter.mpr ⟨mem_restrict_iff.mpr ?_,
        fun v hv => by simp only [shift, hv, ↓reduceIte]⟩
      refine (hdep x (coordSwap (G.verts \ S) (shift x) z) (fun v hvG => ?_)).mp hxA
      by_cases hvS : v ∈ S
      · have hvnot : v ∉ G.verts \ S := fun h => (Finset.mem_sdiff.mp h).2 hvS
        have c := congrFun hpr v
        simp only [coordSwap, hvnot, ↓reduceIte]
        simpa [projS, hvS] using c
      · have hvD : v ∈ G.verts \ S := Finset.mem_sdiff.mpr ⟨hvG, hvS⟩
        simp only [coordSwap, shift, hvD, ↓reduceIte]
    have hcard_le : (CA.filter fun x => projS x = z).card ≤
        (canonSlice hW (G.verts \ S) (restrict (G.verts \ S) z A)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub_f
    have hdep_res : DependsOn (G.verts \ S) (restrict (G.verts \ S) z A) :=
      dependsOn_restrict _ _ _
    have hcs := card_canonSlice_eq_mul_density hW hdep_res
    rw [Finset.card_sdiff_of_subset hSsub] at hcs
    calc ((CA.filter fun x => projS x = z).card : ℚ)
        ≤ ((canonSlice hW (G.verts \ S) (restrict (G.verts \ S) z A)).card : ℚ) := by exact_mod_cast hcard_le
      _ = (W : ℚ) ^ (G.verts.card - S.card) * density (restrict (G.verts \ S) z A) := hcs
      _ ≤ (W : ℚ) ^ (G.verts.card - S.card) * condDensity (G.verts \ S) A :=
          mul_le_mul_of_nonneg_left (density_restrict_le_condDensity hW _ _ _) (by positivity)
  have hcard_sum : (((CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = T).card : ℚ) ≤
      ∑ z ∈ Z, ((CA.filter fun x => projS x = z).card : ℚ) * ((CA.filter fun x => projS x = z).card : ℚ) := by
    have hnat : ((CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = T).card ≤
        ∑ z ∈ Z, (CA.filter fun x => projS x = z).card * (CA.filter fun x => projS x = z).card := by
      calc ((CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = T).card
          ≤ (Z.biUnion fun z => (CA.filter fun x => projS x = z) ×ˢ (CA.filter fun y => projS y = z)).card :=
            Finset.card_le_card hsub_pairs
        _ ≤ ∑ z ∈ Z, ((CA.filter fun x => projS x = z) ×ˢ (CA.filter fun y => projS y = z)).card :=
            Finset.card_biUnion_le
        _ = ∑ z ∈ Z, (CA.filter fun x => projS x = z).card * (CA.filter fun x => projS x = z).card := by
            simp [Finset.card_product]
    exact_mod_cast hnat
  have hpartCA : (∑ z ∈ Z, ((CA.filter fun x => projS x = z).card : ℚ)) = (CA.card : ℚ) := by
    have hnat : ∑ z ∈ Z, (CA.filter fun x => projS x = z).card = CA.card :=
      (Finset.card_eq_sum_card_fiberwise (f := projS) (s := CA) (t := Z)
        (fun x hx => Finset.mem_image_of_mem _ hx)).symm
    exact_mod_cast hnat
  calc (((CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = T).card : ℚ)
      ≤ ∑ z ∈ Z, ((CA.filter fun x => projS x = z).card : ℚ) *
          ((W : ℚ) ^ (G.verts.card - S.card) * condDensity (G.verts \ S) A) :=
        le_trans hcard_sum (Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hfib_le z) (by positivity))
    _ = (∑ z ∈ Z, ((CA.filter fun x => projS x = z).card : ℚ)) *
          ((W : ℚ) ^ (G.verts.card - S.card) * condDensity (G.verts \ S) A) :=
        (Finset.sum_mul _ _ _).symm
    _ = (CA.card : ℚ) * (W : ℚ) ^ (G.verts.card - S.card) * condDensity (G.verts \ S) A := by
        rw [hpartCA, mul_assoc]

/-- Component-count inequality for a nonempty subgraph `T ⊆ G`: letting `T_away := G.away T.verts`
(the components of `G` disjoint from `T.verts`), we have
`T.verts.card - T.card ≥ G.compCount - T_away.compCount ≥ 1`. -/
theorem overlap_compCount_bounds {k : Nat} {G T : PatternGraph k}
    (hTne : T.Nonempty) (hTG : T ⊆ G) :
    let s := G.compCount - (G.away T.verts).compCount
    1 ≤ s ∧ s ≤ T.verts.card - T.card ∧ s ≤ G.compCount := by
  intro s
  have hTA_sub : G.away T.verts ⊆ G := restrict_subset G _
  -- Every left endpoint of `G.away T.verts` is a left endpoint of `G` whose component avoids `T.verts`.
  have hle_cc : (G.away T.verts).compCount ≤ G.compCount := by
    rw [compCount_eq_card_leftEnds, compCount_eq_card_leftEnds]
    rw [PatternGraph.away, leftEnds_restrict_of_respecting (isRespecting_awayVerts G T.verts)]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  -- At least one component of `G` meets `T.verts`, so `(G.away T.verts).compCount < G.compCount`.
  have hlt_cc : (G.away T.verts).compCount < G.compCount := by
    obtain ⟨e, heT⟩ := hTne
    have hv : e.castSucc ∈ G.verts := mem_verts_iff.mpr ⟨e, hTG heT, Or.inl rfl⟩
    obtain ⟨u, huL, huP, _⟩ := exists_unique_leftEnd hv
    rw [compCount_eq_card_leftEnds, compCount_eq_card_leftEnds, PatternGraph.away,
      leftEnds_restrict_of_respecting (isRespecting_awayVerts G T.verts)]
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    have huA := (Finset.mem_filter.mp (hsub huL)).2
    have hno := (Finset.mem_filter.mp huA).2
    exact hno e.castSucc (mem_verts_iff.mpr ⟨e, heT, Or.inl rfl⟩) huP
  -- Every left endpoint of `G` NOT in `G.away T.verts` connects to some left endpoint of `T`,
  -- giving an injection from `(G.leftEnds \ (G.away T.verts).leftEnds)` into `T.leftEnds`?
  -- Even cleaner: `G.leftEnds.filter (· ∉ awayVerts G T.verts)` injects into `T.leftEnds`!
  -- Because each `u ∈ G.leftEnds` hitting `T.verts` hits some vertex `w ∈ T.verts`, whose unique
  -- `T`-leftEnd `u_T ∈ T.leftEnds` is in the SAME component of `G` as `u`, so `u` is uniquely
  -- determined by `u_T`!
  have hs_le_T : s ≤ T.compCount := by
    let hit := G.leftEnds.filter (fun u => u ∉ awayVerts G T.verts)
    have hhit_card : hit.card = s := by
      have h1 : (G.away T.verts).leftEnds = G.leftEnds.filter (fun u => u ∈ awayVerts G T.verts) :=
        leftEnds_restrict_of_respecting (isRespecting_awayVerts G T.verts)
      have h2 := Finset.card_filter_add_card_filter_not (s := G.leftEnds)
        (p := fun u => u ∈ awayVerts G T.verts)
      rw [← h1, ← compCount_eq_card_leftEnds, ← compCount_eq_card_leftEnds] at h2
      dsimp only [s, hit]; omega
    have hex : ∀ u ∈ hit, ∃ v ∈ T.leftEnds, PathConnected G u v := by
      intro u hu
      have huL := (Finset.mem_filter.mp hu).1
      have hunot := (Finset.mem_filter.mp hu).2
      have huV : u ∈ G.verts := (Finset.mem_sdiff.mp huL).1
      have hhit : ∃ w ∈ T.verts, PathConnected G u w := by
        by_contra hno
        exact hunot (Finset.mem_filter.mpr ⟨huV, fun w hw hpc => hno ⟨w, hw, hpc⟩⟩)
      obtain ⟨w, hwT, hpcuw⟩ := hhit
      obtain ⟨v, hvL, hvPT, _⟩ := exists_unique_leftEnd hwT
      exact ⟨v, hvL, pathConnected_trans hpcuw (pathConnected_symm (pathConnected_mono hTG hvPT))⟩
    classical
    choose f hfL hfP using fun (u : {u // u ∈ hit}) => hex u.val u.property
    have hinj : Function.Injective f := by
      intro u₁ u₂ hEq
      have hpc12 : PathConnected G u₁.val u₂.val :=
        pathConnected_trans (hfP u₁) (pathConnected_symm (hEq ▸ hfP u₂))
      have h1L := (Finset.mem_filter.mp u₁.property).1
      have h2L := (Finset.mem_filter.mp u₂.property).1
      obtain ⟨_, _, _, huniq⟩ := exists_unique_leftEnd (Finset.mem_sdiff.mp h1L).1
      have heq12 : u₁.val = u₂.val :=
        (huniq u₁.val h1L (pathConnected_refl (Finset.mem_sdiff.mp h1L).1)).trans
          (huniq u₂.val h2L (pathConnected_symm hpc12)).symm
      exact Subtype.ext heq12
    have hsub : (Finset.univ : Finset {u // u ∈ hit}).image f ⊆ T.leftEnds := fun v hv => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv; exact hfL u
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hhit_card,
      ← compCount_eq_card_leftEnds] at hc
    exact hc
  refine ⟨by omega, ?_, by omega⟩
  simpa [PatternGraph.compCount] using hs_le_T

/-- **Chebyshev Concentration for Critical Pathsets (Rossman Lemma 7.2 over exact `ℚ`):**
Let `G` be nonempty, `A` be `G`-critical with `m = (W : ℚ) * (2 : ℚ)⁻¹ ^ u` (`1 ≤ u`, `1 ≤ W`),
and let `q = (W : ℚ)⁻¹ * (2 : ℚ)⁻¹ ^ α` where `α * k ≤ u / 2`.
Defining `Z(X) := #{x ∈ canonSlice hW G.verts A : pathEdges G x ⊆ X}`, we have
`E_X[Z] = λ > 2 ^ (u / 2)` and
`Pr_{X ~ q}[Z(X) ≤ (2 : ℚ) ^ (u / 2 - 1)] ≤ 4 * (1 + (2 : ℚ) ^ k) * (2 : ℚ)⁻¹ ^ (u / 2)`. -/
theorem critical_chebyshev_conc {k W u α : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W) (_hu : 2 ≤ u)
    (hα : α * k ≤ u / 2)
    {G : PatternGraph k} {A : CylPathset k W}
    (hcrit : IsCritical ((W : ℚ) * (2 : ℚ)⁻¹ ^ u) G A) :
    let q : ℚ := (W : ℚ)⁻¹ * (2 : ℚ)⁻¹ ^ α
    let CA := canonSlice hW G.verts A
    prodProb q (fun X : (Fin (k * W * W) → Bool) =>
      ((CA.filter fun x => ∀ e ∈ pathEdges G x, X e = true).card : ℚ) ≤ (2 : ℚ) ^ (u / 2) / 2) ≤
      4 * (1 + (2 : ℚ) ^ k) * (2 : ℚ)⁻¹ ^ (u / 2) := by
  classical
  intro q CA
  let m : ℚ := (W : ℚ) * (2 : ℚ)⁻¹ ^ u
  have hWpos : (0 : ℚ) < (W : ℚ) := by exact_mod_cast (show 0 < W by omega)
  have hm_pos : 0 < m := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq_le_W : q ≤ (W : ℚ)⁻¹ := by
    have h1 : (2 : ℚ)⁻¹ ^ α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc q = (W : ℚ)⁻¹ * (2 : ℚ)⁻¹ ^ α := rfl
      _ ≤ (W : ℚ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (W : ℚ)⁻¹ := mul_one _
  have hq1 : q ≤ 1 := le_trans hq_le_W (inv_le_one_of_one_le₀ (by exact_mod_cast hW))
  let Z : (Fin (k * W * W) → Bool) → ℚ := fun X =>
    ((CA.filter fun x => ∀ e ∈ pathEdges G x, X e = true).card : ℚ)
  let lam : ℚ := (CA.card : ℚ) * q ^ G.card
  -- Step 1: First moment `E[Z] = lam`.
  have hEZ : ∑ X : (Fin (k * W * W) → Bool), prodWeight q X * Z X = lam := by
    have hZ_sum : ∀ X, Z X = ∑ x ∈ CA, if ∀ e ∈ pathEdges G x, X e = true then (1 : ℚ) else 0 := by
      intro X; simp [Z, Finset.sum_boole]
    simp_rw [hZ_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ x ∈ CA, ∑ X : (Fin (k * W * W) → Bool),
            prodWeight q X * (if ∀ e ∈ pathEdges G x, X e = true then (1 : ℚ) else 0)
        = ∑ x ∈ CA, prodProb q (fun X => ∀ e ∈ pathEdges G x, X e = true) := by
            apply Finset.sum_congr rfl; intro x _
            unfold prodProb; apply Finset.sum_congr rfl; intro X _; split_ifs <;> ring
      _ = ∑ _x ∈ CA, q ^ G.card := by
            apply Finset.sum_congr rfl; intro x _
            rw [prodProb_all_true, card_pathEdges hk hW]
      _ = lam := by simp [lam]
  -- Step 2: Lower bound on `lam`: `2 ^ (u * G.compCount - α * G.card) < lam`.
  have hG_le_k : G.card ≤ k := by simpa using Finset.card_le_univ G
  have hαG : α * G.card ≤ u / 2 := Nat.le_trans (Nat.mul_le_mul_left α hG_le_k) hα
  have hcc_pos : 1 ≤ G.compCount := compCount_pos_of_nonempty hcrit.1
  have hCA_lb : (W : ℚ) ^ G.card * (2 : ℚ) ^ (u * G.compCount) < (CA.card : ℚ) := by
    have hcs := card_canonSlice_eq_mul_density hW hcrit.2.1
    have hden := hcrit.2.2.1
    have hW_ne : (W : ℚ) ≠ 0 := ne_of_gt hWpos
    have hvc : G.verts.card = G.card + G.compCount := by
      have := card_le_verts_card G
      unfold PatternGraph.compCount; omega
    have hm_inv : m⁻¹ ^ G.compCount = ((W : ℚ) ^ G.compCount)⁻¹ * (2 : ℚ) ^ (u * G.compCount) := by
      dsimp only [m]
      rw [mul_inv, mul_pow, inv_pow (W : ℚ) G.compCount, inv_pow (2 : ℚ) u, inv_inv, ← pow_mul]
    calc (W : ℚ) ^ G.card * (2 : ℚ) ^ (u * G.compCount)
        = (W : ℚ) ^ G.verts.card * m⁻¹ ^ G.compCount := by
            rw [hvc, pow_add, hm_inv]
            have hne : (W : ℚ) ^ G.compCount ≠ 0 := pow_ne_zero _ hW_ne
            field_simp [hne]
      _ < (W : ℚ) ^ G.verts.card * density A :=
            mul_lt_mul_of_pos_left hden (by positivity)
      _ = (CA.card : ℚ) := hcs.symm
  have hlam_lb_gen : (2 : ℚ) ^ (u * G.compCount) * (2 : ℚ)⁻¹ ^ (α * G.card) < lam := by
    have hqpow : q ^ G.card = ((W : ℚ) ^ G.card)⁻¹ * (2 : ℚ)⁻¹ ^ (α * G.card) := by
      dsimp only [q]; rw [mul_pow, inv_pow, ← pow_mul]
    have hWne : (W : ℚ) ^ G.card ≠ 0 := pow_ne_zero _ (ne_of_gt hWpos)
    calc (2 : ℚ) ^ (u * G.compCount) * (2 : ℚ)⁻¹ ^ (α * G.card)
        = ((W : ℚ) ^ G.card * (2 : ℚ) ^ (u * G.compCount)) * q ^ G.card := by
            rw [hqpow]; field_simp [hWne]
      _ < (CA.card : ℚ) * q ^ G.card := mul_lt_mul_of_pos_right hCA_lb (by positivity)
  have hlam_lb : (2 : ℚ) ^ (u / 2) ≤ lam := by
    have hpow : (2 : ℚ) ^ (u / 2) ≤ (2 : ℚ) ^ (u * G.compCount) * (2 : ℚ)⁻¹ ^ (α * G.card) := by
      have hexp : u / 2 + α * G.card ≤ u * G.compCount := by
        have : u ≤ u * G.compCount := Nat.le_mul_of_pos_right u hcc_pos
        omega
      have h1 : (2 : ℚ) ^ (u / 2 + α * G.card) ≤ (2 : ℚ) ^ (u * G.compCount) :=
        pow_le_pow_right₀ (by norm_num) hexp
      rw [pow_add] at h1
      have h2ne : (2 : ℚ) ^ (α * G.card) ≠ 0 := by positivity
      calc (2 : ℚ) ^ (u / 2)
          = (2 : ℚ) ^ (u / 2) * (2 : ℚ) ^ (α * G.card) * (2 : ℚ)⁻¹ ^ (α * G.card) := by
            rw [inv_pow, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
        _ ≤ (2 : ℚ) ^ (u * G.compCount) * (2 : ℚ)⁻¹ ^ (α * G.card) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    exact le_of_lt (lt_of_le_of_lt hpow hlam_lb_gen)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lb
  -- Step 3: Second moment `E[Z^2] = ∑_{x,y ∈ CA} q^{|E_x ∪ E_y|} ≤ lam^2 + lam + Upsilon`.
  let Upsilon : ℚ :=
    ∑ p ∈ (CA ×ˢ CA).filter (fun p => (edgeOverlap G p.1 p.2).Nonempty ∧ edgeOverlap G p.1 p.2 ≠ G),
      q ^ (2 * G.card - (edgeOverlap G p.1 p.2).card)
  have hVar_le : ∑ X : (Fin (k * W * W) → Bool), prodWeight q X * (Z X - lam) ^ 2 ≤ lam + Upsilon := by
    have hZ2 : ∑ X : (Fin (k * W * W) → Bool), prodWeight q X * (Z X) ^ 2 =
        ∑ p ∈ CA ×ˢ CA, q ^ (2 * G.card - (edgeOverlap G p.1 p.2).card) := by
      have hsq : ∀ X, (Z X) ^ 2 =
          ∑ p ∈ CA ×ˢ CA,
            if ∀ e ∈ pathEdges G p.1 ∪ pathEdges G p.2, X e = true then (1 : ℚ) else 0 := by
        intro X
        rw [sq, Finset.sum_product]
        have hZ1 : Z X = ∑ x ∈ CA, if ∀ e ∈ pathEdges G x, X e = true then (1 : ℚ) else 0 := by
          simp [Z, Finset.sum_boole]
        rw [hZ1, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        simp only [Finset.mem_union, or_imp, forall_and]
        split_ifs <;> simp_all
      simp_rw [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      have hpr := prodProb_all_true q (pathEdges G p.1 ∪ pathEdges G p.2)
      rw [card_pathEdges_union hk hW] at hpr
      rw [← hpr]; unfold prodProb
      apply Finset.sum_congr rfl; intro X _; split_ifs <;> ring
    -- Split `CA ×ˢ CA` into: `overlap = ∅` (`≤ lam^2`), `overlap = G` (`= lam`), and `∅ ⊂ overlap ⊂ G` (`= Upsilon`).
    have hsplit : ∑ p ∈ CA ×ˢ CA, q ^ (2 * G.card - (edgeOverlap G p.1 p.2).card) ≤
        lam ^ 2 + lam + Upsilon := by
      let S0 := (CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = ∅
      let Sfull := (CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = G
      let Smid := (CA ×ˢ CA).filter fun p =>
        (edgeOverlap G p.1 p.2).Nonempty ∧ edgeOverlap G p.1 p.2 ≠ G
      have hpart : CA ×ˢ CA = S0 ∪ Sfull ∪ Smid := by
        ext p; simp only [S0, Sfull, Smid, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          by_cases h0 : edgeOverlap G p.1 p.2 = ∅
          · exact Or.inl (Or.inl ⟨hp, h0⟩)
          · by_cases hf : edgeOverlap G p.1 p.2 = G
            · exact Or.inl (Or.inr ⟨hp, hf⟩)
            · exact Or.inr ⟨hp, Finset.nonempty_iff_ne_empty.mpr h0, hf⟩
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      have hd1 : Disjoint S0 Sfull := Finset.disjoint_left.mpr fun p h1 h2 =>
        Finset.nonempty_iff_ne_empty.mp hcrit.1 ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2)
      have hd2 : Disjoint (S0 ∪ Sfull) Smid := Finset.disjoint_left.mpr fun p h1 h2 => by
        have hm := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with ha | hb
        · exact Finset.nonempty_iff_ne_empty.mp hm.1 (Finset.mem_filter.mp ha).2
        · exact hm.2 (Finset.mem_filter.mp hb).2
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
      have hS0_le : ∑ p ∈ S0, q ^ (2 * G.card - (edgeOverlap G p.1 p.2).card) ≤ lam ^ 2 := by
        have heq : ∑ p ∈ S0, q ^ (2 * G.card - (edgeOverlap G p.1 p.2).card) =
            (S0.card : ℚ) * q ^ (2 * G.card) := by
          calc ∑ p ∈ S0, q ^ (2 * G.card - (edgeOverlap G p.1 p.2).card)
              = ∑ _p ∈ S0, q ^ (2 * G.card) := Finset.sum_congr rfl fun p hp => by
                  rw [(Finset.mem_filter.mp hp).2]; simp
            _ = (S0.card : ℚ) * q ^ (2 * G.card) := by simp
        rw [heq]
        have hcle : (S0.card : ℚ) ≤ ((CA ×ˢ CA).card : ℚ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        calc (S0.card : ℚ) * q ^ (2 * G.card)
            ≤ ((CA ×ˢ CA).card : ℚ) * q ^ (2 * G.card) :=
              mul_le_mul_of_nonneg_right hcle (by positivity)
          _ = lam ^ 2 := by
              simp only [Finset.card_product, Nat.cast_mul, lam, sq, two_mul, pow_add]; ring
      have hSfull_eq : ∑ p ∈ Sfull, q ^ (2 * G.card - (edgeOverlap G p.1 p.2).card) = lam := by
        have hdiag : Sfull = CA.image (fun x => (x, x)) := by
          ext p
          simp only [Sfull, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          constructor
          · rintro ⟨⟨h1, h2⟩, hov⟩
            have heq : p.1 = p.2 := by
              funext v
              by_cases hv : v ∈ G.verts
              · obtain ⟨i, hiG, hvi⟩ := mem_verts_iff.mp hv
                have hiOv : i ∈ edgeOverlap G p.1 p.2 := hov.symm ▸ hiG
                have hp := (Finset.mem_filter.mp hiOv).2
                rcases hvi with rfl | rfl <;> [exact hp.1; exact hp.2]
              · exact ((Finset.mem_filter.mp h1).2 v hv).trans ((Finset.mem_filter.mp h2).2 v hv).symm
            exact ⟨p.1, h1, Prod.ext rfl heq⟩
          · rintro ⟨x, hx, rfl⟩
            refine ⟨⟨hx, hx⟩, ?_⟩
            ext i; simp [edgeOverlap]
        calc ∑ p ∈ Sfull, q ^ (2 * G.card - (edgeOverlap G p.1 p.2).card)
            = ∑ _p ∈ Sfull, q ^ G.card := Finset.sum_congr rfl fun p hp => by
                rw [(Finset.mem_filter.mp hp).2, show 2 * G.card - G.card = G.card by omega]
          _ = (Sfull.card : ℚ) * q ^ G.card := by simp
          _ = lam := by
              rw [hdiag, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
      linarith
    have hexpand : ∑ X : (Fin (k * W * W) → Bool), prodWeight q X * (Z X - lam) ^ 2 =
        (∑ X, prodWeight q X * (Z X) ^ 2) - lam ^ 2 := by
      have h1 : ∀ X, prodWeight q X * (Z X - lam) ^ 2 =
          prodWeight q X * (Z X) ^ 2 - 2 * lam * (prodWeight q X * Z X) + lam ^ 2 * prodWeight q X :=
        fun X => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hEZ, sum_prodWeight]
      ring
    rw [hexpand, hZ2]
    linarith
  -- Step 4: Bound `Upsilon ≤ 2 ^ k * lam * 2 ^ (u * (G.compCount - 1))`.
  have hUps_le : Upsilon ≤ (2 : ℚ) ^ k * lam * (2 : ℚ) ^ (u * (G.compCount - 1)) := by
    let MidG := G.powerset.filter fun T => T.Nonempty ∧ T ≠ G
    have hUps_fib : Upsilon = ∑ T ∈ MidG,
        (((CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = T).card : ℚ) *
          q ^ (2 * G.card - T.card) := by
      unfold Upsilon
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => edgeOverlap G p.1 p.2) (t := MidG)]
      · apply Finset.sum_congr rfl
        intro T hT
        have hT' := (Finset.mem_filter.mp hT).2
        have hfilt : ((CA ×ˢ CA).filter fun p => (edgeOverlap G p.1 p.2).Nonempty ∧
            edgeOverlap G p.1 p.2 ≠ G).filter (fun p => edgeOverlap G p.1 p.2 = T) =
            (CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = T := by
          ext p; simp only [Finset.mem_filter]; constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hT'.1, h2 ▸ hT'.2⟩, h2⟩
        rw [hfilt]
        calc ∑ p ∈ (CA ×ˢ CA).filter (fun p => edgeOverlap G p.1 p.2 = T),
                q ^ (2 * G.card - (edgeOverlap G p.1 p.2).card)
            = ∑ _p ∈ (CA ×ˢ CA).filter (fun p => edgeOverlap G p.1 p.2 = T),
                q ^ (2 * G.card - T.card) :=
              Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
          _ = _ := by simp
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), h⟩
    have hT_bound : ∀ T ∈ MidG,
        (((CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = T).card : ℚ) *
          q ^ (2 * G.card - T.card) ≤
        lam * (2 : ℚ) ^ (u * (G.compCount - 1)) := by
      intro T hT
      have hTG : T ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hTne : T.Nonempty := (Finset.mem_filter.mp hT).2.1
      have hTcard_le : T.card ≤ G.card := Finset.card_le_card hTG
      have hpairs := card_overlap_pairs_le hW hTG hcrit.2.1
      let Aw := awayVerts G T.verts
      have hAw_sub : Aw ⊆ G.verts \ T.verts := fun v hv =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1,
          Finset.disjoint_left.mp (awayVerts_disjoint G T.verts) hv⟩
      have hAw_resp : IsRespecting G Aw := isRespecting_awayVerts G T.verts
      have hAw_subG : Aw ⊆ G.verts := Finset.filter_subset _ _
      have hAw_neG : Aw ≠ G.verts := by
        obtain ⟨e, heT⟩ := hTne
        intro hEq
        have hv : e.castSucc ∈ Aw := hEq ▸ mem_verts_iff.mpr ⟨e, hTG heT, Or.inl rfl⟩
        exact Finset.disjoint_left.mp (awayVerts_disjoint G T.verts) hv
          (mem_verts_iff.mpr ⟨e, heT, Or.inl rfl⟩)
      have hmu_le : condDensity (G.verts \ T.verts) A ≤ m⁻¹ ^ (G.away T.verts).compCount := by
        calc condDensity (G.verts \ T.verts) A
            ≤ condDensity Aw A := condDensity_anti hW hAw_sub A
          _ ≤ m⁻¹ ^ (G.restrict Aw).compCount := hcrit.2.2.2 Aw hAw_resp hAw_subG hAw_neG
          _ = m⁻¹ ^ (G.away T.verts).compCount := rfl
      have hcomp := overlap_compCount_bounds hTne hTG
      set cA : Nat := (G.away T.verts).compCount
      have hcA_le : cA ≤ G.compCount - 1 := by omega
      have hvc : G.verts.card = G.card + G.compCount := by
        have := card_le_verts_card G; unfold PatternGraph.compCount; omega
      have hSsub : T.verts ⊆ G.verts := verts_mono hTG
      have hTvc : T.verts.card ≤ G.verts.card := Finset.card_le_card hSsub
      have hexp_W : G.verts.card - T.verts.card ≤ (G.card - T.card) + cA := by
        have h1 : G.compCount - cA ≤ T.verts.card - T.card := hcomp.2.1
        have h2 : T.card ≤ T.verts.card := card_le_verts_card T
        omega
      have hq_split : q ^ (2 * G.card - T.card) = q ^ G.card * q ^ (G.card - T.card) := by
        rw [← pow_add]; congr 1; omega
      have hm_inv : m⁻¹ ^ cA = ((W : ℚ) ^ cA)⁻¹ * (2 : ℚ) ^ (u * cA) := by
        dsimp only [m]
        rw [mul_inv, mul_pow, inv_pow (W : ℚ) cA, inv_pow (2 : ℚ) u, inv_inv, ← pow_mul]
      have hW_pow_le : (W : ℚ) ^ (G.verts.card - T.verts.card) ≤
          (W : ℚ) ^ (G.card - T.card) * (W : ℚ) ^ cA := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by exact_mod_cast hW) hexp_W
      have hq_pow_le : q ^ (G.card - T.card) ≤ ((W : ℚ) ^ (G.card - T.card))⁻¹ := by
        rw [← inv_pow]; exact pow_le_pow_left₀ hq0 hq_le_W _
      have h2_le : (2 : ℚ) ^ (u * cA) ≤ (2 : ℚ) ^ (u * (G.compCount - 1)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left u hcA_le)
      have hWne1 : (W : ℚ) ^ (G.card - T.card) ≠ 0 := pow_ne_zero _ (ne_of_gt hWpos)
      have hWne2 : (W : ℚ) ^ cA ≠ 0 := pow_ne_zero _ (ne_of_gt hWpos)
      calc (((CA ×ˢ CA).filter fun p => edgeOverlap G p.1 p.2 = T).card : ℚ) *
            q ^ (2 * G.card - T.card)
          ≤ ((CA.card : ℚ) * (W : ℚ) ^ (G.verts.card - T.verts.card) *
              condDensity (G.verts \ T.verts) A) * q ^ (2 * G.card - T.card) :=
            mul_le_mul_of_nonneg_right hpairs (by positivity)
        _ ≤ ((CA.card : ℚ) * ((W : ℚ) ^ (G.card - T.card) * (W : ℚ) ^ cA) *
              m⁻¹ ^ cA) * (q ^ G.card * q ^ (G.card - T.card)) := by
            rw [hq_split]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hW_pow_le (by positivity))
              hmu_le (condDensity_nonneg _ _) (by positivity)
        _ ≤ ((CA.card : ℚ) * ((W : ℚ) ^ (G.card - T.card) * (W : ℚ) ^ cA) *
              (((W : ℚ) ^ cA)⁻¹ * (2 : ℚ) ^ (u * cA))) *
              (q ^ G.card * ((W : ℚ) ^ (G.card - T.card))⁻¹) := by
            rw [hm_inv]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hq_pow_le (by positivity)) (by positivity)
        _ = lam * (2 : ℚ) ^ (u * cA) := by
            dsimp only [lam]; field_simp [hWne1, hWne2]
        _ ≤ lam * (2 : ℚ) ^ (u * (G.compCount - 1)) :=
            mul_le_mul_of_nonneg_left h2_le hlam_pos.le
    have hMid_card : (MidG.card : ℚ) ≤ (2 : ℚ) ^ k := by
      have hnat : MidG.card ≤ 2 ^ k := by
        calc MidG.card ≤ G.powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ G.card := Finset.card_powerset G
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hG_le_k
      exact_mod_cast hnat
    rw [hUps_fib]
    calc ∑ T ∈ MidG, _
        ≤ ∑ _T ∈ MidG, (lam * (2 : ℚ) ^ (u * (G.compCount - 1))) := Finset.sum_le_sum hT_bound
      _ = (MidG.card : ℚ) * (lam * (2 : ℚ) ^ (u * (G.compCount - 1))) := by simp
      _ ≤ (2 : ℚ) ^ k * (lam * (2 : ℚ) ^ (u * (G.compCount - 1))) :=
          mul_le_mul_of_nonneg_right hMid_card (by positivity)
      _ = (2 : ℚ) ^ k * lam * (2 : ℚ) ^ (u * (G.compCount - 1)) := by ring
  -- Step 5: Chebyshev's inequality: `Z(X) ≤ 2^(u/2)/2 ≤ lam/2` implies `(Z(X) - lam)^2 ≥ lam^2 / 4`.
  have hCheb : prodProb q (fun X => Z X ≤ (2 : ℚ) ^ (u / 2) / 2) * (lam ^ 2 / 4) ≤
      lam + Upsilon := by
    have h1 : prodProb q (fun X => Z X ≤ (2 : ℚ) ^ (u / 2) / 2) * (lam ^ 2 / 4) ≤
        ∑ X : (Fin (k * W * W) → Bool), prodWeight q X * (Z X - lam) ^ 2 := by
      unfold prodProb
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro X _
      have hw := prodWeight_nonneg hq0 hq1 X
      split_ifs with hZ
      · have hdiff : lam / 2 ≤ lam - Z X := by linarith
        have hsq : lam ^ 2 / 4 ≤ (Z X - lam) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq hw
      · rw [zero_mul]; exact mul_nonneg hw (sq_nonneg _)
    exact le_trans h1 hVar_le
  -- Step 6: Divide by `lam^2 / 4`: `4 / lam + 4 * Upsilon / lam^2 ≤ 4 * (1 + 2^k) * 2 ^ (-(u/2))`.
  have h1_term : (1 : ℚ) / lam ≤ (2 : ℚ)⁻¹ ^ (u / 2) := by
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) hlam_lb
  have h2_term : Upsilon / lam ^ 2 ≤ (2 : ℚ) ^ k * (2 : ℚ)⁻¹ ^ (u / 2) := by
    have hlam_ratio : (2 : ℚ) ^ (u * (G.compCount - 1)) * (2 : ℚ) ^ (u / 2) ≤ lam := by
      have hexp : u * (G.compCount - 1) + u / 2 + α * G.card ≤ u * G.compCount := by
        have h1 : u * G.compCount = u * (G.compCount - 1) + u := by
          cases hc : G.compCount with
          | zero => omega
          | succ c' => simp [Nat.mul_succ]
        omega
      have h1 : (2 : ℚ) ^ (u * (G.compCount - 1) + u / 2 + α * G.card) ≤
          (2 : ℚ) ^ (u * G.compCount) := pow_le_pow_right₀ (by norm_num) hexp
      rw [pow_add, pow_add] at h1
      have h2ne : (2 : ℚ) ^ (α * G.card) ≠ 0 := by positivity
      have h2 : (2 : ℚ) ^ (u * (G.compCount - 1)) * (2 : ℚ) ^ (u / 2) ≤
          (2 : ℚ) ^ (u * G.compCount) * (2 : ℚ)⁻¹ ^ (α * G.card) := by
        calc (2 : ℚ) ^ (u * (G.compCount - 1)) * (2 : ℚ) ^ (u / 2)
            = (2 : ℚ) ^ (u * (G.compCount - 1)) * (2 : ℚ) ^ (u / 2) *
                (2 : ℚ) ^ (α * G.card) * (2 : ℚ)⁻¹ ^ (α * G.card) := by
              rw [inv_pow, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
          _ ≤ (2 : ℚ) ^ (u * G.compCount) * (2 : ℚ)⁻¹ ^ (α * G.card) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      exact le_of_lt (lt_of_le_of_lt h2 hlam_lb_gen)
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    have h2ne : (2 : ℚ) ^ (u / 2) ≠ 0 := by positivity
    rw [div_le_iff₀ (sq_pos_of_pos hlam_pos)]
    calc Upsilon
        ≤ (2 : ℚ) ^ k * lam * (2 : ℚ) ^ (u * (G.compCount - 1)) := hUps_le
      _ = (2 : ℚ) ^ k * (2 : ℚ)⁻¹ ^ (u / 2) * lam *
            ((2 : ℚ) ^ (u * (G.compCount - 1)) * (2 : ℚ) ^ (u / 2)) := by
          rw [inv_pow]; field_simp [h2ne]
      _ ≤ (2 : ℚ) ^ k * (2 : ℚ)⁻¹ ^ (u / 2) * lam * lam :=
          mul_le_mul_of_nonneg_left hlam_ratio (by positivity)
      _ = (2 : ℚ) ^ k * (2 : ℚ)⁻¹ ^ (u / 2) * lam ^ 2 := by rw [sq]; ring
  have hlam2_pos : 0 < lam ^ 2 / 4 := by positivity
  have hdiv := (le_div_iff₀ hlam2_pos).mpr hCheb
  have hsplit_rhs : (lam + Upsilon) / (lam ^ 2 / 4) = 4 * (1 / lam + Upsilon / lam ^ 2) := by
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    field_simp [hlam_ne]
  rw [hsplit_rhs] at hdiv
  calc prodProb q (fun X => Z X ≤ (2 : ℚ) ^ (u / 2) / 2)
      ≤ 4 * (1 / lam + Upsilon / lam ^ 2) := hdiv
    _ ≤ 4 * ((2 : ℚ)⁻¹ ^ (u / 2) + (2 : ℚ) ^ k * (2 : ℚ)⁻¹ ^ (u / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1_term h2_term) (by norm_num)
    _ = 4 * (1 + (2 : ℚ) ^ k) * (2 : ℚ)⁻¹ ^ (u / 2) := by ring

/-! ## Section 5: Random Layered Graphs, Vertex Degrees, and `Γ`-Independent Paths -/

/-- Incident edges of vertex `(l, v)` in the layered graph `P_{k, W}` (in-edges from layer `l - 1`
plus out-edges to layer `l`). -/
def incidentEdges {k W : Nat} (l : Fin (k + 1)) (v : Fin W) : Finset (Fin (k * W * W)) :=
  (if h : l.val < k then Finset.univ.image (fun b : Fin W => edgeIdx ⟨l.val, h⟩ v b) else ∅) ∪
  (if h : 0 < l.val then
    Finset.univ.image (fun a : Fin W => edgeIdx ⟨l.val - 1, by have := l.isLt; omega⟩ a v) else ∅)

/-- Every vertex `(l, v)` has at most `2 * W` incident edges. -/
theorem card_incidentEdges_le {k W : Nat} (l : Fin (k + 1)) (v : Fin W) :
    (incidentEdges l v).card ≤ 2 * W := by
  unfold incidentEdges
  refine Nat.le_trans (Finset.card_union_le _ _) ?_
  have h1 : (if h : l.val < k then Finset.univ.image (fun b : Fin W => edgeIdx ⟨l.val, h⟩ v b) else ∅).card ≤ W := by
    split_ifs
    · exact Nat.le_trans Finset.card_image_le (by simp)
    · simp
  have h2 : (if h : 0 < l.val then
      Finset.univ.image (fun a : Fin W => edgeIdx (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin k) a v)
      else ∅).card ≤ W := by
    by_cases h : 0 < l.val
    · simp only [h, ↓reduceDIte]
      exact Nat.le_trans Finset.card_image_le (by simp)
    · simp only [h, ↓reduceDIte, Finset.card_empty, Nat.zero_le]
  omega

/-- Total degree of vertex `(l, v)` in layered graph `Γ`. -/
def vertexDeg {k W : Nat} (Γ : (Fin (k * W * W) → Bool)) (l : Fin (k + 1)) (v : Fin W) : Nat :=
  ((incidentEdges l v).filter fun e => Γ e = true).card

/-- Reachability in layered graph `Γ` from `(l₁, a)` to `(l₂, b)` (`l₁ < l₂`). -/
def LayeredReach {k W : Nat} (Γ : (Fin (k * W * W) → Bool))
    (l₁ l₂ : Fin (k + 1)) (a b : Fin W) : Prop :=
  l₁.val < l₂.val ∧
  ∃ x : PathTuple k W, x l₁ = a ∧ x l₂ = b ∧
    ∀ i : Fin k, l₁.val ≤ i.val → i.val < l₂.val →
      Γ (edgeIdx i (x i.castSucc) (x i.succ)) = true

/-- A path `x` is `Γ`-independent if `x 0 = 0`, `x k = 0`, and `Γ` contains no directed path
between any two distinct vertices `(i, x i)` and `(j, x j)` (`i < j`). -/
def IsGammaIndep {k W : Nat} (hW : 1 ≤ W) (Γ : (Fin (k * W * W) → Bool)) (x : PathTuple k W) : Prop :=
  x ⟨0, Nat.zero_lt_succ k⟩ = ⟨0, hW⟩ ∧ x (Fin.last k) = ⟨0, hW⟩ ∧
  ∀ i j : Fin (k + 1), i.val < j.val → ¬ LayeredReach Γ i j (x i) (x j)


open Classical in
/-- Reachability counting bound: if every vertex in `Γ` has total degree `≤ D`, then from any
`(l₁, a)` there are at most `D ^ (l₂ - l₁)` vertices `(l₂, b)` reachable by a forward path in `Γ`
(and symmetrically at most `D ^ (l₂ - l₁)` vertices `(l₁, a)` that can reach `(l₂, b)`). -/
theorem card_reachable_le_pow_deg {k W D : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W)
    (Γ : (Fin (k * W * W) → Bool)) (hdeg : ∀ l v, vertexDeg Γ l v ≤ D) :
    (∀ (l₁ l₂ : Fin (k + 1)) (a : Fin W), l₁.val < l₂.val →
      (Finset.univ.filter fun b : Fin W => LayeredReach Γ l₁ l₂ a b).card ≤ D ^ (l₂.val - l₁.val)) ∧
    (∀ (l₁ l₂ : Fin (k + 1)) (b : Fin W), l₁.val < l₂.val →
      (Finset.univ.filter fun a : Fin W => LayeredReach Γ l₁ l₂ a b).card ≤ D ^ (l₂.val - l₁.val)) := by
  classical
  have hout_le : ∀ (i : Fin k) (u : Fin W),
      (Finset.univ.filter fun v : Fin W => Γ (edgeIdx i u v) = true).card ≤ D := by
    intro i u
    let f : Fin W → Fin (k * W * W) := fun v => edgeIdx i u v
    have hinj : Function.Injective f := fun v₁ v₂ h => (edgeIdx_inj hk hW h).2.2
    have hsub : (Finset.univ.filter fun v : Fin W => Γ (edgeIdx i u v) = true).image f ⊆
        (incidentEdges i.castSucc u).filter fun e => Γ e = true := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      have htv := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨?_, htv⟩
      unfold incidentEdges
      refine Finset.mem_union_left _ ?_
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
    calc (Finset.univ.filter fun v : Fin W => Γ (edgeIdx i u v) = true).card
        = ((Finset.univ.filter fun v : Fin W => Γ (edgeIdx i u v) = true).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ vertexDeg Γ i.castSucc u := Finset.card_le_card hsub
      _ ≤ D := hdeg i.castSucc u
  have hin_le : ∀ (i : Fin k) (v : Fin W),
      (Finset.univ.filter fun u : Fin W => Γ (edgeIdx i u v) = true).card ≤ D := by
    intro i v
    let f : Fin W → Fin (k * W * W) := fun u => edgeIdx i u v
    have hinj : Function.Injective f := fun u₁ u₂ h => (edgeIdx_inj hk hW h).2.1
    have hsub : (Finset.univ.filter fun u : Fin W => Γ (edgeIdx i u v) = true).image f ⊆
        (incidentEdges i.succ v).filter fun e => Γ e = true := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      have htu := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨?_, htu⟩
      unfold incidentEdges
      refine Finset.mem_union_right _ ?_
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    calc (Finset.univ.filter fun u : Fin W => Γ (edgeIdx i u v) = true).card
        = ((Finset.univ.filter fun u : Fin W => Γ (edgeIdx i u v) = true).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ vertexDeg Γ i.succ v := Finset.card_le_card hsub
      _ ≤ D := hdeg i.succ v
  constructor
  · -- Forward reachability by induction on `d = l₂ - l₁ ≥ 1`.
    intro l₁ l₂ a hlt
    obtain ⟨d, hd⟩ : ∃ d : Nat, l₂.val - l₁.val = d + 1 := ⟨l₂.val - l₁.val - 1, by omega⟩
    rw [hd]
    induction d generalizing l₂ with
    | zero =>
        have hstep : l₂.val = l₁.val + 1 := by omega
        let i : Fin k := ⟨l₁.val, by have := l₂.isLt; omega⟩
        have hsub : (Finset.univ.filter fun b : Fin W => LayeredReach Γ l₁ l₂ a b) ⊆
            (Finset.univ.filter fun b : Fin W => Γ (edgeIdx i a b) = true) := by
          intro b hb
          obtain ⟨_, x, hx1, hx2, hxp⟩ := (Finset.mem_filter.mp hb).2
          have hi := hxp i (by simp [i]) (by simp [i]; omega)
          have hcs : i.castSucc = l₁ := Fin.ext rfl
          have hsc : i.succ = l₂ := Fin.ext (by simp [i]; omega)
          rw [hcs, hsc, hx1, hx2] at hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        simpa [pow_one] using Nat.le_trans (Finset.card_le_card hsub) (hout_le i a)
    | succ d ih =>
        let l' : Fin (k + 1) := ⟨l₂.val - 1, by have := l₂.isLt; omega⟩
        let i : Fin k := ⟨l₂.val - 1, by have := l₂.isLt; omega⟩
        have hsub : (Finset.univ.filter fun b : Fin W => LayeredReach Γ l₁ l₂ a b) ⊆
            (Finset.univ.filter fun c : Fin W => LayeredReach Γ l₁ l' a c).biUnion
              (fun c => Finset.univ.filter fun b : Fin W => Γ (edgeIdx i c b) = true) := by
          intro b hb
          obtain ⟨_, x, hx1, hx2, hxp⟩ := (Finset.mem_filter.mp hb).2
          refine Finset.mem_biUnion.mpr ⟨x l', ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [l']; omega,
              x, hx1, rfl, fun j hj1 hj2 => hxp j hj1 (by simp [l'] at hj2; omega)⟩
          · have hi := hxp i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
            have hcs : i.castSucc = l' := Fin.ext rfl
            have hsc : i.succ = l₂ := Fin.ext (by dsimp only [i]; simp; omega)
            rw [hcs, hsc, hx2] at hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hih := ih l' (by simp [l']; omega) (by simp [l']; omega)
        calc (Finset.univ.filter fun b : Fin W => LayeredReach Γ l₁ l₂ a b).card
            ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin W => LayeredReach Γ l₁ l' a c),
                (Finset.univ.filter fun b : Fin W => Γ (edgeIdx i c b) = true).card :=
              Nat.le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin W => LayeredReach Γ l₁ l' a c), D :=
              Finset.sum_le_sum fun c _ => hout_le i c
          _ = (Finset.univ.filter fun c : Fin W => LayeredReach Γ l₁ l' a c).card * D := by simp
          _ ≤ D ^ (d + 1) * D := Nat.mul_le_mul_right D hih
          _ = D ^ (d + 1 + 1) := rfl
  · -- Backward reachability symmetrically by induction on `d = l₂ - l₁ ≥ 1`.
    intro l₁ l₂ b hlt
    obtain ⟨d, hd⟩ : ∃ d : Nat, l₂.val - l₁.val = d + 1 := ⟨l₂.val - l₁.val - 1, by omega⟩
    rw [hd]
    induction d generalizing l₁ with
    | zero =>
        let i : Fin k := ⟨l₁.val, by have := l₂.isLt; omega⟩
        have hsub : (Finset.univ.filter fun a : Fin W => LayeredReach Γ l₁ l₂ a b) ⊆
            (Finset.univ.filter fun a : Fin W => Γ (edgeIdx i a b) = true) := by
          intro a ha
          obtain ⟨_, x, hx1, hx2, hxp⟩ := (Finset.mem_filter.mp ha).2
          have hi := hxp i (by simp [i]) (by simp [i]; omega)
          have hcs : i.castSucc = l₁ := Fin.ext rfl
          have hsc : i.succ = l₂ := Fin.ext (by simp [i]; omega)
          rw [hcs, hsc, hx1, hx2] at hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        simpa [pow_one] using Nat.le_trans (Finset.card_le_card hsub) (hin_le i b)
    | succ d ih =>
        let l' : Fin (k + 1) := ⟨l₁.val + 1, by have := l₂.isLt; omega⟩
        let i : Fin k := ⟨l₁.val, by have := l₂.isLt; omega⟩
        have hsub : (Finset.univ.filter fun a : Fin W => LayeredReach Γ l₁ l₂ a b) ⊆
            (Finset.univ.filter fun c : Fin W => LayeredReach Γ l' l₂ c b).biUnion
              (fun c => Finset.univ.filter fun a : Fin W => Γ (edgeIdx i a c) = true) := by
          intro a ha
          obtain ⟨_, x, hx1, hx2, hxp⟩ := (Finset.mem_filter.mp ha).2
          refine Finset.mem_biUnion.mpr ⟨x l', ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [l']; omega,
              x, rfl, hx2, fun j hj1 hj2 => hxp j (by simp [l'] at hj1; omega) hj2⟩
          · have hi := hxp i (by simp [i]) (by simp [i]; omega)
            have hcs : i.castSucc = l₁ := Fin.ext rfl
            have hsc : i.succ = l' := Fin.ext (by simp [i, l'])
            rw [hcs, hsc, hx1] at hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hih := ih l' (by simp [l']; omega) (by simp [l']; omega)
        calc (Finset.univ.filter fun a : Fin W => LayeredReach Γ l₁ l₂ a b).card
            ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin W => LayeredReach Γ l' l₂ c b),
                (Finset.univ.filter fun a : Fin W => Γ (edgeIdx i a c) = true).card :=
              Nat.le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin W => LayeredReach Γ l' l₂ c b), D :=
              Finset.sum_le_sum fun c _ => hin_le i c
          _ = (Finset.univ.filter fun c : Fin W => LayeredReach Γ l' l₂ c b).card * D := by simp
          _ ≤ D ^ (d + 1) * D := Nat.mul_le_mul_right D hih
          _ = D ^ (d + 1 + 1) := rfl

/-- Set of all layered `s-t` paths (`x 0 = 0 ∧ x k = 0`). -/
private def stPaths {k W : Nat} (hW : 1 ≤ W) : CylPathset k W :=
  Finset.univ.filter fun x => x ⟨0, Nat.zero_lt_succ k⟩ = ⟨0, hW⟩ ∧ x (Fin.last k) = ⟨0, hW⟩

/-- Cardinality of `stPaths hW` is `W ^ (k - 1)` for `1 ≤ k`. -/
private theorem card_stPaths {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W) :
    (stPaths (k := k) hW).card = W ^ (k - 1) := by
  let emb : (Fin (k - 1) → Fin W) → PathTuple k W := fun y l =>
    if h0 : l.val = 0 then ⟨0, hW⟩
    else if hk' : l.val = k then ⟨0, hW⟩
    else y ⟨l.val - 1, by have := l.isLt; omega⟩
  have hinj : Function.Injective emb := fun y₁ y₂ hEq => funext fun j => by
    have hv := congrFun hEq ⟨j.val + 1, by omega⟩
    simpa [emb, show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ k by omega] using hv
  have himg : stPaths hW = Finset.univ.image emb := by
    ext x
    simp only [stPaths, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨hx0, hxk⟩
      refine ⟨fun j => x ⟨j.val + 1, by omega⟩, ?_⟩
      funext l
      by_cases h0 : l.val = 0
      · have hl : l = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0
        simp only [emb, h0, ↓reduceDIte]; rw [hl, hx0]
      · by_cases hk' : l.val = k
        · have hl : l = Fin.last k := Fin.ext hk'
          simp only [emb, h0, hk', ↓reduceDIte]; rw [hl, hxk]; split_ifs <;> rfl
        · have hidx : (⟨l.val - 1 + 1, by have := l.isLt; omega⟩ : Fin (k + 1)) = l :=
            Fin.ext (by simp; omega)
          simp only [emb, h0, hk', ↓reduceDIte]
          rw [hidx]
    · rintro ⟨y, rfl⟩
      exact ⟨by simp [emb], by simp [emb, Fin.last, show k ≠ 0 by omega]⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- Fiber counting lemma on `stPaths`: if a predicate `P` on `stPaths` has at most `B` valid
choices for an internal coordinate `idx` (`0 < idx < k`) given all other coordinates, then
`|(stPaths).filter P| ≤ B * W ^ (k - 2)`. -/
private theorem card_stPaths_filter_le_of_coord_bound {k W B : Nat} (hk : 2 ≤ k) (hW : 1 ≤ W)
    (idx : Fin (k + 1)) (h0 : 0 < idx.val) (hk' : idx.val < k)
    (P : PathTuple k W → Prop) [DecidablePred P]
    (hbound : ∀ y : PathTuple k W,
      (Finset.univ.filter fun b : Fin W => P (Function.update y idx b)).card ≤ B) :
    ((stPaths hW).filter P).card ≤ B * W ^ (k - 2) := by
  let ST := stPaths (k := k) hW
  let projRest (x : PathTuple k W) : PathTuple k W := Function.update x idx ⟨0, hW⟩
  have hfib : ∀ y ∈ ST.image projRest, ((ST.filter P).filter fun x => projRest x = y).card ≤ B := by
    intro y _
    have hinj : Set.InjOn (fun x : PathTuple k W => x idx)
        ((ST.filter P).filter fun x => projRest x = y) := by
      intro x₁ hx₁ x₂ hx₂ hxi
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      funext l
      by_cases hli : l = idx
      · exact hli ▸ hxi
      · have := congrFun (h1.trans h2.symm) l
        simpa [projRest, Function.update_of_ne hli] using this
    have hsub : ((ST.filter P).filter fun x => projRest x = y).image (fun x => x idx) ⊆
        Finset.univ.filter (fun b : Fin W => P (Function.update y idx b)) := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have hx1 := Finset.mem_filter.mp hx
      have hPx := (Finset.mem_filter.mp hx1.1).2
      have hupd : Function.update y idx (x idx) = x := by
        funext l
        by_cases hli : l = idx
        · subst hli; simp
        · have := congrFun hx1.2 l
          simpa [projRest, Function.update_of_ne hli] using this.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupd.symm ▸ hPx⟩
    calc ((ST.filter P).filter fun x => projRest x = y).card
        = (((ST.filter P).filter fun x => projRest x = y).image (fun x => x idx)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter fun b : Fin W => P (Function.update y idx b)).card := Finset.card_le_card hsub
      _ ≤ B := hbound y
  have himg_card : (ST.image projRest).card ≤ W ^ (k - 2) := by
    have hfibW : ∀ y ∈ ST.image projRest, (ST.filter fun x => projRest x = y).card = W := by
      intro y hy
      obtain ⟨x₀, hx₀S, rfl⟩ := Finset.mem_image.mp hy
      have hx₀ := (Finset.mem_filter.mp hx₀S).2
      let f : Fin W → PathTuple k W := fun b => Function.update x₀ idx b
      have hbij : ST.filter (fun x => projRest x = projRest x₀) = Finset.univ.image f := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro ⟨_, hpr⟩
          refine ⟨x idx, funext fun l => ?_⟩
          by_cases hli : l = idx
          · subst hli; simp [f]
          · have := congrFun hpr l; simpa [f, projRest, Function.update_of_ne hli] using this.symm
        · rintro ⟨b, rfl⟩
          have hne0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ idx := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          have hnek : Fin.last k ≠ idx := fun h => by
            have := congrArg Fin.val h; simp [Fin.last] at this; omega
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp only [f, Function.update_of_ne hne0, hx₀.1],
            by simp only [f, Function.update_of_ne hnek, hx₀.2]⟩, funext fun l => ?_⟩
          by_cases hli : l = idx <;> simp [projRest, f, hli, Function.update_of_ne]
      rw [hbij, Finset.card_image_of_injective _ (fun b₁ b₂ h => by simpa [f] using congrFun h idx)]
      simp
    have htot : ST.card = (ST.image projRest).card * W := by
      rw [Finset.card_eq_sum_card_fiberwise (f := projRest) (t := ST.image projRest)
        (fun x hx => Finset.mem_image_of_mem _ hx)]
      rw [Finset.sum_congr rfl hfibW]; simp
    have hST := card_stPaths (k := k) (by omega) hW
    have hWpow : W ^ (k - 1) = W ^ (k - 2) * W := by rw [← Nat.pow_succ]; congr 1; omega
    rw [hST, hWpow] at htot
    exact le_of_eq (Nat.eq_of_mul_eq_mul_right (by omega : 0 < W) htot.symm)
  rw [Finset.card_eq_sum_card_fiberwise (f := projRest) (t := ST.image projRest)
    (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1)]
  calc ∑ y ∈ ST.image projRest, ((ST.filter P).filter fun x => projRest x = y).card
      ≤ ∑ _y ∈ ST.image projRest, B := Finset.sum_le_sum hfib
    _ = (ST.image projRest).card * B := by simp
    _ ≤ W ^ (k - 2) * B := Nat.mul_le_mul_right B himg_card
    _ = B * W ^ (k - 2) := Nat.mul_comm _ _

open Classical in
/-- Counting `Γ`-independent `s-t` paths: if `Γ` has no `s-t` path and every vertex has degree
`≤ D` with `2 * k ^ 2 * D ^ k ≤ W`, then at least `(1 / 2) * W ^ (k - 1)` `s-t` paths are
`Γ`-independent, so `density (filter IsGammaIndep) ≥ (1 / 2) * W ^ (-2)`. -/
theorem gammaIndep_density_ge {k W D : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W) (hD : 1 ≤ D)
    (Γ : (Fin (k * W * W) → Bool))
    (hnost : ¬ LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) ⟨0, hW⟩ ⟨0, hW⟩)
    (hdeg : ∀ l v, vertexDeg Γ l v ≤ D)
    (hWD : 2 * k ^ 2 * D ^ k ≤ W) :
    (1 / 2 : ℚ) * (W : ℚ)⁻¹ ^ 2 ≤
      density (Finset.univ.filter fun x : PathTuple k W => IsGammaIndep hW Γ x) := by
  have hrc := card_reachable_le_pow_deg hk hW Γ hdeg
  let ST := stPaths (k := k) hW
  let Bad := ST.filter (fun x => ∃ i j : Fin (k + 1), i.val < j.val ∧ LayeredReach Γ i j (x i) (x j))
  have hST_card : ST.card = W ^ (k - 1) := card_stPaths hk hW
  have hpair_bad : ∀ i j : Fin (k + 1), i.val < j.val →
      (ST.filter fun x => LayeredReach Γ i j (x i) (x j)).card ≤ D ^ k * W ^ (k - 2) := by
    intro i j hij
    by_cases h0k : i.val = 0 ∧ j.val = k
    · have hemp : ST.filter (fun x => LayeredReach Γ i j (x i) (x j)) = ∅ := by
        ext x; simp only [ST, stPaths, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hxS hR
        rw [show i = ⟨0, Nat.zero_lt_succ k⟩ from Fin.ext h0k.1,
          show j = Fin.last k from Fin.ext h0k.2, hxS.2.1, hxS.2.2] at hR
        exact hnost hR
      rw [hemp]; simp
    · have hDpow : D ^ (j.val - i.val) ≤ D ^ k := Nat.pow_le_pow_right hD (by have := j.isLt; omega)
      have hneij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      by_cases hjk : j.val < k
      · exact card_stPaths_filter_le_of_coord_bound (by omega) hW j (by omega) hjk _ fun y => by
          simpa [Function.update_of_ne hneij] using Nat.le_trans (hrc.1 i j (y i) hij) hDpow
      · exact card_stPaths_filter_le_of_coord_bound (by omega) hW i (by have := j.isLt; omega)
          (by have := j.isLt; omega) _ fun y => by
            simpa [Function.update_of_ne hneij.symm] using Nat.le_trans (hrc.2 i j (y j) hij) hDpow
  let Pairs := (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p => p.1.val < p.2.val)
  have hBad_sub : Bad ⊆ Pairs.biUnion (fun p => ST.filter fun x => LayeredReach Γ p.1 p.2 (x p.1) (x p.2)) := by
    intro x hx
    obtain ⟨hxS, i, j, hij, hR⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨hxS, hR⟩⟩
  have hPairs_card : Pairs.card ≤ k ^ 2 := by
    have h1 : Pairs ⊆ (Finset.univ.filter fun i : Fin (k + 1) => i.val < k) ×ˢ
        (Finset.univ.filter fun j : Fin (k + 1) => 0 < j.val) := fun p hp => by
      have hij := (Finset.mem_filter.mp hp).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := p.2.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hc1 : (Finset.univ.filter fun i : Fin (k + 1) => i.val < k).card = k := by
      have heq : (Finset.univ.filter fun i : Fin (k + 1) => i.val < k) = Finset.univ.image Fin.castSucc := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by subst hj; exact j.isLt⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castSucc_injective k)]; simp
    have hc2 : (Finset.univ.filter fun j : Fin (k + 1) => 0 < j.val).card = k := by
      have heq : (Finset.univ.filter fun j : Fin (k + 1) => 0 < j.val) = Finset.univ.image Fin.succ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩,
          fun ⟨i, hi⟩ => by subst hi; simp⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.succ_injective k)]; simp
    calc Pairs.card ≤ _ := Finset.card_le_card h1
      _ = k ^ 2 := by rw [Finset.card_product, hc1, hc2]; ring
  have hBad_card : Bad.card ≤ k ^ 2 * (D ^ k * W ^ (k - 2)) := by
    calc Bad.card
        ≤ ∑ p ∈ Pairs, (ST.filter fun x => LayeredReach Γ p.1 p.2 (x p.1) (x p.2)).card :=
          Nat.le_trans (Finset.card_le_card hBad_sub) Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pairs, D ^ k * W ^ (k - 2) :=
          Finset.sum_le_sum fun p hp => hpair_bad p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = Pairs.card * (D ^ k * W ^ (k - 2)) := by simp
      _ ≤ k ^ 2 * (D ^ k * W ^ (k - 2)) := Nat.mul_le_mul_right _ hPairs_card
  have hGood_eq : Finset.univ.filter (fun x : PathTuple k W => IsGammaIndep hW Γ x) = ST \ Bad := by
    ext x
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ST, stPaths, Bad, Finset.mem_filter, IsGammaIndep]
    constructor
    · rintro ⟨h0, hk', hno⟩
      exact ⟨⟨h0, hk'⟩, fun ⟨_, i, j, hij, hR⟩ => hno i j hij hR⟩
    · rintro ⟨⟨h0, hk'⟩, hnot⟩
      exact ⟨h0, hk', fun i j hij hR => hnot ⟨⟨h0, hk'⟩, i, j, hij, hR⟩⟩
  have hBad_le_half : 2 * Bad.card ≤ ST.card := by
    by_cases hk1 : k = 1
    · subst hk1
      have hBemp : Bad = ∅ := by
        ext x; simp only [Bad, ST, stPaths, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hxS ⟨i, j, hij, hR⟩
        have hi0 : i = ⟨0, by decide⟩ := Fin.ext (show i.val = 0 by have := i.isLt; have := j.isLt; omega)
        have hj1 : j = Fin.last 1 := Fin.ext (show j.val = 1 by have := i.isLt; have := j.isLt; omega)
        rw [hi0, hj1, hxS.2.1, hxS.2.2] at hR
        exact hnost hR
      rw [hBemp]; simp
    · have hWpow : W ^ (k - 1) = W * W ^ (k - 2) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [hST_card, hWpow]
      calc 2 * Bad.card ≤ (2 * k ^ 2 * D ^ k) * W ^ (k - 2) := by
            have := Nat.mul_le_mul_left 2 hBad_card; linarith
        _ ≤ W * W ^ (k - 2) := Nat.mul_le_mul_right _ hWD
  have hGood_card : ST.card ≤ 2 * (ST \ Bad).card := by
    have hsub : Bad ⊆ ST := Finset.filter_subset _ _
    have hs := Finset.card_sdiff_of_subset hsub
    have hle := Finset.card_le_card hsub
    omega
  rw [hGood_eq]; unfold density
  have hWpos : (0 : ℚ) < (W : ℚ) := by exact_mod_cast (show 0 < W by omega)
  have hGood_q : (W : ℚ) ^ (k - 1) ≤ 2 * ((ST \ Bad).card : ℚ) := by
    rw [hST_card] at hGood_card; exact_mod_cast hGood_card
  have hexp : (W : ℚ) ^ (k + 1) = (W : ℚ) ^ 2 * (W : ℚ) ^ (k - 1) := by rw [← pow_add]; congr 1; omega
  rw [hexp, le_div_iff₀ (by positivity)]
  have hW2 : (W : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hWpos)
  calc (1 / 2 : ℚ) * (W : ℚ)⁻¹ ^ 2 * ((W : ℚ) ^ 2 * (W : ℚ) ^ (k - 1))
      = (1 / 2 : ℚ) * (W : ℚ) ^ (k - 1) * (((W : ℚ) ^ 2)⁻¹ * (W : ℚ) ^ 2) := by rw [inv_pow]; ring
    _ = (1 / 2 : ℚ) * (W : ℚ) ^ (k - 1) := by rw [inv_mul_cancel₀ hW2, mul_one]
    _ ≤ ((ST \ Bad).card : ℚ) := by linarith

/-- Elementary factorial growth: `16 ^ t ≤ t !` for all `t ≥ 48`. -/
theorem sixteen_pow_le_factorial {t : Nat} (ht : 48 ≤ t) : 16 ^ t ≤ t.factorial := by
  have hbase : 16 ^ 48 ≤ (48 : Nat).factorial := by decide
  induction t, ht using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih =>
      rw [Nat.pow_succ, Nat.factorial_succ, Nat.mul_comm (16 ^ m) 16]
      exact Nat.mul_le_mul (by omega) ih

open Classical in
/-- Probability bound for Claim 6.5: under `p = 1 / W`, the event that `Γ` has an `s-t` path
OR some vertex has degree `≥ D` (`48 ≤ D`) has probability at most
`W⁻¹ + ((k + 1) * W : ℚ) * 2 ^ (-3 * D)`. -/
theorem bad_gamma_prob_le {k W D : Nat} (hk : 1 ≤ k) (hW : 4 ≤ W) (hD : 48 ≤ D) :
    let p : ℚ := (W : ℚ)⁻¹
    let v0 : Fin W := ⟨0, by omega⟩
    prodProb p (fun Γ : (Fin (k * W * W) → Bool) =>
      LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 ∨
      ∃ l : Fin (k + 1), ∃ v : Fin W, D ≤ vertexDeg Γ l v) ≤
      (W : ℚ)⁻¹ + ((k + 1) * W : ℚ) * (2 : ℚ)⁻¹ ^ (3 * D) := by
  intro p v0
  have hW1 : 1 ≤ W := by omega
  have hp0 : 0 ≤ p := inv_nonneg.mpr (by positivity)
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hW1)
  let ST := stPaths (k := k) hW1
  have hE1_imp : ∀ Γ : (Fin (k * W * W) → Bool),
      LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 →
      ∃ x ∈ ST, ∀ e ∈ pathEdges (PatternGraph.full k) x, Γ e = true := by
    intro Γ ⟨_, x, hx0, hxk, hxp⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hxk⟩, fun e he => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hxp i (Nat.zero_le _) i.isLt
  have hST_card : ST.card = W ^ (k - 1) := card_stPaths hk hW1
  have hP1 : prodProb p (fun Γ =>
      LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0) ≤ p := by
    calc prodProb p (fun Γ => LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0)
        ≤ prodProb p (fun Γ => ∃ x ∈ ST, ∀ e ∈ pathEdges (PatternGraph.full k) x, Γ e = true) :=
          prodProb_mono hp0 hp1 hE1_imp
      _ ≤ ∑ x ∈ ST, prodProb p (fun Γ => ∀ e ∈ pathEdges (PatternGraph.full k) x, Γ e = true) :=
          prodProb_exists_le ST hp0 hp1 _
      _ = ∑ _x ∈ ST, p ^ k := by
          apply Finset.sum_congr rfl
          intro x _
          rw [prodProb_all_true, card_pathEdges hk hW1, PatternGraph.full, Finset.card_univ,
            Fintype.card_fin]
      _ = (W : ℚ) ^ (k - 1) * ((W : ℚ)⁻¹) ^ k := by simp [hST_card, p]
      _ = (W : ℚ)⁻¹ := by
          have hWne : (W : ℚ) ≠ 0 := by exact_mod_cast (show W ≠ 0 by omega)
          have hk' : k = (k - 1) + 1 := by omega
          calc (W : ℚ) ^ (k - 1) * ((W : ℚ)⁻¹) ^ k
              = (W : ℚ) ^ (k - 1) * ((W : ℚ)⁻¹) ^ (k - 1) * (W : ℚ)⁻¹ := by
                nth_rw 2 [hk']; rw [pow_succ]; ring
            _ = (W : ℚ)⁻¹ := by
                rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hWne), one_mul]
  have hdeg_single : ∀ (l : Fin (k + 1)) (v : Fin W),
      prodProb p (fun Γ => D ≤ vertexDeg Γ l v) ≤ (2 : ℚ)⁻¹ ^ (3 * D) := by
    intro l v
    have h1 := prodProb_card_filter_ge_le hp0 hp1 (incidentEdges l v) D
    have hch : (incidentEdges l v).card.choose D * D.factorial ≤ (2 * W) ^ D := by
      have hcard := card_incidentEdges_le l v
      calc (incidentEdges l v).card.choose D * D.factorial
          = (incidentEdges l v).card.descFactorial D := by
              rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ (incidentEdges l v).card ^ D := Nat.descFactorial_le_pow _ _
        _ ≤ (2 * W) ^ D := Nat.pow_le_pow_left hcard D
    have hfac := sixteen_pow_le_factorial hD
    have hch_q : ((incidentEdges l v).card.choose D : ℚ) * p ^ D ≤ (2 : ℚ)⁻¹ ^ (3 * D) := by
      have hWpos : (0 : ℚ) < (W : ℚ) := by exact_mod_cast (show 0 < W by omega)
      have hfac_pos : (0 : ℚ) < (D.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos D
      have h16 : (16 : ℚ) ^ D ≤ (D.factorial : ℚ) := by exact_mod_cast hfac
      have h2W : ((incidentEdges l v).card.choose D : ℚ) * (D.factorial : ℚ) ≤ (2 * (W : ℚ)) ^ D := by
        exact_mod_cast hch
      have hstep : ((incidentEdges l v).card.choose D : ℚ) * (16 : ℚ) ^ D ≤ (2 : ℚ) ^ D * (W : ℚ) ^ D := by
        calc ((incidentEdges l v).card.choose D : ℚ) * (16 : ℚ) ^ D
            ≤ ((incidentEdges l v).card.choose D : ℚ) * (D.factorial : ℚ) :=
              mul_le_mul_of_nonneg_left h16 (by positivity)
          _ ≤ (2 * (W : ℚ)) ^ D := h2W
          _ = (2 : ℚ) ^ D * (W : ℚ) ^ D := mul_pow _ _ _
      have h8 : (16 : ℚ) ^ D = (2 : ℚ) ^ D * (2 : ℚ) ^ (3 * D) := by
        rw [← pow_add, show D + 3 * D = 4 * D by omega, pow_mul]; norm_num
      rw [h8] at hstep
      have h2D_pos : (0 : ℚ) < (2 : ℚ) ^ D := by positivity
      have hdiv : ((incidentEdges l v).card.choose D : ℚ) * (2 : ℚ) ^ (3 * D) ≤ (W : ℚ) ^ D := by
        nlinarith
      have hWne : (W : ℚ) ^ D ≠ 0 := pow_ne_zero D (ne_of_gt hWpos)
      have h23ne : (2 : ℚ) ^ (3 * D) ≠ 0 := by positivity
      calc ((incidentEdges l v).card.choose D : ℚ) * p ^ D
          = ((incidentEdges l v).card.choose D : ℚ) * (2 : ℚ) ^ (3 * D) *
              (((W : ℚ) ^ D)⁻¹ * ((2 : ℚ) ^ (3 * D))⁻¹) := by
            dsimp only [p]; rw [inv_pow]
            field_simp [hWne, h23ne]
        _ ≤ (W : ℚ) ^ D * (((W : ℚ) ^ D)⁻¹ * ((2 : ℚ) ^ (3 * D))⁻¹) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (2 : ℚ)⁻¹ ^ (3 * D) := by
            rw [← mul_assoc, mul_inv_cancel₀ hWne, one_mul, inv_pow]
    exact le_trans h1 hch_q
  have hP2 : prodProb p (fun Γ => ∃ l : Fin (k + 1), ∃ v : Fin W, D ≤ vertexDeg Γ l v) ≤
      ((k + 1) * W : ℚ) * (2 : ℚ)⁻¹ ^ (3 * D) := by
    have heq : prodProb p (fun Γ => ∃ l : Fin (k + 1), ∃ v : Fin W, D ≤ vertexDeg Γ l v) ≤
        prodProb p (fun Γ => ∃ lv ∈ (Finset.univ : Finset (Fin (k + 1) × Fin W)),
          D ≤ vertexDeg Γ lv.1 lv.2) :=
      prodProb_mono hp0 hp1 (fun Γ ⟨l, v, h⟩ => ⟨(l, v), Finset.mem_univ _, h⟩)
    calc prodProb p (fun Γ => ∃ l : Fin (k + 1), ∃ v : Fin W, D ≤ vertexDeg Γ l v)
        ≤ ∑ lv ∈ (Finset.univ : Finset (Fin (k + 1) × Fin W)),
            prodProb p (fun Γ => D ≤ vertexDeg Γ lv.1 lv.2) :=
          le_trans heq (prodProb_exists_le _ hp0 hp1 _)
      _ ≤ ∑ _lv ∈ (Finset.univ : Finset (Fin (k + 1) × Fin W)), (2 : ℚ)⁻¹ ^ (3 * D) :=
          Finset.sum_le_sum fun lv _ => hdeg_single lv.1 lv.2
      _ = ((k + 1) * W : ℚ) * (2 : ℚ)⁻¹ ^ (3 * D) := by
          simp [Fintype.card_prod, Nat.cast_mul, Nat.cast_add]
  have hunion : prodProb p (fun Γ =>
      LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 ∨
      ∃ l : Fin (k + 1), ∃ v : Fin W, D ≤ vertexDeg Γ l v) ≤
      prodProb p (fun Γ => LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0) +
      prodProb p (fun Γ => ∃ l : Fin (k + 1), ∃ v : Fin W, D ≤ vertexDeg Γ l v) := by
    unfold prodProb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro Γ _
    have hw := prodWeight_nonneg hp0 hp1 Γ
    by_cases h1 : LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 <;>
    by_cases h2 : ∃ l : Fin (k + 1), ∃ v : Fin W, D ≤ vertexDeg Γ l v <;>
    (simp only [h1, h2, or_true, or_false, ↓reduceIte]; linarith)
  exact le_trans hunion (add_le_add hP1 hP2)

end PNP.ThinPathsetDensityMeasureCore
