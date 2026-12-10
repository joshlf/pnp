/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphBranchWidthAndTreeWidthCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Matching Width and Bounded-Treewidth Ternary-Tree Expansion (`Razgon '17` §3)

Formalizes Section 3 of Igor Razgon, *Partial matching width and its application to lower bounds
for branching programs*, arXiv:1709.08890v2 (`2017-09-27`,
`https://arxiv.org/abs/1709.08890`, `https://doi.org/10.48550/arXiv.1709.08890`):

1. **Simple Graphs, Hypergraph/Treewidth Bridge, & Matchings (`Section 1`):**
   - `SGraph`, `SGraph.HasMaxDeg`, `SGraph.toTseitinGraph`, `SGraph.toHypergraph`,
     `SGraph.WalkIn`, `SGraph.IsConnectedOn`, canonical undirected matchings `IsMatching`,
     and degree-bounded vertex-cover edge counting `matching_cover_card_le`.
2. **Partial Matching Width & Witnessing Matchings (`Section 2`, `Defs 2–3`, `Prop 3`):**
   - `HasPartialMatchingWidth`, `partialMatchingWidth`, `IsWitnessingMatching`, and
     `prop3_partialMatchingWidth_of_witnessing` (`2 * partialMatchingWidth G V ≥ w`).
3. **Complete Ternary Trees, `T(H)`, Treewidth `≤ 4p - 1`, & Max-Degree `≤ 6` (`Section 3`):**
   - `ternSize`, `completeTernary h`, `ternProd T H`, `pathGraph m`, `razgonGraph k h`,
     `razgonGraph_maxDeg_le_six`, and an explicit `TreeDecomp` proving
     `HasTreeWidth (razgonGraph k h).toHypergraph (4 * (k / 4) - 1)` (hence `tw ≤ k - 1`,
     and `HasBranchWidth ≤ k` via `bw_le_tw_plus_one`).
4. **Partial Matching Width Lower Bound (`Section 4`, `Lemmas 1–7`, `Theorems 1–2`):**
   - Constructive `tr` with exact `Nat.log 3 x - 1 ≤ tr x ≤ Nat.log 3 x` sandwich.
   - `Lemmas 1–7`, `Theorem 1` (`p * ((tr(|OC|) - tr(p)) / 2)` witnessing matching), and
     `Theorem 2` with explicit integer constants `c₀ = 8`, `c₁ = 5`, `c₂ = 180`
     (`k * Nat.log 2 V.card / 180 ≤ partialMatchingWidth (razgonGraph k h) V`).
-/

set_option autoImplicit false

namespace PNP.PartialMatchingWidthCore

open scoped BigOperators
open PNP.DAGResolutionWidthSize
open PNP.GraphBranchWidthAndTreeWidthCore

/-! ## Section 1: Finite Simple Graphs, Treewidth Bridge, & Canonical Matchings -/

/-- Finite undirected loopless simple graph over `Fin numV` with Boolean adjacency. -/
structure SGraph where
  -- Number of vertices.
  numV : Nat
  -- Symmetric irreflexive adjacency matrix.
  adj : Fin numV → Fin numV → Bool
  -- Adjacency is symmetric.
  symm : ∀ u v : Fin numV, adj u v = adj v u
  -- No self-loops.
  loopless : ∀ u : Fin numV, adj u u = false

namespace SGraph

/-- Set of neighbors of vertex `v` in `G`. -/
def neighbors (G : SGraph) (v : Fin G.numV) : Finset (Fin G.numV) :=
  Finset.univ.filter fun u => G.adj v u

/-- Degree of vertex `v` in `G`. -/
def deg (G : SGraph) (v : Fin G.numV) : Nat :=
  (G.neighbors v).card

/-- Maximum-degree upper bound `Δ` on `G`. -/
def HasMaxDeg (G : SGraph) (Δ : Nat) : Prop :=
  ∀ v : Fin G.numV, G.deg v ≤ Δ

/-- Membership in `G.neighbors v`. -/
@[simp] theorem mem_neighbors {G : SGraph} {v u : Fin G.numV} :
    u ∈ G.neighbors v ↔ G.adj v u = true := by
  simp [neighbors]

/-- Canonical ordered list of undirected edges `(u, v)` with `u.1 < v.1` in `G`. -/
def edgePairs (G : SGraph) : List (Fin G.numV × Fin G.numV) :=
  (List.finRange G.numV).flatMap fun u =>
    (List.finRange G.numV).filterMap fun v =>
      if u.1 < v.1 && G.adj u v then some (u, v) else none

/-- Membership characterization for `G.edgePairs`. -/
theorem mem_edgePairs_iff {G : SGraph} {e : Fin G.numV × Fin G.numV} :
    e ∈ G.edgePairs ↔ e.1.1 < e.2.1 ∧ G.adj e.1 e.2 = true := by
  simp only [edgePairs, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, v, h⟩
    split_ifs at h with hc
    injection h with heq
    rw [← heq]
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc
  · rintro ⟨hlt, hadj⟩
    refine ⟨e.1, e.2, ?_⟩
    have hc : (decide (e.1.1 < e.2.1) && G.adj e.1 e.2) = true :=
      Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hlt, hadj⟩
    simp only [hc, ↓reduceIte]

/-- Convert an `SGraph` into a `DAGResolutionWidthSize.TseitinGraph`. -/
@[reducible] def toTseitinGraph (G : SGraph) : PNP.DAGResolutionWidthSize.TseitinGraph where
  numV := G.numV
  numE := G.edgePairs.length
  endpoints e := G.edgePairs[e.1]'e.isLt
  no_self_loop e := by
    have hm := (mem_edgePairs_iff (G := G)).mp (List.getElem_mem e.isLt)
    intro heq
    rw [heq] at hm
    exact Nat.lt_irrefl _ hm.1

/-- Convert an `SGraph` into a rank-2 `FiniteHypergraph` for `HasTreeWidth`. -/
@[reducible] def toHypergraph (G : SGraph) : FiniteHypergraph :=
  tseitinToHypergraph G.toTseitinGraph

/-- Hyperedge incidence in `G.toHypergraph` agrees with endpoints of `G.edgePairs`. -/
theorem toHypergraph_inc_iff (G : SGraph) (e : Fin G.toHypergraph.numE) (v : Fin G.numV) :
    G.toHypergraph.inc e v = true ↔
      (G.edgePairs[e.1]'e.isLt).1 = v ∨ (G.edgePairs[e.1]'e.isLt).2 = v := by
  dsimp only [toHypergraph, tseitinToHypergraph, toTseitinGraph]
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rfl

/-- Walk inside a vertex subset `S` of `G` from `u` to `v`. -/
inductive WalkIn (G : SGraph) (S : Finset (Fin G.numV)) : Fin G.numV → Fin G.numV → Type where
  | nil (u : Fin G.numV) (hu : u ∈ S) : WalkIn G S u u
  | cons {u w v : Fin G.numV} (hu : u ∈ S) (hadj : G.adj u w = true)
      (rest : WalkIn G S w v) : WalkIn G S u v

/-- Starting vertex of a `WalkIn` lies in `S`. -/
theorem WalkIn.src_mem {G : SGraph} {S : Finset (Fin G.numV)} {u v : Fin G.numV} :
    WalkIn G S u v → u ∈ S
  | .nil _ hu => hu
  | .cons hu _ _ => hu

/-- Ending vertex of a `WalkIn` lies in `S`. -/
theorem WalkIn.dst_mem {G : SGraph} {S : Finset (Fin G.numV)} {u v : Fin G.numV} :
    WalkIn G S u v → v ∈ S
  | .nil _ hu => hu
  | .cons _ _ rest => rest.dst_mem

/-- Concatenate two `WalkIn` paths. -/
def WalkIn.append {G : SGraph} {S : Finset (Fin G.numV)} {u w v : Fin G.numV} :
    WalkIn G S u w → WalkIn G S w v → WalkIn G S u v
  | .nil _ _, p => p
  | .cons hu hadj rest, p => .cons hu hadj (rest.append p)

/-- Reverse a `WalkIn` using edge symmetry. -/
def WalkIn.reverse {G : SGraph} {S : Finset (Fin G.numV)} {u v : Fin G.numV} :
    WalkIn G S u v → WalkIn G S v u
  | .nil u hu => .nil u hu
  | .cons (u := u) hu hadj rest =>
      rest.reverse.append (.cons rest.src_mem (G.symm u _ ▸ hadj) (.nil u hu))

/-- If `role u ≠ role v` along a `WalkIn G S u v`, some edge has endpoints of distinct roles
inside `S`. -/
theorem WalkIn.exists_edge_diff {G : SGraph} {S : Finset (Fin G.numV)} {α : Type}
    (role : Fin G.numV → α) {u v : Fin G.numV} (w : WalkIn G S u v) (hne : role u ≠ role v) :
    ∃ a b : Fin G.numV, a ∈ S ∧ b ∈ S ∧ G.adj a b = true ∧ role a ≠ role b := by
  induction w with
  | nil u _ => exact False.elim (hne rfl)
  | @cons u m v hu hadj rest ih =>
      by_cases hrm : role u = role m
      · exact ih (hrm ▸ hne)
      · exact ⟨u, m, hu, rest.src_mem, hadj, hrm⟩

/-- Connectedness of vertex subset `S` in `G`. -/
def IsConnectedOn (G : SGraph) (S : Finset (Fin G.numV)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, Nonempty (WalkIn G S u v)

/-- Connectedness of the whole graph `G`. -/
def IsConnected (G : SGraph) : Prop :=
  G.IsConnectedOn Finset.univ

end SGraph

/-- Canonical orientation `(min, max)` of an edge pair on `Fin n`. -/
def canonEdge {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u.1 < v.1 then (u, v) else (v, u)

/-- Canonical ordering of `canonEdge u v` when `u ≠ v`. -/
theorem canonEdge_lt {n : Nat} {u v : Fin n} (hne : u ≠ v) :
    (canonEdge u v).1.1 < (canonEdge u v).2.1 := by
  dsimp only [canonEdge]; split_ifs with h
  · exact h
  · have : u.1 ≠ v.1 := fun heq => hne (Fin.ext heq); change v.1 < u.1; omega

/-- Symmetry of `canonEdge`. -/
theorem canonEdge_comm {n : Nat} (u v : Fin n) : canonEdge u v = canonEdge v u := by
  dsimp only [canonEdge]; split_ifs with h1 h2 h2
  · omega
  · rfl
  · rfl
  · have heq : u = v := Fin.ext (by omega); subst heq; rfl

/-- Adjacency of `canonEdge u v` whenever `G.adj u v = true`. -/
theorem canonEdge_adj {G : SGraph} {u v : Fin G.numV} (hadj : G.adj u v = true) :
    G.adj (canonEdge u v).1 (canonEdge u v).2 = true := by
  dsimp only [canonEdge]; split_ifs <;> [exact hadj; exact G.symm u v ▸ hadj]

/-- `u` is an endpoint of `canonEdge u v`. -/
theorem fst_mem_canonEdge {n : Nat} (u v : Fin n) :
    (canonEdge u v).1 = u ∨ (canonEdge u v).2 = u := by
  dsimp only [canonEdge]; split_ifs <;> simp

/-- `v` is an endpoint of `canonEdge u v`. -/
theorem snd_mem_canonEdge {n : Nat} (u v : Fin n) :
    (canonEdge u v).1 = v ∨ (canonEdge u v).2 = v := by
  rw [canonEdge_comm]; exact fst_mem_canonEdge v u

/-- Endpoints of `canonEdge u v` are `{u, v}`. -/
theorem canonEdge_ends {n : Nat} (u v : Fin n) :
    ∀ x : Fin n, (x = (canonEdge u v).1 ∨ x = (canonEdge u v).2) ↔ (x = u ∨ x = v) := fun x => by
  dsimp only [canonEdge]; split_ifs <;> tauto

/-- Canonical matching in `G`: list of canonically oriented edges with pairwise disjoint
endpoints. -/
def IsMatching (G : SGraph) (M : List (Fin G.numV × Fin G.numV)) : Prop :=
  (∀ e ∈ M, e.1.1 < e.2.1 ∧ G.adj e.1 e.2 = true) ∧
  (M.flatMap fun e => [e.1, e.2]).Nodup

/-- Empty list is a matching. -/
theorem isMatching_nil (G : SGraph) : IsMatching G [] :=
  ⟨(fun _ h => by cases h), List.nodup_nil⟩

/-- Filtering a matching preserves `IsMatching`. -/
theorem IsMatching.filter {G : SGraph} {M : List (Fin G.numV × Fin G.numV)}
    (hM : IsMatching G M) (p : Fin G.numV × Fin G.numV → Bool) :
    IsMatching G (M.filter p) := by
  refine ⟨fun e he => hM.1 e (List.mem_filter.mp he).1, ?_⟩
  have hnd : ∀ (xs : List (Fin G.numV × Fin G.numV)),
      (xs.flatMap fun e => [e.1, e.2]).Nodup →
      ((xs.filter p).flatMap fun e => [e.1, e.2]).Nodup := by
    intro xs hxs
    induction xs with
    | nil => exact List.nodup_nil
    | cons e xs ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hxs
        obtain ⟨he1, he2, htail⟩ := hxs
        simp only [List.filter_cons]
        split_ifs
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨fun hm => he1 ?_, fun hm => he2 ?_, ih htail⟩
          · rcases List.mem_cons.mp hm with heq | hm'
            · exact heq ▸ List.mem_cons_self
            · obtain ⟨e', he', hee'⟩ := List.mem_flatMap.mp hm'
              exact List.mem_cons_of_mem _
                (List.mem_flatMap.mpr ⟨e', (List.mem_filter.mp he').1, hee'⟩)
          · obtain ⟨e', he', hee'⟩ := List.mem_flatMap.mp hm
            exact List.mem_flatMap.mpr ⟨e', (List.mem_filter.mp he').1, hee'⟩
        · exact ih htail
  exact hnd M hM.2

/-- Disjoint endpoint lists allow concatenating two matchings. -/
theorem IsMatching.append {G : SGraph} {M₁ M₂ : List (Fin G.numV × Fin G.numV)}
    (h₁ : IsMatching G M₁) (h₂ : IsMatching G M₂)
    (hdisj : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₂,
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) :
    IsMatching G (M₁ ++ M₂) := by
  refine ⟨fun e he => (List.mem_append.mp he).elim (h₁.1 e) (h₂.1 e), ?_⟩
  rw [List.flatMap_append, List.nodup_append]
  refine ⟨h₁.2, h₂.2, ?_⟩
  intro x hx₁ y hx₂ heq
  subst heq
  obtain ⟨e₁, he₁, hxe1⟩ := List.mem_flatMap.mp hx₁
  obtain ⟨e₂, he₂, hxe2⟩ := List.mem_flatMap.mp hx₂
  have hd := hdisj e₁ he₁ e₂ he₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe1 hxe2
  rcases hxe1 with rfl | rfl
  · rcases hxe2 with h | h
    · exact hd.1 h
    · exact hd.2.1 h
  · rcases hxe2 with h | h
    · exact hd.2.2.1 h
    · exact hd.2.2.2 h

/-- Every matching in `G` has `Nodup` edges. -/
theorem IsMatching.nodup {G : SGraph} {M : List (Fin G.numV × Fin G.numV)}
    (hM : IsMatching G M) : M.Nodup := by
  have haux : ∀ (xs : List (Fin G.numV × Fin G.numV)),
      (xs.flatMap fun e => [e.1, e.2]).Nodup → xs.Nodup := by
    intro xs hnd
    induction xs with
    | nil => exact List.nodup_nil
    | cons e xs ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
        rw [List.nodup_cons]
        exact ⟨fun he => hnd.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩)),
          ih hnd.2.2⟩
  exact haux M hM.2

/-- Total length of a matching's endpoint list is `2 * M.length ≤ G.numV`. -/
theorem IsMatching.two_mul_length_le {G : SGraph} {M : List (Fin G.numV × Fin G.numV)}
    (hM : IsMatching G M) : 2 * M.length ≤ G.numV := by
  have hlen : (M.flatMap fun e => [e.1, e.2]).length = 2 * M.length := by
    induction M with
    | nil => simp
    | cons e M ih => simp [List.flatMap_cons]; omega
  have hcard : (M.flatMap fun e => [e.1, e.2]).length =
      (M.flatMap fun e => [e.1, e.2]).toFinset.card :=
    (List.toFinset_card_of_nodup hM.2).symm
  have hle : (M.flatMap fun e => [e.1, e.2]).toFinset.card ≤ G.numV := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (M.flatMap fun e => [e.1, e.2]).toFinset
  omega

private theorem sum_const_nat_eq {α : Type} [DecidableEq α] (s : Finset α) (c : Nat) :
    (∑ _x ∈ s, c) = c * s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]; ring

/-- Any set `M` of canonical edges covered by vertex set `U` in a graph of max degree `Δ`
satisfies `M.card ≤ Δ * U.card`. -/
theorem matching_cover_card_le {G : SGraph} {Δ : Nat} (hdeg : G.HasMaxDeg Δ)
    (M : Finset (Fin G.numV × Fin G.numV))
    (hM : ∀ e ∈ M, e.1.1 < e.2.1 ∧ G.adj e.1 e.2 = true)
    (U : Finset (Fin G.numV)) (hcov : ∀ e ∈ M, e.1 ∈ U ∨ e.2 ∈ U) :
    M.card ≤ Δ * U.card := by
  have hsub : M ⊆ U.biUnion fun u => (G.neighbors u).image (fun v => canonEdge u v) := by
    intro e he
    obtain ⟨hlt, hadj⟩ := hM e he
    rw [Finset.mem_biUnion]
    rcases hcov e he with h1 | h2
    · refine ⟨e.1, h1, Finset.mem_image.mpr ⟨e.2, (G.mem_neighbors).mpr hadj, ?_⟩⟩
      simp [canonEdge, hlt]
    · refine ⟨e.2, h2, Finset.mem_image.mpr ⟨e.1, (G.mem_neighbors).mpr (G.symm e.1 e.2 ▸ hadj), ?_⟩⟩
      rw [canonEdge_comm]
      simp [canonEdge, hlt]
  have hle := Finset.card_le_card hsub
  have hbi : (U.biUnion fun u => (G.neighbors u).image (fun v => canonEdge u v)).card ≤
      ∑ u ∈ U, ((G.neighbors u).image (fun v => canonEdge u v)).card := Finset.card_biUnion_le
  have hsum : ∑ u ∈ U, ((G.neighbors u).image (fun v => canonEdge u v)).card ≤ ∑ _u ∈ U, Δ :=
    Finset.sum_le_sum fun u _ => Nat.le_trans Finset.card_image_le (hdeg u)
  rw [sum_const_nat_eq] at hsum
  exact Nat.le_trans hle (Nat.le_trans hbi hsum)

/-! ## Section 2: Partial Matching Width (`Def 2`), Witnessing Matchings (`Def 3`), & `Prop 3` -/

/-- `SV` is a duplicate-free permutation list enumerating exactly the vertices of `V`. -/
def IsPermList {n : Nat} (V : Finset (Fin n)) (SV : List (Fin n)) : Prop :=
  SV.Nodup ∧ ∀ x : Fin n, x ∈ SV ↔ x ∈ V

/-- Every `V : Finset (Fin n)` admits a permutation list `V.toList`. -/
theorem exists_isPermList {n : Nat} (V : Finset (Fin n)) :
    ∃ SV : List (Fin n), IsPermList V SV :=
  ⟨V.toList, V.nodup_toList, fun _ => Finset.mem_toList⟩

/-- Length of a permutation list equals `V.card`. -/
theorem IsPermList.length_eq {n : Nat} {V : Finset (Fin n)} {SV : List (Fin n)}
    (h : IsPermList V SV) : SV.length = V.card := by
  have h1 : SV.toFinset = V := by ext x; simp [h.2 x]
  rw [← h1, List.toFinset_card_of_nodup h.1]

/-- **Definition 2 (Partial Matching Width lower bound):** Every permutation `SV` of `V` has a
prefix `SV.take t` admitting a matching of size `≥ k` between `SV.take t` and `V(G) \ SV.take t`. -/
def HasPartialMatchingWidth (G : SGraph) (V : Finset (Fin G.numV)) (k : Nat) : Prop :=
  ∀ SV : List (Fin G.numV), IsPermList V SV →
    ∃ t ≤ SV.length, ∃ M : List (Fin G.numV × Fin G.numV),
      IsMatching G M ∧
      (∀ e ∈ M,
        (e.1 ∈ (SV.take t).toFinset ∧ e.2 ∉ (SV.take t).toFinset) ∨
        (e.2 ∈ (SV.take t).toFinset ∧ e.1 ∉ (SV.take t).toFinset)) ∧
      k ≤ M.length

/-- Zero partial matching width always holds. -/
theorem hasPartialMatchingWidth_zero (G : SGraph) (V : Finset (Fin G.numV)) :
    HasPartialMatchingWidth G V 0 := by
  intro _ _
  refine ⟨0, Nat.zero_le _, [], isMatching_nil G, ?_, Nat.zero_le _⟩
  intro _ h; cases h

/-- Any achievable partial matching width is bounded by `G.numV`. -/
theorem hasPartialMatchingWidth_le_numV {G : SGraph} {V : Finset (Fin G.numV)} {k : Nat}
    (h : HasPartialMatchingWidth G V k) : k ≤ G.numV := by
  obtain ⟨SV, hSV⟩ := exists_isPermList V
  obtain ⟨_, _, M, hM, _, hk⟩ := h SV hSV
  have h2 := hM.two_mul_length_le; omega

private theorem exists_not_hasPMW (G : SGraph) (V : Finset (Fin G.numV)) :
    ∃ m : Nat, ¬ HasPartialMatchingWidth G V (m + 1) :=
  ⟨G.numV, fun h => by have := hasPartialMatchingWidth_le_numV h; omega⟩

/-- Exact partial matching width `pmw(G, V)` defined as the maximum achievable `k`. -/
noncomputable def partialMatchingWidth (G : SGraph) (V : Finset (Fin G.numV)) : Nat :=
  @Nat.find (fun m : Nat => ¬ HasPartialMatchingWidth G V (m + 1))
    (Classical.decPred _) (exists_not_hasPMW G V)

/-- Monotonicity of `HasPartialMatchingWidth`. -/
theorem hasPartialMatchingWidth_mono {G : SGraph} {V : Finset (Fin G.numV)} {k₁ k₂ : Nat}
    (hle : k₁ ≤ k₂) (h : HasPartialMatchingWidth G V k₂) : HasPartialMatchingWidth G V k₁ := by
  intro SV hSV; obtain ⟨t, ht, M, hM, hcut, hk⟩ := h SV hSV
  exact ⟨t, ht, M, hM, hcut, Nat.le_trans hle hk⟩

/-- `HasPartialMatchingWidth G V k` implies `k ≤ partialMatchingWidth G V`. -/
theorem le_partialMatchingWidth {G : SGraph} {V : Finset (Fin G.numV)} {k : Nat}
    (hk : HasPartialMatchingWidth G V k) : k ≤ partialMatchingWidth G V := by
  by_contra hlt
  have hspec := @Nat.find_spec (fun m : Nat => ¬ HasPartialMatchingWidth G V (m + 1))
    (Classical.decPred _) (exists_not_hasPMW G V)
  change ¬ HasPartialMatchingWidth G V (partialMatchingWidth G V + 1) at hspec
  exact hspec (hasPartialMatchingWidth_mono (Nat.lt_of_not_le hlt) hk)

/-- `HasPartialMatchingWidth G V (partialMatchingWidth G V)` holds. -/
theorem hasPartialMatchingWidth_partialMatchingWidth (G : SGraph) (V : Finset (Fin G.numV)) :
    HasPartialMatchingWidth G V (partialMatchingWidth G V) := by
  cases h : partialMatchingWidth G V with
  | zero => exact hasPartialMatchingWidth_zero G V
  | succ m =>
      have hlt : m < partialMatchingWidth G V := by rw [h]; exact Nat.lt_succ_self m
      exact Classical.not_not.mp <| @Nat.find_min
        (fun m : Nat => ¬ HasPartialMatchingWidth G V (m + 1))
        (Classical.decPred _) (exists_not_hasPMW G V) m hlt

/-- The three vertex roles w.r.t. a bipartition `(V₁, V₂)` of `V`: in `V₁`, in `V₂`, or outside `V`. -/
inductive Role3 where | inV1 | inV2 | outV deriving DecidableEq, Repr

/-- Role assigned to vertex `v` by disjoint subsets `(V₁, V₂)`. -/
def roleOf {n : Nat} (V₁ V₂ : Finset (Fin n)) (v : Fin n) : Role3 :=
  if v ∈ V₁ then .inV1 else if v ∈ V₂ then .inV2 else .outV

/-- Role characterization for `V₁`. -/
theorem roleOf_inV1 {n : Nat} {V₁ V₂ : Finset (Fin n)} {v : Fin n} (hv : v ∈ V₁) :
    roleOf V₁ V₂ v = .inV1 := by simp [roleOf, hv]

/-- Role characterization for `V₂` when disjoint from `V₁`. -/
theorem roleOf_inV2 {n : Nat} {V₁ V₂ : Finset (Fin n)} {v : Fin n}
    (hdisj : Disjoint V₁ V₂) (hv : v ∈ V₂) : roleOf V₁ V₂ v = .inV2 := by
  simp [roleOf, Finset.disjoint_right.mp hdisj hv, hv]

/-- Role characterization outside `V₁ ∪ V₂`. -/
theorem roleOf_outV {n : Nat} {V₁ V₂ : Finset (Fin n)} {v : Fin n}
    (h1 : v ∉ V₁) (h2 : v ∉ V₂) : roleOf V₁ V₂ v = .outV := by simp [roleOf, h1, h2]

/-- Matching whose every edge has endpoints of distinct `Role3` roles w.r.t. `(V₁, V₂)`. -/
def IsDiffRoleMatching (G : SGraph) (V₁ V₂ : Finset (Fin G.numV))
    (M : List (Fin G.numV × Fin G.numV)) : Prop :=
  IsMatching G M ∧ ∀ e ∈ M, roleOf V₁ V₂ e.1 ≠ roleOf V₁ V₂ e.2

/-- **Definition 3 (Witnessing Matching):** A matching `M` is witnessing for permutation `SV` of `V`
if there exists a prefix-suffix split `(SV.take t, SV.drop t)` supporting every edge of `M`. -/
def IsWitnessingMatching (G : SGraph) (_V : Finset (Fin G.numV)) (SV : List (Fin G.numV))
    (M : List (Fin G.numV × Fin G.numV)) : Prop :=
  ∃ t ≤ SV.length, IsDiffRoleMatching G (SV.take t).toFinset (SV.drop t).toFinset M

/-- Helper: every edge of `IsDiffRoleMatching G V₁ V₂ M` either crosses `(V₁, V₂)` or leaves
`V₁ ∪ V₂`. -/
theorem diffRole_edge_cases {G : SGraph} {V₁ V₂ : Finset (Fin G.numV)}
    (hdisj : Disjoint V₁ V₂) {u v : Fin G.numV} (hne : roleOf V₁ V₂ u ≠ roleOf V₁ V₂ v) :
    ((u ∈ V₁ ∧ v ∈ V₂) ∨ (v ∈ V₁ ∧ u ∈ V₂)) ∨
    ((u ∈ V₁ ∪ V₂ ∧ v ∉ V₁ ∪ V₂) ∨ (v ∈ V₁ ∪ V₂ ∧ u ∉ V₁ ∪ V₂)) := by
  have disjErr : ∀ {x}, x ∈ V₁ → x ∈ V₂ → False := fun h1 h2 => Finset.disjoint_left.mp hdisj h1 h2
  by_cases hu1 : u ∈ V₁ <;> by_cases hu2 : u ∈ V₂ <;>
    by_cases hv1 : v ∈ V₁ <;> by_cases hv2 : v ∈ V₂
  all_goals first
    | exact False.elim (disjErr hu1 hu2) | exact False.elim (disjErr hv1 hv2)
    | exact Or.inl (Or.inl ⟨hu1, hv2⟩) | exact Or.inl (Or.inr ⟨hv1, hu2⟩)
    | exact Or.inr (Or.inl ⟨Finset.mem_union_left _ hu1, fun h => (Finset.mem_union.mp h).elim hv1 hv2⟩)
    | exact Or.inr (Or.inl ⟨Finset.mem_union_right _ hu2, fun h => (Finset.mem_union.mp h).elim hv1 hv2⟩)
    | exact Or.inr (Or.inr ⟨Finset.mem_union_left _ hv1, fun h => (Finset.mem_union.mp h).elim hu1 hu2⟩)
    | exact Or.inr (Or.inr ⟨Finset.mem_union_right _ hv2, fun h => (Finset.mem_union.mp h).elim hu1 hu2⟩)
    | (exfalso; apply hne; first
      | rw [roleOf_inV1 hu1, roleOf_inV1 hv1]
      | rw [roleOf_inV2 hdisj hu2, roleOf_inV2 hdisj hv2]
      | rw [roleOf_outV hu1 hu2, roleOf_outV hv1 hv2])

private theorem pmw_filter_len_split {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun e => !p e).length = xs.length := by
  induction xs with
  | nil => simp
  | cons e rest ih =>
      simp only [List.filter_cons]
      cases p e <;> simp [List.length_cons] <;> omega

/-- **Proposition 3 (`prop3_partialMatchingWidth_of_witnessing`):**
If every permutation `SV` of `V` admits a witnessing matching of size `≥ w`, then
`HasPartialMatchingWidth G V ((w + 1) / 2)`. -/
theorem prop3_partialMatchingWidth_of_witnessing {G : SGraph} {V : Finset (Fin G.numV)} {w : Nat}
    (hw : ∀ SV : List (Fin G.numV), IsPermList V SV →
      ∃ M : List (Fin G.numV × Fin G.numV), IsWitnessingMatching G V SV M ∧ w ≤ M.length) :
    HasPartialMatchingWidth G V ((w + 1) / 2) := by
  intro SV hSV
  obtain ⟨M, ⟨t, ht, hM, hdiff⟩, hlen⟩ := hw SV hSV
  let V₁ := (SV.take t).toFinset
  let V₂ := (SV.drop t).toFinset
  have hdisj : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [V₁, V₂, List.mem_toFinset] at hx1 hx2
    have hnd := hSV.1
    rw [← List.take_append_drop t SV, List.nodup_append] at hnd
    exact hnd.2.2 x hx1 x hx2 rfl
  have hunion : V₁ ∪ V₂ = V := by
    ext x
    simp only [V₁, V₂, Finset.mem_union, List.mem_toFinset, ← hSV.2 x]
    conv_rhs => rw [← List.take_append_drop t SV, List.mem_append]
  let pInt : Fin G.numV × Fin G.numV → Bool :=
    fun e => (decide (e.1 ∈ V₁) && decide (e.2 ∈ V₂)) ||
             (decide (e.2 ∈ V₁) && decide (e.1 ∈ V₂))
  let M₁ := M.filter pInt
  let M₂ := M.filter (fun e => !pInt e)
  have hsum : M₁.length + M₂.length = M.length := pmw_filter_len_split M pInt
  by_cases h1 : (w + 1) / 2 ≤ M₁.length
  · refine ⟨t, ht, M₁, hM.filter pInt, fun e he => ?_, h1⟩
    have hp := (List.mem_filter.mp he).2
    simp only [pInt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨h11, h22⟩ | ⟨h21, h12⟩
    · exact Or.inl ⟨h11, Finset.disjoint_right.mp hdisj h22⟩
    · exact Or.inr ⟨h21, Finset.disjoint_right.mp hdisj h12⟩
  · have h2 : (w + 1) / 2 ≤ M₂.length := by omega
    refine ⟨SV.length, Nat.le_refl _, M₂, hM.filter _, fun e he => ?_, h2⟩
    have hm := List.mem_filter.mp he
    have hp := hm.2
    simp only [Bool.not_eq_true'] at hp
    have htake : (SV.take SV.length).toFinset = V := by
      ext x; simp [List.take_of_length_le (Nat.le_refl _), hSV.2 x]
    rw [htake, ← hunion]
    rcases diffRole_edge_cases hdisj (hdiff e hm.1) with (⟨h11, h22⟩ | ⟨h21, h12⟩) | hbd
    · exfalso
      have ht' : pInt e = true := by simp [pInt, h11, h22]
      rw [hp] at ht'; cases ht'
    · exfalso
      have ht' : pInt e = true := by simp [pInt, h21, h12]
      rw [hp] at ht'; cases ht'
    · exact hbd

/-! ## Section 3: Complete Ternary Trees, `T(H)`, Treewidth `≤ 4p - 1`, & Max-Degree `≤ 6` -/

/-- Number of vertices `(3^(h+1) - 1)/2` in a complete rooted ternary tree of height `h`. -/
def ternSize : Nat → Nat
  | 0 => 1
  | h + 1 => 1 + 3 * ternSize h

/-- Exact algebraic identity `2 * ternSize h = 3 ^ (h + 1) - 1`. -/
theorem two_mul_ternSize (h : Nat) : 2 * ternSize h = 3 ^ (h + 1) - 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
      have hpow : 1 ≤ 3 ^ (h + 1) := Nat.one_le_pow _ _ (by decide)
      dsimp only [ternSize]
      rw [Nat.pow_succ]
      omega

/-- Exact identity `ternSize (h + 2) = 4 + 9 * ternSize h` (`Eq. (1)`). -/
theorem ternSize_add_two (h : Nat) : ternSize (h + 2) = 4 + 9 * ternSize h := by
  simp only [ternSize]; omega

/-- `ternSize h` is strictly positive for all `h`. -/
theorem ternSize_pos (h : Nat) : 0 < ternSize h := by
  induction h with
  | zero => exact Nat.zero_lt_one
  | succ h _ => dsimp only [ternSize]; omega

/-- Monotonicity of `ternSize`. -/
theorem ternSize_mono {a b : Nat} (h : a ≤ b) : ternSize a ≤ ternSize b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => dsimp only [ternSize]; omega

/-- Sandwich `3 ^ h ≤ ternSize h` and `ternSize h < 3 ^ (h + 1)`. -/
theorem ternSize_sandwich (h : Nat) : 3 ^ h ≤ ternSize h ∧ ternSize h < 3 ^ (h + 1) := by
  have h2 := two_mul_ternSize h
  have hpow : 1 ≤ 3 ^ h := Nat.one_le_pow _ _ (by decide)
  have hpow1 : 3 ^ (h + 1) = 3 * 3 ^ h := by rw [Nat.pow_succ]; ring
  omega

/-- Embedding of the `c`-th immediate subtree (`c : Fin 3`) of height `h` into height `h + 1`. -/
def ternSubEmbed (h : Nat) (c : Fin 3) (j : Fin (ternSize h)) : Fin (ternSize (h + 1)) :=
  ⟨1 + c.1 * ternSize h + j.1, by
    dsimp only [ternSize]
    have hc : c.1 + 1 ≤ 3 := c.isLt
    have hmul : (c.1 + 1) * ternSize h ≤ 3 * ternSize h := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- `ternSubEmbed h c` is injective. -/
theorem ternSubEmbed_inj (h : Nat) (c : Fin 3) : Function.Injective (ternSubEmbed h c) := by
  intro j₁ j₂ heq
  have hv := congrArg Fin.val heq
  dsimp only [ternSubEmbed] at hv
  exact Fin.ext (by omega)

/-- Distinct children `c₁ ≠ c₂` have disjoint subtree embeddings. -/
theorem ternSubEmbed_disjoint {h : Nat} {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂)
    (j₁ j₂ : Fin (ternSize h)) :
    ternSubEmbed h c₁ j₁ ≠ ternSubEmbed h c₂ j₂ := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [ternSubEmbed] at hv
  have hc : c₁.1 ≠ c₂.1 := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hc with hlt | hgt
  · have hmul : (c₁.1 + 1) * ternSize h ≤ c₂.1 * ternSize h := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hmul : (c₂.1 + 1) * ternSize h ≤ c₁.1 * ternSize h := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Every non-zero vertex of `Fin (ternSize (h + 1))` lies in `ternSubEmbed h c` for a unique `c`. -/
theorem ternSubEmbed_cover {h : Nat} {u : Fin (ternSize (h + 1))} (hu : u.1 ≠ 0) :
    ∃ (c : Fin 3) (j : Fin (ternSize h)), u = ternSubEmbed h c j := by
  have hpos := ternSize_pos h
  have hu_lt : u.1 < 1 + 3 * ternSize h := u.isLt
  let c : Nat := (u.1 - 1) / ternSize h
  let j : Nat := (u.1 - 1) % ternSize h
  have hc_lt : c < 3 := by
    have : u.1 - 1 < 3 * ternSize h := by omega
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  have hj_lt : j < ternSize h := Nat.mod_lt _ hpos
  refine ⟨⟨c, hc_lt⟩, ⟨j, hj_lt⟩, Fin.ext ?_⟩
  dsimp only [ternSubEmbed, c, j]
  have hdiv := Nat.div_add_mod (u.1 - 1) (ternSize h)
  rw [Nat.mul_comm]
  omega

/-- Adjacency function for the complete rooted ternary tree of height `h` over `Fin (ternSize h)`. -/
def ternAdj : (h : Nat) → Fin (ternSize h) → Fin (ternSize h) → Bool
  | 0, _, _ => false
  | h + 1, u, v =>
      if u.1 = 0 then
        if v.1 = 0 then false
        else decide ((v.1 - 1) % ternSize h = 0)
      else if v.1 = 0 then
        decide ((u.1 - 1) % ternSize h = 0)
      else
        let cu := (u.1 - 1) / ternSize h
        let cv := (v.1 - 1) / ternSize h
        let ju := (u.1 - 1) % ternSize h
        let jv := (v.1 - 1) % ternSize h
        if cu = cv then
          if hju : ju < ternSize h then
            if hjv : jv < ternSize h then
              ternAdj h ⟨ju, hju⟩ ⟨jv, hjv⟩
            else false
          else false
        else false

/-- `ternAdj` is symmetric. -/
theorem ternAdj_symm : ∀ (h : Nat) (u v : Fin (ternSize h)), ternAdj h u v = ternAdj h v u
  | 0, _, _ => rfl
  | h + 1, u, v => by
      dsimp only [ternAdj]
      by_cases hu : u.1 = 0 <;> by_cases hv : v.1 = 0
      · simp [hu, hv]
      · simp [hu, hv]
      · simp [hu, hv]
      · have hpos := ternSize_pos h
        have h1 : (u.1 - 1) % ternSize h < ternSize h := Nat.mod_lt _ hpos
        have h2 : (v.1 - 1) % ternSize h < ternSize h := Nat.mod_lt _ hpos
        simp only [hu, hv, h1, h2, ↓reduceIte, ↓reduceDIte]
        split_ifs
        · exact ternAdj_symm h _ _
        · exfalso; omega
        · exfalso; omega
        · rfl

/-- `ternAdj` has no self-loops. -/
theorem ternAdj_loopless : ∀ (h : Nat) (u : Fin (ternSize h)), ternAdj h u u = false
  | 0, _ => rfl
  | h + 1, u => by
      dsimp only [ternAdj]
      by_cases hu : u.1 = 0
      · simp only [hu, ↓reduceIte]
      · simp only [hu, ↓reduceIte]
        have hpos := ternSize_pos h
        have h1 : (u.1 - 1) % ternSize h < ternSize h := Nat.mod_lt _ hpos
        simp only [h1, ↓reduceDIte]
        exact ternAdj_loopless h _

/-- Complete rooted ternary tree of height `h` as an `SGraph`. -/
@[reducible] def completeTernary (h : Nat) : SGraph where
  numV := ternSize h
  adj := ternAdj h
  symm := ternAdj_symm h
  loopless := ternAdj_loopless h

/-- Root `0` is adjacent to child root `ternSubEmbed h c 0`. -/
theorem ternAdj_root_child (h : Nat) (c : Fin 3) :
    ternAdj (h + 1) ⟨0, ternSize_pos (h + 1)⟩
      (ternSubEmbed h c ⟨0, ternSize_pos h⟩) = true := by
  dsimp only [ternAdj, ternSubEmbed]
  have hne : 1 + c.1 * ternSize h + 0 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, decide_eq_true_eq]
  rw [show 1 + c.1 * ternSize h + 0 - 1 = c.1 * ternSize h by omega]
  exact Nat.mul_mod_left c.1 (ternSize h)

/-- Root `0` adjacency characterizes exact child roots `ternSubEmbed h c 0`. -/
theorem ternAdj_root_iff (h : Nat) (v : Fin (ternSize (h + 1))) :
    ternAdj (h + 1) ⟨0, ternSize_pos (h + 1)⟩ v = true ↔
      ∃ c : Fin 3, v = ternSubEmbed h c ⟨0, ternSize_pos h⟩ := by
  constructor
  · intro hadj
    dsimp only [ternAdj] at hadj
    by_cases hv : v.1 = 0
    · simp only [hv, ↓reduceIte] at hadj; cases hadj
    · simp only [hv, ↓reduceIte, decide_eq_true_eq] at hadj
      obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover hv
      refine ⟨c, congrArg (ternSubEmbed h c) (Fin.ext ?_)⟩
      dsimp only [ternSubEmbed] at hadj
      rw [show 1 + c.1 * ternSize h + j.1 - 1 = j.1 + c.1 * ternSize h by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt] at hadj
      exact hadj
  · rintro ⟨c, rfl⟩
    exact ternAdj_root_child h c

/-- `ternSubEmbed h c` preserves `ternAdj`. -/
theorem ternAdj_subEmbed (h : Nat) (c : Fin 3) (j₁ j₂ : Fin (ternSize h)) :
    ternAdj (h + 1) (ternSubEmbed h c j₁) (ternSubEmbed h c j₂) = ternAdj h j₁ j₂ := by
  dsimp only [ternAdj, ternSubEmbed]
  have h1 : 1 + c.1 * ternSize h + j₁.1 ≠ 0 := by omega
  have h2 : 1 + c.1 * ternSize h + j₂.1 ≠ 0 := by omega
  have hd1 : (1 + c.1 * ternSize h + j₁.1 - 1) / ternSize h = c.1 := by
    rw [show 1 + c.1 * ternSize h + j₁.1 - 1 = j₁.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_div_left _ _ (ternSize_pos h), Nat.div_eq_of_lt j₁.isLt, Nat.zero_add]
  have hd2 : (1 + c.1 * ternSize h + j₂.1 - 1) / ternSize h = c.1 := by
    rw [show 1 + c.1 * ternSize h + j₂.1 - 1 = j₂.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_div_left _ _ (ternSize_pos h), Nat.div_eq_of_lt j₂.isLt, Nat.zero_add]
  have hm1 : (1 + c.1 * ternSize h + j₁.1 - 1) % ternSize h = j₁.1 := by
    rw [show 1 + c.1 * ternSize h + j₁.1 - 1 = j₁.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₁.isLt]
  have hm2 : (1 + c.1 * ternSize h + j₂.1 - 1) % ternSize h = j₂.1 := by
    rw [show 1 + c.1 * ternSize h + j₂.1 - 1 = j₂.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₂.isLt]
  simp only [h1, h2, ↓reduceIte, hd1, hd2, hm1, hm2, j₁.isLt, j₂.isLt, ↓reduceDIte]

/-- Different immediate subtrees `c₁ ≠ c₂` have no edges between them. -/
theorem ternAdj_subEmbed_ne {h : Nat} {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂)
    (j₁ j₂ : Fin (ternSize h)) :
    ternAdj (h + 1) (ternSubEmbed h c₁ j₁) (ternSubEmbed h c₂ j₂) = false := by
  dsimp only [ternAdj, ternSubEmbed]
  have h1 : 1 + c₁.1 * ternSize h + j₁.1 ≠ 0 := by omega
  have h2 : 1 + c₂.1 * ternSize h + j₂.1 ≠ 0 := by omega
  have hd1 : (1 + c₁.1 * ternSize h + j₁.1 - 1) / ternSize h = c₁.1 := by
    rw [show 1 + c₁.1 * ternSize h + j₁.1 - 1 = j₁.1 + ternSize h * c₁.1 by ring_nf; omega,
      Nat.add_mul_div_left _ _ (ternSize_pos h), Nat.div_eq_of_lt j₁.isLt, Nat.zero_add]
  have hd2 : (1 + c₂.1 * ternSize h + j₂.1 - 1) / ternSize h = c₂.1 := by
    rw [show 1 + c₂.1 * ternSize h + j₂.1 - 1 = j₂.1 + ternSize h * c₂.1 by ring_nf; omega,
      Nat.add_mul_div_left _ _ (ternSize_pos h), Nat.div_eq_of_lt j₂.isLt, Nat.zero_add]
  have hne' : c₁.1 ≠ c₂.1 := fun e => hne (Fin.ext e)
  simp only [h1, h2, ↓reduceIte, hd1, hd2, hne']

/-- Parent function on non-root vertices of `completeTernary h`. -/
def ternParent : {h : Nat} → (u : Fin (ternSize h)) → u.1 ≠ 0 → Fin (ternSize h)
  | 0, u, hu => False.elim (hu (by have := u.isLt; dsimp [ternSize] at this; omega))
  | h + 1, u, _ =>
      let c := (u.1 - 1) / ternSize h
      let j := (u.1 - 1) % ternSize h
      if hj0 : j = 0 then ⟨0, ternSize_pos (h + 1)⟩
      else
        have hc : c < 3 := by
          have := u.isLt; dsimp only [ternSize] at this
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hj : j < ternSize h := Nat.mod_lt _ (ternSize_pos h)
        ternSubEmbed h ⟨c, hc⟩ (ternParent ⟨j, hj⟩ hj0)

/-- `ternParent u` has strictly smaller index and is adjacent to `u`. -/
theorem ternParent_spec : ∀ {h : Nat} (u : Fin (ternSize h)) (hu : u.1 ≠ 0),
    (ternParent u hu).1 < u.1 ∧ ternAdj h u (ternParent u hu) = true
  | 0, u, hu => False.elim (hu (by have := u.isLt; dsimp [ternSize] at this; omega))
  | h + 1, u, hu => by
      dsimp only [ternParent]
      by_cases hj0 : (u.1 - 1) % ternSize h = 0
      · simp only [hj0, ↓reduceDIte]
        refine ⟨by omega, ?_⟩
        rw [ternAdj_symm]
        dsimp only [ternAdj]
        simp only [hu, ↓reduceIte, decide_eq_true_eq, hj0]
      · simp only [hj0, ↓reduceDIte]
        have hpos := ternSize_pos h
        have hj : (u.1 - 1) % ternSize h < ternSize h := Nat.mod_lt _ hpos
        have hc : (u.1 - 1) / ternSize h < 3 := by
          have := u.isLt; dsimp only [ternSize] at this
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have ih := ternParent_spec ⟨(u.1 - 1) % ternSize h, hj⟩ hj0
        have hu_eq : u = ternSubEmbed h ⟨(u.1 - 1) / ternSize h, hc⟩
            ⟨(u.1 - 1) % ternSize h, hj⟩ := by
          apply Fin.ext
          dsimp only [ternSubEmbed]
          have hdm := Nat.div_add_mod (u.1 - 1) (ternSize h)
          rw [Nat.mul_comm]; omega
        constructor
        · conv_rhs => rw [hu_eq]
          dsimp only [ternSubEmbed]
          exact Nat.add_lt_add_left ih.1 _
        · calc ternAdj (h + 1) u _
              = ternAdj (h + 1) (ternSubEmbed h ⟨(u.1 - 1) / ternSize h, hc⟩
                  ⟨(u.1 - 1) % ternSize h, hj⟩)
                  (ternSubEmbed h ⟨(u.1 - 1) / ternSize h, hc⟩
                  (ternParent ⟨(u.1 - 1) % ternSize h, hj⟩ hj0)) := by
                congr 1
            _ = ternAdj h ⟨(u.1 - 1) % ternSize h, hj⟩
                  (ternParent ⟨(u.1 - 1) % ternSize h, hj⟩ hj0) :=
                ternAdj_subEmbed h _ _ _
            _ = true := ih.2

/-- Explicit formula for `ternParent` on `ternSubEmbed h c j`. -/
theorem ternParent_subEmbed {h : Nat} (c : Fin 3) (j : Fin (ternSize h))
    (hne : (ternSubEmbed h c j).1 ≠ 0) :
    ternParent (ternSubEmbed h c j) hne =
      if hj0 : j.1 = 0 then ⟨0, ternSize_pos (h + 1)⟩
      else ternSubEmbed h c (ternParent j hj0) := by
  dsimp only [ternParent]
  have hm : (1 + c.1 * ternSize h + j.1 - 1) % ternSize h = j.1 := by
    rw [show 1 + c.1 * ternSize h + j.1 - 1 = j.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have hd : (1 + c.1 * ternSize h + j.1 - 1) / ternSize h = c.1 := by
    rw [show 1 + c.1 * ternSize h + j.1 - 1 = j.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_div_left _ _ (ternSize_pos h), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  change (if hj0 : (1 + c.1 * ternSize h + j.1 - 1) % ternSize h = 0 then _ else _) = _
  simp only [hm]
  split_ifs with hj0
  · rfl
  · have hcc : (⟨(1 + c.1 * ternSize h + j.1 - 1) / ternSize h, hd.symm ▸ c.isLt⟩ : Fin 3) = c :=
      Fin.ext hd
    have hjj : (⟨(1 + c.1 * ternSize h + j.1 - 1) % ternSize h,
        Nat.mod_lt _ (ternSize_pos h)⟩ : Fin (ternSize h)) = j := Fin.ext hm
    have hcong : ∀ (c₁ c₂ : Fin 3) (j₁ j₂ : Fin (ternSize h))
        (h₁ : j₁.1 ≠ 0) (h₂ : j₂.1 ≠ 0), c₁ = c₂ → j₁ = j₂ →
        ternSubEmbed h c₁ (ternParent j₁ h₁) = ternSubEmbed h c₂ (ternParent j₂ h₂) := by
      rintro c _ j _ h₁ h₂ rfl rfl; rfl
    exact hcong _ c _ j _ hj0 hcc hjj

/-- Any ancestor-closed subset `S` containing root `0` is connected in `completeTernary h`. -/
theorem completeTernary_isConnectedOn (h : Nat) (S : Finset (Fin (ternSize h)))
    (h0 : ⟨0, ternSize_pos h⟩ ∈ S)
    (hclosed : ∀ u ∈ S, (hu : u.1 ≠ 0) → ternParent u hu ∈ S) :
    (completeTernary h).IsConnectedOn S := by
  have hwalk0 : ∀ (k : Nat) (u : Fin (ternSize h)), u.1 ≤ k → u ∈ S →
      Nonempty ((completeTernary h).WalkIn S u ⟨0, ternSize_pos h⟩) := by
    intro k
    induction k with
    | zero =>
        intro u huk huS
        have heq : u = ⟨0, ternSize_pos h⟩ := Fin.ext (Nat.eq_zero_of_le_zero huk)
        subst heq
        exact ⟨.nil _ huS⟩
    | succ k ih =>
        intro u huk huS
        by_cases hu0 : u.1 = 0
        · have heq : u = ⟨0, ternSize_pos h⟩ := Fin.ext hu0
          subst heq
          exact ⟨.nil _ huS⟩
        · obtain ⟨hplt, hadj⟩ := ternParent_spec u hu0
          obtain ⟨w⟩ := ih (ternParent u hu0) (by omega) (hclosed u huS hu0)
          exact ⟨.cons huS hadj w⟩
  refine ⟨⟨⟨0, ternSize_pos h⟩, h0⟩, fun u hu v hv => ?_⟩
  obtain ⟨wu⟩ := hwalk0 (ternSize h) u (Nat.le_of_lt u.isLt) hu
  obtain ⟨wv⟩ := hwalk0 (ternSize h) v (Nat.le_of_lt v.isLt) hv
  exact ⟨wu.append wv.reverse⟩

/-- `completeTernary h` is connected. -/
theorem completeTernary_isConnected (h : Nat) : (completeTernary h).IsConnected :=
  completeTernary_isConnectedOn h Finset.univ (Finset.mem_univ _) fun _ _ _ => Finset.mem_univ _

/-- Degree bounds on `completeTernary h`: root has degree `≤ 3` and every vertex has degree `≤ 4`. -/
theorem completeTernary_deg_bounds : ∀ (h : Nat),
    (completeTernary h).deg ⟨0, ternSize_pos h⟩ ≤ 3 ∧ (completeTernary h).HasMaxDeg 4
  | 0 => by
      have h0 : (completeTernary 0).neighbors ⟨0, ternSize_pos 0⟩ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [SGraph.mem_neighbors] at hv
        simp only [ternAdj] at hv
        cases hv
      refine ⟨by dsimp [SGraph.deg]; rw [h0]; simp, fun u => ?_⟩
      have hu : u = ⟨0, ternSize_pos 0⟩ := by
        apply Fin.ext
        have hlt : u.1 < 1 := by change u.1 < ternSize 0; exact u.isLt
        change u.1 = 0; omega
      rw [hu]; dsimp [SGraph.deg]; rw [h0]; simp
  | h + 1 => by
      obtain ⟨ih0, ihmax⟩ := completeTernary_deg_bounds h
      have hroot_le : ((completeTernary (h + 1)).neighbors ⟨0, ternSize_pos (h + 1)⟩).card ≤ 3 := by
        have hsub : (completeTernary (h + 1)).neighbors ⟨0, ternSize_pos (h + 1)⟩ ⊆
            Finset.univ.image (fun c : Fin 3 => ternSubEmbed h c ⟨0, ternSize_pos h⟩) := by
          intro v hv
          rw [SGraph.mem_neighbors] at hv
          obtain ⟨c, hc⟩ := (ternAdj_root_iff h v).mp hv
          exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc.symm⟩
        exact Nat.le_trans (Finset.card_le_card hsub) (Nat.le_trans Finset.card_image_le (by simp))
      refine ⟨hroot_le, fun u => ?_⟩
      by_cases hu0 : u.1 = 0
      · have heq : u = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hu0
        rw [heq]; dsimp only [SGraph.deg]; omega
      · obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover hu0
        have hsub : (completeTernary (h + 1)).neighbors (ternSubEmbed h c j) ⊆
            insert ⟨0, ternSize_pos (h + 1)⟩
              (((completeTernary h).neighbors j).image (ternSubEmbed h c)) := by
          intro v hv
          rw [SGraph.mem_neighbors] at hv
          by_cases hv0 : v.1 = 0
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hv0))
          · obtain ⟨c', j', rfl⟩ := ternSubEmbed_cover hv0
            by_cases hcc : c = c'
            · subst hcc
              rw [Finset.mem_insert]
              right
              refine Finset.mem_image.mpr ⟨j', ?_, rfl⟩
              rw [SGraph.mem_neighbors]
              dsimp only [completeTernary] at hv ⊢
              rwa [ternAdj_subEmbed] at hv
            · exfalso
              dsimp only [completeTernary] at hv
              rw [ternAdj_subEmbed_ne hcc] at hv
              cases hv
        by_cases hj0 : j.1 = 0
        · have heq : j = ⟨0, ternSize_pos h⟩ := Fin.ext hj0
          subst heq
          have hle : ((completeTernary (h + 1)).neighbors
              (ternSubEmbed h c ⟨0, ternSize_pos h⟩)).card ≤
              1 + (((completeTernary h).neighbors ⟨0, ternSize_pos h⟩).image
                (ternSubEmbed h c)).card := by
            refine Nat.le_trans (Finset.card_le_card hsub) ?_
            exact Nat.le_trans (Finset.card_insert_le _ _) (by rw [Nat.add_comm])
          have him := Finset.card_image_le
            (f := ternSubEmbed h c) (s := (completeTernary h).neighbors ⟨0, ternSize_pos h⟩)
          dsimp only [SGraph.deg] at ih0 ⊢
          omega
        · have hsub2 : (completeTernary (h + 1)).neighbors (ternSubEmbed h c j) ⊆
              ((completeTernary h).neighbors j).image (ternSubEmbed h c) := by
            intro v hv
            rcases Finset.mem_insert.mp (hsub hv) with h0 | h1
            · exfalso
              rw [SGraph.mem_neighbors] at hv
              dsimp only [completeTernary] at hv
              rw [h0, ternAdj_symm] at hv
              obtain ⟨c', hc'⟩ := (ternAdj_root_iff h _).mp hv
              by_cases he : c = c'
              · subst he; exact hj0 (congrArg Fin.val (ternSubEmbed_inj h c hc'))
              · exact ternSubEmbed_disjoint he j ⟨0, ternSize_pos h⟩ hc'
            · exact h1
          exact Nat.le_trans (Nat.le_trans (Finset.card_le_card hsub2) Finset.card_image_le) (ihmax j)

/-- Pack a pair `(u, i) : Fin n × Fin m` into `Fin (n * m)`. -/
def packVert (n m : Nat) (u : Fin n) (i : Fin m) : Fin (n * m) :=
  ⟨u.1 * m + i.1, by
    have hu : u.1 + 1 ≤ n := u.isLt
    have hmul : (u.1 + 1) * m ≤ n * m := Nat.mul_le_mul_right m hu
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- Extract the first coordinate `Fin n` from `Fin (n * m)` (when `0 < m`). -/
def vertFst {n m : Nat} (_hm : 0 < m) (w : Fin (n * m)) : Fin n :=
  ⟨w.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq w.isLt (Nat.mul_comm n m))⟩

/-- Extract the second coordinate `Fin m` from `Fin (n * m)` (when `0 < m`). -/
def vertSnd {n m : Nat} (hm : 0 < m) (w : Fin (n * m)) : Fin m :=
  ⟨w.1 % m, Nat.mod_lt _ hm⟩

/-- `vertFst` and `vertSnd` invert `packVert`. -/
@[simp] theorem vertFst_packVert {n m : Nat} (hm : 0 < m) (u : Fin n) (i : Fin m) :
    vertFst hm (packVert n m u i) = u := by
  apply Fin.ext
  dsimp only [vertFst, packVert]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.isLt, Nat.zero_add]

/-- `vertSnd` inverts `packVert`. -/
@[simp] theorem vertSnd_packVert {n m : Nat} (hm : 0 < m) (u : Fin n) (i : Fin m) :
    vertSnd hm (packVert n m u i) = i := by
  apply Fin.ext
  dsimp only [vertSnd, packVert]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- `packVert` inverts `(vertFst, vertSnd)`. -/
@[simp] theorem packVert_vertFst_vertSnd {n m : Nat} (hm : 0 < m) (w : Fin (n * m)) :
    packVert n m (vertFst hm w) (vertSnd hm w) = w := by
  apply Fin.ext
  dsimp only [packVert, vertFst, vertSnd]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- `packVert` is injective. -/
theorem packVert_inj {n m : Nat} (hm : 0 < m) {u₁ u₂ : Fin n} {i₁ i₂ : Fin m}
    (heq : packVert n m u₁ i₁ = packVert n m u₂ i₂) : u₁ = u₂ ∧ i₁ = i₂ :=
  ⟨by rw [← vertFst_packVert hm u₁ i₁, heq, vertFst_packVert hm u₂ i₂],
   by rw [← vertSnd_packVert hm u₁ i₁, heq, vertSnd_packVert hm u₂ i₂]⟩

/-- Cartesian product graph `T(H)` (`SGraph` over `Fin (T.numV * H.numV)`). -/
@[reducible] def ternProd (T H : SGraph) : SGraph where
  numV := T.numV * H.numV
  adj w₁ w₂ :=
    if hH : 0 < H.numV then
      let u₁ := vertFst hH w₁
      let u₂ := vertFst hH w₂
      let i₁ := vertSnd hH w₁
      let i₂ := vertSnd hH w₂
      (decide (u₁ = u₂) && H.adj i₁ i₂) || (decide (i₁ = i₂) && T.adj u₁ u₂)
    else false
  symm w₁ w₂ := by
    by_cases hH : 0 < H.numV
    · simp only [hH, ↓reduceDIte]
      rw [H.symm (vertSnd hH w₁) (vertSnd hH w₂), T.symm (vertFst hH w₁) (vertFst hH w₂)]
      simp only [eq_comm]
    · simp only [hH, ↓reduceDIte]
  loopless w := by
    by_cases hH : 0 < H.numV
    · simp only [hH, ↓reduceDIte, H.loopless, T.loopless, Bool.and_false, Bool.or_self]
    · simp only [hH, ↓reduceDIte]

/-- Adjacency in `ternProd T H` on packed coordinates. -/
theorem ternProd_adj_pack {T H : SGraph} (hH : 0 < H.numV)
    (u₁ u₂ : Fin T.numV) (i₁ i₂ : Fin H.numV) :
    (ternProd T H).adj (packVert T.numV H.numV u₁ i₁) (packVert T.numV H.numV u₂ i₂) =
      ((decide (u₁ = u₂) && H.adj i₁ i₂) || (decide (i₁ = i₂) && T.adj u₁ u₂)) := by
  dsimp only [ternProd]
  simp only [hH, ↓reduceDIte, vertFst_packVert, vertSnd_packVert]

/-- Degree bound on `ternProd T H`. -/
theorem ternProd_hasMaxDeg {T H : SGraph} {dT dH : Nat}
    (hT : T.HasMaxDeg dT) (hHdeg : H.HasMaxDeg dH) :
    (ternProd T H).HasMaxDeg (dT + dH) := by
  intro w
  by_cases hH : 0 < H.numV
  · let u := vertFst hH w
    let i := vertSnd hH w
    have hsub : (ternProd T H).neighbors w ⊆
        (H.neighbors i).image (fun j => packVert T.numV H.numV u j) ∪
        (T.neighbors u).image (fun v => packVert T.numV H.numV v i) := by
      intro w' hw'
      rw [SGraph.mem_neighbors] at hw'
      dsimp only [ternProd] at hw'
      simp only [hH, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw'
      rw [Finset.mem_union]
      rcases hw' with ⟨hu, hadj⟩ | ⟨hi, hadj⟩
      · left
        refine Finset.mem_image.mpr ⟨vertSnd hH w', (H.mem_neighbors).mpr hadj, ?_⟩
        change packVert T.numV H.numV (vertFst hH w) (vertSnd hH w') = w'
        rw [hu, packVert_vertFst_vertSnd hH w']
      · right
        refine Finset.mem_image.mpr ⟨vertFst hH w', (T.mem_neighbors).mpr hadj, ?_⟩
        change packVert T.numV H.numV (vertFst hH w') (vertSnd hH w) = w'
        rw [hi, packVert_vertFst_vertSnd hH w']
    have hcard := Nat.le_trans (Finset.card_le_card hsub)
      (Nat.le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    have hd1 : (H.neighbors i).card ≤ dH := hHdeg i
    have hd2 : (T.neighbors u).card ≤ dT := hT u
    dsimp only [SGraph.deg]
    omega
  · have he : (ternProd T H).neighbors w = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w' hw'
      rw [SGraph.mem_neighbors] at hw'
      simp only [hH, ↓reduceDIte] at hw'
      cases hw'
    dsimp only [SGraph.deg]; rw [he]; simp

/-- Simple path graph `Path_m` on `m` vertices (`0..m-1`). -/
@[reducible] def pathGraph (m : Nat) : SGraph where
  numV := m
  adj u v := decide (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)
  symm u v := by simp [or_comm]
  loopless u := by simp

/-- `pathGraph m` has max degree `≤ 2`. -/
theorem pathGraph_hasMaxDeg (m : Nat) : (pathGraph m).HasMaxDeg 2 := by
  intro u
  have hsub : (pathGraph m).neighbors u ⊆
      (Finset.univ.filter fun v : Fin m => v.1 = u.1 + 1 ∨ v.1 + 1 = u.1) := by
    intro v hv
    rw [SGraph.mem_neighbors] at hv
    dsimp only [pathGraph] at hv
    rw [decide_eq_true_eq] at hv
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ v, hv.elim (fun h => Or.inl h.symm) Or.inr⟩
  have hsub2 : (Finset.univ.filter fun v : Fin m =>
      v.1 = u.1 + 1 ∨ v.1 + 1 = u.1).card ≤ 2 := by
    let S₁ := Finset.univ.filter fun v : Fin m => v.1 = u.1 + 1
    let S₂ := Finset.univ.filter fun v : Fin m => v.1 + 1 = u.1
    have hsu : (Finset.univ.filter fun v : Fin m =>
        v.1 = u.1 + 1 ∨ v.1 + 1 = u.1) ⊆ S₁ ∪ S₂ := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact hv.2.elim (fun h => Or.inl ⟨hv.1, h⟩) (fun h => Or.inr ⟨hv.1, h⟩)
    have hc1 : S₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      simp only [S₁, Finset.mem_filter] at ha hb
      exact Fin.ext (by omega)
    have hc2 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      simp only [S₂, Finset.mem_filter] at ha hb
      exact Fin.ext (by omega)
    exact Nat.le_trans (Finset.card_le_card hsu)
      (Nat.le_trans (Finset.card_union_le S₁ S₂) (by omega))
  exact Nat.le_trans (Finset.card_le_card hsub) hsub2

/-- `pathGraph m` is connected whenever `1 ≤ m`. -/
theorem pathGraph_isConnected {m : Nat} (hm : 1 ≤ m) : (pathGraph m).IsConnected := by
  have hwalk0 : ∀ (k : Nat) (u : Fin m), u.1 ≤ k →
      Nonempty ((pathGraph m).WalkIn Finset.univ u ⟨0, hm⟩) := by
    intro k
    induction k with
    | zero =>
        intro u huk
        have heq : u = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero huk)
        subst heq
        exact ⟨.nil _ (Finset.mem_univ _)⟩
    | succ k ih =>
        intro u huk
        by_cases hu0 : u.1 = 0
        · have heq : u = ⟨0, hm⟩ := Fin.ext hu0
          subst heq
          exact ⟨.nil _ (Finset.mem_univ _)⟩
        · let p : Fin m := ⟨u.1 - 1, by omega⟩
          have hadj : (pathGraph m).adj u p = true := by
            dsimp only [pathGraph, p]; rw [decide_eq_true_eq]; right; omega
          obtain ⟨wp⟩ := ih p (by dsimp [p]; omega)
          exact ⟨.cons (Finset.mem_univ u) hadj wp⟩
  refine ⟨⟨⟨0, hm⟩, Finset.mem_univ _⟩, fun u _ v _ => ?_⟩
  obtain ⟨wu⟩ := hwalk0 m u (Nat.le_of_lt u.isLt)
  obtain ⟨wv⟩ := hwalk0 m v (Nat.le_of_lt v.isLt)
  exact ⟨wu.append wv.reverse⟩

/-- Razgon's bounded-treewidth graph family `G_k`: `T_h(Path_{2 * (k / 4)})`. -/
@[reducible] def razgonGraph (k h : Nat) : SGraph :=
  ternProd (completeTernary h) (pathGraph (2 * (k / 4)))

/-- `razgonGraph k h` has max degree at most `6` (hence `≤ 7`). -/
theorem razgonGraph_maxDeg_le_six (k h : Nat) : (razgonGraph k h).HasMaxDeg 6 :=
  ternProd_hasMaxDeg (completeTernary_deg_bounds h).2 (pathGraph_hasMaxDeg (2 * (k / 4)))

/-- List of all vertices in the copy of `H` at tree node `u : Fin (ternSize h₀)`. -/
def copyVerts (h₀ m : Nat) (u : Fin (ternSize h₀)) : List (Fin (ternSize h₀ * m)) :=
  (List.finRange m).map (fun i => packVert (ternSize h₀) m u i)

/-- Membership in `copyVerts`. -/
theorem mem_copyVerts {h₀ m : Nat} (hm : 0 < m) {u : Fin (ternSize h₀)}
    {w : Fin (ternSize h₀ * m)} :
    w ∈ copyVerts h₀ m u ↔ vertFst hm w = u := by
  dsimp only [copyVerts]
  rw [List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact vertFst_packVert hm u i
  · intro heq
    refine ⟨vertSnd hm w, List.mem_finRange _, ?_⟩
    rw [← heq, packVert_vertFst_vertSnd]

/-- Length of `copyVerts h₀ m u` is `m`. -/
theorem copyVerts_length (h₀ m : Nat) (u : Fin (ternSize h₀)) :
    (copyVerts h₀ m u).length = m := by
  simp [copyVerts]

private theorem memBool_list_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memBool]
  | cons y ys ih =>
      simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at ih ⊢
      constructor
      · rintro (h | h)
        · exact h ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.mp h)
      · rintro h
        rcases List.mem_cons.mp h with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr hy)

/-- Recursive `BagTree` for `(completeTernary h₀)(H)`: each node carries its own copy `H^u` plus
its parent's copy `H^{par(u)}`. -/
def buildTHBagTree (h₀ m : Nat) :
    (d : Nat) → (Fin (ternSize d) → Fin (ternSize h₀)) →
    List (Fin (ternSize h₀ * m)) → BagTree (ternSize h₀ * m)
  | 0, f, parBag => .node (parBag ++ copyVerts h₀ m (f ⟨0, ternSize_pos 0⟩)) []
  | d + 1, f, parBag =>
      let rootV := f ⟨0, ternSize_pos (d + 1)⟩
      let curCopy := copyVerts h₀ m rootV
      let ch := (List.finRange 3).map fun c =>
        buildTHBagTree h₀ m d (fun j => f (ternSubEmbed d c j)) curCopy
      .node (parBag ++ curCopy) ch

/-- Characterization of `hasVert` inside `buildTHBagTree`. -/
theorem buildTHBagTree_hasVert_iff {h₀ m : Nat} (hm : 0 < m) :
    ∀ (d : Nat) (f : Fin (ternSize d) → Fin (ternSize h₀))
      (parBag : List (Fin (ternSize h₀ * m))) (w : Fin (ternSize h₀ * m)),
      (buildTHBagTree h₀ m d f parBag).hasVert w = true ↔
        w ∈ parBag ∨ ∃ j : Fin (ternSize d), f j = vertFst hm w
  | 0, f, parBag, w => by
      dsimp only [buildTHBagTree]
      rw [BagTree.hasVert_node, List.any_nil, Bool.or_false]
      rw [memBool_list_iff, List.mem_append, mem_copyVerts hm]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨⟨0, ternSize_pos 0⟩, h.symm⟩
      · rintro (h | ⟨j, hj⟩)
        · exact Or.inl h
        · right
          have hj0 : j = ⟨0, ternSize_pos 0⟩ :=
            Fin.ext (by have : j.1 < 1 := j.isLt; change j.1 = 0; omega)
          rw [hj0] at hj; exact hj.symm
  | d + 1, f, parBag, w => by
      dsimp only [buildTHBagTree]
      rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_list_iff, List.mem_append,
        mem_copyVerts hm, List.any_eq_true]
      constructor
      · rintro ((h | h) | ⟨ch, hch, hcv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨0, ternSize_pos (d + 1)⟩, h.symm⟩
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hch
          rw [buildTHBagTree_hasVert_iff hm d] at hcv
          rcases hcv with hc | ⟨j, hj⟩
          · rw [mem_copyVerts hm] at hc
            exact Or.inr ⟨⟨0, ternSize_pos (d + 1)⟩, hc.symm⟩
          · exact Or.inr ⟨ternSubEmbed d c j, hj⟩
      · rintro (h | ⟨j, hj⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hj0 : j.1 = 0
          · have heq : j = ⟨0, ternSize_pos (d + 1)⟩ := Fin.ext hj0
            subst heq
            exact Or.inl (Or.inr hj.symm)
          · obtain ⟨c, j', rfl⟩ := ternSubEmbed_cover hj0
            right
            refine ⟨_, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩, ?_⟩
            rw [buildTHBagTree_hasVert_iff hm d]
            exact Or.inr ⟨j', hj⟩

/-- Every bag in `buildTHBagTree` has cardinality bounded by `2 * m`. -/
theorem buildTHBagTree_maxBagCard_le (h₀ m : Nat) :
    ∀ (d : Nat) (f : Fin (ternSize d) → Fin (ternSize h₀))
      (parBag : List (Fin (ternSize h₀ * m))),
      parBag.length ≤ m → (buildTHBagTree h₀ m d f parBag).maxBagCard ≤ 2 * m := by
  intro d f parBag hp
  refine BagTree.maxBagCard_le_of_allBags (2 * m) _ fun b hb => ?_
  have hlen : ∀ (d : Nat) (f : Fin (ternSize d) → Fin (ternSize h₀))
      (parBag : List (Fin (ternSize h₀ * m))),
      parBag.length ≤ m → ∀ b ∈ (buildTHBagTree h₀ m d f parBag).allBags, b.length ≤ 2 * m := by
    intro d
    induction d with
    | zero =>
        intro f parBag hp b hb
        dsimp only [buildTHBagTree] at hb
        rw [BagTree.allBags_node, List.flatMap_nil] at hb
        rcases List.mem_cons.mp hb with rfl | h
        · rw [List.length_append, copyVerts_length]; omega
        · cases h
    | succ d ih =>
        intro f parBag hp b hb
        dsimp only [buildTHBagTree] at hb
        rw [BagTree.allBags_node] at hb
        rcases List.mem_cons.mp hb with rfl | hmem
        · rw [List.length_append, copyVerts_length]; omega
        · obtain ⟨ch, hch, hbc⟩ := List.mem_flatMap.mp hmem
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hch
          exact ih _ _ (by rw [copyVerts_length]) b hbc
  have h1 := length_dedupLits_le b
  have h2 := hlen d f parBag hp b hb
  dsimp only [bagCard]
  omega

private theorem buildTHBagTree_bag {h₀ m : Nat} (d : Nat)
    (f : Fin (ternSize d) → Fin (ternSize h₀)) (parBag : List (Fin (ternSize h₀ * m))) :
    (buildTHBagTree h₀ m d f parBag).bag =
      parBag ++ copyVerts h₀ m (f ⟨0, ternSize_pos d⟩) := by
  cases d <;> rfl

/-- Running-intersection invariant for `buildTHBagTree`. -/
theorem buildTHBagTree_localRI {h₀ m : Nat} (hm : 0 < m) :
    ∀ (d : Nat) (f : Fin (ternSize d) → Fin (ternSize h₀)),
      Function.Injective f → ∀ (parBag : List (Fin (ternSize h₀ * m))),
      (∀ w ∈ parBag, ∀ j : Fin (ternSize d), f j ≠ vertFst hm w) →
      ∀ (w : Fin (ternSize h₀ * m)),
      (buildTHBagTree h₀ m d f parBag).LocalRI w
  | 0, _, _, _, _, _ => by
      dsimp only [buildTHBagTree]; rw [BagTree.localRI_node]
      refine ⟨fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h), fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | d + 1, f, hf, parBag, hdisj, w => by
      dsimp only [buildTHBagTree]; rw [BagTree.localRI_node]
      let rootV := f ⟨0, ternSize_pos (d + 1)⟩
      let curCopy := copyVerts h₀ m rootV
      have hch_inj : ∀ c : Fin 3, Function.Injective (fun j => f (ternSubEmbed d c j)) :=
        fun c _ _ h => ternSubEmbed_inj d c (hf h)
      have hch_disj : ∀ c : Fin 3, ∀ x ∈ curCopy, ∀ j : Fin (ternSize d),
          f (ternSubEmbed d c j) ≠ vertFst hm x := fun c x hx j heq => by
        rw [mem_copyVerts hm] at hx
        have h2 := congrArg Fin.val (hf (heq.trans hx)); dsimp only [ternSubEmbed] at h2; omega
      refine ⟨?_, ?_, ?_⟩
      · intro ch hch; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hch
        exact buildTHBagTree_localRI hm d _ (hch_inj c) curCopy (hch_disj c) w
      · intro ch hch hbag hhas; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hch
        rw [buildTHBagTree_hasVert_iff hm d] at hhas
        rw [List.mem_append, mem_copyVerts hm] at hbag; rw [buildTHBagTree_bag]
        rcases hbag with hpar | hcur
        · rcases hhas with hc | ⟨j, hj⟩
          · exact List.mem_append_left _ hc
          · exact False.elim (hdisj w hpar (ternSubEmbed d c j) hj)
        · exact List.mem_append_left _ ((mem_copyVerts hm).mpr hcur)
      · intro i₁ i₂ hi₁ hi₂ hne hv₁ hv₂
        rw [List.length_map, List.length_finRange] at hi₁ hi₂
        simp only [List.getElem_map, List.getElem_finRange] at hv₁ hv₂
        rw [buildTHBagTree_hasVert_iff hm d] at hv₁ hv₂
        rw [List.mem_append, mem_copyVerts hm]
        rcases hv₁ with h1 | ⟨j₁, hj₁⟩
        · right; exact (mem_copyVerts hm).mp h1
        · rcases hv₂ with h2 | ⟨j₂, hj₂⟩
          · right; exact (mem_copyVerts hm).mp h2
          · exfalso
            exact ternSubEmbed_disjoint (by intro e; exact hne (congrArg Fin.val e))
              j₁ j₂ (hf (hj₁.trans hj₂.symm))

private theorem tern_coversHyperedge_node {h₀ m : Nat}
    (e : Fin (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph.numE)
    (bag : List (Fin (ternSize h₀ * m)))
    (children : List (BagTree (ternSize h₀ * m))) :
    (BagTree.node bag children).coversHyperedge
        (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph e = true ↔
      (∀ v : Fin (ternSize h₀ * m),
        (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph.inc e v = true → v ∈ bag) ∨
        children.any (fun ch => ch.coversHyperedge
          (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph e) = true := by
  have hnd : (BagTree.node bag children).coversHyperedge
        (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph e =
      (((ternProd (completeTernary h₀) (pathGraph m)).toHypergraph.incVerts e).all
          (fun v => memBool v bag) ||
        children.any (fun ch => ch.coversHyperedge
          (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph e)) :=
    BagTree.coversHyperedge_node (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph e _ _
  rw [hnd, Bool.or_eq_true]
  refine or_congr_left ?_
  rw [List.all_eq_true]
  exact ⟨fun h v hv => memBool_list_iff.mp (h v (mem_canonSubset.mpr hv)),
    fun h v hv => memBool_list_iff.mpr (h v (mem_canonSubset.mp hv))⟩

/-- Edge-covering invariant for `buildTHBagTree`. -/
theorem buildTHBagTree_covers_copy_pair {h₀ m : Nat} (hm : 0 < m) :
    ∀ (d : Nat) (f : Fin (ternSize d) → Fin (ternSize h₀))
      (parBag : List (Fin (ternSize h₀ * m))) (j₁ j₂ : Fin (ternSize d))
      (e : Fin (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph.numE),
      (∀ v : Fin (ternSize h₀ * m),
        (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph.inc e v = true →
        vertFst hm v = f j₁ ∨ vertFst hm v = f j₂) →
      (j₁ = j₂ ∨ ternAdj d j₁ j₂ = true) →
      (buildTHBagTree h₀ m d f parBag).coversHyperedge
        (ternProd (completeTernary h₀) (pathGraph m)).toHypergraph e = true
  | 0, f, parBag, j₁, j₂, e, hinc, _ => by
      have hj1 : j₁ = ⟨0, ternSize_pos 0⟩ :=
        Fin.ext (by have : j₁.1 < 1 := j₁.isLt; change j₁.1 = 0; omega)
      have hj2 : j₂ = ⟨0, ternSize_pos 0⟩ :=
        Fin.ext (by have : j₂.1 < 1 := j₂.isLt; change j₂.1 = 0; omega)
      subst hj1; subst hj2; dsimp only [buildTHBagTree]
      rw [tern_coversHyperedge_node]; left; intro v hv
      rw [List.mem_append, mem_copyVerts hm]; exact Or.inr (by rcases hinc v hv with h | h <;> exact h)
  | d + 1, f, parBag, j₁, j₂, e, hinc, hadj => by
      dsimp only [buildTHBagTree]; rw [tern_coversHyperedge_node, List.any_eq_true]
      by_cases hj1_0 : j₁.1 = 0
      · have heq1 : j₁ = ⟨0, ternSize_pos (d + 1)⟩ := Fin.ext hj1_0
        subst heq1
        by_cases hj2_0 : j₂.1 = 0
        · have heq2 : j₂ = ⟨0, ternSize_pos (d + 1)⟩ := Fin.ext hj2_0
          subst heq2; left; intro v hv; rw [List.mem_append, mem_copyVerts hm]
          exact Or.inr (by rcases hinc v hv with h | h <;> exact h)
        · obtain ⟨c, hc⟩ := (ternAdj_root_iff d j₂).mp
            (hadj.elim (fun h => by exfalso; exact hj2_0 (by rw [← h])) id)
          subst hc; right; refine ⟨_, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩, ?_⟩
          cases d <;> exact (tern_coversHyperedge_node _ _ _).mpr (Or.inl fun v hv => by
            rw [List.mem_append, mem_copyVerts hm, mem_copyVerts hm]; exact hinc v hv)
      · by_cases hj2_0 : j₂.1 = 0
        · have heq2 : j₂ = ⟨0, ternSize_pos (d + 1)⟩ := Fin.ext hj2_0
          subst heq2
          obtain ⟨c, hc⟩ := (ternAdj_root_iff d j₁).mp
            (hadj.elim (fun h => by exfalso; exact hj1_0 (by rw [h])) (fun h => by rwa [ternAdj_symm]))
          subst hc; right; refine ⟨_, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩, ?_⟩
          cases d <;> exact (tern_coversHyperedge_node _ _ _).mpr (Or.inl fun v hv => by
            rw [List.mem_append, mem_copyVerts hm, mem_copyVerts hm]
            rcases hinc v hv with h | h; exacts [Or.inr h, Or.inl h])
        · obtain ⟨c₁, k₁, rfl⟩ := ternSubEmbed_cover hj1_0
          obtain ⟨c₂, k₂, rfl⟩ := ternSubEmbed_cover hj2_0
          have hcc : c₁ = c₂ := by
            rcases hadj with heq | ha
            · by_contra hne; exact ternSubEmbed_disjoint hne k₁ k₂ heq
            · by_contra hne; rw [ternAdj_subEmbed_ne hne] at ha; cases ha
          subst hcc
          have hadj' : k₁ = k₂ ∨ ternAdj d k₁ k₂ = true := hadj.elim
            (fun heq => Or.inl (ternSubEmbed_inj d c₁ heq))
            (fun ha => Or.inr (by rwa [ternAdj_subEmbed] at ha))
          right; refine ⟨_, List.mem_map.mpr ⟨c₁, List.mem_finRange c₁, rfl⟩, ?_⟩
          exact buildTHBagTree_covers_copy_pair hm d
            (fun j => f (ternSubEmbed d c₁ j)) _ k₁ k₂ e hinc hadj'

/-- Explicit tree decomposition of `razgonGraph k h` with width at most `4 * (k / 4) - 1`. -/
theorem razgonGraph_hasTreeWidth {k h : Nat} (hk : 4 ≤ k) :
    HasTreeWidth (razgonGraph k h).toHypergraph (4 * (k / 4) - 1) := by
  let p := k / 4
  have hp : 1 ≤ p := by omega
  let m := 2 * p
  have hm : 0 < m := by omega
  let G := razgonGraph k h
  let td : TreeDecomp G.toHypergraph := {
    root := buildTHBagTree h m h id []
    vert_covered := fun v => (buildTHBagTree_hasVert_iff hm h id [] v).mpr (Or.inr ⟨vertFst hm v, rfl⟩)
    edge_covered := fun e => by
      have hm_e := (SGraph.mem_edgePairs_iff (G := G)).mp (List.getElem_mem e.isLt)
      let p0 := G.edgePairs[e.1]'e.isLt
      have hadj0 : (ternProd (completeTernary h) (pathGraph m)).adj p0.1 p0.2 = true := hm_e.2
      rw [← packVert_vertFst_vertSnd hm p0.1, ← packVert_vertFst_vertSnd hm p0.2,
        ternProd_adj_pack hm, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq] at hadj0
      have hinc : ∀ v : Fin (ternSize h * m),
          (ternProd (completeTernary h) (pathGraph m)).toHypergraph.inc e v = true →
          vertFst hm v = vertFst hm p0.1 ∨ vertFst hm v = vertFst hm p0.2 := fun v hv => by
        rw [SGraph.toHypergraph_inc_iff] at hv
        change p0.1 = v ∨ p0.2 = v at hv
        rcases hv with rfl | rfl <;> simp
      have hadj_fst : vertFst hm p0.1 = vertFst hm p0.2 ∨
          ternAdj h (vertFst hm p0.1) (vertFst hm p0.2) = true :=
        hadj0.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.2)
      exact buildTHBagTree_covers_copy_pair hm h id [] (vertFst hm p0.1) (vertFst hm p0.2) e hinc hadj_fst
    running_intersection := fun v =>
      buildTHBagTree_localRI hm h id Function.injective_id [] (fun _ h => by cases h) v
  }
  refine ⟨td, ?_⟩
  have hmax : td.root.maxBagCard ≤ 2 * m := buildTHBagTree_maxBagCard_le h m h id [] (by simp)
  dsimp only [TreeDecomp.width]
  have hm2 : 2 * m = 4 * (k / 4) := by dsimp [m, p]; omega
  omega

/-- Corollary: `razgonGraph k h` has treewidth `≤ k - 1` (hence `HasTreeWidth ≤ k` and
`HasBranchWidth ≤ k`). -/
theorem razgonGraph_treeWidth_le {k h : Nat} (hk : 4 ≤ k) :
    HasTreeWidth (razgonGraph k h).toHypergraph (k - 1) ∧
    treeWidth (razgonGraph k h).toHypergraph ≤ k - 1 ∧
    HasBranchWidth (razgonGraph k h).toHypergraph k := by
  obtain ⟨td, htd⟩ := razgonGraph_hasTreeWidth hk (h := h)
  have h4p : 4 * (k / 4) - 1 ≤ k - 1 := by omega
  have htw : HasTreeWidth (razgonGraph k h).toHypergraph (k - 1) := ⟨td, Nat.le_trans htd h4p⟩
  have hbw := bw_le_tw_plus_one htw
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hbw
  exact ⟨htw, treeWidth_le_of_hasTreeWidth htw, hbw⟩

/-! ## Section 4: `tr` Function, `Lemmas 1–7`, `Theorem 1`, & `Theorem 2` -/

/-- Bounded search helper for `tr x`: largest `h ≤ fuel` with `ternSize h ≤ x`. -/
def trAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if ternSize (fuel + 1) ≤ x then fuel + 1 else trAux fuel x

/-- `tr x` is the largest height `h` such that `ternSize h ≤ x` (`0` for `x = 0`). -/
def tr (x : Nat) : Nat :=
  trAux x x

private theorem trAux_spec (fuel x : Nat) (hx : 1 ≤ x) :
    ternSize (trAux fuel x) ≤ x ∧
    (∀ h ≤ fuel, ternSize h ≤ x → h ≤ trAux fuel x) := by
  induction fuel with
  | zero => exact ⟨hx, fun h hh _ => by omega⟩
  | succ fuel ih =>
      dsimp only [trAux]
      split_ifs with hle
      · exact ⟨hle, fun h hh _ => hh⟩
      · refine ⟨ih.1, fun h hh hts => ?_⟩
        rcases Nat.eq_or_lt_of_le hh with rfl | hlt
        · exact False.elim (hle hts)
        · exact ih.2 h (Nat.lt_succ_iff.mp hlt) hts

/-- Upper bound `ternSize h ≥ h + 1`. -/
theorem ternSize_ge_succ (h : Nat) : h + 1 ≤ ternSize h := by
  induction h with
  | zero => exact Nat.le_refl 1
  | succ h ih => dsimp only [ternSize]; omega

/-- For `x ≥ 1`, `ternSize (tr x) ≤ x` and `x < ternSize (tr x + 1)`. -/
theorem tr_spec {x : Nat} (hx : 1 ≤ x) :
    ternSize (tr x) ≤ x ∧ x < ternSize (tr x + 1) := by
  have hs := trAux_spec x x hx
  refine ⟨hs.1, ?_⟩
  by_contra hle
  have hts : ternSize (tr x + 1) ≤ x := by omega
  have hbd : tr x + 1 ≤ x := Nat.le_trans (Nat.le_of_lt (ternSize_ge_succ (tr x + 1))) hts
  have hgt := hs.2 (tr x + 1) hbd hts
  change tr x + 1 ≤ tr x at hgt
  omega

/-- Unique characterization of `tr x`: `h = tr x` iff `ternSize h ≤ x < ternSize (h + 1)`. -/
theorem tr_eq_iff {x h : Nat} (hx : 1 ≤ x) :
    tr x = h ↔ ternSize h ≤ x ∧ x < ternSize (h + 1) := by
  constructor
  · rintro rfl; exact tr_spec hx
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := tr_spec hx
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hm := ternSize_mono (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one] at hm
      omega
    · have hm := ternSize_mono (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_eq_add_one] at hm
      omega

/-- Exact value `tr (ternSize h) = h`. -/
@[simp] theorem tr_ternSize (h : Nat) : tr (ternSize h) = h :=
  (tr_eq_iff (ternSize_pos h)).mpr ⟨Nat.le_refl _, by dsimp [ternSize]; omega⟩

/-- Monotonicity of `tr`. -/
theorem tr_mono {x y : Nat} (hx : 1 ≤ x) (hxy : x ≤ y) : tr x ≤ tr y := by
  obtain ⟨h1, _⟩ := tr_spec hx
  obtain ⟨_, h2⟩ := tr_spec (Nat.le_trans hx hxy)
  by_contra hgt
  have hm := ternSize_mono (by omega : tr y + 1 ≤ tr x)
  omega

/-- Paper bound `x ≤ 3 * ternSize (tr x)` for `x ≥ 1`. -/
theorem le_three_mul_ternSize_tr {x : Nat} (hx : 1 ≤ x) :
    x ≤ 3 * ternSize (tr x) := by
  have h2 := (tr_spec hx).2
  dsimp only [ternSize] at h2
  omega

/-- Logarithmic sandwich `Nat.log 3 x - 1 ≤ tr x ≤ Nat.log 3 x` for `x ≥ 1` (`[R4]`). -/
theorem tr_sandwich_nat_log3 {x : Nat} (hx : 1 ≤ x) :
    Nat.log 3 x - 1 ≤ tr x ∧ tr x ≤ Nat.log 3 x := by
  obtain ⟨h1, h2⟩ := tr_spec hx
  have hs1 := (ternSize_sandwich (tr x)).1
  have hs2 := (ternSize_sandwich (tr x + 1)).2
  have hpow1 : 3 ^ tr x ≤ x := Nat.le_trans hs1 h1
  have hpow2 : x < 3 ^ (tr x + 2) := Nat.lt_trans h2 hs2
  have hlog1 : tr x ≤ Nat.log 3 x := Nat.le_log_of_pow_le (by decide) hpow1
  have hlog2 : Nat.log 3 x < tr x + 2 := Nat.log_lt_of_lt_pow (by omega) hpow2
  exact ⟨by omega, hlog1⟩

/-- Relation between base-2 and base-3 integer logarithms: `Nat.log 2 x ≤ 2 * Nat.log 3 x + 1`. -/
theorem nat_log2_le_two_mul_log3_add_one {x : Nat} (hx : 1 ≤ x) :
    Nat.log 2 x ≤ 2 * Nat.log 3 x + 1 := by
  have h3 : x < 3 ^ (Nat.log 3 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have h34 : 3 ^ (Nat.log 3 x + 1) ≤ 4 ^ (Nat.log 3 x + 1) :=
    Nat.pow_le_pow_left (by decide) _
  have h42 : 4 ^ (Nat.log 3 x + 1) = 2 ^ (2 * (Nat.log 3 x + 1)) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  have hlt : x < 2 ^ (2 * (Nat.log 3 x + 1)) := Nat.lt_of_lt_of_le h3 (h42 ▸ h34)
  have hlog := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

/-- Set of vertices in `T` whose copy of `H` intersects `V`. -/
def ocSet (T H : SGraph) (V : Finset (Fin (T.numV * H.numV))) : Finset (Fin T.numV) :=
  Finset.univ.filter fun u => ∃ i : Fin H.numV, packVert T.numV H.numV u i ∈ V

/-- Membership in `ocSet`. -/
@[simp] theorem mem_ocSet {T H : SGraph} {V : Finset (Fin (T.numV * H.numV))}
    {u : Fin T.numV} :
    u ∈ ocSet T H V ↔ ∃ i : Fin H.numV, packVert T.numV H.numV u i ∈ V := by
  simp [ocSet]

/-- Subset of `V(T(H))` lying over tree subset `S ⊆ V(T)`. -/
def prodFinset (T H : SGraph) (S : Finset (Fin T.numV)) :
    Finset (Fin (T.numV * H.numV)) :=
  Finset.univ.filter fun w => ∃ u ∈ S, ∃ i : Fin H.numV, w = packVert T.numV H.numV u i

/-- Membership in `prodFinset`. -/
@[simp] theorem mem_prodFinset {T H : SGraph} {S : Finset (Fin T.numV)}
    {w : Fin (T.numV * H.numV)} :
    w ∈ prodFinset T H S ↔ ∃ u ∈ S, ∃ i : Fin H.numV, w = packVert T.numV H.numV u i := by
  simp [prodFinset]

/-- Cardinality of `prodFinset T H S` is `S.card * H.numV`. -/
theorem prodFinset_card {T H : SGraph} (hH : 0 < H.numV) (S : Finset (Fin T.numV)) :
    (prodFinset T H S).card = S.card * H.numV := by
  let f : Fin T.numV × Fin H.numV → Fin (T.numV * H.numV) :=
    fun p => packVert T.numV H.numV p.1 p.2
  have hinj : Function.Injective f := fun p₁ p₂ h => by
    obtain ⟨h1, h2⟩ := packVert_inj hH h
    exact Prod.ext h1 h2
  have heq : prodFinset T H S = (S ×ˢ Finset.univ).image f := by
    ext w
    simp only [prodFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true, Finset.mem_image, Finset.mem_product, Prod.exists, f]
    exact ⟨fun ⟨u, hu, i, h⟩ => ⟨u, i, hu, h.symm⟩, fun ⟨u, i, hu, h⟩ => ⟨u, hu, i, h.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
    Fintype.card_fin]

private noncomputable def pickWalkStepEdge {T : SGraph} {S : Finset (Fin T.numV)}
    {u v : Fin T.numV} (w : T.WalkIn S u v) {α : Type} (role : Fin T.numV → α)
    (hdiff : role u ≠ role v) : Fin T.numV × Fin T.numV :=
  let hex := SGraph.WalkIn.exists_edge_diff role w hdiff
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

private theorem pickWalkStepEdge_spec {T : SGraph} {S : Finset (Fin T.numV)}
    {u v : Fin T.numV} (w : T.WalkIn S u v) {α : Type} (role : Fin T.numV → α)
    (hdiff : role u ≠ role v) :
    let ab := pickWalkStepEdge w role hdiff
    ab.1 ∈ S ∧ ab.2 ∈ S ∧ T.adj ab.1 ab.2 = true ∧ role ab.1 ≠ role ab.2 := by
  dsimp only [pickWalkStepEdge]
  exact Classical.choose_spec (Classical.choose_spec (SGraph.WalkIn.exists_edge_diff role w hdiff))

private theorem pmw_map_canonEdge_nodup_of_proj {α : Type} [DecidableEq α] {n : Nat}
    (proj : Fin n → α) (W : Finset α) (edgeOf : α → Fin n × Fin n)
    (helem : ∀ a ∈ W, (edgeOf a).1 ≠ (edgeOf a).2 ∧
      proj (edgeOf a).1 = a ∧ proj (edgeOf a).2 = a) :
    ((W.toList.map edgeOf).flatMap fun e => [e.1, e.2]).Nodup := by
  have haux : ∀ (xs : List α), xs.Nodup → (∀ a ∈ xs, a ∈ W) →
      ((xs.map edgeOf).flatMap fun e => [e.1, e.2]).Nodup := by
    intro xs hnd hsub
    induction xs with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
        obtain ⟨ha_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
        have hm := helem a (hsub a List.mem_cons_self)
        simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
          List.nodup_cons]
        have hmem_proj : ∀ z, z ∈ ((xs.map edgeOf).flatMap fun e => [e.1, e.2]) →
            proj z ∈ xs := by
          intro z hz
          obtain ⟨e', he', hee'⟩ := List.mem_flatMap.mp hz
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he'
          have hm' := helem b (hsub b (List.mem_cons_of_mem _ hb))
          rcases (by simpa using hee' : z = (edgeOf b).1 ∨ z = (edgeOf b).2) with rfl | rfl
          · simpa [hm'.2.1] using hb
          · simpa [hm'.2.2] using hb
        refine ⟨fun h => ?_, fun h => ?_, ih hxs_nd fun b hb => hsub b (List.mem_cons_of_mem _ hb)⟩
        · rcases List.mem_cons.mp h with h' | h'
          · exact hm.1 h'
          · have hp := hmem_proj _ h'
            rw [hm.2.1] at hp
            exact ha_nin hp
        · have hp := hmem_proj _ h
          rw [hm.2.2] at hp
          exact ha_nin hp
  exact haux W.toList W.nodup_toList fun _ h => Finset.mem_toList.mp h

/-- **Lemma 1 (`lemma1_tree_prod_matching`):** If two vertices `u, v ∈ S` (connected in `T`)
differ in role on a subset `I ⊆ V(H)`, then `T(H)` has a matching of size `I.card` inside
`prodFinset T H S` whose edges all have endpoints of distinct roles. -/
theorem lemma1_tree_prod_matching {T H : SGraph} (hH : 0 < H.numV)
    (S : Finset (Fin T.numV)) (hconn : T.IsConnectedOn S)
    (u v : Fin T.numV) (hu : u ∈ S) (hv : v ∈ S)
    (V₁ V₂ : Finset (Fin (T.numV * H.numV))) (I : Finset (Fin H.numV))
    (hdiff : ∀ i ∈ I, roleOf V₁ V₂ (packVert T.numV H.numV u i) ≠
        roleOf V₁ V₂ (packVert T.numV H.numV v i)) :
    ∃ M : List (Fin (T.numV * H.numV) × Fin (T.numV * H.numV)),
      IsDiffRoleMatching (ternProd T H) V₁ V₂ M ∧
      M.length = I.card ∧
      ∀ e ∈ M, e.1 ∈ prodFinset T H S ∧ e.2 ∈ prodFinset T H S := by
  classical
  let role := roleOf V₁ V₂
  let edges : Fin H.numV → Fin (T.numV * H.numV) × Fin (T.numV * H.numV) := fun i =>
    if hi : i ∈ I then
      let ab := pickWalkStepEdge (Classical.choice (hconn.2 u hu v hv))
        (fun a => role (packVert T.numV H.numV a i)) (hdiff i hi)
      canonEdge (packVert T.numV H.numV ab.1 i) (packVert T.numV H.numV ab.2 i)
    else (⟨0, Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt) hH⟩,
          ⟨0, Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt) hH⟩)
  let M := I.toList.map edges
  have hM_elem : ∀ i ∈ I,
      let e := edges i
      e.1.1 < e.2.1 ∧ (ternProd T H).adj e.1 e.2 = true ∧
      role e.1 ≠ role e.2 ∧
      e.1 ∈ prodFinset T H S ∧ e.2 ∈ prodFinset T H S ∧
      vertSnd hH e.1 = i ∧ vertSnd hH e.2 = i := by
    intro i hi
    simp only [edges, hi, ↓reduceDIte]
    have hab := pickWalkStepEdge_spec (Classical.choice (hconn.2 u hu v hv))
      (fun a => role (packVert T.numV H.numV a i)) (hdiff i hi)
    obtain ⟨haS, hbS, hadj, hneq⟩ := hab
    set ab := pickWalkStepEdge (Classical.choice (hconn.2 u hu v hv))
      (fun a => role (packVert T.numV H.numV a i)) (hdiff i hi)
    have hpa_ne : packVert T.numV H.numV ab.1 i ≠ packVert T.numV H.numV ab.2 i :=
      fun h => hneq (by rw [h])
    have hadj_prod : (ternProd T H).adj (packVert T.numV H.numV ab.1 i)
        (packVert T.numV H.numV ab.2 i) = true := by
      rw [ternProd_adj_pack hH]; simp [hadj]
    refine ⟨canonEdge_lt hpa_ne, canonEdge_adj hadj_prod, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [canonEdge]; split_ifs <;> [exact hneq; exact hneq.symm]
    · dsimp only [canonEdge]; split_ifs <;>
        exact mem_prodFinset.mpr (by first | exact ⟨ab.1, haS, i, rfl⟩ | exact ⟨ab.2, hbS, i, rfl⟩)
    · dsimp only [canonEdge]; split_ifs <;>
        exact mem_prodFinset.mpr (by first | exact ⟨ab.2, hbS, i, rfl⟩ | exact ⟨ab.1, haS, i, rfl⟩)
    · dsimp only [canonEdge]; split_ifs <;> exact vertSnd_packVert hH _ i
    · dsimp only [canonEdge]; split_ifs <;> exact vertSnd_packVert hH _ i
  refine ⟨M, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have hi' := Finset.mem_toList.mp hi
    exact ⟨(hM_elem i hi').1, (hM_elem i hi').2.1⟩
  · exact pmw_map_canonEdge_nodup_of_proj (vertSnd hH) I edges fun i hi => by
      have hm := hM_elem i hi
      exact ⟨fun h => Nat.lt_irrefl _ (h ▸ hm.1), hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact (hM_elem i (Finset.mem_toList.mp hi)).2.2.1
  · simp [M, Finset.length_toList]
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have hm := hM_elem i (Finset.mem_toList.mp hi)
    exact ⟨hm.2.2.2.1, hm.2.2.2.2.1⟩

private theorem lemma2_homog_aux {T H : SGraph} {p : Nat} (hp : 1 ≤ p) (hH : 2 * p ≤ H.numV)
    (S : Finset (Fin T.numV)) (hconn : T.IsConnectedOn S)
    (V₁ V₂ : Finset (Fin (T.numV * H.numV)))
    (V_a : Finset (Fin (T.numV * H.numV))) (r_a : Role3)
    (hrole_a : ∀ w, w ∈ V_a → roleOf V₁ V₂ w = r_a)
    (hrole_na : ∀ w, w ∉ V_a → roleOf V₁ V₂ w ≠ r_a)
    (u : Fin T.numV) (hu : u ∈ S)
    (hu_all : ∀ i : Fin H.numV, packVert T.numV H.numV u i ∈ V_a)
    (hnonhom : (S.filter fun w =>
      ∃ i₁ i₂ : Fin H.numV, roleOf V₁ V₂ (packVert T.numV H.numV w i₁) ≠
        roleOf V₁ V₂ (packVert T.numV H.numV w i₂)).card < p)
    (hsub_all : ∀ w ∈ S,
      (∀ i : Fin H.numV, packVert T.numV H.numV w i ∈ V_a) ∨
      (∃ i₁ i₂ : Fin H.numV, roleOf V₁ V₂ (packVert T.numV H.numV w i₁) ≠
        roleOf V₁ V₂ (packVert T.numV H.numV w i₂)) ∨
      (∀ i : Fin H.numV, roleOf V₁ V₂ (packVert T.numV H.numV w i) ≠ r_a))
    (hbal : p ^ 2 ≤ S.card * H.numV - V_a.card) :
    ∃ M : List (Fin (T.numV * H.numV) × Fin (T.numV * H.numV)),
      IsDiffRoleMatching (ternProd T H) V₁ V₂ M ∧ p ≤ M.length ∧
      ∀ e ∈ M, e.1 ∈ prodFinset T H S ∧ e.2 ∈ prodFinset T H S := by
  classical
  have hHpos : 0 < H.numV := by omega
  by_cases hother : ∃ v ∈ S, ∀ i : Fin H.numV, roleOf V₁ V₂ (packVert T.numV H.numV v i) ≠ r_a
  · obtain ⟨v, hvS, hvdiff⟩ := hother
    have huniv : p ≤ (Finset.univ : Finset (Fin H.numV)).card := by simp; omega
    obtain ⟨I, _, hI_card⟩ := Finset.exists_subset_card_eq huniv
    obtain ⟨M, hM, hlen, hprod⟩ := lemma1_tree_prod_matching hHpos S hconn u v hu hvS V₁ V₂ I
      fun i _ => by rw [hrole_a _ (hu_all i)]; exact (hvdiff i).symm
    exact ⟨M, hM, by omega, hprod⟩
  · push Not at hother
    let W := S.filter fun w =>
      ∃ i₁ i₂ : Fin H.numV, roleOf V₁ V₂ (packVert T.numV H.numV w i₁) ≠
        roleOf V₁ V₂ (packVert T.numV H.numV w i₂)
    have hnot_in_Va : ((prodFinset T H S) \ V_a).card ≤
        ∑ w ∈ W, (Finset.univ.filter fun i : Fin H.numV =>
          packVert T.numV H.numV w i ∉ V_a).card := by
      have hsub : (prodFinset T H S) \ V_a ⊆
          W.biUnion fun w =>
            (Finset.univ.filter fun i : Fin H.numV =>
              packVert T.numV H.numV w i ∉ V_a).image (packVert T.numV H.numV w) := by
        intro x hx
        rw [Finset.mem_sdiff, mem_prodFinset] at hx
        obtain ⟨⟨w, hwS, i, rfl⟩, hx_nVa⟩ := hx
        rw [Finset.mem_biUnion]
        have hwW : w ∈ W := by
          rw [Finset.mem_filter]
          refine ⟨hwS, ?_⟩
          rcases hsub_all w hwS with ha | hb | hc
          · exact False.elim (hx_nVa (ha i))
          · exact hb
          · obtain ⟨iw, hiw⟩ := hother w hwS
            refine ⟨i, iw, fun heq => ?_⟩
            exact hrole_na _ hx_nVa (heq.trans hiw)
        refine ⟨w, hwW, Finset.mem_image.mpr ⟨i, ?_, rfl⟩⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hx_nVa⟩
      refine Nat.le_trans (Finset.card_le_card hsub)
        (Nat.le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun w _ => Finset.card_image_le))
    have hcard_ge : p ^ 2 ≤ ((prodFinset T H S) \ V_a).card := by
      have h1 := Finset.card_sdiff_add_card_inter (prodFinset T H S) V_a
      have hi : (prodFinset T H S ∩ V_a).card ≤ V_a.card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [prodFinset_card hHpos S] at h1
      omega
    have hex_w : ∃ w ∈ W, p ≤ (Finset.univ.filter fun i : Fin H.numV =>
        packVert T.numV H.numV w i ∉ V_a).card := by
      by_contra hall
      push Not at hall
      have hsum_le : ∑ w ∈ W, (Finset.univ.filter fun i : Fin H.numV =>
          packVert T.numV H.numV w i ∉ V_a).card ≤ W.card * (p - 1) := by
        have h1 : ∑ w ∈ W, (Finset.univ.filter fun i : Fin H.numV =>
            packVert T.numV H.numV w i ∉ V_a).card ≤ ∑ _w ∈ W, (p - 1) :=
          Finset.sum_le_sum fun w hw => Nat.le_pred_of_lt (hall w hw)
        rw [sum_const_nat_eq, Nat.mul_comm (p - 1) W.card] at h1
        exact h1
      have hW_le : W.card ≤ p - 1 := Nat.le_pred_of_lt hnonhom
      have hmul : W.card * (p - 1) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ hW_le
      have hsq : (p - 1) * (p - 1) < p ^ 2 := by
        rw [Nat.pow_two]; cases p with | zero => omega | succ q => simp; nlinarith
      omega
    obtain ⟨w, hwW, hwc⟩ := hex_w
    have hwS : w ∈ S := (Finset.mem_filter.mp hwW).1
    obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hwc
    obtain ⟨M, hM, hlen, hprod⟩ := lemma1_tree_prod_matching hHpos S hconn u w hu hwS V₁ V₂ I
      fun i hi => by
        have hi' := (Finset.mem_filter.mp (hI_sub hi)).2
        rw [hrole_a _ (hu_all i)]
        exact (hrole_na _ hi').symm
    exact ⟨M, hM, by omega, hprod⟩

private theorem pmw_fiber_matching {T H : SGraph} (hTpos : 0 < T.numV) (hHpos : 0 < H.numV)
    (hHconn : H.IsConnected) (S W : Finset (Fin T.numV)) (hW : W ⊆ S)
    (V₁ V₂ : Finset (Fin (T.numV * H.numV)))
    (hdiff : ∀ w ∈ W, ∃ i₁ i₂ : Fin H.numV,
      roleOf V₁ V₂ (packVert T.numV H.numV w i₁) ≠ roleOf V₁ V₂ (packVert T.numV H.numV w i₂)) :
    ∃ M : List (Fin (T.numV * H.numV) × Fin (T.numV * H.numV)),
      IsDiffRoleMatching (ternProd T H) V₁ V₂ M ∧ M.length = W.card ∧
      ∀ e ∈ M, e.1 ∈ prodFinset T H S ∧ e.2 ∈ prodFinset T H S := by
  classical
  let edgeOf : Fin T.numV → Fin (T.numV * H.numV) × Fin (T.numV * H.numV) := fun w =>
    if hw : w ∈ W then
      let hex := hdiff w hw
      let i₁ := Classical.choose hex
      let i₂ := Classical.choose (Classical.choose_spec hex)
      let hc := Classical.choice (hHconn.2 i₁ (Finset.mem_univ _) i₂ (Finset.mem_univ _))
      let ab := pickWalkStepEdge hc (fun i => roleOf V₁ V₂ (packVert T.numV H.numV w i))
        (Classical.choose_spec (Classical.choose_spec hex))
      canonEdge (packVert T.numV H.numV w ab.1) (packVert T.numV H.numV w ab.2)
    else (⟨0, Nat.mul_pos hTpos hHpos⟩, ⟨0, Nat.mul_pos hTpos hHpos⟩)
  let M := W.toList.map edgeOf
  have hm_elem : ∀ w ∈ W,
      let e := edgeOf w
      e.1.1 < e.2.1 ∧ (ternProd T H).adj e.1 e.2 = true ∧ roleOf V₁ V₂ e.1 ≠ roleOf V₁ V₂ e.2 ∧
      e.1 ∈ prodFinset T H S ∧ e.2 ∈ prodFinset T H S ∧
      vertFst hHpos e.1 = w ∧ vertFst hHpos e.2 = w := by
    intro w hw; simp only [edgeOf, hw, ↓reduceDIte]
    set hex := hdiff w hw; set i₁ := Classical.choose hex; set i₂ := Classical.choose (Classical.choose_spec hex)
    set hc := Classical.choice (hHconn.2 i₁ (Finset.mem_univ _) i₂ (Finset.mem_univ _))
    have hab := pickWalkStepEdge_spec hc (fun i => roleOf V₁ V₂ (packVert T.numV H.numV w i))
      (Classical.choose_spec (Classical.choose_spec hex))
    set ab := pickWalkStepEdge hc (fun i => roleOf V₁ V₂ (packVert T.numV H.numV w i))
      (Classical.choose_spec (Classical.choose_spec hex))
    have hne : packVert T.numV H.numV w ab.1 ≠ packVert T.numV H.numV w ab.2 :=
      fun h => hab.2.2.2 (by rw [h])
    have hadj_p : (ternProd T H).adj (packVert T.numV H.numV w ab.1)
        (packVert T.numV H.numV w ab.2) = true := by rw [ternProd_adj_pack hHpos]; simp [hab.2.2.1]
    have hwS := hW hw
    refine ⟨canonEdge_lt hne, canonEdge_adj hadj_p, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [canonEdge]; split_ifs <;> [exact hab.2.2.2; exact hab.2.2.2.symm]
    · dsimp only [canonEdge]; split_ifs <;>
        exact mem_prodFinset.mpr ⟨w, hwS, by first | exact ⟨ab.1, rfl⟩ | exact ⟨ab.2, rfl⟩⟩
    · dsimp only [canonEdge]; split_ifs <;>
        exact mem_prodFinset.mpr ⟨w, hwS, by first | exact ⟨ab.2, rfl⟩ | exact ⟨ab.1, rfl⟩⟩
    · dsimp only [canonEdge]; split_ifs <;> exact vertFst_packVert hHpos w _
    · dsimp only [canonEdge]; split_ifs <;> exact vertFst_packVert hHpos w _
  refine ⟨M, ⟨⟨fun e he => ?_, ?_⟩, fun e he => ?_⟩, by simp [M, Finset.length_toList], fun e he => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
    exact ⟨(hm_elem w (Finset.mem_toList.mp hw)).1, (hm_elem w (Finset.mem_toList.mp hw)).2.1⟩
  · exact pmw_map_canonEdge_nodup_of_proj (vertFst hHpos) W edgeOf fun w hw =>
      have hm := hm_elem w hw
      ⟨fun h => Nat.lt_irrefl _ (h ▸ hm.1), hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he; exact (hm_elem w (Finset.mem_toList.mp hw)).2.2.1
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
    have hm := hm_elem w (Finset.mem_toList.mp hw); exact ⟨hm.2.2.2.1, hm.2.2.2.2.1⟩

/-- **Lemma 2 (`lemma2_tree_prod_balanced_matching`):** On any connected `S ⊆ V(T)` with `|S| ≥ p`,
connected `H` with `|V(H)| ≥ 2p`, `V ⊆ S × V(H)` occupying all of `S`, and balanced bipartition
`(V₁, V₂)` of `V` leaving `≥ p^2` vertices in `S × V(H)` outside each `V_i`, `T(H)` has a
matching of size `≥ p` inside `S × V(H)` with endpoints of distinct roles. -/
theorem lemma2_tree_prod_balanced_matching {T H : SGraph} {p : Nat}
    (hp : 1 ≤ p)
    (S : Finset (Fin T.numV)) (hSconn : T.IsConnectedOn S) (hSp : p ≤ S.card)
    (hHconn : H.IsConnected) (hHcard : 2 * p ≤ H.numV)
    (V V₁ V₂ : Finset (Fin (T.numV * H.numV)))
    (_hVsub : V ⊆ prodFinset T H S) (hSoc : S ⊆ ocSet T H V)
    (hpartU : V₁ ∪ V₂ = V) (hpartD : Disjoint V₁ V₂)
    (hbal1 : p ^ 2 ≤ S.card * H.numV - V₁.card)
    (hbal2 : p ^ 2 ≤ S.card * H.numV - V₂.card) :
    ∃ M : List (Fin (T.numV * H.numV) × Fin (T.numV * H.numV)),
      IsDiffRoleMatching (ternProd T H) V₁ V₂ M ∧ p ≤ M.length ∧
      ∀ e ∈ M, e.1 ∈ prodFinset T H S ∧ e.2 ∈ prodFinset T H S := by
  classical
  have hHpos : 0 < H.numV := by omega
  have hTpos : 0 < T.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) hSconn.1.choose.isLt
  let nonHom := S.filter fun w =>
    ∃ i₁ i₂ : Fin H.numV, roleOf V₁ V₂ (packVert T.numV H.numV w i₁) ≠
      roleOf V₁ V₂ (packVert T.numV H.numV w i₂)
  by_cases hnh : p ≤ nonHom.card
  · obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hnh
    obtain ⟨M, hM, hlen, hprod⟩ := pmw_fiber_matching hTpos hHpos hHconn S W
      (fun w hw => (Finset.mem_filter.mp (hW_sub hw)).1) V₁ V₂
      (fun w hw => (Finset.mem_filter.mp (hW_sub hw)).2)
    exact ⟨M, hM, by omega, hprod⟩
  · have hnh_lt : nonHom.card < p := Nat.lt_of_not_ge hnh
    have hex_hom : (S \ nonHom).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_sdiff_add_card_inter S nonHom
      have hi : (S ∩ nonHom).card ≤ nonHom.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨u, hu_diff⟩ := hex_hom
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hu_diff
    have huS : u ∈ S := hu_diff.1
    have hu_hom : ∀ i₁ i₂ : Fin H.numV,
        roleOf V₁ V₂ (packVert T.numV H.numV u i₁) =
        roleOf V₁ V₂ (packVert T.numV H.numV u i₂) := by
      by_contra h; push Not at h; exact hu_diff.2 huS h
    obtain ⟨i₀, hi₀⟩ := mem_ocSet.mp (hSoc huS)
    have hV_mem : packVert T.numV H.numV u i₀ ∈ V₁ ∪ V₂ := hpartU ▸ hi₀
    have hrole_out_contra : ∀ {z : Fin (T.numV * H.numV)},
        roleOf V₁ V₂ z = .inV1 → z ∈ V₁ := fun {z} h => by
      by_contra h1
      by_cases h2 : z ∈ V₂ <;> [rw [roleOf_inV2 hpartD h2] at h; rw [roleOf_outV h1 h2] at h] <;> cases h
    have hrole_out_contra2 : ∀ {z : Fin (T.numV * H.numV)},
        roleOf V₁ V₂ z = .inV2 → z ∈ V₂ := fun {z} h => by
      by_contra h2
      by_cases h1 : z ∈ V₁ <;> [rw [roleOf_inV1 h1] at h; rw [roleOf_outV h1 h2] at h] <;> cases h
    have hhom_cases : ∀ w ∈ S,
        (∀ i : Fin H.numV, packVert T.numV H.numV w i ∈ V₁) ∨
        (∃ i₁ i₂ : Fin H.numV, roleOf V₁ V₂ (packVert T.numV H.numV w i₁) ≠
          roleOf V₁ V₂ (packVert T.numV H.numV w i₂)) ∨
        (∀ i : Fin H.numV, packVert T.numV H.numV w i ∈ V₂) := by
      intro w hwS
      by_cases hnhw : ∃ i₁ i₂ : Fin H.numV,
          roleOf V₁ V₂ (packVert T.numV H.numV w i₁) ≠
          roleOf V₁ V₂ (packVert T.numV H.numV w i₂)
      · exact Or.inr (Or.inl hnhw)
      · push Not at hnhw
        obtain ⟨iw, hiw⟩ := mem_ocSet.mp (hSoc hwS)
        rcases Finset.mem_union.mp (hpartU ▸ hiw) with h1 | h2
        · exact Or.inl fun i => hrole_out_contra ((hnhw i iw).trans (roleOf_inV1 h1))
        · exact Or.inr (Or.inr fun i => hrole_out_contra2 ((hnhw i iw).trans (roleOf_inV2 hpartD h2)))
    rcases Finset.mem_union.mp hV_mem with hu1 | hu2
    · refine lemma2_homog_aux hp hHcard S hSconn V₁ V₂ V₁ .inV1 (fun _ => roleOf_inV1)
        (fun w hw h => hw (hrole_out_contra h))
        u huS (fun i => hrole_out_contra ((hu_hom i i₀).trans (roleOf_inV1 hu1))) hnh_lt
        (fun w hwS => by
          rcases hhom_cases w hwS with ha | hb | hc
          · exact Or.inl ha
          · exact Or.inr (Or.inl hb)
          · exact Or.inr (Or.inr fun i => by rw [roleOf_inV2 hpartD (hc i)]; intro h; cases h)) hbal1
    · refine lemma2_homog_aux hp hHcard S hSconn V₁ V₂ V₂ .inV2 (fun _ => roleOf_inV2 hpartD)
        (fun w hw h => hw (hrole_out_contra2 h))
        u huS (fun i => hrole_out_contra2 ((hu_hom i i₀).trans (roleOf_inV2 hpartD hu2))) hnh_lt
        (fun w hwS => by
          rcases hhom_cases w hwS with ha | hb | hc
          · exact Or.inr (Or.inr fun i => by rw [roleOf_inV1 (ha i)]; intro h; cases h)
          · exact Or.inr (Or.inl hb)
          · exact Or.inl hc) hbal2

/-- **Lemma 7 (`lemma7_tree_prod_incomplete_matching`):** On any connected `S ⊆ V(T)` with
`|(ocSet T H V) ∩ S| ≥ p` and `(S \ ocSet T H V).Nonempty` (`H` connected with `H.numV ≥ p`),
`T(H)` has a matching of size `≥ p` inside `S × V(H)` between `V` and `Vᶜ`. -/
theorem lemma7_tree_prod_incomplete_matching {T H : SGraph} {p : Nat}
    (hp : 1 ≤ p) (S : Finset (Fin T.numV)) (hSconn : T.IsConnectedOn S)
    (hHconn : H.IsConnected) (hHcard : p ≤ H.numV)
    (V : Finset (Fin (T.numV * H.numV)))
    (hoc_ge : p ≤ (ocSet T H V ∩ S).card)
    (hnon_oc : (S \ ocSet T H V).Nonempty) :
    ∃ M : List (Fin (T.numV * H.numV) × Fin (T.numV * H.numV)),
      IsDiffRoleMatching (ternProd T H) V ∅ M ∧ p ≤ M.length ∧
      ∀ e ∈ M, e.1 ∈ prodFinset T H S ∧ e.2 ∈ prodFinset T H S := by
  classical
  have hHpos : 0 < H.numV := by omega
  have hTpos : 0 < T.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) hSconn.1.choose.isLt
  let ocS := ocSet T H V ∩ S
  by_cases hcomp : ∃ u ∈ ocS, ∀ i : Fin H.numV, packVert T.numV H.numV u i ∈ V
  · obtain ⟨u, hu_oc, hu_all⟩ := hcomp
    obtain ⟨v, hv_diff⟩ := hnon_oc; rw [Finset.mem_sdiff] at hv_diff
    obtain ⟨I, _, hI_card⟩ := Finset.exists_subset_card_eq
      (by simp; omega : p ≤ (Finset.univ : Finset (Fin H.numV)).card)
    obtain ⟨M, hM, hlen, hprod⟩ := lemma1_tree_prod_matching hHpos S hSconn u v
      (Finset.mem_inter.mp hu_oc).2 hv_diff.1 V ∅ I fun i _ => by
      have hv_out : packVert T.numV H.numV v i ∉ V := fun h => hv_diff.2 (mem_ocSet.mpr ⟨i, h⟩)
      rw [roleOf_inV1 (hu_all i), roleOf_outV hv_out (Finset.notMem_empty _)]; intro h; cases h
    exact ⟨M, hM, by omega, hprod⟩
  · push Not at hcomp
    obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hoc_ge
    obtain ⟨M, hM, hlen, hprod⟩ := pmw_fiber_matching hTpos hHpos hHconn S W
      (fun u hu => (Finset.mem_inter.mp (hW_sub hu)).2) V ∅ fun u hu => by
        obtain ⟨i₁, hi₁⟩ := mem_ocSet.mp (Finset.mem_inter.mp (hW_sub hu)).1
        obtain ⟨i₂, hi₂⟩ := hcomp u (hW_sub hu)
        exact ⟨i₁, i₂, by rw [roleOf_inV1 hi₁, roleOf_outV hi₂ (Finset.notMem_empty _)]; intro h; cases h⟩
    exact ⟨M, hM, by omega, hprod⟩

/-- Lift a vertex in `(completeTernary d)(H)` along a tree embedding `f`. -/
def liftVert {d h m : Nat} (f : Fin (ternSize d) → Fin (ternSize h)) (hm : 0 < m)
    (w : Fin (ternSize d * m)) : Fin (ternSize h * m) :=
  packVert (ternSize h) m (f (vertFst hm w)) (vertSnd hm w)

/-- `liftVert` is injective when `f` is injective. -/
theorem liftVert_inj {d h m : Nat} {f : Fin (ternSize d) → Fin (ternSize h)}
    (hf : Function.Injective f) (hm : 0 < m) : Function.Injective (liftVert f hm) := by
  intro w₁ w₂ heq
  obtain ⟨hfst, hsnd⟩ := packVert_inj hm heq
  rw [← packVert_vertFst_vertSnd hm w₁, ← packVert_vertFst_vertSnd hm w₂, hf hfst, hsnd]

/-- `liftVert` preserves adjacency in `ternProd (completeTernary _) H`. -/
theorem liftVert_adj {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h)) (hf : Function.Injective f)
    (hadj : ∀ u v : Fin (ternSize d), ternAdj h (f u) (f v) = ternAdj d u v)
    (w₁ w₂ : Fin (ternSize d * H.numV)) :
    (ternProd (completeTernary h) H).adj (liftVert f hH w₁) (liftVert f hH w₂) =
      (ternProd (completeTernary d) H).adj w₁ w₂ := by
  conv_rhs => rw [← packVert_vertFst_vertSnd hH w₁, ← packVert_vertFst_vertSnd hH w₂]
  dsimp only [liftVert, ternProd]
  simp only [hH, ↓reduceDIte, vertFst_packVert, vertSnd_packVert]
  have hdec : decide (f (vertFst hH w₁) = f (vertFst hH w₂)) =
      decide (vertFst hH w₁ = vertFst hH w₂) := by
    by_cases he : vertFst hH w₁ = vertFst hH w₂
    · simp [he]
    · have hne : f (vertFst hH w₁) ≠ f (vertFst hH w₂) := fun h => he (hf h)
      simp [he, hne]
  rw [hdec, hadj]

/-- Lift a matching along `liftVert f hH`. -/
private def liftMatching {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h))
    (M : List (Fin (ternSize d * H.numV) × Fin (ternSize d * H.numV))) :
    List (Fin (ternSize h * H.numV) × Fin (ternSize h * H.numV)) :=
  M.map fun e => canonEdge (liftVert f hH e.1) (liftVert f hH e.2)

private theorem liftMatching_spec {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h)) (hf : Function.Injective f)
    (hadj : ∀ u v : Fin (ternSize d), ternAdj h (f u) (f v) = ternAdj d u v)
    (M : List (Fin (ternSize d * H.numV) × Fin (ternSize d * H.numV)))
    (hM : IsMatching (ternProd (completeTernary d) H) M) :
    IsMatching (ternProd (completeTernary h) H) (liftMatching hH f M) ∧
    (liftMatching hH f M).length = M.length := by
  have hlinj := liftVert_inj (m := H.numV) hf hH
  refine ⟨⟨?_, ?_⟩, List.length_map _⟩
  · intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp he
    obtain ⟨hlt, had⟩ := hM.1 (x, y) hxy
    have hne : liftVert f hH x ≠ liftVert f hH y := fun eq => by
      have := hlinj eq; rw [this] at hlt; exact Nat.lt_irrefl _ hlt
    have had' : (ternProd (completeTernary h) H).adj (liftVert f hH x) (liftVert f hH y) = true := by
      rw [liftVert_adj hH f hf hadj]; exact had
    exact ⟨canonEdge_lt hne, canonEdge_adj had'⟩
  · have haux : ∀ xs : List (Fin (ternSize d * H.numV) × Fin (ternSize d * H.numV)),
        (xs.flatMap fun e => [e.1, e.2]).Nodup →
        ((liftMatching hH f xs).flatMap fun e => [e.1, e.2]).Nodup := by
      intro xs hnd
      induction xs with
      | nil => exact List.nodup_nil
      | cons e xs ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
          obtain ⟨h1, h2, htail⟩ := hnd
          have hne_e : e.1 ≠ e.2 := fun eq => h1 (by simp [eq])
          rw [liftMatching, List.map_cons, List.flatMap_cons]
          simp only [List.cons_append, List.nil_append, List.nodup_cons]
          have hne_c : (canonEdge (liftVert f hH e.1) (liftVert f hH e.2)).1 ≠
              (canonEdge (liftVert f hH e.1) (liftVert f hH e.2)).2 := by
            intro eq
            have hlt := canonEdge_lt (fun q => hne_e (hlinj q))
            rw [eq] at hlt
            exact Nat.lt_irrefl _ hlt
          have hmem_back : ∀ z, z ∈ ((liftMatching hH f xs).flatMap fun p => [p.1, p.2]) →
              ∃ z₀ ∈ (xs.flatMap fun p => [p.1, p.2]), z = liftVert f hH z₀ := by
            intro z hz
            obtain ⟨p, hp, hzp⟩ := List.mem_flatMap.mp hz
            obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
            have hor : z = liftVert f hH p₀.1 ∨ z = liftVert f hH p₀.2 :=
              (canonEdge_ends _ _ z).mp hzp
            rcases hor with rfl | rfl
            · exact ⟨p₀.1, List.mem_flatMap.mpr ⟨p₀, hp₀, by simp⟩, rfl⟩
            · exact ⟨p₀.2, List.mem_flatMap.mpr ⟨p₀, hp₀, by simp⟩, rfl⟩
          refine ⟨fun hm => ?_, fun hm => ?_, ih htail⟩
          · rcases List.mem_cons.mp hm with hc | hm'
            · exact hne_c hc
            · obtain ⟨z₀, hz₀, heq⟩ := hmem_back _ hm'
              rcases (canonEdge_ends (liftVert f hH e.1) (liftVert f hH e.2) _).mp (Or.inl rfl)
                with eq | eq
              · rw [eq] at heq; exact h1 (List.mem_cons_of_mem _ ((hlinj heq).symm ▸ hz₀))
              · rw [eq] at heq; exact h2 ((hlinj heq).symm ▸ hz₀)
          · obtain ⟨z₀, hz₀, heq⟩ := hmem_back _ hm
            rcases (canonEdge_ends (liftVert f hH e.1) (liftVert f hH e.2) _).mp (Or.inr rfl)
              with eq | eq
            · rw [eq] at heq; exact h1 (List.mem_cons_of_mem _ ((hlinj heq).symm ▸ hz₀))
            · rw [eq] at heq; exact h2 ((hlinj heq).symm ▸ hz₀)
    exact haux M hM.2

private theorem liftMatching_role_of_subset {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h)) (_hf : Function.Injective f)
    (V V₁ V₂ : Finset (Fin (ternSize h * H.numV)))
    (V_sub V₁_sub V₂_sub : Finset (Fin (ternSize d * H.numV)))
    (hVsub : ∀ w : Fin (ternSize d * H.numV), w ∈ V_sub ↔ liftVert f hH w ∈ V)
    (hpartSub : V₁_sub ∪ V₂_sub = V_sub) (hdisjSub : Disjoint V₁_sub V₂_sub)
    (h1 : ∀ w ∈ V₁_sub, liftVert f hH w ∈ V₁)
    (h2 : ∀ w ∈ V₂_sub, liftVert f hH w ∈ V₂)
    (hdisjMain : Disjoint V₁ V₂) (hpartMain : V₁ ∪ V₂ = V)
    (M : List (Fin (ternSize d * H.numV) × Fin (ternSize d * H.numV)))
    (hdiff : ∀ e ∈ M, roleOf V₁_sub V₂_sub e.1 ≠ roleOf V₁_sub V₂_sub e.2) :
    ∀ e ∈ liftMatching hH f M, roleOf V₁ V₂ e.1 ≠ roleOf V₁ V₂ e.2 := by
  intro e he
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp he
  have hdx := hdiff (x, y) hxy
  have hlift_role : ∀ z, roleOf V₁_sub V₂_sub z ≠ .outV →
      roleOf V₁ V₂ (liftVert f hH z) = roleOf V₁_sub V₂_sub z := by
    intro z hne
    by_cases hz1 : z ∈ V₁_sub
    · rw [roleOf_inV1 hz1, roleOf_inV1 (h1 z hz1)]
    · by_cases hz2 : z ∈ V₂_sub
      · rw [roleOf_inV2 hdisjSub hz2, roleOf_inV2 hdisjMain (h2 z hz2)]
      · exfalso; exact hne (roleOf_outV hz1 hz2)
  have hlift_out : ∀ z, roleOf V₁_sub V₂_sub z = .outV →
      roleOf V₁ V₂ (liftVert f hH z) = .outV := by
    intro z hz
    have hzn : z ∉ V_sub := by
      intro hmem
      have hu := hpartSub ▸ hmem
      rcases Finset.mem_union.mp hu with h | h
      · rw [roleOf_inV1 h] at hz; cases hz
      · rw [roleOf_inV2 hdisjSub h] at hz; cases hz
    have hln : liftVert f hH z ∉ V := fun hv => hzn ((hVsub z).mpr hv)
    refine roleOf_outV (fun h => hln (hpartMain ▸ Finset.mem_union_left _ h))
      (fun h => hln (hpartMain ▸ Finset.mem_union_right _ h))
  have hpair : roleOf V₁ V₂ (liftVert f hH x) ≠ roleOf V₁ V₂ (liftVert f hH y) := by
    by_cases hx : roleOf V₁_sub V₂_sub x = .outV <;>
      by_cases hy : roleOf V₁_sub V₂_sub y = .outV
    · exfalso; exact hdx (hx.trans hy.symm)
    · rw [hlift_out x hx, hlift_role y hy]; exact fun e => hy e.symm
    · rw [hlift_role x hx, hlift_out y hy]; exact fun e => hx e
    · rw [hlift_role x hx, hlift_role y hy]; exact hdx
  dsimp only [canonEdge]; split_ifs <;> [exact hpair; exact hpair.symm]

private theorem mem_take_iff_idxOf {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (t : Nat) (x : α) : x ∈ xs.take t ↔ x ∈ xs ∧ xs.idxOf x < t := by
  induction xs generalizing t with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      cases t with
      | zero => simp
      | succ t =>
          simp only [List.take_succ_cons, List.mem_cons, List.idxOf_cons]
          by_cases hxy : x = y
          · subst hxy; simp
          · have hbeq : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
            simp only [hxy, false_or, hbeq, Bool.false_eq_true, ↓reduceIte,
              Nat.add_lt_add_iff_right]
            exact ih hys_nd t

private theorem mem_drop_iff_idxOf {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (t : Nat) (x : α) : x ∈ xs.drop t ↔ x ∈ xs ∧ t ≤ xs.idxOf x := by
  have hx : x ∈ xs → (x ∈ xs.drop t ↔ x ∉ xs.take t) := fun hmem => by
    constructor
    · intro hdrop htake
      have hnd2 := hnd; rw [← List.take_append_drop t xs, List.nodup_append] at hnd2
      exact hnd2.2.2 x htake x hdrop rfl
    · intro hntake
      have hmem2 := hmem; rw [← List.take_append_drop t xs, List.mem_append] at hmem2
      exact hmem2.resolve_left hntake
  constructor
  · intro hdrop
    have hmem := List.mem_of_mem_drop hdrop
    have hnt := (hx hmem).mp hdrop
    rw [mem_take_iff_idxOf hnd t x] at hnt
    exact ⟨hmem, Nat.le_of_not_lt fun h => hnt ⟨hmem, h⟩⟩
  · rintro ⟨hmem, hle⟩
    refine (hx hmem).mpr fun htake => ?_
    have hlt := ((mem_take_iff_idxOf hnd t x).mp htake).2
    omega

private theorem filter_idxOf_strictMono {α : Type} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) (p : α → Bool) :
    ∀ (i j : Nat) (hi : i < (xs.filter p).length) (hj : j < (xs.filter p).length),
      i < j → xs.idxOf ((xs.filter p).get ⟨i, hi⟩) < xs.idxOf ((xs.filter p).get ⟨j, hj⟩) := by
  induction xs with
  | nil => intro i j hi; simp at hi
  | cons y ys ih =>
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      intro i j hi hj hij
      let zs := ys.filter p
      cases hp : p y
      · have hfilt : (y :: ys).filter p = zs := by simp [zs, hp]
        have hi' : i < zs.length := by rwa [← hfilt]
        have hj' : j < zs.length := by rwa [← hfilt]
        have hg1 : ((y :: ys).filter p).get ⟨i, hi⟩ = zs[i]'hi' := by simp [hfilt, List.get_eq_getElem]
        have hg2 : ((y :: ys).filter p).get ⟨j, hj⟩ = zs[j]'hj' := by simp [hfilt, List.get_eq_getElem]
        rw [hg1, hg2]
        have hne1 : y ≠ zs[i]'hi' := fun e => hy_nin (e ▸ (List.mem_filter.mp (List.getElem_mem hi')).1)
        have hne2 : y ≠ zs[j]'hj' := fun e => hy_nin (e ▸ (List.mem_filter.mp (List.getElem_mem hj')).1)
        simp only [List.idxOf_cons, beq_false_of_ne hne1, beq_false_of_ne hne2,
          Bool.false_eq_true, ↓reduceIte]
        simpa [zs, List.get_eq_getElem] using Nat.succ_lt_succ (ih hys_nd i j hi' hj' hij)
      · have hfilt : (y :: ys).filter p = y :: zs := by simp [zs, hp]
        cases i with
        | zero =>
            cases j with
            | zero => omega
            | succ j' =>
                have hj' : j' < zs.length := by have hlt := hj; rw [hfilt, List.length_cons] at hlt; omega
                have hg1 : ((y :: ys).filter p).get ⟨0, hi⟩ = y := by simp [hfilt]
                have hg2 : ((y :: ys).filter p).get ⟨j' + 1, hj⟩ = zs[j']'hj' := by simp [hfilt, List.get_eq_getElem]
                rw [hg1, hg2]
                have hne2 : y ≠ zs[j']'hj' :=
                  fun e => hy_nin (e ▸ (List.mem_filter.mp (List.getElem_mem hj')).1)
                simp only [List.idxOf_cons, beq_self_eq_true, ↓reduceIte,
                  beq_false_of_ne hne2, Bool.false_eq_true]
                exact Nat.zero_lt_succ _
        | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
                have hi' : i' < zs.length := by have hlt := hi; rw [hfilt, List.length_cons] at hlt; omega
                have hj' : j' < zs.length := by have hlt := hj; rw [hfilt, List.length_cons] at hlt; omega
                have hg1 : ((y :: ys).filter p).get ⟨i' + 1, hi⟩ = zs[i']'hi' := by simp [hfilt, List.get_eq_getElem]
                have hg2 : ((y :: ys).filter p).get ⟨j' + 1, hj⟩ = zs[j']'hj' := by simp [hfilt, List.get_eq_getElem]
                rw [hg1, hg2]
                have hne1 : y ≠ zs[i']'hi' :=
                  fun e => hy_nin (e ▸ (List.mem_filter.mp (List.getElem_mem hi')).1)
                have hne2 : y ≠ zs[j']'hj' :=
                  fun e => hy_nin (e ▸ (List.mem_filter.mp (List.getElem_mem hj')).1)
                simp only [List.idxOf_cons, beq_false_of_ne hne1, beq_false_of_ne hne2,
                  Bool.false_eq_true, ↓reduceIte]
                simpa [zs, List.get_eq_getElem] using Nat.succ_lt_succ (ih hys_nd i' j' hi' hj' (by omega))

private theorem exists_median_fin3 (pos : Fin 3 → Nat) (hinj : Function.Injective pos) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ pos a < pos b ∧ pos b < pos c := by
  have h01 : pos 0 ≠ pos 1 := fun h => by cases hinj h
  have h02 : pos 0 ≠ pos 2 := fun h => by cases hinj h
  have h12 : pos 1 ≠ pos 2 := fun h => by cases hinj h
  by_cases c01 : pos 0 < pos 1 <;> by_cases c12 : pos 1 < pos 2 <;> by_cases c02 : pos 0 < pos 2
  · exact ⟨0, 1, 2, by decide, by decide, by decide, c01, c12⟩
  · omega
  · exact ⟨0, 2, 1, by decide, by decide, by decide, c02, by omega⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, c01⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, c02⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, c12, by omega⟩
  · omega
  · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

private theorem isPermList_take_drop_nodup {n : Nat} {V : Finset (Fin n)} {SV : List (Fin n)}
    (hSV : IsPermList V SV) (t : Nat) : (SV.take t).Nodup ∧ (SV.drop t).Nodup := by
  have hnd := hSV.1; rw [← List.take_append_drop t SV, List.nodup_append] at hnd
  exact ⟨hnd.1, hnd.2.1⟩

private noncomputable def pullSubVert {d h m : Nat} (hm : 0 < m)
    (f : Fin (ternSize d) → Fin (ternSize h)) (w : Fin (ternSize h * m)) :
    Fin (ternSize d * m) :=
  let u := vertFst hm w
  let i := vertSnd hm w
  if hex : ∃ j : Fin (ternSize d), f j = u then
    packVert (ternSize d) m (Classical.choose hex) i
  else ⟨0, Nat.mul_pos (ternSize_pos d) hm⟩

private theorem pullSubVert_liftVert {d h m : Nat} (hm : 0 < m)
    (f : Fin (ternSize d) → Fin (ternSize h)) (hf : Function.Injective f)
    (z : Fin (ternSize d * m)) :
    pullSubVert hm f (liftVert f hm z) = z := by
  classical
  dsimp only [pullSubVert, liftVert]
  rw [vertFst_packVert, vertSnd_packVert]
  have hex : ∃ j : Fin (ternSize d), f j = f (vertFst hm z) := ⟨vertFst hm z, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hj := hf (Classical.choose_spec hex)
  rw [hj, packVert_vertFst_vertSnd]

private theorem liftVert_pullSubVert {d h m : Nat} (hm : 0 < m)
    (f : Fin (ternSize d) → Fin (ternSize h))
    {w : Fin (ternSize h * m)} (hw : ∃ j : Fin (ternSize d), f j = vertFst hm w) :
    liftVert f hm (pullSubVert hm f w) = w := by
  classical
  dsimp only [pullSubVert]
  simp only [hw, ↓reduceDIte, liftVert, vertFst_packVert, vertSnd_packVert,
    Classical.choose_spec hw, packVert_vertFst_vertSnd]

private theorem map_pullSubVert_nodup {d h m : Nat} (hm : 0 < m)
    (f : Fin (ternSize d) → Fin (ternSize h))
    (xs : List (Fin (ternSize h * m))) (hnd : xs.Nodup)
    (hsub : ∀ w ∈ xs, ∃ j : Fin (ternSize d), f j = vertFst hm w) :
    (xs.map (pullSubVert hm f)).Nodup := by
  refine (List.nodup_map_iff_inj_on hnd).mpr fun a ha b hb heq => ?_
  have h1 := liftVert_pullSubVert hm f (hsub a ha)
  have h2 := liftVert_pullSubVert hm f (hsub b hb)
  rw [← h1, ← h2, heq]

private theorem isPermList_take_drop_split {n : Nat} {V : Finset (Fin n)} {SV : List (Fin n)}
    (hSV : IsPermList V SV) (t : Nat) :
    Disjoint (SV.take t).toFinset (SV.drop t).toFinset ∧
    (SV.take t).toFinset ∪ (SV.drop t).toFinset = V := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [List.mem_toFinset] at hx1 hx2
    have hnd := hSV.1
    rw [← List.take_append_drop t SV, List.nodup_append] at hnd
    exact hnd.2.2 x hx1 x hx2 rfl
  · ext x; simp only [Finset.mem_union, List.mem_toFinset, ← hSV.2 x]
    conv_rhs => rw [← List.take_append_drop t SV, List.mem_append]

private theorem mem_prodFinset_image_iff {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h)) (w : Fin (ternSize h * H.numV)) :
    w ∈ prodFinset (completeTernary h) H (Finset.univ.image f) ↔
      ∃ j : Fin (ternSize d), f j = vertFst hH w := by
  rw [mem_prodFinset]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, ⟨j, rfl⟩, i, rfl⟩; exact ⟨j, by rw [vertFst_packVert]⟩
  · rintro ⟨j, hj⟩; exact ⟨f j, ⟨j, rfl⟩, vertSnd hH w, by rw [hj, packVert_vertFst_vertSnd]⟩

private noncomputable def subPermRaw {d h : Nat} {H : SGraph}
    (f : Fin (ternSize d) → Fin (ternSize h))
    (SV : List (Fin (ternSize h * H.numV))) : List (Fin (ternSize h * H.numV)) :=
  SV.filter fun w => decide (w ∈ prodFinset (completeTernary h) H (Finset.univ.image f))

private noncomputable def subPermList {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h))
    (SV : List (Fin (ternSize h * H.numV))) : List (Fin (ternSize d * H.numV)) :=
  (subPermRaw f SV).map (pullSubVert hH f)

private theorem subPermList_length {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h))
    (SV : List (Fin (ternSize h * H.numV))) :
    (subPermList hH f SV).length = (subPermRaw f SV).length :=
  List.length_map _

private theorem subPermList_isPermList {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h)) (hf : Function.Injective f)
    (V : Finset (Fin (ternSize h * H.numV))) (SV : List (Fin (ternSize h * H.numV)))
    (hSV : IsPermList V SV) :
    IsPermList (Finset.univ.filter fun z : Fin (ternSize d * H.numV) => liftVert f hH z ∈ V)
      (subPermList hH f SV) := by
  refine ⟨map_pullSubVert_nodup hH f (subPermRaw f SV) (hSV.1.filter _)
    (fun w hw => (mem_prodFinset_image_iff hH f w).mp (of_decide_eq_true (List.mem_filter.mp hw).2)),
    fun z => ?_⟩
  simp only [subPermList, subPermRaw, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨hwSV, hwP⟩, rfl⟩
    rw [liftVert_pullSubVert hH f ((mem_prodFinset_image_iff hH f w).mp hwP)]
    exact (hSV.2 w).mp hwSV
  · intro hzV
    refine ⟨liftVert f hH z, ⟨(hSV.2 _).mpr hzV, ?_⟩, pullSubVert_liftVert hH f hf z⟩
    exact (mem_prodFinset_image_iff hH f _).mpr ⟨vertFst hH z, by dsimp [liftVert]; rw [vertFst_packVert]⟩

private theorem subPerm_inter_card {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h)) (hf : Function.Injective f)
    (V : Finset (Fin (ternSize h * H.numV))) (SV : List (Fin (ternSize h * H.numV)))
    (hSV : IsPermList V SV) :
    (prodFinset (completeTernary h) H (Finset.univ.image f) ∩ V).card =
      (subPermList hH f SV).length := by
  have hperm := subPermList_isPermList hH f hf V SV hSV
  have hinj := liftVert_inj (m := H.numV) hf hH
  have heq : prodFinset (completeTernary h) H (Finset.univ.image f) ∩ V =
      (Finset.univ.filter fun z : Fin (ternSize d * H.numV) => liftVert f hH z ∈ V).image
        (liftVert f hH) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hwP, hwV⟩
      refine ⟨pullSubVert hH f w, ?_, ?_⟩
      · rwa [liftVert_pullSubVert hH f ((mem_prodFinset_image_iff hH f w).mp hwP)]
      · exact liftVert_pullSubVert hH f ((mem_prodFinset_image_iff hH f w).mp hwP)
    · rintro ⟨z, hzV, rfl⟩
      exact ⟨(mem_prodFinset_image_iff hH f _).mpr ⟨vertFst hH z, by
        dsimp [liftVert]; rw [vertFst_packVert]⟩, hzV⟩
  rw [heq, Finset.card_image_of_injective _ hinj, hperm.length_eq]

private theorem subPerm_take_lift {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h))
    {V : Finset (Fin (ternSize h * H.numV))} {SV : List (Fin (ternSize h * H.numV))}
    (hSV : IsPermList V SV) {t_sub t_glob : Nat}
    (ht_sub : t_sub ≤ (subPermList hH f SV).length)
    (hidx : t_sub = 0 ∨ ∀ hlt : t_sub - 1 < (subPermRaw f SV).length,
      SV.idxOf ((subPermRaw f SV).get ⟨t_sub - 1, hlt⟩) < t_glob) :
    ∀ z ∈ ((subPermList hH f SV).take t_sub).toFinset,
      liftVert f hH z ∈ (SV.take t_glob).toFinset := by
  intro z hz; rw [List.mem_toFinset] at hz
  rcases hidx with rfl | hbd
  · simp at hz
  · have hlen := subPermList_length hH f SV
    rw [show subPermList hH f SV = (subPermRaw f SV).map (pullSubVert hH f) from rfl,
      ← List.map_take] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hw
    rw [List.length_take_of_le (by omega)] at hi_len; rw [List.getElem_take]
    have hi_raw : i < (subPermRaw f SV).length := by omega
    have hw_mem := List.mem_filter.mp (List.getElem_mem hi_raw)
    rw [liftVert_pullSubVert hH f ((mem_prodFinset_image_iff hH f _).mp (of_decide_eq_true hw_mem.2))]
    rw [List.mem_toFinset, mem_take_iff_idxOf hSV.1]
    refine ⟨hw_mem.1, ?_⟩
    have hlt_raw : t_sub - 1 < (subPermRaw f SV).length := by omega
    have hbd' := hbd hlt_raw
    by_cases heq : i = t_sub - 1
    · subst heq; simp only [List.get_eq_getElem] at hbd'; exact hbd'
    · have hst := filter_idxOf_strictMono SV hSV.1 _ i (t_sub - 1) hi_raw hlt_raw (by omega)
      simp only [subPermRaw, List.get_eq_getElem] at hbd' hst ⊢; omega

private theorem subPerm_drop_lift {d h : Nat} {H : SGraph} (hH : 0 < H.numV)
    (f : Fin (ternSize d) → Fin (ternSize h))
    {V : Finset (Fin (ternSize h * H.numV))} {SV : List (Fin (ternSize h * H.numV))}
    (hSV : IsPermList V SV) {t_sub t_glob : Nat}
    (ht_sub : t_sub ≤ (subPermList hH f SV).length)
    (hidx : t_glob = 0 ∨ (0 < t_sub ∧ ∀ hlt : t_sub - 1 < (subPermRaw f SV).length,
      t_glob ≤ SV.idxOf ((subPermRaw f SV).get ⟨t_sub - 1, hlt⟩) + 1)) :
    ∀ z ∈ ((subPermList hH f SV).drop t_sub).toFinset,
      liftVert f hH z ∈ (SV.drop t_glob).toFinset := by
  intro z hz; rw [List.mem_toFinset] at hz
  have hlen := subPermList_length hH f SV
  rw [show subPermList hH f SV = (subPermRaw f SV).map (pullSubVert hH f) from rfl,
    ← List.map_drop] at hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  obtain ⟨k, hk_len, rfl⟩ := List.getElem_of_mem hw
  rw [List.length_drop] at hk_len; rw [List.getElem_drop]
  have hi_raw : t_sub + k < (subPermRaw f SV).length := by omega
  have hw_mem := List.mem_filter.mp (List.getElem_mem hi_raw)
  rw [liftVert_pullSubVert hH f ((mem_prodFinset_image_iff hH f _).mp (of_decide_eq_true hw_mem.2))]
  rw [List.mem_toFinset, mem_drop_iff_idxOf hSV.1]
  refine ⟨hw_mem.1, ?_⟩
  rcases hidx with rfl | ⟨ht0, hbd⟩
  · exact Nat.zero_le _
  · have hlt_raw : t_sub - 1 < (subPermRaw f SV).length := by omega
    have hst := filter_idxOf_strictMono SV hSV.1 _ (t_sub - 1) (t_sub + k) hlt_raw hi_raw (by omega)
    have hbd' := hbd hlt_raw
    simp only [subPermRaw, List.get_eq_getElem] at hbd' hst ⊢; omega

private theorem subTree_balance_of_disjoint {d h p : Nat} {H : SGraph} (hH : 0 < H.numV)
    {S_sub S_star : Finset (Fin (ternSize h))}
    (hS_sub : S_sub ⊆ S_star) (hS_card : S_sub.card = ternSize d)
    (V V_side A : Finset (Fin (ternSize h * H.numV)))
    (hVside : V_side ⊆ V)
    (hA_sub : A ⊆ prodFinset (completeTernary h) H S_star \ (V_side ∩ prodFinset (completeTernary h) H S_star))
    (hA_disj : Disjoint A (prodFinset (completeTernary h) H S_sub \ V))
    (hA_le : A.card ≤ (prodFinset (completeTernary h) H S_sub ∩ V).card)
    (hbal : p ^ 2 ≤ ternSize d * H.numV - ((prodFinset (completeTernary h) H S_sub ∩ V).card - A.card)) :
    p ^ 2 ≤ S_star.card * H.numV - (V_side ∩ prodFinset (completeTernary h) H S_star).card := by
  have hP_sub : prodFinset (completeTernary h) H S_sub ⊆ prodFinset (completeTernary h) H S_star := fun w hw => by
    obtain ⟨u, hu, i, rfl⟩ := mem_prodFinset.mp hw
    exact mem_prodFinset.mpr ⟨u, hS_sub hu, i, rfl⟩
  have hB_sub : prodFinset (completeTernary h) H S_sub \ V ⊆
      prodFinset (completeTernary h) H S_star \ (V_side ∩ prodFinset (completeTernary h) H S_star) := fun w hw => by
    rw [Finset.mem_sdiff] at hw ⊢
    exact ⟨hP_sub hw.1, fun hw2 => hw.2 (hVside (Finset.mem_inter.mp hw2).1)⟩
  have hP_sub_card : (prodFinset (completeTernary h) H S_sub).card = ternSize d * H.numV := by
    rw [prodFinset_card hH, hS_card]
  have hB_card := Finset.card_sdiff_add_card_inter (prodFinset (completeTernary h) H S_sub) V
  have hAB_le := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  rw [Finset.card_union_of_disjoint hA_disj] at hAB_le
  have hPstar_sdiff := Finset.card_sdiff_add_card_inter
    (prodFinset (completeTernary h) H S_star) (V_side ∩ prodFinset (completeTernary h) H S_star)
  rw [Finset.inter_eq_right.mpr Finset.inter_subset_right, prodFinset_card hH] at hPstar_sdiff
  omega

private theorem subTree_global_balance {n p : Nat}
    (P_star : Finset (Fin n)) (P_card : Nat) (hP : P_star.card = P_card)
    (SV_side : List (Fin n)) (hnd : SV_side.Nodup)
    (hbal : p ^ 2 ≤ P_card - (SV_side.toFinset ∩ P_star).card) :
    p ^ 2 ≤ n - SV_side.length := by
  have hsub : P_star \ (SV_side.toFinset ∩ P_star) ⊆ Finset.univ \ SV_side.toFinset := by
    intro w hw
    rw [Finset.mem_sdiff] at hw ⊢
    exact ⟨Finset.mem_univ _, fun h => hw.2 (Finset.mem_inter.mpr ⟨h, hw.1⟩)⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_sdiff_add_card_inter P_star (SV_side.toFinset ∩ P_star)
  rw [Finset.inter_eq_right.mpr Finset.inter_subset_right, hP] at h2
  have h3 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) SV_side.toFinset
  rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hnd] at h3
  omega

/-- **Lemma 3 (`lemma3_completeTernary_witnessing`):** For a complete ternary tree `T` of height `h`
with `|V(T)| ≥ p ≥ 1`, connected `H` with `|V(H)| ≥ 2p`, and `V` occupying all of `V(T)`, every
permutation `SV` of `V` has a balanced witnessing split `(SV.take t, SV.drop t)` supporting a
matching `M` of size `≥ p * (h - tr p)` with `|V(T(H))| - |SV_i| ≥ p^2`. -/
theorem lemma3_completeTernary_witnessing {H : SGraph} {p : Nat} (hp : 1 ≤ p)
    (hHconn : H.IsConnected) (hHcard : 2 * p ≤ H.numV) :
    ∀ (h : Nat), p ≤ ternSize h →
    ∀ (V : Finset (Fin (ternSize h * H.numV))) (SV : List (Fin (ternSize h * H.numV))),
      Finset.univ ⊆ ocSet (completeTernary h) H V →
      IsPermList V SV →
      ∃ (t : Nat) (M : List (Fin (ternSize h * H.numV) × Fin (ternSize h * H.numV))),
        t ≤ SV.length ∧
        IsDiffRoleMatching (ternProd (completeTernary h) H)
          (SV.take t).toFinset (SV.drop t).toFinset M ∧
        p * (h - tr p) ≤ M.length ∧
        p ^ 2 ≤ ternSize h * H.numV - t ∧
        p ^ 2 ≤ ternSize h * H.numV - (SV.length - t) ∧
        (1 ≤ h - tr p → 0 < t ∧ t < SV.length) := by
  intro h
  induction h with
  | zero =>
      intro hp0 V SV hOc hSV
      have htr : 0 - tr p = 0 := Nat.zero_sub _
      have hlen_le : SV.length ≤ H.numV := by
        have h := hSV.length_eq ▸ Finset.card_le_univ V
        simpa [Fintype.card_fin, ternSize] using h
      have hp1 : p = 1 := by dsimp [ternSize] at hp0; omega
      subst hp1
      have hb1 : 1 ≤ H.numV - SV.length / 2 := by omega
      have hb2 : 1 ≤ H.numV - (SV.length - SV.length / 2) := by omega
      refine ⟨SV.length / 2, [], Nat.div_le_self _ _, ⟨isMatching_nil _, (fun _ h => by cases h)⟩,
        by rw [htr, Nat.mul_zero]; exact Nat.zero_le _,
        by simpa only [ternSize, Nat.one_mul, one_pow] using hb1,
        by simpa only [ternSize, Nat.one_mul, one_pow] using hb2, fun h => by omega⟩
  | succ h ih =>
      intro hp_h V SV hOc hSV
      have hHpos : 0 < H.numV := by omega
      have hSV_len_le : SV.length ≤ ternSize (h + 1) * H.numV := by
        rw [hSV.length_eq]; simpa [Fintype.card_fin] using Finset.card_le_univ V
      have hSV_len_ge : ternSize (h + 1) ≤ SV.length := by
        rw [hSV.length_eq]
        have hsub : Finset.univ ⊆ V.image (vertFst hHpos) := fun u hu => by
          obtain ⟨i, hi⟩ := mem_ocSet.mp (hOc hu)
          exact Finset.mem_image.mpr ⟨packVert (ternSize (h + 1)) H.numV u i, hi, vertFst_packVert hHpos u i⟩
        simpa [Fintype.card_fin] using Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
      by_cases hbase : h + 1 - tr p ≤ 1
      · let t := SV.length / 2
        have ht : t ≤ SV.length := Nat.div_le_self _ _
        obtain ⟨hdisj, hunion⟩ := isPermList_take_drop_split hSV t
        obtain ⟨hnd_take, hnd_drop⟩ := isPermList_take_drop_nodup hSV t
        have hcard₁ : (SV.take t).toFinset.card = t := by
          rw [List.toFinset_card_of_nodup hnd_take, List.length_take_of_le ht]
        have hcard₂ : (SV.drop t).toFinset.card = SV.length - t := by
          rw [List.toFinset_card_of_nodup hnd_drop, List.length_drop]
        have htot : 2 * p ^ 2 ≤ ternSize (h + 1) * H.numV := by nlinarith [hp_h, hHcard]
        have hbal1 : p ^ 2 ≤ ternSize (h + 1) * H.numV - t := by
          by_cases h2p : 2 * p ^ 2 ≤ SV.length <;> omega
        have hbal2 : p ^ 2 ≤ ternSize (h + 1) * H.numV - (SV.length - t) := by
          by_cases h2p : 2 * p ^ 2 ≤ SV.length <;> omega
        by_cases hzero : h + 1 - tr p = 0
        · refine ⟨t, [], ht, ⟨isMatching_nil _, (fun _ h => by cases h)⟩,
            by rw [hzero, Nat.mul_zero]; exact Nat.zero_le _, hbal1, hbal2, fun h' => by omega⟩
        · have hone : h + 1 - tr p = 1 := by omega
          have hVprod : V ⊆ prodFinset (completeTernary (h + 1)) H Finset.univ := fun w _ =>
            mem_prodFinset.mpr ⟨vertFst hHpos w, Finset.mem_univ _, vertSnd hHpos w,
              (packVert_vertFst_vertSnd hHpos w).symm⟩
          obtain ⟨M, hM, hlen, _⟩ := lemma2_tree_prod_balanced_matching hp Finset.univ
            (completeTernary_isConnected (h + 1)) (by simpa [Fintype.card_fin] using hp_h)
            hHconn hHcard V (SV.take t).toFinset (SV.drop t).toFinset hVprod hOc hunion hdisj
            (by simpa [Fintype.card_fin, hcard₁] using hbal1)
            (by simpa [Fintype.card_fin, hcard₂] using hbal2)
          have hts2 : 2 ≤ ternSize (h + 1) := by dsimp [ternSize]; have := ternSize_pos h; omega
          exact ⟨t, M, ht, hM, by rw [hone, Nat.mul_one]; exact hlen, hbal1, hbal2, fun _ => by omega⟩
      · have hge2 : 2 ≤ h + 1 - tr p := by omega
        have hih_ge1 : 1 ≤ h - tr p := by omega
        have hp_sub : p ≤ ternSize h := by
          have htr := tr_spec hp; have hle := ternSize_mono (by omega : tr p + 1 ≤ h); omega
        classical
        let S_sub : Fin 3 → Finset (Fin (ternSize (h + 1))) :=
          fun c => Finset.univ.image (ternSubEmbed h c)
        let P_sub : Fin 3 → Finset (Fin (ternSize (h + 1) * H.numV)) :=
          fun c => prodFinset (completeTernary (h + 1)) H (S_sub c)
        let V_sub : Fin 3 → Finset (Fin (ternSize h * H.numV)) :=
          fun c => Finset.univ.filter fun z => liftVert (ternSubEmbed h c) hHpos z ∈ V
        let SV_sub : Fin 3 → List (Fin (ternSize h * H.numV)) :=
          fun c => subPermList hHpos (ternSubEmbed h c) SV
        have hSV_sub_perm : ∀ c : Fin 3, IsPermList (V_sub c) (SV_sub c) :=
          fun c => subPermList_isPermList hHpos (ternSubEmbed h c) (ternSubEmbed_inj h c) V SV hSV
        have hOc_sub : ∀ c : Fin 3, Finset.univ ⊆ ocSet (completeTernary h) H (V_sub c) := fun c j _ => by
          obtain ⟨i, hi⟩ := mem_ocSet.mp (hOc (Finset.mem_univ (ternSubEmbed h c j)))
          exact mem_ocSet.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [liftVert] using hi⟩⟩
        have hIH_c : ∀ c : Fin 3,
            ∃ (t_c : Nat) (M_c : List (Fin (ternSize h * H.numV) × Fin (ternSize h * H.numV))),
              t_c ≤ (SV_sub c).length ∧
              IsDiffRoleMatching (ternProd (completeTernary h) H)
                ((SV_sub c).take t_c).toFinset ((SV_sub c).drop t_c).toFinset M_c ∧
              p * (h - tr p) ≤ M_c.length ∧
              p ^ 2 ≤ ternSize h * H.numV - t_c ∧
              p ^ 2 ≤ ternSize h * H.numV - ((SV_sub c).length - t_c) ∧
              (0 < t_c ∧ t_c < (SV_sub c).length) := fun c => by
          obtain ⟨tc, Mc, htc, hMc, hlen_c, hb1, hb2, hpos_c⟩ :=
            ih hp_sub (V_sub c) (SV_sub c) (hOc_sub c) (hSV_sub_perm c)
          exact ⟨tc, Mc, htc, hMc, hlen_c, hb1, hb2, hpos_c hih_ge1⟩
        let tc : Fin 3 → Nat := fun c => Classical.choose (hIH_c c)
        have htc_spec : ∀ c : Fin 3,
            ∃ (M_c : List (Fin (ternSize h * H.numV) × Fin (ternSize h * H.numV))),
              tc c ≤ (SV_sub c).length ∧
              IsDiffRoleMatching (ternProd (completeTernary h) H)
                ((SV_sub c).take (tc c)).toFinset ((SV_sub c).drop (tc c)).toFinset M_c ∧
              p * (h - tr p) ≤ M_c.length ∧
              p ^ 2 ≤ ternSize h * H.numV - tc c ∧
              p ^ 2 ≤ ternSize h * H.numV - ((SV_sub c).length - tc c) ∧
              (0 < tc c ∧ tc c < (SV_sub c).length) := fun c => Classical.choose_spec (hIH_c c)
        have hraw_lt : ∀ c : Fin 3, tc c - 1 < (subPermRaw (ternSubEmbed h c) SV).length := fun c => by
          have hlen := subPermList_length hHpos (ternSubEmbed h c) SV
          have hpos := (Classical.choose_spec (htc_spec c)).2.2.2.2.2.1
          have hle := (Classical.choose_spec (htc_spec c)).1
          change tc c ≤ (subPermList hHpos (ternSubEmbed h c) SV).length at hle
          omega
        let uVert : Fin 3 → Fin (ternSize (h + 1) * H.numV) := fun c =>
          (subPermRaw (ternSubEmbed h c) SV).get ⟨tc c - 1, hraw_lt c⟩
        have hu_mem : ∀ c : Fin 3, uVert c ∈ SV ∧ uVert c ∈ P_sub c := fun c => by
          have hmf := List.mem_filter.mp (by
            have hm : uVert c ∈ subPermRaw (ternSubEmbed h c) SV := by
              dsimp only [uVert]; rw [List.get_eq_getElem]; exact List.getElem_mem (hraw_lt c)
            exact hm)
          exact ⟨hmf.1, of_decide_eq_true hmf.2⟩
        let pos : Fin 3 → Nat := fun c => SV.idxOf (uVert c)
        have hpos_inj : Function.Injective pos := fun c₁ c₂ heq => by
          by_contra hne
          have h1 : SV[pos c₁]'(List.idxOf_lt_length_iff.mpr (hu_mem c₁).1) = uVert c₁ :=
            List.getElem_idxOf _
          have h2 : SV[pos c₂]'(List.idxOf_lt_length_iff.mpr (hu_mem c₂).1) = uVert c₂ :=
            List.getElem_idxOf _
          have hu_eq : uVert c₁ = uVert c₂ := by
            calc uVert c₁ = SV[pos c₁]'(List.idxOf_lt_length_iff.mpr (hu_mem c₁).1) := h1.symm
              _ = SV[pos c₂]'(List.idxOf_lt_length_iff.mpr (hu_mem c₂).1) := by simp only [heq]
              _ = uVert c₂ := h2
          obtain ⟨j₁, hj₁⟩ := (mem_prodFinset_image_iff hHpos _ _).mp (hu_mem c₁).2
          obtain ⟨j₂, hj₂⟩ := (mem_prodFinset_image_iff hHpos _ _).mp (hu_mem c₂).2
          rw [hu_eq] at hj₁
          exact ternSubEmbed_disjoint hne j₁ j₂ (hj₁.trans hj₂.symm)
        obtain ⟨c_lo, c_mid, c_hi, hne_lm, hne_lh, hne_mh, hplt1, hplt2⟩ :=
          exists_median_fin3 pos hpos_inj
        let t := pos c_mid + 1
        have hpos_mid_lt : pos c_mid < SV.length := List.idxOf_lt_length_iff.mpr (hu_mem c_mid).1
        have hpos_hi_lt : pos c_hi < SV.length := List.idxOf_lt_length_iff.mpr (hu_mem c_hi).1
        have ht_le : t ≤ SV.length := Nat.succ_le_of_lt hpos_mid_lt
        let SV₁ := (SV.take t).toFinset; let SV₂ := (SV.drop t).toFinset
        obtain ⟨hdisjSV, hunionSV⟩ := isPermList_take_drop_split hSV t
        obtain ⟨hnd_SV1, hnd_SV2⟩ := isPermList_take_drop_nodup hSV t
        let M_mid_orig := Classical.choose (htc_spec c_mid)
        obtain ⟨htc_mid, hMc_mid, hlen_mid, _, _, hpos_mid⟩ := Classical.choose_spec (htc_spec c_mid)
        let M_mid := liftMatching hHpos (ternSubEmbed h c_mid) M_mid_orig
        have hM_mid_spec := liftMatching_spec hHpos (ternSubEmbed h c_mid)
          (ternSubEmbed_inj h c_mid) (ternAdj_subEmbed h c_mid) M_mid_orig hMc_mid.1
        obtain ⟨hdisj_mid, hunion_mid⟩ := isPermList_take_drop_split (hSV_sub_perm c_mid) (tc c_mid)
        have h1_mid := subPerm_take_lift hHpos (ternSubEmbed h c_mid) hSV (t_glob := t) htc_mid
          (Or.inr fun _ => Nat.lt_succ_self _)
        have h2_mid := subPerm_drop_lift hHpos (ternSubEmbed h c_mid) hSV (t_glob := t) htc_mid
          (Or.inr ⟨hpos_mid.1, fun _ => Nat.le_refl _⟩)
        have hdiff_mid := liftMatching_role_of_subset hHpos (ternSubEmbed h c_mid)
          (ternSubEmbed_inj h c_mid) V SV₁ SV₂ (V_sub c_mid) _ _ (fun _ => by simp [V_sub])
          hunion_mid hdisj_mid h1_mid h2_mid hdisjSV hunionSV M_mid_orig hMc_mid.2
        have hM_mid_loc : ∀ e ∈ M_mid, e.1 ∈ P_sub c_mid ∧ e.2 ∈ P_sub c_mid := fun e he => by
          obtain ⟨p0, _, rfl⟩ := List.mem_map.mp he
          have hxP : liftVert (ternSubEmbed h c_mid) hHpos p0.1 ∈ P_sub c_mid :=
            (mem_prodFinset_image_iff hHpos (ternSubEmbed h c_mid)
              (liftVert (ternSubEmbed h c_mid) hHpos p0.1)).mpr
              ⟨vertFst hHpos p0.1, by dsimp [liftVert]; rw [vertFst_packVert]⟩
          have hyP : liftVert (ternSubEmbed h c_mid) hHpos p0.2 ∈ P_sub c_mid :=
            (mem_prodFinset_image_iff hHpos (ternSubEmbed h c_mid)
              (liftVert (ternSubEmbed h c_mid) hHpos p0.2)).mpr
              ⟨vertFst hHpos p0.2, by dsimp [liftVert]; rw [vertFst_packVert]⟩
          dsimp only [canonEdge]; split_ifs
          · exact ⟨hxP, hyP⟩
          · exact ⟨hyP, hxP⟩
        let S_star : Finset (Fin (ternSize (h + 1))) := Finset.univ \ S_sub c_mid
        have h0_star : ⟨0, ternSize_pos (h + 1)⟩ ∈ S_star := by
          simp only [S_star, S_sub, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
          rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj; dsimp [ternSubEmbed] at hv; omega
        have hcl_star : ∀ u ∈ S_star, (hu : u.1 ≠ 0) → ternParent u hu ∈ S_star := by
          intro u huS hu0; rw [Finset.mem_sdiff] at huS ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover hu0
          have hc_ne : c ≠ c_mid := fun heq => huS.2
            (heq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          rw [ternParent_subEmbed c j hu0]; split_ifs with hj0
          · rw [Finset.mem_image]; rintro ⟨j', _, hj'⟩
            have hv := congrArg Fin.val hj'; dsimp [ternSubEmbed] at hv; omega
          · rw [Finset.mem_image]; rintro ⟨j', _, hj'⟩
            exact ternSubEmbed_disjoint hc_ne (ternParent j hj0) j' hj'.symm
        have hS_star_conn := completeTernary_isConnectedOn (h + 1) S_star h0_star hcl_star
        have hS_sub_card : ∀ c, (S_sub c).card = ternSize h := fun c => by
          rw [Finset.card_image_of_injective _ (ternSubEmbed_inj h c), Finset.card_univ, Fintype.card_fin]
        have hS_star_card : S_star.card = 1 + 2 * ternSize h := by
          have hs := Finset.card_sdiff_add_card_inter
            (Finset.univ : Finset (Fin (ternSize (h + 1)))) (S_sub c_mid)
          rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hS_sub_card c_mid] at hs
          have hs' : S_star.card + ternSize h = 1 + 3 * ternSize h := hs
          omega
        let P_star := prodFinset (completeTernary (h + 1)) H S_star
        let V_star := V ∩ P_star; let V₁_star := SV₁ ∩ P_star; let V₂_star := SV₂ ∩ P_star
        have hpart_star : V₁_star ∪ V₂_star = V_star := by
          dsimp only [V₁_star, V₂_star, V_star]; rw [← Finset.union_inter_distrib_right, hunionSV]
        have hdisj_star : Disjoint V₁_star V₂_star := Finset.disjoint_left.mpr fun w hw1 hw2 =>
          Finset.disjoint_left.mp hdisjSV (Finset.mem_inter.mp hw1).1 (Finset.mem_inter.mp hw2).1
        have hOc_star : S_star ⊆ ocSet (completeTernary (h + 1)) H V_star := fun u huS => by
          obtain ⟨i, hi⟩ := mem_ocSet.mp (hOc (Finset.mem_univ u))
          exact mem_ocSet.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, mem_prodFinset.mpr ⟨u, huS, i, rfl⟩⟩⟩
        have hS_sub_ne : ∀ c, c ≠ c_mid → S_sub c ⊆ S_star := fun c hne u hu => by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hcm => ?_⟩
          obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j2, _, hcm'⟩ := Finset.mem_image.mp hcm
          exact ternSubEmbed_disjoint hne j1 j2 hcm'.symm
        have hSV1_sub : SV₁ ⊆ V := fun w hw => (hSV.2 w).mp (List.mem_of_mem_take (List.mem_toFinset.mp hw))
        have hSV2_sub : SV₂ ⊆ V := fun w hw => (hSV.2 w).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hw))
        have hbal2_star : p ^ 2 ≤ S_star.card * H.numV - V₂_star.card := by
          obtain ⟨htc_lo, _, _, _, hb2_lo, _⟩ := Classical.choose_spec (htc_spec c_lo)
          let A_lo := (((SV_sub c_lo).take (tc c_lo)).toFinset).image (liftVert (ternSubEmbed h c_lo) hHpos)
          have h1_lo := subPerm_take_lift hHpos (ternSubEmbed h c_lo) hSV (t_glob := t) htc_lo (Or.inr fun _ => by
            change SV.idxOf (uVert c_lo) < t; change pos c_lo < pos c_mid + 1; omega)
          have hA_card : A_lo.card = tc c_lo := by
            obtain ⟨hnd_take_lo, _⟩ := isPermList_take_drop_nodup (hSV_sub_perm c_lo) (tc c_lo)
            rw [Finset.card_image_of_injective _ (liftVert_inj (ternSubEmbed_inj h c_lo) hHpos),
              List.toFinset_card_of_nodup hnd_take_lo, List.length_take_of_le htc_lo]
          refine subTree_balance_of_disjoint hHpos (hS_sub_ne c_lo hne_lm) (hS_sub_card c_lo) V SV₂
            A_lo hSV2_sub (fun w hw => by
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
              obtain ⟨u, hu, i, heq⟩ := mem_prodFinset.mp ((mem_prodFinset_image_iff hHpos _
                (liftVert (ternSubEmbed h c_lo) hHpos z)).mpr
                ⟨vertFst hHpos z, by dsimp [liftVert]; rw [vertFst_packVert]⟩)
              exact Finset.mem_sdiff.mpr ⟨mem_prodFinset.mpr ⟨u, hS_sub_ne c_lo hne_lm hu, i, heq⟩,
                fun hw2 => Finset.disjoint_left.mp hdisjSV (h1_lo z hz) (Finset.mem_inter.mp hw2).1⟩)
            (Finset.disjoint_left.mpr fun w hwA hwB => by
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwA
              exact (Finset.mem_sdiff.mp hwB).2 (hSV1_sub (h1_lo z hz)))
            (by rw [subPerm_inter_card hHpos _ (ternSubEmbed_inj h c_lo) V SV hSV, hA_card]; exact htc_lo)
            (by rw [subPerm_inter_card hHpos _ (ternSubEmbed_inj h c_lo) V SV hSV, hA_card]; exact hb2_lo)
        have hbal1_star : p ^ 2 ≤ S_star.card * H.numV - V₁_star.card := by
          obtain ⟨htc_hi, _, _, hb1_hi, _, hpos_hi⟩ := Classical.choose_spec (htc_spec c_hi)
          let A_hi := (((SV_sub c_hi).drop (tc c_hi)).toFinset).image (liftVert (ternSubEmbed h c_hi) hHpos)
          have h2_hi := subPerm_drop_lift hHpos (ternSubEmbed h c_hi) hSV (t_glob := t) htc_hi
            (Or.inr ⟨hpos_hi.1, fun _ => by
              change t ≤ SV.idxOf (uVert c_hi) + 1; change pos c_mid + 1 ≤ pos c_hi + 1; omega⟩)
          have hA_card : A_hi.card = (SV_sub c_hi).length - tc c_hi := by
            obtain ⟨_, hnd_drop_hi⟩ := isPermList_take_drop_nodup (hSV_sub_perm c_hi) (tc c_hi)
            rw [Finset.card_image_of_injective _ (liftVert_inj (ternSubEmbed_inj h c_hi) hHpos),
              List.toFinset_card_of_nodup hnd_drop_hi, List.length_drop]
          have hBV_card := subPerm_inter_card hHpos (ternSubEmbed h c_hi) (ternSubEmbed_inj h c_hi) V SV hSV
          refine subTree_balance_of_disjoint hHpos (hS_sub_ne c_hi hne_mh.symm) (hS_sub_card c_hi) V SV₁
            A_hi hSV1_sub (fun w hw => by
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
              obtain ⟨u, hu, i, heq⟩ := mem_prodFinset.mp ((mem_prodFinset_image_iff hHpos _
                (liftVert (ternSubEmbed h c_hi) hHpos z)).mpr
                ⟨vertFst hHpos z, by dsimp [liftVert]; rw [vertFst_packVert]⟩)
              exact Finset.mem_sdiff.mpr ⟨mem_prodFinset.mpr ⟨u, hS_sub_ne c_hi hne_mh.symm hu, i, heq⟩,
                fun hw1 => Finset.disjoint_left.mp hdisjSV (Finset.mem_inter.mp hw1).1 (h2_hi z hz)⟩)
            (Finset.disjoint_left.mpr fun w hwA hwB => by
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwA
              exact (Finset.mem_sdiff.mp hwB).2 (hSV2_sub (h2_hi z hz)))
            (by rw [hBV_card, hA_card]; dsimp only [SV_sub]; omega)
            (by rw [hA_card, hBV_card, show (SV_sub c_hi).length - ((SV_sub c_hi).length - tc c_hi) =
              tc c_hi by omega]; exact hb1_hi)
        have hSp_star : p ≤ S_star.card := by omega
        obtain ⟨M_star, hM_star, hlen_star, hloc_star⟩ := @lemma2_tree_prod_balanced_matching
          (completeTernary (h + 1)) H p hp S_star hS_star_conn hSp_star hHconn hHcard
          V_star V₁_star V₂_star Finset.inter_subset_right hOc_star hpart_star hdisj_star
          hbal1_star hbal2_star
        have hdisj_M : ∀ e₁ ∈ M_mid, ∀ e₂ ∈ M_star,
            e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := fun e₁ he₁ e₂ he₂ => by
          have hl1 := hM_mid_loc e₁ he₁; have hl2 := hloc_star e₂ he₂
          have hdisj_P : ∀ w₁ ∈ P_sub c_mid, ∀ w₂ ∈ P_star, w₁ ≠ w₂ := fun w₁ hw1 w₂ hw2 heq => by
            subst heq; obtain ⟨u₁, hu1, _, rfl⟩ := mem_prodFinset.mp hw1
            obtain ⟨u₂, hu2, _, h2eq⟩ := mem_prodFinset.mp hw2
            exact (Finset.mem_sdiff.mp hu2).2 ((packVert_inj hHpos h2eq).1 ▸ hu1)
          exact ⟨hdisj_P _ hl1.1 _ hl2.1, hdisj_P _ hl1.1 _ hl2.2,
            hdisj_P _ hl1.2 _ hl2.1, hdisj_P _ hl1.2 _ hl2.2⟩
        have hM_star_diff : ∀ e ∈ M_star, roleOf SV₁ SV₂ e.1 ≠ roleOf SV₁ SV₂ e.2 := fun e he => by
          have hsame : ∀ w ∈ P_star, roleOf SV₁ SV₂ w = roleOf V₁_star V₂_star w := fun w hw => by
            by_cases hw1 : w ∈ SV₁
            · rw [roleOf_inV1 hw1, roleOf_inV1 (Finset.mem_inter.mpr ⟨hw1, hw⟩)]
            · by_cases hw2 : w ∈ SV₂
              · rw [roleOf_inV2 hdisjSV hw2, roleOf_inV2 hdisj_star (Finset.mem_inter.mpr ⟨hw2, hw⟩)]
              · rw [roleOf_outV hw1 hw2, roleOf_outV (fun h => hw1 (Finset.mem_inter.mp h).1)
                  (fun h => hw2 (Finset.mem_inter.mp h).1)]
          rw [hsame e.1 (hloc_star e he).1, hsame e.2 (hloc_star e he).2]; exact hM_star.2 e he
        have hP_card : P_star.card = S_star.card * H.numV :=
          @prodFinset_card (completeTernary (h + 1)) H hHpos S_star
        have hbal1_main : p ^ 2 ≤ ternSize (h + 1) * H.numV - t := by
          have h := subTree_global_balance P_star (S_star.card * H.numV) hP_card
            (SV.take t) hnd_SV1 hbal1_star
          rwa [List.length_take_of_le ht_le] at h
        have hbal2_main : p ^ 2 ≤ ternSize (h + 1) * H.numV - (SV.length - t) := by
          have h := subTree_global_balance P_star (S_star.card * H.numV) hP_card
            (SV.drop t) hnd_SV2 hbal2_star
          rwa [List.length_drop] at h
        refine ⟨t, M_mid ++ M_star, ht_le,
          ⟨hM_mid_spec.1.append hM_star.1 hdisj_M, fun e he =>
            (List.mem_append.mp he).elim (hdiff_mid e) (hM_star_diff e)⟩,
          ?_, hbal1_main, hbal2_main, fun _ => ⟨Nat.succ_pos _, by omega⟩⟩
        calc p * (h + 1 - tr p) = p * (h - tr p) + p := by
              rw [show h + 1 - tr p = (h - tr p) + 1 by omega, Nat.mul_add, Nat.mul_one]
          _ ≤ M_mid_orig.length + M_star.length := Nat.add_le_add hlen_mid hlen_star
          _ = (M_mid ++ M_star).length := by rw [List.length_append, hM_mid_spec.2]

private def castSubFin {a b : Nat} (heq : a = b) (j : Fin (ternSize a)) : Fin (ternSize b) :=
  Fin.cast (congrArg ternSize heq) j

private theorem castSubFin_inj {a b : Nat} (heq : a = b) :
    Function.Injective (castSubFin heq) := fun _ _ h => Fin.ext (by simpa [castSubFin] using congrArg Fin.val h)

private theorem ternAdj_castSubFin {a b : Nat} (heq : a = b) (u v : Fin (ternSize a)) :
    ternAdj b (castSubFin heq u) (castSubFin heq v) = ternAdj a u v := by
  subst heq; rfl

/-- Embed a ternary subtree addressed by top-down child choices `r : List (Fin 3)` into
`completeTernary h`. -/
def ternEmbedAddr (h : Nat) : (r : List (Fin 3)) → r.length ≤ h →
    Fin (ternSize (h - r.length)) → Fin (ternSize h)
  | [], _, j => j
  | c :: rs, hr, j =>
      match h with
      | 0 => False.elim (by simp at hr)
      | h' + 1 =>
          ternSubEmbed h' c (ternEmbedAddr h' rs (by simp at hr; omega)
            (castSubFin (by simp) j))

@[simp] private theorem ternEmbedAddr_nil (h : Nat) (hr : ([] : List (Fin 3)).length ≤ h)
    (j : Fin (ternSize (h - ([] : List (Fin 3)).length))) :
    ternEmbedAddr h [] hr j = j := by
  simp only [ternEmbedAddr]

/-- `ternEmbedAddr` is injective. -/
theorem ternEmbedAddr_inj (h : Nat) : ∀ (r : List (Fin 3)) (hr : r.length ≤ h),
    Function.Injective (ternEmbedAddr h r hr)
  | [], _, _, _, heq => by simp only [ternEmbedAddr] at heq; exact heq
  | c :: rs, hr, u, v, heq => by
      cases h with
      | zero => simp at hr
      | succ h' => exact castSubFin_inj _ (ternEmbedAddr_inj h' rs _ (ternSubEmbed_inj h' c heq))

/-- `ternEmbedAddr` preserves adjacency. -/
theorem ternEmbedAddr_adj (h : Nat) : ∀ (r : List (Fin 3)) (hr : r.length ≤ h)
    (u v : Fin (ternSize (h - r.length))),
    ternAdj h (ternEmbedAddr h r hr u) (ternEmbedAddr h r hr v) = ternAdj (h - r.length) u v
  | [], _, _, _ => by simp only [ternEmbedAddr_nil]; rfl
  | c :: rs, hr, u, v => by
      cases h with
      | zero => simp at hr
      | succ h' =>
          dsimp only [ternEmbedAddr]
          rw [ternAdj_subEmbed, ternEmbedAddr_adj h' rs, ternAdj_castSubFin]

/-- Vertex set of the subtree addressed by `r`. -/
def ternSubtreeVerts (h : Nat) (r : List (Fin 3)) (hr : r.length ≤ h) :
    Finset (Fin (ternSize h)) :=
  Finset.univ.image (ternEmbedAddr h r hr)

private theorem ternSubtreeVerts_card (h : Nat) (r : List (Fin 3)) (hr : r.length ≤ h) :
    (ternSubtreeVerts h r hr).card = ternSize (h - r.length) := by
  rw [ternSubtreeVerts, Finset.card_image_of_injective _ (ternEmbedAddr_inj h r hr),
    Finset.card_univ, Fintype.card_fin]

private theorem ternEmbedAddr_append_single (h : Nat) (r : List (Fin 3)) (c : Fin 3)
    (hr : (r ++ [c]).length ≤ h) (j : Fin (ternSize (h - (r ++ [c]).length))) :
    ternEmbedAddr h (r ++ [c]) hr j =
      ternEmbedAddr h r (by simp only [List.length_append, List.length_singleton] at hr; omega)
        (castSubFin (by simp only [List.length_append, List.length_singleton] at hr ⊢; omega)
          (ternSubEmbed (h - (r ++ [c]).length) c j)) := by
  induction r generalizing h with
  | nil =>
      cases h with
      | zero => simp at hr
      | succ h' =>
          dsimp only [List.nil_append, ternEmbedAddr]; rw [ternEmbedAddr_nil]; congr 1
  | cons c₀ rs ih =>
      cases h with
      | zero => simp at hr
      | succ h' =>
          dsimp only [List.cons_append, ternEmbedAddr]; congr 1
          rw [ih h' (by simp only [List.length_cons, List.length_append] at hr ⊢; omega)]
          congr 1; exact Fin.ext (by simp [castSubFin, ternSubEmbed])

private theorem ternSubtreeVerts_partition (h : Nat) (r : List (Fin 3)) (hlt : r.length < h) :
    let rt := ternEmbedAddr h r (Nat.le_of_lt hlt) ⟨0, ternSize_pos _⟩
    (∀ c : Fin 3, rt ∉ ternSubtreeVerts h (r ++ [c]) (by simp; omega)) ∧
    (∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ →
      Disjoint (ternSubtreeVerts h (r ++ [c₁]) (by simp; omega))
        (ternSubtreeVerts h (r ++ [c₂]) (by simp; omega))) ∧
    ternSubtreeVerts h r (Nat.le_of_lt hlt) =
      insert rt (ternSubtreeVerts h (r ++ [0]) (by simp; omega) ∪
        ternSubtreeVerts h (r ++ [1]) (by simp; omega) ∪
        ternSubtreeVerts h (r ++ [2]) (by simp; omega)) := by
  intro rt
  have hhr : ∀ c : Fin 3, (r ++ [c]).length ≤ h := fun _ => by simp; omega
  refine ⟨?_, ?_, ?_⟩
  · intro c hmem; rw [ternSubtreeVerts, Finset.mem_image] at hmem; obtain ⟨j, _, hj⟩ := hmem
    rw [ternEmbedAddr_append_single] at hj
    have hv := congrArg Fin.val (ternEmbedAddr_inj h r (Nat.le_of_lt hlt) hj)
    dsimp [castSubFin, ternSubEmbed] at hv; omega
  · intro c₁ c₂ hne; rw [Finset.disjoint_left]; intro u hu1 hu2
    rw [ternSubtreeVerts, Finset.mem_image] at hu1 hu2
    obtain ⟨j₁, _, rfl⟩ := hu1; obtain ⟨j₂, _, heq⟩ := hu2
    rw [ternEmbedAddr_append_single, ternEmbedAddr_append_single] at heq
    have hv := congrArg Fin.val (ternEmbedAddr_inj h r (Nat.le_of_lt hlt) heq)
    dsimp [castSubFin] at hv
    have hlen12 : h - (r ++ [c₂]).length = h - (r ++ [c₁]).length := by simp
    have hsz12 : ternSize (h - (r ++ [c₂]).length) = ternSize (h - (r ++ [c₁]).length) :=
      congrArg ternSize hlen12
    apply ternSubEmbed_disjoint hne.symm (castSubFin hlen12 j₂) j₁
    apply Fin.ext
    dsimp [castSubFin, ternSubEmbed] at hv ⊢
    calc 1 + c₂.1 * ternSize (h - (r ++ [c₁]).length) + j₂.1
        = 1 + c₂.1 * ternSize (h - (r ++ [c₂]).length) + j₂.1 := by rw [← hsz12]
      _ = 1 + c₁.1 * ternSize (h - (r ++ [c₁]).length) + j₁.1 := hv
  · ext u; simp only [ternSubtreeVerts, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj0 : j.1 = 0
      · exact Or.inl (congrArg (ternEmbedAddr h r _) (Fin.ext hj0))
      · right
        have hlen1 : h - r.length = h - r.length - 1 + 1 := by omega
        obtain ⟨c, j₀, hc⟩ := ternSubEmbed_cover (h := h - r.length - 1) (u := castSubFin hlen1 j) hj0
        have hin_c : ∀ c' : Fin 3,
            (castSubFin hlen1 j : Fin (ternSize (h - r.length - 1 + 1))).1 =
              (ternSubEmbed (h - r.length - 1) c' j₀).1 →
            ∃ j', ternEmbedAddr h (r ++ [c']) (hhr c') j' = ternEmbedAddr h r _ j := fun c' hj' => by
          refine ⟨castSubFin (by simp; omega) j₀, ?_⟩
          rw [ternEmbedAddr_append_single]; congr 1; apply Fin.ext
          dsimp [castSubFin, ternSubEmbed] at hj' ⊢
          rw [show h - (r ++ [c']).length = h - r.length - 1 by simp; omega, ← hj']
        fin_cases c
        · exact Or.inl (Or.inl (hin_c 0 (congrArg Fin.val hc)))
        · exact Or.inl (Or.inr (hin_c 1 (congrArg Fin.val hc)))
        · exact Or.inr (hin_c 2 (congrArg Fin.val hc))
    · rintro (rfl | (⟨j, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩)
      · exact ⟨⟨0, ternSize_pos _⟩, rfl⟩
      · rw [ternEmbedAddr_append_single] at hj; exact ⟨_, hj⟩
      · rw [ternEmbedAddr_append_single] at hj; exact ⟨_, hj⟩
      · rw [ternEmbedAddr_append_single] at hj; exact ⟨_, hj⟩

/-- Complement of a proper subtree `r ≠ []` contains root `0` and is ancestor-closed. -/
theorem ternSubtreeVerts_compl_connected (h : Nat) (r : List (Fin 3)) (hne : r ≠ [])
    (hr : r.length ≤ h) :
    (completeTernary h).IsConnectedOn (Finset.univ \ ternSubtreeVerts h r hr) := by
  have h0 : ⟨0, ternSize_pos h⟩ ∉ ternSubtreeVerts h r hr := by
    cases r with
    | nil => exact False.elim (hne rfl)
    | cons c rs =>
        cases h with
        | zero => simp at hr
        | succ h' =>
            intro hm; rw [ternSubtreeVerts, Finset.mem_image] at hm; obtain ⟨j, _, hj⟩ := hm
            have hv := congrArg Fin.val hj; dsimp [ternEmbedAddr, ternSubEmbed] at hv; omega
  have hcl : ∀ (h : Nat) (r : List (Fin 3)) (hne : r ≠ []) (hr : r.length ≤ h)
      (u : Fin (ternSize h)), u ∉ ternSubtreeVerts h r hr → (hu : u.1 ≠ 0) →
      ternParent u hu ∉ ternSubtreeVerts h r hr := by
    intro h
    induction h with
    | zero => intro r hne hr u _ hu; have := u.isLt; change u.1 < 1 at this; omega
    | succ h' ih =>
        intro r hne hr u hu_nin hu0
        cases r with
        | nil => exact False.elim (hne rfl)
        | cons c₀ rs =>
            obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover hu0
            rw [ternParent_subEmbed c j hu0]; split_ifs with hj0
            · intro hm; rw [ternSubtreeVerts, Finset.mem_image] at hm; obtain ⟨k, _, hk⟩ := hm
              have hv := congrArg Fin.val hk; dsimp [ternEmbedAddr, ternSubEmbed] at hv; omega
            · by_cases hcc : c = c₀
              · subst hcc
                cases rs with
                | nil =>
                    exfalso; apply hu_nin; rw [ternSubtreeVerts, Finset.mem_image]
                    exact ⟨castSubFin (by simp) j, Finset.mem_univ _,
                      congrArg (ternSubEmbed h' c) (by rw [ternEmbedAddr_nil]; exact Fin.ext rfl)⟩
                | cons c₁ rs' =>
                    have hj_nin : j ∉ ternSubtreeVerts h' (c₁ :: rs')
                        (by simp only [List.length_cons] at hr ⊢; omega) := by
                      intro hm; apply hu_nin
                      rw [ternSubtreeVerts, Finset.mem_image] at hm ⊢; obtain ⟨k, _, hk⟩ := hm
                      refine ⟨castSubFin (by simp) k, Finset.mem_univ _, ?_⟩
                      dsimp [ternEmbedAddr]; rw [← hk]; congr 1
                    have hp_nin := ih (c₁ :: rs') (List.cons_ne_nil _ _) _ j hj_nin hj0
                    intro hm; apply hp_nin
                    rw [ternSubtreeVerts, Finset.mem_image] at hm ⊢; obtain ⟨k, _, hk⟩ := hm
                    refine ⟨castSubFin (by simp) k, Finset.mem_univ _, ?_⟩
                    dsimp [ternEmbedAddr] at hk; rw [← ternSubEmbed_inj h' c hk]
              · intro hm; rw [ternSubtreeVerts, Finset.mem_image] at hm; obtain ⟨k, _, hk⟩ := hm
                exact ternSubEmbed_disjoint hcc (ternParent j hj0) _ hk.symm
  exact completeTernary_isConnectedOn h (Finset.univ \ ternSubtreeVerts h r hr)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩)
    (fun u huS hu0 => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, hcl h r hne hr u (Finset.mem_sdiff.mp huS).2 hu0⟩)

/-- **Definition 4 (`ocCount` & `IsMinimalLackingSeq`):**
Number of vertices occupied by `V` inside the subtree addressed by `r`. -/
def ocCount {H : SGraph} (h : Nat) (V : Finset (Fin (ternSize h * H.numV)))
    (r : List (Fin 3)) (hr : r.length ≤ h) : Nat :=
  (ocSet (completeTernary h) H V ∩ ternSubtreeVerts h r hr).card

private theorem ocCount_step_sum {H : SGraph} {h : Nat}
    (V : Finset (Fin (ternSize h * H.numV))) (r : List (Fin 3)) (hlt : r.length < h) :
    ocCount h V r (Nat.le_of_lt hlt) ≤
      1 + ocCount h V (r ++ [0]) (by simp; omega) +
        ocCount h V (r ++ [1]) (by simp; omega) +
        ocCount h V (r ++ [2]) (by simp; omega) := by
  have hp := ternSubtreeVerts_partition h r hlt; dsimp only [ocCount]; rw [hp.2.2]
  set S₀ := ternSubtreeVerts h (r ++ [0]) (by simp; omega)
  set S₁ := ternSubtreeVerts h (r ++ [1]) (by simp; omega)
  set S₂ := ternSubtreeVerts h (r ++ [2]) (by simp; omega)
  set rt := ternEmbedAddr h r (Nat.le_of_lt hlt) ⟨0, ternSize_pos _⟩
  set O := ocSet (completeTernary h) H V
  have hsplit : O ∩ insert rt (S₀ ∪ S₁ ∪ S₂) ⊆ insert rt ((O ∩ S₀) ∪ (O ∩ S₁) ∪ (O ∩ S₂)) := by
    intro u hu; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_union] at hu
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter]
    rcases hu.2 with rfl | ((h0 | h1) | h2) <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl (Or.inl ⟨hu.1, h0⟩)) |
        exact Or.inr (Or.inl (Or.inr ⟨hu.1, h1⟩)) | exact Or.inr (Or.inr ⟨hu.1, h2⟩)
  have h1 := Finset.card_le_card hsplit
  have h2 := Finset.card_insert_le rt ((O ∩ S₀) ∪ (O ∩ S₁) ∪ (O ∩ S₂))
  have h3 := Finset.card_union_le ((O ∩ S₀) ∪ (O ∩ S₁)) (O ∩ S₂)
  have h4 := Finset.card_union_le (O ∩ S₀) (O ∩ S₁); omega

-- Pick the largest immediate child subtree of `r` w.r.t. `ocCount`, and build the full greedy
-- descent path of length `h` (`Definition 4`).
private noncomputable def maxChildChoice {H : SGraph} {h : Nat}
    (V : Finset (Fin (ternSize h * H.numV))) (r : List (Fin 3)) (hlt : r.length < h) : Fin 3 :=
  let c0 := ocCount h V (r ++ [0]) (by simp; omega)
  let c1 := ocCount h V (r ++ [1]) (by simp; omega)
  let c2 := ocCount h V (r ++ [2]) (by simp; omega)
  if c0 ≥ c1 ∧ c0 ≥ c2 then 0 else if c1 ≥ c2 then 1 else 2

private theorem maxChildChoice_spec {H : SGraph} {h : Nat}
    (V : Finset (Fin (ternSize h * H.numV))) (r : List (Fin 3)) (hlt : r.length < h) :
    let c := maxChildChoice V r hlt
    (∀ c' : Fin 3,
      ocCount h V (r ++ [c']) (by simp; omega) ≤ ocCount h V (r ++ [c]) (by simp; omega)) ∧
    ocCount h V r (Nat.le_of_lt hlt) ≤
      1 + 3 * ocCount h V (r ++ [c]) (by simp; omega) := by
  dsimp only [maxChildChoice]
  have hsum := ocCount_step_sum V r hlt
  split_ifs with h0 h1
  · refine ⟨fun c' => by fin_cases c' <;> simp [h0.1, h0.2], by omega⟩
  · refine ⟨fun c' => by fin_cases c' <;> simp <;> omega, by omega⟩
  · refine ⟨fun c' => by fin_cases c' <;> simp <;> omega, by omega⟩

private noncomputable def greedyPath {H : SGraph} {h : Nat}
    (V : Finset (Fin (ternSize h * H.numV))) :
    (k : Nat) → k ≤ h → { r : List (Fin 3) // r.length = k }
  | 0, _ => ⟨[], rfl⟩
  | k + 1, hk =>
      let prev := greedyPath V k (Nat.le_of_lt hk)
      let c := maxChildChoice V prev.1 (by rw [prev.2]; omega)
      ⟨prev.1 ++ [c], by simp [prev.2]⟩

/-- **Lemmas 4, 5, & 6 (`exists_minimal_lacking_p`):**
When `p < |ocSet T H V|` and `ocSet T H V ⊂ Finset.univ`, there exists a proper subtree `r ≠ []`
(`r.length ≤ h`) such that:
- `ocCount h V [] - ocCount h V r ≥ p` (Definition 4),
- `3 * ocCount h V r + p ≥ ocCount h V []` (`Lemma 5`), and
- `(Finset.univ \ ternSubtreeVerts h r _) \ ocSet (completeTernary h) H V` is nonempty
  (`Lemma 6`: `OC(T \ T_q, V*) ⊂ V(T \ T_q)`). -/
theorem lemmas4_5_6_minimal_lacking_p {H : SGraph} {h p : Nat} (hp : 1 ≤ p)
    (V : Finset (Fin (ternSize h * H.numV)))
    (hoc_gt : p < (ocSet (completeTernary h) H V).card)
    (hoc_sub : ocSet (completeTernary h) H V ⊂ Finset.univ) :
    ∃ (r : List (Fin 3)) (hr : r.length ≤ h),
      r ≠ [] ∧
      p ≤ (ocSet (completeTernary h) H V).card - ocCount h V r hr ∧
      (ocSet (completeTernary h) H V).card ≤ 3 * ocCount h V r hr + p ∧
      ((Finset.univ \ ternSubtreeVerts h r hr) \ ocSet (completeTernary h) H V).Nonempty := by
  classical
  have hoc_root : ocCount h V [] (Nat.zero_le h) = (ocSet (completeTernary h) H V).card := by
    have hsub : ternSubtreeVerts h [] (Nat.zero_le h) = Finset.univ := by
      ext u; simp [ternSubtreeVerts]
    dsimp [ocCount]; rw [hsub, Finset.inter_univ]
  have hleaf_le : ∀ (hr : (greedyPath V h (Nat.le_refl h)).1.length ≤ h),
      ocCount h V (greedyPath V h (Nat.le_refl h)).1 hr ≤ 1 := fun hr => by
    dsimp only [ocCount]
    have hc : (ternSubtreeVerts h (greedyPath V h (Nat.le_refl h)).1 hr).card = 1 := by
      rw [ternSubtreeVerts_card, (greedyPath V h (Nat.le_refl h)).2, Nat.sub_self]; rfl
    exact Nat.le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
  let P_lacking : Nat → Prop := fun k =>
    ∃ hk : k ≤ h, p ≤ (ocSet (completeTernary h) H V).card -
      ocCount h V (greedyPath V k hk).1 (by rw [(greedyPath V k hk).2]; exact hk)
  have hex_P : ∃ k, P_lacking k := ⟨h, Nat.le_refl h, by
    have hl := hleaf_le (by rw [(greedyPath V h (Nat.le_refl h)).2]); omega⟩
  generalize hk₀_def : @Nat.find P_lacking (Classical.decPred _) hex_P = k₀
  have hk₀_spec : P_lacking k₀ := hk₀_def ▸ @Nat.find_spec P_lacking (Classical.decPred _) hex_P
  obtain ⟨hk₀, hlack₀⟩ := hk₀_spec
  have hk₀_pos : 0 < k₀ := by
    by_contra h0; have heq : k₀ = 0 := by omega
    subst heq; dsimp only [greedyPath] at hlack₀; rw [hoc_root, Nat.sub_self] at hlack₀; omega
  let k_prev := k₀ - 1
  have hk_prev : k_prev < k₀ := by omega
  have hnot_prev : ¬ P_lacking k_prev :=
    @Nat.find_min P_lacking (Classical.decPred _) hex_P k_prev (hk₀_def ▸ hk_prev)
  have hk_prev_le : k_prev ≤ h := by omega
  have hprev_lt : (ocSet (completeTernary h) H V).card -
      ocCount h V (greedyPath V k_prev hk_prev_le).1
        (by rw [(greedyPath V k_prev hk_prev_le).2]; exact hk_prev_le) < p := by
    by_contra hge; exact hnot_prev ⟨hk_prev_le, Nat.le_of_not_lt hge⟩
  have hgp_step : ∀ (a b : Nat) (h_eq : b = a + 1) (hb : b ≤ h),
      (greedyPath V b hb).1 = (greedyPath V a (by omega)).1 ++
        [maxChildChoice V (greedyPath V a (by omega)).1 (by rw [(greedyPath V a (by omega)).2]; omega)] := by
    rintro a _ rfl hb; rfl
  let r₀ := (greedyPath V k₀ hk₀).1
  have hr₀_len : r₀.length = k₀ := (greedyPath V k₀ hk₀).2
  have hr₀_ne : r₀ ≠ [] := fun he => by rw [he, List.length_nil] at hr₀_len; omega
  have hr₀_eq := hgp_step k_prev k₀ (by omega) hk₀
  have hstep := maxChildChoice_spec V (greedyPath V k_prev hk_prev_le).1
    (by rw [(greedyPath V k_prev hk_prev_le).2]; omega)
  have hlem5 : (ocSet (completeTernary h) H V).card ≤
      3 * ocCount h V r₀ (by rw [hr₀_len]; exact hk₀) + p := by
    have h1 := hstep.2
    have h2 : ocCount h V r₀ (by rw [hr₀_len]; exact hk₀) =
        ocCount h V ((greedyPath V k_prev hk_prev_le).1 ++
          [maxChildChoice V (greedyPath V k_prev hk_prev_le).1
            (by rw [(greedyPath V k_prev hk_prev_le).2]; omega)])
          (by simp [(greedyPath V k_prev hk_prev_le).2]; omega) := by congr 1
    omega
  have hlem6 : ((Finset.univ \ ternSubtreeVerts h r₀ (by rw [hr₀_len]; exact hk₀)) \
      ocSet (completeTernary h) H V).Nonempty := by
    have h1_le : 1 ≤ h := by omega
    let r₁ := (greedyPath V 1 h1_le).1
    have hr₁_len : r₁.length = 1 := (greedyPath V 1 h1_le).2
    have hr₁_le : r₁.length ≤ h := by rw [hr₁_len]; exact h1_le
    have hr₁_sub : ternSubtreeVerts h r₀ (by rw [hr₀_len]; exact hk₀) ⊆
        ternSubtreeVerts h r₁ hr₁_le := by
      have hprefix : ∀ (a b : Nat) (ha : a ≤ b) (hb : b ≤ h),
          ternSubtreeVerts h (greedyPath V b hb).1 (by rw [(greedyPath V b hb).2]; exact hb) ⊆
          ternSubtreeVerts h (greedyPath V a (Nat.le_trans ha hb)).1
            (by rw [(greedyPath V a _).2]; exact Nat.le_trans ha hb) := by
        intro a b ha hb
        induction ha with
        | refl => exact Finset.Subset.refl _
        | @step m hm ih =>
            intro w hw; apply ih (Nat.le_trans (Nat.le_succ m) hb)
            rw [ternSubtreeVerts, Finset.mem_image] at hw ⊢; obtain ⟨j, _, hj⟩ := hw
            let r_m := (greedyPath V m (Nat.le_trans (Nat.le_succ m) hb)).1
            let c_m := maxChildChoice V r_m (by rw [(greedyPath V m _).2]; omega)
            have hj' : ternEmbedAddr h (r_m ++ [c_m]) (by simp [r_m, (greedyPath V m _).2]; omega)
                (castSubFin (by simp [r_m, greedyPath, (greedyPath V m _).2]) j) = w := by
              rw [← hj]; congr 1
            rw [ternEmbedAddr_append_single] at hj'
            exact ⟨_, Finset.mem_univ _, hj'⟩
      exact hprefix 1 k₀ hk₀_pos hk₀
    have h_not_full : ((Finset.univ \ ternSubtreeVerts h r₁ hr₁_le) \
        ocSet (completeTernary h) H V).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hcov_comp : Finset.univ \ ternSubtreeVerts h r₁ hr₁_le ⊆
          ocSet (completeTernary h) H V := fun u hu => by
        by_contra hni
        have : u ∈ (Finset.univ \ ternSubtreeVerts h r₁ hr₁_le) \ ocSet (completeTernary h) H V :=
          Finset.mem_sdiff.mpr ⟨hu, hni⟩
        rw [hem] at this; cases this
      let c₁ := maxChildChoice V [] (by simp; omega)
      have hr₁_eq : r₁ = [c₁] := rfl
      obtain ⟨c', hc'ne⟩ : ∃ c' : Fin 3, c' ≠ c₁ :=
        if h0 : c₁.1 = 0 then ⟨1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
        else ⟨0, fun e => h0 (congrArg Fin.val e.symm)⟩
      have hc'_disj : Disjoint (ternSubtreeVerts h [c'] (by simp; omega))
          (ternSubtreeVerts h r₁ hr₁_le) := by
        simpa only [List.nil_append, hr₁_eq] using
          (ternSubtreeVerts_partition h [] h1_le).2.1 c' c₁ hc'ne
      have hc'_full : ternSubtreeVerts h [c'] (by simp; omega) ⊆ ocSet (completeTernary h) H V :=
        fun u hu => hcov_comp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hc'_disj hu⟩)
      have hoc_c' : ocCount h V [c'] (by simp; omega) = ternSize (h - 1) := by
        dsimp only [ocCount]; rw [Finset.inter_eq_right.mpr hc'_full, ternSubtreeVerts_card]; rfl
      have hmax₁ := (maxChildChoice_spec V [] (by simp; omega)).1 c'
      have hcard_r1 : (ternSubtreeVerts h r₁ hr₁_le).card = ternSize (h - 1) := by
        rw [ternSubtreeVerts_card, hr₁_len]
      have hoc_r1_eq : (ocSet (completeTernary h) H V ∩ ternSubtreeVerts h r₁ hr₁_le).card =
          ocCount h V ([] ++ [maxChildChoice V [] (by simp; omega)]) (by simp; omega) := rfl
      have hr1_sub_oc : ternSubtreeVerts h r₁ hr₁_le ⊆ ocSet (completeTernary h) H V := by
        have hdiff := Finset.card_sdiff_add_card_inter (ternSubtreeVerts h r₁ hr₁_le)
          (ocSet (completeTernary h) H V)
        rw [Finset.inter_comm] at hdiff
        dsimp only [ocCount] at hoc_c' hoc_r1_eq hmax₁
        have hmax₁' : (ocSet (completeTernary h) H V ∩ ternSubtreeVerts h [c'] (by simp; omega)).card ≤
            (ocSet (completeTernary h) H V ∩ ternSubtreeVerts h r₁ hr₁_le).card := by
          rw [hoc_r1_eq]; exact hmax₁
        have h0_sdiff : (ternSubtreeVerts h r₁ hr₁_le \ ocSet (completeTernary h) H V).card = 0 := by omega
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0_sdiff; exact h0_sdiff
      exact hoc_sub.not_subset fun u _ =>
        if hu : u ∈ ternSubtreeVerts h r₁ hr₁_le then hr1_sub_oc hu
        else hcov_comp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)
    obtain ⟨u, hu⟩ := h_not_full; rw [Finset.mem_sdiff, Finset.mem_sdiff] at hu
    exact ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨hu.1.1, fun hmem => hu.1.2 (hr₁_sub hmem)⟩, hu.2⟩⟩
  exact ⟨r₀, (by rw [hr₀_len]; exact hk₀), hr₀_ne, hlack₀, hlem5, hlem6⟩

/-- **Theorem 1 (`theorem1_completeTernary_witnessing`):**
For any complete ternary tree `T` of height `h`, connected `H` with `|V(H)| ≥ 2p` (`p ≥ 1`),
and `V ⊆ V(T(H))` with `|ocSet T H V| ≥ p`, every permutation `SV` of `V` has a witnessing
matching of size at least `p * ((tr(|ocSet T H V|) - tr p) / 2)`. -/
theorem theorem1_completeTernary_witnessing {H : SGraph} {p : Nat} (hp : 1 ≤ p)
    (hHconn : H.IsConnected) (hHcard : 2 * p ≤ H.numV) :
    ∀ (m : Nat) (h : Nat) (V : Finset (Fin (ternSize h * H.numV)))
      (SV : List (Fin (ternSize h * H.numV))),
      (ocSet (completeTernary h) H V).card = m →
      p ≤ m →
      IsPermList V SV →
      ∃ M : List (Fin (ternSize h * H.numV) × Fin (ternSize h * H.numV)),
        IsWitnessingMatching (ternProd (completeTernary h) H) V SV M ∧
        p * ((tr m - tr p) / 2) ≤ M.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro h V SV hm_eq hm_ge hSV
      have hHpos : 0 < H.numV := by omega
      by_cases hx0 : tr m - tr p < 2
      · have hdiv0 : (tr m - tr p) / 2 = 0 := Nat.div_eq_of_lt hx0
        rw [hdiv0, Nat.mul_zero]
        exact ⟨[], ⟨0, Nat.zero_le _, isMatching_nil _, (fun _ h => by cases h)⟩, Nat.zero_le _⟩
      · have hx2 : 2 ≤ tr m - tr p := by omega
        have hm_gt : p < m := by
          by_contra hle
          have heq : m = p := by omega
          subst heq; omega
        by_cases hfull : ocSet (completeTernary h) H V = Finset.univ
        · have hp_h : p ≤ ternSize h := by
            have hc : (ocSet (completeTernary h) H V).card = ternSize h := by
              rw [hfull, Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨t, M, ht, hM, hlen, _, _, _⟩ := lemma3_completeTernary_witnessing hp
            hHconn hHcard h hp_h V SV (by rw [hfull]) hSV
          refine ⟨M, ⟨t, ht, hM⟩, Nat.le_trans (Nat.mul_le_mul_left p ?_) hlen⟩
          have heq_h : tr m = h := by
            have hc : m = ternSize h := by
              rw [← hm_eq, hfull, Finset.card_univ, Fintype.card_fin]
            rw [hc, tr_ternSize]
          rw [← heq_h]
          exact Nat.div_le_self _ _
        · have hoc_ssub : ocSet (completeTernary h) H V ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hfull⟩
          by_cases hx4 : tr m - tr p < 4
          · have hdiv1 : (tr m - tr p) / 2 = 1 := by omega
            rw [hdiv1, Nat.mul_one]
            have huniv_diff : (Finset.univ \ ocSet (completeTernary h) H V).Nonempty := by
              by_contra hem
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
              exact hfull (Finset.Subset.antisymm (Finset.subset_univ _) hem)
            obtain ⟨M, hM, hlen, _⟩ := lemma7_tree_prod_incomplete_matching hp Finset.univ
              (completeTernary_isConnected h) hHconn (Nat.le_trans (by omega : p ≤ 2 * p) hHcard) V
              (by simpa [Finset.inter_univ, hm_eq] using hm_ge) huniv_diff
            refine ⟨M, ⟨0, Nat.zero_le _, hM.1, fun e he => ?_⟩, hlen⟩
            have hde := hM.2 e he
            have htake0 : (SV.take 0).toFinset = ∅ := rfl
            have hdrop0 : (SV.drop 0).toFinset = V := by ext z; simp [hSV.2 z]
            rw [htake0, hdrop0]
            have hrole_sw : ∀ z, roleOf (∅ : Finset (Fin (ternSize h * H.numV))) V z =
                match roleOf V ∅ z with | .inV1 => .inV2 | .inV2 => .inV1 | .outV => .outV := fun z => by
              by_cases hz : z ∈ V
              · rw [roleOf_inV1 hz, roleOf_inV2 (Finset.disjoint_empty_left V) hz]
              · rw [roleOf_outV hz (Finset.notMem_empty _), roleOf_outV (Finset.notMem_empty _) hz]
            rw [hrole_sw e.1, hrole_sw e.2]
            intro eq; apply hde
            cases h1 : roleOf V ∅ e.1 <;> cases h2 : roleOf V ∅ e.2 <;> simp_all
          · have hx_ge4 : 4 ≤ tr m - tr p := by omega
            obtain ⟨r, hr_le, hr_ne, hlack, hlem5, hlem6⟩ :=
              lemmas4_5_6_minimal_lacking_p hp V (hm_eq ▸ hm_gt) hoc_ssub
            let h_q := h - r.length
            let f := ternEmbedAddr h r hr_le
            have hf_inj : Function.Injective f := ternEmbedAddr_inj h r hr_le
            have hf_adj : ∀ u v, ternAdj h (f u) (f v) = ternAdj h_q u v :=
              ternEmbedAddr_adj h r hr_le
            let S_q := ternSubtreeVerts h r hr_le
            let S_comp := Finset.univ \ S_q
            have hS_comp_conn := ternSubtreeVerts_compl_connected h r hr_ne hr_le
            let P_q := prodFinset (completeTernary h) H S_q
            let P_comp := prodFinset (completeTernary h) H S_comp
            have hoc_comp_ge : p ≤ (ocSet (completeTernary h) H V ∩
                (Finset.univ \ ternSubtreeVerts h r hr_le)).card := by
              have hdisj_oc : Disjoint (ocSet (completeTernary h) H V ∩ S_q)
                  (ocSet (completeTernary h) H V ∩ S_comp) :=
                Finset.disjoint_left.mpr fun u h1 h2 =>
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
              have hunion_oc : (ocSet (completeTernary h) H V ∩ S_q) ∪
                  (ocSet (completeTernary h) H V ∩ S_comp) = ocSet (completeTernary h) H V := by
                ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
                  Finset.mem_univ, true_and, S_comp]; tauto
              have hc := Finset.card_union_of_disjoint hdisj_oc
              rw [hunion_oc] at hc
              dsimp only [ocCount] at hlack hlem5
              dsimp only [S_q, S_comp] at hc ⊢
              omega
            obtain ⟨M', hM', hlen', hloc'⟩ := @lemma7_tree_prod_incomplete_matching
              (completeTernary h) H p hp (Finset.univ \ ternSubtreeVerts h r hr_le)
              hS_comp_conn hHconn (Nat.le_trans (by omega : p ≤ 2 * p) hHcard) V hoc_comp_ge hlem6
            -- Now apply IH on `T_q`!
            let m_q := ocCount h V r hr_le
            have hm_q_lt : m_q < m := by
              have hc := Finset.card_le_card (Finset.inter_subset_left :
                ocSet (completeTernary h) H V ∩ S_q ⊆ ocSet (completeTernary h) H V)
              change m_q ≤ (ocSet (completeTernary h) H V).card at hc
              omega
            have hm_q_ge : p ≤ m_q := by
              have htr_m : ternSize (tr m) ≤ m := (tr_spec (by omega)).1
              have htr_p : p < ternSize (tr p + 1) := (tr_spec hp).2
              have hpow_step : 27 * ternSize (tr p + 1) ≤ ternSize (tr m) := by
                have hmon : ternSize (tr p + 1 + 3) ≤ ternSize (tr m) :=
                  ternSize_mono (by omega)
                have hexp : ternSize (tr p + 1 + 3) = 1 + 3 * (1 + 3 * (1 + 3 * ternSize (tr p + 1))) := by
                  simp [ternSize]
                omega
              have hm_big : 27 * p ≤ m := by omega
              omega
            let V_q : Finset (Fin (ternSize h_q * H.numV)) :=
              Finset.univ.filter fun z => liftVert f hHpos z ∈ V
            have hoc_q_eq : (ocSet (completeTernary h_q) H V_q).card = m_q := by
              have heq : (ocSet (completeTernary h) H V ∩ S_q) =
                  (ocSet (completeTernary h_q) H V_q).image f := by
                ext u
                rw [Finset.mem_inter, mem_ocSet, Finset.mem_image]
                simp only [S_q, ternSubtreeVerts, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨i, hi⟩, ⟨j, rfl⟩⟩
                  refine ⟨j, ?_, rfl⟩
                  rw [mem_ocSet]
                  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    change liftVert f hHpos (packVert _ _ j i) ∈ V
                    simpa [liftVert] using hi⟩⟩
                · rintro ⟨j, hj, rfl⟩
                  rw [mem_ocSet] at hj
                  obtain ⟨i, hi⟩ := hj
                  refine ⟨⟨i, ?_⟩, ⟨j, rfl⟩⟩
                  have hi' := (Finset.mem_filter.mp hi).2
                  change liftVert f hHpos (packVert _ _ j i) ∈ V at hi'
                  simpa [liftVert] using hi'
              dsimp only [m_q, ocCount, S_q]
              rw [heq, Finset.card_image_of_injective _ hf_inj]
            let SV_q := subPermList hHpos f SV
            have hSV_q_perm := subPermList_isPermList hHpos f hf_inj V SV hSV
            obtain ⟨M_q, ⟨t_q, ht_q, hMq_diff⟩, hlen_q⟩ :=
              ih m_q hm_q_lt h_q V_q SV_q hoc_q_eq hm_q_ge hSV_q_perm
            have ht_q_raw : t_q ≤ (subPermRaw f SV).length := by
              simpa only [SV_q, subPermList_length] using ht_q
            let t_glob :=
              if ht0 : t_q = 0 then 0
              else SV.idxOf ((subPermRaw f SV).get ⟨t_q - 1, by omega⟩) + 1
            have ht_glob_le : t_glob ≤ SV.length := by
              dsimp only [t_glob]; split_ifs with ht0
              · exact Nat.zero_le _
              · have hmem : (subPermRaw f SV).get ⟨t_q - 1, by omega⟩ ∈ subPermRaw f SV := by
                  rw [List.get_eq_getElem]; exact List.getElem_mem (l := subPermRaw f SV) (n := t_q - 1) (by omega)
                exact List.idxOf_lt_length_iff.mpr (List.mem_filter.mp hmem).1
            let SV₁ := (SV.take t_glob).toFinset; let SV₂ := (SV.drop t_glob).toFinset
            obtain ⟨hdisjSV, hunionSV⟩ := isPermList_take_drop_split hSV t_glob
            let M_q_lift := liftMatching hHpos f M_q
            have hMq_lift_spec := liftMatching_spec hHpos f hf_inj hf_adj M_q hMq_diff.1
            obtain ⟨hdisj_q, hunion_q⟩ := isPermList_take_drop_split hSV_q_perm t_q
            have h1_q := subPerm_take_lift hHpos f hSV (t_glob := t_glob) ht_q (by
              by_cases ht0 : t_q = 0
              · exact Or.inl ht0
              · refine Or.inr fun hlt => ?_
                simp only [t_glob, ht0, ↓reduceDIte]; exact Nat.lt_succ_self _)
            have h2_q := subPerm_drop_lift hHpos f hSV (t_glob := t_glob) ht_q (by
              by_cases ht0 : t_q = 0
              · left; simp only [t_glob, ht0, ↓reduceDIte]
              · right; refine ⟨Nat.pos_of_ne_zero ht0, fun hlt => ?_⟩
                simp only [t_glob, ht0, ↓reduceDIte]; exact Nat.le_refl _)
            have hdiff_q := liftMatching_role_of_subset hHpos f hf_inj V SV₁ SV₂ V_q _ _
              (fun z => by simp [V_q]) hunion_q hdisj_q h1_q h2_q hdisjSV hunionSV M_q hMq_diff.2
            have hdiff_M' : ∀ e ∈ M', roleOf SV₁ SV₂ e.1 ≠ roleOf SV₁ SV₂ e.2 := fun e he => by
              have hde := hM'.2 e he
              have hsw : ∀ z, roleOf SV₁ SV₂ z = .outV ↔ roleOf V ∅ z = .outV := fun z => by
                by_cases hz : z ∈ V
                · rcases Finset.mem_union.mp (hunionSV ▸ hz) with h1 | h2
                  · rw [roleOf_inV1 h1, roleOf_inV1 hz]
                  · rw [roleOf_inV2 hdisjSV h2, roleOf_inV1 hz]; simp
                · rw [roleOf_outV (fun h => hz (hunionSV ▸ Finset.mem_union_left _ h))
                      (fun h => hz (hunionSV ▸ Finset.mem_union_right _ h)),
                    roleOf_outV hz (Finset.notMem_empty _)]
              intro eq; apply hde
              by_cases h1 : roleOf V ∅ e.1 = .outV <;> by_cases h2 : roleOf V ∅ e.2 = .outV
              · rw [h1, h2]
              · exfalso; exact absurd ((hsw e.1).mpr h1) (eq ▸ fun c => h2 ((hsw e.2).mp c))
              · exfalso; exact absurd ((hsw e.2).mpr h2) (eq.symm ▸ fun c => h1 ((hsw e.1).mp c))
              · rw [roleOf_inV1 (by by_contra hnv; exact h1 (roleOf_outV hnv (Finset.notMem_empty _))),
                  roleOf_inV1 (by by_contra hnv; exact h2 (roleOf_outV hnv (Finset.notMem_empty _)))]
            have hdisj_comb : ∀ e₁ ∈ M_q_lift, ∀ e₂ ∈ M',
                e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := fun e₁ he₁ e₂ he₂ => by
              obtain ⟨p0, _, rfl⟩ := List.mem_map.mp he₁
              have hxP : liftVert f hHpos p0.1 ∈ P_q := (mem_prodFinset_image_iff hHpos f (liftVert f hHpos p0.1)).mpr
                ⟨vertFst hHpos p0.1, by dsimp [liftVert]; rw [vertFst_packVert]⟩
              have hyP : liftVert f hHpos p0.2 ∈ P_q := (mem_prodFinset_image_iff hHpos f (liftVert f hHpos p0.2)).mpr
                ⟨vertFst hHpos p0.2, by dsimp [liftVert]; rw [vertFst_packVert]⟩
              have hl2 : e₂.1 ∈ P_comp ∧ e₂.2 ∈ P_comp := by
                have h := hloc' e₂ he₂; simpa only [P_comp, S_comp, S_q] using h
              have hdisj_P : ∀ w₁ ∈ P_q, ∀ w₂ ∈ P_comp, w₁ ≠ w₂ := fun w₁ hw1 w₂ hw2 heq => by
                subst heq; obtain ⟨u₁, hu₁, _, rfl⟩ := mem_prodFinset.mp hw1
                obtain ⟨u₂, hu₂, _, h2eq⟩ := mem_prodFinset.mp hw2
                obtain ⟨rfl, _⟩ := packVert_inj hHpos h2eq
                exact (Finset.mem_sdiff.mp hu₂).2 hu₁
              have h1P : (canonEdge (liftVert f hHpos p0.1) (liftVert f hHpos p0.2)).1 ∈ P_q := by
                dsimp [canonEdge]; split_ifs <;> assumption
              have h2P : (canonEdge (liftVert f hHpos p0.1) (liftVert f hHpos p0.2)).2 ∈ P_q := by
                dsimp [canonEdge]; split_ifs <;> assumption
              exact ⟨hdisj_P _ h1P _ hl2.1, hdisj_P _ h1P _ hl2.2,
                hdisj_P _ h2P _ hl2.1, hdisj_P _ h2P _ hl2.2⟩
            have hy_ge : tr m - 2 ≤ tr m_q := by
              have hx_ge2 : 2 ≤ tr m := by omega
              have hts2 : ternSize (tr m - 2) ≤ m_q := by
                have heq : tr m = (tr m - 2) + 2 := by omega
                have hadd2 := ternSize_add_two (tr m - 2); rw [← heq] at hadd2
                have htrm := (tr_spec (by omega : 1 ≤ m)).1
                omega
              have hmono := tr_mono (ternSize_pos _) hts2; rwa [tr_ternSize] at hmono
            refine ⟨M_q_lift ++ M', ⟨t_glob, ht_glob_le,
              hMq_lift_spec.1.append hM'.1 hdisj_comb,
              fun e he => (List.mem_append.mp he).elim (hdiff_q e) (hdiff_M' e)⟩, ?_⟩
            rw [List.length_append, hMq_lift_spec.2]
            have hmul_le : p * ((tr m - tr p) / 2) ≤ p * ((tr m_q - tr p) / 2) + p := by
              calc p * ((tr m - tr p) / 2)
                  ≤ p * ((tr m_q - tr p) / 2 + 1) := Nat.mul_le_mul_left p (by omega)
                _ = p * ((tr m_q - tr p) / 2) + p := by rw [Nat.mul_add, Nat.mul_one]
            omega

/-- Explicit constant `c₀ = 8` for `Theorem 2`. -/
def pmwMinK : Nat := 8

/-- Explicit exponent `c₁ = 5` for `Theorem 2` (`|V| ≥ k ^ 5`). -/
def pmwMinVExp : Nat := 5

/-- Explicit divisor `c₂ = 180` for `Theorem 2` (`pmw ≥ k * Nat.log 2 |V| / 180`). -/
def pmwDivisor : Nat := 180

/-- **Theorem 2 (`theorem2_bounded_tw_partialMatchingWidth`):**
For every `k ≥ 8` (`c₀ = 8`), `h : Nat`, and `V ⊆ V(razgonGraph k h)` with `|V| ≥ k ^ 5`
(`c₁ = 5`), `razgonGraph k h` has:
1. Treewidth `≤ 4 * (k / 4) - 1 ≤ k - 1` (`HasTreeWidth ≤ k - 1`) and max-degree `≤ 6 ≤ 7`;
2. Partial matching width at least `k * Nat.log 2 V.card / 180` (`c₂ = 180`). -/
theorem theorem2_bounded_tw_partialMatchingWidth {k h : Nat} (hk : pmwMinK ≤ k)
    (V : Finset (Fin (razgonGraph k h).numV)) (hV : k ^ pmwMinVExp ≤ V.card) :
    HasTreeWidth (razgonGraph k h).toHypergraph (k - 1) ∧
    (razgonGraph k h).HasMaxDeg 6 ∧
    k * Nat.log 2 V.card / pmwDivisor ≤ partialMatchingWidth (razgonGraph k h) V := by
  refine ⟨(razgonGraph_treeWidth_le (by dsimp [pmwMinK] at hk; omega)).1,
    razgonGraph_maxDeg_le_six k h, ?_⟩
  dsimp only [pmwMinVExp] at hV
  let p := k / 4
  have hp : 2 ≤ p := by dsimp [p, pmwMinK] at hk ⊢; omega
  have hp1 : 1 ≤ p := by omega
  have hkp : k ≤ 6 * p := by dsimp [p, pmwMinK] at hk ⊢; omega
  have h4p : 4 * p ≤ k := by dsimp [p]; omega
  let m := 2 * p
  have hm : 0 < m := by omega
  have hm_ge : 2 * p ≤ (pathGraph m).numV := by simp [m]
  have hHconn : (pathGraph m).IsConnected := pathGraph_isConnected (by omega)
  have hV_le_oc : V.card ≤ m * (ocSet (completeTernary h) (pathGraph m) V).card := by
    have hsub : V ⊆ prodFinset (completeTernary h) (pathGraph m)
        (ocSet (completeTernary h) (pathGraph m) V) := fun w hw => by
      rw [mem_prodFinset]
      refine ⟨vertFst hm w, mem_ocSet.mpr ⟨vertSnd hm w, ?_⟩, vertSnd hm w,
        (packVert_vertFst_vertSnd hm w).symm⟩
      rwa [packVert_vertFst_vertSnd hm w]
    have hle := Finset.card_le_card hsub
    rw [prodFinset_card hm, mul_comm] at hle
    exact hle
  let A := (V.card + m - 1) / m
  have hV_ge_85 : 8 ^ 5 ≤ V.card := Nat.le_trans (Nat.pow_le_pow_left hk 5) hV
  have hV_pos : 1 ≤ V.card := by omega
  have hA_ge_1 : 1 ≤ A := Nat.div_pos (by omega) hm
  have hV_le_Am : V.card ≤ A * m := by
    dsimp [A]
    have h1 := Nat.div_add_mod (V.card + m - 1) m
    have hmod : (V.card + m - 1) % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  have hA_le_oc : A ≤ (ocSet (completeTernary h) (pathGraph m) V).card := by
    dsimp [A]
    have h1 : V.card + m - 1 < m * ((ocSet (completeTernary h) (pathGraph m) V).card + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : (V.card + m - 1) / m < (ocSet (completeTernary h) (pathGraph m) V).card + 1 :=
      Nat.div_lt_of_lt_mul h1
    omega
  have hoc_ge_p : p ≤ (ocSet (completeTernary h) (pathGraph m) V).card := by
    have hp4 : 1024 * p ^ 5 ≤ V.card := by
      have h4p5 : (4 * p) ^ 5 ≤ k ^ 5 := Nat.pow_le_pow_left h4p 5
      have h1024 : (4 * p) ^ 5 = 1024 * p ^ 5 := by ring
      omega
    have hpm : 512 * p ^ 4 * m ≤ V.card := by
      have heq : 512 * p ^ 4 * m = 1024 * p ^ 5 := by dsimp [m]; ring
      omega
    have hA_p : 512 * p ^ 4 ≤ A := (Nat.le_div_iff_mul_le hm).mpr (by omega)
    have h512 : p ≤ 512 * p ^ 4 := by
      have : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp1
      nlinarith
    omega
  have hlog3_lower : 5 + 2 * Nat.log 3 (2 * p ^ 2) ≤ Nat.log 3 V.card := by
    have h35 : 3 ^ 5 * (2 * p ^ 2) ^ 2 ≤ V.card := by
      have h1 : (4 * p) ^ 5 ≤ k ^ 5 := Nat.pow_le_pow_left h4p 5
      have h2 : 3 ^ 5 * (2 * p ^ 2) ^ 2 = 972 * p ^ 4 := by ring
      have h3 : (4 * p) ^ 5 = 1024 * p ^ 5 := by ring
      have h4 : 972 * p ^ 4 ≤ 1024 * p ^ 5 := by nlinarith
      omega
    have hpow : 3 ^ (5 + 2 * Nat.log 3 (2 * p ^ 2)) ≤ V.card := by
      rw [Nat.pow_add, Nat.pow_mul]
      have hlog : (3 ^ Nat.log 3 (2 * p ^ 2)) ^ 2 ≤ (2 * p ^ 2) ^ 2 :=
        Nat.pow_le_pow_left (Nat.pow_log_le_self 3 (by positivity)) 2
      have h3mul : 3 ^ 5 * ((3 ^ 2) ^ Nat.log 3 (2 * p ^ 2)) =
          3 ^ 5 * (3 ^ Nat.log 3 (2 * p ^ 2)) ^ 2 := by
        rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 _]
      rw [h3mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hlog) h35
    exact Nat.le_log_of_pow_le (by decide) hpow
  have hlog3_upper : Nat.log 3 V.card ≤ Nat.log 3 A + Nat.log 3 m + 1 := by
    have hA3 : A < 3 ^ (Nat.log 3 A + 1) := Nat.lt_pow_succ_log_self (by decide) A
    have hm3 : m < 3 ^ (Nat.log 3 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    have hmul : A * m < 3 ^ (Nat.log 3 A + 1) * 3 ^ (Nat.log 3 m + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hA3 hm3
    rw [← Nat.pow_add] at hmul
    have hVlt : V.card < 3 ^ (Nat.log 3 A + 1 + (Nat.log 3 m + 1)) :=
      Nat.lt_of_le_of_lt hV_le_Am hmul
    have hlt := Nat.log_lt_of_lt_pow (by omega) hVlt
    omega
  have hlog3_sum : Nat.log 3 m + Nat.log 3 p ≤ Nat.log 3 (2 * p ^ 2) := by
    have hmp : m * p = 2 * p ^ 2 := by dsimp [m]; ring
    have hp1' : 3 ^ Nat.log 3 m ≤ m := Nat.pow_log_le_self 3 (by omega)
    have hp2' : 3 ^ Nat.log 3 p ≤ p := Nat.pow_log_le_self 3 (by omega)
    have hpow : 3 ^ (Nat.log 3 m + Nat.log 3 p) ≤ 2 * p ^ 2 := by
      rw [Nat.pow_add, ← hmp]
      exact Nat.mul_le_mul hp1' hp2'
    exact Nat.le_log_of_pow_le (by decide) hpow
  have hL9 : 9 ≤ Nat.log 3 V.card := by
    have h39 : 3 ^ 9 ≤ 8 ^ 5 := by decide
    exact Nat.le_log_of_pow_le (by decide) (Nat.le_trans h39 hV_ge_85)
  have htr_oc : (Nat.log 3 V.card + 1) / 2 ≤
      tr (ocSet (completeTernary h) (pathGraph m) V).card - tr p := by
    have h1 := (tr_sandwich_nat_log3 (Nat.le_trans hp1 hoc_ge_p)).1
    have h2 := (tr_sandwich_nat_log3 hp1).2
    have hmono : Nat.log 3 A ≤ Nat.log 3 (ocSet (completeTernary h) (pathGraph m) V).card :=
      Nat.log_mono_right hA_le_oc
    omega
  have hq_ge : 5 ≤ tr (ocSet (completeTernary h) (pathGraph m) V).card - tr p := by omega
  have h5q : Nat.log 3 V.card ≤ 5 * ((tr (ocSet (completeTernary h) (pathGraph m) V).card - tr p) / 2) := by
    set q := tr (ocSet (completeTernary h) (pathGraph m) V).card - tr p
    omega
  have hlog23 : Nat.log 2 V.card ≤ 3 * Nat.log 3 V.card := by
    have h1 := nat_log2_le_two_mul_log3_add_one hV_pos
    omega
  have h15q : Nat.log 2 V.card ≤ 15 * ((tr (ocSet (completeTernary h) (pathGraph m) V).card - tr p) / 2) := by
    omega
  have hpmw_wit : HasPartialMatchingWidth (razgonGraph k h) V
      ((p * ((tr (ocSet (completeTernary h) (pathGraph m) V).card - tr p) / 2) + 1) / 2) :=
    prop3_partialMatchingWidth_of_witnessing fun SV hSV =>
      theorem1_completeTernary_witnessing hp1 hHconn hm_ge _ h V SV rfl hoc_ge_p hSV
  have hpmw_le := le_partialMatchingWidth hpmw_wit
  have hmul_pmw : pmwDivisor * partialMatchingWidth (razgonGraph k h) V ≥ k * Nat.log 2 V.card := by
    have h2pmw : p * ((tr (ocSet (completeTernary h) (pathGraph m) V).card - tr p) / 2) ≤
        2 * partialMatchingWidth (razgonGraph k h) V := by omega
    dsimp [pmwDivisor]
    calc k * Nat.log 2 V.card
        ≤ (6 * p) * (15 * ((tr (ocSet (completeTernary h) (pathGraph m) V).card - tr p) / 2)) :=
          Nat.mul_le_mul hkp h15q
      _ = 90 * (p * ((tr (ocSet (completeTernary h) (pathGraph m) V).card - tr p) / 2)) := by ring
      _ ≤ 90 * (2 * partialMatchingWidth (razgonGraph k h) V) := Nat.mul_le_mul_left 90 h2pmw
      _ = 180 * partialMatchingWidth (razgonGraph k h) V := by ring
  dsimp only [pmwDivisor] at hmul_pmw ⊢
  omega

end PNP.PartialMatchingWidthCore
