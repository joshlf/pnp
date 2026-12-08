/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Sparse Bipartite Boundary Expanders, Graph Closure, & Pigeon Filtering Core

Establishes the combinatorial and probabilistic foundation for exponential general DAG-Resolution
lower bounds on sparse random-graph weak functional pigeonhole (`FPHP(G)`) and perfect matching
(`PM(G)`) formulas (de Rezende, Nordström, Risse, & Sokolov, *TheoretiCS* 4:9, 2025,
`doi:10.46298/theoretics.25.9`, prelim. *CCC* 2020, `doi:10.4230/LIPIcs.CCC.2020.28`):

1. **Bipartite Boundary Expanders & Concrete `PG(2, 3)` Witness (`Section 1`):**
   - Bipartite graphs `BipartiteGraph m n`, neighborhoods `nhbd`, unique boundary `boundary`,
     and `(r, Δ, c)`-expansion / boundary-expansion predicates.
   - Double-counting reduction `boundary_expander_of_expander` (Equation 2.4): every
     `(r, Δ, (1 - ξ) Δ)`-expander is an `(r, Δ, (1 - 2 ξ) Δ)`-boundary expander.
   - Explicit finite witness `pg23Graph : BipartiteGraph 13 13` (projective plane of order `3`
     via the cyclic Singer difference set `{0, 1, 3, 9} mod 13`) verified as a
     `(3, 4, 2)`-boundary expander.
2. **Graph Closure & Disjoint Private-Hole Peeling (`Section 2`):**
   - Maximal `(N(T), r, ν)`-contained closure `bipartiteClosure` (Definition 3.2).
   - Closure cardinality bound `bipartiteClosure_card_le` (Lemma 3.3) and residual boundary
     expansion `bipartiteClosure_residual_boundary_expander` (Lemma 3.4).
   - Iterative boundary peeling `peeling_disjoint_private_holes` producing pairwise disjoint
     private hole sets of cardinality `≥ γ` outside `N(S)` for any subset `D` disjoint from `S`.
3. **Multiplicative Chernoff Bounds (`Section 3`):**
   - Exact finite product-distribution lower tail `chernoff_lower_tail` (`exp(-δ² / (2 μ))`) and
     upper tail `chernoff_upper_tail` (`exp(-δ² / (2 μ + δ))`) (Theorem 2.1).
4. **Parameterized Geometric Pigeon Filtering (`Section 4`):**
   - `pigeon_filter_lemma` (Lemma 3.1): for any `L` integer vectors over `m` coordinates with
     `w₀ > ln L`, `w₀ ≥ α² ≥ 4`, and `α² ≤ m`, there exists a threshold vector `r` with
     `1 ≤ r_i ≤ ⌊ln m / ln α⌋ - 1` such that every vector either has `≥ w₀` coordinates `≤ r_i`
     or `≤ 65 α w₀` coordinates `≤ r_i + 1`.
5. **Random Bipartite Graph Boundary Expansion (`Section 5`):**
   - Exact finite counting bound `random_graph_non_boundary_expander_bound` (Lemma 2.2) over
     `graphChoices m n Δ`, proving failure probability `≤ 1 / (m - 1)`.

## References
- S. F. de Rezende, J. Nordström, K. Risse, & D. Sokolov (2025), *Exponential Resolution Lower
  Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*,
  *TheoretiCS* 4:9, `doi:10.46298/theoretics.25.9` (prelim. *CCC* 2020,
  `doi:10.4230/LIPIcs.CCC.2020.28`).
-/

set_option autoImplicit false

namespace PNP.SparseExpanderClosureAndFilterCore

open Finset BigOperators

/-! ## Section 1: Bipartite Graphs, Unique Boundary, & `PG(2, 3)` Witness -/

/-- A bipartite graph with `m` left vertices (`Fin m`) and `n` right vertices (`Fin n`),
represented by the right-neighborhood finset of each left vertex. -/
abbrev BipartiteGraph (m n : Nat) : Type := Fin m → Finset (Fin n)

/-- Degree of left vertex `i` in bipartite graph `G`. -/
def BipartiteGraph.leftDeg {m n : Nat} (G : BipartiteGraph m n) (i : Fin m) : Nat :=
  (G i).card

/-- Degree of right vertex `j` in bipartite graph `G`. -/
def BipartiteGraph.rightDeg {m n : Nat} (G : BipartiteGraph m n) (j : Fin n) : Nat :=
  (Finset.univ.filter fun i : Fin m => j ∈ G i).card

/-- Neighborhood of a left vertex set `S ⊆ Fin m` in bipartite graph `G`. -/
def BipartiteGraph.nhbd {m n : Nat} (G : BipartiteGraph m n) (S : Finset (Fin m)) :
    Finset (Fin n) :=
  S.biUnion G

/-- Unique neighborhood (boundary) `∂_G(S)` of a left vertex set `S ⊆ Fin m`: right vertices
having exactly one neighbor in `S`. -/
def BipartiteGraph.boundary {m n : Nat} (G : BipartiteGraph m n) (S : Finset (Fin m)) :
    Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => (S.filter fun i => j ∈ G i).card = 1

/-- Membership characterization for `BipartiteGraph.nhbd`. -/
theorem mem_nhbd_iff {m n : Nat} {G : BipartiteGraph m n} {S : Finset (Fin m)} {j : Fin n} :
    j ∈ G.nhbd S ↔ ∃ i ∈ S, j ∈ G i := by
  simp [BipartiteGraph.nhbd]

/-- Membership characterization for `BipartiteGraph.boundary`. -/
theorem mem_boundary_iff {m n : Nat} {G : BipartiteGraph m n} {S : Finset (Fin m)} {j : Fin n} :
    j ∈ G.boundary S ↔ (S.filter fun i => j ∈ G i).card = 1 := by
  simp [BipartiteGraph.boundary]

/-- The unique boundary `∂_G(S)` is a subset of the neighborhood `N_G(S)`. -/
theorem boundary_subset_nhbd {m n : Nat} (G : BipartiteGraph m n) (S : Finset (Fin m)) :
    G.boundary S ⊆ G.nhbd S := by
  intro j hj
  rw [mem_boundary_iff] at hj
  have hne : (S.filter fun i => j ∈ G i).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hne
  rw [Finset.mem_filter] at hi
  exact mem_nhbd_iff.mpr ⟨i, hi.1, hi.2⟩

/-- The boundary of the empty set is empty. -/
theorem boundary_empty {m n : Nat} (G : BipartiteGraph m n) : G.boundary ∅ = ∅ := by
  ext j
  simp [BipartiteGraph.boundary]

/-- The neighborhood of the empty set is empty. -/
theorem nhbd_empty {m n : Nat} (G : BipartiteGraph m n) : G.nhbd ∅ = ∅ := by
  simp [BipartiteGraph.nhbd]

/-- The boundary of a singleton `{i}` equals its neighborhood `G i`. -/
theorem boundary_singleton {m n : Nat} (G : BipartiteGraph m n) (i : Fin m) :
    G.boundary {i} = G i := by
  ext j
  rw [mem_boundary_iff]
  by_cases hj : j ∈ G i
  · have hf : ({i} : Finset (Fin m)).filter (fun u => j ∈ G u) = {i} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hj⟩⟩
    rw [hf]; simp [hj]
  · have hf : ({i} : Finset (Fin m)).filter (fun u => j ∈ G u) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hmem⟩
      exact hj hmem
    rw [hf]; simp [hj]

/-- Neighborhood cardinality bound `|N_G(S)| ≤ Δ * |S|` when all left degrees are at most `Δ`. -/
theorem nhbd_card_le_mul {m n : Nat} {G : BipartiteGraph m n} {Δ : Nat}
    (hdeg : ∀ i, (G i).card ≤ Δ) (S : Finset (Fin m)) :
    (G.nhbd S).card ≤ Δ * S.card := by
  calc (G.nhbd S).card ≤ ∑ i ∈ S, (G i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, Δ := Finset.sum_le_sum fun i _ => hdeg i
    _ = S.card * Δ := Finset.sum_const_nat fun _ _ => rfl
    _ = Δ * S.card := Nat.mul_comm _ _

/-- An `(r, Δ, c)`-bipartite expander: left degrees at most `Δ` and every `S` of size `≤ r`
satisfies `c * |S| ≤ |N_G(S)|`. -/
def IsBipartiteExpander {m n : Nat} (G : BipartiteGraph m n) (r Δ : Nat) (c : ℝ) : Prop :=
  (∀ i : Fin m, (G i).card ≤ Δ) ∧
  ∀ S : Finset (Fin m), S.card ≤ r → c * (S.card : ℝ) ≤ ((G.nhbd S).card : ℝ)

/-- An `(r, Δ, c)`-bipartite boundary expander: left degrees at most `Δ` and every `S` of size
`≤ r` satisfies `c * |S| ≤ |∂_G(S)|`. -/
def IsBipartiteBoundaryExpander {m n : Nat} (G : BipartiteGraph m n) (r Δ : Nat) (c : ℝ) : Prop :=
  (∀ i : Fin m, (G i).card ≤ Δ) ∧
  ∀ S : Finset (Fin m), S.card ≤ r → c * (S.card : ℝ) ≤ ((G.boundary S).card : ℝ)

/-- Double-counting edge incidences from `S` into `N_G(S)`. -/
theorem sum_leftDeg_eq_sum_nhbd_deg {m n : Nat} (G : BipartiteGraph m n) (S : Finset (Fin m)) :
    ∑ i ∈ S, (G i).card = ∑ j ∈ G.nhbd S, (S.filter fun i => j ∈ G i).card := by
  have h1 : ∀ i ∈ S, (G i).card = ∑ j ∈ G.nhbd S, if j ∈ G i then 1 else 0 := by
    intro i hi
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter, mem_nhbd_iff]
    exact ⟨fun hj => ⟨⟨i, hi, hj⟩, hj⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_boole, Nat.cast_id]

/-- Double-counting inequality (Equation 2.4): `2 * |N_G(S)| ≤ ∑_{i ∈ S} |G i| + |∂_G(S)|`. -/
theorem two_mul_nhbd_le_sum_deg_add_boundary {m n : Nat} (G : BipartiteGraph m n)
    (S : Finset (Fin m)) :
    2 * (G.nhbd S).card ≤ (∑ i ∈ S, (G i).card) + (G.boundary S).card := by
  rw [sum_leftDeg_eq_sum_nhbd_deg G S]
  have hsplit := Finset.card_sdiff_add_card_eq_card (boundary_subset_nhbd G S)
  have hsum :
      ∑ j ∈ G.nhbd S, (S.filter fun i => j ∈ G i).card =
        (∑ j ∈ G.nhbd S \ G.boundary S, (S.filter fun i => j ∈ G i).card) +
        (∑ j ∈ G.boundary S, (S.filter fun i => j ∈ G i).card) := by
    rw [← Finset.sum_union disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (boundary_subset_nhbd G S)]
  have hnonuniq :
      2 * (G.nhbd S \ G.boundary S).card ≤
        ∑ j ∈ G.nhbd S \ G.boundary S, (S.filter fun i => j ∈ G i).card := by
    calc 2 * (G.nhbd S \ G.boundary S).card
        = ∑ _j ∈ G.nhbd S \ G.boundary S, 2 := by
            rw [Finset.sum_const_nat fun _ _ => rfl, Nat.mul_comm]
      _ ≤ ∑ j ∈ G.nhbd S \ G.boundary S, (S.filter fun i => j ∈ G i).card := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_sdiff, mem_nhbd_iff, mem_boundary_iff] at hj
            obtain ⟨⟨i, hi, hij⟩, hne1⟩ := hj
            have hpos : 0 < (S.filter fun i => j ∈ G i).card :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hij⟩⟩
            omega
  have huniq :
      ∑ j ∈ G.boundary S, (S.filter fun i => j ∈ G i).card = (G.boundary S).card := by
    calc ∑ j ∈ G.boundary S, (S.filter fun i => j ∈ G i).card
        = ∑ _j ∈ G.boundary S, 1 := Finset.sum_congr rfl fun j hj => (mem_boundary_iff.mp hj)
      _ = (G.boundary S).card := by simp
  omega

/-- Equation (2.4) with maximum left degree `Δ`: `2 * |N_G(S)| ≤ Δ * |S| + |∂_G(S)|`. -/
theorem two_mul_nhbd_le_deg_add_boundary {m n : Nat} {G : BipartiteGraph m n} {Δ : Nat}
    (hdeg : ∀ i, (G i).card ≤ Δ) (S : Finset (Fin m)) :
    2 * (G.nhbd S).card ≤ Δ * S.card + (G.boundary S).card := by
  have h1 := two_mul_nhbd_le_sum_deg_add_boundary G S
  have h2 : ∑ i ∈ S, (G i).card ≤ Δ * S.card := by
    calc ∑ i ∈ S, (G i).card ≤ ∑ _i ∈ S, Δ := Finset.sum_le_sum fun i _ => hdeg i
      _ = S.card * Δ := Finset.sum_const_nat fun _ _ => rfl
      _ = Δ * S.card := Nat.mul_comm _ _
  omega

/-- Every `(r, Δ, (1 - ξ) Δ)`-bipartite expander is an `(r, Δ, (1 - 2 ξ) Δ)`-bipartite boundary
expander (Equation 2.4). -/
theorem boundary_expander_of_expander {m n r Δ : Nat} {G : BipartiteGraph m n} {ξ : ℝ}
    (hexp : IsBipartiteExpander G r Δ ((1 - ξ) * (Δ : ℝ))) :
    IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)) := by
  refine ⟨hexp.1, fun S hS => ?_⟩
  have hN := hexp.2 S hS
  have h2 := two_mul_nhbd_le_deg_add_boundary hexp.1 S
  have h2r : 2 * ((G.nhbd S).card : ℝ) ≤ (Δ : ℝ) * (S.card : ℝ) + ((G.boundary S).card : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Concrete projective plane `PG(2, 3)` incidence graph on `13` points and `13` lines via the
Singer difference set `{0, 1, 3, 9} mod 13`. -/
def pg23Graph : BipartiteGraph 13 13 := fun i =>
  {⟨(i.val + 0) % 13, Nat.mod_lt _ (by omega)⟩,
   ⟨(i.val + 1) % 13, Nat.mod_lt _ (by omega)⟩,
   ⟨(i.val + 3) % 13, Nat.mod_lt _ (by omega)⟩,
   ⟨(i.val + 9) % 13, Nat.mod_lt _ (by omega)⟩}

/-- Every point of `PG(2, 3)` is incident to exactly `4` lines. -/
theorem pg23Graph_deg (i : Fin 13) : (pg23Graph i).card = 4 := by
  fin_cases i <;> decide

/-- Any two distinct points of `PG(2, 3)` share at most `1` line. -/
theorem pg23Graph_inter_card_le_one (i j : Fin 13) (hij : i ≠ j) :
    (pg23Graph i ∩ pg23Graph j).card ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Concrete witness: `PG(2, 3)` is a `(3, 4, 2)`-bipartite boundary expander. -/
theorem pg23Graph_is_boundary_expander : IsBipartiteBoundaryExpander pg23Graph 3 4 2 := by
  refine ⟨fun i => by rw [pg23Graph_deg i], fun S hS => ?_⟩
  have hbound :
      (∑ i ∈ S, (pg23Graph i).card) ≤
        (pg23Graph.boundary S).card +
          ∑ i ∈ S, ∑ j ∈ S.erase i, (pg23Graph i ∩ pg23Graph j).card := by
    have hsplit : ∀ i ∈ S,
        (pg23Graph i).card ≤
          (pg23Graph i ∩ pg23Graph.boundary S).card +
            ∑ j ∈ S.erase i, (pg23Graph i ∩ pg23Graph j).card := by
      intro i hi
      have hsub : pg23Graph i ⊆
          (pg23Graph i ∩ pg23Graph.boundary S) ∪
            (S.erase i).biUnion (fun j => pg23Graph i ∩ pg23Graph j) := by
        intro h hh
        by_cases hb : h ∈ pg23Graph.boundary S
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hh, hb⟩)
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          rw [mem_boundary_iff] at hb
          have hmem : i ∈ S.filter (fun u => h ∈ pg23Graph u) := Finset.mem_filter.mpr ⟨hi, hh⟩
          have hgt : 1 < (S.filter fun u => h ∈ pg23Graph u).card := by
            have hpos : 0 < (S.filter fun u => h ∈ pg23Graph u).card := Finset.card_pos.mpr ⟨i, hmem⟩
            omega
          obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hgt i
          rw [Finset.mem_filter] at hj
          exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj.1⟩, Finset.mem_inter.mpr ⟨hh, hj.2⟩⟩
      calc (pg23Graph i).card
          ≤ ((pg23Graph i ∩ pg23Graph.boundary S) ∪
              (S.erase i).biUnion (fun j => pg23Graph i ∩ pg23Graph j)).card :=
            Finset.card_le_card hsub
        _ ≤ (pg23Graph i ∩ pg23Graph.boundary S).card +
              ((S.erase i).biUnion (fun j => pg23Graph i ∩ pg23Graph j)).card :=
            Finset.card_union_le _ _
        _ ≤ (pg23Graph i ∩ pg23Graph.boundary S).card +
              ∑ j ∈ S.erase i, (pg23Graph i ∩ pg23Graph j).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
    have hdisj :
        ∑ i ∈ S, (pg23Graph i ∩ pg23Graph.boundary S).card = (pg23Graph.boundary S).card := by
      calc ∑ i ∈ S, (pg23Graph i ∩ pg23Graph.boundary S).card
          = ∑ i ∈ S, ∑ h ∈ pg23Graph.boundary S, if h ∈ pg23Graph i then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext h; simp [and_comm]
        _ = ∑ h ∈ pg23Graph.boundary S, ∑ i ∈ S, if h ∈ pg23Graph i then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ h ∈ pg23Graph.boundary S, (S.filter fun i => h ∈ pg23Graph i).card := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
        _ = ∑ _h ∈ pg23Graph.boundary S, 1 :=
              Finset.sum_congr rfl fun h hh => mem_boundary_iff.mp hh
        _ = (pg23Graph.boundary S).card := by simp
    calc ∑ i ∈ S, (pg23Graph i).card
        ≤ ∑ i ∈ S, ((pg23Graph i ∩ pg23Graph.boundary S).card +
            ∑ j ∈ S.erase i, (pg23Graph i ∩ pg23Graph j).card) := Finset.sum_le_sum hsplit
      _ = (∑ i ∈ S, (pg23Graph i ∩ pg23Graph.boundary S).card) +
            ∑ i ∈ S, ∑ j ∈ S.erase i, (pg23Graph i ∩ pg23Graph j).card := Finset.sum_add_distrib
      _ = (pg23Graph.boundary S).card +
            ∑ i ∈ S, ∑ j ∈ S.erase i, (pg23Graph i ∩ pg23Graph j).card := by rw [hdisj]
  have h4 : ∑ i ∈ S, (pg23Graph i).card = 4 * S.card := by
    calc ∑ i ∈ S, (pg23Graph i).card = ∑ _i ∈ S, 4 := Finset.sum_congr rfl fun i _ => pg23Graph_deg i
      _ = S.card * 4 := Finset.sum_const_nat fun _ _ => rfl
      _ = 4 * S.card := Nat.mul_comm _ _
  have hover : ∑ i ∈ S, ∑ j ∈ S.erase i, (pg23Graph i ∩ pg23Graph j).card ≤ S.card * (S.card - 1) := by
    calc ∑ i ∈ S, ∑ j ∈ S.erase i, (pg23Graph i ∩ pg23Graph j).card
        ≤ ∑ i ∈ S, ∑ _j ∈ S.erase i, 1 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
          exact pg23Graph_inter_card_le_one i j (Finset.ne_of_mem_erase hj).symm
      _ = ∑ i ∈ S, (S.erase i).card := by simp
      _ = ∑ _i ∈ S, (S.card - 1) := Finset.sum_congr rfl fun i hi => Finset.card_erase_of_mem hi
      _ = S.card * (S.card - 1) := Finset.sum_const_nat fun _ _ => rfl
  have hnat : 2 * S.card ≤ (pg23Graph.boundary S).card := by
    have hmul : S.card * (S.card - 1) ≤ 2 * S.card := by
      have : S.card - 1 ≤ 2 := by omega
      calc S.card * (S.card - 1) ≤ S.card * 2 := Nat.mul_le_mul_left _ this
        _ = 2 * S.card := Nat.mul_comm _ _
    omega
  have hreal : (2 : ℝ) * (S.card : ℝ) ≤ ((pg23Graph.boundary S).card : ℝ) := by
    exact_mod_cast hnat
  exact hreal

/-! ## Section 2: Graph Closure (`Definition 3.2`, `Lemmas 3.3–3.4`) & Boundary Peeling -/

/-- A left vertex set `S` is `(U, r, ν)`-contained (Definition 3.2) when `|S| ≤ r` and either
`S = ∅` or `|∂_G(S) \ U| < ν · |S|`. -/
def IsContained {m n : Nat} (G : BipartiteGraph m n) (U : Finset (Fin n)) (r : Nat) (ν : ℝ)
    (S : Finset (Fin m)) : Prop :=
  S.card ≤ r ∧ (S = ∅ ∨ ((G.boundary S \ U).card : ℝ) < ν * (S.card : ℝ))

/-- Every set `T` of size `≤ r` is `(N_G(T), r, ν)`-contained whenever `0 < ν`. -/
theorem isContained_self {m n : Nat} (G : BipartiteGraph m n) {r : Nat} {ν : ℝ}
    (hν : 0 < ν) {T : Finset (Fin m)} (hT : T.card ≤ r) :
    IsContained G (G.nhbd T) r ν T := by
  refine ⟨hT, ?_⟩
  by_cases hne : T = ∅
  · exact Or.inl hne
  · right
    have hempty : G.boundary T \ G.nhbd T = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (boundary_subset_nhbd G T)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hpos : (0 : ℝ) < (T.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
    exact mul_pos hν hpos

/-- Existence of a maximal `(N_G(T), r, ν)`-contained superset of `T` (Definition 3.2). -/
theorem exists_maximal_contained {m n : Nat} (G : BipartiteGraph m n) {r : Nat} {ν : ℝ}
    (hν : 0 < ν) {T : Finset (Fin m)} (hT : T.card ≤ r) :
    ∃ C : Finset (Fin m),
      T ⊆ C ∧ IsContained G (G.nhbd T) r ν C ∧
      ∀ S : Finset (Fin m), C ⊆ S → IsContained G (G.nhbd T) r ν S → S = C := by
  classical
  let fam : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S => T ⊆ S ∧ IsContained G (G.nhbd T) r ν S
  have hmem : T ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl,
    isContained_self G hν hT⟩
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image fam Finset.card ⟨T, hmem⟩
  rw [Finset.mem_filter] at hCmem
  refine ⟨C, hCmem.2.1, hCmem.2.2, fun S hCS hS => ?_⟩
  have hSmem : S ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCmem.2.1.trans hCS, hS⟩
  have hle : S.card ≤ C.card := hCmax S hSmem
  exact (Finset.eq_of_subset_of_card_le hCS hle).symm

/-- Fixed maximal `(N_G(T), r, ν)`-contained closure of `T` (Definition 3.2). Returns `T` outside
its domain `T.card ≤ r ∧ 0 < ν`. -/
noncomputable def bipartiteClosure {m n : Nat} (G : BipartiteGraph m n) (r : Nat) (ν : ℝ)
    (T : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact if h : T.card ≤ r ∧ 0 < ν then
    Classical.choose (exists_maximal_contained G h.2 h.1)
  else T

/-- `T ⊆ closure_{r, ν}(T)`. -/
theorem subset_bipartiteClosure {m n : Nat} (G : BipartiteGraph m n) (r : Nat) (ν : ℝ)
    (T : Finset (Fin m)) : T ⊆ bipartiteClosure G r ν T := by
  classical
  unfold bipartiteClosure
  split_ifs with h
  · exact (Classical.choose_spec (exists_maximal_contained G h.2 h.1)).1
  · exact Subset.rfl

/-- `closure_{r, ν}(T)` is `(N_G(T), r, ν)`-contained whenever `|T| ≤ r` and `0 < ν`. -/
theorem bipartiteClosure_isContained {m n : Nat} (G : BipartiteGraph m n) {r : Nat} {ν : ℝ}
    (hν : 0 < ν) {T : Finset (Fin m)} (hT : T.card ≤ r) :
    IsContained G (G.nhbd T) r ν (bipartiteClosure G r ν T) := by
  classical
  unfold bipartiteClosure
  simp only [hT, hν, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_maximal_contained G hν hT)).2.1

/-- Maximality of `closure_{r, ν}(T)` among `(N_G(T), r, ν)`-contained supersets. -/
theorem bipartiteClosure_maximal {m n : Nat} (G : BipartiteGraph m n) {r : Nat} {ν : ℝ}
    (hν : 0 < ν) {T S : Finset (Fin m)} (hT : T.card ≤ r)
    (hsub : bipartiteClosure G r ν T ⊆ S) (hS : IsContained G (G.nhbd T) r ν S) :
    S = bipartiteClosure G r ν T := by
  classical
  have hspec := (Classical.choose_spec (exists_maximal_contained G hν hT)).2.2
  have hdef : bipartiteClosure G r ν T = Classical.choose (exists_maximal_contained G hν hT) := by
    unfold bipartiteClosure; simp only [hT, hν, and_self, ↓reduceDIte]
  rw [hdef] at hsub ⊢
  exact hspec S hsub hS

/-- The closure of the empty set is empty when `G` is an `(r, Δ, c)`-boundary expander and
`0 < ν ≤ c`. -/
theorem bipartiteClosure_empty {m n r Δ : Nat} {G : BipartiteGraph m n} {c ν : ℝ}
    (hexp : IsBipartiteBoundaryExpander G r Δ c) (hν : 0 < ν) (hνc : ν ≤ c) :
    bipartiteClosure G r ν ∅ = ∅ := by
  have hcont := bipartiteClosure_isContained G hν (T := ∅) (Nat.zero_le r)
  rcases hcont.2 with hempty | hlt
  · exact hempty
  · exfalso
    have hbd := hexp.2 (bipartiteClosure G r ν ∅) hcont.1
    rw [nhbd_empty, Finset.sdiff_empty] at hlt
    have hnonneg : (0 : ℝ) ≤ ((bipartiteClosure G r ν ∅).card : ℝ) := Nat.cast_nonneg _
    have hle : ν * ((bipartiteClosure G r ν ∅).card : ℝ) ≤ c * ((bipartiteClosure G r ν ∅).card : ℝ) :=
      mul_le_mul_of_nonneg_right hνc hnonneg
    linarith

/-- **Lemma 3.3 (Closure Size Bound):** If `G` is an `(r, Δ, c)`-boundary expander, `0 < ν < c`,
and `|T| ≤ r`, then `(c - ν) * |closure_{r, ν}(T)| ≤ Δ * |T|` (and strictly `<` when
`closure_{r, ν}(T)` is nonempty). -/
theorem bipartiteClosure_card_le {m n r Δ : Nat} {G : BipartiteGraph m n} {c ν : ℝ}
    (hexp : IsBipartiteBoundaryExpander G r Δ c) (hν : 0 < ν)
    {T : Finset (Fin m)} (hT : T.card ≤ r) :
    (c - ν) * ((bipartiteClosure G r ν T).card : ℝ) ≤ (Δ : ℝ) * (T.card : ℝ) := by
  have hcont := bipartiteClosure_isContained G hν hT
  rcases hcont.2 with hempty | hlt
  · rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  · have hbd := hexp.2 (bipartiteClosure G r ν T) hcont.1
    have hnhbd : ((G.nhbd T).card : ℝ) ≤ (Δ : ℝ) * (T.card : ℝ) := by
      exact_mod_cast nhbd_card_le_mul hexp.1 T
    have hsdiff :
        (G.boundary (bipartiteClosure G r ν T)).card ≤
          (G.boundary (bipartiteClosure G r ν T) \ G.nhbd T).card + (G.nhbd T).card := by
      have hsub :
          G.boundary (bipartiteClosure G r ν T) ⊆
            (G.boundary (bipartiteClosure G r ν T) \ G.nhbd T) ∪ G.nhbd T := by
        intro j hj
        by_cases hjT : j ∈ G.nhbd T
        · exact Finset.mem_union_right _ hjT
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hjT⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsdiff_r :
        ((G.boundary (bipartiteClosure G r ν T)).card : ℝ) ≤
          ((G.boundary (bipartiteClosure G r ν T) \ G.nhbd T).card : ℝ) + ((G.nhbd T).card : ℝ) := by
      exact_mod_cast hsdiff
    linarith

/-- Boundary decomposition for disjoint sets `A` and `S`: every unique neighbor of `A ∪ S` is
either a unique neighbor of `A` or a unique neighbor of `S` outside `N_G(A)`. -/
theorem boundary_union_subset_of_disjoint {m n : Nat} (G : BipartiteGraph m n)
    {A S : Finset (Fin m)} (hdisj : Disjoint A S) :
    G.boundary (A ∪ S) ⊆ G.boundary A ∪ (G.boundary S \ G.nhbd A) := by
  intro j hj
  rw [mem_boundary_iff] at hj
  have hfilt :
      ((A ∪ S).filter fun i => j ∈ G i) =
        (A.filter fun i => j ∈ G i) ∪ (S.filter fun i => j ∈ G i) := Finset.filter_union ..
  have hdisj' : Disjoint (A.filter fun i => j ∈ G i) (S.filter fun i => j ∈ G i) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hfilt, Finset.card_union_of_disjoint hdisj'] at hj
  by_cases hA : (A.filter fun i => j ∈ G i).card = 1
  · exact Finset.mem_union_left _ (mem_boundary_iff.mpr hA)
  · have hA0 : (A.filter fun i => j ∈ G i).card = 0 := by omega
    have hS1 : (S.filter fun i => j ∈ G i).card = 1 := by omega
    apply Finset.mem_union_right
    rw [Finset.mem_sdiff, mem_boundary_iff, mem_nhbd_iff]
    refine ⟨hS1, ?_⟩
    rintro ⟨i, hiA, hij⟩
    have : 0 < (A.filter fun i => j ∈ G i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiA, hij⟩⟩
    omega

/-- **Lemma 3.4 (Residual Boundary Expansion After Closure Removal):** If `|T| ≤ r`, `0 < ν`, and
`|closure_{r, ν}(T)| ≤ r / 2`, then every `S` disjoint from `closure_{r, ν}(T)` with
`|S| ≤ r / 2` satisfies `ν · |S| ≤ |∂_G(S) \ N_G(closure_{r, ν}(T))|`. -/
theorem bipartiteClosure_residual_boundary_expander {m n : Nat} (G : BipartiteGraph m n)
    {r : Nat} {ν : ℝ} (hν : 0 < ν) {T S : Finset (Fin m)}
    (hT : T.card ≤ r) (hcl : (bipartiteClosure G r ν T).card ≤ r / 2)
    (hdisj : Disjoint (bipartiteClosure G r ν T) S) (hS : S.card ≤ r / 2) :
    ν * (S.card : ℝ) ≤ ((G.boundary S \ G.nhbd (bipartiteClosure G r ν T)).card : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hlt
    exact (Nat.cast_nonneg _).not_gt hlt
  set cl := bipartiteClosure G r ν T
  have hcont_cl : IsContained G (G.nhbd T) r ν cl := bipartiteClosure_isContained G hν hT
  have hcard_union : (cl ∪ S).card = cl.card + S.card := Finset.card_union_of_disjoint hdisj
  have hcard_le : (cl ∪ S).card ≤ r := by omega
  have hsub :
      G.boundary (cl ∪ S) \ G.nhbd T ⊆
        (G.boundary cl \ G.nhbd T) ∪ (G.boundary S \ G.nhbd cl) := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    have hmem := boundary_union_subset_of_disjoint G hdisj hj.1
    rcases Finset.mem_union.mp hmem with hcl_b | hS_b
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hcl_b, hj.2⟩)
    · exact Finset.mem_union_right _ hS_b
  have hcard_b :
      ((G.boundary (cl ∪ S) \ G.nhbd T).card : ℝ) ≤
        ((G.boundary cl \ G.nhbd T).card : ℝ) + ((G.boundary S \ G.nhbd cl).card : ℝ) := by
    have hnat :
        (G.boundary (cl ∪ S) \ G.nhbd T).card ≤
          (G.boundary cl \ G.nhbd T).card + (G.boundary S \ G.nhbd cl).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hcont_union : IsContained G (G.nhbd T) r ν (cl ∪ S) := by
    refine ⟨hcard_le, Or.inr ?_⟩
    have hcl_bd : ((G.boundary cl \ G.nhbd T).card : ℝ) ≤ ν * (cl.card : ℝ) := by
      rcases hcont_cl.2 with hempty | hcl_lt
      · simp [hempty, boundary_empty]
      · exact le_of_lt hcl_lt
    have hcast : ((cl ∪ S).card : ℝ) = (cl.card : ℝ) + (S.card : ℝ) := by exact_mod_cast hcard_union
    rw [hcast]
    linarith
  have heq : cl ∪ S = cl :=
    bipartiteClosure_maximal G hν hT Finset.subset_union_left hcont_union
  obtain ⟨x, hxS⟩ := hSne
  have hxcl : x ∈ cl := heq ▸ Finset.mem_union_right _ hxS
  exact Finset.disjoint_left.mp hdisj hxcl hxS

/-- **Boundary Peeling Lemma:** If `D` is a set of left vertices such that every subset `D' ⊆ D`
satisfies `|∂_G(D') \ U| ≥ γ · |D'|`, then there exist pairwise disjoint private hole sets
`H i ⊆ G i \ U` (`i ∈ D`), each of size at least `γ`. -/
theorem peeling_disjoint_private_holes {m n : Nat} (G : BipartiteGraph m n) (U : Finset (Fin n))
    (γ : ℝ) :
    ∀ D : Finset (Fin m),
      (∀ D' ⊆ D, γ * (D'.card : ℝ) ≤ ((G.boundary D' \ U).card : ℝ)) →
      ∃ H : Fin m → Finset (Fin n),
        (∀ i ∈ D, H i ⊆ G i \ U) ∧
        (∀ i ∈ D, γ ≤ ((H i).card : ℝ)) ∧
        (∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (H i) (H j)) := by
  classical
  intro D
  induction hcard : D.card generalizing D with
  | zero =>
      intro _
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | succ k ih =>
      intro hexp
      have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
      -- Partition `∂_G(D) \ U` by the unique neighbor in `D` to find an averaging vertex `i₀ ∈ D`.
      have hsum :
          ∑ i ∈ D, ((G i ∩ (G.boundary D \ U)).card : ℝ) = ((G.boundary D \ U).card : ℝ) := by
        have hnat :
            ∑ i ∈ D, (G i ∩ (G.boundary D \ U)).card = (G.boundary D \ U).card := by
          calc ∑ i ∈ D, (G i ∩ (G.boundary D \ U)).card
              = ∑ i ∈ D, ∑ h ∈ G.boundary D \ U, if h ∈ G i then 1 else 0 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_boole, Nat.cast_id]
                  congr 1; ext h; simp [and_comm]
            _ = ∑ h ∈ G.boundary D \ U, ∑ i ∈ D, if h ∈ G i then 1 else 0 := Finset.sum_comm
            _ = ∑ h ∈ G.boundary D \ U, (D.filter fun i => h ∈ G i).card := by
                  refine Finset.sum_congr rfl fun h _ => ?_
                  rw [Finset.sum_boole, Nat.cast_id]
            _ = ∑ _h ∈ G.boundary D \ U, 1 :=
                  Finset.sum_congr rfl fun h hh => mem_boundary_iff.mp (Finset.mem_sdiff.mp hh).1
            _ = (G.boundary D \ U).card := by simp
        exact_mod_cast hnat
      have hexists_i0 : ∃ i₀ ∈ D, γ ≤ ((G i₀ ∩ (G.boundary D \ U)).card : ℝ) := by
        by_contra hall
        push Not at hall
        have hlt : ∑ i ∈ D, ((G i ∩ (G.boundary D \ U)).card : ℝ) < ∑ _i ∈ D, γ :=
          Finset.sum_lt_sum_of_nonempty hDne hall
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hsum] at hlt
        have hge := hexp D Subset.rfl
        linarith
      obtain ⟨i₀, hi₀D, hi₀card⟩ := hexists_i0
      have hcard_erase : (D.erase i₀).card = k := by
        rw [Finset.card_erase_of_mem hi₀D, hcard]; omega
      obtain ⟨H', hH'sub, hH'card, hH'disj⟩ :=
        ih (D.erase i₀) hcard_erase (fun D' hD' => hexp D' (hD'.trans (Finset.erase_subset _ _)))
      let H : Fin m → Finset (Fin n) := fun i =>
        if i = i₀ then G i₀ ∩ (G.boundary D \ U) else H' i
      refine ⟨H, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only [H]
        split_ifs with heq
        · subst heq
          intro h hh
          rw [Finset.mem_inter, Finset.mem_sdiff] at hh
          exact Finset.mem_sdiff.mpr ⟨hh.1, hh.2.2⟩
        · exact hH'sub i (Finset.mem_erase.mpr ⟨heq, hi⟩)
      · intro i hi
        dsimp only [H]
        split_ifs with heq
        · subst heq; exact hi₀card
        · exact hH'card i (Finset.mem_erase.mpr ⟨heq, hi⟩)
      · intro i hi j hj hij
        dsimp only [H]
        have hpriv : ∀ u ∈ D.erase i₀, Disjoint (G i₀ ∩ (G.boundary D \ U)) (H' u) := by
          intro u hu
          rw [Finset.disjoint_left]
          intro h hh0 hhu
          have hhG_u : h ∈ G u := (Finset.mem_sdiff.mp (hH'sub u hu hhu)).1
          rw [Finset.mem_inter, Finset.mem_sdiff] at hh0
          have hb := mem_boundary_iff.mp hh0.2.1
          have hi₀_in : i₀ ∈ D.filter (fun x => h ∈ G x) := Finset.mem_filter.mpr ⟨hi₀D, hh0.1⟩
          have hu_in : u ∈ D.filter (fun x => h ∈ G x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu, hhG_u⟩
          have hpair : ({i₀, u} : Finset (Fin m)) ⊆ D.filter (fun x => h ∈ G x) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hi₀_in
            · rw [Finset.mem_singleton.mp hx']; exact hu_in
          have h2 : 2 ≤ (D.filter fun x => h ∈ G x).card := by
            have := Finset.card_le_card hpair
            rw [Finset.card_pair (Finset.ne_of_mem_erase hu).symm] at this
            exact this
          omega
        by_cases hi0 : i = i₀ <;> by_cases hj0 : j = i₀
        · exact False.elim (hij (hi0.trans hj0.symm))
        · simp only [hi0, hj0, ↓reduceIte]
          exact hpriv j (Finset.mem_erase.mpr ⟨hj0, hj⟩)
        · simp only [hi0, hj0, ↓reduceIte]
          exact (hpriv i (Finset.mem_erase.mpr ⟨hi0, hi⟩)).symm
        · simp only [hi0, hj0, ↓reduceIte]
          exact hH'disj i (Finset.mem_erase.mpr ⟨hi0, hi⟩) j (Finset.mem_erase.mpr ⟨hj0, hj⟩) hij

/-! ## Section 3: Finite Product Distributions & Multiplicative Chernoff Bounds (`Theorem 2.1`) -/

/-- Product Bernoulli weight of an assignment `ω : Fin m → Bool` under success probabilities `p`. -/
def prodWeight {m : Nat} (p : Fin m → ℝ) (ω : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if ω i then p i else 1 - p i

/-- Number of `true` coordinates in `ω : Fin m → Bool`. -/
def countTrue {m : Nat} (ω : Fin m → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin m => ω i = true).card

/-- Every product weight is nonnegative when `0 ≤ p i ≤ 1`. -/
theorem prodWeight_nonneg {m : Nat} {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (ω : Fin m → Bool) : 0 ≤ prodWeight p ω := by
  refine Finset.prod_nonneg fun i _ => ?_
  cases ω i <;> simp
  · linarith [hp1 i]
  · exact hp0 i

/-- Moment generating function identity for independent Bernoulli indicators:
`∑ ω, prodWeight p ω * exp (t * countTrue ω) = ∏ i, (1 - p i + p i * exp t)`. -/
theorem sum_prodWeight_mul_exp {m : Nat} (p : Fin m → ℝ) (t : ℝ) :
    ∑ ω : Fin m → Bool, prodWeight p ω * Real.exp (t * (countTrue ω : ℝ)) =
      ∏ i : Fin m, (1 - p i + p i * Real.exp t) := by
  have hterm : ∀ ω : Fin m → Bool,
      prodWeight p ω * Real.exp (t * (countTrue ω : ℝ)) =
        ∏ i : Fin m, if ω i then p i * Real.exp t else 1 - p i := by
    intro ω
    have hcount :
        Real.exp (t * (countTrue ω : ℝ)) = ∏ i : Fin m, if ω i then Real.exp t else 1 := by
      have hc : (countTrue ω : ℝ) = ∑ i : Fin m, if ω i then (1 : ℝ) else 0 := by
        unfold countTrue
        rw [Finset.sum_boole]
      rw [hc, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases ω i <;> simp
    rw [hcount, prodWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases ω i <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i b => if b = true then p i * Real.exp t else 1 - p i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Product weights sum to `1`. -/
theorem sum_prodWeight_eq_one {m : Nat} (p : Fin m → ℝ) :
    ∑ ω : Fin m → Bool, prodWeight p ω = 1 := by
  have h := sum_prodWeight_mul_exp p 0
  simp only [zero_mul, Real.exp_zero, mul_one, sub_add_cancel, Finset.prod_const_one] at h
  exact h

/-- Elementary inequality `Real.exp (-t) ≤ 1 - t + t^2 / 2` for all `0 ≤ t`. -/
theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa [Pi.sub_def] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have := hsq.div_const (2 : ℝ)
      convert this using 1; ring
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h123 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y))
        (-1 + x - -Real.exp (-x)) x := (h1.add h2).sub h3
    convert h123 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv x).deriv]
      have hexp := Real.add_one_le_exp (-x)
      linarith
  have hg0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [g, neg_zero, Real.exp_zero] at hg0
  linarith

/-- Elementary inequality `u^2 / (2 + u) ≤ (1 + u) * Real.log (1 + u) - u` for all `0 ≤ u`. -/
theorem chernoff_kl_lower_bound {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 + u) ≤ (1 + u) * Real.log (1 + u) - u := by
  let f : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / (2 + x)
  let df : ℝ → ℝ := fun x => Real.log (1 + x) - (4 * x + x ^ 2) / (2 + x) ^ 2
  have hdf : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (df x) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h2x : 2 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hlin1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa [Pi.add_def] using (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    have hlin2 : HasDerivAt (fun y : ℝ => 2 + y) 1 x := by
      simpa [Pi.add_def] using (hasDerivAt_const x (2 : ℝ)).add (hasDerivAt_id x)
    have hlog : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using hlin1.log h1x
    have hmul : HasDerivAt (fun y => (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
      hlin1.mul hlog
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hquot : HasDerivAt (fun y => y ^ 2 / (2 + y))
        ((2 * x * (2 + x) - x ^ 2 * 1) / (2 + x) ^ 2) x :=
      hsq.div hlin2 h2x
    have htot : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y) - y - y ^ 2 / (2 + y))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 -
          (2 * x * (2 + x) - x ^ 2 * 1) / (2 + x) ^ 2) x :=
      (hmul.sub (hasDerivAt_id x)).sub hquot
    convert htot using 1
    dsimp only [df]
    field_simp [h1x, h2x]
    ring
  have hddf : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt df ((4 * x + 6 * x ^ 2 + x ^ 3) / ((1 + x) * (2 + x) ^ 3)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h2x : 2 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hlin1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa [Pi.add_def] using (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    have hlin2 : HasDerivAt (fun y : ℝ => 2 + y) 1 x := by
      simpa [Pi.add_def] using (hasDerivAt_const x (2 : ℝ)).add (hasDerivAt_id x)
    have hlog : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using hlin1.log h1x
    have hnum : HasDerivAt (fun y => 4 * y + y ^ 2) (4 + 2 * x) x := by
      have ha : HasDerivAt (fun y => 4 * y) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
      have hb : HasDerivAt (fun y => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact ha.add hb
    have hden : HasDerivAt (fun y => (2 + y) ^ 2) (2 * (2 + x)) x := by
      simpa [Pi.pow_def, mul_comm, mul_assoc] using hlin2.pow 2
    have hq := hnum.div hden (pow_ne_zero 2 h2x)
    have htot : HasDerivAt (fun y : ℝ => Real.log (1 + y) - (4 * y + y ^ 2) / (2 + y) ^ 2)
        (1 / (1 + x) - ((4 + 2 * x) * (2 + x) ^ 2 - (4 * x + x ^ 2) * (2 * (2 + x))) /
          ((2 + x) ^ 2) ^ 2) x := hlog.sub hq
    convert htot using 1
    field_simp [h1x, h2x]
    ring
  have hdf_mono : MonotoneOn df (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hddf x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hddf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      rw [(hddf x (interior_subset hx)).deriv]
      positivity
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hdf x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hdf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      rw [(hdf x (interior_subset hx)).deriv]
      have h0 := hdf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
      simp only [df, add_zero, Real.log_one] at h0
      linarith
  have hf0 : f 0 ≤ f u := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [f, add_zero, Real.log_one, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hf0
  linarith

/-- **Multiplicative Chernoff Lower Tail (Theorem 2.1):** For independent `0-1` variables with
expectation `μ = ∑ i, p i > 0` and any `δ ≥ 0`, `Pr[μ - S ≥ δ] ≤ exp(-δ² / (2 μ))`. -/
theorem chernoff_lower_tail {m : Nat} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hμ : 0 < ∑ i : Fin m, p i) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ (∑ i, p i) - (countTrue ω : ℝ)),
      prodWeight p ω ≤ Real.exp (- δ ^ 2 / (2 * ∑ i, p i)) := by
  set μ := ∑ i : Fin m, p i
  by_cases hδμ : μ < δ
  · have hempty :
        (Finset.univ.filter fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)) = ∅ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      have hnn : (0 : ℝ) ≤ (countTrue ω : ℝ) := Nat.cast_nonneg _
      linarith
    rw [hempty, Finset.sum_empty]
    exact le_of_lt (Real.exp_pos _)
  · push Not at hδμ
    set t := δ / μ
    have ht : 0 ≤ t := div_nonneg hδ (le_of_lt hμ)
    have hmarkov :
        Real.exp (-t * (μ - δ)) *
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)),
            prodWeight p ω ≤
          ∑ ω : Fin m → Bool, prodWeight p ω * Real.exp (-t * (countTrue ω : ℝ)) := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)),
            Real.exp (-t * (μ - δ)) * prodWeight p ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)),
              prodWeight p ω * Real.exp (-t * (countTrue ω : ℝ)) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            rw [Finset.mem_filter] at hω
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg hp0 hp1 ω)
            exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ ∑ ω : Fin m → Bool, prodWeight p ω * Real.exp (-t * (countTrue ω : ℝ)) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
            exact mul_nonneg (prodWeight_nonneg hp0 hp1 ω) (le_of_lt (Real.exp_pos _))
    have hmgf :
        ∑ ω : Fin m → Bool, prodWeight p ω * Real.exp (-t * (countTrue ω : ℝ)) ≤
          Real.exp (-μ * (t - t ^ 2 / 2)) := by
      rw [sum_prodWeight_mul_exp p (-t)]
      have hprod :
          ∏ i : Fin m, (1 - p i + p i * Real.exp (-t)) ≤
            ∏ i : Fin m, Real.exp (-p i * (1 - Real.exp (-t))) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
        · have := hp0 i; have := hp1 i; have := Real.exp_pos (-t); nlinarith
        · have h1 := Real.add_one_le_exp (-p i * (1 - Real.exp (-t)))
          linarith
      calc ∏ i : Fin m, (1 - p i + p i * Real.exp (-t))
          ≤ ∏ i : Fin m, Real.exp (-p i * (1 - Real.exp (-t))) := hprod
        _ = Real.exp (∑ i : Fin m, -p i * (1 - Real.exp (-t))) := (Real.exp_sum ..).symm
        _ = Real.exp (-μ * (1 - Real.exp (-t))) := by
              congr 1
              rw [← Finset.sum_mul, Finset.sum_neg_distrib]
        _ ≤ Real.exp (-μ * (t - t ^ 2 / 2)) := by
              apply Real.exp_le_exp.mpr
              have hq := exp_neg_le_quadratic ht
              nlinarith
    have hcomb := hmarkov.trans hmgf
    have hexp_pos : 0 < Real.exp (-t * (μ - δ)) := Real.exp_pos _
    have hdiv :
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)),
          prodWeight p ω ≤
          Real.exp (-μ * (t - t ^ 2 / 2)) / Real.exp (-t * (μ - δ)) :=
      (le_div_iff₀' hexp_pos).mpr hcomb
    rw [← Real.exp_sub] at hdiv
    refine hdiv.trans (le_of_eq ?_)
    congr 1
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    simp only [t]
    field_simp [hμ0]
    ring

/-- **Multiplicative Chernoff Upper Tail (Theorem 2.1):** For independent `0-1` variables with
expectation `μ = ∑ i, p i` and any `δ ≥ 0`, `Pr[S - μ ≥ δ] ≤ exp(-δ² / (2 μ + δ))`. -/
theorem chernoff_upper_tail {m : Nat} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ (countTrue ω : ℝ) - ∑ i, p i),
      prodWeight p ω ≤ Real.exp (- δ ^ 2 / (2 * (∑ i, p i) + δ)) := by
  set μ := ∑ i : Fin m, p i
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => hp0 i
  by_cases hδ0 : δ = 0
  · subst hδ0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    calc ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => 0 ≤ (countTrue ω : ℝ) - μ),
          prodWeight p ω
        ≤ ∑ ω : Fin m → Bool, prodWeight p ω :=
          Finset.sum_le_univ_sum_of_nonneg (prodWeight_nonneg hp0 hp1)
      _ = 1 := sum_prodWeight_eq_one p
  · have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    by_cases hμz : μ = 0
    · have hpz : ∀ i, p i = 0 := fun i =>
        le_antisymm
          (by
            have hle := Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i)
            linarith)
          (hp0 i)
      have hzero :
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ (countTrue ω : ℝ) - μ),
            prodWeight p ω = 0 := by
        refine Finset.sum_eq_zero fun ω hω => ?_
        rw [Finset.mem_filter] at hω
        have hct : 0 < countTrue ω := by
          have : (0 : ℝ) < (countTrue ω : ℝ) := by linarith
          exact Nat.cast_pos.mp this
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hct
        rw [Finset.mem_filter] at hi
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hi.2, hpz i]
      rw [hzero]
      exact le_of_lt (Real.exp_pos _)
    · have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
      set u := δ / μ
      have hu : 0 ≤ u := div_nonneg hδ (le_of_lt hμpos)
      set t := Real.log (1 + u)
      have ht : 0 ≤ t := Real.log_nonneg (by linarith)
      have hmarkov :
          Real.exp (t * (μ + δ)) *
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ (countTrue ω : ℝ) - μ),
              prodWeight p ω ≤
            ∑ ω : Fin m → Bool, prodWeight p ω * Real.exp (t * (countTrue ω : ℝ)) := by
        rw [Finset.mul_sum]
        calc ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ (countTrue ω : ℝ) - μ),
              Real.exp (t * (μ + δ)) * prodWeight p ω
            ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ (countTrue ω : ℝ) - μ),
                prodWeight p ω * Real.exp (t * (countTrue ω : ℝ)) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              rw [Finset.mem_filter] at hω
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg hp0 hp1 ω)
              exact Real.exp_le_exp.mpr (by nlinarith)
          _ ≤ ∑ ω : Fin m → Bool, prodWeight p ω * Real.exp (t * (countTrue ω : ℝ)) :=
              Finset.sum_le_univ_sum_of_nonneg fun ω =>
                mul_nonneg (prodWeight_nonneg hp0 hp1 ω) (le_of_lt (Real.exp_pos _))
      have hmgf :
          ∑ ω : Fin m → Bool, prodWeight p ω * Real.exp (t * (countTrue ω : ℝ)) ≤
            Real.exp (μ * u) := by
        rw [sum_prodWeight_mul_exp p t]
        have hexpt : Real.exp t = 1 + u := Real.exp_log (by linarith)
        have hprod :
            ∏ i : Fin m, (1 - p i + p i * Real.exp t) ≤ ∏ i : Fin m, Real.exp (p i * u) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
          · have := hp0 i; have := hp1 i; rw [hexpt]; nlinarith
          · rw [hexpt]
            have h1 := Real.add_one_le_exp (p i * u)
            linarith
        calc ∏ i : Fin m, (1 - p i + p i * Real.exp t)
            ≤ ∏ i : Fin m, Real.exp (p i * u) := hprod
          _ = Real.exp (∑ i : Fin m, p i * u) := (Real.exp_sum ..).symm
          _ = Real.exp (μ * u) := by rw [← Finset.sum_mul]
      have hcomb := hmarkov.trans hmgf
      have hdiv :
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ (countTrue ω : ℝ) - μ),
            prodWeight p ω ≤
            Real.exp (μ * u) / Real.exp (t * (μ + δ)) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr hcomb
      rw [← Real.exp_sub] at hdiv
      refine hdiv.trans (Real.exp_le_exp.mpr ?_)
      have hkl := chernoff_kl_lower_bound hu
      have hμ_ne : μ ≠ 0 := ne_of_gt hμpos
      have hden_ne : 2 * μ + δ ≠ 0 := by linarith
      have h2u_ne : 2 + u ≠ 0 := by linarith
      have hμu : μ * u = δ := by simp only [u]; field_simp [hμ_ne]
      have hμ1u : μ + δ = μ * (1 + u) := by simp only [u]; field_simp [hμ_ne]
      have hrat : μ * (u ^ 2 / (2 + u)) = δ ^ 2 / (2 * μ + δ) := by
        simp only [u]; field_simp [hμ_ne, hden_ne, h2u_ne]
      have hmul_kl : μ * (u ^ 2 / (2 + u)) ≤ μ * ((1 + u) * t - u) :=
        mul_le_mul_of_nonneg_left hkl (le_of_lt hμpos)
      rw [hrat] at hmul_kl
      rw [hμ1u]
      have hsub_eq : μ * u - t * (μ * (1 + u)) = -(μ * ((1 + u) * t - u)) := by ring
      have hneg_eq : -δ ^ 2 / (2 * μ + δ) = -(δ ^ 2 / (2 * μ + δ)) := by ring
      rw [hsub_eq, hneg_eq]
      linarith

/-- Two-sided multiplicative Chernoff bound: `Pr[|S - μ| ≥ δ] ≤ 2 exp(-δ² / (2 μ + δ))`. -/
theorem chernoff_two_sided {m : Nat} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ |(countTrue ω : ℝ) - ∑ i, p i|),
      prodWeight p ω ≤ 2 * Real.exp (- δ ^ 2 / (2 * (∑ i, p i) + δ)) := by
  set μ := ∑ i : Fin m, p i
  have hsub :
      (Finset.univ.filter fun ω : Fin m → Bool => δ ≤ |(countTrue ω : ℝ) - μ|) ⊆
        (Finset.univ.filter fun ω : Fin m → Bool => δ ≤ (countTrue ω : ℝ) - μ) ∪
        (Finset.univ.filter fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    rcases le_abs.mp hω.2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hle_sum :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ |(countTrue ω : ℝ) - μ|),
        prodWeight p ω ≤
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ (countTrue ω : ℝ) - μ),
        prodWeight p ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)),
        prodWeight p ω) := by
    set A := Finset.univ.filter fun ω : Fin m → Bool => δ ≤ (countTrue ω : ℝ) - μ
    set B := Finset.univ.filter fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => prodWeight_nonneg hp0 hp1 ω
    have h2 : ∑ ω ∈ A ∪ B, prodWeight p ω + ∑ ω ∈ A ∩ B, prodWeight p ω =
        ∑ ω ∈ A, prodWeight p ω + ∑ ω ∈ B, prodWeight p ω := Finset.sum_union_inter
    have h3 : 0 ≤ ∑ ω ∈ A ∩ B, prodWeight p ω :=
      Finset.sum_nonneg fun ω _ => prodWeight_nonneg hp0 hp1 ω
    linarith
  have hup := chernoff_upper_tail hp0 hp1 hδ
  have hlo :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)),
        prodWeight p ω ≤ Real.exp (- δ ^ 2 / (2 * μ + δ)) := by
    by_cases hμ : 0 < μ
    · refine (chernoff_lower_tail hp0 hp1 hδ hμ).trans (Real.exp_le_exp.mpr ?_)
      have h1 : 2 * μ ≤ 2 * μ + δ := by linarith
      have h2 : δ ^ 2 / (2 * μ + δ) ≤ δ ^ 2 / (2 * μ) :=
        div_le_div_of_nonneg_left (sq_nonneg δ) (by linarith) h1
      have h3 : -δ ^ 2 / (2 * μ) = -(δ ^ 2 / (2 * μ)) := by ring
      have h4 : -δ ^ 2 / (2 * μ + δ) = -(δ ^ 2 / (2 * μ + δ)) := by ring
      linarith
    · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hμ) (Finset.sum_nonneg fun i _ => hp0 i)
      by_cases hδ0 : δ = 0
      · subst hδ0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
          Real.exp_zero]
        exact (Finset.sum_le_univ_sum_of_nonneg (prodWeight_nonneg hp0 hp1)).trans
          (le_of_eq (sum_prodWeight_eq_one p))
      · have hempty :
            (Finset.univ.filter fun ω : Fin m → Bool => δ ≤ μ - (countTrue ω : ℝ)) = ∅ := by
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_le]
          have hnn : (0 : ℝ) ≤ (countTrue ω : ℝ) := Nat.cast_nonneg _
          have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
          linarith
        rw [hempty, Finset.sum_empty]
        exact le_of_lt (Real.exp_pos _)
  linarith

/-! ## Section 4: Parameterized Geometric Pigeon Filtering (`Lemma 3.1`) -/

/-- Geometric weight function `W(v) = ∑ i, α ^ (-(v i))` of an integer vector `v : Fin m → ℕ`. -/
noncomputable def filterWeight {m : Nat} (α : Nat) (v : Fin m → Nat) : ℝ :=
  ∑ i : Fin m, ((α : ℝ) ^ (v i))⁻¹

/-- Geometric tail probability `∑_{j = k}^{t} β · α^{-j}` on `{1, ..., t}` with
`β = (α - 1) / (1 - α^{-t})`. -/
noncomputable def geomProb (α t : Nat) (j : Fin t) : ℝ :=
  ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) * ((α : ℝ) ^ (j.val + 1))⁻¹

/-- Normalization of the truncated geometric distribution on `{1, ..., t}`. -/
theorem sum_geomProb_eq_one {α t : Nat} (hα : 2 ≤ α) (ht : 1 ≤ t) :
    ∑ j : Fin t, geomProb α t j = 1 := by
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hα0 : (α : ℝ) ≠ 0 := by linarith
  have hα1 : (α : ℝ) - 1 ≠ 0 := by linarith
  have hpow_gt : (1 : ℝ) < (α : ℝ) ^ t := one_lt_pow₀ (by linarith) (by omega)
  have hpow0 : (α : ℝ) ^ t ≠ 0 := by positivity
  have hden : 1 - ((α : ℝ) ^ t)⁻¹ ≠ 0 := by
    have : ((α : ℝ) ^ t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
    linarith
  have hinv_ne1 : (α : ℝ)⁻¹ - 1 ≠ 0 := by
    have : (α : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hsum_geom :
      ∑ j : Fin t, ((α : ℝ) ^ (j.val + 1))⁻¹ = (1 - ((α : ℝ) ^ t)⁻¹) / ((α : ℝ) - 1) := by
    have hinv : ∀ j : Fin t, ((α : ℝ) ^ (j.val + 1))⁻¹ = ((α : ℝ)⁻¹) * ((α : ℝ)⁻¹) ^ j.val := by
      intro j; rw [pow_succ', mul_inv, inv_pow]
    simp_rw [hinv, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => ((α : ℝ)⁻¹) ^ k) t,
      geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
    rw [inv_pow]
    have h1α : 1 - (α : ℝ) ≠ 0 := by linarith
    field_simp [hα0, hα1, h1α, hpow0, hinv_ne1]
    ring
  unfold geomProb
  rw [← Finset.mul_sum, hsum_geom]
  have hpow_ne1 : (α : ℝ) ^ t - 1 ≠ 0 := by linarith
  field_simp [hden, hα1, hpow0, hpow_ne1]

/-- Nonnegativity of `geomProb`. -/
theorem geomProb_nonneg {α t : Nat} (hα : 2 ≤ α) (ht : 1 ≤ t) (j : Fin t) :
    0 ≤ geomProb α t j := by
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hα1 : 0 ≤ (α : ℝ) - 1 := by linarith
  have hpow_gt : (1 : ℝ) < (α : ℝ) ^ t := one_lt_pow₀ (by linarith) (by omega)
  have hden : 0 < 1 - ((α : ℝ) ^ t)⁻¹ := by
    have : ((α : ℝ) ^ t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
    linarith
  unfold geomProb
  positivity

/-- Lower bound on the tail probability `Pr[r ≥ k]` when `1 ≤ k ≤ t`: at least `β · α^{-k}`. -/
theorem geomProb_tail_ge {α t : Nat} (hα : 2 ≤ α) (ht : 1 ≤ t) {k : Nat} (hk1 : 1 ≤ k)
    (hkt : k ≤ t) :
    ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) * ((α : ℝ) ^ k)⁻¹ ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin t => k ≤ j.val + 1), geomProb α t j := by
  let j₀ : Fin t := ⟨k - 1, by omega⟩
  have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin t => k ≤ j.val + 1) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [j₀]; omega
  have hsingle := Finset.single_le_sum (fun j _ => geomProb_nonneg hα ht j) hmem
  have hj₀eq : j₀.val + 1 = k := by dsimp only [j₀]; omega
  simpa [geomProb, hj₀eq] using hsingle

/-- Upper bound on the tail probability `Pr[r ≥ k - 1]` for any `k : ℕ`: at most
`2 * α^2 * α^{-k}`. -/
theorem geomProb_tail_le {α t : Nat} (hα : 2 ≤ α) (ht : 1 ≤ t) (k : Nat) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin t => k ≤ j.val + 2), geomProb α t j ≤
      2 * (α : ℝ) ^ 2 * ((α : ℝ) ^ k)⁻¹ := by
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hα0 : (α : ℝ) ≠ 0 := by linarith
  have hα1 : (α : ℝ) - 1 ≠ 0 := by linarith
  have hpow_ge : (2 : ℝ) ≤ (α : ℝ) ^ t := by
    calc (2 : ℝ) ≤ (α : ℝ) ^ 1 := by simpa using hαr
      _ ≤ (α : ℝ) ^ t := pow_le_pow_right₀ (by linarith) ht
  have hden_ge : (1 : ℝ) / 2 ≤ 1 - ((α : ℝ) ^ t)⁻¹ := by
    have : ((α : ℝ) ^ t)⁻¹ ≤ (1 : ℝ) / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    linarith
  by_cases hk2 : k ≤ 2
  · have hle1 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin t => k ≤ j.val + 2), geomProb α t j ≤ 1 := by
      calc _ ≤ ∑ j : Fin t, geomProb α t j :=
            Finset.sum_le_univ_sum_of_nonneg (geomProb_nonneg hα ht)
        _ = 1 := sum_geomProb_eq_one hα ht
    have hpow_le : (α : ℝ) ^ k ≤ (α : ℝ) ^ 2 := pow_le_pow_right₀ (by linarith) hk2
    have hge1 : (1 : ℝ) ≤ 2 * (α : ℝ) ^ 2 * ((α : ℝ) ^ k)⁻¹ := by
      have : (1 : ℝ) ≤ (α : ℝ) ^ 2 * ((α : ℝ) ^ k)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact hpow_le
      linarith
    exact hle1.trans hge1
  · push Not at hk2
    set s := k - 2
    by_cases hst : t ≤ s
    · have hempty :
          (Finset.univ.filter fun j : Fin t => k ≤ j.val + 2) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le]
        omega
      rw [hempty, Finset.sum_empty]
      positivity
    · push Not at hst
      have hfilt :
          ∑ j ∈ Finset.univ.filter (fun j : Fin t => k ≤ j.val + 2), geomProb α t j =
            ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin t => s ≤ j.val), ((α : ℝ) ^ (j.val + 1))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr ?_ fun j _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt]
      have htail :
          ∑ j ∈ Finset.univ.filter (fun j : Fin t => s ≤ j.val), ((α : ℝ) ^ (j.val + 1))⁻¹ ≤
            ((α : ℝ) ^ s)⁻¹ / ((α : ℝ) - 1) := by
        have hsub :
            ∑ j ∈ Finset.univ.filter (fun j : Fin t => s ≤ j.val), ((α : ℝ) ^ (j.val + 1))⁻¹ =
              ((α : ℝ) ^ s)⁻¹ *
                ∑ u ∈ Finset.range (t - s), ((α : ℝ)⁻¹) * ((α : ℝ)⁻¹) ^ u := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun j => j.val - s) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ heq
            rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
            dsimp only at heq
            exact Fin.ext (by omega)
          · intro u hu
            rw [Finset.mem_coe, Finset.mem_range] at hu
            refine ⟨⟨u + s, by omega⟩, ?_, by simp⟩
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
          · intro j hj
            rw [Finset.mem_filter] at hj
            have hadd : j.val + 1 = s + (j.val - s) + 1 := by omega
            rw [hadd, pow_succ, pow_add, mul_inv, mul_inv, inv_pow]
            ring
        rw [hsub, ← Finset.mul_sum, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
        have hflip :
            (((α : ℝ)⁻¹) ^ (t - s) - 1) / ((α : ℝ)⁻¹ - 1) =
              (1 - ((α : ℝ)⁻¹) ^ (t - s)) / (1 - (α : ℝ)⁻¹) := by
          have h1 : (α : ℝ)⁻¹ - 1 = -(1 - (α : ℝ)⁻¹) := by ring
          have h2 : ((α : ℝ)⁻¹) ^ (t - s) - 1 = -(1 - ((α : ℝ)⁻¹) ^ (t - s)) := by ring
          rw [h1, h2, neg_div_neg_eq]
        rw [hflip]
        have h1 : (1 - ((α : ℝ)⁻¹) ^ (t - s)) / (1 - (α : ℝ)⁻¹) ≤ 1 / (1 - (α : ℝ)⁻¹) := by
          refine div_le_div_of_nonneg_right ?_ ?_
          · have : (0 : ℝ) ≤ ((α : ℝ)⁻¹) ^ (t - s) := by positivity
            linarith
          · have : (α : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            linarith
        have h2 : ((α : ℝ)⁻¹) * (1 / (1 - (α : ℝ)⁻¹)) = 1 / ((α : ℝ) - 1) := by
          have hinv_ne1 : 1 - (α : ℝ)⁻¹ ≠ 0 := by
            have : (α : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            linarith
          field_simp [hα0, hα1, hinv_ne1]
        calc ((α : ℝ) ^ s)⁻¹ * (((α : ℝ)⁻¹) * ((1 - ((α : ℝ)⁻¹) ^ (t - s)) / (1 - (α : ℝ)⁻¹)))
            ≤ ((α : ℝ) ^ s)⁻¹ * (((α : ℝ)⁻¹) * (1 / (1 - (α : ℝ)⁻¹))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
                (by positivity)
          _ = ((α : ℝ) ^ s)⁻¹ / ((α : ℝ) - 1) := by rw [h2]; ring
      have hfactor : 0 ≤ ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) := by
        have hα_sub : 0 ≤ (α : ℝ) - 1 := by linarith
        have hden_pos : 0 < 1 - ((α : ℝ) ^ t)⁻¹ := by linarith
        exact div_nonneg hα_sub (le_of_lt hden_pos)
      calc ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin t => s ≤ j.val), ((α : ℝ) ^ (j.val + 1))⁻¹
          ≤ ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) * (((α : ℝ) ^ s)⁻¹ / ((α : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left htail hfactor
        _ = ((α : ℝ) ^ s)⁻¹ / (1 - ((α : ℝ) ^ t)⁻¹) := by
            field_simp [hα1]
        _ ≤ ((α : ℝ) ^ s)⁻¹ / ((1 : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
        _ = 2 * (α : ℝ) ^ 2 * ((α : ℝ) ^ k)⁻¹ := by
            have hk_eq : k = s + 2 := by omega
            rw [hk_eq, pow_add, mul_inv]
            field_simp [hα0]

/-- Pushforward from a product distribution `Fin m → Fin t` to a product Bernoulli distribution
`Fin m → Bool` via coordinate indicator predicates `P : Fin m → Fin t → Bool` and Boolean event
`Q : (Fin m → Bool) → Bool`. -/
theorem sum_prod_indicator_pushforward {m t : Nat} {q : Fin t → ℝ} (hq : ∑ j : Fin t, q j = 1)
    (P : Fin m → Fin t → Bool) (Q : (Fin m → Bool) → Bool) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin t => Q (fun i => P i (r i)) = true),
        (∏ i : Fin m, q (r i)) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => Q ω = true),
        prodWeight (fun i => ∑ j ∈ Finset.univ.filter (fun j => P i j = true), q j) ω := by
  let f : (Fin m → Fin t) → (Fin m → Bool) := fun r i => P i (r i)
  have hmaps :
      ∀ r ∈ Finset.univ.filter (fun r : Fin m → Fin t => Q (f r) = true),
        f r ∈ Finset.univ.filter (fun ω => Q ω = true) := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, hr.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have hfib :
      (Finset.univ.filter (fun r : Fin m → Fin t => Q (f r) = true)).filter (fun r => f r = ω) =
        Fintype.piFinset (fun i : Fin m => Finset.univ.filter (fun j : Fin t => P i j = ω i)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, f]
    constructor
    · intro h i; exact congrFun h.2 i
    · intro h
      have hfeq : (fun i => P i (r i)) = ω := funext h
      exact ⟨hfeq ▸ (Finset.mem_filter.mp hω).2, hfeq⟩
  rw [hfib, ← Finset.prod_univ_sum]
  unfold prodWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hωi : ω i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpart :
        (∑ j ∈ Finset.univ.filter (fun j : Fin t => P i j = true), q j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin t => P i j = false), q j) = ∑ j : Fin t, q j := by
      rw [← Finset.sum_union]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases P i j <;> simp
      · rw [Finset.disjoint_filter]
        intro j _ h1 h2; rw [h1] at h2; cases h2
    linarith
  · simp

/-- Union bound for finite sums of a nonnegative real function over a `biUnion`. -/
theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu : ∑ b ∈ t a ∪ s.biUnion t, f b + ∑ b ∈ t a ∩ s.biUnion t, f b =
          ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := Finset.sum_union_inter
      have hi : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith

/-- Case 1 failure bound for `pigeon_filter_lemma`: when `W(v) ≥ 13 w₀ / α`, fewer than `w₀`
coordinates satisfy `v i ≤ r i + 1` with probability at most `exp(-2 w₀)`. -/
theorem pigeon_filter_case1_bound {m w₀ α t : Nat}
    (hα : 2 ≤ α) (hw₀ : α ^ 2 ≤ w₀) (ht1 : 1 ≤ t)
    (hmt2 : (m : ℝ) < (α : ℝ) ^ (t + 2))
    (v : Fin m → Nat) (hvpos : ∀ i, 1 ≤ v i)
    (hW : 13 * (w₀ : ℝ) / (α : ℝ) ≤ filterWeight α v) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin t =>
        (Finset.univ.filter fun i : Fin m => v i ≤ (r i).val + 1).card < w₀),
        (∏ i : Fin m, geomProb α t (r i)) ≤ Real.exp (-2 * (w₀ : ℝ)) := by
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hw₀4 : 4 ≤ w₀ := by nlinarith
  let q : Fin t → ℝ := geomProb α t
  have hq_nonneg : ∀ j, 0 ≤ q j := geomProb_nonneg hα ht1
  have hq_sum : ∑ j : Fin t, q j = 1 := sum_geomProb_eq_one hα ht1
  let P : Fin m → Fin t → Bool := fun i j => decide (v i ≤ t ∧ v i ≤ j.val + 1)
  let p : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j => P i j = true), q j
  have hp0 : ∀ i, 0 ≤ p i := fun i => Finset.sum_nonneg fun j _ => hq_nonneg j
  have hp1 : ∀ i, p i ≤ 1 := fun i =>
    (Finset.sum_le_univ_sum_of_nonneg hq_nonneg).trans (le_of_eq hq_sum)
  have htrunc :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => t < v i),
          ((α : ℝ) ^ (v i))⁻¹ < (α : ℝ) := by
    have hle :
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => t < v i),
            ((α : ℝ) ^ (v i))⁻¹ ≤
          (m : ℝ) * ((α : ℝ) ^ (t + 1))⁻¹ := by
      calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin m => t < v i),
                ((α : ℝ) ^ (t + 1))⁻¹ := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_filter] at hi
            exact inv_anti₀ (by positivity)
              (pow_le_pow_right₀ (by linarith) (by omega))
        _ = ((Finset.univ.filter (fun i : Fin m => t < v i)).card : ℝ) *
              ((α : ℝ) ^ (t + 1))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * ((α : ℝ) ^ (t + 1))⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcm : (Finset.univ.filter (fun i : Fin m => t < v i)).card ≤ m := by
              simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
            exact_mod_cast hcm
    have hlt : (m : ℝ) * ((α : ℝ) ^ (t + 1))⁻¹ < (α : ℝ) := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      simpa [pow_succ, mul_comm] using hmt2
    exact lt_of_le_of_lt hle hlt
  have hkeep :
      12 * (w₀ : ℝ) / (α : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => v i ≤ t),
          ((α : ℝ) ^ (v i))⁻¹ := by
    have hsplit :
        filterWeight α v =
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => v i ≤ t),
            ((α : ℝ) ^ (v i))⁻¹) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => t < v i),
            ((α : ℝ) ^ (v i))⁻¹) := by
      unfold filterWeight
      rw [← Finset.sum_union]
      · congr 1; ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => le_or_gt (v i) t, fun _ => trivial⟩
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hαw : (α : ℝ) ≤ (w₀ : ℝ) / (α : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      have hsq : ((α : ℝ) ^ 2) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀
      nlinarith only [hsq]
    have h13 : 13 * (w₀ : ℝ) / (α : ℝ) = 12 * (w₀ : ℝ) / (α : ℝ) + (w₀ : ℝ) / (α : ℝ) := by ring
    linarith only [hW, hsplit, htrunc, hαw, h13]
  have hμ_ge : 6 * (w₀ : ℝ) ≤ ∑ i : Fin m, p i := by
    have hpow_gt : (1 : ℝ) < (α : ℝ) ^ t := one_lt_pow₀ (by linarith) (by omega)
    have hden_pos : 0 < 1 - ((α : ℝ) ^ t)⁻¹ := by
      have : ((α : ℝ) ^ t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
      linarith
    have hβ_nn : 0 ≤ ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) :=
      div_nonneg (by linarith) (le_of_lt hden_pos)
    have hβ : ((α : ℝ) / 2) ≤ ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) := by
      have hden_le : 1 - ((α : ℝ) ^ t)⁻¹ ≤ 1 := by
        have : (0 : ℝ) ≤ ((α : ℝ) ^ t)⁻¹ := by positivity
        linarith
      calc (α : ℝ) / 2 ≤ (α : ℝ) - 1 := by linarith
        _ = ((α : ℝ) - 1) / 1 := (div_one _).symm
        _ ≤ ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) :=
            div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin m => v i ≤ t),
        ((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) * ((α : ℝ) ^ (v i))⁻¹ ≤ p i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hp_eq : p i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin t => v i ≤ j.val + 1), q j := by
        dsimp only [p, P]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [hi.2]
      rw [hp_eq]
      exact geomProb_tail_ge hα ht1 (hvpos i) hi.2
    calc 6 * (w₀ : ℝ) = ((α : ℝ) / 2) * (12 * (w₀ : ℝ) / (α : ℝ)) := by
          field_simp [show (α : ℝ) ≠ 0 by linarith]
          ring
      _ ≤ (((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => v i ≤ t),
              ((α : ℝ) ^ (v i))⁻¹ :=
          mul_le_mul hβ hkeep (by positivity) hβ_nn
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin m => v i ≤ t),
            (((α : ℝ) - 1) / (1 - ((α : ℝ) ^ t)⁻¹) * ((α : ℝ) ^ (v i))⁻¹) :=
          Finset.mul_sum ..
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => v i ≤ t), p i :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ i : Fin m, p i := Finset.sum_le_univ_sum_of_nonneg hp0
  set μ := ∑ i : Fin m, p i
  have hw_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < μ := by linarith only [hμ_ge, hw_pos]
  let Q : (Fin m → Bool) → Bool := fun ω => decide (countTrue ω < w₀)
  have hsub :
      (Finset.univ.filter fun r : Fin m → Fin t =>
        (Finset.univ.filter fun i : Fin m => v i ≤ (r i).val + 1).card < w₀) ⊆
      (Finset.univ.filter fun r : Fin m → Fin t => Q (fun i => P i (r i)) = true) := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [Q]
    rw [decide_eq_true_eq]
    have hct_le : countTrue (fun i => P i (r i)) ≤
        (Finset.univ.filter fun i : Fin m => v i ≤ (r i).val + 1).card := by
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      dsimp only [P] at hi
      rw [decide_eq_true_eq] at hi
      exact ⟨Finset.mem_univ _, hi.2.2⟩
    omega
  have hsubQ :
      (Finset.univ.filter fun ω : Fin m → Bool => Q ω = true) ⊆
      (Finset.univ.filter fun ω : Fin m → Bool => μ - (w₀ : ℝ) ≤ μ - (countTrue ω : ℝ)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [Q] at hω
    rw [decide_eq_true_eq] at hω
    have hle : (countTrue ω : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast le_of_lt hω.2
    linarith only [hle]
  have hstep1 :
      ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin t =>
          (Finset.univ.filter fun i : Fin m => v i ≤ (r i).val + 1).card < w₀),
          (∏ i : Fin m, q (r i)) ≤
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => Q ω = true), prodWeight p ω := by
    calc _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin t => Q (fun i => P i (r i)) = true),
              (∏ i : Fin m, q (r i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
              Finset.prod_nonneg fun i _ => hq_nonneg (r i)
      _ = ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => Q ω = true), prodWeight p ω :=
            sum_prod_indicator_pushforward hq_sum P Q
  have hstep2 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => Q ω = true), prodWeight p ω ≤
        Real.exp (- (μ - (w₀ : ℝ)) ^ 2 / (2 * μ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsubQ fun ω _ _ => prodWeight_nonneg hp0 hp1 ω).trans
      (chernoff_lower_tail hp0 hp1 (by linarith only [hμ_ge, hw_pos]) hμ_pos)
  have hstep3 : Real.exp (- (μ - (w₀ : ℝ)) ^ 2 / (2 * μ)) ≤ Real.exp (-2 * (w₀ : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by linarith only [hμ_pos])]
    nlinarith only [hμ_ge, hw_pos]
  exact (hstep1.trans hstep2).trans hstep3

/-- Case 2 failure bound for `pigeon_filter_lemma`: when `W(v) < 13 w₀ / α`, more than
`65 α w₀` coordinates satisfy `v i ≤ r i + 2` with probability at most `exp(-2 w₀)`. -/
theorem pigeon_filter_case2_bound {m w₀ α t : Nat}
    (hα : 2 ≤ α) (hw₀ : α ^ 2 ≤ w₀) (ht1 : 1 ≤ t)
    (v : Fin m → Nat) (hW : filterWeight α v < 13 * (w₀ : ℝ) / (α : ℝ)) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin t =>
        65 * α * w₀ < (Finset.univ.filter fun i : Fin m => v i ≤ (r i).val + 2).card),
        (∏ i : Fin m, geomProb α t (r i)) ≤ Real.exp (-2 * (w₀ : ℝ)) := by
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hw₀4 : 4 ≤ w₀ := by nlinarith
  let q : Fin t → ℝ := geomProb α t
  have hq_nonneg : ∀ j, 0 ≤ q j := geomProb_nonneg hα ht1
  have hq_sum : ∑ j : Fin t, q j = 1 := sum_geomProb_eq_one hα ht1
  let P : Fin m → Fin t → Bool := fun i j => decide (v i ≤ j.val + 2)
  let p : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j => P i j = true), q j
  have hp0 : ∀ i, 0 ≤ p i := fun i => Finset.sum_nonneg fun j _ => hq_nonneg j
  have hp1 : ∀ i, p i ≤ 1 := fun i =>
    (Finset.sum_le_univ_sum_of_nonneg hq_nonneg).trans (le_of_eq hq_sum)
  have hμ_le : ∑ i : Fin m, p i ≤ 26 * (α : ℝ) * (w₀ : ℝ) := by
    have h1 : ∀ i : Fin m, p i ≤ 2 * (α : ℝ) ^ 2 * ((α : ℝ) ^ (v i))⁻¹ := by
      intro i
      have hp_eq : p i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin t => v i ≤ j.val + 2), q j := by
        dsimp only [p, P]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp
      rw [hp_eq]
      exact geomProb_tail_le hα ht1 (v i)
    calc ∑ i : Fin m, p i
        ≤ ∑ i : Fin m, 2 * (α : ℝ) ^ 2 * ((α : ℝ) ^ (v i))⁻¹ :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = 2 * (α : ℝ) ^ 2 * filterWeight α v := (Finset.mul_sum ..).symm
      _ ≤ 2 * (α : ℝ) ^ 2 * (13 * (w₀ : ℝ) / (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hW) (by positivity)
      _ = 26 * (α : ℝ) * (w₀ : ℝ) := by
          field_simp [show (α : ℝ) ≠ 0 by linarith]
          ring
  set μ := ∑ i : Fin m, p i
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => hp0 i
  have hw_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  let Q : (Fin m → Bool) → Bool := fun ω => decide (65 * α * w₀ < countTrue ω)
  have hsub :
      (Finset.univ.filter fun r : Fin m → Fin t =>
        65 * α * w₀ < (Finset.univ.filter fun i : Fin m => v i ≤ (r i).val + 2).card) ⊆
      (Finset.univ.filter fun r : Fin m → Fin t => Q (fun i => P i (r i)) = true) := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [Q]
    rw [decide_eq_true_eq]
    have hct_eq : countTrue (fun i => P i (r i)) =
        (Finset.univ.filter fun i : Fin m => v i ≤ (r i).val + 2).card := by
      unfold countTrue; congr 1; ext i; simp [P]
    rw [hct_eq]
    exact hr.2
  have hsubQ :
      (Finset.univ.filter fun ω : Fin m → Bool => Q ω = true) ⊆
      (Finset.univ.filter fun ω : Fin m → Bool =>
        65 * (α : ℝ) * (w₀ : ℝ) - μ ≤ (countTrue ω : ℝ) - μ) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [Q] at hω
    rw [decide_eq_true_eq] at hω
    have hgt : ((65 * α * w₀ : Nat) : ℝ) < (countTrue ω : ℝ) := by exact_mod_cast hω.2
    push_cast at hgt
    linarith only [hgt]
  have hstep1 :
      ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin t =>
          65 * α * w₀ < (Finset.univ.filter fun i : Fin m => v i ≤ (r i).val + 2).card),
          (∏ i : Fin m, q (r i)) ≤
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => Q ω = true), prodWeight p ω := by
    calc _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin t => Q (fun i => P i (r i)) = true),
              (∏ i : Fin m, q (r i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
              Finset.prod_nonneg fun i _ => hq_nonneg (r i)
      _ = ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => Q ω = true), prodWeight p ω :=
            sum_prod_indicator_pushforward hq_sum P Q
  have hδ0 : 0 ≤ 65 * (α : ℝ) * (w₀ : ℝ) - μ := by nlinarith only [hμ_le, hαr, hw_pos]
  have hstep2 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => Q ω = true), prodWeight p ω ≤
        Real.exp (- (65 * (α : ℝ) * (w₀ : ℝ) - μ) ^ 2 /
          (2 * μ + (65 * (α : ℝ) * (w₀ : ℝ) - μ))) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsubQ fun ω _ _ => prodWeight_nonneg hp0 hp1 ω).trans
      (chernoff_upper_tail hp0 hp1 hδ0)
  have hstep3 :
      Real.exp (- (65 * (α : ℝ) * (w₀ : ℝ) - μ) ^ 2 /
        (2 * μ + (65 * (α : ℝ) * (w₀ : ℝ) - μ))) ≤ Real.exp (-2 * (w₀ : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hden_pos : 0 < 2 * μ + (65 * (α : ℝ) * (w₀ : ℝ) - μ) := by
      nlinarith only [hμ0, hαr, hw_pos]
    rw [div_le_iff₀ hden_pos]
    nlinarith only [hμ_le, hμ0, hαr, hw_pos]
  exact (hstep1.trans hstep2).trans hstep3

/-- **Lemma 3.1 (Parameterized Geometric Pigeon Filtering):** Given `L` positive integer vectors
`rVec : Fin L → Fin m → ℕ`, parameters `α ≥ 2`, `w₀ ≥ α²`, `α² ≤ m`, and `Real.log L < w₀`,
there exists a threshold vector `r : Fin m → ℕ` with `1 ≤ r i ≤ ⌊ln m / ln α⌋ - 1` such that
for every `ℓ : Fin L`, either `|{i | rVec ℓ i ≤ r i}| ≥ w₀` or
`|{i | rVec ℓ i ≤ r i + 1}| ≤ 65 * α * w₀`. -/
theorem pigeon_filter_lemma {L m w₀ α : Nat}
    (hα : 2 ≤ α) (hw₀ : α ^ 2 ≤ w₀) (hL : Real.log (L : ℝ) < (w₀ : ℝ)) (hm : α ^ 2 ≤ m)
    (rVec : Fin L → Fin m → Nat) (hrpos : ∀ ℓ i, 1 ≤ rVec ℓ i) :
    let t := Nat.floor (Real.log (m : ℝ) / Real.log (α : ℝ)) - 1
    ∃ r : Fin m → Nat,
      (∀ i : Fin m, 1 ≤ r i ∧ r i ≤ t) ∧
      ∀ ℓ : Fin L,
        w₀ ≤ (Finset.univ.filter fun i : Fin m => rVec ℓ i ≤ r i).card ∨
        (Finset.univ.filter fun i : Fin m => rVec ℓ i ≤ r i + 1).card ≤ 65 * α * w₀ := by
  classical
  intro t
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hlogα : 0 < Real.log (α : ℝ) := Real.log_pos (by linarith)
  have hmr : ((α : ℝ) ^ 2) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have h2le : (2 : ℝ) ≤ Real.log (m : ℝ) / Real.log (α : ℝ) := by
    rw [le_div_iff₀ hlogα]
    have hlog2 : Real.log ((α : ℝ) ^ 2) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hmr
    rw [Real.log_pow] at hlog2
    simpa using hlog2
  have hfl2 : 2 ≤ Nat.floor (Real.log (m : ℝ) / Real.log (α : ℝ)) := Nat.le_floor h2le
  have ht1 : 1 ≤ t := by dsimp only [t]; omega
  by_cases hL0 : L = 0
  · refine ⟨fun _ => 1, fun _ => ⟨le_rfl, ht1⟩, fun ℓ => ?_⟩
    exact False.elim (by have := ℓ.isLt; omega)
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    have hw₀4 : 4 ≤ w₀ := by nlinarith
    have hmt2 : (m : ℝ) < (α : ℝ) ^ (t + 2) := by
      have hlt_fl : Real.log (m : ℝ) / Real.log (α : ℝ) < ((t + 2 : Nat) : ℝ) := by
        have hfl_lt := Nat.lt_floor_add_one (Real.log (m : ℝ) / Real.log (α : ℝ))
        have hteq : t + 2 = Nat.floor (Real.log (m : ℝ) / Real.log (α : ℝ)) + 1 := by
          dsimp only [t]; omega
        rw [hteq]
        exact_mod_cast hfl_lt
      have hlog_lt : Real.log (m : ℝ) < Real.log ((α : ℝ) ^ (t + 2)) := by
        rw [Real.log_pow]
        exact (div_lt_iff₀ hlogα).mp hlt_fl
      exact (Real.log_lt_log_iff hm_pos (by positivity)).mp hlog_lt
    let q : Fin t → ℝ := geomProb α t
    have hq_nonneg : ∀ j, 0 ≤ q j := geomProb_nonneg hα ht1
    have hq_sum : ∑ j : Fin t, q j = 1 := sum_geomProb_eq_one hα ht1
    let bad : Fin L → Finset (Fin m → Fin t) := fun ℓ =>
      if 13 * (w₀ : ℝ) / (α : ℝ) ≤ filterWeight α (rVec ℓ) then
        Finset.univ.filter fun r : Fin m → Fin t =>
          (Finset.univ.filter fun i : Fin m => rVec ℓ i ≤ (r i).val + 1).card < w₀
      else
        Finset.univ.filter fun r : Fin m → Fin t =>
          65 * α * w₀ < (Finset.univ.filter fun i : Fin m => rVec ℓ i ≤ (r i).val + 2).card
    have hbad_bound : ∀ ℓ : Fin L,
        ∑ r ∈ bad ℓ, (∏ i : Fin m, q (r i)) ≤ Real.exp (-2 * (w₀ : ℝ)) := by
      intro ℓ
      dsimp only [bad]
      split_ifs with hW
      · exact pigeon_filter_case1_bound hα hw₀ ht1 hmt2 (rVec ℓ) (hrpos ℓ) hW
      · exact pigeon_filter_case2_bound hα hw₀ ht1 (rVec ℓ) (lt_of_not_ge hW)
    have htotal : ∑ r : Fin m → Fin t, (∏ i : Fin m, q (r i)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) j => q j)]
      simp [hq_sum]
    have hunion_lt :
        ∑ r ∈ (Finset.univ : Finset (Fin L)).biUnion bad, (∏ i : Fin m, q (r i)) < 1 := by
      have h1 :
          ∑ r ∈ (Finset.univ : Finset (Fin L)).biUnion bad, (∏ i : Fin m, q (r i)) ≤
            ∑ ℓ : Fin L, ∑ r ∈ bad ℓ, (∏ i : Fin m, q (r i)) :=
        sum_biUnion_le_of_nonneg Finset.univ bad fun r =>
          Finset.prod_nonneg fun i _ => hq_nonneg (r i)
      have h2 :
          ∑ ℓ : Fin L, ∑ r ∈ bad ℓ, (∏ i : Fin m, q (r i)) ≤
            (L : ℝ) * Real.exp (-2 * (w₀ : ℝ)) := by
        calc _ ≤ ∑ _ℓ : Fin L, Real.exp (-2 * (w₀ : ℝ)) :=
              Finset.sum_le_sum fun ℓ _ => hbad_bound ℓ
          _ = (L : ℝ) * Real.exp (-2 * (w₀ : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
      have hL_lt : (L : ℝ) < Real.exp (w₀ : ℝ) := by
        rw [← Real.exp_log hL_pos_r]
        exact Real.exp_lt_exp.mpr hL
      have h3 : (L : ℝ) * Real.exp (-2 * (w₀ : ℝ)) < 1 := by
        calc (L : ℝ) * Real.exp (-2 * (w₀ : ℝ))
            < Real.exp (w₀ : ℝ) * Real.exp (-2 * (w₀ : ℝ)) :=
              mul_lt_mul_of_pos_right hL_lt (Real.exp_pos _)
          _ = Real.exp (-(w₀ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ < Real.exp 0 := Real.exp_lt_exp.mpr (by
                have hw_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr (by omega)
                linarith)
          _ = 1 := Real.exp_zero
      exact lt_of_le_of_lt (h1.trans h2) h3
    have hexists_good : ∃ r : Fin m → Fin t, r ∉ (Finset.univ : Finset (Fin L)).biUnion bad := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin m → Fin t)) ⊆
          (Finset.univ : Finset (Fin L)).biUnion bad := fun r _ => hall r
      have hge : 1 ≤ ∑ r ∈ (Finset.univ : Finset (Fin L)).biUnion bad, (∏ i : Fin m, q (r i)) := by
        rw [← htotal]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
          Finset.prod_nonneg fun i _ => hq_nonneg (r i)
      linarith
    obtain ⟨r, hr_good⟩ := hexists_good
    refine ⟨fun i => (r i).val + 1, fun i => ⟨Nat.succ_pos _, Nat.succ_le_of_lt (r i).isLt⟩,
      fun ℓ => ?_⟩
    have hnot : r ∉ bad ℓ := fun hmem =>
      hr_good (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ _, hmem⟩)
    dsimp only [bad] at hnot
    split_ifs at hnot with hW
    · left
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      exact hnot (Finset.mem_univ _)
    · right
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      have hle := hnot (Finset.mem_univ _)
      have hfilt_eq :
          (Finset.univ.filter fun i : Fin m => rVec ℓ i ≤ (r i).val + 1 + 1) =
          (Finset.univ.filter fun i : Fin m => rVec ℓ i ≤ (r i).val + 2) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt_eq]
      exact hle

/-! ## Section 5: Random Bipartite Graph Boundary Expansion (`Lemma 2.2`) -/

/-- The uniform sample space `G(m, n, d)` of `d`-left-regular bipartite graphs with `m` left
vertices and `n` right vertices. -/
def graphChoices (m n d : Nat) : Finset (BipartiteGraph m n) :=
  Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin n)).powersetCard d

/-- Cardinality of `graphChoices m n d`: `(Nat.choose n d) ^ m`. -/
theorem graphChoices_card (m n d : Nat) :
    (graphChoices m n d).card = (Nat.choose n d) ^ m := by
  unfold graphChoices
  rw [Fintype.card_piFinset]
  simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Elementary binomial ratio bound: `Nat.choose k d / Nat.choose n d ≤ (k / n) ^ d` for
`d ≤ n` and `k ≤ n`. -/
theorem choose_ratio_le_pow {n k d : Nat} (hdn : d ≤ n) (hkn : k ≤ n) :
    (Nat.choose k d : ℝ) / (Nat.choose n d : ℝ) ≤ ((k : ℝ) / (n : ℝ)) ^ d := by
  by_cases hn0 : n = 0
  · subst hn0
    have hd0 : d = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hd0; subst hk0; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hch_pos : (0 : ℝ) < (Nat.choose n d : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hdn)
    rw [div_le_iff₀ hch_pos]
    have hfac : ∀ j : Nat, j ≤ d →
        (Nat.descFactorial k j : ℝ) * (n : ℝ) ^ j ≤
          (k : ℝ) ^ j * (Nat.descFactorial n j : ℝ) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
          push_cast
          have hstep : ((k - j : Nat) : ℝ) * (n : ℝ) ≤ (k : ℝ) * ((n - j : Nat) : ℝ) := by
            by_cases hjk : j ≤ k
            · have hjn : j ≤ n := by omega
              rw [Nat.cast_sub hjk, Nat.cast_sub hjn]
              have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
              nlinarith
            · have hkj0 : k - j = 0 := by omega
              rw [hkj0, Nat.cast_zero, zero_mul]
              positivity
          calc ((k - j : Nat) : ℝ) * (Nat.descFactorial k j : ℝ) * (n : ℝ) ^ (j + 1)
              = (((k - j : Nat) : ℝ) * (n : ℝ)) * ((Nat.descFactorial k j : ℝ) * (n : ℝ) ^ j) := by
                  rw [pow_succ]; ring
            _ ≤ ((k : ℝ) * ((n - j : Nat) : ℝ)) * ((k : ℝ) ^ j * (Nat.descFactorial n j : ℝ)) :=
                mul_le_mul hstep (ih (by omega)) (by positivity) (by positivity)
            _ = (k : ℝ) ^ (j + 1) * (((n - j : Nat) : ℝ) * (Nat.descFactorial n j : ℝ)) := by
                  rw [pow_succ]; ring
    have hdesc := hfac d le_rfl
    have hdk : (Nat.choose k d : ℝ) * (Nat.factorial d : ℝ) = (Nat.descFactorial k d : ℝ) := by
      have hnat : Nat.choose k d * Nat.factorial d = Nat.descFactorial k d := by
        rw [Nat.mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose k d).symm
      exact_mod_cast hnat
    have hdn_eq : (Nat.choose n d : ℝ) * (Nat.factorial d : ℝ) = (Nat.descFactorial n d : ℝ) := by
      have hnat : Nat.choose n d * Nat.factorial d = Nat.descFactorial n d := by
        rw [Nat.mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose n d).symm
      exact_mod_cast hnat
    have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hmul :
        (Nat.choose k d : ℝ) * (n : ℝ) ^ d * (Nat.factorial d : ℝ) ≤
          (k : ℝ) ^ d * (Nat.choose n d : ℝ) * (Nat.factorial d : ℝ) := by
      calc (Nat.choose k d : ℝ) * (n : ℝ) ^ d * (Nat.factorial d : ℝ)
          = ((Nat.choose k d : ℝ) * (Nat.factorial d : ℝ)) * (n : ℝ) ^ d := by ring
        _ = (Nat.descFactorial k d : ℝ) * (n : ℝ) ^ d := by rw [hdk]
        _ ≤ (k : ℝ) ^ d * (Nat.descFactorial n d : ℝ) := hdesc
        _ = (k : ℝ) ^ d * ((Nat.choose n d : ℝ) * (Nat.factorial d : ℝ)) := by rw [hdn_eq]
        _ = (k : ℝ) ^ d * (Nat.choose n d : ℝ) * (Nat.factorial d : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hfac_pos

/-- Elementary Stirling-free binomial upper bound: `Nat.choose n k ≤ (e · n / k) ^ k` for `1 ≤ k`. -/
theorem choose_le_exp_pow {n k : Nat} (hk : 1 ≤ k) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have h2 : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h3 : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (Nat.factorial k : ℝ) :=
    (div_le_iff₀ hfac_pos).mp h2
  have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexpk] at h3
  rw [div_pow, le_div_iff₀ (by positivity)]
  have hmul :
      (Nat.choose n k : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ) ≤
        (Real.exp 1 * (n : ℝ)) ^ k * (Nat.factorial k : ℝ) := by
    calc (Nat.choose n k : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ)
        = ((Nat.choose n k : ℝ) * (Nat.factorial k : ℝ)) * (k : ℝ) ^ k := by ring
      _ ≤ (n : ℝ) ^ k * (Real.exp 1 ^ k * (Nat.factorial k : ℝ)) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = (Real.exp 1 * (n : ℝ)) ^ k * (Nat.factorial k : ℝ) := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_right hmul hfac_pos

/-- Number of graphs in `graphChoices m n Δ` mapping every vertex in `S` into a fixed right set
`T` is `(Nat.choose T.card Δ) ^ S.card * (Nat.choose n Δ) ^ (m - S.card)`. -/
theorem card_graphChoices_maps_into {m n Δ : Nat} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ((graphChoices m n Δ).filter fun G => ∀ i ∈ S, G i ⊆ T).card =
      (Nat.choose T.card Δ) ^ S.card * (Nat.choose n Δ) ^ (m - S.card) := by
  have heq :
      (graphChoices m n Δ).filter (fun G => ∀ i ∈ S, G i ⊆ T) =
        Fintype.piFinset (fun i : Fin m =>
          if i ∈ S then T.powersetCard Δ else (Finset.univ : Finset (Fin n)).powersetCard Δ) := by
    ext G
    simp only [Finset.mem_filter, graphChoices, Fintype.mem_piFinset]
    constructor
    · intro ⟨h1, h2⟩ i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, Finset.mem_powersetCard]
        exact ⟨h2 i hi, (Finset.mem_powersetCard.mp (h1 i)).2⟩
      · simp only [hi, ↓reduceIte]
        exact h1 i
    · intro h
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · have hi' := h i
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte, Finset.mem_powersetCard] at hi'
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hi'.2⟩
        · simp only [hiS, ↓reduceIte] at hi'
          exact hi'
      · have hi' := h i
        simp only [hi, ↓reduceIte, Finset.mem_powersetCard] at hi'
        exact hi'.1
  rw [heq, Fintype.card_piFinset]
  have hprod :
      ∏ i : Fin m, (if i ∈ S then T.powersetCard Δ
          else (Finset.univ : Finset (Fin n)).powersetCard Δ).card =
        (∏ _i ∈ S, Nat.choose T.card Δ) *
        (∏ _i ∈ Finset.univ \ S, Nat.choose n Δ) := by
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ S)
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union disjoint_sdiff_self_right]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceIte, Finset.card_powersetCard]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp only [hni, ↓reduceIte, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

open scoped Classical in
/-- **Lemma 2.2 (Random Bipartite Graph Boundary Expansion):** Under `1 ≤ Δ ≤ n < m`,
`0 < ξ < 1/2`, `1 < χ`, `2 ≤ ξ ln χ`, `4 ln m ≤ ξ Δ ln χ`, and `r ≤ n / (Δ χ)`, the fraction of
graphs in `graphChoices m n Δ` that fail to be `(r, Δ, (1 - 2 ξ) Δ)`-boundary expanders is at
most `1 / (m - 1)`. -/
theorem random_graph_non_boundary_expander_bound {m n r Δ : Nat} {ξ χ : ℝ}
    (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n) (hnm : n < m)
    (hξ0 : 0 < ξ) (hξhalf : ξ < 1 / 2) (hχ1 : 1 < χ)
    (hξχ : 2 ≤ ξ * Real.log χ) (hξΔ : 4 * Real.log (m : ℝ) ≤ ξ * (Δ : ℝ) * Real.log χ)
    (hr : (r : ℝ) ≤ (n : ℝ) / ((Δ : ℝ) * χ)) :
    (((graphChoices m n Δ).filter fun G =>
        ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))).card : ℝ) /
      ((graphChoices m n Δ).card : ℝ) ≤ 1 / ((m : ℝ) - 1) := by
  have hm2 : 2 ≤ m := by omega
  have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
  have htot_pos : (0 : ℝ) < ((graphChoices m n Δ).card : ℝ) := by
    rw [graphChoices_card]
    have : 0 < Nat.choose n Δ := Nat.choose_pos hΔn
    positivity
  have hlogχ : 0 < Real.log χ := Real.log_pos hχ1
  -- Per-subset violation probability bound (Equations 2.5a–2.5j).
  have hset_bound : ∀ S : Finset (Fin m), 1 ≤ S.card → S.card ≤ r →
      (((graphChoices m n Δ).filter fun G =>
          ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ)).card : ℝ) /
        ((graphChoices m n Δ).card : ℝ) ≤
        Real.exp (- ((Δ : ℝ) * (S.card : ℝ) * ξ * Real.log χ) / 2) := by
    intro S hS1 hSr
    set s := S.card
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    set k := Nat.floor ((1 - ξ) * (Δ : ℝ) * (s : ℝ))
    have hk_le_real : (k : ℝ) ≤ (1 - ξ) * (Δ : ℝ) * (s : ℝ) :=
      Nat.floor_le (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have hk_le_n : k ≤ n := by
      have hsr_r : (s : ℝ) ≤ (n : ℝ) / ((Δ : ℝ) * χ) :=
        le_trans (by exact_mod_cast hSr) hr
      have hmul : (Δ : ℝ) * (s : ℝ) ≤ (n : ℝ) / χ := by
        have h1 : (Δ : ℝ) * (s : ℝ) ≤ (Δ : ℝ) * ((n : ℝ) / ((Δ : ℝ) * χ)) :=
          mul_le_mul_of_nonneg_left hsr_r (by positivity)
        have h2 : (Δ : ℝ) * ((n : ℝ) / ((Δ : ℝ) * χ)) = (n : ℝ) / χ := by
          field_simp [show (Δ : ℝ) ≠ 0 by linarith, show χ ≠ 0 by linarith]
        linarith
      have hle_n : (1 - ξ) * (Δ : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
        have hdiv_le : (n : ℝ) / χ ≤ (n : ℝ) :=
          div_le_self (by positivity) (le_of_lt hχ1)
        nlinarith
      exact Nat.floor_le_of_le hle_n
    by_cases hkΔ : k < Δ
    · -- Impossible for `|N(S)| ≤ k < Δ` since every vertex in `S` has degree `Δ`.
      have hempty :
          ((graphChoices m n Δ).filter fun G =>
            ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (s : ℝ)) = ∅ := by
        ext G
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
        intro hG
        have hdegG : ∀ i : Fin m, (G i).card = Δ := fun i => by
          have := (Fintype.mem_piFinset.mp hG) i
          exact (Finset.mem_powersetCard.mp this).2
        have h2 := two_mul_nhbd_le_deg_add_boundary (fun i => le_of_eq (hdegG i)) S
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hΔleN : Δ ≤ (G.nhbd S).card := by
          rw [← hdegG i₀]
          exact Finset.card_le_card fun j hj => mem_nhbd_iff.mpr ⟨i₀, hi₀, hj⟩
        have hN_gt : (1 - ξ) * (Δ : ℝ) * (s : ℝ) < ((G.nhbd S).card : ℝ) := by
          have hfl := Nat.lt_floor_add_one ((1 - ξ) * (Δ : ℝ) * (s : ℝ))
          have hkle : k + 1 ≤ Δ := by omega
          have hkr : ((k + 1 : Nat) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hkle
          have hΔN : (Δ : ℝ) ≤ ((G.nhbd S).card : ℝ) := by exact_mod_cast hΔleN
          push_cast at hkr
          linarith
        have h2r : 2 * ((G.nhbd S).card : ℝ) ≤ (Δ : ℝ) * (s : ℝ) + ((G.boundary S).card : ℝ) := by
          exact_mod_cast h2
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      exact le_of_lt (Real.exp_pos _)
    · push Not at hkΔ
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      -- Every bad graph has `|N(S)| ≤ k`, hence `N(S) ⊆ T` for some `T ∈ powersetCard k`.
      have hbad_sub :
          ((graphChoices m n Δ).filter fun G =>
            ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (s : ℝ)) ⊆
          ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun T =>
            (graphChoices m n Δ).filter fun G => ∀ i ∈ S, G i ⊆ T := by
        intro G hG
        rw [Finset.mem_filter] at hG
        have hdegG : ∀ i : Fin m, (G i).card = Δ := fun i => by
          have := (Fintype.mem_piFinset.mp hG.1) i
          exact (Finset.mem_powersetCard.mp this).2
        have h2 := two_mul_nhbd_le_deg_add_boundary (fun i => le_of_eq (hdegG i)) S
        have h2r : 2 * ((G.nhbd S).card : ℝ) ≤ (Δ : ℝ) * (s : ℝ) + ((G.boundary S).card : ℝ) := by
          exact_mod_cast h2
        have hN_lt : ((G.nhbd S).card : ℝ) < (1 - ξ) * (Δ : ℝ) * (s : ℝ) := by linarith
        have hN_le_k : (G.nhbd S).card ≤ k :=
          Nat.le_floor (le_of_lt hN_lt)
        have hcard_univ : k ≤ Fintype.card (Fin n) := by simpa using hk_le_n
        obtain ⟨T, hNT, hTcard⟩ := Finset.exists_superset_card_eq hN_le_k hcard_univ
        rw [Finset.mem_biUnion]
        refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
          Finset.mem_filter.mpr ⟨hG.1, fun i hi j hj => hNT (mem_nhbd_iff.mpr ⟨i, hi, hj⟩)⟩⟩
      have hcard_union :
          (((graphChoices m n Δ).filter fun G =>
              ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (s : ℝ)).card : ℝ) ≤
            (Nat.choose n k : ℝ) *
              ((Nat.choose k Δ : ℝ) ^ s * (Nat.choose n Δ : ℝ) ^ (m - s)) := by
        have hnat :
            ((graphChoices m n Δ).filter fun G =>
              ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (s : ℝ)).card ≤
            Nat.choose n k * (Nat.choose k Δ ^ s * Nat.choose n Δ ^ (m - s)) := by
          calc _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun T =>
                    (graphChoices m n Δ).filter fun G => ∀ i ∈ S, G i ⊆ T).card :=
                Finset.card_le_card hbad_sub
            _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                  ((graphChoices m n Δ).filter fun G => ∀ i ∈ S, G i ⊆ T).card :=
                Finset.card_biUnion_le
            _ = ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                  (Nat.choose k Δ ^ s * Nat.choose n Δ ^ (m - s)) := by
                refine Finset.sum_congr rfl fun T hT => ?_
                rw [card_graphChoices_maps_into S T, (Finset.mem_powersetCard.mp hT).2]
            _ = Nat.choose n k * (Nat.choose k Δ ^ s * Nat.choose n Δ ^ (m - s)) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul]
        exact_mod_cast hnat
      have hsm : s ≤ m := by
        have : S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        simpa using this
      have hdiv_step :
          (((graphChoices m n Δ).filter fun G =>
              ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (s : ℝ)).card : ℝ) /
            ((graphChoices m n Δ).card : ℝ) ≤
          (Nat.choose n k : ℝ) * ((Nat.choose k Δ : ℝ) / (Nat.choose n Δ : ℝ)) ^ s := by
        rw [div_le_iff₀ htot_pos]
        refine hcard_union.trans (le_of_eq ?_)
        rw [graphChoices_card]
        push_cast
        have hch_ne : (Nat.choose n Δ : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hΔn))
        have hpow_split : (Nat.choose n Δ : ℝ) ^ m =
            (Nat.choose n Δ : ℝ) ^ s * (Nat.choose n Δ : ℝ) ^ (m - s) := by
          rw [← pow_add, Nat.add_sub_of_le hsm]
        rw [hpow_split, div_pow]
        field_simp [hch_ne]
      have h25d :
          (Nat.choose n k : ℝ) * ((Nat.choose k Δ : ℝ) / (Nat.choose n Δ : ℝ)) ^ s ≤
            (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / (n : ℝ)) ^ (Δ * s) := by
        have hr1 : ((Nat.choose k Δ : ℝ) / (Nat.choose n Δ : ℝ)) ^ s ≤
            (((k : ℝ) / (n : ℝ)) ^ Δ) ^ s :=
          pow_le_pow_left₀ (by positivity) (choose_ratio_le_pow hΔn hk_le_n) s
        rw [← pow_mul] at hr1
        exact mul_le_mul (choose_le_exp_pow hk1) hr1 (by positivity) (by positivity)
      -- Combine powers of `k / n` cleanly: `k ≤ Δ * s` since `ξ > 0`.
      have hk_le_Δs : k ≤ Δ * s := by
        have h1 : (k : ℝ) ≤ (Δ : ℝ) * (s : ℝ) := by nlinarith
        exact_mod_cast h1
      have hkn_le : (k : ℝ) / (n : ℝ) ≤ 1 / χ := by
        have hsr_r : (s : ℝ) ≤ (n : ℝ) / ((Δ : ℝ) * χ) :=
          le_trans (by exact_mod_cast hSr) hr
        have h1 : (k : ℝ) ≤ (n : ℝ) / χ := by
          have h2 : (Δ : ℝ) * (s : ℝ) ≤ (n : ℝ) / χ := by
            calc (Δ : ℝ) * (s : ℝ) ≤ (Δ : ℝ) * ((n : ℝ) / ((Δ : ℝ) * χ)) :=
                  mul_le_mul_of_nonneg_left hsr_r (by positivity)
              _ = (n : ℝ) / χ := by
                  field_simp [show (Δ : ℝ) ≠ 0 by linarith, show χ ≠ 0 by linarith]
          nlinarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (k : ℝ) * χ ≤ (n : ℝ) := (le_div_iff₀ (by positivity)).mp h1
        linarith
      have h25f :
          (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / (n : ℝ)) ^ (Δ * s) =
            Real.exp (k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (Δ * s - k) := by
        have hsplit : Δ * s = k + (Δ * s - k) := (Nat.add_sub_of_le hk_le_Δs).symm
        conv_lhs => rw [hsplit, pow_add]
        have hcancel : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / (n : ℝ)) ^ k =
            (Real.exp 1) ^ k := by
          rw [← mul_pow]
          congr 1
          field_simp [show (k : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]
        have hexpk : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [← mul_assoc, hcancel, hexpk]
      have hdiff_ge : ξ * (Δ : ℝ) * (s : ℝ) ≤ ((Δ * s - k : Nat) : ℝ) := by
        rw [Nat.cast_sub hk_le_Δs, Nat.cast_mul]
        linarith
      have h25j :
          Real.exp (k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (Δ * s - k) ≤
            Real.exp (- ((Δ : ℝ) * (s : ℝ) * ξ * Real.log χ) / 2) := by
        have hpow_le : ((k : ℝ) / (n : ℝ)) ^ (Δ * s - k) ≤ (1 / χ) ^ (Δ * s - k) :=
          pow_le_pow_left₀ (by positivity) hkn_le _
        have h1χ : (1 / χ) ^ (Δ * s - k) = Real.exp (- (((Δ * s - k : Nat) : ℝ) * Real.log χ)) := by
          rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
        calc Real.exp (k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (Δ * s - k)
            ≤ Real.exp (k : ℝ) * (1 / χ) ^ (Δ * s - k) :=
              mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.exp_pos _))
          _ = Real.exp ((k : ℝ) - ((Δ * s - k : Nat) : ℝ) * Real.log χ) := by
              rw [h1χ, ← Real.exp_add, sub_eq_add_neg]
          _ ≤ Real.exp (- ((Δ : ℝ) * (s : ℝ) * ξ * Real.log χ) / 2) := by
              apply Real.exp_le_exp.mpr
              have hkl : (k : ℝ) ≤ (Δ : ℝ) * (s : ℝ) := by nlinarith
              have hdl : ξ * (Δ : ℝ) * (s : ℝ) * Real.log χ ≤
                  ((Δ * s - k : Nat) : ℝ) * Real.log χ :=
                mul_le_mul_of_nonneg_right hdiff_ge (le_of_lt hlogχ)
              nlinarith
      exact hdiv_step.trans (h25d.trans (by rw [h25f]; exact h25j))
  -- Union bound over all nonempty subsets `S ⊆ Fin m` of size `1 ≤ s ≤ r` (Equation 2.6).
  have hfail_sub :
      ((graphChoices m n Δ).filter fun G =>
        ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))) ⊆
      (Finset.Icc 1 r).biUnion fun s =>
        ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun S =>
          (graphChoices m n Δ).filter fun G =>
            ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ) := by
    intro G hG
    rw [Finset.mem_filter] at hG
    have hdegG : ∀ i : Fin m, (G i).card ≤ Δ := fun i => by
      have := (Fintype.mem_piFinset.mp hG.1) i
      exact le_of_eq (Finset.mem_powersetCard.mp this).2
    have hnot : ¬ ∀ S : Finset (Fin m), S.card ≤ r →
        (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ) ≤ ((G.boundary S).card : ℝ) :=
      fun hall => hG.2 ⟨hdegG, hall⟩
    push Not at hnot
    obtain ⟨S, hSr, hSlt⟩ := hnot
    have hS1 : 1 ≤ S.card := by
      by_contra h0
      have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst he
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hSlt
      exact (Nat.cast_nonneg _).not_gt hSlt
    rw [Finset.mem_biUnion]
    refine ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hSr⟩, Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨hG.1, hSlt⟩⟩⟩
  have hcard_fail :
      (((graphChoices m n Δ).filter fun G =>
          ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))).card : ℝ) /
        ((graphChoices m n Δ).card : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 r,
        (Nat.choose m s : ℝ) * Real.exp (- ((Δ : ℝ) * (s : ℝ) * ξ * Real.log χ) / 2) := by
    have h1 :
        (((graphChoices m n Δ).filter fun G =>
            ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))).card : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 r,
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            (((graphChoices m n Δ).filter fun G =>
              ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ)).card : ℝ) := by
      have hnat :
          ((graphChoices m n Δ).filter fun G =>
            ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))).card ≤
          ∑ s ∈ Finset.Icc 1 r,
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
              ((graphChoices m n Δ).filter fun G =>
                ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ)).card := by
        calc _ ≤ ((Finset.Icc 1 r).biUnion fun s =>
                  ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun S =>
                    (graphChoices m n Δ).filter fun G =>
                      ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ)).card :=
              Finset.card_le_card hfail_sub
          _ ≤ ∑ s ∈ Finset.Icc 1 r,
                (((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun S =>
                  (graphChoices m n Δ).filter fun G =>
                    ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ)).card :=
              Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun s _ => Finset.card_biUnion_le
      exact_mod_cast hnat
    calc _ ≤ (∑ s ∈ Finset.Icc 1 r,
                ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
                  (((graphChoices m n Δ).filter fun G =>
                    ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ)).card : ℝ)) /
              ((graphChoices m n Δ).card : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt htot_pos)
      _ = ∑ s ∈ Finset.Icc 1 r,
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
              (((graphChoices m n Δ).filter fun G =>
                ((G.boundary S).card : ℝ) < (1 - 2 * ξ) * (Δ : ℝ) * (S.card : ℝ)).card : ℝ) /
              ((graphChoices m n Δ).card : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_div ..
      _ ≤ ∑ s ∈ Finset.Icc 1 r,
            ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
              Real.exp (- ((Δ : ℝ) * (s : ℝ) * ξ * Real.log χ) / 2) := by
          refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun S hS => ?_
          have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
          rw [Finset.mem_Icc] at hs
          simpa [hScard] using hset_bound S (by omega) (by omega)
      _ = ∑ s ∈ Finset.Icc 1 r,
            (Nat.choose m s : ℝ) * Real.exp (- ((Δ : ℝ) * (s : ℝ) * ξ * Real.log χ) / 2) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  -- Bound each term by `(m : ℝ)⁻¹ ^ s`, and sum the geometric series `≤ 1 / (m - 1)`.
  have hterm_le : ∀ s ∈ Finset.Icc 1 r,
      (Nat.choose m s : ℝ) * Real.exp (- ((Δ : ℝ) * (s : ℝ) * ξ * Real.log χ) / 2) ≤
        ((m : ℝ)⁻¹) ^ s := by
    intro s hs
    have hch_le : (Nat.choose m s : ℝ) ≤ (m : ℝ) ^ s := by
      have : Nat.choose m s ≤ m ^ s := by
        calc Nat.choose m s ≤ Nat.choose m s * Nat.factorial s :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)
          _ = Nat.descFactorial m s := by
              rw [Nat.mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose m s).symm
          _ ≤ m ^ s := Nat.descFactorial_le_pow m s
      exact_mod_cast this
    have hms : (m : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log (m : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    have hinv : ((m : ℝ)⁻¹) ^ s = Real.exp (- ((s : ℝ) * Real.log (m : ℝ))) := by
      rw [inv_pow, Real.exp_neg, ← hms]
    calc (Nat.choose m s : ℝ) * Real.exp (- ((Δ : ℝ) * (s : ℝ) * ξ * Real.log χ) / 2)
        ≤ Real.exp ((s : ℝ) * Real.log (m : ℝ)) *
            Real.exp (- ((Δ : ℝ) * (s : ℝ) * ξ * Real.log χ) / 2) := by
          rw [← hms]
          exact mul_le_mul_of_nonneg_right hch_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((s : ℝ) * Real.log (m : ℝ) - ((Δ : ℝ) * (s : ℝ) * ξ * Real.log χ) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (- ((s : ℝ) * Real.log (m : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith
      _ = ((m : ℝ)⁻¹) ^ s := hinv.symm
  have hgeom : ∑ s ∈ Finset.Icc 1 r, ((m : ℝ)⁻¹) ^ s ≤ 1 / ((m : ℝ) - 1) := by
    have hshift :
        ∑ s ∈ Finset.Icc 1 r, ((m : ℝ)⁻¹) ^ s =
          (m : ℝ)⁻¹ * ∑ k ∈ Finset.range r, ((m : ℝ)⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun s => s - 1) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_Icc] at hs
        rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
        dsimp only at heq
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨k + 1, ?_, by simp⟩
        rw [Finset.mem_coe, Finset.mem_Icc]; omega
      · intro s hs
        rw [Finset.mem_Icc] at hs
        have : s = (s - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
    rw [hshift, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
    have hflip :
        (((m : ℝ)⁻¹) ^ r - 1) / ((m : ℝ)⁻¹ - 1) = (1 - ((m : ℝ)⁻¹) ^ r) / (1 - (m : ℝ)⁻¹) := by
      have h1 : (m : ℝ)⁻¹ - 1 = -(1 - (m : ℝ)⁻¹) := by ring
      have h2 : ((m : ℝ)⁻¹) ^ r - 1 = -(1 - ((m : ℝ)⁻¹) ^ r) := by ring
      rw [h1, h2, neg_div_neg_eq]
    rw [hflip]
    have hden_pos : 0 < 1 - (m : ℝ)⁻¹ := by
      have : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hnum_le : 1 - ((m : ℝ)⁻¹) ^ r ≤ 1 := by
      have : (0 : ℝ) ≤ ((m : ℝ)⁻¹) ^ r := by positivity
      linarith
    calc (m : ℝ)⁻¹ * ((1 - ((m : ℝ)⁻¹) ^ r) / (1 - (m : ℝ)⁻¹))
        ≤ (m : ℝ)⁻¹ * (1 / (1 - (m : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos))
            (by positivity)
      _ = 1 / ((m : ℝ) - 1) := by
          have hinv_ne : 1 - (m : ℝ)⁻¹ ≠ 0 := ne_of_gt hden_pos
          field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ) - 1 ≠ 0 by linarith, hinv_ne]
  exact hcard_fail.trans ((Finset.sum_le_sum hterm_le).trans hgeom)


/-! ## Section 6: Bipartite Vertex Neighborhoods, Uniform Subset Chernoff, & Restricted Expanders (`Lemma 5.10`) -/

/-- Embed left vertex `p : Fin m` into `Fin (m + n)`. -/
def pmToLeft {m n : Nat} (p : Fin m) : Fin (m + n) := Fin.castAdd n p

/-- Embed right vertex `h : Fin n` into `Fin (m + n)`. -/
def pmToRight {m n : Nat} (h : Fin n) : Fin (m + n) := Fin.natAdd m h

/-- Symmetric adjacency predicate on `Fin (m + n)` for bipartite graph `G : BipartiteGraph m n`. -/
def pmAdj {m n : Nat} (G : BipartiteGraph m n) (u v : Fin (m + n)) : Bool :=
  if hu : u.val < m then
    if hv : m ≤ v.val then decide (⟨v.val - m, by have := v.isLt; omega⟩ ∈ G ⟨u.val, hu⟩)
    else false
  else
    if hv : v.val < m then decide (⟨u.val - m, by have := u.isLt; omega⟩ ∈ G ⟨v.val, hv⟩)
    else false

/-- Graph neighborhood `N_G(v) ⊆ Fin (m + n)` of vertex `v` in `G`. -/
def pmNhbd {m n : Nat} (G : BipartiteGraph m n) (v : Fin (m + n)) : Finset (Fin (m + n)) :=
  Finset.univ.filter fun u => pmAdj G v u = true

/-- Characterization of `pmNhbd G (pmToLeft p)` as `(G p).image pmToRight`. -/
theorem pmNhbd_toLeft {m n : Nat} (G : BipartiteGraph m n) (p : Fin m) :
    pmNhbd G (pmToLeft p) = (G p).image pmToRight := by
  ext u
  unfold pmNhbd
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, pmAdj, pmToLeft, Fin.val_castAdd, p.isLt, ↓reduceDIte]
  constructor
  · intro hu
    split_ifs at hu with hge
    refine ⟨⟨u.val - m, by have := u.isLt; omega⟩, of_decide_eq_true hu, ?_⟩
    apply Fin.ext; simp only [pmToRight, Fin.val_natAdd]; omega
  · rintro ⟨h, hh, rfl⟩
    simp only [pmToRight, Fin.val_natAdd, Nat.le_add_right, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact decide_eq_true hh

/-- Characterization of `pmNhbd G (pmToRight h)` as `(univ.filter (fun p => h ∈ G p)).image pmToLeft`. -/
theorem pmNhbd_toRight {m n : Nat} (G : BipartiteGraph m n) (h : Fin n) :
    pmNhbd G (pmToRight h) = (Finset.univ.filter fun p : Fin m => h ∈ G p).image pmToLeft := by
  ext u
  unfold pmNhbd
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Finset.mem_filter, pmAdj, pmToRight, Fin.val_natAdd]
  have hnotlt : ¬ (m + h.val < m) := by omega
  simp only [hnotlt, ↓reduceDIte]
  constructor
  · intro hu
    split_ifs at hu with hlt
    refine ⟨⟨u.val, hlt⟩, ?_, Fin.ext rfl⟩
    have hsub : (⟨m + h.val - m, by omega⟩ : Fin n) = h := Fin.ext (Nat.add_sub_cancel_left m h.val)
    have hmem : (⟨m + h.val - m, by omega⟩ : Fin n) ∈ G ⟨u.val, hlt⟩ := of_decide_eq_true hu
    rwa [hsub] at hmem
  · rintro ⟨p, hp, rfl⟩
    simp only [pmToLeft, Fin.val_castAdd, p.isLt, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact decide_eq_true hp

/-- Degree of left vertex `pmToLeft p` equals `(G p).card`. -/
theorem pmNhbd_toLeft_card {m n : Nat} (G : BipartiteGraph m n) (p : Fin m) :
    (pmNhbd G (pmToLeft p)).card = (G p).card := by
  rw [pmNhbd_toLeft, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp only [pmToRight, Fin.val_natAdd] at this; omega))]

/-- Degree of right vertex `pmToRight h` equals `G.rightDeg h`. -/
theorem pmNhbd_toRight_card {m n : Nat} (G : BipartiteGraph m n) (h : Fin n) :
    (pmNhbd G (pmToRight h)).card = G.rightDeg h := by
  rw [pmNhbd_toRight, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; simpa only [pmToLeft, Fin.val_castAdd] using this))]
  rfl


/-- Exact marginalization of the uniform distribution on `Fin N → Bool` onto a subset `U`:
the fraction of `ω : Fin N → Bool` where `|(U.filter (ω · = true))|` satisfies `Q` equals
the product-Bernoulli(`1/2`) weight of `Q (countTrue τ)` on `Fin U.card → Bool`. -/
theorem uniform_subset_count_prob {N : Nat} (U : Finset (Fin N)) (Q : Nat → Prop)
    [DecidablePred Q] :
    ((Finset.univ.filter fun ω : Fin N → Bool =>
        Q (U.filter fun v => ω v = true).card).card : ℝ) / (2 : ℝ) ^ N =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin U.card → Bool => Q (countTrue τ)),
        prodWeight (fun _ : Fin U.card => (1 / 2 : ℝ)) τ := by
  classical
  have hUle : U.card ≤ N := (Finset.card_le_univ U).trans (by rw [Fintype.card_fin])
  let eU : {v : Fin N // v ∈ U} ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let eC : {v : Fin N // v ∉ U} ≃ Fin (N - U.card) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
  let split : (Fin N → Bool) → (Fin U.card → Bool) × (Fin (N - U.card) → Bool) :=
    fun ω => (fun k => ω (eU.symm k).1, fun k => ω (eC.symm k).1)
  let join : (Fin U.card → Bool) × (Fin (N - U.card) → Bool) → (Fin N → Bool) :=
    fun p v => if hv : v ∈ U then p.1 (eU ⟨v, hv⟩) else p.2 (eC ⟨v, hv⟩)
  have hjs : ∀ ω, join (split ω) = ω := by
    intro ω; funext v; dsimp only [join, split]
    by_cases hv : v ∈ U
    · simp only [hv, ↓reduceDIte, Equiv.symm_apply_apply]
    · simp only [hv, ↓reduceDIte, Equiv.symm_apply_apply]
  have hsj : ∀ p, split (join p) = p := by
    rintro ⟨τ, σ⟩; apply Prod.ext <;> funext k <;> dsimp only [split, join]
    · simp only [(eU.symm k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [(eC.symm k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
  have hcount : ∀ ω : Fin N → Bool,
      (U.filter fun v => ω v = true).card = countTrue (split ω).1 := by
    intro ω
    unfold countTrue
    refine Finset.card_bij (fun v hv => eU ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, split]
      simpa using (Finset.mem_filter.mp hv).2
    · intro v₁ hv₁ v₂ hv₂ heq
      exact congrArg Subtype.val (eU.injective heq)
    · intro k hk
      refine ⟨(eU.symm k).1, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨(eU.symm k).2, (Finset.mem_filter.mp hk).2⟩
  have hcard_eq :
      (Finset.univ.filter fun ω : Fin N → Bool =>
        Q (U.filter fun v => ω v = true).card).card =
      (Finset.univ.filter fun τ : Fin U.card → Bool => Q (countTrue τ)).card *
        2 ^ (N - U.card) := by
    have hprod :
        ((Finset.univ.filter fun τ : Fin U.card → Bool => Q (countTrue τ)) ×ˢ
          (Finset.univ : Finset (Fin (N - U.card) → Bool))).card =
        (Finset.univ.filter fun τ : Fin U.card → Bool => Q (countTrue τ)).card *
          2 ^ (N - U.card) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← hprod]
    refine Finset.card_bij (fun ω _ => split ω) ?_ ?_ ?_
    · intro ω hω
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [← hcount ω]; exact (Finset.mem_filter.mp hω).2
    · intro ω₁ _ ω₂ _ heq
      rw [← hjs ω₁, ← hjs ω₂, heq]
    · intro p hp
      refine ⟨join p, ?_, hsj p⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hcount (join p), hsj p]
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
  have hpw_const : ∀ τ : Fin U.card → Bool,
      prodWeight (fun _ : Fin U.card => (1 / 2 : ℝ)) τ = (1 / 2 : ℝ) ^ U.card := by
    intro τ
    unfold prodWeight
    have h1 : ∀ i : Fin U.card,
        (if τ i = true then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by
      intro i; cases τ i <;> norm_num
    simp_rw [h1]
    simp [Finset.prod_const]
  simp_rw [hpw_const, Finset.sum_const, nsmul_eq_mul]
  rw [hcard_eq]
  push_cast
  have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ U.card * (2 : ℝ) ^ (N - U.card) := by
    rw [← pow_add, Nat.add_sub_of_le hUle]
  rw [h2N, one_div, inv_pow]
  have h2C : (2 : ℝ) ^ (N - U.card) ≠ 0 := by positivity
  have h2U : (2 : ℝ) ^ U.card ≠ 0 := by positivity
  field_simp [h2C, h2U]

/-- Two-sided Chernoff bound for uniform random subset `V_H = {v | ω v = true}` on `U`:
`Pr[| |U ∩ V_H| - |U| / 2 | ≥ δ] ≤ 2 exp(-δ² / (|U| + δ))`. -/
theorem uniform_subset_chernoff_two_sided {N : Nat} (U : Finset (Fin N)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter fun ω : Fin N → Bool =>
        δ ≤ |((U.filter fun v => ω v = true).card : ℝ) - (U.card : ℝ) / 2|).card : ℝ) /
      (2 : ℝ) ^ N ≤ 2 * Real.exp (-δ ^ 2 / ((U.card : ℝ) + δ)) := by
  classical
  rw [uniform_subset_count_prob U (fun k => δ ≤ |(k : ℝ) - (U.card : ℝ) / 2|)]
  have hsum : ∑ _i : Fin U.card, (1 / 2 : ℝ) = (U.card : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hch := chernoff_two_sided (m := U.card) (p := fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (fun _ => by norm_num) hδ
  rw [hsum] at hch
  have h2μ : 2 * ((U.card : ℝ) / 2) + δ = (U.card : ℝ) + δ := by ring
  rwa [h2μ] at hch

/-- Lower-tail Chernoff bound for the complement `V_P = {v | ω v = false}` on `U` (`1 ≤ U.card`):
`Pr[|U \ V_H| ≤ |U| / 4] ≤ exp(-|U| / 16)`. -/
theorem uniform_subset_chernoff_lower_compl {N : Nat} (U : Finset (Fin N)) (hU : 1 ≤ U.card) :
    ((Finset.univ.filter fun ω : Fin N → Bool =>
        ((U.filter fun v => ω v = false).card : ℝ) ≤ (U.card : ℝ) / 4).card : ℝ) /
      (2 : ℝ) ^ N ≤ Real.exp (-(U.card : ℝ) / 16) := by
  classical
  have hflip :
      (Finset.univ.filter fun ω : Fin N → Bool =>
        ((U.filter fun v => ω v = false).card : ℝ) ≤ (U.card : ℝ) / 4).card =
      (Finset.univ.filter fun ω : Fin N → Bool =>
        ((U.filter fun v => ω v = true).card : ℝ) ≤ (U.card : ℝ) / 4).card := by
    refine Finset.card_bij (fun ω _ => fun v => !ω v) ?_ ?_ ?_
    · intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : (U.filter fun v => (!ω v) = true) = U.filter fun v => ω v = false := by
        ext v; simp
      rw [heq]; exact (Finset.mem_filter.mp hω).2
    · intro ω₁ _ ω₂ _ heq
      funext v
      have := congrFun heq v
      cases h1 : ω₁ v <;> cases h2 : ω₂ v <;> simp_all
    · intro ω hω
      refine ⟨fun v => !ω v, ?_, by funext v; simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : (U.filter fun v => (!ω v) = false) = U.filter fun v => ω v = true := by
        ext v; simp
      rw [heq]; exact (Finset.mem_filter.mp hω).2
  rw [hflip, uniform_subset_count_prob U (fun k => (k : ℝ) ≤ (U.card : ℝ) / 4)]
  have hsum : ∑ _i : Fin U.card, (1 / 2 : ℝ) = (U.card : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch := chernoff_lower_tail (m := U.card) (p := fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (fun _ => by norm_num)
    (δ := (U.card : ℝ) / 4) (by positivity) (by rw [hsum]; positivity)
  rw [hsum] at hch
  have hfilt :
      (Finset.univ.filter fun τ : Fin U.card → Bool => (countTrue τ : ℝ) ≤ (U.card : ℝ) / 4) =
      (Finset.univ.filter fun τ : Fin U.card → Bool =>
        (U.card : ℝ) / 4 ≤ (U.card : ℝ) / 2 - (countTrue τ : ℝ)) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> intro h <;> linarith
  rw [hfilt]
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  have hne : (U.card : ℝ) ≠ 0 := ne_of_gt hUpos
  have heq : -((U.card : ℝ) / 4) ^ 2 / (2 * ((U.card : ℝ) / 2)) = -(U.card : ℝ) / 16 := by
    field_simp [hne]; ring
  linarith only [heq]

/-- Auxiliary exponential bound `2 * exp(-8 * ξ² * D) ≤ ...` for Lemma 5.8 Properties 2–3. -/
theorem pm_chernoff_deg_bound {D K : ℝ} {ξ : ℝ} (hξ0 : 0 < ξ) (hξ4 : ξ ≤ 1 / 4)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hKD : K ≤ D) :
    2 * Real.exp (-(4 * ξ * D) ^ 2 / (K + 4 * ξ * D)) ≤ 2 * Real.exp (-8 * ξ ^ 2 * D) := by
  by_cases hD0 : D = 0
  · subst hD0; simp
  · have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hden_pos : 0 < K + 4 * ξ * D := by nlinarith only [hK, hξ0, hDp]
    have hden_le : K + 4 * ξ * D ≤ 2 * D := by nlinarith only [hKD, hξ4, hDp]
    have hstep : 8 * ξ ^ 2 * D ≤ (4 * ξ * D) ^ 2 / (K + 4 * ξ * D) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith only [hden_le, hξ0, hDp]
    have hneg : -(4 * ξ * D) ^ 2 / (K + 4 * ξ * D) = -((4 * ξ * D) ^ 2 / (K + 4 * ξ * D)) := by ring
    linarith only [hstep, hneg]


/-- Restricted bipartite graph `G' = G \ (V_R ∩ V_P)` keeping only right neighbors in `V_H`. -/
def pmRestrictedGraph {m n : Nat} (G : BipartiteGraph m n)
    (V_H : Finset (Fin (m + n))) : BipartiteGraph m n :=
  fun p => (G p).filter fun h => pmToRight h ∈ V_H

/-- **Lemma 5.10 (`pm_restricted_boundary_expander`):** Under Property 2 of Lemma 5.8, `G'` is an
`(r, ⌈(1 + 8 ξ) Δ / 2⌉₊, (1 - 14 ξ) Δ / 2)`-boundary expander. -/
theorem pm_restricted_boundary_expander {m n r Δ : Nat} {G : BipartiteGraph m n}
    {ξ : ℝ} (hexp : IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hξ0 : 0 < ξ) (hξ64 : ξ ≤ 1 / 64)
    {V_H : Finset (Fin (m + n))}
    (hprop2 : ∀ v : Fin (m + n),
      |((pmNhbd G v ∩ V_H).card : ℝ) - ((pmNhbd G v).card : ℝ) / 2| ≤
        4 * ξ * ((pmNhbd G v).card : ℝ)) :
    IsBipartiteBoundaryExpander (pmRestrictedGraph G V_H) r
      (Nat.ceil ((1 + 8 * ξ) * (Δ : ℝ) / 2)) ((1 - 14 * ξ) * (Δ : ℝ) / 2) := by
  have hdeg_eq : ∀ p : Fin m,
      ((pmRestrictedGraph G V_H) p).card = (pmNhbd G (pmToLeft p) ∩ V_H).card := by
    intro p
    rw [pmNhbd_toLeft]
    refine Finset.card_bij (fun h _ => pmToRight h) ?_ ?_ ?_
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hhG, hhVH⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hhG, hhVH⟩
    · intro h₁ _ h₂ _ heq
      exact Fin.ext (by have := congrArg Fin.val heq; simp only [pmToRight, Fin.val_natAdd] at this; omega)
    · intro u hu
      obtain ⟨h, hhG, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).1
      exact ⟨h, Finset.mem_filter.mpr ⟨hhG, (Finset.mem_inter.mp hu).2⟩, rfl⟩
  constructor
  · intro p
    rw [hdeg_eq p]
    have hp2 := (abs_le.mp (hprop2 (pmToLeft p))).2
    rw [pmNhbd_toLeft_card] at hp2
    have hΔp : ((G p).card : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (hexp.1 p)
    have hle : ((pmNhbd G (pmToLeft p) ∩ V_H).card : ℝ) ≤ (1 + 8 * ξ) * (Δ : ℝ) / 2 := by
      nlinarith only [hp2, hΔp, hξ0]
    exact Nat.cast_le.mp (hle.trans (Nat.le_ceil _))
  · intro S hSr
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have hbd_sub : G.boundary S ∩ (Finset.univ.filter fun h : Fin n => pmToRight h ∈ V_H) ⊆
          (pmRestrictedGraph G V_H).boundary S := by
        intro h hh
        rcases Finset.mem_inter.mp hh with ⟨hbd, hVH⟩
        have hVH' : pmToRight h ∈ V_H := (Finset.mem_filter.mp hVH).2
        rw [mem_boundary_iff] at hbd ⊢
        have hfeq : (S.filter fun p => h ∈ pmRestrictedGraph G V_H p) = S.filter fun p => h ∈ G p := by
          ext p; simp [pmRestrictedGraph, hVH']
        rw [hfeq]; exact hbd
      have hdisj : (S : Set (Fin m)).PairwiseDisjoint fun p =>
          pmRestrictedGraph G V_H p ∩ G.boundary S := by
        intro p₁ hp₁ p₂ hp₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro h h1 h2
        have hb := mem_boundary_iff.mp (Finset.mem_inter.mp h1).2
        have hm1 : p₁ ∈ S.filter fun p => h ∈ G p :=
          Finset.mem_filter.mpr ⟨hp₁, (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).1⟩
        have hm2 : p₂ ∈ S.filter fun p => h ∈ G p :=
          Finset.mem_filter.mpr ⟨hp₂, (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).1⟩
        exact hne (Finset.card_le_one.mp (le_of_eq hb) p₁ hm1 p₂ hm2)
      have hbiU_sub :
          S.biUnion (fun p => pmRestrictedGraph G V_H p ∩ G.boundary S) ⊆
          (pmRestrictedGraph G V_H).boundary S := by
        intro h hh
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hh
        rcases Finset.mem_inter.mp hp with ⟨hgp, hbd⟩
        exact hbd_sub (Finset.mem_inter.mpr ⟨hbd, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hgp).2⟩⟩)
      have hper : ∀ p ∈ S,
          ((pmRestrictedGraph G V_H p).card : ℝ) - ((G p \ G.boundary S).card : ℝ) ≤
            ((pmRestrictedGraph G V_H p ∩ G.boundary S).card : ℝ) := by
        intro p _
        have hnat : (pmRestrictedGraph G V_H p).card ≤
            (pmRestrictedGraph G V_H p ∩ G.boundary S).card + (G p \ G.boundary S).card := by
          have hs : pmRestrictedGraph G V_H p ⊆
              (pmRestrictedGraph G V_H p ∩ G.boundary S) ∪ (G p \ G.boundary S) := by
            intro h hh
            by_cases hbd : h ∈ G.boundary S
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hh, hbd⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hh).1, hbd⟩)
          exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
        have hr : ((pmRestrictedGraph G V_H p).card : ℝ) ≤
            ((pmRestrictedGraph G V_H p ∩ G.boundary S).card : ℝ) + ((G p \ G.boundary S).card : ℝ) := by
          exact_mod_cast hnat
        linarith only [hr]
      have hdeg_lb : ∀ p ∈ S, (1 - 10 * ξ) * (Δ : ℝ) / 2 ≤ ((pmRestrictedGraph G V_H p).card : ℝ) := by
        intro p _
        rw [hdeg_eq p]
        have hp2 := (abs_le.mp (hprop2 (pmToLeft p))).1
        rw [pmNhbd_toLeft_card] at hp2
        have hGp_lb : (1 - 2 * ξ) * (Δ : ℝ) ≤ ((G p).card : ℝ) := by
          have hbd1 := hexp.2 {p} (by rw [Finset.card_singleton]; omega)
          rw [Finset.card_singleton, Nat.cast_one, mul_one] at hbd1
          have hsub1 : G.boundary {p} ⊆ G p := by
            intro h hh
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [mem_boundary_iff.mp hh]; omega)
            have hq' := Finset.mem_filter.mp hq
            rw [Finset.mem_singleton.mp hq'.1] at hq'; exact hq'.2
          exact hbd1.trans (Nat.cast_le.mpr (Finset.card_le_card hsub1))
        have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hGp_lb (show 0 ≤ (1 / 2 : ℝ) - 4 * ξ by linarith only [hξ64])
        have h8 : 0 ≤ 8 * ξ ^ 2 * (Δ : ℝ) := by positivity
        have hexp1 : (1 / 2 - 4 * ξ) * ((1 - 2 * ξ) * (Δ : ℝ)) =
            (1 - 10 * ξ) * (Δ : ℝ) / 2 + 8 * ξ ^ 2 * (Δ : ℝ) := by ring
        have hexp2 : (1 / 2 - 4 * ξ) * ((G p).card : ℝ) = ((G p).card : ℝ) / 2 - 4 * ξ * ((G p).card : ℝ) := by ring
        linarith only [hp2, hmul, h8, hexp1, hexp2]
      have hnonuniq : ∑ p ∈ S, ((G p \ G.boundary S).card : ℝ) ≤ 2 * ξ * (Δ : ℝ) * (S.card : ℝ) := by
        have hdisjG : (S : Set (Fin m)).PairwiseDisjoint fun p => G p ∩ G.boundary S := by
          intro p₁ hp₁ p₂ hp₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro h h1 h2
          have hb := mem_boundary_iff.mp (Finset.mem_inter.mp h1).2
          exact hne (Finset.card_le_one.mp (le_of_eq hb)
            p₁ (Finset.mem_filter.mpr ⟨hp₁, (Finset.mem_inter.mp h1).1⟩)
            p₂ (Finset.mem_filter.mpr ⟨hp₂, (Finset.mem_inter.mp h2).1⟩))
        have hbd_sum : (G.boundary S).card = ∑ p ∈ S, (G p ∩ G.boundary S).card := by
          rw [← Finset.card_biUnion hdisjG]
          congr 1; ext h
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · intro hh
            obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [mem_boundary_iff.mp hh]; omega)
            exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hh⟩
          · rintro ⟨_, _, _, hh⟩; exact hh
        have htot : (∑ p ∈ S, (G p \ G.boundary S).card) + (G.boundary S).card = ∑ p ∈ S, (G p).card := by
          rw [hbd_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => Finset.card_sdiff_add_card_inter (G p) (G.boundary S)
        have hdeg_sum : ∑ p ∈ S, (G p).card ≤ Δ * S.card := by
          calc ∑ p ∈ S, (G p).card ≤ ∑ _p ∈ S, Δ := Finset.sum_le_sum fun p _ => hexp.1 p
            _ = S.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
            _ = Δ * S.card := Nat.mul_comm _ _
        have htot_r : (∑ p ∈ S, ((G p \ G.boundary S).card : ℝ)) + ((G.boundary S).card : ℝ) ≤
            (Δ : ℝ) * (S.card : ℝ) := by
          have : (∑ p ∈ S, (G p \ G.boundary S).card) + (G.boundary S).card ≤ Δ * S.card := by omega
          have hcast : (((∑ p ∈ S, (G p \ G.boundary S).card) + (G.boundary S).card : Nat) : ℝ) ≤
              ((Δ * S.card : Nat) : ℝ) := Nat.cast_le.mpr this
          push_cast at hcast; exact hcast
        linarith only [htot_r, hexp.2 S hSr]
      have hsum_bd :
          ∑ p ∈ S, ((pmRestrictedGraph G V_H p ∩ G.boundary S).card : ℝ) ≤
            (((pmRestrictedGraph G V_H).boundary S).card : ℝ) := by
        have hnat : ∑ p ∈ S, (pmRestrictedGraph G V_H p ∩ G.boundary S).card ≤
            ((pmRestrictedGraph G V_H).boundary S).card := by
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card hbiU_sub
        exact_mod_cast hnat
      have hsum_per := Finset.sum_le_sum hper
      rw [Finset.sum_sub_distrib] at hsum_per
      have hsum_deg : (1 - 10 * ξ) * (Δ : ℝ) / 2 * (S.card : ℝ) ≤
          ∑ p ∈ S, ((pmRestrictedGraph G V_H p).card : ℝ) := by
        calc (1 - 10 * ξ) * (Δ : ℝ) / 2 * (S.card : ℝ)
            = ∑ _p ∈ S, ((1 - 10 * ξ) * (Δ : ℝ) / 2) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ S, ((pmRestrictedGraph G V_H p).card : ℝ) := Finset.sum_le_sum hdeg_lb
      linarith only [hsum_deg, hsum_per, hsum_bd, hnonuniq]


end PNP.SparseExpanderClosureAndFilterCore
