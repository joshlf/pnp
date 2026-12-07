/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExtendedResAndPRCore

/-!
# Hajós (1961) Graph-Theoretic Proof Calculus for Non-3-Colorability

This module formalizes finite simple undirected graphs (`HajosGraph`), proper `3`-colorings
(`IsProper3Coloring`, `Is3Colorable`), György Hajós's (1961) graph-theoretic proof calculus in both
tree-like (`HajosProof`) and DAG (`HajosDAGProof`) formulations, and the standard polynomial-time
propositional CNF encoding of `3`-colorability (`threeColorCNF`).

## Main Components

1. **Finite Simple Graphs and Proper `3`-Colorings (`Section 1`):**
   - `HajosGraph` with symmetric irreflexive boolean adjacency, graph homomorphisms
     (`IsHomomorphism`), `is3Colorable_of_hom`, and the base non-`3`-colorable axiom `k4Graph`
     (`k4Graph_not_3colorable`).
2. **Primitive Hajós Graph Operations (`Section 2`):**
   - `addVertex`, `addEdge`, `hajosJoin` (identifying `u₁ = u₂`, deleting `{u₁, v₁}` and
     `{u₂, v₂}`, and adding `{v₁, v₂}`), and `contract` (identifying two non-adjacent vertices),
     each with constructive soundness theorems preserving non-`3`-colorability.
3. **Tree-Like and DAG Hajós Proof Systems (`Section 3`):**
   - `HajosProof` (tree-like) and `HajosDAGProof` (DAG with graph-sharing and explicit
     representation size `HajosDAGProof.size`), mutual conversions (`hajosDAGToTree`,
     `hajosTreeToDAG`), and unconditional constructive soundness (`hajosProof_sound`,
     `hajosDAGProof_sound`).
4. **Derived Structural Combinators on `HajosDAGBuilder` (`Section 4`):**
   - `pushAddVertices`, `pushAddEdges`, `pushPermute` (deriving arbitrary vertex permutations in
     `2 * n` primitive Hajós steps without a relabeling axiom), `pushContractSuffixHom` (contracting
     any suffix of vertices along a graph homomorphism), and `pushJoinMerge` (Hajós join followed by
     shared-vertex identification).
5. **Hajós's 1961 Completeness Theorem (`Section 5`):**
   - Constructive proof (`hajos_dag_complete`, `hajos_complete`) that every finite non-`3`-colorable
     graph is derivable in the Hajós calculus, by strong induction on the count of missing edges
     via non-adjacency equivalence classes and `K₄` cliques.
6. **Polynomial-Size `3`-Coloring CNF Encoding (`Section 6`):**
   - `threeColorCNF G` over `3 * G.numV` Boolean variables with at-least-one, at-most-one, and
     edge-conflict clauses, proving `threeColorCNF_sat_iff_3colorable`,
     `threeColorCNF_unsat_iff_not_3colorable`, and quadratic CNF size bounds.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.HajosCalculus

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExtendedResAndPR
open PNP.BussFregePHP

/-! ## Section 1: Finite Simple Graphs, Homomorphisms, and Proper `3`-Colorings -/

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

private theorem dite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : p) : (if h : p then a h else b h) = a hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem dite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : ¬p) : (if h : p then a h else b h) = b hp := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

/-- A finite simple undirected graph on vertex set `Fin numV` with symmetric irreflexive adjacency. -/
structure HajosGraph where
  numV : Nat
  adj : Fin numV → Fin numV → Bool
  symm : ∀ u v : Fin numV, adj u v = adj v u
  loopless : ∀ u : Fin numV, adj u u = false

/-- Extensionality for `HajosGraph` when two graphs have the same vertex count and adjacency. -/
theorem HajosGraph.ext_same {G H : HajosGraph} (hV : G.numV = H.numV)
    (hAdj : ∀ (u v : Fin G.numV), G.adj u v = H.adj (Fin.cast hV u) (Fin.cast hV v)) :
    G = H := by
  cases G with
  | mk n₁ a₁ s₁ l₁ =>
      cases H with
      | mk n₂ a₂ s₂ l₂ =>
          dsimp only at hV hAdj
          subst hV
          have ha : a₁ = a₂ := funext fun u => funext fun v => hAdj u v
          subst ha
          rfl

/-- Extensionality for two `HajosGraph`s with identical vertex count `numV`. -/
theorem HajosGraph.ext_adj {G H : HajosGraph} (hV : G.numV = H.numV)
    (hAdj : ∀ (i j : Nat) (hi₁ : i < G.numV) (hj₁ : j < G.numV)
        (hi₂ : i < H.numV) (hj₂ : j < H.numV),
      G.adj ⟨i, hi₁⟩ ⟨j, hj₁⟩ = H.adj ⟨i, hi₂⟩ ⟨j, hj₂⟩) :
    G = H :=
  HajosGraph.ext_same hV fun u v => hAdj u.val v.val u.isLt v.isLt (hV ▸ u.isLt) (hV ▸ v.isLt)

/-- A proper `3`-coloring of `G` assigns colors in `Fin 3` so adjacent vertices get distinct colors. -/
def IsProper3Coloring (G : HajosGraph) (c : Fin G.numV → Fin 3) : Prop :=
  ∀ u v : Fin G.numV, G.adj u v = true → c u ≠ c v

/-- `G` is `3`-colorable if it admits a proper `3`-coloring. -/
def Is3Colorable (G : HajosGraph) : Prop :=
  ∃ c : Fin G.numV → Fin 3, IsProper3Coloring G c

/-- A graph homomorphism `f : G → H` preserves adjacency. -/
def IsHomomorphism (G H : HajosGraph) (f : Fin G.numV → Fin H.numV) : Prop :=
  ∀ u v : Fin G.numV, G.adj u v = true → H.adj (f u) (f v) = true

/-- Pulling back a proper `3`-coloring along a graph homomorphism yields a proper `3`-coloring. -/
theorem isProper3Coloring_comp_hom {G H : HajosGraph} {f : Fin G.numV → Fin H.numV}
    (hf : IsHomomorphism G H f) {c : Fin H.numV → Fin 3} (hc : IsProper3Coloring H c) :
    IsProper3Coloring G (fun u => c (f u)) :=
  fun u v huv => hc (f u) (f v) (hf u v huv)

/-- If there is a homomorphism `G → H` and `H` is `3`-colorable, then `G` is `3`-colorable. -/
theorem is3Colorable_of_hom {G H : HajosGraph} {f : Fin G.numV → Fin H.numV}
    (hf : IsHomomorphism G H f) (hH : Is3Colorable H) : Is3Colorable G :=
  let ⟨c, hc⟩ := hH
  ⟨fun u => c (f u), isProper3Coloring_comp_hom hf hc⟩

/-- Contrapositive of `is3Colorable_of_hom`: homomorphisms preserve non-`3`-colorability. -/
theorem not_3colorable_of_hom {G H : HajosGraph} {f : Fin G.numV → Fin H.numV}
    (hf : IsHomomorphism G H f) (hG : ¬ Is3Colorable G) : ¬ Is3Colorable H :=
  fun hH => hG (is3Colorable_of_hom hf hH)

/-- Any graph with fewer than `4` vertices is `3`-colorable (using the identity on `Fin 3`). -/
theorem is3Colorable_of_numV_le_three {G : HajosGraph} (h : G.numV ≤ 3) : Is3Colorable G := by
  refine ⟨fun v => ⟨v.val, by omega⟩, fun u v huv heq => ?_⟩
  have hval : u.val = v.val := Fin.mk.inj heq
  have hEq : u = v := Fin.ext hval
  subst hEq
  rw [G.loopless u] at huv
  cases huv

/-- Every non-`3`-colorable graph has at least `4` vertices. -/
theorem four_le_numV_of_not_3colorable {G : HajosGraph} (h : ¬ Is3Colorable G) : 4 ≤ G.numV := by
  by_cases hlt : G.numV ≤ 3
  · exact False.elim (h (is3Colorable_of_numV_le_three hlt))
  · omega

/-- The complete graph `K₄` on `4` vertices, the sole base axiom of the Hajós calculus. -/
def k4Graph : HajosGraph where
  numV := 4
  adj := fun u v => decide (u ≠ v)
  symm := fun u v => by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp [huv, hvu]
  loopless := fun u => by simp

/-- Constructive pigeonhole proof that `K₄` is not `3`-colorable (`[propext, Quot.sound]`). -/
theorem k4Graph_not_3colorable : ¬ Is3Colorable k4Graph := by
  rintro ⟨c, hc⟩
  let v0 : Fin k4Graph.numV := ⟨0, by dsimp only [k4Graph]; omega⟩
  let v1 : Fin k4Graph.numV := ⟨1, by dsimp only [k4Graph]; omega⟩
  let v2 : Fin k4Graph.numV := ⟨2, by dsimp only [k4Graph]; omega⟩
  let v3 : Fin k4Graph.numV := ⟨3, by dsimp only [k4Graph]; omega⟩
  have h01 : c v0 ≠ c v1 := hc v0 v1 (by decide)
  have h02 : c v0 ≠ c v2 := hc v0 v2 (by decide)
  have h03 : c v0 ≠ c v3 := hc v0 v3 (by decide)
  have h12 : c v1 ≠ c v2 := hc v1 v2 (by decide)
  have h13 : c v1 ≠ c v3 := hc v1 v3 (by decide)
  have h23 : c v2 ≠ c v3 := hc v2 v3 (by decide)
  rcases h_c0 : c v0 with ⟨a0, ha0⟩
  rcases h_c1 : c v1 with ⟨a1, ha1⟩
  rcases h_c2 : c v2 with ⟨a2, ha2⟩
  rcases h_c3 : c v3 with ⟨a3, ha3⟩
  rw [h_c0, h_c1] at h01
  rw [h_c0, h_c2] at h02
  rw [h_c0, h_c3] at h03
  rw [h_c1, h_c2] at h12
  rw [h_c1, h_c3] at h13
  rw [h_c2, h_c3] at h23
  have n01 : a0 ≠ a1 := fun h => h01 (Fin.ext h)
  have n02 : a0 ≠ a2 := fun h => h02 (Fin.ext h)
  have n03 : a0 ≠ a3 := fun h => h03 (Fin.ext h)
  have n12 : a1 ≠ a2 := fun h => h12 (Fin.ext h)
  have n13 : a1 ≠ a3 := fun h => h13 (Fin.ext h)
  have n23 : a2 ≠ a3 := fun h => h23 (Fin.ext h)
  omega

/-- Any graph containing a `K₄` clique (`4` pairwise adjacent vertices) is not `3`-colorable. -/
theorem not_3colorable_of_k4_clique {G : HajosGraph} (w : Fin 4 → Fin G.numV)
    (hclique : ∀ i j : Fin 4, i ≠ j → G.adj (w i) (w j) = true) : ¬ Is3Colorable G :=
  not_3colorable_of_hom (G := k4Graph) (H := G) (f := w)
    (fun i j hij => by
      have hne : (i : Fin 4) ≠ (j : Fin 4) := of_decide_eq_true (p := (i : Fin 4) ≠ (j : Fin 4)) hij
      exact hclique i j hne) k4Graph_not_3colorable

/-! ## Section 2: Primitive Hajós Operations (`addVertex`, `addEdge`, `hajosJoin`, `contract`) -/

/-- **Hajós Rule 1a (`addVertex`):** append one isolated vertex `⟨G.numV, _⟩` to `G`. -/
def addVertex (G : HajosGraph) : HajosGraph where
  numV := G.numV + 1
  adj := fun u v =>
    if hu : u.val < G.numV then
      if hv : v.val < G.numV then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else false
  symm := fun u v => by
    by_cases hu : u.val < G.numV <;> by_cases hv : v.val < G.numV
    · simp only [hu, hv, ↓reduceDIte]; exact G.symm _ _
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
  loopless := fun u => by
    by_cases hu : u.val < G.numV
    · simp only [hu, ↓reduceDIte]; exact G.loopless _
    · simp only [hu, ↓reduceDIte]

/-- Inclusion `Fin G.numV → Fin (addVertex G).numV` is a graph homomorphism. -/
theorem addVertex_hom (G : HajosGraph) :
    IsHomomorphism G (addVertex G) (fun u => ⟨u.val, by dsimp only [addVertex]; omega⟩) := by
  intro u v huv
  dsimp only [addVertex]
  simp only [u.isLt, v.isLt, ↓reduceDIte]
  exact huv

/-- Soundness of `addVertex`: adding an isolated vertex preserves non-`3`-colorability. -/
theorem addVertex_sound {G : HajosGraph} (hG : ¬ Is3Colorable G) :
    ¬ Is3Colorable (addVertex G) :=
  not_3colorable_of_hom (addVertex_hom G) hG

/-- **Hajós Rule 1b (`addEdge`):** add the undirected edge `{u, v}` (`u ≠ v`) to `G`. -/
def addEdge (G : HajosGraph) (u v : Fin G.numV) (huv : u ≠ v) : HajosGraph where
  numV := G.numV
  adj := fun x y => G.adj x y || decide (x = u ∧ y = v) || decide (x = v ∧ y = u)
  symm := fun x y => by
    rw [G.symm x y]
    by_cases h1 : x = u ∧ y = v
    · rw [h1.1, h1.2]
      have h2 : ¬ (v = u ∧ u = v) := fun h => huv h.2
      simp [h2]
    · by_cases h2 : x = v ∧ y = u
      · rw [h2.1, h2.2]
        have h1' : ¬ (v = u ∧ u = v) := fun h => huv h.2
        simp [h1']
      · have h3 : ¬ (y = u ∧ x = v) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (y = v ∧ x = u) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]
  loopless := fun x => by
    have h1 : ¬ (x = u ∧ x = v) := fun ⟨hxu, hxv⟩ => huv (hxu.symm.trans hxv)
    have h2 : ¬ (x = v ∧ x = u) := fun ⟨hxv, hxu⟩ => huv (hxu.symm.trans hxv)
    simp [G.loopless x, h1, h2]

/-- Identity map `G → addEdge G u v huv` is a graph homomorphism. -/
theorem addEdge_hom (G : HajosGraph) (u v : Fin G.numV) (huv : u ≠ v) :
    IsHomomorphism G (addEdge G u v huv) id := by
  intro x y hxy
  dsimp only [addEdge, id]
  rw [hxy]; rfl

/-- Soundness of `addEdge`: adding an edge preserves non-`3`-colorability. -/
theorem addEdge_sound {G : HajosGraph} (u v : Fin G.numV) (huv : u ≠ v)
    (hG : ¬ Is3Colorable G) : ¬ Is3Colorable (addEdge G u v huv) :=
  not_3colorable_of_hom (addEdge_hom G u v huv) hG

/-- Embedding of `G₁` into `hajosJoin G₁ G₂ u₁ v₁ u₂ v₂` (indices `0 .. G₁.numV - 1`). -/
def joinIn1 (n₁ n₂ : Nat) (h₂ : 0 < n₂) (x : Fin n₁) : Fin (n₁ + n₂ - 1) :=
  ⟨x.val, by omega⟩

/-- Embedding of `G₂` into `hajosJoin G₁ G₂ u₁ v₁ u₂ v₂`: sends `u₂` to `u₁` and all other
vertices of `G₂` injectively into `n₁ .. n₁ + n₂ - 2`. -/
def joinIn2 (n₁ n₂ : Nat) (u₁ : Fin n₁) (u₂ : Fin n₂) (y : Fin n₂) : Fin (n₁ + n₂ - 1) :=
  if h : y = u₂ then ⟨u₁.val, by have := u₁.isLt; have := u₂.isLt; omega⟩
  else if hlt : y.val < u₂.val then ⟨n₁ + y.val, by have := u₂.isLt; omega⟩
  else ⟨n₁ + (y.val - 1), by
    have hne : y.val ≠ u₂.val := fun heq => h (Fin.ext heq)
    have := y.isLt; have := u₂.isLt; omega⟩

/-- Inverse of `joinIn2` on the suffix `n₁ .. n₁ + n₂ - 2`, mapping onto `Fin n₂ \ {u₂}`. -/
def joinOut2 (n₁ n₂ : Nat) (u₂ : Fin n₂) (x : Fin (n₁ + n₂ - 1)) (hx : n₁ ≤ x.val) : Fin n₂ :=
  let r := x.val - n₁
  if hlt : r < u₂.val then ⟨r, by have := u₂.isLt; omega⟩
  else ⟨r + 1, by have := x.isLt; have := u₂.isLt; omega⟩

/-- Every vertex returned by `joinOut2` is distinct from `u₂`. -/
theorem joinOut2_ne (n₁ n₂ : Nat) (u₂ : Fin n₂) (x : Fin (n₁ + n₂ - 1)) (hx : n₁ ≤ x.val) :
    joinOut2 n₁ n₂ u₂ x hx ≠ u₂ := by
  dsimp only [joinOut2]
  split_ifs with hlt <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega

/-- `joinOut2` is a left inverse of `joinIn2` on vertices `y ≠ u₂`. -/
theorem joinOut2_joinIn2 {n₁ n₂ : Nat} (u₁ : Fin n₁) (u₂ : Fin n₂) (y : Fin n₂) (hy : y ≠ u₂) :
    ∃ hge : n₁ ≤ (joinIn2 n₁ n₂ u₁ u₂ y).val,
      joinOut2 n₁ n₂ u₂ (joinIn2 n₁ n₂ u₁ u₂ y) hge = y := by
  have hyval : y.val ≠ u₂.val := fun h => hy (Fin.ext h)
  dsimp only [joinIn2]
  rw [dite_neg_eq hy]
  by_cases hlt : y.val < u₂.val
  · rw [dite_pos_eq hlt]
    refine ⟨Nat.le_add_right n₁ y.val, ?_⟩
    dsimp only [joinOut2]
    have hr : n₁ + y.val - n₁ = y.val := Nat.add_sub_cancel_left n₁ y.val
    rw [dite_pos_eq (by omega)]
    exact Fin.ext hr
  · rw [dite_neg_eq hlt]
    refine ⟨Nat.le_add_right n₁ (y.val - 1), ?_⟩
    dsimp only [joinOut2]
    have hr : n₁ + (y.val - 1) - n₁ = y.val - 1 := Nat.add_sub_cancel_left n₁ (y.val - 1)
    have hnot : ¬ (n₁ + (y.val - 1) - n₁ < u₂.val) := by omega
    rw [dite_neg_eq hnot]
    exact Fin.ext (by dsimp only; omega)

/-- **Hajós Rule 2 (`hajosJoin`):** form the disjoint union of `G₁` and `G₂`, identify `u₁ = u₂`,
delete `{u₁, v₁}` and `{u₂, v₂}`, and add the edge `{v₁, v₂}`. -/
def hajosJoin (G₁ G₂ : HajosGraph) (u₁ v₁ : Fin G₁.numV) (u₂ v₂ : Fin G₂.numV)
    (_he₁ : G₁.adj u₁ v₁ = true) (_he₂ : G₂.adj u₂ v₂ = true) : HajosGraph where
  numV := G₁.numV + G₂.numV - 1
  adj := fun a b =>
    if ha : a.val < G₁.numV then
      if hb : b.val < G₁.numV then
        let a' : Fin G₁.numV := ⟨a.val, ha⟩
        let b' : Fin G₁.numV := ⟨b.val, hb⟩
        G₁.adj a' b' && !(decide (a' = u₁ ∧ b' = v₁) || decide (a' = v₁ ∧ b' = u₁))
      else
        let a' : Fin G₁.numV := ⟨a.val, ha⟩
        let b' : Fin G₂.numV := joinOut2 G₁.numV G₂.numV u₂ b (Nat.le_of_not_lt hb)
        (decide (a' = u₁) && G₂.adj u₂ b' && !decide (b' = v₂)) ||
        (decide (a' = v₁) && decide (b' = v₂))
    else
      if hb : b.val < G₁.numV then
        let a' : Fin G₂.numV := joinOut2 G₁.numV G₂.numV u₂ a (Nat.le_of_not_lt ha)
        let b' : Fin G₁.numV := ⟨b.val, hb⟩
        (decide (b' = u₁) && G₂.adj u₂ a' && !decide (a' = v₂)) ||
        (decide (b' = v₁) && decide (a' = v₂))
      else
        let a' : Fin G₂.numV := joinOut2 G₁.numV G₂.numV u₂ a (Nat.le_of_not_lt ha)
        let b' : Fin G₂.numV := joinOut2 G₁.numV G₂.numV u₂ b (Nat.le_of_not_lt hb)
        G₂.adj a' b'
  symm := fun a b => by
    by_cases ha : a.val < G₁.numV <;> by_cases hb : b.val < G₁.numV
    · simp only [ha, hb, ↓reduceDIte]
      rw [G₁.symm ⟨a.val, ha⟩ ⟨b.val, hb⟩]
      by_cases h1 : (⟨a.val, ha⟩ : Fin G₁.numV) = u₁ ∧ (⟨b.val, hb⟩ : Fin G₁.numV) = v₁
      · rcases h1 with ⟨h1a, h1b⟩
        simp [h1a, h1b]
      · by_cases h2 : (⟨a.val, ha⟩ : Fin G₁.numV) = v₁ ∧ (⟨b.val, hb⟩ : Fin G₁.numV) = u₁
        · rcases h2 with ⟨h2a, h2b⟩
          simp [h2a, h2b]
        · have h3 : ¬ ((⟨b.val, hb⟩ : Fin G₁.numV) = u₁ ∧ (⟨a.val, ha⟩ : Fin G₁.numV) = v₁) :=
            fun h => h2 ⟨h.2, h.1⟩
          have h4 : ¬ ((⟨b.val, hb⟩ : Fin G₁.numV) = v₁ ∧ (⟨a.val, ha⟩ : Fin G₁.numV) = u₁) :=
            fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, h3, h4]
    · simp only [ha, hb, ↓reduceDIte]
    · simp only [ha, hb, ↓reduceDIte]
    · simp only [ha, hb, ↓reduceDIte]; exact G₂.symm _ _
  loopless := fun a => by
    by_cases ha : a.val < G₁.numV
    · simp only [ha, ↓reduceDIte, G₁.loopless, Bool.false_and]
    · simp only [ha, ↓reduceDIte, G₂.loopless]

/-- Every edge of `G₁` other than `{u₁, v₁}` is preserved by `joinIn1` inside `hajosJoin`. -/
theorem hajosJoin_adj_in1 {G₁ G₂ : HajosGraph} {u₁ v₁ : Fin G₁.numV} {u₂ v₂ : Fin G₂.numV}
    (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true)
    (x y : Fin G₁.numV) (hxy : G₁.adj x y = true)
    (hne1 : ¬ (x = u₁ ∧ y = v₁)) (hne2 : ¬ (x = v₁ ∧ y = u₁)) :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂).adj
      (joinIn1 G₁.numV G₂.numV (Nat.lt_of_le_of_lt (Nat.zero_le _) u₂.isLt) x)
      (joinIn1 G₁.numV G₂.numV (Nat.lt_of_le_of_lt (Nat.zero_le _) u₂.isLt) y) = true := by
  dsimp only [hajosJoin, joinIn1]
  simp only [x.isLt, y.isLt, ↓reduceDIte, hxy, decide_eq_false hne1, decide_eq_false hne2,
    Bool.or_false, Bool.not_false, Bool.and_true]

/-- Every edge of `G₂` other than `{u₂, v₂}` is preserved by `joinIn2` inside `hajosJoin`. -/
theorem hajosJoin_adj_in2 {G₁ G₂ : HajosGraph} {u₁ v₁ : Fin G₁.numV} {u₂ v₂ : Fin G₂.numV}
    (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true)
    (x y : Fin G₂.numV) (hxy : G₂.adj x y = true)
    (hne1 : ¬ (x = u₂ ∧ y = v₂)) (hne2 : ¬ (x = v₂ ∧ y = u₂)) :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂).adj
      (joinIn2 G₁.numV G₂.numV u₁ u₂ x) (joinIn2 G₁.numV G₂.numV u₁ u₂ y) = true := by
  have hxy_ne : x ≠ y := fun h => by subst h; rw [G₂.loopless] at hxy; cases hxy
  by_cases hxu : x = u₂
  · rw [hxu] at hxy hxy_ne hne1 ⊢
    have hyu : y ≠ u₂ := Ne.symm hxy_ne
    have hyv : y ≠ v₂ := fun h => hne1 ⟨rfl, h⟩
    obtain ⟨hge, hout⟩ := joinOut2_joinIn2 u₁ u₂ y hyu
    have hlt : (joinIn2 G₁.numV G₂.numV u₁ u₂ u₂).val < G₁.numV := by
      simp only [joinIn2, ↓reduceDIte]; exact u₁.isLt
    have hnot : ¬ (joinIn2 G₁.numV G₂.numV u₁ u₂ y).val < G₁.numV := Nat.not_lt.mpr hge
    dsimp only [hajosJoin]
    rw [dite_pos_eq hlt, dite_neg_eq hnot]
    have ha_eq : (⟨(joinIn2 G₁.numV G₂.numV u₁ u₂ u₂).val, hlt⟩ : Fin G₁.numV) = u₁ := by
      apply Fin.ext; simp only [joinIn2, ↓reduceDIte]
    have hb_eq : joinOut2 G₁.numV G₂.numV u₂ (joinIn2 G₁.numV G₂.numV u₁ u₂ y)
        (Nat.le_of_not_lt hnot) = y := hout
    rw [ha_eq, hb_eq, hxy, decide_eq_true rfl, decide_eq_false hyv]
    rfl
  · by_cases hyu : y = u₂
    · rw [hyu] at hxy hne2 ⊢
      have hxv : x ≠ v₂ := fun h => hne2 ⟨h, rfl⟩
      obtain ⟨hge, hout⟩ := joinOut2_joinIn2 u₁ u₂ x hxu
      have hlt : (joinIn2 G₁.numV G₂.numV u₁ u₂ u₂).val < G₁.numV := by
        simp only [joinIn2, ↓reduceDIte]; exact u₁.isLt
      have hnot : ¬ (joinIn2 G₁.numV G₂.numV u₁ u₂ x).val < G₁.numV := Nat.not_lt.mpr hge
      dsimp only [hajosJoin]
      rw [dite_neg_eq hnot, dite_pos_eq hlt]
      have hb_eq : (⟨(joinIn2 G₁.numV G₂.numV u₁ u₂ u₂).val, hlt⟩ : Fin G₁.numV) = u₁ := by
        apply Fin.ext; simp only [joinIn2, ↓reduceDIte]
      have ha_eq : joinOut2 G₁.numV G₂.numV u₂ (joinIn2 G₁.numV G₂.numV u₁ u₂ x)
          (Nat.le_of_not_lt hnot) = x := hout
      rw [hb_eq, ha_eq, G₂.symm u₂ x, hxy, decide_eq_true rfl, decide_eq_false hxv]
      rfl
    · obtain ⟨hge1, hout1⟩ := joinOut2_joinIn2 u₁ u₂ x hxu
      obtain ⟨hge2, hout2⟩ := joinOut2_joinIn2 u₁ u₂ y hyu
      have hnot1 : ¬ (joinIn2 G₁.numV G₂.numV u₁ u₂ x).val < G₁.numV := Nat.not_lt.mpr hge1
      have hnot2 : ¬ (joinIn2 G₁.numV G₂.numV u₁ u₂ y).val < G₁.numV := Nat.not_lt.mpr hge2
      dsimp only [hajosJoin]
      rw [dite_neg_eq hnot1, dite_neg_eq hnot2, hout1, hout2]
      exact hxy

/-- The new cross-edge `{joinIn1 v₁, joinIn2 v₂}` is present in `hajosJoin`. -/
theorem hajosJoin_adj_cross {G₁ G₂ : HajosGraph} {u₁ v₁ : Fin G₁.numV} {u₂ v₂ : Fin G₂.numV}
    (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true) :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂).adj
      (joinIn1 G₁.numV G₂.numV (Nat.lt_of_le_of_lt (Nat.zero_le _) u₂.isLt) v₁)
      (joinIn2 G₁.numV G₂.numV u₁ u₂ v₂) = true := by
  have hv₂u₂ : v₂ ≠ u₂ := fun h => by subst h; rw [G₂.loopless] at he₂; cases he₂
  obtain ⟨hge, hout⟩ := joinOut2_joinIn2 u₁ u₂ v₂ hv₂u₂
  have hnot : ¬ (joinIn2 G₁.numV G₂.numV u₁ u₂ v₂).val < G₁.numV := Nat.not_lt.mpr hge
  dsimp only [hajosJoin, joinIn1]
  rw [dite_pos_eq v₁.isLt, dite_neg_eq hnot, hout]
  simp

/-- Soundness of `hajosJoin`: the Hajós join of two non-`3`-colorable graphs is non-`3`-colorable. -/
theorem hajosJoin_sound {G₁ G₂ : HajosGraph} {u₁ v₁ : Fin G₁.numV} {u₂ v₂ : Fin G₂.numV}
    (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true)
    (hG₁ : ¬ Is3Colorable G₁) (hG₂ : ¬ Is3Colorable G₂) :
    ¬ Is3Colorable (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂) := by
  rintro ⟨c, hc⟩
  have h2pos : 0 < G₂.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) u₂.isLt
  have hcross : c (joinIn1 G₁.numV G₂.numV h2pos v₁) ≠ c (joinIn2 G₁.numV G₂.numV u₁ u₂ v₂) :=
    hc _ _ (hajosJoin_adj_cross he₁ he₂)
  have huEq : joinIn1 G₁.numV G₂.numV h2pos u₁ = joinIn2 G₁.numV G₂.numV u₁ u₂ u₂ := by
    apply Fin.ext; simp only [joinIn1, joinIn2, ↓reduceDIte]
  by_cases h1 : c (joinIn1 G₁.numV G₂.numV h2pos u₁) ≠ c (joinIn1 G₁.numV G₂.numV h2pos v₁)
  · apply hG₁
    refine ⟨fun x => c (joinIn1 G₁.numV G₂.numV h2pos x), fun x y hxy => ?_⟩
    by_cases hxy1 : x = u₁ ∧ y = v₁
    · rw [hxy1.1, hxy1.2]; exact h1
    · by_cases hxy2 : x = v₁ ∧ y = u₁
      · rw [hxy2.1, hxy2.2]; exact Ne.symm h1
      · exact hc _ _ (hajosJoin_adj_in1 he₁ he₂ x y hxy hxy1 hxy2)
  · have h1eq : c (joinIn1 G₁.numV G₂.numV h2pos u₁) = c (joinIn1 G₁.numV G₂.numV h2pos v₁) :=
      Decidable.of_not_not h1
    have h2 : c (joinIn2 G₁.numV G₂.numV u₁ u₂ u₂) ≠ c (joinIn2 G₁.numV G₂.numV u₁ u₂ v₂) := by
      rw [← huEq, h1eq]; exact hcross
    apply hG₂
    refine ⟨fun x => c (joinIn2 G₁.numV G₂.numV u₁ u₂ x), fun x y hxy => ?_⟩
    by_cases hxy1 : x = u₂ ∧ y = v₂
    · rw [hxy1.1, hxy1.2]; exact h2
    · by_cases hxy2 : x = v₂ ∧ y = u₂
      · rw [hxy2.1, hxy2.2]; exact Ne.symm h2
      · exact hc _ _ (hajosJoin_adj_in2 he₁ he₂ x y hxy hxy1 hxy2)

/-- Inverse embedding `Fin (n - 1) → Fin n` skipping vertex `v`. -/
def uncontract (n : Nat) (v : Fin n) (a : Fin (n - 1)) : Fin n :=
  if hlt : a.val < v.val then ⟨a.val, by have := v.isLt; omega⟩
  else ⟨a.val + 1, by have := a.isLt; have := v.isLt; omega⟩

/-- Every vertex in the image of `uncontract` is distinct from `v`. -/
theorem uncontract_ne (n : Nat) (v : Fin n) (a : Fin (n - 1)) : uncontract n v a ≠ v := by
  dsimp only [uncontract]
  split_ifs with hlt <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega

/-- Contraction surjection `Fin n → Fin (n - 1)` deleting `v` and redirecting `v` to `u`. -/
def contractMap (n : Nat) (u v : Fin n) (huv : u ≠ v) (x : Fin n) : Fin (n - 1) :=
  if hx : x = v then
    if hlt : u.val < v.val then ⟨u.val, by have := v.isLt; omega⟩
    else ⟨u.val - 1, by
      have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have := u.isLt; have := v.isLt; omega⟩
  else if hlt : x.val < v.val then ⟨x.val, by have := v.isLt; omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ v.val := fun h => hx (Fin.ext h)
    have := x.isLt; have := v.isLt; omega⟩

/-- `contractMap` sends `v` and `u` to the same target vertex. -/
theorem contractMap_v_eq_u (n : Nat) (u v : Fin n) (huv : u ≠ v) :
    contractMap n u v huv v = contractMap n u v huv u := by
  dsimp only [contractMap]
  rw [dite_pos_eq rfl, dite_neg_eq huv]

/-- `uncontract` is a left inverse to `contractMap` on every `x ≠ v`. -/
theorem uncontract_contractMap_of_ne {n : Nat} (u v : Fin n) (huv : u ≠ v) (x : Fin n)
    (hx : x ≠ v) :
    uncontract n v (contractMap n u v huv x) = x := by
  have hxval : x.val ≠ v.val := fun h => hx (Fin.ext h)
  dsimp only [contractMap, uncontract]
  rw [dite_neg_eq hx]
  by_cases hlt : x.val < v.val
  · rw [dite_pos_eq hlt, dite_pos_eq hlt]
  · rw [dite_neg_eq hlt, dite_neg_eq (by dsimp only; omega)]
    exact Fin.ext (by dsimp only; omega)

/-- `contractMap` is a left inverse to `uncontract`. -/
theorem contractMap_uncontract {n : Nat} (u v : Fin n) (huv : u ≠ v) (a : Fin (n - 1)) :
    contractMap n u v huv (uncontract n v a) = a := by
  have hne := uncontract_ne n v a
  by_cases hlt : a.val < v.val
  · have hun : uncontract n v a = ⟨a.val, by have := v.isLt; omega⟩ := by
      dsimp only [uncontract]; rw [dite_pos_eq hlt]
    rw [hun] at hne ⊢
    dsimp only [contractMap]
    rw [dite_neg_eq hne, dite_pos_eq hlt]
  · have hun : uncontract n v a = ⟨a.val + 1, by have := a.isLt; have := v.isLt; omega⟩ := by
      dsimp only [uncontract]; rw [dite_neg_eq hlt]
    rw [hun] at hne ⊢
    dsimp only [contractMap]
    rw [dite_neg_eq hne, dite_neg_eq (by omega)]
    exact Fin.ext (by simp only [Nat.add_sub_cancel])

/-- Two vertices collide under `contractMap` iff they are equal or form the pair `{u, v}`. -/
theorem contractMap_eq_iff {n : Nat} (u v : Fin n) (huv : u ≠ v) (x y : Fin n) :
    contractMap n u v huv x = contractMap n u v huv y ↔
      x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro heq
    by_cases hx : x = v <;> by_cases hy : y = v
    · rw [hx, hy]; exact Or.inl rfl
    · rw [hx] at heq ⊢
      rw [contractMap_v_eq_u] at heq
      have hux := congrArg (uncontract n v) heq
      rw [uncontract_contractMap_of_ne u v huv u huv,
          uncontract_contractMap_of_ne u v huv y hy] at hux
      exact Or.inr (Or.inr ⟨rfl, hux.symm⟩)
    · rw [hy] at heq ⊢
      rw [contractMap_v_eq_u] at heq
      have hux := congrArg (uncontract n v) heq
      rw [uncontract_contractMap_of_ne u v huv x hx,
          uncontract_contractMap_of_ne u v huv u huv] at hux
      exact Or.inr (Or.inl ⟨hux, rfl⟩)
    · have hux := congrArg (uncontract n v) heq
      rw [uncontract_contractMap_of_ne u v huv x hx,
          uncontract_contractMap_of_ne u v huv y hy] at hux
      exact Or.inl hux
  · rintro (hxy | ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩)
    · rw [hxy]
    · rw [hxu, hyv]; exact (contractMap_v_eq_u n u v huv).symm
    · rw [hxv, hyu]; exact contractMap_v_eq_u n u v huv

/-- **Hajós Rule 3 (`contract`):** identify two non-adjacent vertices `u, v` (`u ≠ v`),
deleting index `v` and merging `N(v)` into `N(u)`. -/
def contract (G : HajosGraph) (u v : Fin G.numV) (huv : u ≠ v)
    (_hnon : G.adj u v = false) : HajosGraph where
  numV := G.numV - 1
  adj := fun a b =>
    let uT := contractMap G.numV u v huv u
    if a = b then false
    else if a = uT then G.adj u (uncontract G.numV v b) || G.adj v (uncontract G.numV v b)
    else if b = uT then G.adj (uncontract G.numV v a) u || G.adj (uncontract G.numV v a) v
    else G.adj (uncontract G.numV v a) (uncontract G.numV v b)
  symm := fun a b => by
    dsimp only
    by_cases hab : a = b
    · rw [hab]
    · have hba : b ≠ a := Ne.symm hab
      rw [ite_neg_eq hab, ite_neg_eq hba]
      set uT := contractMap G.numV u v huv u
      by_cases ha : a = uT
      · rw [ha] at hab hba ⊢
        rw [ite_pos_eq rfl, ite_neg_eq hba, ite_pos_eq rfl, G.symm u, G.symm v]
      · by_cases hb : b = uT
        · rw [hb] at hab hba ⊢
          rw [ite_neg_eq ha, ite_pos_eq rfl, ite_pos_eq rfl, G.symm u, G.symm v]
        · rw [ite_neg_eq ha, ite_neg_eq hb, ite_neg_eq hb, ite_neg_eq ha, G.symm]
  loopless := fun a => by dsimp only; rw [ite_pos_eq rfl]

/-- `contractMap` is a graph homomorphism `G → contract G u v huv hnon`. -/
theorem contract_hom (G : HajosGraph) (u v : Fin G.numV) (huv : u ≠ v)
    (hnon : G.adj u v = false) :
    IsHomomorphism G (contract G u v huv hnon) (contractMap G.numV u v huv) := by
  intro x y hxy
  dsimp only [contract]
  have hne : contractMap G.numV u v huv x ≠ contractMap G.numV u v huv y := by
    intro heq
    rcases (contractMap_eq_iff u v huv x y).mp heq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, G.loopless] at hxy; cases hxy
    · rw [h1, h2, hnon] at hxy; cases hxy
    · rw [h1, h2, G.symm v u, hnon] at hxy; cases hxy
  rw [ite_neg_eq hne]
  set uT := contractMap G.numV u v huv u
  by_cases hxT : contractMap G.numV u v huv x = uT
  · rw [ite_pos_eq hxT]
    have hy_ne_v : y ≠ v := fun hyv => by
      rw [hyv, contractMap_v_eq_u] at hne; exact hne hxT
    rw [uncontract_contractMap_of_ne u v huv y hy_ne_v]
    rcases (contractMap_eq_iff u v huv x u).mp hxT with h1 | ⟨_, hvu⟩ | ⟨h1, _⟩
    · rw [h1] at hxy; rw [hxy]; rfl
    · exact False.elim (huv hvu)
    · rw [h1] at hxy; rw [hxy, Bool.or_true]
  · rw [ite_neg_eq hxT]
    have hx_ne_v : x ≠ v := fun hxv => by
      rw [hxv] at hxT; exact hxT (contractMap_v_eq_u G.numV u v huv)
    by_cases hyT : contractMap G.numV u v huv y = uT
    · rw [ite_pos_eq hyT, uncontract_contractMap_of_ne u v huv x hx_ne_v]
      rcases (contractMap_eq_iff u v huv y u).mp hyT with h1 | ⟨_, hvu⟩ | ⟨h1, _⟩
      · rw [h1] at hxy; rw [hxy]; rfl
      · exact False.elim (huv hvu)
      · rw [h1] at hxy; rw [hxy, Bool.or_true]
    · rw [ite_neg_eq hyT]
      have hy_ne_v : y ≠ v := fun hyv => by
        rw [hyv] at hyT; exact hyT (contractMap_v_eq_u G.numV u v huv)
      rw [uncontract_contractMap_of_ne u v huv x hx_ne_v,
          uncontract_contractMap_of_ne u v huv y hy_ne_v]
      exact hxy

/-- Characterization of edges in `contract G u v`: an edge exists iff some preimage pair is an edge. -/
theorem contract_adj_iff (G : HajosGraph) (u v : Fin G.numV) (huv : u ≠ v)
    (hnon : G.adj u v = false) (a b : Fin (G.numV - 1)) :
    (contract G u v huv hnon).adj a b = true ↔
      ∃ x y : Fin G.numV,
        contractMap G.numV u v huv x = a ∧ contractMap G.numV u v huv y = b ∧
        G.adj x y = true := by
  constructor
  · intro hab
    dsimp only [contract] at hab
    by_cases heq : a = b
    · rw [ite_pos_eq heq] at hab; cases hab
    · rw [ite_neg_eq heq] at hab
      set uT := contractMap G.numV u v huv u
      by_cases ha : a = uT
      · rw [ite_pos_eq ha] at hab
        rcases Bool.or_eq_true_iff.mp hab with h1 | h2
        · exact ⟨u, uncontract G.numV v b, ha.symm, contractMap_uncontract u v huv b, h1⟩
        · exact ⟨v, uncontract G.numV v b, (contractMap_v_eq_u _ _ _ _).trans ha.symm,
            contractMap_uncontract u v huv b, h2⟩
      · rw [ite_neg_eq ha] at hab
        by_cases hb : b = uT
        · rw [ite_pos_eq hb] at hab
          rcases Bool.or_eq_true_iff.mp hab with h1 | h2
          · exact ⟨uncontract G.numV v a, u, contractMap_uncontract u v huv a, hb.symm, h1⟩
          · exact ⟨uncontract G.numV v a, v, contractMap_uncontract u v huv a,
              (contractMap_v_eq_u _ _ _ _).trans hb.symm, h2⟩
        · rw [ite_neg_eq hb] at hab
          exact ⟨uncontract G.numV v a, uncontract G.numV v b,
            contractMap_uncontract u v huv a, contractMap_uncontract u v huv b, hab⟩
  · rintro ⟨x, y, rfl, rfl, hxy⟩
    exact contract_hom G u v huv hnon x y hxy

/-- Soundness of `contract`: contracting two non-adjacent vertices preserves non-`3`-colorability. -/
theorem contract_sound {G : HajosGraph} (u v : Fin G.numV) (huv : u ≠ v)
    (hnon : G.adj u v = false) (hG : ¬ Is3Colorable G) :
    ¬ Is3Colorable (contract G u v huv hnon) :=
  not_3colorable_of_hom (contract_hom G u v huv hnon) hG

/-! ## Section 3: Tree-Like `HajosProof` and DAG `HajosDAGProof` with Soundness -/

/-- Tree-like derivation in Hajós's (1961) graph-theoretic proof calculus. -/
inductive HajosProof : HajosGraph → Type where
  | k4 : HajosProof k4Graph
  | addVertex {G : HajosGraph} : HajosProof G → HajosProof (addVertex G)
  | addEdge {G : HajosGraph} (u v : Fin G.numV) (huv : u ≠ v) :
      HajosProof G → HajosProof (addEdge G u v huv)
  | hajosJoin {G₁ G₂ : HajosGraph} (u₁ v₁ : Fin G₁.numV) (u₂ v₂ : Fin G₂.numV)
      (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true) :
      HajosProof G₁ → HajosProof G₂ → HajosProof (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂)
  | contract {G : HajosGraph} (u v : Fin G.numV) (huv : u ≠ v) (hnon : G.adj u v = false) :
      HajosProof G → HajosProof (contract G u v huv hnon)

/-- Unconditional constructive soundness of tree-like Hajós proofs (`[propext, Quot.sound]`). -/
theorem hajosProof_sound {G : HajosGraph} (π : HajosProof G) : ¬ Is3Colorable G := by
  induction π with
  | k4 => exact k4Graph_not_3colorable
  | addVertex _ ih => exact addVertex_sound ih
  | addEdge u v huv _ ih => exact addEdge_sound u v huv ih
  | hajosJoin _ _ _ _ he₁ he₂ _ _ ih₁ ih₂ => exact hajosJoin_sound he₁ he₂ ih₁ ih₂
  | contract u v huv hnon _ ih => exact contract_sound u v huv hnon ih

/-- A single justified step extending a DAG of previously derived graphs `prev`. -/
inductive HajosDAGRule (prev : List HajosGraph) : HajosGraph → Type where
  | k4 : HajosDAGRule prev k4Graph
  | addVertex (i : Nat) {G : HajosGraph} (h : prev[i]? = some G) :
      HajosDAGRule prev (addVertex G)
  | addEdge (i : Nat) {G : HajosGraph} (h : prev[i]? = some G)
      (u v : Fin G.numV) (huv : u ≠ v) :
      HajosDAGRule prev (addEdge G u v huv)
  | hajosJoin (i₁ i₂ : Nat) {G₁ G₂ : HajosGraph}
      (h₁ : prev[i₁]? = some G₁) (h₂ : prev[i₂]? = some G₂)
      (u₁ v₁ : Fin G₁.numV) (u₂ v₂ : Fin G₂.numV)
      (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true) :
      HajosDAGRule prev (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂)
  | contract (i : Nat) {G : HajosGraph} (h : prev[i]? = some G)
      (u v : Fin G.numV) (huv : u ≠ v) (hnon : G.adj u v = false) :
      HajosDAGRule prev (contract G u v huv hnon)

/-- A validated snoc-list trace of Hajós DAG derivation steps. -/
inductive HajosDAGTrace : List HajosGraph → Type where
  | nil : HajosDAGTrace []
  | snoc {prev : List HajosGraph} {G : HajosGraph}
      (tr : HajosDAGTrace prev) (step : HajosDAGRule prev G) :
      HajosDAGTrace (prev ++ [G])

/-- Total vertex-representation size of a list of graphs: `∑ (G.numV + 1)`. -/
def graphListSize (gs : List HajosGraph) : Nat :=
  gs.foldl (fun acc G => acc + G.numV + 1) 0

private theorem graphListSize_foldl_add (gs : List HajosGraph) (init : Nat) :
    gs.foldl (fun acc G => acc + G.numV + 1) init = init + graphListSize gs := by
  induction gs generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons G rest ih =>
      have hcons : graphListSize (G :: rest) = G.numV + 1 + graphListSize rest := by
        dsimp only [graphListSize]; simp only [List.foldl_cons, Nat.zero_add]; exact ih (G.numV + 1)
      simp only [List.foldl_cons]
      rw [ih (init + G.numV + 1), hcons]
      omega

/-- Appending one graph `G` adds `G.numV + 1` to `graphListSize`. -/
@[simp] theorem graphListSize_snoc (gs : List HajosGraph) (G : HajosGraph) :
    graphListSize (gs ++ [G]) = graphListSize gs + G.numV + 1 := by
  dsimp only [graphListSize]
  rw [List.foldl_append]
  rfl

/-- Appending two graph lists adds their `graphListSize`s. -/
theorem graphListSize_append (gs₁ gs₂ : List HajosGraph) :
    graphListSize (gs₁ ++ gs₂) = graphListSize gs₁ + graphListSize gs₂ := by
  dsimp only [graphListSize]
  rw [List.foldl_append, graphListSize_foldl_add]
  rfl

/-- The list length is bounded by `graphListSize`. -/
theorem length_le_graphListSize (gs : List HajosGraph) : gs.length ≤ graphListSize gs := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons G rest ih =>
      have hcons : graphListSize (G :: rest) = G.numV + 1 + graphListSize rest := by
        dsimp only [graphListSize]; simp only [List.foldl_cons, Nat.zero_add]
        exact graphListSize_foldl_add rest (G.numV + 1)
      rw [hcons, List.length_cons]; omega

/-- Every graph in `gs` satisfies `G.numV + 1 ≤ graphListSize gs`. -/
theorem mem_numV_le_graphListSize {gs : List HajosGraph} {G : HajosGraph} (h : G ∈ gs) :
    G.numV + 1 ≤ graphListSize gs := by
  induction gs with
  | nil => cases h
  | cons H rest ih =>
      have hcons : graphListSize (H :: rest) = H.numV + 1 + graphListSize rest := by
        dsimp only [graphListSize]; simp only [List.foldl_cons, Nat.zero_add]
        exact graphListSize_foldl_add rest (H.numV + 1)
      rw [hcons]
      rcases List.mem_cons.mp h with rfl | hrest
      · omega
      · have := ih hrest; omega

/-- A Hajós DAG proof deriving `G` as its final graph. -/
structure HajosDAGProof (G : HajosGraph) where
  graphs : List HajosGraph
  trace : HajosDAGTrace graphs
  nonempty : graphs ≠ []
  last_eq : graphs.getLast nonempty = G

/-- Representation size of a `HajosDAGProof`: sum of `G_i.numV + 1` across all DAG lines. -/
def HajosDAGProof.size {G : HajosGraph} (π : HajosDAGProof G) : Nat :=
  graphListSize π.graphs

/-- Number of lines in a `HajosDAGProof`. -/
def HajosDAGProof.stepCount {G : HajosGraph} (π : HajosDAGProof G) : Nat :=
  π.graphs.length

/-- Every `HajosDAGProof` has representation size at least `1`. -/
theorem HajosDAGProof.one_le_size {G : HajosGraph} (π : HajosDAGProof G) : 1 ≤ π.size := by
  have h1 : 1 ≤ π.graphs.length := List.length_pos_of_ne_nil π.nonempty
  have h2 := length_le_graphListSize π.graphs
  dsimp only [HajosDAGProof.size]; omega

/-- Every `HajosDAGProof G` satisfies `G.numV + 1 ≤ π.size`. -/
theorem HajosDAGProof.numV_lt_size {G : HajosGraph} (π : HajosDAGProof G) :
    G.numV + 1 ≤ π.size := by
  have hmem : π.graphs.getLast π.nonempty ∈ π.graphs := List.getLast_mem π.nonempty
  rw [π.last_eq] at hmem
  exact mem_numV_le_graphListSize hmem

/-- Every graph in a valid `HajosDAGTrace` is non-`3`-colorable. -/
theorem hajosDAGTrace_sound {gs : List HajosGraph} (tr : HajosDAGTrace gs) :
    ∀ (i : Nat) (G : HajosGraph), gs[i]? = some G → ¬ Is3Colorable G := by
  induction tr with
  | nil => intro i G h; cases h
  | @snoc prev H tr step ih =>
      intro i G h
      by_cases hlt : i < prev.length
      · rw [List.getElem?_append_left hlt] at h
        exact ih i G h
      · have hge : prev.length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge] at h
        cases hdiff : i - prev.length with
        | zero =>
            rw [hdiff] at h
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            cases step with
            | k4 => exact k4Graph_not_3colorable
            | addVertex j hj => exact addVertex_sound (ih j _ hj)
            | addEdge j hj u v huv => exact addEdge_sound u v huv (ih j _ hj)
            | hajosJoin j₁ j₂ hj₁ hj₂ _ _ _ _ he₁ he₂ =>
                exact hajosJoin_sound he₁ he₂ (ih j₁ _ hj₁) (ih j₂ _ hj₂)
            | contract j hj u v huv hnon => exact contract_sound u v huv hnon (ih j _ hj)
        | succ k =>
            rw [hdiff] at h; cases h

/-- Unconditional constructive soundness of `HajosDAGProof` (`[propext, Quot.sound]`). -/
theorem hajosDAGProof_sound {G : HajosGraph} (π : HajosDAGProof G) : ¬ Is3Colorable G := by
  have hpos : 0 < π.graphs.length := List.length_pos_of_ne_nil π.nonempty
  have hget : π.graphs[π.graphs.length - 1]? = some G := by
    rw [List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos),
        ← List.getLast_eq_getElem π.nonempty, π.last_eq]
  exact hajosDAGTrace_sound π.trace (π.graphs.length - 1) G hget

/-- Unwind a `HajosDAGTrace` constructively into a tree-like `HajosProof` for any line `i`. -/
def hajosDAGTraceToTree : {gs : List HajosGraph} → HajosDAGTrace gs →
    (i : Nat) → {G : HajosGraph} → gs[i]? = some G → HajosProof G
  | _, .nil, _, _, h => False.elim (by cases h)
  | _, @HajosDAGTrace.snoc prev H tr step, i, G, h =>
      if hlt : i < prev.length then
        hajosDAGTraceToTree tr i (by rwa [List.getElem?_append_left hlt] at h)
      else
        have hEq : H = G := by
          have hge : prev.length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem?_append_right hge] at h
          cases hd : i - prev.length with
          | zero =>
              rw [hd] at h; simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact h
          | succ _ => rw [hd] at h; cases h
        hEq ▸ match step with
          | .k4 => .k4
          | .addVertex j hj => .addVertex (hajosDAGTraceToTree tr j hj)
          | .addEdge j hj u v huv => .addEdge u v huv (hajosDAGTraceToTree tr j hj)
          | .hajosJoin j₁ j₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ =>
              .hajosJoin u₁ v₁ u₂ v₂ he₁ he₂
                (hajosDAGTraceToTree tr j₁ hj₁) (hajosDAGTraceToTree tr j₂ hj₂)
          | .contract j hj u v huv hnon =>
              .contract u v huv hnon (hajosDAGTraceToTree tr j hj)

/-- Convert any `HajosDAGProof G` into a tree-like `HajosProof G`. -/
def hajosDAGToTree {G : HajosGraph} (π : HajosDAGProof G) : HajosProof G :=
  have hpos : 0 < π.graphs.length := List.length_pos_of_ne_nil π.nonempty
  have hget : π.graphs[π.graphs.length - 1]? = some G := by
    rw [List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos),
        ← List.getLast_eq_getElem π.nonempty, π.last_eq]
  hajosDAGTraceToTree π.trace (π.graphs.length - 1) hget

/-- Incremental builder for constructing validated `HajosDAGProof`s with size tracking. -/
structure HajosDAGBuilder where
  graphs : List HajosGraph
  trace : HajosDAGTrace graphs

/-- Empty `HajosDAGBuilder` with zero steps. -/
def HajosDAGBuilder.empty : HajosDAGBuilder where
  graphs := []
  trace := .nil

/-- Assertion that graph `G` sits at index `i` in `b.graphs`. -/
def HajosDAGBuilder.HasGraph (b : HajosDAGBuilder) (i : Nat) (G : HajosGraph) : Prop :=
  b.graphs[i]? = some G

/-- Transport `HasGraph` along a graph equality. -/
theorem HajosDAGBuilder.HasGraph.cast {b : HajosDAGBuilder} {i : Nat} {G H : HajosGraph}
    (h : b.HasGraph i G) (heq : G = H) : b.HasGraph i H := by
  rw [← heq]; exact h

/-- Representation size of a `HajosDAGBuilder`. -/
def HajosDAGBuilder.size (b : HajosDAGBuilder) : Nat :=
  graphListSize b.graphs

/-- Push one justified `HajosDAGRule` onto `b`, returning the extended builder and new index. -/
def HajosDAGBuilder.push (b : HajosDAGBuilder) {G : HajosGraph} (step : HajosDAGRule b.graphs G) :
    { r : HajosDAGBuilder × Nat //
      r.1.size = b.size + G.numV + 1 ∧
      r.2 = b.graphs.length ∧
      r.1.HasGraph r.2 G ∧
      (∀ i H, b.HasGraph i H → r.1.HasGraph i H) ∧
      (∃ hne : r.1.graphs ≠ [], r.1.graphs.getLast hne = G) } :=
  let b' : HajosDAGBuilder := { graphs := b.graphs ++ [G], trace := .snoc b.trace step }
  have hne : b'.graphs ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  ⟨(b', b.graphs.length),
    by dsimp only [b', HajosDAGBuilder.size]; exact graphListSize_snoc b.graphs G,
    rfl,
    by dsimp only [HajosDAGBuilder.HasGraph, b']
       rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl,
    fun i H hi => by
      dsimp only [HajosDAGBuilder.HasGraph, b'] at hi ⊢
      have hlt : i < b.graphs.length := (List.getElem?_eq_some_iff.mp hi).1
      rw [List.getElem?_append_left hlt]; exact hi,
    ⟨hne, by dsimp only [b']; rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_singleton]⟩⟩

/-- Finalize a `HajosDAGBuilder` whose final graph is `G` into a `HajosDAGProof G`. -/
def HajosDAGBuilder.toProof (b : HajosDAGBuilder) {G : HajosGraph}
    (hne : b.graphs ≠ []) (hlast : b.graphs.getLast hne = G) : HajosDAGProof G where
  graphs := b.graphs
  trace := b.trace
  nonempty := hne
  last_eq := hlast

/-- Push `k4Graph` onto a `HajosDAGBuilder`. -/
def pushK4 (b : HajosDAGBuilder) :
    { r : HajosDAGBuilder × Nat //
      r.1.size = b.size + 5 ∧
      r.1.HasGraph r.2 k4Graph ∧
      (∀ j H, b.HasGraph j H → r.1.HasGraph j H) } :=
  let p := b.push .k4
  ⟨p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1⟩

/-- Push `addVertex G` given `b.HasGraph i G`. -/
def pushAddVertex (b : HajosDAGBuilder) (i : Nat) {G : HajosGraph} (h : b.HasGraph i G) :
    { r : HajosDAGBuilder × Nat //
      r.1.size = b.size + G.numV + 2 ∧
      r.1.HasGraph r.2 (addVertex G) ∧
      (∀ j H, b.HasGraph j H → r.1.HasGraph j H) } :=
  let p := b.push (.addVertex i h)
  ⟨p.1, by have hs := p.2.1; dsimp only [addVertex] at hs; omega, p.2.2.2.1, p.2.2.2.2.1⟩

/-- Push `addEdge G u v huv` given `b.HasGraph i G`. -/
def pushAddEdge (b : HajosDAGBuilder) (i : Nat) {G : HajosGraph} (h : b.HasGraph i G)
    (u v : Fin G.numV) (huv : u ≠ v) :
    { r : HajosDAGBuilder × Nat //
      r.1.size = b.size + G.numV + 1 ∧
      r.1.HasGraph r.2 (addEdge G u v huv) ∧
      (∀ j H, b.HasGraph j H → r.1.HasGraph j H) } :=
  let p := b.push (.addEdge i h u v huv)
  ⟨p.1, by have hs := p.2.1; dsimp only [addEdge] at hs; omega, p.2.2.2.1, p.2.2.2.2.1⟩

/-- Push `hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂` given `b.HasGraph i₁ G₁` and `b.HasGraph i₂ G₂`. -/
def pushHajosJoin (b : HajosDAGBuilder) (i₁ i₂ : Nat) {G₁ G₂ : HajosGraph}
    (h₁ : b.HasGraph i₁ G₁) (h₂ : b.HasGraph i₂ G₂)
    (u₁ v₁ : Fin G₁.numV) (u₂ v₂ : Fin G₂.numV)
    (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true) :
    { r : HajosDAGBuilder × Nat //
      r.1.size = b.size + (G₁.numV + G₂.numV - 1) + 1 ∧
      r.1.HasGraph r.2 (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂) ∧
      (∀ j H, b.HasGraph j H → r.1.HasGraph j H) } :=
  let p := b.push (.hajosJoin i₁ i₂ h₁ h₂ u₁ v₁ u₂ v₂ he₁ he₂)
  ⟨p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1⟩

/-- Push `contract G u v huv hnon` given `b.HasGraph i G`. -/
def pushContract (b : HajosDAGBuilder) (i : Nat) {G : HajosGraph} (h : b.HasGraph i G)
    (u v : Fin G.numV) (huv : u ≠ v) (hnon : G.adj u v = false) :
    { r : HajosDAGBuilder × Nat //
      r.1.size = b.size + (G.numV - 1) + 1 ∧
      r.1.HasGraph r.2 (contract G u v huv hnon) ∧
      (∀ j H, b.HasGraph j H → r.1.HasGraph j H) } :=
  let p := b.push (.contract i h u v huv hnon)
  ⟨p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1⟩

/-- Compile any tree-like `HajosProof G` into a `HajosDAGBuilder` entry. -/
def compileTreeToBuilder (b : HajosDAGBuilder) :
    {G : HajosGraph} → HajosProof G →
      { r : HajosDAGBuilder × Nat //
        r.1.HasGraph r.2 G ∧ (∀ j H, b.HasGraph j H → r.1.HasGraph j H) }
  | _, .k4 =>
      let p := pushK4 b
      ⟨p.1, p.2.2.1, p.2.2.2⟩
  | _, .addVertex π =>
      let r1 := compileTreeToBuilder b π
      let p := pushAddVertex r1.1.1 r1.1.2 r1.2.1
      ⟨p.1, p.2.2.1, fun j H hj => p.2.2.2 j H (r1.2.2 j H hj)⟩
  | _, .addEdge u v huv π =>
      let r1 := compileTreeToBuilder b π
      let p := pushAddEdge r1.1.1 r1.1.2 r1.2.1 u v huv
      ⟨p.1, p.2.2.1, fun j H hj => p.2.2.2 j H (r1.2.2 j H hj)⟩
  | _, .hajosJoin u₁ v₁ u₂ v₂ he₁ he₂ p₁ p₂ =>
      let r1 := compileTreeToBuilder b p₁
      let r2 := compileTreeToBuilder r1.1.1 p₂
      let p := pushHajosJoin r2.1.1 r1.1.2 r2.1.2
        (r2.2.2 r1.1.2 _ r1.2.1) r2.2.1 u₁ v₁ u₂ v₂ he₁ he₂
      ⟨p.1, p.2.2.1, fun j H hj => p.2.2.2 j H (r2.2.2 j H (r1.2.2 j H hj))⟩
  | _, .contract u v huv hnon π =>
      let r1 := compileTreeToBuilder b π
      let p := pushContract r1.1.1 r1.1.2 r1.2.1 u v huv hnon
      ⟨p.1, p.2.2.1, fun j H hj => p.2.2.2 j H (r1.2.2 j H hj)⟩

/-- Extract the prefix of a `HajosDAGTrace` ending at line `i` as a `HajosDAGProof G`. -/
def HajosDAGTrace.takePrefix : {gs : List HajosGraph} → HajosDAGTrace gs →
    (i : Nat) → {G : HajosGraph} → gs[i]? = some G →
    { π : HajosDAGProof G // π.size ≤ graphListSize gs }
  | _, .nil, _, _, h => False.elim (by cases h)
  | _, @HajosDAGTrace.snoc prev H tr step, i, G, h =>
      if hlt : i < prev.length then
        let r := HajosDAGTrace.takePrefix tr i (by rwa [List.getElem?_append_left hlt] at h)
        ⟨r.1, by have hsz := r.2; rw [graphListSize_snoc]; omega⟩
      else
        have hEq : H = G := by
          have hge : prev.length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem?_append_right hge] at h
          cases hd : i - prev.length with
          | zero =>
              rw [hd] at h; simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact h
          | succ _ => rw [hd] at h; cases h
        have hne : prev ++ [H] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hlast : (prev ++ [H]).getLast hne = G := by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
          exact hEq
        ⟨⟨prev ++ [H], .snoc tr step, hne, hlast⟩, Nat.le_refl _⟩

/-- Extract a `HajosDAGProof G` from any `b : HajosDAGBuilder` with `b.HasGraph i G`. -/
def HajosDAGBuilder.extractProof (b : HajosDAGBuilder) (i : Nat) {G : HajosGraph}
    (h : b.HasGraph i G) :
    { π : HajosDAGProof G // π.size ≤ b.size } :=
  b.trace.takePrefix i h

/-- Convert any tree-like `HajosProof G` into a `HajosDAGProof G`. -/
def hajosTreeToDAG {G : HajosGraph} (π : HajosProof G) : HajosDAGProof G :=
  let r := compileTreeToBuilder HajosDAGBuilder.empty π
  (r.1.1.extractProof r.1.2 r.2.1).1

/-! ## Section 4: Derived Structural Combinators (`pushPermute`, `pushContractSuffixHom`, `pushJoinMerge`) -/

/-- Add `k` isolated vertices to `G`. -/
def addVertices (G : HajosGraph) : Nat → HajosGraph
  | 0 => G
  | k + 1 => addVertex (addVertices G k)

/-- `addVertices G k` has `G.numV + k` vertices. -/
@[simp] theorem addVertices_numV (G : HajosGraph) (k : Nat) :
    (addVertices G k).numV = G.numV + k := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [addVertices, addVertex]; rw [ih]; omega

/-- Adjacency in `addVertices G k`: agrees with `G` on `< G.numV`, and `false` outside. -/
theorem addVertices_adj (G : HajosGraph) (k : Nat) (u v : Fin (addVertices G k).numV) :
    (addVertices G k).adj u v =
      if hu : u.val < G.numV then
        if hv : v.val < G.numV then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
      else false := by
  induction k with
  | zero =>
      dsimp only [addVertices] at u v ⊢
      simp only [u.isLt, v.isLt, ↓reduceDIte]
  | succ k ih =>
      dsimp only [addVertices, addVertex] at u v ⊢
      by_cases hu : u.val < (addVertices G k).numV
      · by_cases hv : v.val < (addVertices G k).numV
        · rw [dite_pos_eq hu, dite_pos_eq hv, ih ⟨u.val, hu⟩ ⟨v.val, hv⟩]
        · rw [dite_pos_eq hu, dite_neg_eq hv]
          have hnv := addVertices_numV G k
          have hvG : ¬ v.val < G.numV := by omega
          by_cases huG : u.val < G.numV
          · rw [dite_pos_eq huG, dite_neg_eq hvG]
          · rw [dite_neg_eq huG]
      · rw [dite_neg_eq hu]
        have hnv := addVertices_numV G k
        have huG : ¬ u.val < G.numV := by omega
        rw [dite_neg_eq huG]

/-- Push `k` `addVertex` steps onto `b` starting from `G` at index `i`. -/
def pushAddVertices (b : HajosDAGBuilder) (i : Nat) {G : HajosGraph} (h : b.HasGraph i G) :
    (k : Nat) →
      { r : HajosDAGBuilder × Nat //
        r.1.size ≤ b.size + k * (G.numV + k + 1) ∧
        r.1.HasGraph r.2 (addVertices G k) ∧
        (∀ j H, b.HasGraph j H → r.1.HasGraph j H) }
  | 0 => ⟨(b, i), by simp, h, fun _ _ hx => hx⟩
  | k + 1 =>
      let r1 := pushAddVertices b i h k
      let p := pushAddVertex r1.1.1 r1.1.2 r1.2.2.1
      ⟨p.1,
       by
         have h1 := r1.2.1
         have h2 := p.2.1
         have hnv := addVertices_numV G k
         have hmul : k * (G.numV + k + 1) ≤ k * (G.numV + (k + 1) + 1) :=
           Nat.mul_le_mul_left k (by omega)
         have hexp : (k + 1) * (G.numV + (k + 1) + 1) =
             k * (G.numV + (k + 1) + 1) + (G.numV + (k + 1) + 1) := by
           rw [Nat.add_mul, Nat.one_mul]
         omega,
       p.2.2.1,
       fun j H hj => p.2.2.2 j H (r1.2.2.2 j H hj)⟩

private theorem fin_cast_inj {n m : Nat} (h : n = m) {a b : Fin n}
    (heq : Fin.cast h a = Fin.cast h b) : a = b :=
  Fin.ext (show a.val = b.val from congrArg (fun x : Fin m => x.val) heq)

/-- Helper adding a list of undirected edges sequentially while tracking unchanged `numV`. -/
def addEdgeListAux (G : HajosGraph) :
    List { p : Fin G.numV × Fin G.numV // p.1 ≠ p.2 } → { H : HajosGraph // H.numV = G.numV }
  | [] => ⟨G, rfl⟩
  | ⟨(u, v), huv⟩ :: rest =>
      let r := addEdgeListAux G rest
      ⟨addEdge r.1 (Fin.cast r.2.symm u) (Fin.cast r.2.symm v)
        (fun h => huv (fin_cast_inj r.2.symm h)), r.2⟩

/-- Add a list of undirected edges (given as `(u, v)` pairs with `u ≠ v`) sequentially to `G`. -/
def addEdgeList (G : HajosGraph)
    (es : List { p : Fin G.numV × Fin G.numV // p.1 ≠ p.2 }) : HajosGraph :=
  (addEdgeListAux G es).1

/-- `addEdgeList` preserves the vertex count `G.numV`. -/
theorem addEdgeList_numV (G : HajosGraph)
    (es : List { p : Fin G.numV × Fin G.numV // p.1 ≠ p.2 }) :
    (addEdgeList G es).numV = G.numV :=
  (addEdgeListAux G es).2

/-- Push a list of edge additions onto `b` starting from `G` at index `i`. -/
def pushAddEdgeList (b : HajosDAGBuilder) (i : Nat) {G : HajosGraph} (h : b.HasGraph i G) :
    (es : List { p : Fin G.numV × Fin G.numV // p.1 ≠ p.2 }) →
    { r : HajosDAGBuilder × Nat //
      r.1.size = b.size + es.length * (G.numV + 1) ∧
      r.1.HasGraph r.2 (addEdgeList G es) ∧
      (∀ j H, b.HasGraph j H → r.1.HasGraph j H) }
  | [] => ⟨(b, i), by simp, h, fun _ _ hx => hx⟩
  | ⟨(u, v), huv⟩ :: rest =>
      let ih := pushAddEdgeList b i h rest
      let p := pushAddEdge ih.1.1 ih.1.2 ih.2.2.1
        (Fin.cast (addEdgeList_numV G rest).symm u)
        (Fin.cast (addEdgeList_numV G rest).symm v)
        (fun heq => huv (fin_cast_inj (addEdgeList_numV G rest).symm heq))
      ⟨p.1,
        by
          have hsz1 := ih.2.1
          have hsz2 := p.2.1
          have hnv := addEdgeList_numV G rest
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega,
        p.2.2.1,
        fun j H hj => p.2.2.2 j H (ih.2.2.2 j H hj)⟩

/-- Adjacency in `addEdgeList G es` holds iff it holds in `G` or `{x, y}` occurs in `es`. -/
theorem addEdgeList_adj (G : HajosGraph)
    (es : List { p : Fin G.numV × Fin G.numV // p.1 ≠ p.2 })
    (x y : Fin G.numV) :
    (addEdgeList G es).adj
        (Fin.cast (addEdgeList_numV G es).symm x)
        (Fin.cast (addEdgeList_numV G es).symm y) = true ↔
      G.adj x y = true ∨
      ∃ e ∈ es, (x = e.1.1 ∧ y = e.1.2) ∨ (x = e.1.2 ∧ y = e.1.1) := by
  induction es with
  | nil =>
      simp [addEdgeList, addEdgeListAux]
  | cons e rest ih =>
      rcases e with ⟨⟨u, v⟩, huv⟩
      change ((addEdgeList G rest).adj
          (Fin.cast (addEdgeList_numV G rest).symm x)
          (Fin.cast (addEdgeList_numV G rest).symm y) ||
        decide (Fin.cast (addEdgeList_numV G rest).symm x = Fin.cast (addEdgeList_numV G rest).symm u ∧
          Fin.cast (addEdgeList_numV G rest).symm y = Fin.cast (addEdgeList_numV G rest).symm v) ||
        decide (Fin.cast (addEdgeList_numV G rest).symm x = Fin.cast (addEdgeList_numV G rest).symm v ∧
          Fin.cast (addEdgeList_numV G rest).symm y = Fin.cast (addEdgeList_numV G rest).symm u)) = true ↔ _
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      have hcast : ∀ (a b : Fin G.numV),
          (Fin.cast (addEdgeList_numV G rest).symm a =
            Fin.cast (addEdgeList_numV G rest).symm b) ↔ a = b := fun a b =>
        ⟨fun h => fin_cast_inj (addEdgeList_numV G rest).symm h, fun h => h ▸ rfl⟩
      rw [hcast, hcast, hcast, hcast, ih]
      constructor
      · rintro (((hG | ⟨e', he', hpair⟩) | h1) | h2)
        · exact Or.inl hG
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hpair⟩
        · exact Or.inr ⟨⟨(u, v), huv⟩, List.mem_cons_self, Or.inl h1⟩
        · exact Or.inr ⟨⟨(u, v), huv⟩, List.mem_cons_self, Or.inr h2⟩
      · rintro (hG | ⟨e', he', hpair⟩)
        · exact Or.inl (Or.inl (Or.inl hG))
        · rcases List.mem_cons.mp he' with rfl | hrest
          · rcases hpair with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
          · exact Or.inl (Or.inl (Or.inr ⟨e', hrest, hpair⟩))

/-- List of all edges of `H` missing from `G` (for `G.numV = H.numV`, ordered with `u.val < v.val`). -/
def missingEdgesTo (G H : HajosGraph) (hV : G.numV = H.numV) :
    List { p : Fin G.numV × Fin G.numV // p.1 ≠ p.2 } :=
  (List.finRange G.numV).flatMap fun u =>
    (List.finRange G.numV).filterMap fun v =>
      if hlt : u.val < v.val then
        if !G.adj u v && H.adj (Fin.cast hV u) (Fin.cast hV v) then
          some ⟨(u, v), fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)⟩
        else none
      else none

private theorem length_filterMap_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      dsimp only [List.filterMap_cons]
      cases f x with
      | none => simp only [List.length_cons]; omega
      | some y => simp only [List.length_cons]; omega

private theorem length_flatMap_le_mul {α β : Type} (f : α → List β) (xs : List α) (B : Nat)
    (hB : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hB x List.mem_cons_self
      have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
      omega

/-- The number of missing edges added by `missingEdgesTo` is at most `G.numV * G.numV`. -/
theorem missingEdgesTo_length_le (G H : HajosGraph) (hV : G.numV = H.numV) :
    (missingEdgesTo G H hV).length ≤ G.numV * G.numV := by
  dsimp only [missingEdgesTo]
  let f : Fin G.numV → Fin G.numV → Option { p : Fin G.numV × Fin G.numV // p.1 ≠ p.2 } :=
    fun u v =>
      if hlt : u.val < v.val then
        if !G.adj u v && H.adj (Fin.cast hV u) (Fin.cast hV v) then
          some ⟨(u, v), fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)⟩
        else none
      else none
  have h1 := length_flatMap_le_mul
    (fun u : Fin G.numV => (List.finRange G.numV).filterMap (f u))
    (List.finRange G.numV) G.numV
    (fun u _ => by
      have hle := length_filterMap_le (f u) (List.finRange G.numV)
      simpa only [List.length_finRange] using hle)
  simpa only [List.length_finRange] using h1

/-- Adding `missingEdgesTo G H hV` to a subgraph `G` of `H` yields `H` exactly. -/
theorem addEdgeList_missingEdgesTo_eq (G H : HajosGraph) (hV : G.numV = H.numV)
    (hsub : ∀ u v : Fin G.numV, G.adj u v = true → H.adj (Fin.cast hV u) (Fin.cast hV v) = true) :
    addEdgeList G (missingEdgesTo G H hV) = H := by
  have hnumV : (addEdgeList G (missingEdgesTo G H hV)).numV = H.numV :=
    (addEdgeList_numV G _).trans hV
  apply HajosGraph.ext_same hnumV
  intro a b
  let x : Fin G.numV := Fin.cast (addEdgeList_numV G _) a
  let y : Fin G.numV := Fin.cast (addEdgeList_numV G _) b
  have ha : a = Fin.cast (addEdgeList_numV G _).symm x := by
    apply Fin.ext; rfl
  have hb : b = Fin.cast (addEdgeList_numV G _).symm y := by
    apply Fin.ext; rfl
  have hcastx : Fin.cast hnumV a = Fin.cast hV x := Fin.ext rfl
  have hcasty : Fin.cast hnumV b = Fin.cast hV y := Fin.ext rfl
  rw [hcastx, hcasty]
  apply Bool.eq_iff_iff.mpr
  rw [ha, hb, addEdgeList_adj]
  constructor
  · rintro (hG | ⟨e, he, hpair⟩)
    · exact hsub x y hG
    · dsimp only [missingEdgesTo] at he
      rw [List.mem_flatMap] at he
      obtain ⟨u, _, hu⟩ := he
      rw [List.mem_filterMap] at hu
      obtain ⟨v, _, hv⟩ := hu
      split_ifs at hv with hlt hcond
      injection hv with heq
      rw [Bool.and_eq_true] at hcond
      rcases hpair with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
      · rw [hx1, hy2, ← heq]; exact hcond.2
      · rw [hx2, hy1, ← heq, H.symm]; exact hcond.2
  · intro hH
    cases hG : G.adj x y with
    | true => exact Or.inl rfl
    | false =>
        have hxy : x ≠ y := fun h => by
          rw [h, H.loopless] at hH; cases hH
        have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        right
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨⟨(x, y), hxy⟩, ?_, Or.inl ⟨rfl, rfl⟩⟩
          dsimp only [missingEdgesTo]
          rw [List.mem_flatMap]
          refine ⟨x, List.mem_finRange x, ?_⟩
          rw [List.mem_filterMap]
          refine ⟨y, List.mem_finRange y, ?_⟩
          rw [dite_pos_eq hlt, ite_pos_eq (by rw [hG, hH]; rfl)]
        · refine ⟨⟨(y, x), Ne.symm hxy⟩, ?_, Or.inr ⟨rfl, rfl⟩⟩
          dsimp only [missingEdgesTo]
          rw [List.mem_flatMap]
          refine ⟨y, List.mem_finRange y, ?_⟩
          rw [List.mem_filterMap]
          refine ⟨x, List.mem_finRange x, ?_⟩
          have hGyx : G.adj y x = false := by rw [G.symm]; exact hG
          have hHyx : H.adj (Fin.cast hV y) (Fin.cast hV x) = true := by rw [H.symm]; exact hH
          rw [dite_pos_eq hgt, ite_pos_eq (by rw [hGyx, hHyx]; rfl)]

/-- Derive any supergraph `H` of `G` (same `numV`) in `≤ G.numV^2` `addEdge` steps. -/
def pushAddEdges (b : HajosDAGBuilder) (i : Nat) {G H : HajosGraph} (h : b.HasGraph i G)
    (hV : G.numV = H.numV)
    (hsub : ∀ u v : Fin G.numV, G.adj u v = true → H.adj (Fin.cast hV u) (Fin.cast hV v) = true) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + G.numV * G.numV * (G.numV + 1) ∧
      r.1.HasGraph r.2 H ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } :=
  let es := missingEdgesTo G H hV
  let p := pushAddEdgeList b i h es
  ⟨p.1,
    by
      have hlen := missingEdgesTo_length_le G H hV
      have hsz := p.2.1
      dsimp only [es] at hsz
      have hmul := Nat.mul_le_mul_right (G.numV + 1) hlen
      omega,
    addEdgeList_missingEdgesTo_eq G H hV hsub ▸ p.2.2.1,
    p.2.2.2⟩

/-- Output bundle of `pushContractSuffix` avoiding nested `Prod`/`Subtype` unfolding. -/
structure ContractSuffixOut (b : HajosDAGBuilder) (n k : Nat) (G H : HajosGraph)
    (φ : Fin G.numV → Fin H.numV) where
  out : HajosDAGBuilder
  idx : Nat
  graph : HajosGraph
  size_le : out.size ≤ b.size + k * (n + k)
  hasGraph : out.HasGraph idx graph
  numV_eq : graph.numV = n
  adj_iff : ∀ u v : Fin graph.numV,
    graph.adj u v = true ↔
      ∃ x y : Fin G.numV, (φ x).val = u.val ∧ (φ y).val = v.val ∧ G.adj x y = true
  mono : ∀ j K, b.HasGraph j K → out.HasGraph j K

/-- Base case (`k = 0`) of `pushContractSuffix`. -/
private def pushContractSuffixBase (n : Nat) (H : HajosGraph) (_hHV : H.numV = n)
    (b : HajosDAGBuilder) (i : Nat) {G : HajosGraph}
    (h : b.HasGraph i G) (hV : G.numV = n + 0)
    (φ : Fin G.numV → Fin H.numV)
    (hId : ∀ (x : Fin G.numV), x.val < n → (φ x).val = x.val) :
    ContractSuffixOut b n 0 G H φ where
  out := b
  idx := i
  graph := G
  size_le := by simp
  hasGraph := h
  numV_eq := hV
  adj_iff := fun u v => by
    constructor
    · intro huv
      exact ⟨u, v, hId u (by omega), hId v (by omega), huv⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      have hxu : x = u := Fin.ext ((hId x (by omega)).symm.trans hx)
      have hyv : y = v := Fin.ext ((hId y (by omega)).symm.trans hy)
      subst hxu; subst hyv; exact hxy
  mono := fun _ _ hx => hx

/-- Single contraction step (`k + 1 → k`) of `pushContractSuffix`, separated from recursion. -/
private def pushContractSuffixStep (n k : Nat) (H : HajosGraph) (hHV : H.numV = n)
    (b : HajosDAGBuilder) (i : Nat) {G : HajosGraph}
    (h : b.HasGraph i G) (hV : G.numV = n + (k + 1))
    (φ : Fin G.numV → Fin H.numV)
    (hId : ∀ (x : Fin G.numV), x.val < n → (φ x).val = x.val)
    (hHom : IsHomomorphism G H φ)
    (recCall : ∀ (b' : HajosDAGBuilder) (i' : Nat) {G' : HajosGraph},
      b'.HasGraph i' G' → G'.numV = n + k →
      (φ' : Fin G'.numV → Fin H.numV) →
      (∀ (x : Fin G'.numV), x.val < n → (φ' x).val = x.val) →
      IsHomomorphism G' H φ' → ContractSuffixOut b' n k G' H φ') :
    ContractSuffixOut b n (k + 1) G H φ := by
  let v : Fin G.numV := ⟨n + k, by omega⟩
  let u : Fin G.numV := ⟨(φ v).val, by have := (φ v).isLt; omega⟩
  have huv : u ≠ v := fun heq => by
    have hv : u.val = v.val := congrArg Fin.val heq
    have hlt := (φ v).isLt
    dsimp only [u, v] at hv; omega
  have hphiu : φ u = φ v := Fin.ext (hId u (by have := (φ v).isLt; dsimp only [u]; omega))
  have hnon : G.adj u v = false := by
    cases hcur : G.adj u v with
    | false => rfl
    | true =>
        have hH := hHom u v hcur
        rw [hphiu, H.loopless] at hH
        cases hH
  let p := pushContract b i h u v huv hnon
  let G' := contract G u v huv hnon
  have hV' : G'.numV = n + k := by dsimp only [G', contract]; omega
  let φ' : Fin G'.numV → Fin H.numV := fun a => φ (uncontract G.numV v a)
  have hId' : ∀ (x : Fin G'.numV) (hx : x.val < n), (φ' x).val = x.val := fun x hx => by
    dsimp only [φ', uncontract]
    have hxv : x.val < v.val := by dsimp only [v]; omega
    rw [dite_pos_eq hxv]
    exact hId ⟨x.val, by omega⟩ hx
  have hφ_comp : ∀ x : Fin G.numV, φ' (contractMap G.numV u v huv x) = φ x := fun x => by
    by_cases hxv : x = v
    · rw [hxv, contractMap_v_eq_u]
      have h_eq : φ' (contractMap G.numV u v huv u) = φ u := by
        dsimp only [φ']
        rw [uncontract_contractMap_of_ne u v huv u huv]
      rw [h_eq]; exact hphiu
    · dsimp only [φ']
      rw [uncontract_contractMap_of_ne u v huv x hxv]
  have hHom' : IsHomomorphism G' H φ' := fun a b hab => by
    obtain ⟨x, y, rfl, rfl, hxy⟩ := (contract_adj_iff G u v huv hnon a b).mp hab
    rw [hφ_comp x, hφ_comp y]
    exact hHom x y hxy
  let r1 := recCall p.1.1 p.1.2 p.2.2.1 hV' φ' hId' hHom'
  refine
    { out := r1.out
      idx := r1.idx
      graph := r1.graph
      size_le := ?_
      hasGraph := r1.hasGraph
      numV_eq := r1.numV_eq
      adj_iff := ?_
      mono := fun j K hj => r1.mono j K (p.2.2.2 j K hj) }
  · have h1 := p.2.1
    have h2 := r1.size_le
    have hmul : k * (n + k) ≤ k * (n + (k + 1)) := Nat.mul_le_mul_left k (by omega)
    have hexp : (k + 1) * (n + (k + 1)) = k * (n + (k + 1)) + (n + (k + 1)) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro a b
    rw [r1.adj_iff a b]
    constructor
    · rintro ⟨a', b', ha', hb', hab'⟩
      obtain ⟨x, y, rfl, rfl, hxy⟩ := (contract_adj_iff G u v huv hnon a' b').mp hab'
      rw [hφ_comp x] at ha'
      rw [hφ_comp y] at hb'
      exact ⟨x, y, ha', hb', hxy⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      exact ⟨contractMap G.numV u v huv x, contractMap G.numV u v huv y,
        by rw [hφ_comp x]; exact hx,
        by rw [hφ_comp y]; exact hy,
        contract_hom G u v huv hnon x y hxy⟩

/-- Contract the last `k` vertices (`n .. n + k - 1`) of `G` (`G.numV = n + k`) onto `0 .. n - 1`
along a homomorphism `φ : Fin (n + k) → Fin n` that is the identity on `< n`. -/
def pushContractSuffix (n : Nat) (H : HajosGraph) (hHV : H.numV = n) :
    (k : Nat) → (b : HajosDAGBuilder) → (i : Nat) → {G : HajosGraph} →
    (h : b.HasGraph i G) → (hV : G.numV = n + k) →
    (φ : Fin G.numV → Fin H.numV) →
    (hId : ∀ (x : Fin G.numV), x.val < n → (φ x).val = x.val) →
    (hHom : IsHomomorphism G H φ) →
    ContractSuffixOut b n k G H φ
  | 0, b, i, _, h, hV, φ, hId, _ =>
      pushContractSuffixBase n H hHV b i h hV φ hId
  | k + 1, b, i, _, h, hV, φ, hId, hHom =>
      pushContractSuffixStep n k H hHV b i h hV φ hId hHom
        (fun b' i' _ h' hV' φ' hId' hHom' =>
          pushContractSuffix n H hHV k b' i' h' hV' φ' hId' hHom')

/-- Derive `H` from `G` via `pushContractSuffix` + `pushAddEdges` whenever `φ : G → H` is a
suffix homomorphism (identity on `< H.numV`). -/
def pushContractSuffixHom (b : HajosDAGBuilder) (i : Nat) {G H : HajosGraph}
    (h : b.HasGraph i G) (k : Nat) (hV : G.numV = H.numV + k)
    (φ : Fin G.numV → Fin H.numV)
    (hId : ∀ (x : Fin G.numV), x.val < H.numV → (φ x).val = x.val)
    (hHom : IsHomomorphism G H φ) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + k * (H.numV + k) + H.numV * H.numV * (H.numV + 1) ∧
      r.1.HasGraph r.2 H ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } :=
  let r1 := pushContractSuffix H.numV H rfl k b i h hV φ hId hHom
  have hsub : ∀ (u v : Fin r1.graph.numV), r1.graph.adj u v = true →
      H.adj (Fin.cast r1.numV_eq u) (Fin.cast r1.numV_eq v) = true := fun u v huv => by
    obtain ⟨x, y, hx, hy, hxy⟩ := (r1.adj_iff u v).mp huv
    have h1 : φ x = Fin.cast r1.numV_eq u := Fin.ext hx
    have h2 : φ y = Fin.cast r1.numV_eq v := Fin.ext hy
    rw [← h1, ← h2]
    exact hHom x y hxy
  let r2 := pushAddEdges r1.out r1.idx r1.hasGraph r1.numV_eq hsub
  ⟨r2.1,
    by
      have h1 := r1.size_le
      have h2 := r2.2.1
      have hmul : r1.graph.numV * r1.graph.numV * (r1.graph.numV + 1) =
          H.numV * H.numV * (H.numV + 1) := by rw [r1.numV_eq]
      omega,
    r2.2.2.1,
    fun j K hj => r2.2.2.2 j K (r1.mono j K hj)⟩

/-- Exact variant of `pushContractSuffixHom` when the image of `G`'s edges under `φ` covers all of
`H`'s edges: requires ZERO `addEdge` steps (strictly `k` contractions)! -/
def pushContractSuffixHomExact (b : HajosDAGBuilder) (i : Nat) {G H : HajosGraph}
    (h : b.HasGraph i G) (k : Nat) (hV : G.numV = H.numV + k)
    (φ : Fin G.numV → Fin H.numV)
    (hId : ∀ (x : Fin G.numV), x.val < H.numV → (φ x).val = x.val)
    (hHom : IsHomomorphism G H φ)
    (hSurj : ∀ u v : Fin H.numV, H.adj u v = true →
      ∃ x y : Fin G.numV, φ x = u ∧ φ y = v ∧ G.adj x y = true) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + k * (H.numV + k) ∧
      r.1.HasGraph r.2 H ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } :=
  let r1 := pushContractSuffix H.numV H rfl k b i h hV φ hId hHom
  have hEq : r1.graph = H := by
    apply HajosGraph.ext_same r1.numV_eq
    intro u v
    apply Bool.eq_iff_iff.mpr
    rw [r1.adj_iff u v]
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      have h1 : φ x = Fin.cast r1.numV_eq u := Fin.ext hx
      have h2 : φ y = Fin.cast r1.numV_eq v := Fin.ext hy
      rw [← h1, ← h2]
      exact hHom x y hxy
    · intro hH
      obtain ⟨x, y, hx, hy, hxy⟩ := hSurj (Fin.cast r1.numV_eq u) (Fin.cast r1.numV_eq v) hH
      exact ⟨x, y, congrArg Fin.val hx, congrArg Fin.val hy, hxy⟩
  ⟨(r1.out, r1.idx), r1.size_le, by have hg := r1.hasGraph; rw [hEq] at hg; exact hg, r1.mono⟩

/-- **Derived Join-and-Merge Combinator (`pushJoinMerge`):**
given two graphs `G₁, G₂` on the SAME vertex set `Fin n` with `G₁.adj y x = true`,
`G₂.adj y z = true`, and `x ≠ z`, join them at `y` and contract all `w ≠ y` to derive `H`
(which contains `E(G₁) \ {y, x}`, `E(G₂) \ {y, z}`, and `{x, z}`) in `O(n^2)` representation size. -/
def pushJoinMerge (b : HajosDAGBuilder) (i₁ i₂ : Nat) {G₁ G₂ H : HajosGraph}
    (h₁ : b.HasGraph i₁ G₁) (h₂ : b.HasGraph i₂ G₂)
    (hV₁ : G₁.numV = H.numV) (hV₂ : G₂.numV = H.numV)
    (y x z : Fin H.numV) (_hxz : x ≠ z)
    (he₁ : G₁.adj (Fin.cast hV₁.symm y) (Fin.cast hV₁.symm x) = true)
    (he₂ : G₂.adj (Fin.cast hV₂.symm y) (Fin.cast hV₂.symm z) = true)
    (hSub₁ : ∀ u v : Fin H.numV,
      G₁.adj (Fin.cast hV₁.symm u) (Fin.cast hV₁.symm v) = true →
      ¬ (u = y ∧ v = x) → ¬ (u = x ∧ v = y) → H.adj u v = true)
    (hSub₂ : ∀ u v : Fin H.numV,
      G₂.adj (Fin.cast hV₂.symm u) (Fin.cast hV₂.symm v) = true →
      ¬ (u = y ∧ v = z) → ¬ (u = z ∧ v = y) → H.adj u v = true)
    (hEdgeXZ : H.adj x z = true)
    (hCover : ∀ u v : Fin H.numV, H.adj u v = true →
      (G₁.adj (Fin.cast hV₁.symm u) (Fin.cast hV₁.symm v) = true ∧
        ¬ (u = y ∧ v = x) ∧ ¬ (u = x ∧ v = y)) ∨
      (G₂.adj (Fin.cast hV₂.symm u) (Fin.cast hV₂.symm v) = true ∧
        ¬ (u = y ∧ v = z) ∧ ¬ (u = z ∧ v = y)) ∨
      (u = x ∧ v = z) ∨ (u = z ∧ v = x)) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + (H.numV + 1) * (2 * H.numV) ∧
      r.1.HasGraph r.2 H ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } :=
  let y₁ := Fin.cast hV₁.symm y
  let x₁ := Fin.cast hV₁.symm x
  let y₂ := Fin.cast hV₂.symm y
  let z₂ := Fin.cast hV₂.symm z
  let pJ := pushHajosJoin b i₁ i₂ h₁ h₂ y₁ x₁ y₂ z₂ he₁ he₂
  let J := hajosJoin G₁ G₂ y₁ x₁ y₂ z₂ he₁ he₂
  have hPos : 1 ≤ H.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  have hVJ : J.numV = H.numV + (H.numV - 1) := by dsimp only [J, hajosJoin]; omega
  let φ : Fin J.numV → Fin H.numV := fun a =>
    if ha : a.val < G₁.numV then ⟨a.val, by omega⟩
    else Fin.cast hV₂ (joinOut2 G₁.numV G₂.numV y₂ a (Nat.le_of_not_lt ha))
  have hId : ∀ (a : Fin J.numV) (ha : a.val < H.numV), (φ a).val = a.val := fun a ha => by
    dsimp only [φ]; rw [dite_pos_eq (by omega)]
  have hHom : IsHomomorphism J H φ := fun a b hab => by
    dsimp only [J, hajosJoin] at hab
    by_cases ha : a.val < G₁.numV <;> by_cases hb : b.val < G₁.numV
    · rw [dite_pos_eq ha, dite_pos_eq hb] at hab
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hab
      dsimp only [φ]; rw [dite_pos_eq ha, dite_pos_eq hb]
      apply hSub₁ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab.1
      · intro ⟨h1, h2⟩
        exact hab.2.1 ⟨Fin.ext (show a.val = y₁.val from congrArg Fin.val h1),
                       Fin.ext (show b.val = x₁.val from congrArg Fin.val h2)⟩
      · intro ⟨h1, h2⟩
        exact hab.2.2 ⟨Fin.ext (show a.val = x₁.val from congrArg Fin.val h1),
                       Fin.ext (show b.val = y₁.val from congrArg Fin.val h2)⟩
    · rw [dite_pos_eq ha, dite_neg_eq hb] at hab
      dsimp only [φ]; rw [dite_pos_eq ha, dite_neg_eq hb]
      set b₂ := joinOut2 G₁.numV G₂.numV y₂ b (Nat.le_of_not_lt hb)
      rcases Bool.or_eq_true_iff.mp hab with hL | hR
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hL
        have haEq : (⟨a.val, by omega⟩ : Fin H.numV) = y :=
          Fin.ext (show a.val = y.val from congrArg Fin.val hL.1.1)
        rw [haEq]
        have hbNeY : Fin.cast hV₂ b₂ ≠ y := fun h =>
          joinOut2_ne G₁.numV G₂.numV y₂ b (Nat.le_of_not_lt hb)
            (Fin.ext (show b₂.val = y₂.val from congrArg (fun q : Fin H.numV => q.val) h))
        have hbNeZ : Fin.cast hV₂ b₂ ≠ z := fun h =>
          hL.2 (Fin.ext (show b₂.val = z₂.val from congrArg (fun q : Fin H.numV => q.val) h))
        exact hSub₂ y (Fin.cast hV₂ b₂) (by
          have hcast : Fin.cast hV₂.symm (Fin.cast hV₂ b₂) = b₂ := Fin.ext rfl
          rw [hcast]; exact hL.1.2)
          (fun ⟨_, h2⟩ => hbNeZ h2) (fun ⟨_, h2⟩ => hbNeY h2)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
        have haEq : (⟨a.val, by omega⟩ : Fin H.numV) = x :=
          Fin.ext (show a.val = x.val from congrArg Fin.val hR.1)
        have hbEq : Fin.cast hV₂ b₂ = z :=
          Fin.ext (show b₂.val = z.val from congrArg Fin.val hR.2)
        rw [haEq, hbEq]; exact hEdgeXZ
    · rw [dite_neg_eq ha, dite_pos_eq hb] at hab
      dsimp only [φ]; rw [dite_neg_eq ha, dite_pos_eq hb]
      set a₂ := joinOut2 G₁.numV G₂.numV y₂ a (Nat.le_of_not_lt ha)
      rcases Bool.or_eq_true_iff.mp hab with hL | hR
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hL
        have hbEq : (⟨b.val, by omega⟩ : Fin H.numV) = y :=
          Fin.ext (show b.val = y.val from congrArg Fin.val hL.1.1)
        rw [hbEq]
        have haNeY : Fin.cast hV₂ a₂ ≠ y := fun h =>
          joinOut2_ne G₁.numV G₂.numV y₂ a (Nat.le_of_not_lt ha)
            (Fin.ext (show a₂.val = y₂.val from congrArg (fun q : Fin H.numV => q.val) h))
        have haNeZ : Fin.cast hV₂ a₂ ≠ z := fun h =>
          hL.2 (Fin.ext (show a₂.val = z₂.val from congrArg (fun q : Fin H.numV => q.val) h))
        rw [H.symm]
        exact hSub₂ y (Fin.cast hV₂ a₂) (by
          have hcast : Fin.cast hV₂.symm (Fin.cast hV₂ a₂) = a₂ := Fin.ext rfl
          rw [hcast]; exact hL.1.2)
          (fun ⟨_, h2⟩ => haNeZ h2) (fun ⟨_, h2⟩ => haNeY h2)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
        have hbEq : (⟨b.val, by omega⟩ : Fin H.numV) = x :=
          Fin.ext (show b.val = x.val from congrArg Fin.val hR.1)
        have haEq : Fin.cast hV₂ a₂ = z :=
          Fin.ext (show a₂.val = z.val from congrArg Fin.val hR.2)
        rw [haEq, hbEq, H.symm]; exact hEdgeXZ
    · rw [dite_neg_eq ha, dite_neg_eq hb] at hab
      dsimp only [φ]; rw [dite_neg_eq ha, dite_neg_eq hb]
      set a₂ := joinOut2 G₁.numV G₂.numV y₂ a (Nat.le_of_not_lt ha)
      set b₂ := joinOut2 G₁.numV G₂.numV y₂ b (Nat.le_of_not_lt hb)
      have haNeY : Fin.cast hV₂ a₂ ≠ y := fun h =>
        joinOut2_ne G₁.numV G₂.numV y₂ a (Nat.le_of_not_lt ha)
          (Fin.ext (show a₂.val = y₂.val from congrArg (fun q : Fin H.numV => q.val) h))
      have hbNeY : Fin.cast hV₂ b₂ ≠ y := fun h =>
        joinOut2_ne G₁.numV G₂.numV y₂ b (Nat.le_of_not_lt hb)
          (Fin.ext (show b₂.val = y₂.val from congrArg (fun q : Fin H.numV => q.val) h))
      exact hSub₂ (Fin.cast hV₂ a₂) (Fin.cast hV₂ b₂) (by
        have h1 : Fin.cast hV₂.symm (Fin.cast hV₂ a₂) = a₂ := Fin.ext rfl
        have h2 : Fin.cast hV₂.symm (Fin.cast hV₂ b₂) = b₂ := Fin.ext rfl
        rw [h1, h2]; exact hab)
        (fun ⟨h1, _⟩ => haNeY h1) (fun ⟨_, h2⟩ => hbNeY h2)
  have h2pos : 0 < G₂.numV := by omega
  have hφ_in1 : ∀ u : Fin H.numV,
      φ (joinIn1 G₁.numV G₂.numV h2pos (Fin.cast hV₁.symm u)) = u := fun u => by
    dsimp only [φ, joinIn1]; rw [dite_pos_eq (by omega)]; exact Fin.ext rfl
  have hφ_in2 : ∀ u : Fin H.numV,
      φ (joinIn2 G₁.numV G₂.numV y₁ y₂ (Fin.cast hV₂.symm u)) = u := fun u => by
    by_cases huy : u = y
    · rw [huy]
      have heq : Fin.cast hV₂.symm y = y₂ := rfl
      dsimp only [φ, joinIn2]; rw [heq, dite_pos_eq rfl, dite_pos_eq y₁.isLt]
      exact Fin.ext rfl
    · have hne : Fin.cast hV₂.symm u ≠ y₂ := fun h =>
        huy (Fin.ext (show u.val = y.val from congrArg (fun q : Fin G₂.numV => q.val) h))
      obtain ⟨hge, hout⟩ := joinOut2_joinIn2 y₁ y₂ (Fin.cast hV₂.symm u) hne
      dsimp only [φ]; rw [dite_neg_eq (Nat.not_lt.mpr hge), hout]
      exact Fin.ext rfl
  have hSurj : ∀ u v : Fin H.numV, H.adj u v = true →
      ∃ a b : Fin J.numV, φ a = u ∧ φ b = v ∧ J.adj a b = true := fun u v huv => by
    rcases hCover u v huv with ⟨h1, hne1, hne2⟩ | ⟨h2, hne1, hne2⟩ | ⟨hux, hvz⟩ | ⟨huz, hvx⟩
    · refine ⟨joinIn1 G₁.numV G₂.numV h2pos (Fin.cast hV₁.symm u),
        joinIn1 G₁.numV G₂.numV h2pos (Fin.cast hV₁.symm v), hφ_in1 u, hφ_in1 v, ?_⟩
      exact hajosJoin_adj_in1 he₁ he₂ _ _ h1
        (fun ⟨ha, hb⟩ => hne1 ⟨Fin.ext (show u.val = y.val from congrArg (fun q : Fin G₁.numV => q.val) ha),
                               Fin.ext (show v.val = x.val from congrArg (fun q : Fin G₁.numV => q.val) hb)⟩)
        (fun ⟨ha, hb⟩ => hne2 ⟨Fin.ext (show u.val = x.val from congrArg (fun q : Fin G₁.numV => q.val) ha),
                               Fin.ext (show v.val = y.val from congrArg (fun q : Fin G₁.numV => q.val) hb)⟩)
    · refine ⟨joinIn2 G₁.numV G₂.numV y₁ y₂ (Fin.cast hV₂.symm u),
        joinIn2 G₁.numV G₂.numV y₁ y₂ (Fin.cast hV₂.symm v), hφ_in2 u, hφ_in2 v, ?_⟩
      exact hajosJoin_adj_in2 he₁ he₂ _ _ h2
        (fun ⟨ha, hb⟩ => hne1 ⟨Fin.ext (show u.val = y.val from congrArg (fun q : Fin G₂.numV => q.val) ha),
                               Fin.ext (show v.val = z.val from congrArg (fun q : Fin G₂.numV => q.val) hb)⟩)
        (fun ⟨ha, hb⟩ => hne2 ⟨Fin.ext (show u.val = z.val from congrArg (fun q : Fin G₂.numV => q.val) ha),
                               Fin.ext (show v.val = y.val from congrArg (fun q : Fin G₂.numV => q.val) hb)⟩)
    · rw [hux, hvz]
      exact ⟨joinIn1 G₁.numV G₂.numV h2pos x₁, joinIn2 G₁.numV G₂.numV y₁ y₂ z₂,
        hφ_in1 x, hφ_in2 z, hajosJoin_adj_cross he₁ he₂⟩
    · rw [huz, hvx]
      exact ⟨joinIn2 G₁.numV G₂.numV y₁ y₂ z₂, joinIn1 G₁.numV G₂.numV h2pos x₁,
        hφ_in2 z, hφ_in1 x, by
          have hs := J.symm (joinIn2 G₁.numV G₂.numV y₁ y₂ z₂) (joinIn1 G₁.numV G₂.numV h2pos x₁)
          rw [hs]; exact hajosJoin_adj_cross he₁ he₂⟩
  let rC := pushContractSuffixHomExact pJ.1.1 pJ.1.2 pJ.2.2.1 (H.numV - 1) hVJ φ hId hHom hSurj
  ⟨rC.1,
    by
      have h1 := pJ.2.1
      have h2 := rC.2.1
      have hmul : (H.numV - 1) * (H.numV + (H.numV - 1)) ≤ H.numV * (2 * H.numV) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hexp : (H.numV + 1) * (2 * H.numV) = H.numV * (2 * H.numV) + 2 * H.numV := by
        rw [Nat.add_mul, Nat.one_mul]
      omega,
    rC.2.2.1,
    fun j K hj => rC.2.2.2 j K (pJ.2.2.2 j K hj)⟩

/-- Graph obtained by relabeling vertices of `G` via bijection `(σ, σInv)`:
`a` and `b` are adjacent in `permuteGraph G σInv` iff `σInv a` and `σInv b` are adjacent in `G`. -/
def permuteGraph (G : HajosGraph) (σInv : Fin G.numV → Fin G.numV) : HajosGraph where
  numV := G.numV
  adj := fun a b => G.adj (σInv a) (σInv b)
  symm := fun a b => G.symm (σInv a) (σInv b)
  loopless := fun a => G.loopless (σInv a)

/-- Intermediate stage `m` (`0 ≤ m ≤ n`) of the `2n`-step permutation derivation:
vertices `0 .. m - 1` hold unmoved original vertices `0 .. m - 1`, while destination slot
`m + j` (`j < n`) holds original vertex `σInv j` if `σInv j ≥ m`, else is isolated. -/
private def permStage (G : HajosGraph) (σInv : Fin G.numV → Fin G.numV) (m : Nat)
    (_hm : m ≤ G.numV) : HajosGraph where
  numV := m + G.numV
  adj := fun a b =>
    if ha : a.val < m then
      if hb : b.val < m then G.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      else
        let sb := σInv ⟨b.val - m, by omega⟩
        if m ≤ sb.val then G.adj ⟨a.val, by omega⟩ sb else false
    else
      let sa := σInv ⟨a.val - m, by omega⟩
      if hb : b.val < m then
        if m ≤ sa.val then G.adj sa ⟨b.val, by omega⟩ else false
      else
        let sb := σInv ⟨b.val - m, by omega⟩
        if m ≤ sa.val ∧ m ≤ sb.val then G.adj sa sb else false
  symm := fun a b => by
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [ha, hb, ↓reduceDIte]; exact G.symm _ _
    · simp only [ha, hb, ↓reduceDIte]
      split_ifs with h1 <;> [exact G.symm _ _; rfl]
    · simp only [ha, hb, ↓reduceDIte]
      split_ifs with h1 <;> [exact G.symm _ _; rfl]
    · simp only [ha, hb, ↓reduceDIte]
      by_cases hsa : m ≤ (σInv ⟨a.val - m, by omega⟩).val <;>
      by_cases hsb : m ≤ (σInv ⟨b.val - m, by omega⟩).val
      · simp only [hsa, hsb, and_self, ↓reduceIte]; exact G.symm _ _
      · simp [hsa, hsb]
      · simp [hsa, hsb]
      · simp [hsa, hsb]
  loopless := fun a => by
    by_cases ha : a.val < m
    · simp only [ha, ↓reduceDIte]; exact G.loopless _
    · simp only [ha, ↓reduceDIte]
      split_ifs with h1
      · exact G.loopless _
      · rfl

private theorem permStage_top_eq (G : HajosGraph) (σInv : Fin G.numV → Fin G.numV) :
    addVertices G G.numV = permStage G σInv G.numV (Nat.le_refl _) := by
  apply HajosGraph.ext_same (by simp [permStage])
  intro u v
  have hnv := addVertices_numV G G.numV
  have huLt : u.val < G.numV + G.numV := by have := u.isLt; omega
  have hvLt : v.val < G.numV + G.numV := by have := v.isLt; omega
  rw [addVertices_adj]
  dsimp only [permStage, Fin.cast]
  by_cases hu : u.val < G.numV <;> by_cases hv : v.val < G.numV
  · simp only [hu, hv, ↓reduceDIte]
  · simp only [hu, hv, ↓reduceDIte]
    have hnot : ¬ G.numV ≤ (σInv ⟨v.val - G.numV, by omega⟩).val :=
      Nat.not_le.mpr (σInv ⟨v.val - G.numV, by omega⟩).isLt
    rw [ite_neg_eq hnot]
  · simp only [hu, hv, ↓reduceDIte]
    have hnot : ¬ G.numV ≤ (σInv ⟨u.val - G.numV, by omega⟩).val :=
      Nat.not_le.mpr (σInv ⟨u.val - G.numV, by omega⟩).isLt
    rw [ite_neg_eq hnot]
  · simp only [hu, hv, ↓reduceDIte]
    have hnot : ¬ (G.numV ≤ (σInv ⟨u.val - G.numV, by omega⟩).val ∧
        G.numV ≤ (σInv ⟨v.val - G.numV, by omega⟩).val) :=
      fun h => Nat.not_le.mpr (σInv ⟨u.val - G.numV, by omega⟩).isLt h.1
    rw [ite_neg_eq hnot]

private theorem permStage_zero_eq (G : HajosGraph) (σInv : Fin G.numV → Fin G.numV) :
    permStage G σInv 0 (Nat.zero_le _) = permuteGraph G σInv := by
  apply HajosGraph.ext_same (by simp [permStage, permuteGraph])
  intro u v
  dsimp only [permStage, permuteGraph]
  have hu : ¬ u.val < 0 := Nat.not_lt_zero _
  have hv : ¬ v.val < 0 := Nat.not_lt_zero _
  rw [dite_neg_eq hu, dite_neg_eq hv, ite_pos_eq ⟨Nat.zero_le _, Nat.zero_le _⟩]
  congr 1

/-- Map each vertex of `permStage G σInv m hm` to the underlying original vertex `Option (Fin G.numV)`
(`none` if an unpopulated destination slot). -/
private def permOrigin (G : HajosGraph) (σInv : Fin G.numV → Fin G.numV) (m : Nat)
    (hm : m ≤ G.numV) (a : Fin (m + G.numV)) : Option (Fin G.numV) :=
  if ha : a.val < m then some ⟨a.val, by omega⟩
  else
    let sa := σInv ⟨a.val - m, by omega⟩
    if m ≤ sa.val then some sa else none

private theorem permStage_adj_eq_true_iff (G : HajosGraph) (σInv : Fin G.numV → Fin G.numV)
    (m : Nat) (hm : m ≤ G.numV) (a b : Fin (m + G.numV)) :
    (permStage G σInv m hm).adj a b = true ↔
      ∃ x y : Fin G.numV, permOrigin G σInv m hm a = some x ∧
        permOrigin G σInv m hm b = some y ∧ G.adj x y = true := by
  dsimp only [permStage, permOrigin]
  by_cases ha : a.val < m <;> by_cases hb : b.val < m
  · simp only [ha, hb, ↓reduceDIte]
    constructor
    · intro h; exact ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, rfl, rfl, h⟩
    · rintro ⟨x, y, hx, hy, h⟩
      injection hx with hx'; injection hy with hy'; rw [hx', hy']; exact h
  · simp only [ha, hb, ↓reduceDIte]
    by_cases hsb : m ≤ (σInv ⟨b.val - m, by omega⟩).val
    · simp only [hsb, ↓reduceIte]
      constructor
      · intro h; exact ⟨⟨a.val, by omega⟩, _, rfl, rfl, h⟩
      · rintro ⟨x, y, hx, hy, h⟩
        injection hx with hx'; injection hy with hy'; rw [hx', hy']; exact h
    · simp only [hsb, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, hy, _⟩; cases hy
  · simp only [ha, hb, ↓reduceDIte]
    by_cases hsa : m ≤ (σInv ⟨a.val - m, by omega⟩).val
    · simp only [hsa, ↓reduceIte]
      constructor
      · intro h; exact ⟨_, ⟨b.val, by omega⟩, rfl, rfl, h⟩
      · rintro ⟨x, y, hx, hy, h⟩
        injection hx with hx'; injection hy with hy'; rw [hx', hy']; exact h
    · simp only [hsa, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, hx, _, _⟩; cases hx
  · simp only [ha, hb, ↓reduceDIte]
    by_cases hsa : m ≤ (σInv ⟨a.val - m, by omega⟩).val <;>
    by_cases hsb : m ≤ (σInv ⟨b.val - m, by omega⟩).val
    · simp only [hsa, hsb, and_self, ↓reduceIte]
      constructor
      · intro h; exact ⟨_, _, rfl, rfl, h⟩
      · rintro ⟨x, y, hx, hy, h⟩
        injection hx with hx'; injection hy with hy'; rw [hx', hy']; exact h
    · simp only [hsa, hsb, and_false, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, hy, _⟩; cases hy
    · simp only [hsa, hsb, false_and, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, hx, _, _⟩; cases hx
    · simp only [hsa, hsb, and_self, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, hx, _, _⟩; cases hx

private theorem permStage_step (G : HajosGraph) (σ σInv : Fin G.numV → Fin G.numV)
    (hLeft : ∀ x, σInv (σ x) = x) (hRight : ∀ y, σ (σInv y) = y) (m : Nat) (hm : m < G.numV) :
    let cur := permStage G σInv (m + 1) (by omega)
    let u : Fin cur.numV := ⟨(m + 1) + (σ ⟨m, hm⟩).val, by dsimp only [cur, permStage]; omega⟩
    let v : Fin cur.numV := ⟨m, by dsimp only [cur, permStage]; omega⟩
    ∃ (huv : u ≠ v) (hnon : cur.adj u v = false),
      contract cur u v huv hnon = permStage G σInv m (by omega) := by
  intro cur u v
  have huv : u ≠ v := fun h => by
    have hv := congrArg Fin.val h; dsimp only [u, v] at hv; omega
  have huVal : u.val = m + 1 + (σ ⟨m, hm⟩).val := rfl
  have hvVal : v.val = m := rfl
  have hsu : σInv ⟨u.val - (m + 1), by rw [huVal]; have := (σ ⟨m, hm⟩).isLt; omega⟩ = ⟨m, hm⟩ := by
    have heq : (⟨u.val - (m + 1), by rw [huVal]; have := (σ ⟨m, hm⟩).isLt; omega⟩ : Fin G.numV) =
        σ ⟨m, hm⟩ := by
      apply Fin.ext; dsimp only; rw [huVal]; omega
    rw [heq]; exact hLeft ⟨m, hm⟩
  have hOrigU : permOrigin G σInv (m + 1) (by omega) u = none := by
    dsimp only [permOrigin]
    have hu_not : ¬ u.val < m + 1 := by rw [huVal]; omega
    rw [dite_neg_eq hu_not, hsu, ite_neg_eq (by omega)]
  have hOrigV : permOrigin G σInv (m + 1) (by omega) v = some ⟨m, hm⟩ := by
    dsimp only [permOrigin]
    have hv_lt : v.val < m + 1 := by rw [hvVal]; omega
    rw [dite_pos_eq hv_lt]
  have hnon : cur.adj u v = false := by
    cases hc : cur.adj u v with
    | false => rfl
    | true =>
        obtain ⟨_, _, hxu, _, _⟩ := (permStage_adj_eq_true_iff G σInv (m + 1) (by omega) u v).mp hc
        rw [hOrigU] at hxu; cases hxu
  refine ⟨huv, hnon, ?_⟩
  have hNum : (contract cur u v huv hnon).numV = (permStage G σInv m (by omega)).numV := by
    dsimp only [contract, cur, permStage]; omega
  apply HajosGraph.ext_same hNum
  intro a b
  apply Bool.eq_iff_iff.mpr
  have hL_iff := contract_adj_iff cur u v huv hnon a b
  have hR_iff := permStage_adj_eq_true_iff G σInv m (by omega) (Fin.cast hNum a) (Fin.cast hNum b)
  refine Iff.trans hL_iff (Iff.trans ?_ hR_iff.symm)
  have hOrigMap : ∀ (w : Fin cur.numV) (x : Fin G.numV),
      permOrigin G σInv (m + 1) (by omega) w = some x →
      permOrigin G σInv m (by omega) (Fin.cast hNum (contractMap cur.numV u v huv w)) = some x := by
    intro w x hwx
    by_cases hwv : w = v
    · rw [hwv] at hwx ⊢
      rw [hOrigV] at hwx; injection hwx with hx; subst hx
      rw [contractMap_v_eq_u]
      have hmu : (contractMap cur.numV u v huv u).val = m + (σ ⟨m, hm⟩).val := by
        dsimp only [contractMap]
        rw [dite_neg_eq huv, dite_neg_eq (by dsimp only [u, v]; omega)]
        dsimp only [u]; omega
      dsimp only [permOrigin, Fin.cast]
      rw [dite_neg_eq (by rw [hmu]; omega)]
      have hidx : (⟨(contractMap cur.numV u v huv u).val - m, by rw [hmu]; omega⟩ : Fin G.numV) =
          σ ⟨m, hm⟩ := Fin.ext (by dsimp only; rw [hmu]; omega)
      rw [hidx, hLeft ⟨m, hm⟩, ite_pos_eq (Nat.le_refl m)]
    · have hwne : w.val ≠ m := fun h => hwv (Fin.ext h)
      have hwLt : w.val < m + 1 + G.numV := w.isLt
      have hmw : (contractMap cur.numV u v huv w).val =
          if w.val < m then w.val else w.val - 1 := by
        dsimp only [contractMap]
        rw [dite_neg_eq hwv]
        by_cases hlt : w.val < m
        · rw [dite_pos_eq (by dsimp only [v]; omega), ite_pos_eq hlt]
        · rw [dite_neg_eq (by dsimp only [v]; omega), ite_neg_eq hlt]
      dsimp only [permOrigin, Fin.cast] at hwx ⊢
      by_cases hlt : w.val < m
      · have hlt1 : w.val < m + 1 := by omega
        rw [dite_pos_eq hlt1] at hwx
        rw [dite_pos_eq (by rw [hmw, ite_pos_eq hlt]; exact hlt)]
        injection hwx with hx; subst hx
        congr 1; apply Fin.ext; dsimp only; rw [hmw, ite_pos_eq hlt]
      · have hnot1 : ¬ w.val < m + 1 := by omega
        rw [dite_neg_eq hnot1] at hwx
        rw [dite_neg_eq (by rw [hmw, ite_neg_eq hlt]; omega)]
        have hidx : (⟨(contractMap cur.numV u v huv w).val - m, by rw [hmw, ite_neg_eq hlt]; omega⟩ : Fin G.numV) =
            ⟨w.val - (m + 1), by omega⟩ := Fin.ext (by dsimp only; rw [hmw, ite_neg_eq hlt]; omega)
        rw [hidx]
        by_cases hge : m + 1 ≤ (σInv ⟨w.val - (m + 1), by omega⟩).val
        · rw [ite_pos_eq hge] at hwx
          rw [ite_pos_eq (by omega)]; exact hwx
        · rw [ite_neg_eq hge] at hwx; cases hwx
  have hOrigPre : ∀ (z : Fin (contract cur u v huv hnon).numV) (x : Fin G.numV),
      permOrigin G σInv m (by omega) (Fin.cast hNum z) = some x →
      ∃ w : Fin cur.numV, contractMap cur.numV u v huv w = z ∧
        permOrigin G σInv (m + 1) (by omega) w = some x := by
    intro z x hzx
    have hzLt : z.val < m + G.numV := by
      have := z.isLt; dsimp only [contract, cur, permStage] at this; omega
    dsimp only [permOrigin, Fin.cast] at hzx
    by_cases hz : z.val < m
    · rw [dite_pos_eq hz] at hzx; injection hzx with hx; subst hx
      let w : Fin cur.numV := ⟨z.val, by dsimp only [cur, permStage]; omega⟩
      refine ⟨w, ?_, ?_⟩
      · apply Fin.ext; dsimp only [contractMap, w]
        rw [dite_neg_eq (fun h => by have := congrArg Fin.val h; dsimp only [v] at this; omega),
            dite_pos_eq (by dsimp only [v]; omega)]
      · dsimp only [permOrigin, w]; rw [dite_pos_eq (by omega)]
    · rw [dite_neg_eq hz] at hzx
      set sz := σInv ⟨z.val - m, by omega⟩
      by_cases hge : m ≤ sz.val
      · rw [ite_pos_eq hge] at hzx; injection hzx with hx; subst hx
        by_cases hmeq : sz.val = m
        · have hsz_eq : sz = ⟨m, hm⟩ := Fin.ext hmeq
          refine ⟨v, ?_, by rw [hOrigV, ← hsz_eq]⟩
          rw [contractMap_v_eq_u]
          apply Fin.ext
          have hσ := congrArg σ hsz_eq
          rw [hRight] at hσ
          have hval : z.val - m = (σ ⟨m, hm⟩).val := congrArg Fin.val hσ
          dsimp only [contractMap]
          rw [dite_neg_eq huv, dite_neg_eq (by dsimp only [u, v]; omega)]
          dsimp only [u]; omega
        · let w : Fin cur.numV := ⟨z.val + 1, by dsimp only [cur, permStage]; omega⟩
          refine ⟨w, ?_, ?_⟩
          · apply Fin.ext; dsimp only [contractMap, w]
            rw [dite_neg_eq (fun h => by have := congrArg Fin.val h; dsimp only [v] at this; omega),
                dite_neg_eq (by dsimp only [v]; omega)]
            dsimp only; omega
          · dsimp only [permOrigin, w]
            rw [dite_neg_eq (by omega)]
            have hidx : (⟨z.val + 1 - (m + 1), by omega⟩ : Fin G.numV) = ⟨z.val - m, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx, ite_pos_eq (by omega)]
      · rw [ite_neg_eq hge] at hzx; cases hzx
  constructor
  · rintro ⟨w₁, w₂, rfl, rfl, hw⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := (permStage_adj_eq_true_iff G σInv (m + 1) (by omega) w₁ w₂).mp hw
    exact ⟨x, y, hOrigMap w₁ x hx, hOrigMap w₂ y hy, hxy⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    obtain ⟨w₁, hw₁, ho₁⟩ := hOrigPre a x hx
    obtain ⟨w₂, hw₂, ho₂⟩ := hOrigPre b y hy
    exact ⟨w₁, w₂, hw₁, hw₂,
      (permStage_adj_eq_true_iff G σInv (m + 1) (by omega) w₁ w₂).mpr ⟨x, y, ho₁, ho₂, hxy⟩⟩

private structure PermLoopOut (G : HajosGraph) (σInv : Fin G.numV → Fin G.numV)
    (b : HajosDAGBuilder) (m : Nat) where
  out : HajosDAGBuilder
  idx : Nat
  size_le : out.size ≤ b.size + m * (2 * G.numV + 1)
  hasGraph : out.HasGraph idx (permuteGraph G σInv)
  mono : ∀ j K, b.HasGraph j K → out.HasGraph j K

private def pushPermStep (G : HajosGraph) (σ σInv : Fin G.numV → Fin G.numV)
    (hLeft : ∀ x, σInv (σ x) = x) (hRight : ∀ y, σ (σInv y) = y)
    (m : Nat) (hm : m + 1 ≤ G.numV) (b : HajosDAGBuilder) (i : Nat)
    (h : b.HasGraph i (permStage G σInv (m + 1) hm))
    (recCall : (b' : HajosDAGBuilder) → (i' : Nat) →
      b'.HasGraph i' (permStage G σInv m (by omega)) → PermLoopOut G σInv b' m) :
    PermLoopOut G σInv b (m + 1) := by
  let cur := permStage G σInv (m + 1) hm
  let u : Fin cur.numV := ⟨(m + 1) + (σ ⟨m, by omega⟩).val, by dsimp only [cur, permStage]; omega⟩
  let v : Fin cur.numV := ⟨m, by dsimp only [cur, permStage]; omega⟩
  have hstep := permStage_step G σ σInv hLeft hRight m (by omega)
  have huv : u ≠ v := fun heq => by
    have hv := congrArg Fin.val heq; dsimp only [u, v] at hv; omega
  have hnon : cur.adj u v = false := by
    obtain ⟨_, hnon', _⟩ := hstep; exact hnon'
  have hEq : contract cur u v huv hnon = permStage G σInv m (by omega) := by
    obtain ⟨_, _, hEq'⟩ := hstep; exact hEq'
  let p := pushContract b i h u v huv hnon
  let r1 := recCall p.1.1 p.1.2 (p.2.2.1.cast hEq)
  refine
    { out := r1.out
      idx := r1.idx
      size_le := ?_
      hasGraph := r1.hasGraph
      mono := fun j K hj => r1.mono j K (p.2.2.2 j K hj) }
  have h1 : p.1.1.size = b.size + (m + 1 + G.numV - 1) + 1 := p.2.1
  have h2 := r1.size_le
  have hexp : (m + 1) * (2 * G.numV + 1) = m * (2 * G.numV + 1) + (2 * G.numV + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

private def pushPermLoop (G : HajosGraph) (σ σInv : Fin G.numV → Fin G.numV)
    (hLeft : ∀ x, σInv (σ x) = x) (hRight : ∀ y, σ (σInv y) = y) :
    (m : Nat) → (hm : m ≤ G.numV) → (b : HajosDAGBuilder) → (i : Nat) →
    b.HasGraph i (permStage G σInv m hm) → PermLoopOut G σInv b m
  | 0, _, b, i, h =>
      { out := b
        idx := i
        size_le := by simp
        hasGraph := h.cast (permStage_zero_eq G σInv)
        mono := fun _ _ hx => hx }
  | m + 1, hm, b, i, h =>
      pushPermStep G σ σInv hLeft hRight m hm b i h
        (fun b' i' h' => pushPermLoop G σ σInv hLeft hRight m (by omega) b' i' h')

/-- Derive `permuteGraph G σInv` from `G` in `2 * G.numV` primitive Hajós steps (`n` `addVertex`
+ `n` `contract`), requiring NO relabeling axiom. -/
def pushPermute (b : HajosDAGBuilder) (i : Nat) {G : HajosGraph} (h : b.HasGraph i G)
    (σ σInv : Fin G.numV → Fin G.numV)
    (hLeft : ∀ x, σInv (σ x) = x) (hRight : ∀ y, σ (σInv y) = y) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + 4 * G.numV * (G.numV + 1) ∧
      r.1.HasGraph r.2 (permuteGraph G σInv) ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } :=
  let r1 := pushAddVertices b i h G.numV
  let r2 := pushPermLoop G σ σInv hLeft hRight G.numV (Nat.le_refl _) r1.1.1 r1.1.2
    (r1.2.2.1.cast (permStage_top_eq G σInv))
  ⟨(r2.out, r2.idx),
    by
      have h1 := r1.2.1
      have h2 := r2.size_le
      have hbound : G.numV * (G.numV + G.numV + 1) + G.numV * (2 * G.numV + 1) ≤
          4 * G.numV * (G.numV + 1) := by
        have hsum : G.numV * (G.numV + G.numV + 1) + G.numV * (2 * G.numV + 1) =
            G.numV * (4 * G.numV + 2) := by
          rw [← Nat.mul_add]; congr 1; omega
        have h4 : 4 * G.numV * (G.numV + 1) = G.numV * (4 * G.numV + 4) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm 4, Nat.mul_add, Nat.mul_one]
        rw [hsum, h4]
        exact Nat.mul_le_mul_left G.numV (by omega)
      dsimp only
      omega,
    r2.hasGraph,
    fun j K hj => r2.mono j K (r1.2.2.2 j K hj)⟩

/-! ## Section 5: Hajós's 1961 Completeness Theorem (`hajos_dag_complete`, `hajos_complete`) -/

/-- Number of unordered non-edges `{u, v}` (`u < v`, `G.adj u v = false`) in `G`. -/
def missingEdgeCount (G : HajosGraph) : Nat :=
  ((List.finRange G.numV).flatMap fun u =>
    (List.finRange G.numV).filter fun v => decide (u.val < v.val) && !G.adj u v).length

private theorem filter_length_le_of_imp {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hrest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rw [List.filter_cons, List.filter_cons]
      cases hp : p x with
      | false =>
          cases hq : q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      | true =>
          have hq : q x = true := h x List.mem_cons_self hp
          rw [hq]; simp only [↓reduceIte, List.length_cons]; omega

private theorem filter_length_lt_of_imp_strict {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true)
    (w : α) (hw : w ∈ xs) (hp : p w = false) (hq : q w = true) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => cases hw
  | cons x rest ih =>
      have hrest_le := filter_length_le_of_imp p q rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rcases List.mem_cons.mp hw with rfl | hw_rest
      · rw [List.filter_cons, List.filter_cons, hp, hq]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · have hrest_lt := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hw_rest
        rw [List.filter_cons, List.filter_cons]
        cases hpx : p x with
        | false =>
            cases hqx : q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        | true =>
            have hqx : q x = true := h x List.mem_cons_self hpx
            rw [hqx]; simp only [↓reduceIte, List.length_cons]; omega

private theorem flatMap_length_le_of_le {α β : Type} (f g : α → List β) (xs : List α)
    (hle : ∀ x ∈ xs, (f x).length ≤ (g x).length) :
    (xs.flatMap f).length ≤ (xs.flatMap g).length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
      have hy := hle y List.mem_cons_self
      have hys := ih (fun z hz => hle z (List.mem_cons_of_mem _ hz))
      omega

private theorem flatMap_length_lt_of_le_strict {α β : Type} (f g : α → List β) (xs : List α)
    (hle : ∀ x ∈ xs, (f x).length ≤ (g x).length)
    (w : α) (hw : w ∈ xs) (hlt : (f w).length < (g w).length) :
    (xs.flatMap f).length < (xs.flatMap g).length := by
  induction xs with
  | nil => cases hw
  | cons x rest ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
      rcases List.mem_cons.mp hw with rfl | hw_rest
      · have hrest_le := flatMap_length_le_of_le f g rest
          (fun y hy => hle y (List.mem_cons_of_mem _ hy))
        omega
      · have hx := hle x List.mem_cons_self
        have hrest := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hw_rest
        omega

/-- Adding a missing edge strictly decreases `missingEdgeCount`. -/
theorem missingEdgeCount_addEdge_lt (G : HajosGraph) (u v : Fin G.numV) (huv : u ≠ v)
    (hnon : G.adj u v = false) :
    missingEdgeCount (addEdge G u v huv) < missingEdgeCount G := by
  dsimp only [missingEdgeCount, addEdge]
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  let w₁ : Fin G.numV := if u.val < v.val then u else v
  let w₂ : Fin G.numV := if u.val < v.val then v else u
  have hwlt : w₁.val < w₂.val := by
    dsimp only [w₁, w₂]; split_ifs <;> omega
  have hwnon : G.adj w₁ w₂ = false := by
    dsimp only [w₁, w₂]; split_ifs
    · exact hnon
    · rw [G.symm]; exact hnon
  have hwadd : (G.adj w₁ w₂ || decide (w₁ = u ∧ w₂ = v) || decide (w₁ = v ∧ w₂ = u)) = true := by
    dsimp only [w₁, w₂]; split_ifs <;> simp
  apply flatMap_length_lt_of_le_strict
  · intro x _
    apply filter_length_le_of_imp
    intro y _ hy
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hy ⊢
    exact ⟨hy.1, hy.2.1.1⟩
  · exact List.mem_finRange w₁
  · apply filter_length_lt_of_imp_strict
    · intro y _ hy
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hy ⊢
      exact ⟨hy.1, hy.2.1.1⟩
    · exact List.mem_finRange w₂
    · simp only [hwadd, Bool.not_true, Bool.and_false]
    · simp only [decide_eq_true hwlt, hwnon, Bool.not_false, Bool.and_true]

/-- Decidably search for a non-transitive triple `(x, y, z)` of non-adjacency:
`x ≠ y`, `y ≠ z`, `G.adj x y = false`, `G.adj y z = false`, `G.adj x z = true`. -/
def findNonTransTriple (G : HajosGraph) : Option (Fin G.numV × Fin G.numV × Fin G.numV) :=
  (List.finRange G.numV).findSome? fun y =>
    (List.finRange G.numV).findSome? fun x =>
      if x ≠ y && !G.adj x y then
        (List.finRange G.numV).findSome? fun z =>
          if z ≠ y && !G.adj y z && G.adj x z then some (x, y, z) else none
      else none

/-- Soundness of `findNonTransTriple` when it returns `some (x, y, z)`. -/
theorem findNonTransTriple_some {G : HajosGraph} {x y z : Fin G.numV}
    (h : findNonTransTriple G = some (x, y, z)) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj y x = false ∧ G.adj y z = false ∧ G.adj x z = true := by
  dsimp only [findNonTransTriple] at h
  obtain ⟨y', _, hy'⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨x', _, hx'⟩ := List.exists_of_findSome?_eq_some hy'
  split_ifs at hx' with hxy
  obtain ⟨z', _, hz'⟩ := List.exists_of_findSome?_eq_some hx'
  split_ifs at hz' with hzy
  injection hz' with heq
  injection heq with hx_eq hrest
  injection hrest with hy_eq hz_eq
  subst hx_eq; subst hy_eq; subst hz_eq
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hxy hzy
  have hxz_ne : x' ≠ z' := fun heq => by subst heq; rw [G.loopless] at hzy; cases hzy.2
  exact ⟨hxy.1, Ne.symm hzy.1.1, hxz_ne, by rw [G.symm]; exact hxy.2, hzy.1.2, hzy.2⟩

/-- Completeness of `findNonTransTriple`: `none` implies non-adjacency is transitive on `G`. -/
theorem findNonTransTriple_none {G : HajosGraph} (h : findNonTransTriple G = none)
    (x y z : Fin G.numV) (hxy : G.adj x y = false) (hyz : G.adj y z = false) :
    G.adj x z = false := by
  cases hxz : G.adj x z with
  | false => rfl
  | true =>
      exfalso
      have hne_xy : x ≠ y := fun heq => by subst heq; rw [hyz] at hxz; cases hxz
      have hne_zy : z ≠ y := fun heq => by subst heq; rw [hxy] at hxz; cases hxz
      dsimp only [findNonTransTriple] at h
      have h1 := List.findSome?_eq_none_iff.mp h y (List.mem_finRange y)
      have h2 := List.findSome?_eq_none_iff.mp h1 x (List.mem_finRange x)
      have hcond1 : (decide (x ≠ y) && !G.adj x y) = true := by
        simp [hne_xy, hxy]
      rw [ite_pos_eq hcond1] at h2
      have h3 := List.findSome?_eq_none_iff.mp h2 z (List.mem_finRange z)
      have hcond2 : (decide (z ≠ y) && !G.adj y z && G.adj x z) = true := by
        simp [hne_zy, hyz, hxz]
      rw [ite_pos_eq hcond2] at h3
      cases h3

/-- Greedily collect pairwise-adjacent equivalence-class representatives from a vertex list. -/
private def collectReps (G : HajosGraph) : List (Fin G.numV) → List (Fin G.numV)
  | [] => []
  | v :: vs =>
      let reps := collectReps G vs
      if reps.any (fun r => !G.adj r v) then reps else v :: reps

private theorem collectReps_spec (G : HajosGraph) (vs : List (Fin G.numV)) :
    (∀ v ∈ vs, ∃ r ∈ collectReps G vs, G.adj r v = false) ∧
    (∀ a ∈ collectReps G vs, ∀ b ∈ collectReps G vs, a ≠ b → G.adj a b = true) := by
  induction vs with
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons v rest ih =>
      dsimp only [collectReps]
      cases hany : (collectReps G rest).any (fun r => !G.adj r v) with
      | true =>
          rw [ite_pos_eq rfl]
          obtain ⟨r0, hr0, hnr0⟩ := List.any_eq_true.mp hany
          refine ⟨fun u hu => ?_, ih.2⟩
          rcases List.mem_cons.mp hu with rfl | hrest
          · exact ⟨r0, hr0, by cases h : G.adj r0 u <;> simp [h] at hnr0 ⊢⟩
          · exact ih.1 u hrest
      | false =>
          rw [ite_neg_eq (by simp)]
          have hall : ∀ r ∈ collectReps G rest, G.adj r v = true := fun r hr => by
            cases hrv : G.adj r v with
            | true => rfl
            | false =>
                have ht : (collectReps G rest).any (fun r => !G.adj r v) = true :=
                  List.any_eq_true.mpr ⟨r, hr, by rw [hrv]; rfl⟩
                rw [hany] at ht; cases ht
          refine ⟨fun u hu => ?_, fun a ha b hb hab => ?_⟩
          · rcases List.mem_cons.mp hu with huv | hrest
            · rw [huv]; exact ⟨v, List.mem_cons_self, G.loopless v⟩
            · obtain ⟨r, hr, hru⟩ := ih.1 u hrest
              exact ⟨r, List.mem_cons_of_mem v hr, hru⟩
          · rcases List.mem_cons.mp ha with ha' | ha' <;>
            rcases List.mem_cons.mp hb with hb' | hb'
            · exact False.elim (hab (ha'.trans hb'.symm))
            · rw [ha', G.symm]; exact hall b hb'
            · rw [hb']; exact hall a ha'
            · exact ih.2 a ha' b hb' hab

/-- Find the index of the first representative `r ∈ reps` non-adjacent to `v`. -/
private def findClassIdx (G : HajosGraph) (v : Fin G.numV) : List (Fin G.numV) → Nat
  | [] => 0
  | r :: rs => if !G.adj r v then 0 else 1 + findClassIdx G v rs

private theorem findClassIdx_spec (G : HajosGraph) (v : Fin G.numV) (reps : List (Fin G.numV))
    (hex : ∃ r ∈ reps, G.adj r v = false) :
    ∃ hlt : findClassIdx G v reps < reps.length, G.adj (reps[findClassIdx G v reps]'hlt) v = false := by
  induction reps with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons r rs ih =>
      dsimp only [findClassIdx]
      cases hrv : G.adj r v with
      | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨Nat.zero_lt_succ _, hrv⟩
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hex' : ∃ r' ∈ rs, G.adj r' v = false := by
            obtain ⟨r', hr', hr'v⟩ := hex
            rcases List.mem_cons.mp hr' with rfl | hrs
            · rw [hrv] at hr'v; cases hr'v
            · exact ⟨r', hrs, hr'v⟩
          obtain ⟨hlt, hspec⟩ := ih hex'
          refine ⟨by rw [List.length_cons]; omega, ?_⟩
          simpa only [Nat.add_comm 1, List.getElem_cons_succ] using hspec

/-- Elementary transposition on `Fin n` swapping `a` and `b` (its own inverse). -/
def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

/-- `swapFin a b` is an involution. -/
theorem swapFin_invol {n : Nat} (a b x : Fin n) : swapFin a b (swapFin a b x) = x := by
  dsimp only [swapFin]
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : x = b
    · subst hab; simp
    · simp [Ne.symm hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

/-- Construct a bijection `(σ, σInv)` on `Fin n` (`4 ≤ n`) mapping `0, 1, 2, 3` to four pairwise
distinct vertices `w₀, w₁, w₂, w₃`. -/
private def fourPointPerm {n : Nat} (hn : 4 ≤ n) (w₀ w₁ w₂ w₃ : Fin n)
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h03 : w₀ ≠ w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) :
    { p : (Fin n → Fin n) × (Fin n → Fin n) //
      (∀ x, p.2 (p.1 x) = x) ∧ (∀ y, p.1 (p.2 y) = y) ∧
      p.1 ⟨0, by omega⟩ = w₀ ∧ p.1 ⟨1, by omega⟩ = w₁ ∧
      p.1 ⟨2, by omega⟩ = w₂ ∧ p.1 ⟨3, by omega⟩ = w₃ } :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let s0 := swapFin i0 w₀
  let s1 := swapFin i1 (s0 w₁)
  let s2 := swapFin i2 (s1 (s0 w₂))
  let s3 := swapFin i3 (s2 (s1 (s0 w₃)))
  let σ : Fin n → Fin n := fun x => s0 (s1 (s2 (s3 x)))
  let σInv : Fin n → Fin n := fun y => s3 (s2 (s1 (s0 y)))
  have hs0 : ∀ x, s0 (s0 x) = x := swapFin_invol _ _
  have hs1 : ∀ x, s1 (s1 x) = x := swapFin_invol _ _
  have hs2 : ∀ x, s2 (s2 x) = x := swapFin_invol _ _
  have hs3 : ∀ x, s3 (s3 x) = x := swapFin_invol _ _
  have h10 : s0 w₁ ≠ i0 := fun h => by
    have h' := congrArg s0 h
    rw [hs0] at h'
    dsimp only [s0, swapFin] at h'
    rw [ite_pos_eq rfl] at h'
    exact h01 h'.symm
  have h20 : s0 w₂ ≠ i0 := fun h => by
    have h' := congrArg s0 h; rw [hs0] at h'
    dsimp only [s0, swapFin] at h'; rw [ite_pos_eq rfl] at h'; exact h02 h'.symm
  have h30 : s0 w₃ ≠ i0 := fun h => by
    have h' := congrArg s0 h; rw [hs0] at h'
    dsimp only [s0, swapFin] at h'; rw [ite_pos_eq rfl] at h'; exact h03 h'.symm
  have h21 : s1 (s0 w₂) ≠ i0 ∧ s1 (s0 w₂) ≠ i1 := by
    refine ⟨?_, ?_⟩
    · intro h
      have h' := congrArg s1 h; rw [hs1] at h'
      have hs1i0 : s1 i0 = i0 := by
        dsimp only [s1, swapFin]
        rw [ite_neg_eq (by intro heq; have := congrArg Fin.val heq; dsimp only [i0, i1] at this; omega),
            ite_neg_eq h10.symm]
      rw [hs1i0] at h'; exact h20 h'
    · intro h
      have h' := congrArg s1 h; rw [hs1] at h'
      dsimp only [s1, swapFin] at h'; rw [ite_pos_eq rfl] at h'
      have h'' := congrArg s0 h'; rw [hs0, hs0] at h''
      exact h12 h''.symm
  have h31 : s1 (s0 w₃) ≠ i0 ∧ s1 (s0 w₃) ≠ i1 := by
    refine ⟨?_, ?_⟩
    · intro h
      have h' := congrArg s1 h; rw [hs1] at h'
      have hs1i0 : s1 i0 = i0 := by
        dsimp only [s1, swapFin]
        rw [ite_neg_eq (by intro heq; have := congrArg Fin.val heq; dsimp only [i0, i1] at this; omega),
            ite_neg_eq h10.symm]
      rw [hs1i0] at h'; exact h30 h'
    · intro h
      have h' := congrArg s1 h; rw [hs1] at h'
      dsimp only [s1, swapFin] at h'; rw [ite_pos_eq rfl] at h'
      have h'' := congrArg s0 h'; rw [hs0, hs0] at h''
      exact h13 h''.symm
  have h32 : s2 (s1 (s0 w₃)) ≠ i0 ∧ s2 (s1 (s0 w₃)) ≠ i1 ∧ s2 (s1 (s0 w₃)) ≠ i2 := by
    have hs2i0 : s2 i0 = i0 := by
      dsimp only [s2, swapFin]
      rw [ite_neg_eq (by intro heq; have := congrArg Fin.val heq; dsimp only [i0, i2] at this; omega),
          ite_neg_eq h21.1.symm]
    have hs2i1 : s2 i1 = i1 := by
      dsimp only [s2, swapFin]
      rw [ite_neg_eq (by intro heq; have := congrArg Fin.val heq; dsimp only [i1, i2] at this; omega),
          ite_neg_eq h21.2.symm]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have h' := congrArg s2 h; rw [hs2, hs2i0] at h'; exact h31.1 h'
    · intro h; have h' := congrArg s2 h; rw [hs2, hs2i1] at h'; exact h31.2 h'
    · intro h
      have h' := congrArg s2 h; rw [hs2] at h'
      dsimp only [s2, swapFin] at h'; rw [ite_pos_eq rfl] at h'
      have h'' := congrArg s1 h'; rw [hs1, hs1] at h''
      have h''' := congrArg s0 h''; rw [hs0, hs0] at h'''
      exact h23 h'''.symm
  ⟨(σ, σInv),
    fun x => by dsimp only [σ, σInv]; rw [hs0, hs1, hs2, hs3],
    fun y => by dsimp only [σ, σInv]; rw [hs3, hs2, hs1, hs0],
    by
      dsimp only [σ]
      have ha : s3 i0 = i0 := by
        dsimp only [s3, swapFin]
        rw [ite_neg_eq (by intro h; have := congrArg Fin.val h; dsimp only [i0, i3] at this; omega),
            ite_neg_eq h32.1.symm]
      have hb : s2 i0 = i0 := by
        dsimp only [s2, swapFin]
        rw [ite_neg_eq (by intro h; have := congrArg Fin.val h; dsimp only [i0, i2] at this; omega),
            ite_neg_eq h21.1.symm]
      have hc : s1 i0 = i0 := by
        dsimp only [s1, swapFin]
        rw [ite_neg_eq (by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega),
            ite_neg_eq h10.symm]
      rw [ha, hb, hc]; dsimp only [s0, swapFin]; rw [ite_pos_eq rfl],
    by
      dsimp only [σ]
      have ha : s3 i1 = i1 := by
        dsimp only [s3, swapFin]
        rw [ite_neg_eq (by intro h; have := congrArg Fin.val h; dsimp only [i1, i3] at this; omega),
            ite_neg_eq h32.2.1.symm]
      have hb : s2 i1 = i1 := by
        dsimp only [s2, swapFin]
        rw [ite_neg_eq (by intro h; have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega),
            ite_neg_eq h21.2.symm]
      have hc : s1 i1 = s0 w₁ := by dsimp only [s1, swapFin]; rw [ite_pos_eq rfl]
      rw [ha, hb, hc, hs0],
    by
      dsimp only [σ]
      have ha : s3 i2 = i2 := by
        dsimp only [s3, swapFin]
        rw [ite_neg_eq (by intro h; have := congrArg Fin.val h; dsimp only [i2, i3] at this; omega),
            ite_neg_eq h32.2.2.symm]
      have hb : s2 i2 = s1 (s0 w₂) := by dsimp only [s2, swapFin]; rw [ite_pos_eq rfl]
      rw [ha, hb, hs1, hs0],
    by
      dsimp only [σ]
      have ha : s3 i3 = s2 (s1 (s0 w₃)) := by dsimp only [s3, swapFin]; rw [ite_pos_eq rfl]
      rw [ha, hs2, hs1, hs0]⟩

/-- Derive any graph `G` containing a `K₄` clique `(w₀, w₁, w₂, w₃)` in a `HajosDAGBuilder`
using `K₄` + `addVertex` + `permute` + `addEdge`. -/
def pushOfK4Clique (b : HajosDAGBuilder) (G : HajosGraph) (w₀ w₁ w₂ w₃ : Fin G.numV)
    (h01 : G.adj w₀ w₁ = true) (h02 : G.adj w₀ w₂ = true) (h03 : G.adj w₀ w₃ = true)
    (h12 : G.adj w₁ w₂ = true) (h13 : G.adj w₁ w₃ = true) (h23 : G.adj w₂ w₃ = true) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + 6 * (G.numV + 1) ^ 3 + 5 ∧
      r.1.HasGraph r.2 G ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } :=
  have n01 : w₀ ≠ w₁ := fun h => by subst h; rw [G.loopless] at h01; cases h01
  have n02 : w₀ ≠ w₂ := fun h => by subst h; rw [G.loopless] at h02; cases h02
  have n03 : w₀ ≠ w₃ := fun h => by subst h; rw [G.loopless] at h03; cases h03
  have n12 : w₁ ≠ w₂ := fun h => by subst h; rw [G.loopless] at h12; cases h12
  have n13 : w₁ ≠ w₃ := fun h => by subst h; rw [G.loopless] at h13; cases h13
  have n23 : w₂ ≠ w₃ := fun h => by subst h; rw [G.loopless] at h23; cases h23
  have h4 : 4 ≤ G.numV := four_le_numV_of_not_3colorable (not_3colorable_of_k4_clique
    (fun i => match i.val with | 0 => w₀ | 1 => w₁ | 2 => w₂ | _ => w₃)
    (fun i j hij => by
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hne : i ≠ j := fun h => hij (Fin.ext h)
      match i, j with
      | 0, 1 => exact h01
      | 0, 2 => exact h02
      | 0, 3 => exact h03
      | 1, 0 => rw [G.symm]; exact h01
      | 1, 2 => exact h12
      | 1, 3 => exact h13
      | 2, 0 => rw [G.symm]; exact h02
      | 2, 1 => rw [G.symm]; exact h12
      | 2, 3 => exact h23
      | 3, 0 => rw [G.symm]; exact h03
      | 3, 1 => rw [G.symm]; exact h13
      | 3, 2 => rw [G.symm]; exact h23
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hne rfl)))
  let p0 := pushK4 b
  let p1 := pushAddVertices p0.1.1 p0.1.2 p0.2.2.1 (G.numV - 4)
  let baseG := addVertices k4Graph (G.numV - 4)
  have hVbase : baseG.numV = G.numV := by
    dsimp only [baseG]; rw [addVertices_numV]; dsimp only [k4Graph]; omega
  let perm := fourPointPerm h4 w₀ w₁ w₂ w₃ n01 n02 n03 n12 n13 n23
  let σ : Fin baseG.numV → Fin baseG.numV := fun x =>
    Fin.cast hVbase.symm (perm.1.1 (Fin.cast hVbase x))
  let σInv : Fin baseG.numV → Fin baseG.numV := fun y =>
    Fin.cast hVbase.symm (perm.1.2 (Fin.cast hVbase y))
  have hL : ∀ x, σInv (σ x) = x := fun x => by
    apply Fin.ext; dsimp only [σ, σInv, Fin.cast]
    have h := perm.2.1 (Fin.cast hVbase x); exact congrArg Fin.val h
  have hR : ∀ y, σ (σInv y) = y := fun y => by
    apply Fin.ext; dsimp only [σ, σInv, Fin.cast]
    have h := perm.2.2.1 (Fin.cast hVbase y); exact congrArg Fin.val h
  let p2 := pushPermute p1.1.1 p1.1.2 p1.2.2.1 σ σInv hL hR
  have hsub : ∀ u v : Fin (permuteGraph baseG σInv).numV,
      (permuteGraph baseG σInv).adj u v = true →
      G.adj (Fin.cast hVbase u) (Fin.cast hVbase v) = true := fun u v huv => by
    let u' : Fin baseG.numV := u
    let v' : Fin baseG.numV := v
    have huv' : baseG.adj (σInv u') (σInv v') = true := huv
    dsimp only [baseG] at huv'
    rw [addVertices_adj] at huv'
    by_cases hu : (σInv u').val < k4Graph.numV
    · by_cases hv : (σInv v').val < k4Graph.numV
      · rw [dite_pos_eq hu, dite_pos_eq hv] at huv'
        dsimp only [k4Graph] at hu hv huv'
        have hne : (σInv u').val ≠ (σInv v').val := fun h =>
          (of_decide_eq_true (p := (⟨(σInv u').val, hu⟩ : Fin 4) ≠ ⟨(σInv v').val, hv⟩) huv')
            (Fin.ext h)
        have hU : Fin.cast hVbase u = perm.1.1 ⟨(σInv u').val, by omega⟩ := by
          have h1 := perm.2.2.1 (Fin.cast hVbase u)
          simpa only [σInv, u', Fin.cast] using h1.symm
        have hV' : Fin.cast hVbase v = perm.1.1 ⟨(σInv v').val, by omega⟩ := by
          have h1 := perm.2.2.1 (Fin.cast hVbase v)
          simpa only [σInv, v', Fin.cast] using h1.symm
        rw [hU, hV']
        have h0 := perm.2.2.2.1
        have h1 := perm.2.2.2.2.1
        have h2 := perm.2.2.2.2.2.1
        have h3 := perm.2.2.2.2.2.2
        have hpair : ∀ (a b : Nat) (ha : a < 4) (hb : b < 4), a ≠ b →
            G.adj (perm.1.1 ⟨a, by omega⟩) (perm.1.1 ⟨b, by omega⟩) = true := by
          intro a b ha hb hab
          match a, b with
          | 0, 1 => rw [h0, h1]; exact h01
          | 0, 2 => rw [h0, h2]; exact h02
          | 0, 3 => rw [h0, h3]; exact h03
          | 1, 0 => rw [h1, h0, G.symm]; exact h01
          | 1, 2 => rw [h1, h2]; exact h12
          | 1, 3 => rw [h1, h3]; exact h13
          | 2, 0 => rw [h2, h0, G.symm]; exact h02
          | 2, 1 => rw [h2, h1, G.symm]; exact h12
          | 2, 3 => rw [h2, h3]; exact h23
          | 3, 0 => rw [h3, h0, G.symm]; exact h03
          | 3, 1 => rw [h3, h1, G.symm]; exact h13
          | 3, 2 => rw [h3, h2, G.symm]; exact h23
          | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hab rfl)
          | _ + 4, _ => omega
          | _, _ + 4 => omega
        exact hpair (σInv u').val (σInv v').val hu hv hne
      · rw [dite_pos_eq hu, dite_neg_eq hv] at huv'; cases huv'
    · rw [dite_neg_eq hu] at huv'; cases huv'
  let p3 := pushAddEdges p2.1.1 p2.1.2 p2.2.2.1 hVbase hsub
  ⟨p3.1,
    by
      have s0 := p0.2.1
      have s1 := p1.2.1
      have hNV1 : (addVertices k4Graph (G.numV - 4)).numV = G.numV := hVbase
      have hNV2 : (permuteGraph (addVertices k4Graph (G.numV - 4)) σInv).numV = G.numV := hVbase
      have hm2 : 4 * (addVertices k4Graph (G.numV - 4)).numV *
          ((addVertices k4Graph (G.numV - 4)).numV + 1) = 4 * G.numV * (G.numV + 1) := by
        rw [hNV1]
      have hm3 : (permuteGraph (addVertices k4Graph (G.numV - 4)) σInv).numV *
          (permuteGraph (addVertices k4Graph (G.numV - 4)) σInv).numV *
          ((permuteGraph (addVertices k4Graph (G.numV - 4)) σInv).numV + 1) =
          G.numV * G.numV * (G.numV + 1) := by
        rw [hNV2]
      have s2 : p2.1.1.size ≤ p1.1.1.size + 4 * G.numV * (G.numV + 1) := by
        have h := p2.2.1; rw [← hm2]; exact h
      have s3 : p3.1.1.size ≤ p2.1.1.size + G.numV * G.numV * (G.numV + 1) := by
        have h := p3.2.1; rw [← hm3]; exact h
      dsimp only [k4Graph] at s1
      let N := G.numV + 1
      have h1_le : (G.numV - 4) * (4 + (G.numV - 4) + 1) ≤ N * N :=
        Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
      have h2_le : 4 * G.numV * (G.numV + 1) ≤ 4 * (N * N) := by
        have := Nat.mul_le_mul_left 4
          (Nat.mul_le_mul (by dsimp only [N]; omega : G.numV ≤ N) (Nat.le_refl N))
        simpa only [Nat.mul_assoc] using this
      have h3_le : G.numV * G.numV * (G.numV + 1) ≤ N * N * N :=
        Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega))
          (Nat.le_refl N)
      have hN1 : 1 ≤ N := by dsimp only [N]; omega
      have hNN : N * N ≤ N * N * N := by
        calc N * N = N * N * 1 := (Nat.mul_one _).symm
          _ ≤ N * N * N := Nat.mul_le_mul_left _ hN1
      have hcube : N ^ 3 = N * N * N := by rw [Nat.pow_succ, Nat.pow_two]
      dsimp only [N] at h1_le h2_le h3_le hNN hcube
      rw [hcube]
      omega,
    p3.2.2.1,
    fun j K hj => p3.2.2.2 j K (p2.2.2.2 j K (p1.2.2.2 j K (p0.2.2.2 j K hj)))⟩

/-- Strong-induction engine for Hajós's 1961 Completeness Theorem on `missingEdgeCount G`. -/
private def hajosCompleteAux :
    (k : Nat) → (G : HajosGraph) → missingEdgeCount G ≤ k → ¬ Is3Colorable G →
    (b : HajosDAGBuilder) →
    { r : HajosDAGBuilder × Nat //
      r.1.HasGraph r.2 G ∧ (∀ j K, b.HasGraph j K → r.1.HasGraph j K) }
  | k, G, hle, hnot, b =>
      match htr : findNonTransTriple G with
      | some (x, y, z) =>
          match k with
          | 0 =>
              False.elim (by
                have hspec := findNonTransTriple_some htr
                have hlt := missingEdgeCount_addEdge_lt G y x (Ne.symm hspec.1) hspec.2.2.2.1
                omega)
          | k' + 1 =>
              have hspec := findNonTransTriple_some htr
              have hyx : y ≠ x := Ne.symm hspec.1
              have hyz : y ≠ z := hspec.2.1
              have hxz : x ≠ z := hspec.2.2.1
              have hnyx : G.adj y x = false := hspec.2.2.2.1
              have hnyz : G.adj y z = false := hspec.2.2.2.2.1
              have haxz : G.adj x z = true := hspec.2.2.2.2.2
              let G₁ := addEdge G y x hyx
              let G₂ := addEdge G y z hyz
              have hm₁ : missingEdgeCount G₁ ≤ k' := by
                have hlt := missingEdgeCount_addEdge_lt G y x hyx hnyx
                dsimp only [G₁]; omega
              have hm₂ : missingEdgeCount G₂ ≤ k' := by
                have hlt := missingEdgeCount_addEdge_lt G y z hyz hnyz
                dsimp only [G₂]; omega
              let r₁ := hajosCompleteAux k' G₁ hm₁ (addEdge_sound y x hyx hnot) b
              let r₂ := hajosCompleteAux k' G₂ hm₂ (addEdge_sound y z hyz hnot) r₁.1.1
              have he₁ : G₁.adj y x = true := by dsimp only [G₁, addEdge]; simp
              have he₂ : G₂.adj y z = true := by dsimp only [G₂, addEdge]; simp
              have hSub₁ : ∀ u v : Fin G.numV, G₁.adj u v = true →
                  ¬ (u = y ∧ v = x) → ¬ (u = x ∧ v = y) → G.adj u v = true := fun u v huv h1 h2 => by
                dsimp only [G₁, addEdge] at huv
                simp only [Bool.or_eq_true, decide_eq_true_eq] at huv
                rcases huv with (hG | hc1) | hc2
                · exact hG
                · exact False.elim (h1 hc1)
                · exact False.elim (h2 hc2)
              have hSub₂ : ∀ u v : Fin G.numV, G₂.adj u v = true →
                  ¬ (u = y ∧ v = z) → ¬ (u = z ∧ v = y) → G.adj u v = true := fun u v huv h1 h2 => by
                dsimp only [G₂, addEdge] at huv
                simp only [Bool.or_eq_true, decide_eq_true_eq] at huv
                rcases huv with (hG | hc1) | hc2
                · exact hG
                · exact False.elim (h1 hc1)
                · exact False.elim (h2 hc2)
              have hCover : ∀ u v : Fin G.numV, G.adj u v = true →
                  (G₁.adj u v = true ∧ ¬ (u = y ∧ v = x) ∧ ¬ (u = x ∧ v = y)) ∨
                  (G₂.adj u v = true ∧ ¬ (u = y ∧ v = z) ∧ ¬ (u = z ∧ v = y)) ∨
                  (u = x ∧ v = z) ∨ (u = z ∧ v = x) := fun u v huv => by
                left
                refine ⟨by dsimp only [G₁, addEdge]; rw [huv]; rfl, ?_, ?_⟩
                · rintro ⟨rfl, rfl⟩; rw [hnyx] at huv; cases huv
                · rintro ⟨rfl, rfl⟩; rw [G.symm, hnyx] at huv; cases huv
              let rJ := pushJoinMerge (H := G) r₂.1.1 r₁.1.2 r₂.1.2
                (r₂.2.2 r₁.1.2 G₁ r₁.2.1) r₂.2.1 rfl rfl y x z hxz
                he₁ he₂ hSub₁ hSub₂ haxz hCover
              ⟨rJ.1, rJ.2.2.1, fun j K hj => rJ.2.2.2 j K (r₂.2.2 j K (r₁.2.2 j K hj))⟩
      | none =>
          have htrans := findNonTransTriple_none htr
          let reps := collectReps G (List.finRange G.numV)
          have hspec := collectReps_spec G (List.finRange G.numV)
          match hreps : reps with
          | w₀ :: w₁ :: w₂ :: w₃ :: restReps =>
              have hm0 : w₀ ∈ reps := by rw [hreps]; exact List.mem_cons_self
              have hm1 : w₁ ∈ reps := by rw [hreps]; exact List.mem_cons_of_mem _ List.mem_cons_self
              have hm2 : w₂ ∈ reps := by
                rw [hreps]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              have hm3 : w₃ ∈ reps := by
                rw [hreps]
                exact List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              have hnodup : ∀ (xs : List (Fin G.numV)), (collectReps G xs).Nodup := by
                intro xs
                induction xs with
                | nil => exact List.nodup_nil
                | cons u us ihu =>
                    dsimp only [collectReps]
                    split_ifs with hany
                    · exact ihu
                    · refine List.nodup_cons.mpr ⟨?_, ihu⟩
                      intro hmem
                      have ht : (collectReps G us).any (fun r => !G.adj r u) = true :=
                        List.any_eq_true.mpr ⟨u, hmem, by rw [G.loopless]; rfl⟩
                      exact hany ht
              have hnd : (w₀ :: w₁ :: w₂ :: w₃ :: restReps).Nodup := by
                rw [← hreps]; exact hnodup (List.finRange G.numV)
              have n01 : w₀ ≠ w₁ := fun h => by
                have hn := (List.nodup_cons.mp hnd).1; rw [h] at hn
                exact hn List.mem_cons_self
              have n02 : w₀ ≠ w₂ := fun h => by
                have hn := (List.nodup_cons.mp hnd).1; rw [h] at hn
                exact hn (List.mem_cons_of_mem _ List.mem_cons_self)
              have n03 : w₀ ≠ w₃ := fun h => by
                have hn := (List.nodup_cons.mp hnd).1; rw [h] at hn
                exact hn (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              have hnd1 := (List.nodup_cons.mp hnd).2
              have n12 : w₁ ≠ w₂ := fun h => by
                have hn := (List.nodup_cons.mp hnd1).1; rw [h] at hn
                exact hn List.mem_cons_self
              have n13 : w₁ ≠ w₃ := fun h => by
                have hn := (List.nodup_cons.mp hnd1).1; rw [h] at hn
                exact hn (List.mem_cons_of_mem _ List.mem_cons_self)
              have hnd2 := (List.nodup_cons.mp hnd1).2
              have n23 : w₂ ≠ w₃ := fun h => by
                have hn := (List.nodup_cons.mp hnd2).1; rw [h] at hn
                exact hn List.mem_cons_self
              let rK := pushOfK4Clique b G w₀ w₁ w₂ w₃
                (hspec.2 w₀ hm0 w₁ hm1 n01) (hspec.2 w₀ hm0 w₂ hm2 n02)
                (hspec.2 w₀ hm0 w₃ hm3 n03) (hspec.2 w₁ hm1 w₂ hm2 n12)
                (hspec.2 w₁ hm1 w₃ hm3 n13) (hspec.2 w₂ hm2 w₃ hm3 n23)
              ⟨rK.1, rK.2.2.1, rK.2.2.2⟩
          | [] | [_] | [_, _] | [_, _, _] =>
              False.elim (by
                have hlen : reps.length ≤ 3 := by rw [hreps]; simp
                apply hnot
                refine ⟨fun v =>
                  let idx := findClassIdx G v reps
                  have hlt : idx < reps.length :=
                    (findClassIdx_spec G v reps (hspec.1 v (List.mem_finRange v))).1
                  ⟨idx, by omega⟩, fun u v huv heq => ?_⟩
                have hidx : findClassIdx G u reps = findClassIdx G v reps := congrArg Fin.val heq
                have hu_spec := findClassIdx_spec G u reps (hspec.1 u (List.mem_finRange u))
                have hv_spec := findClassIdx_spec G v reps (hspec.1 v (List.mem_finRange v))
                set r := reps[findClassIdx G u reps]'hu_spec.1
                have hru : G.adj u r = false := by rw [G.symm]; exact hu_spec.2
                have hrv : G.adj r v = false := by
                  have hr_eq : reps[findClassIdx G v reps]'hv_spec.1 = r := by
                    simp only [r, hidx]
                  rw [← hr_eq]; exact hv_spec.2
                have hfalse := htrans u r v hru hrv
                rw [hfalse] at huv; cases huv)

/-- **Hajós's (1961) Completeness Theorem (DAG form, constructive `[propext, Quot.sound]`):**
every finite non-`3`-colorable graph has a valid `HajosDAGProof`. -/
def hajos_dag_complete (G : HajosGraph) (h : ¬ Is3Colorable G) : HajosDAGProof G :=
  let r := hajosCompleteAux (missingEdgeCount G) G (Nat.le_refl _) h HajosDAGBuilder.empty
  (r.1.1.extractProof r.1.2 r.2.1).1

/-- **Hajós's (1961) Completeness Theorem (tree form, constructive `[propext, Quot.sound]`):**
every finite non-`3`-colorable graph has a valid tree-like `HajosProof`. -/
def hajos_complete (G : HajosGraph) (h : ¬ Is3Colorable G) : HajosProof G :=
  hajosDAGToTree (hajos_dag_complete G h)

/-- Combined soundness and completeness of the Hajós calculus for non-`3`-colorability. -/
theorem hajos_sound_and_complete (G : HajosGraph) :
    Nonempty (HajosDAGProof G) ↔ ¬ Is3Colorable G :=
  ⟨fun ⟨π⟩ => hajosDAGProof_sound π, fun h => ⟨hajos_dag_complete G h⟩⟩

/-! ## Section 6: Polynomial-Size `3`-Coloring CNF Encoding (`threeColorCNF`) -/

/-- Boolean variable index `3 * v + c` asserting that vertex `v` receives color `c : Fin 3`. -/
def colorVar (n : Nat) (v : Fin n) (c : Fin 3) : Fin (3 * n) :=
  ⟨3 * v.val + c.val, by omega⟩

/-- At-least-one-color clause `[x_{v,0}, x_{v,1}, x_{v,2}]` for vertex `v`. -/
def atLeastOneClause (n : Nat) (v : Fin n) : Clause (3 * n) :=
  [⟨colorVar n v ⟨0, by omega⟩, true⟩,
   ⟨colorVar n v ⟨1, by omega⟩, true⟩,
   ⟨colorVar n v ⟨2, by omega⟩, true⟩]

/-- At-least-one-color clauses for all `n` vertices. -/
def atLeastOneClauses (n : Nat) : CNF (3 * n) :=
  (List.finRange n).map (atLeastOneClause n)

/-- The three at-most-one-color clauses `[¬x_{v,0}, ¬x_{v,1}]`, `[¬x_{v,0}, ¬x_{v,2}]`,
`[¬x_{v,1}, ¬x_{v,2}]` for vertex `v`. -/
def atMostOneVertexClauses (n : Nat) (v : Fin n) : CNF (3 * n) :=
  [ [⟨colorVar n v ⟨0, by omega⟩, false⟩, ⟨colorVar n v ⟨1, by omega⟩, false⟩]
  , [⟨colorVar n v ⟨0, by omega⟩, false⟩, ⟨colorVar n v ⟨2, by omega⟩, false⟩]
  , [⟨colorVar n v ⟨1, by omega⟩, false⟩, ⟨colorVar n v ⟨2, by omega⟩, false⟩]
  ]

/-- At-most-one-color clauses for all `n` vertices. -/
def atMostOneClauses (n : Nat) : CNF (3 * n) :=
  (List.finRange n).flatMap (atMostOneVertexClauses n)

/-- Edge-conflict clauses `[¬x_{u,c}, ¬x_{v,c}]` for all ordered edges `u < v` and `c : Fin 3`. -/
def edgeConflictClauses (G : HajosGraph) : CNF (3 * G.numV) :=
  (List.finRange G.numV).flatMap fun u =>
    (List.finRange G.numV).flatMap fun v =>
      if decide (u.val < v.val) && G.adj u v then
        (List.finRange 3).map fun c =>
          [⟨colorVar G.numV u c, false⟩, ⟨colorVar G.numV v c, false⟩]
      else []

/-- Standard polynomial-size CNF encoding `threeColorCNF G` of `3`-colorability over `3 * G.numV`
Boolean variables (at-least-one, at-most-one, and edge-conflict clauses). -/
def threeColorCNF (G : HajosGraph) : CNF (3 * G.numV) :=
  atLeastOneClauses G.numV ++ atMostOneClauses G.numV ++ edgeConflictClauses G

/-- Membership of each at-least-one clause in `threeColorCNF G`. -/
theorem mem_atLeastOne_threeColorCNF (G : HajosGraph) (v : Fin G.numV) :
    atLeastOneClause G.numV v ∈ threeColorCNF G := by
  dsimp only [threeColorCNF, atLeastOneClauses]
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))

/-- Membership of each at-most-one clause in `threeColorCNF G`. -/
theorem mem_atMostOne_threeColorCNF (G : HajosGraph) (v : Fin G.numV)
    (c₁ c₂ : Fin 3) (hlt : c₁.val < c₂.val) :
    [⟨colorVar G.numV v c₁, false⟩, ⟨colorVar G.numV v c₂, false⟩] ∈ threeColorCNF G := by
  dsimp only [threeColorCNF, atMostOneClauses]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨v, List.mem_finRange v, ?_⟩
  rcases c₁ with ⟨a, ha⟩; rcases c₂ with ⟨b, hb⟩
  dsimp only [atMostOneVertexClauses]
  match a, b with
  | 0, 1 => exact List.mem_cons_self
  | 0, 2 => exact List.mem_cons_of_mem _ List.mem_cons_self
  | 1, 2 => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => dsimp only at hlt; omega

/-- Membership of each edge-conflict clause `[¬x_{u,c}, ¬x_{v,c}]` (`u < v`) in `threeColorCNF G`. -/
theorem mem_edgeConflict_threeColorCNF (G : HajosGraph) (u v : Fin G.numV)
    (hlt : u.val < v.val) (hadj : G.adj u v = true) (c : Fin 3) :
    [⟨colorVar G.numV u c, false⟩, ⟨colorVar G.numV v c, false⟩] ∈ threeColorCNF G := by
  dsimp only [threeColorCNF, edgeConflictClauses]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨u, List.mem_finRange u, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨v, List.mem_finRange v, ?_⟩
  rw [ite_pos_eq (by simp [hlt, hadj])]
  exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩

/-- Encode a `3`-coloring `c : Fin G.numV → Fin 3` as a Boolean assignment over `3 * G.numV` vars. -/
def coloringToAssign {n : Nat} (c : Fin n → Fin 3) : Assignment (3 * n) :=
  fun x =>
    let v : Fin n := ⟨x.val / 3, by omega⟩
    let col : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by omega)⟩
    decide (c v = col)

private theorem coloringToAssign_colorVar {n : Nat} (c : Fin n → Fin 3) (v : Fin n) (col : Fin 3) :
    coloringToAssign c (colorVar n v col) = decide (c v = col) := by
  dsimp only [coloringToAssign, colorVar]
  have hdiv : (3 * v.val + col.val) / 3 = v.val := by omega
  have hmod : (3 * v.val + col.val) % 3 = col.val := by omega
  have hv : (⟨(3 * v.val + col.val) / 3, by omega⟩ : Fin n) = v := Fin.ext hdiv
  have hc : (⟨(3 * v.val + col.val) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = col := Fin.ext hmod
  rw [hv, hc]

/-- Extract a `3`-coloring from any assignment `α` by picking the smallest color `c` with
`α (colorVar n v c) = true`. -/
def assignToColoring {n : Nat} (α : Assignment (3 * n)) : Fin n → Fin 3 :=
  fun v =>
    if α (colorVar n v ⟨0, by omega⟩) then ⟨0, by omega⟩
    else if α (colorVar n v ⟨1, by omega⟩) then ⟨1, by omega⟩
    else ⟨2, by omega⟩

/-- Exact satisfiability equivalence: `threeColorCNF G` is satisfiable iff `G` is `3`-colorable. -/
theorem threeColorCNF_sat_iff_3colorable (G : HajosGraph) :
    (∃ α : Assignment (3 * G.numV), (threeColorCNF G).eval α = true) ↔ Is3Colorable G := by
  constructor
  · rintro ⟨α, hα⟩
    have hall := (CNF.eval_eq_true_iff _ α).mp hα
    have hatLeast : ∀ v : Fin G.numV, α (colorVar G.numV v (assignToColoring α v)) = true := by
      intro v
      have hc := hall (atLeastOneClause G.numV v) (mem_atLeastOne_threeColorCNF G v)
      dsimp only [atLeastOneClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil] at hc
      dsimp only [assignToColoring]
      cases h0 : α (colorVar G.numV v ⟨0, by omega⟩) with
      | true => simp only [↓reduceIte, h0]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1 : α (colorVar G.numV v ⟨1, by omega⟩) with
          | true => simp only [↓reduceIte, h1]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h2 : α (colorVar G.numV v ⟨2, by omega⟩) with
              | true => rfl
              | false => rw [h0, h1, h2] at hc; cases hc
    refine ⟨assignToColoring α, fun u v huv heq => ?_⟩
    have hne : u.val ≠ v.val := fun h => by
      have : u = v := Fin.ext h; subst this; rw [G.loopless] at huv; cases huv
    set col := assignToColoring α u
    have hu_t : α (colorVar G.numV u col) = true := hatLeast u
    have hv_t : α (colorVar G.numV v col) = true := by rw [heq]; exact hatLeast v
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hc := hall _ (mem_edgeConflict_threeColorCNF G u v hlt huv col)
      dsimp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil] at hc
      rw [hu_t, hv_t] at hc; cases hc
    · have hc := hall _ (mem_edgeConflict_threeColorCNF G v u hgt (by rw [G.symm]; exact huv) col)
      dsimp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil] at hc
      rw [hu_t, hv_t] at hc; cases hc
  · rintro ⟨c, hc⟩
    refine ⟨coloringToAssign c, (CNF.eval_eq_true_iff _ _).mpr fun cl hcl => ?_⟩
    dsimp only [threeColorCNF] at hcl
    rcases List.mem_append.mp hcl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
        dsimp only [atLeastOneClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil]
        rw [coloringToAssign_colorVar, coloringToAssign_colorVar, coloringToAssign_colorVar]
        rcases c v with ⟨cv, hcv⟩
        match cv with
        | 0 | 1 | 2 => rfl
      · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2
        dsimp only [atMostOneVertexClauses] at hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · dsimp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil]
          rw [coloringToAssign_colorVar, coloringToAssign_colorVar]
          rcases c v with ⟨cv, hcv⟩; match cv with | 0 | 1 | 2 => rfl
        · rcases List.mem_cons.mp hv' with rfl | hv''
          · dsimp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil]
            rw [coloringToAssign_colorVar, coloringToAssign_colorVar]
            rcases c v with ⟨cv, hcv⟩; match cv with | 0 | 1 | 2 => rfl
          · rcases List.mem_singleton.mp hv'' with rfl
            dsimp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil]
            rw [coloringToAssign_colorVar, coloringToAssign_colorVar]
            rcases c v with ⟨cv, hcv⟩; match cv with | 0 | 1 | 2 => rfl
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h3
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hu
      split_ifs at hv with hcond
      · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hv
        have huv : G.adj u v = true := (Bool.and_eq_true _ _).mp hcond |>.2
        have hne : c u ≠ c v := hc u v huv
        dsimp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil]
        rw [coloringToAssign_colorVar, coloringToAssign_colorVar]
        by_cases hu_col : c u = col
        · have hv_col : c v ≠ col := fun h => hne (hu_col.trans h.symm)
          rw [decide_eq_false hv_col]; simp
        · rw [decide_eq_false hu_col]; simp
      · cases hv

/-- Exact unsatisfiability equivalence: `threeColorCNF G` is unsatisfiable iff `G` is not
`3`-colorable. -/
theorem threeColorCNF_unsat_iff_not_3colorable (G : HajosGraph) :
    (threeColorCNF G).Unsatisfiable ↔ ¬ Is3Colorable G := by
  constructor
  · intro hunsat hcol
    obtain ⟨α, hα⟩ := (threeColorCNF_sat_iff_3colorable G).mpr hcol
    have hf := hunsat α
    rw [hα] at hf; cases hf
  · intro hnot α
    cases hα : (threeColorCNF G).eval α with
    | false => rfl
    | true => exact False.elim (hnot ((threeColorCNF_sat_iff_3colorable G).mp ⟨α, hα⟩))

/-- Quadratic size bound on `threeColorCNF G`: `cnfSize (threeColorCNF G) ≤ 9 * n^2 + 13 * n`. -/
theorem threeColorCNF_size_bound (G : HajosGraph) :
    cnfSize (threeColorCNF G) ≤ 9 * (G.numV * G.numV) + 13 * G.numV := by
  dsimp only [threeColorCNF]
  rw [cnfSize_append, cnfSize_append]
  have h1 : cnfSize (atLeastOneClauses G.numV) ≤ 4 * G.numV := by
    have hle := cnfSize_le 4 (atLeastOneClauses G.numV) (fun c hc => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; simp [atLeastOneClause])
    have hlen : (atLeastOneClauses G.numV).length = G.numV := by
      dsimp only [atLeastOneClauses]; rw [List.length_map, List.length_finRange]
    rw [hlen] at hle
    omega
  have h2 : cnfSize (atMostOneClauses G.numV) ≤ 9 * G.numV := by
    have hle := cnfSize_le 3 (atMostOneClauses G.numV) (fun c hc => by
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hc
      dsimp only [atMostOneVertexClauses] at hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp
      · rcases List.mem_cons.mp hv' with rfl | hv''
        · simp
        · rcases List.mem_singleton.mp hv'' with rfl; simp)
    have hlen : (atMostOneClauses G.numV).length ≤ G.numV * 3 := by
      dsimp only [atMostOneClauses]
      have hm := length_flatMap_le_mul (atMostOneVertexClauses G.numV) (List.finRange G.numV) 3
        (fun _ _ => by simp [atMostOneVertexClauses])
      simpa only [List.length_finRange] using hm
    have hmul := Nat.mul_le_mul_right 3 hlen
    omega
  have h3 : cnfSize (edgeConflictClauses G) ≤ 9 * (G.numV * G.numV) := by
    have hle := cnfSize_le 3 (edgeConflictClauses G) (fun c hc => by
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hc
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hu
      split_ifs at hv with hcond
      · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hv; simp
      · cases hv)
    have hlen : (edgeConflictClauses G).length ≤ G.numV * (G.numV * 3) := by
      dsimp only [edgeConflictClauses]
      let inner : Fin G.numV → Fin G.numV → CNF (3 * G.numV) := fun u v =>
        if decide (u.val < v.val) && G.adj u v then
          (List.finRange 3).map fun c =>
            [⟨colorVar G.numV u c, false⟩, ⟨colorVar G.numV v c, false⟩]
        else []
      have hm := length_flatMap_le_mul (fun u => (List.finRange G.numV).flatMap (inner u))
        (List.finRange G.numV) (G.numV * 3) (fun u _ => by
          have hm2 := length_flatMap_le_mul (inner u) (List.finRange G.numV) 3 (fun v _ => by
            dsimp only [inner]; split_ifs <;> simp)
          simpa only [List.length_finRange] using hm2)
      simpa only [List.length_finRange] using hm
    have hmul : (edgeConflictClauses G).length * 3 ≤ (G.numV * (G.numV * 3)) * 3 :=
      Nat.mul_le_mul_right 3 hlen
    have hrhs : (G.numV * (G.numV * 3)) * 3 = 9 * (G.numV * G.numV) := by
      calc (G.numV * (G.numV * 3)) * 3
          = (G.numV * G.numV) * (3 * 3) := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
        _ = 9 * (G.numV * G.numV) := Nat.mul_comm _ _
    omega
  omega

end PNP.HajosCalculus

