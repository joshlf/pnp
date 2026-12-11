/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19KruskalAndCliqueContractionCore

/-!
# AKK '19 Module 2E: Complete-Graph Hypergraph `K_v` & Nešetřil–Poljak Clique Networks (`arXiv Lemma 5.11`)

This module formalizes Section 5.7 (`arXiv Lemma 5.11`) and the `K_4` three-way separation from:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Verified Results (Zero Black-Boxes, Zero `Spec`s)

1. `completeGraphHypergraph v`: 2-uniform `FiniteHypergraph` representing the complete graph `K_v`,
   with exact edge-existence (`completeGraphHypergraph_exists_edge`), arity-2
   (`completeGraphHypergraph_incVerts_length`), and non-isolation lemmas.
2. `clique_kroneckerPow_cost_le` (**Parametric `arXiv Lemma 5.11`**): for every `[CommRing R]`,
   every rank-`d` `q × q` matrix-multiplication decomposition `B` (`2 ≤ q`, `q^2 ≤ d`), every
   `s ≥ 1`, `u ≥ 0` (`v = 3 * s + u`), and every `k ≥ 1`,
   `((homCountMap R (completeGraphHypergraph (3 * s + u)) q _).kroneckerPow k).mapCost ≤ d * (d^s * q^u)^k`
   (matching `O(n^{(ω₀) ⌊v/3⌋ + (v mod 3)})`, strictly beating generic branchwidth `d^{⌈2v/3⌉/2}`
   whenever `v ≡ 2 (mod 3)`).
3. `k4_three_way_separation`: concrete Strassen `(2, 7)` realization on `K_4` giving
   `mapCost ≤ 7 * 14^k` with `8 < 14 < 16` (`2^3 < 7 * 2 < 2^4`) and `14^2 = 196 < 343 = 7^3`,
   plus the `K_5` (`28 < 49`) strict improvement over generic branchwidth contraction.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19CliqueNetworksCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.HK71BilinearTensorRankCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.AKK19ParametricMatMulYatesRyserCore
open PNP.AKK19ComposableTensorNetworkCore
open PNP.AKK19BranchwidthEvalHelpersCore
open PNP.AKK19BranchwidthHomomorphismContractionCore
open PNP.AKK19KruskalAndCliqueNetworksCore
open PNP.AKK19KruskalAndCliqueContractionCore

/-! ## Section 1: Complete-Graph Hypergraph `K_v` -/

/-- Ordered list of all unordered pairs `(i, j)` with `i < j` in `Fin v`, representing the edges
of the complete graph `K_v`. -/
def cliquePairs (v : Nat) : List (Fin v × Fin v) :=
  (List.finRange v).flatMap fun i =>
    ((List.finRange v).filter fun j => decide (i.1 < j.1)).map fun j => (i, j)

/-- Exact membership characterization of `cliquePairs v`: `(i, j) ∈ cliquePairs v ↔ i.1 < j.1`. -/
theorem mem_cliquePairs_iff {v : Nat} {i j : Fin v} :
    (i, j) ∈ cliquePairs v ↔ i.1 < j.1 := by
  unfold cliquePairs
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hab, hEq⟩
    cases hEq; exact hab
  · intro hij; exact ⟨i, j, hij, rfl⟩

/-- `cliquePairs v` has no duplicate edges. -/
theorem cliquePairs_nodup (v : Nat) : (cliquePairs v).Nodup := by
  unfold cliquePairs
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro i _
    exact ((List.nodup_finRange v).filter _).map fun a b h => (Prod.mk.inj h).2
  · refine (List.nodup_finRange v).imp_of_mem fun {i j} _ _ hij p hp1 hp2 => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hp2
    exact hij (Prod.mk.inj hEq).1.symm

/-- Every complete-graph edge `(i, j) ∈ cliquePairs v` has `i.1 < j.1`. -/
theorem cliquePairs_get_lt {v : Nat} (e : Fin (cliquePairs v).length) :
    ((cliquePairs v).get e).1.1 < ((cliquePairs v).get e).2.1 :=
  mem_cliquePairs_iff.mp (List.get_mem (cliquePairs v) e)

/-- The 2-uniform `FiniteHypergraph` representing the complete graph `K_v` on `v` vertices. -/
def completeGraphHypergraph (v : Nat) : FiniteHypergraph where
  numV := v
  numE := (cliquePairs v).length
  inc e x :=
    let p := (cliquePairs v).get e
    decide (x = p.1 ∨ x = p.2)

/-- Exact incidence characterization for `completeGraphHypergraph v`. -/
theorem completeGraphHypergraph_inc_iff {v : Nat}
    (e : Fin (completeGraphHypergraph v).numE) (x : Fin v) :
    (completeGraphHypergraph v).inc e x = true ↔
      x = ((cliquePairs v).get e).1 ∨ x = ((cliquePairs v).get e).2 := by
  simp only [completeGraphHypergraph, decide_eq_true_eq]

/-- Any two distinct vertices `i ≠ j` in `K_v` share a hyperedge in `completeGraphHypergraph v`. -/
theorem completeGraphHypergraph_exists_edge {v : Nat} {i j : Fin v} (hne : i ≠ j) :
    ∃ e : Fin (completeGraphHypergraph v).numE,
      (completeGraphHypergraph v).inc e i = true ∧
      (completeGraphHypergraph v).inc e j = true := by
  by_cases hij : i.1 < j.1
  · obtain ⟨e, he⟩ := List.mem_iff_get.mp (mem_cliquePairs_iff.mpr hij)
    let e' : Fin (completeGraphHypergraph v).numE := e
    refine ⟨e', ?_, ?_⟩
    · rw [completeGraphHypergraph_inc_iff, show (cliquePairs v).get e' = (i, j) from he]; exact Or.inl rfl
    · rw [completeGraphHypergraph_inc_iff, show (cliquePairs v).get e' = (i, j) from he]; exact Or.inr rfl
  · have hji : j.1 < i.1 := by have := Fin.val_ne_of_ne hne; omega
    obtain ⟨e, he⟩ := List.mem_iff_get.mp (mem_cliquePairs_iff.mpr hji)
    let e' : Fin (completeGraphHypergraph v).numE := e
    refine ⟨e', ?_, ?_⟩
    · rw [completeGraphHypergraph_inc_iff, show (cliquePairs v).get e' = (j, i) from he]; exact Or.inr rfl
    · rw [completeGraphHypergraph_inc_iff, show (cliquePairs v).get e' = (j, i) from he]; exact Or.inl rfl

/-- Every hyperedge of `completeGraphHypergraph v` has exact arity `2`. -/
theorem completeGraphHypergraph_incVerts_length (v : Nat)
    (e : Fin (completeGraphHypergraph v).numE) :
    ((completeGraphHypergraph v).incVerts e).length = 2 := by
  let p := (cliquePairs v).get e
  have hlt : p.1.1 < p.2.1 := cliquePairs_get_lt e
  let p1 : Fin (completeGraphHypergraph v).numV := p.1
  let p2 : Fin (completeGraphHypergraph v).numV := p.2
  have hne : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp only [p1, p2] at this; omega
  have hFinset : ((completeGraphHypergraph v).incVerts e).toFinset = {p1, p2} := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    have hMem : x ∈ (completeGraphHypergraph v).incVerts e ↔
        (completeGraphHypergraph v).inc e x = true := by
      simp [FiniteHypergraph.incVerts, canonSubset]
    rw [hMem]
    exact completeGraphHypergraph_inc_iff e x
  have hNd : ((completeGraphHypergraph v).incVerts e).Nodup :=
    canonSubset_nodup v _
  rw [← List.toFinset_card_of_nodup hNd, hFinset, Finset.card_pair hne]

/-- For `2 ≤ v`, `completeGraphHypergraph v` has no isolated vertices. -/
theorem completeGraphHypergraph_noIsolatedVerts {v : Nat} (hv : 2 ≤ v) :
    ∀ x : Fin (completeGraphHypergraph v).numV,
      ∃ e : Fin (completeGraphHypergraph v).numE, (completeGraphHypergraph v).inc e x = true := by
  intro x
  by_cases hx0 : x.1 = 0
  · obtain ⟨e, he1, _⟩ := completeGraphHypergraph_exists_edge (v := v) (i := (x : Fin v))
      (j := (⟨1, by omega⟩ : Fin v)) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    exact ⟨e, he1⟩
  · obtain ⟨e, he1, _⟩ := completeGraphHypergraph_exists_edge (v := v) (i := (x : Fin v))
      (j := (⟨0, by omega⟩ : Fin v)) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    exact ⟨e, he1⟩

/-- For `3 ≤ v`, `completeGraphHypergraph v` has at least `2` edges. -/
theorem completeGraphHypergraph_numE_ge_two {v : Nat} (hv : 3 ≤ v) :
    2 ≤ (completeGraphHypergraph v).numE := by
  obtain ⟨e1, he1⟩ := List.mem_iff_get.mp
    (mem_cliquePairs_iff.mpr (show (⟨0, by omega⟩ : Fin v).1 < (⟨1, by omega⟩ : Fin v).1 by dsimp; omega))
  obtain ⟨e2, he2⟩ := List.mem_iff_get.mp
    (mem_cliquePairs_iff.mpr (show (⟨0, by omega⟩ : Fin v).1 < (⟨2, by omega⟩ : Fin v).1 by dsimp; omega))
  let e1' : Fin (completeGraphHypergraph v).numE := e1
  let e2' : Fin (completeGraphHypergraph v).numE := e2
  have hne : e1' ≠ e2' := fun h => by
    have h12 : e1 = e2 := Fin.ext (congrArg Fin.val h)
    have := he1.symm.trans (h12 ▸ he2)
    have := congrArg (fun p : Fin v × Fin v => p.2.1) this
    dsimp at this; omega
  have hSub : ({e1', e2'} : Finset (Fin (completeGraphHypergraph v).numE)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at hCard
  exact hCard

/-! ## Section 2: Zero-MM `HomSubNet` Merge & Vertex-Bounded Edge-List Folding -/

/-- Staged cost verification helper for `homSubNet_merge_zeroMM`, isolated to keep elaboration
fast and well within default heartbeats. -/
private theorem homSubNet_merge_zeroMM_cost {R : Type} [CommRing R] (P : FiniteHypergraph) {q d w : Nat}
    (hq1 : 1 ≤ q) (hd1 : 1 ≤ d)
    (l r : BTree (Fin P.numE))
    (hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False)
    (v0 m0 m1 cap M_cap : Nat) (cutMode shYZ cm_l cm_r : Fin P.numV → Nat)
    (hm0Le : m0 ≤ m1)
    (hShGe : ∀ v, m0 ≤ shYZ v)
    (hCutLt : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v < m0)
    (hCmLEq : ∀ v, cm_l v = if v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset then shYZ v else cutMode v)
    (hCmREq : ∀ v, cm_r v = if v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset then shYZ v else cutMode v)
    (hCmLEven : ∀ v ∈ (cutBoundary P l.leaves).toFinset, cm_l v % 2 = 0)
    (hCmREven : ∀ v ∈ (cutBoundary P r.leaves).toFinset, cm_r v % 2 = 0)
    (hMemXOfNotYZ_L : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset → v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset)
    (hMemXOfNotYZ_R : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset → v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset)
    (hPartX : (cutBoundary P (l.leaves ++ r.leaves)).toFinset =
      ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P l.leaves).toFinset) \
        (cutBoundary P r.leaves).toFinset ∪
      ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P l.leaves).toFinset ∪
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P l.leaves).toFinset ∩
        (cutBoundary P r.leaves).toFinset)
    (hCapCard : ((cutBoundary P l.leaves).toFinset ∪ (cutBoundary P r.leaves).toFinset).card ≤ cap)
    (hPowLeMCap : q ^ cap ≤ M_cap)
    (L : HomSubNet (R := R) P hq1 hd1 w l v0 m1 cm_l)
    (Rnet : HomSubNet (R := R) P hq1 hd1 w r L.v1 L.m1 cm_r)
    (hLM : L.M_int ≤ M_cap) (hRM : Rnet.M_int ≤ M_cap)
    (hDisjV : Disjoint L.core.verts Rnet.core.verts)
    (hIntL_disj_R : Disjoint (L.core.modes \ L.core.boundary) Rnet.core.modes)
    (hIntR_disj_L : Disjoint (Rnet.core.modes \ Rnet.core.boundary) L.core.modes)
    (shYZSet : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat))
    (D : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)))
    (sockId : Fin P.numE → Nat) (sockSet : Finset Nat)
    (hS : ∀ e ∈ l.leaves ++ r.leaves, sockId e ∈ D.verts ∧ D.inc (sockId e) = embedModes (homEdgeSocket P e))
    (hC : ∀ u ∈ (disjointUnionCore L.core Rnet.core hDisjV
        ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset).verts,
      u ∈ D.verts ∧ D.inc u = (disjointUnionCore L.core Rnet.core hDisjV
        ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset).inc u)
    (hSInj : ∀ e₁ ∈ l.leaves ++ r.leaves, ∀ e₂ ∈ l.leaves ++ r.leaves, sockId e₁ = sockId e₂ → e₁ = e₂)
    (hDisjSC : ∀ e ∈ l.leaves ++ r.leaves,
      ∀ u ∈ (disjointUnionCore L.core Rnet.core hDisjV
        ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset).verts, sockId e ≠ u)
    (hCNS : ∀ u ∈ (disjointUnionCore L.core Rnet.core hDisjV
        ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset).verts, u ∉ sockSet)
    (hSS : ∀ e ∈ l.leaves ++ r.leaves, sockId e ∈ sockSet)
    (hBA : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset,
      Sum.inr (cutMode v) ∈ D.boundary ∨
      ∃ z ∈ D.verts \ ((disjointUnionCore L.core Rnet.core hDisjV
        ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset).verts ∪
        (l.leaves ++ r.leaves).toFinset.image sockId),
        Sum.inr (cutMode v) ∈ D.inc z)
    (hIC : ∀ m0m ∈ (disjointUnionCore L.core Rnet.core hDisjV
        ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset).modes,
      m0m ∉ (cutBoundary P (l.leaves ++ r.leaves)).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) →
      m0m ∉ D.boundary ∧
      ∀ z ∈ D.verts \ ((disjointUnionCore L.core Rnet.core hDisjV
        ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset).verts ∪
        (l.leaves ++ r.leaves).toFinset.image sockId), m0m ∉ D.inc z) :
    let T_D := btreeMap (Sum.elim id sockId) (.node L.T_core Rnet.T_core)
    D.subBoundary (leafSet T_D) =
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) ∧
    D.amortizedCost sockSet T_D ≤
      max (Finset.univ.sup fun e' : Fin P.numE => q ^ (P.incVerts e').length) M_cap ∧
    D.treeCost T_D ≤
      d * max (Finset.univ.sup fun e' : Fin P.numE => q ^ (P.incVerts e').length) M_cap := by
  intro T_D
  let core := disjointUnionCore L.core Rnet.core hDisjV
    ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset
  let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
  let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  let C_y := (cutBoundary P l.leaves).toFinset
  let C_z := (cutBoundary P r.leaves).toFinset
  let C_yz := (C_y ∩ C_z) \ C_x
  let TL := btreeMap (Sum.elim id sockId) L.T_core
  let TR := btreeMap (Sum.elim id sockId) Rnet.T_core
  have hLeafL : leafSet TL = L.core.verts ∪ l.leaves.toFinset.image sockId := by
    ext x; simp only [leafSet, TL, btreeMap_leaves, List.mem_toFinset, List.mem_map, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases Finset.mem_union.mp (L.hTL ▸ List.mem_toFinset.mpr ha) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl hu
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr ⟨e, List.mem_toFinset.mp he, rfl⟩
    · rintro (hu | ⟨e, he, rfl⟩)
      · exact ⟨Sum.inl x, List.mem_toFinset.mp
          (L.hTL.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)), rfl⟩
      · exact ⟨Sum.inr e, List.mem_toFinset.mp (L.hTL.symm ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he))), rfl⟩
  have hLeafR : leafSet TR = Rnet.core.verts ∪ r.leaves.toFinset.image sockId := by
    ext x; simp only [leafSet, TR, btreeMap_leaves, List.mem_toFinset, List.mem_map, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases Finset.mem_union.mp (Rnet.hTL ▸ List.mem_toFinset.mpr ha) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl hu
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr ⟨e, List.mem_toFinset.mp he, rfl⟩
    · rintro (hu | ⟨e, he, rfl⟩)
      · exact ⟨Sum.inl x, List.mem_toFinset.mp
          (Rnet.hTL.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)), rfl⟩
      · exact ⟨Sum.inr e, List.mem_toFinset.mp (Rnet.hTL.symm ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he))), rfl⟩
  have hDisjLR_V : Disjoint (leafSet TL) (leafSet TR) := by
    rw [hLeafL, hLeafR]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hDisjV, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · refine Finset.disjoint_left.mpr fun u huL hIm => ?_
      obtain ⟨e, heR, hEq⟩ := Finset.mem_image.mp hIm
      exact hDisjSC e (List.mem_append_right _ (List.mem_toFinset.mp heR)) u (Finset.mem_union_left _ huL) hEq
    · refine Finset.disjoint_right.mpr fun u huR hIm => ?_
      obtain ⟨e, heL, hEq⟩ := Finset.mem_image.mp hIm
      exact hDisjSC e (List.mem_append_left _ (List.mem_toFinset.mp heL)) u (Finset.mem_union_right _ huR) hEq
    · refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e2, he2, hEq⟩ := Finset.mem_image.mp h2
      exact hDisjLR e1 (List.mem_toFinset.mp he1)
        (hSInj e2 (List.mem_append_right _ (List.mem_toFinset.mp he2))
          e1 (List.mem_append_left _ (List.mem_toFinset.mp he1)) hEq ▸ List.mem_toFinset.mp he2)
  have hCostL := L.hCost D sockId sockSet
    (fun e he => hS e (List.mem_append_left _ he))
    (fun u hu => ⟨(hC u (Finset.mem_union_left _ hu)).1, by
      rw [(hC u (Finset.mem_union_left _ hu)).2]
      exact disjointUnionCore_inc_left L.core Rnet.core hDisjV _ Finset.sdiff_subset hu⟩)
    (fun e1 h1 e2 h2 => hSInj e1 (List.mem_append_left _ h1) e2 (List.mem_append_left _ h2))
    (fun e he u hu => hDisjSC e (List.mem_append_left _ he) u (Finset.mem_union_left _ hu))
    (fun u hu => hCNS u (Finset.mem_union_left _ hu))
    (fun e he => hSS e (List.mem_append_left _ he))
    (fun v hvy => by
      by_cases hyz : v ∈ C_yz
      · have hvz : v ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hyz).1).2
        have hEqLR : cm_l v = cm_r v := by rw [hCmLEq v, hCmREq v]
        have hmR : Sum.inr (cm_l v) ∈ Rnet.core.modes := Rnet.core.boundary_sub
          (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvz, congrArg Sum.inr hEqLR.symm⟩))
        obtain ⟨z, hzR, hzi⟩ := Rnet.core.nondegenerate _ hmR
        refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(hC z (Finset.mem_union_right _ hzR)).1, fun hIn => ?_⟩, ?_⟩
        · exact Finset.disjoint_left.mp hDisjLR_V (hLeafL.symm ▸ hIn) (hLeafR.symm ▸ Finset.mem_union_left _ hzR)
        · rw [(hC z (Finset.mem_union_right _ hzR)).2,
            disjointUnionCore_inc_right L.core Rnet.core hDisjV _ Finset.sdiff_subset hzR]
          exact hzi
      · have hvc : v ∈ C_x := hMemXOfNotYZ_L v hvy hyz
        have hEqM : cm_l v = cutMode v := by
          rw [hCmLEq v]; split_ifs with h'
          · exact False.elim (hyz h')
          · rfl
        rw [hEqM]
        rcases hBA v hvc with hDB | ⟨z, hzDiff, hzi⟩
        · exact Or.inl hDB
        · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzDiff).1, fun hIn => ?_⟩, hzi⟩
          apply (Finset.mem_sdiff.mp hzDiff).2
          rcases Finset.mem_union.mp hIn with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp he)))))
    (fun m hmL hNotB => by
      have hmC : m ∈ core.modes := Finset.mem_union_left _ hmL
      have hNotCx : m ∉ C_x.image (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
        intro hIm; obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp hIm
        rcases L.hInrM (cutMode v) hmL with ⟨u, huy, hEq⟩ | hInI
        · by_cases hyz : u ∈ C_yz
          · rw [hCmLEq u] at hEq; split_ifs at hEq with h'
            · have := hShGe u; have := hCutLt v hvc; omega
            · exact False.elim (h' hyz)
          · exact hNotB (Finset.mem_image.mpr ⟨u, huy, congrArg Sum.inr hEq⟩)
        · have := (Finset.mem_Ico.mp hInI).1; have := hCutLt v hvc; omega
      obtain ⟨hNB, hNoOut⟩ := hIC m hmC hNotCx
      refine ⟨hNB, fun z hzDiff hzi => ?_⟩
      obtain ⟨hzV, hzNL⟩ := Finset.mem_sdiff.mp hzDiff
      by_cases hzAll : z ∈ core.verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId
      · rcases Finset.mem_union.mp hzAll with hzCore | hzSock
        · rcases Finset.mem_union.mp hzCore with hzL | hzR
          · exact hzNL (Finset.mem_union_left _ hzL)
          · rw [(hC z (Finset.mem_union_right _ hzR)).2,
              disjointUnionCore_inc_right L.core Rnet.core hDisjV _ Finset.sdiff_subset hzR] at hzi
            have hmR := Rnet.core.inc_sub z hzR hzi
            have hmLB : m ∈ L.core.boundary := by
              by_contra hNLB; exact Finset.disjoint_left.mp hIntL_disj_R (Finset.mem_sdiff.mpr ⟨hmL, hNLB⟩) hmR
            rw [L.hB] at hmLB; rcases Finset.mem_union.mp hmLB with hSock | hCut
            · obtain ⟨e, he, hIn⟩ := Finset.mem_biUnion.mp hSock
              obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hIn
              have hp1 := ((mem_homEdgeSocket P e p).mp hp).1
              exact hDisjLR e (List.mem_toFinset.mp he) (hp1 ▸ (Rnet.hInlM p hmR).1)
            · exact hNotB hCut
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzSock
          rcases List.mem_append.mp (List.mem_toFinset.mp he) with heL | heR
          · exact hzNL (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr heL)))
          · rw [(hS e (List.mem_append_right _ heR)).2] at hzi
            obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hzi
            have hp1 := ((mem_homEdgeSocket P e p).mp hp).1
            exact hDisjLR e (hp1 ▸ (L.hInlM p hmL).1) heR
      · exact hNoOut z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩) hzi)
  have hCostR := Rnet.hCost D sockId sockSet
    (fun e he => hS e (List.mem_append_right _ he))
    (fun u hu => ⟨(hC u (Finset.mem_union_right _ hu)).1, by
      rw [(hC u (Finset.mem_union_right _ hu)).2]
      exact disjointUnionCore_inc_right L.core Rnet.core hDisjV _ Finset.sdiff_subset hu⟩)
    (fun e1 h1 e2 h2 => hSInj e1 (List.mem_append_right _ h1) e2 (List.mem_append_right _ h2))
    (fun e he u hu => hDisjSC e (List.mem_append_right _ he) u (Finset.mem_union_right _ hu))
    (fun u hu => hCNS u (Finset.mem_union_right _ hu))
    (fun e he => hSS e (List.mem_append_right _ he))
    (fun v hvz => by
      by_cases hyz : v ∈ C_yz
      · have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hyz).1).1
        have hEqLR : cm_r v = cm_l v := by rw [hCmREq v, hCmLEq v]
        have hmL : Sum.inr (cm_r v) ∈ L.core.modes := L.core.boundary_sub
          (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvy, congrArg Sum.inr hEqLR.symm⟩))
        obtain ⟨z, hzL, hzi⟩ := L.core.nondegenerate _ hmL
        refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(hC z (Finset.mem_union_left _ hzL)).1, fun hIn => ?_⟩, ?_⟩
        · exact Finset.disjoint_left.mp hDisjLR_V (hLeafL.symm ▸ Finset.mem_union_left _ hzL) (hLeafR.symm ▸ hIn)
        · rw [(hC z (Finset.mem_union_left _ hzL)).2,
            disjointUnionCore_inc_left L.core Rnet.core hDisjV _ Finset.sdiff_subset hzL]
          exact hzi
      · have hvc : v ∈ C_x := hMemXOfNotYZ_R v hvz hyz
        have hEqM : cm_r v = cutMode v := by
          rw [hCmREq v]; split_ifs with h'
          · exact False.elim (hyz h')
          · rfl
        rw [hEqM]
        rcases hBA v hvc with hDB | ⟨z, hzDiff, hzi⟩
        · exact Or.inl hDB
        · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzDiff).1, fun hIn => ?_⟩, hzi⟩
          apply (Finset.mem_sdiff.mp hzDiff).2
          rcases Finset.mem_union.mp hIn with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp he)))))
    (fun m hmR hNotB => by
      have hmC : m ∈ core.modes := Finset.mem_union_right _ hmR
      have hNotCx : m ∉ C_x.image (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
        intro hIm; obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp hIm
        rcases Rnet.hInrM (cutMode v) hmR with ⟨u, huz, hEq⟩ | hInI
        · by_cases hyz : u ∈ C_yz
          · rw [hCmREq u] at hEq; split_ifs at hEq with h'
            · have := hShGe u; have := hCutLt v hvc; omega
            · exact False.elim (h' hyz)
          · exact hNotB (Finset.mem_image.mpr ⟨u, huz, congrArg Sum.inr hEq⟩)
        · have := (Finset.mem_Ico.mp hInI).1; have := hCutLt v hvc; have := L.hm01; omega
      obtain ⟨hNB, hNoOut⟩ := hIC m hmC hNotCx
      refine ⟨hNB, fun z hzDiff hzi => ?_⟩
      obtain ⟨hzV, hzNR⟩ := Finset.mem_sdiff.mp hzDiff
      by_cases hzAll : z ∈ core.verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId
      · rcases Finset.mem_union.mp hzAll with hzCore | hzSock
        · rcases Finset.mem_union.mp hzCore with hzL | hzR
          · rw [(hC z (Finset.mem_union_left _ hzL)).2,
              disjointUnionCore_inc_left L.core Rnet.core hDisjV _ Finset.sdiff_subset hzL] at hzi
            have hmL := L.core.inc_sub z hzL hzi
            have hmRB : m ∈ Rnet.core.boundary := by
              by_contra hNRB; exact Finset.disjoint_left.mp hIntR_disj_L (Finset.mem_sdiff.mpr ⟨hmR, hNRB⟩) hmL
            rw [Rnet.hB] at hmRB; rcases Finset.mem_union.mp hmRB with hSock | hCut
            · obtain ⟨e, he, hIn⟩ := Finset.mem_biUnion.mp hSock
              obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hIn
              have hp1 := ((mem_homEdgeSocket P e p).mp hp).1
              exact hDisjLR e (hp1 ▸ (L.hInlM p hmL).1) (List.mem_toFinset.mp he)
            · exact hNotB hCut
          · exact hzNR (Finset.mem_union_left _ hzR)
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzSock
          rcases List.mem_append.mp (List.mem_toFinset.mp he) with heL | heR
          · rw [(hS e (List.mem_append_left _ heL)).2] at hzi
            obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hzi
            have hp1 := ((mem_homEdgeSocket P e p).mp hp).1
            exact hDisjLR e heL (hp1 ▸ (Rnet.hInlM p hmR).1)
          · exact hzNR (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr heR)))
      · exact hNoOut z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩) hzi)
  have hLeafAll : leafSet (BTree.node TL TR) = core.verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId := by
    simp only [leafSet, BTree.leaves, List.toFinset_append]
    change leafSet TL ∪ leafSet TR = _
    rw [hLeafL, hLeafR]; ext x
    simp only [core, disjointUnionCore, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_append]
    constructor
    · rintro ((hL | ⟨e, he, rfl⟩) | (hR | ⟨e, he, rfl⟩))
      · exact Or.inl (Or.inl hL)
      · exact Or.inr ⟨e, Or.inl he, rfl⟩
      · exact Or.inl (Or.inr hR)
      · exact Or.inr ⟨e, Or.inr he, rfl⟩
    · rintro ((hL | hR) | ⟨e, heL | heR, rfl⟩)
      · exact Or.inl (Or.inl hL)
      · exact Or.inr (Or.inl hR)
      · exact Or.inl (Or.inr ⟨e, heL, rfl⟩)
      · exact Or.inr (Or.inr ⟨e, heR, rfl⟩)
  have hBndAll : D.subBoundary (leafSet (BTree.node TL TR)) =
      C_x.image (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
    apply Finset.Subset.antisymm
    · intro m hm
      have hSub := D.subBoundary_union_sub (leafSet TL) (leafSet TR) (by simpa [leafSet, BTree.leaves] using hm)
      rw [hCostL.1, hCostR.1] at hSub
      obtain ⟨_, hOut⟩ := (D.mem_subBoundary _ m).mp hm
      rcases Finset.mem_union.mp hSub with h1 | h2
      · obtain ⟨v, hvy, rfl⟩ := Finset.mem_image.mp h1
        by_cases hyz : v ∈ C_yz
        · exfalso
          have hNotCx : Sum.inr (cm_l v) ∉ C_x.image
              (fun u => (Sum.inr (cutMode u) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
            intro hIm; obtain ⟨u, huc, hEq⟩ := Finset.mem_image.mp hIm
            have hEq' := Sum.inr.inj hEq
            rw [hCmLEq v] at hEq'; split_ifs at hEq' with h'
            · have := hShGe v; have := hCutLt u huc; omega
            · exact False.elim (h' hyz)
          have hmC : Sum.inr (cm_l v) ∈ core.modes := Finset.mem_union_left _
            (L.core.boundary_sub (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)))
          obtain ⟨hNB, hNoOut⟩ := hIC _ hmC hNotCx
          rcases hOut with hDB | ⟨z, hzDiff, hzi⟩
          · exact hNB hDB
          · exact hNoOut z (hLeafAll ▸ hzDiff) hzi
        · exact Finset.mem_image.mpr ⟨v, hMemXOfNotYZ_L v hvy hyz,
            congrArg Sum.inr (by rw [hCmLEq v]; split_ifs with h' <;> first | exact False.elim (hyz h') | rfl)⟩
      · obtain ⟨v, hvz, rfl⟩ := Finset.mem_image.mp h2
        by_cases hyz : v ∈ C_yz
        · exfalso
          have hNotCx : Sum.inr (cm_r v) ∉ C_x.image
              (fun u => (Sum.inr (cutMode u) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
            intro hIm; obtain ⟨u, huc, hEq⟩ := Finset.mem_image.mp hIm
            have hEq' := Sum.inr.inj hEq
            rw [hCmREq v] at hEq'; split_ifs at hEq' with h'
            · have := hShGe v; have := hCutLt u huc; omega
            · exact False.elim (h' hyz)
          have hmC : Sum.inr (cm_r v) ∈ core.modes := Finset.mem_union_right _
            (Rnet.core.boundary_sub (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz)))
          obtain ⟨hNB, hNoOut⟩ := hIC _ hmC hNotCx
          rcases hOut with hDB | ⟨z, hzDiff, hzi⟩
          · exact hNB hDB
          · exact hNoOut z (hLeafAll ▸ hzDiff) hzi
        · exact Finset.mem_image.mpr ⟨v, hMemXOfNotYZ_R v hvz hyz,
            congrArg Sum.inr (by rw [hCmREq v]; split_ifs with h' <;> first | exact False.elim (hyz h') | rfl)⟩
    · intro m hm; obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp hm
      have hInSub : Sum.inr (cutMode v) ∈ D.subModes (leafSet (BTree.node TL TR)) := by
        have hvP : v ∈ (C_x ∩ C_y) \ C_z ∪ (C_x ∩ C_z) \ C_y ∪ (C_x ∩ C_y ∩ C_z) := hPartX ▸ hvc
        have hnyz : v ∉ C_yz := fun hy => (Finset.mem_sdiff.mp hy).2 hvc
        rcases Finset.mem_union.mp hvP with h12 | h3
        · rcases Finset.mem_union.mp h12 with hxy | hxz
          · have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxy).1).2
            have hmB : Sum.inr (cutMode v) ∈ D.subBoundary (leafSet TL) := by
              rw [hCostL.1]
              exact Finset.mem_image.mpr ⟨v, hvy, congrArg Sum.inr
                (by rw [hCmLEq v]; split_ifs with h' <;> first | exact False.elim (hnyz h') | rfl)⟩
            obtain ⟨hM, u, hu, hui⟩ := (D.mem_subModes _ _).mp (D.subBoundary_sub_subModes _ hmB)
            exact (D.mem_subModes _ _).mpr ⟨hM, u, Finset.mem_inter.mpr
              ⟨leafSet_node TL TR ▸ Finset.mem_union_left (leafSet TR) (Finset.mem_inter.mp hu).1,
                (Finset.mem_inter.mp hu).2⟩, hui⟩
          · have hvz : v ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxz).1).2
            have hmB : Sum.inr (cutMode v) ∈ D.subBoundary (leafSet TR) := by
              rw [hCostR.1]
              exact Finset.mem_image.mpr ⟨v, hvz, congrArg Sum.inr
                (by rw [hCmREq v]; split_ifs with h' <;> first | exact False.elim (hnyz h') | rfl)⟩
            obtain ⟨hM, u, hu, hui⟩ := (D.mem_subModes _ _).mp (D.subBoundary_sub_subModes _ hmB)
            exact (D.mem_subModes _ _).mpr ⟨hM, u, Finset.mem_inter.mpr
              ⟨leafSet_node TL TR ▸ Finset.mem_union_right (leafSet TL) (Finset.mem_inter.mp hu).1,
                (Finset.mem_inter.mp hu).2⟩, hui⟩
        · have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_inter.mp h3).1).2
          have hmB : Sum.inr (cutMode v) ∈ D.subBoundary (leafSet TL) := by
            rw [hCostL.1]
            exact Finset.mem_image.mpr ⟨v, hvy, congrArg Sum.inr
              (by rw [hCmLEq v]; split_ifs with h' <;> first | exact False.elim (hnyz h') | rfl)⟩
          obtain ⟨hM, u, hu, hui⟩ := (D.mem_subModes _ _).mp (D.subBoundary_sub_subModes _ hmB)
          exact (D.mem_subModes _ _).mpr ⟨hM, u, Finset.mem_inter.mpr
            ⟨leafSet_node TL TR ▸ Finset.mem_union_left (leafSet TR) (Finset.mem_inter.mp hu).1,
              (Finset.mem_inter.mp hu).2⟩, hui⟩
      exact (D.mem_subBoundary _ _).mpr ⟨hInSub, hLeafAll.symm ▸ hBA v hvc⟩
  have hStepVol : J_ext.modeVol (D.subBoundary (leafSet TL) ∪ D.subBoundary (leafSet TR)) ≤ q ^ cap := by
    rw [hCostL.1, hCostR.1]
    have hSub : C_y.image (fun v => (Sum.inr (cm_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) ∪
        C_z.image (fun v => Sum.inr (cm_r v)) ⊆
        (C_y ∪ C_z).image (fun v => (Sum.inr (cm_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
      intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hv)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_image.mpr ⟨v, Finset.mem_union_right _ hv, congrArg Sum.inr (by rw [hCmLEq v, hCmREq v])⟩
    refine le_trans (J_ext.modeVol_mono hSub) ?_
    unfold ModeTyping.modeVol
    have hLenQ : ∀ e ∈ (C_y ∪ C_z).image (fun v => (Sum.inr (cm_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat)),
        J_ext.len e = q := fun e he => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      change homAuxLen q d (cm_l v) = q
      unfold homAuxLen
      have hEv : cm_l v % 2 = 0 := by
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact hCmLEven v h1
        · rw [hCmLEq v, ← hCmREq v]; exact hCmREven v h2
      simp [hEv]
    rw [Finset.prod_congr rfl hLenQ, Finset.prod_const]
    exact Nat.pow_le_pow_right hq1 (le_trans Finset.card_image_le hCapCard)
  have hAmortStep : D.amortizedStepCost sockSet TL TR ≤ M_cap :=
    le_trans (D.amortizedStepCost_le_step sockSet TL TR) (le_trans hStepVol hPowLeMCap)
  have hStepTree : J_ext.modeVol (D.subBoundary (leafSet TL) ∪ D.subBoundary (leafSet TR)) ≤
      d * max (Finset.univ.sup fun e' : Fin P.numE => q ^ (P.incVerts e').length) M_cap :=
    le_trans (le_trans hStepVol hPowLeMCap) (le_trans (le_max_right _ _)
      (Nat.le_mul_of_pos_left _ hd1))
  refine ⟨hBndAll, ?_, ?_⟩
  · change max (D.amortizedStepCost sockSet TL TR)
        (max (D.amortizedCost sockSet TL) (D.amortizedCost sockSet TR)) ≤ _
    refine max_le (le_trans hAmortStep (le_max_right _ _))
      (max_le (le_trans hCostL.2.1 (max_le (le_max_left _ _) (le_trans hLM (le_max_right _ _))))
        (le_trans hCostR.2.1 (max_le (le_max_left _ _) (le_trans hRM (le_max_right _ _)))))
  · change max (J_ext.modeVol (D.subBoundary (leafSet TL) ∪ D.subBoundary (leafSet TR)))
        (max (D.treeCost TL) (D.treeCost TR)) ≤ _
    refine max_le hStepTree
      (max_le (le_trans hCostL.2.2 (Nat.mul_le_mul_left d
          (max_le (le_max_left _ _) (le_trans hLM (le_max_right _ _)))))
        (le_trans hCostR.2.2 (Nat.mul_le_mul_left d
          (max_le (le_max_left _ _) (le_trans hRM (le_max_right _ _))))))

/-- Evaluation helper for `homSubNet_merge_zeroMM`, separated from the bundle assembly to keep
kernel `whnf` reduction fast. -/
private theorem homSubNet_merge_zeroMM_eval {R : Type} [CommRing R] (P : FiniteHypergraph)
    {q d w : Nat} (hq1 : 1 ≤ q) (hd1 : 1 ≤ d)
    (l r : BTree (Fin P.numE)) (hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False)
    (v0 m1 : Nat) (cutMode shYZ cm_l cm_r : Fin P.numV → Nat)
    (hShEven : ∀ v, shYZ v % 2 = 0) (hShInj : Function.Injective shYZ)
    (hCmLDef : ∀ v, cm_l v =
      if v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
          (cutBoundary P (l.leaves ++ r.leaves)).toFinset then shYZ v else cutMode v)
    (hCmRDef : ∀ v, cm_r v =
      if v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
          (cutBoundary P (l.leaves ++ r.leaves)).toFinset then shYZ v else cutMode v)
    (hCmLInj : ∀ v₁ ∈ (cutBoundary P l.leaves).toFinset, ∀ v₂ ∈ (cutBoundary P l.leaves).toFinset,
      cm_l v₁ = cm_l v₂ → v₁ = v₂)
    (hCmRInj : ∀ v₁ ∈ (cutBoundary P r.leaves).toFinset, ∀ v₂ ∈ (cutBoundary P r.leaves).toFinset,
      cm_r v₁ = cm_r v₂ → v₁ = v₂)
    (hMemXOfNotYZ_L : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset)
    (hMemXOfNotYZ_R : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset)
    (L : HomSubNet (R := R) P hq1 hd1 w l v0 m1 cm_l)
    (Rnet : HomSubNet (R := R) P hq1 hd1 w r L.v1 L.m1 cm_r)
    (hDisjV : Disjoint L.core.verts Rnet.core.verts)
    (hIntL_disj_R : Disjoint (L.core.modes \ L.core.boundary) Rnet.core.modes)
    (hIntR_disj_L : Disjoint (Rnet.core.modes \ Rnet.core.boundary) L.core.modes)
    (hB : (disjointUnionCore L.core Rnet.core hDisjV
        ((L.core.boundary ∪ Rnet.core.boundary) \
          (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
            (cutBoundary P (l.leaves ++ r.leaves)).toFinset).image
              (fun v => (Sum.inr (shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat)))
        Finset.sdiff_subset).boundary =
      (BTree.node l r).leaves.toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
      (cutBoundary P (BTree.node l r).leaves).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))) :
    let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
    let C_yz := ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset
    let shYZSet : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) := C_yz.image fun v => Sum.inr (shYZ v)
    let core := disjointUnionCore L.core Rnet.core hDisjV
      ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset
    core.IsLoopless ∧
    ∀ i : ModePos J_ext core.boundary,
      core.evalTensor i =
        if (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ (BTree.node l r).leaves)
              (e₂ : Fin P.numE) (he2 : e₂ ∈ (BTree.node l r).leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (i ⟨Sum.inl (e₁, v), (show core.boundary = _ from hB).symm ▸ Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr he1,
                  Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩)⟩).1 =
              (i ⟨Sum.inl (e₂, v), (show core.boundary = _ from hB).symm ▸ Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr he2,
                  Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩)⟩).1) ∧
           (∀ (e : Fin P.numE) (he : e ∈ (BTree.node l r).leaves) (v : Fin P.numV)
              (hv : P.inc e v = true) (hvc : v ∈ (cutBoundary P (BTree.node l r).leaves).toFinset),
              (i ⟨Sum.inl (e, v), (show core.boundary = _ from hB).symm ▸ Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
                  Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)⟩).1 =
              (i ⟨Sum.inr (cutMode v), (show core.boundary = _ from hB).symm ▸ Finset.mem_union_right _
                (Finset.mem_image_of_mem _ hvc)⟩).1)
        then 1 else 0 := by
  intro J_ext C_yz shYZSet core
  have hEval0 := homNode_evalLR0 P hq1 hd1 l r hDisjLR v0 m1 L.v1 L.m1 cutMode cm_l cm_r L Rnet
    hDisjV hIntL_disj_R hIntR_disj_L (m := 0) Fin.elim0 shYZ hShEven hShInj hCmLInj hCmRInj
    (fun v hv _ => by rw [hCmLDef, hCmRDef]; simp only [hv, ↓reduceIte, and_self])
    (fun v hv => by
      have hnyz : v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
          (cutBoundary P (l.leaves ++ r.leaves)).toFinset := fun hy =>
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1
      rw [hCmLDef, hCmRDef]; simp only [hnyz, ↓reduceIte, and_self])
  have hShEq : (C_yz.filter fun v => ∀ i : Fin 0, Fin.elim0 i ≠ v) = C_yz := by
    ext v; simp [Fin.elim0]
  refine ⟨disjointUnionCore_isLoopless L.core Rnet.core hDisjV _ Finset.sdiff_subset
    L.hLoop Rnet.hLoop (by
      intro e he; obtain ⟨hU, hNB⟩ := Finset.mem_sdiff.mp he
      have heSh : e ∈ shYZSet := by by_contra hN; exact hNB (Finset.mem_sdiff.mpr ⟨hU, hN⟩)
      refine hEval0.1 ?_
      dsimp only [shYZSet] at heSh; rwa [hShEq]),
    fun i => by
      let B_rhs := (L.core.boundary ∪ Rnet.core.boundary) \
          ((((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
            (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter
              fun v => ∀ k : Fin 0, Fin.elim0 k ≠ v).image
            (fun v => (Sum.inr (shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat))
      have hBndEq : core.boundary =
          (disjointUnionCore L.core Rnet.core hDisjV B_rhs Finset.sdiff_subset).boundary := by
        change (L.core.boundary ∪ Rnet.core.boundary) \ shYZSet = B_rhs
        dsimp only [shYZSet, B_rhs]
        rw [show (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
          (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter
            (fun v => ∀ k : Fin 0, Fin.elim0 k ≠ v) = C_yz from hShEq]
      have hCastAux : ∀ (B1 B2 : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat))
          (h1 : B1 ⊆ L.core.boundary ∪ Rnet.core.boundary)
          (h2 : B2 ⊆ L.core.boundary ∪ Rnet.core.boundary)
          (hEq : (disjointUnionCore L.core Rnet.core hDisjV B1 h1).boundary =
            (disjointUnionCore L.core Rnet.core hDisjV B2 h2).boundary)
          (p : ModePos J_ext (disjointUnionCore L.core Rnet.core hDisjV B1 h1).boundary),
          (disjointUnionCore L.core Rnet.core hDisjV B1 h1).evalTensor p =
          (disjointUnionCore L.core Rnet.core hDisjV B2 h2).evalTensor (equivPosOfEq hEq p) := by
        intro B1 B2 h1 h2 hEq p
        have hEq' : B1 = B2 := hEq
        subst hEq'; rfl
      have hCastCore := hCastAux _ B_rhs Finset.sdiff_subset Finset.sdiff_subset hBndEq i
      have hEv := hEval0.2 (equivPosOfEq hBndEq i)
      have hValEq : ∀ (a b : Nat) (ha : Sum.inr a ∈ core.boundary)
          (hb : Sum.inr b ∈ core.boundary),
          a = b → (i ⟨Sum.inr a, ha⟩).1 = (i ⟨Sum.inr b, hb⟩).1 :=
        fun a b ha hb h => by subst h; rfl
      refine hCastCore.trans (hEv.trans ?_)
      classical
      refine if_congr
        ⟨fun h => ⟨fun e1 h1 e2 h2 v hv1 hv2 => ?_, fun e he v hv hvc => ?_⟩,
        fun h => ⟨fun e1 h1 e2 h2 v hv1 hv2 _ => ?_, fun e1 h1 e2 h2 v hv1 hv2 => ?_,
          fun e1 h1 e2 h2 v hv1 hv2 => ?_, fun e he v hv hvy hnr => ?_,
          fun e he v hv hvz hnr => ?_⟩⟩ rfl rfl
      · exact h.1 e1 h1 e2 h2 v hv1 hv2 (fun k => Fin.elim0 k)
      · have hnyz : v ∉ C_yz := fun hy => (Finset.mem_sdiff.mp hy).2 hvc
        have hnr : v ∉ C_yz.filter (fun w => ∀ k : Fin 0, Fin.elim0 k ≠ w) :=
          fun hF => hnyz (hShEq ▸ hF)
        rcases List.mem_append.mp he with heL | heR
        · have hvy : v ∈ (cutBoundary P l.leaves).toFinset := List.mem_toFinset.mpr
            ((mem_cutBoundary_iff P l.leaves v).mpr
              ⟨⟨e, heL, hv⟩, (mem_cutBoundary_iff P (l.leaves ++ r.leaves) v).mp
                (List.mem_toFinset.mp hvc) |>.2.imp
                fun e₂ ⟨he2, hi2⟩ => ⟨fun hL => he2 (List.mem_append_left _ hL), hi2⟩⟩)
          have h1 := h.2.2.2.1 e heL v hv hvy hnr
          have hCmE : cm_l v = cutMode v := by
            rw [hCmLDef]; split_ifs with h' <;> first | exact False.elim (hnyz h') | rfl
          dsimp only [equivPosOfEq, resPos] at h1
          exact h1.trans (hValEq _ _ _ _ hCmE)
        · have hvz : v ∈ (cutBoundary P r.leaves).toFinset := List.mem_toFinset.mpr
            ((mem_cutBoundary_iff P r.leaves v).mpr
              ⟨⟨e, heR, hv⟩, (mem_cutBoundary_iff P (l.leaves ++ r.leaves) v).mp
                (List.mem_toFinset.mp hvc) |>.2.imp
                fun e₂ ⟨he2, hi2⟩ => ⟨fun hR => he2 (List.mem_append_right _ hR), hi2⟩⟩)
          have h1 := h.2.2.2.2 e heR v hv hvz hnr
          have hCmE : cm_r v = cutMode v := by
            rw [hCmRDef]; split_ifs with h' <;> first | exact False.elim (hnyz h') | rfl
          dsimp only [equivPosOfEq, resPos] at h1
          exact h1.trans (hValEq _ _ _ _ hCmE)
      · exact h.1 e1 h1 e2 h2 v hv1 hv2
      · exact h.1 e1 (List.mem_append_left _ h1) e2 (List.mem_append_left _ h2) v hv1 hv2
      · exact h.1 e1 (List.mem_append_right _ h1) e2 (List.mem_append_right _ h2) v hv1 hv2
      · have hnyz : v ∉ C_yz := fun hy => hnr (hShEq.symm ▸ hy)
        have hvc : v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset :=
          hMemXOfNotYZ_L v hvy hnyz
        have hCmE : cm_l v = cutMode v := by
          rw [hCmLDef]; split_ifs with h' <;> first | exact False.elim (hnyz h') | rfl
        have h1 := h.2 e (List.mem_append_left _ he) v hv hvc
        dsimp only [equivPosOfEq, resPos]
        exact h1.trans (hValEq _ _ _ _ hCmE.symm)
      · have hnyz : v ∉ C_yz := fun hy => hnr (hShEq.symm ▸ hy)
        have hvc : v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset :=
          hMemXOfNotYZ_R v hvz hnyz
        have hCmE : cm_r v = cutMode v := by
          rw [hCmRDef]; split_ifs with h' <;> first | exact False.elim (hnyz h') | rfl
        have h1 := h.2 e (List.mem_append_right _ he) v hv hvc
        dsimp only [equivPosOfEq, resPos]
        exact h1.trans (hValEq _ _ _ _ hCmE.symm)⟩

/-- Merges two vertex-disjoint `HomSubNet` subnetworks `L` and `Rnet` without any matrix-multiply
gadget (`m = 0`), wiring all shared internal boundary vertices `(C_y ∩ C_z) \ C_x` through fresh
even modes `shYZ` and bounding the merge step volume by `q ^ cap`. -/
private theorem homSubNet_merge_zeroMM {R : Type} [CommRing R] (P : FiniteHypergraph) {q d w : Nat}
    (hq1 : 1 ≤ q) (_hd : q * q ≤ d) (hd1 : 1 ≤ d)
    (l r : BTree (Fin P.numE))
    (hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False)
    (v0 m0 cap M_cap : Nat) (cutMode : Fin P.numV → Nat)
    (hCutEven : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v % 2 = 0)
    (hCutLt : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v < m0)
    (hCutInj : ∀ v₁ ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset,
      ∀ v₂ ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v₁ = cutMode v₂ → v₁ = v₂)
    (hCapCard : ((cutBoundary P l.leaves).toFinset ∪ (cutBoundary P r.leaves).toFinset).card ≤ cap)
    (hMCapPos : 1 ≤ M_cap)
    (hPowLeMCap : q ^ cap ≤ M_cap)
    (hMCapSq : M_cap * M_cap ≤ d ^ w)
    (hBuildL : ∀ (v_l m_l : Nat) (cm_l : Fin P.numV → Nat),
      (∀ v ∈ (cutBoundary P l.leaves).toFinset, cm_l v % 2 = 0) →
      (∀ v ∈ (cutBoundary P l.leaves).toFinset, cm_l v < m_l) →
      (∀ v₁ ∈ (cutBoundary P l.leaves).toFinset, ∀ v₂ ∈ (cutBoundary P l.leaves).toFinset,
        cm_l v₁ = cm_l v₂ → v₁ = v₂) →
      ∃ L : HomSubNet (R := R) P hq1 hd1 w l v_l m_l cm_l, L.M_int ≤ M_cap)
    (hBuildR : ∀ (v_r m_r : Nat) (cm_r : Fin P.numV → Nat),
      (∀ v ∈ (cutBoundary P r.leaves).toFinset, cm_r v % 2 = 0) →
      (∀ v ∈ (cutBoundary P r.leaves).toFinset, cm_r v < m_r) →
      (∀ v₁ ∈ (cutBoundary P r.leaves).toFinset, ∀ v₂ ∈ (cutBoundary P r.leaves).toFinset,
        cm_r v₁ = cm_r v₂ → v₁ = v₂) →
      ∃ Rnet : HomSubNet (R := R) P hq1 hd1 w r v_r m_r cm_r, Rnet.M_int ≤ M_cap) :
    ∃ S : HomSubNet (R := R) P hq1 hd1 w (.node l r) v0 m0 cutMode, S.M_int ≤ M_cap := by
  let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
  let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  let C_y := (cutBoundary P l.leaves).toFinset
  let C_z := (cutBoundary P r.leaves).toFinset
  let C_yz := (C_y ∩ C_z) \ C_x
  let shYZ : Fin P.numV → Nat := fun v => 2 * (m0 + v.1)
  let m1 := 2 * (m0 + P.numV)
  have hm0Le : m0 ≤ m1 := by dsimp only [m1]; omega
  have hShEven : ∀ v, shYZ v % 2 = 0 := fun v => by dsimp only [shYZ]; omega
  have hShGe : ∀ v, m0 ≤ shYZ v := fun v => by dsimp only [shYZ]; omega
  have hShLt : ∀ v, shYZ v < m1 := fun v => by dsimp only [shYZ, m1]; have := v.2; omega
  have hShInj : Function.Injective shYZ := fun a b h => Fin.ext (by dsimp only [shYZ] at h; omega)
  let cm_l : Fin P.numV → Nat := fun v => if v ∈ C_yz then shYZ v else cutMode v
  let cm_r : Fin P.numV → Nat := fun v => if v ∈ C_yz then shYZ v else cutMode v
  obtain ⟨hPartX, hPartY, hPartZ, _, _, _, _, _, _⟩ := cut_three_way_partition P l.leaves r.leaves hDisjLR
  have hMemXOfNotYZ_L : ∀ v ∈ C_y, v ∉ C_yz → v ∈ C_x := fun v hvy hnyz => by
    have h1 : v ∈ (C_x ∩ C_y) \ C_z ∪ C_yz ∪ (C_x ∩ C_y ∩ C_z) := hPartY ▸ hvy
    rcases Finset.mem_union.mp h1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1' | h2'
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1').1).1
      · exact False.elim (hnyz h2')
    · exact (Finset.mem_inter.mp (Finset.mem_inter.mp h3).1).1
  have hMemXOfNotYZ_R : ∀ v ∈ C_z, v ∉ C_yz → v ∈ C_x := fun v hvz hnyz => by
    have h1 : v ∈ (C_x ∩ C_z) \ C_y ∪ C_yz ∪ (C_x ∩ C_y ∩ C_z) := hPartZ ▸ hvz
    rcases Finset.mem_union.mp h1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1' | h2'
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1').1).1
      · exact False.elim (hnyz h2')
    · exact (Finset.mem_inter.mp (Finset.mem_inter.mp h3).1).1
  have hCmLEven : ∀ v ∈ C_y, cm_l v % 2 = 0 := fun v hv => by
    dsimp only [cm_l]; split_ifs with h1
    · exact hShEven v
    · exact hCutEven v (hMemXOfNotYZ_L v hv h1)
  have hCmLLt : ∀ v ∈ C_y, cm_l v < m1 := fun v hv => by
    dsimp only [cm_l]; split_ifs with h1
    · exact hShLt v
    · exact lt_of_lt_of_le (hCutLt v (hMemXOfNotYZ_L v hv h1)) hm0Le
  have hCmLInj : ∀ v₁ ∈ C_y, ∀ v₂ ∈ C_y, cm_l v₁ = cm_l v₂ → v₁ = v₂ := fun v₁ h1 v₂ h2 hEq => by
    dsimp only [cm_l] at hEq; split_ifs at hEq with hy1 hy2 hy2
    · exact hShInj hEq
    · have := hShGe v₁; have := hCutLt v₂ (hMemXOfNotYZ_L v₂ h2 hy2); omega
    · have := hShGe v₂; have := hCutLt v₁ (hMemXOfNotYZ_L v₁ h1 hy1); omega
    · exact hCutInj v₁ (hMemXOfNotYZ_L v₁ h1 hy1) v₂ (hMemXOfNotYZ_L v₂ h2 hy2) hEq
  have hCmREven : ∀ v ∈ C_z, cm_r v % 2 = 0 := fun v hv => by
    dsimp only [cm_r]; split_ifs with h1
    · exact hShEven v
    · exact hCutEven v (hMemXOfNotYZ_R v hv h1)
  have hCmRLt : ∀ v ∈ C_z, cm_r v < m1 := fun v hv => by
    dsimp only [cm_r]; split_ifs with h1
    · exact hShLt v
    · exact lt_of_lt_of_le (hCutLt v (hMemXOfNotYZ_R v hv h1)) hm0Le
  have hCmRInj : ∀ v₁ ∈ C_z, ∀ v₂ ∈ C_z, cm_r v₁ = cm_r v₂ → v₁ = v₂ := fun v₁ h1 v₂ h2 hEq => by
    dsimp only [cm_r] at hEq; split_ifs at hEq with hy1 hy2 hy2
    · exact hShInj hEq
    · have := hShGe v₁; have := hCutLt v₂ (hMemXOfNotYZ_R v₂ h2 hy2); omega
    · have := hShGe v₂; have := hCutLt v₁ (hMemXOfNotYZ_R v₁ h1 hy1); omega
    · exact hCutInj v₁ (hMemXOfNotYZ_R v₁ h1 hy1) v₂ (hMemXOfNotYZ_R v₂ h2 hy2) hEq
  obtain ⟨L, hLM⟩ := hBuildL v0 m1 cm_l hCmLEven hCmLLt hCmLInj
  obtain ⟨Rnet, hRM⟩ := hBuildR L.v1 L.m1 cm_r hCmREven
    (fun v hv => lt_of_lt_of_le (hCmRLt v hv) L.hm01) hCmRInj
  have hDisjV : Disjoint L.core.verts Rnet.core.verts :=
    Finset.disjoint_left.mpr fun u huL huR => by
      have h1 := (Finset.mem_Ico.mp (L.hVSub huL)).2
      have h2 := (Finset.mem_Ico.mp (Rnet.hVSub huR)).1; omega
  have hIntL_disj_R : Disjoint (L.core.modes \ L.core.boundary) Rnet.core.modes :=
    Finset.disjoint_left.mpr fun e heL heR => by
      obtain ⟨heLM, heLNB⟩ := Finset.mem_sdiff.mp heL
      cases e with
      | inl p =>
          exact hDisjLR p.1 (L.hInlM p heLM).1 (Rnet.hInlM p heR).1
      | inr n =>
          rcases L.hInrM n heLM with ⟨v, hv, rfl⟩ | hnL
          · exact heLNB (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
          · rcases Rnet.hInrM n heR with ⟨v, hv, rfl⟩ | hnR
            · have := (Finset.mem_Ico.mp hnL).1; have := hCmRLt v hv; omega
            · have := (Finset.mem_Ico.mp hnL).2; have := (Finset.mem_Ico.mp hnR).1; omega
  have hIntR_disj_L : Disjoint (Rnet.core.modes \ Rnet.core.boundary) L.core.modes :=
    Finset.disjoint_left.mpr fun e heR heL => by
      obtain ⟨heRM, heRNB⟩ := Finset.mem_sdiff.mp heR
      cases e with
      | inl p =>
          exact hDisjLR p.1 (L.hInlM p heL).1 (Rnet.hInlM p heRM).1
      | inr n =>
          rcases Rnet.hInrM n heRM with ⟨v, hv, rfl⟩ | hnR
          · exact heRNB (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
          · rcases L.hInrM n heL with ⟨v, hv, rfl⟩ | hnL
            · have := (Finset.mem_Ico.mp hnR).1; have := hCmLLt v hv; have := L.hm01; omega
            · have := (Finset.mem_Ico.mp hnR).1; have := (Finset.mem_Ico.mp hnL).2; omega
  let shYZSet : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) := C_yz.image fun v => Sum.inr (shYZ v)
  let B_out : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
    (l.leaves ++ r.leaves).toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
    C_x.image (fun v => Sum.inr (cutMode v))
  have hBOutEq : B_out = (L.core.boundary ∪ Rnet.core.boundary) \ shYZSet := by
    rw [L.hB, Rnet.hB]
    ext e; simp only [B_out, shYZSet, List.toFinset_append, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro (⟨e', heL | heR, hMem⟩ | ⟨v, hvx, rfl⟩)
      · refine ⟨Or.inl (Or.inl ⟨e', heL, hMem⟩), fun ⟨_, _, hEq⟩ => ?_⟩
        obtain ⟨_, _, hEq2⟩ := Finset.mem_map.mp hMem; rw [← hEq2] at hEq; cases hEq
      · refine ⟨Or.inr (Or.inl ⟨e', heR, hMem⟩), fun ⟨_, _, hEq⟩ => ?_⟩
        obtain ⟨_, _, hEq2⟩ := Finset.mem_map.mp hMem; rw [← hEq2] at hEq; cases hEq
      · refine ⟨?_, fun ⟨u, _, hEq⟩ => ?_⟩
        · have hvP : v ∈ (C_x ∩ C_y) \ C_z ∪ (C_x ∩ C_z) \ C_y ∪ (C_x ∩ C_y ∩ C_z) := hPartX ▸ hvx
          have hnyz : v ∉ C_yz := fun hy => (Finset.mem_sdiff.mp hy).2 hvx
          rcases Finset.mem_union.mp hvP with h12 | h3
          · rcases Finset.mem_union.mp h12 with hxy | hxz
            · have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxy).1).2
              exact Or.inl (Or.inr ⟨v, hvy, congrArg Sum.inr (by dsimp only [cm_l]; simp [hnyz])⟩)
            · have hvz : v ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxz).1).2
              exact Or.inr (Or.inr ⟨v, hvz, congrArg Sum.inr (by dsimp only [cm_r]; simp [hnyz])⟩)
          · have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_inter.mp h3).1).2
            exact Or.inl (Or.inr ⟨v, hvy, congrArg Sum.inr (by dsimp only [cm_l]; simp [hnyz])⟩)
        · have := Sum.inr.inj hEq; have := hShGe u; have := hCutLt v hvx; omega
    · rintro ⟨(⟨e', heL, hMem⟩ | ⟨v, hvy, rfl⟩) | (⟨e', heR, hMem⟩ | ⟨v, hvz, rfl⟩), hNSh⟩
      · exact Or.inl ⟨e', Or.inl heL, hMem⟩
      · by_cases hyz : v ∈ C_yz
        · exfalso; apply hNSh; exact ⟨v, hyz, congrArg Sum.inr (by dsimp only [cm_l]; simp [hyz])⟩
        · exact Or.inr ⟨v, hMemXOfNotYZ_L v hvy hyz,
            congrArg Sum.inr (by dsimp only [cm_l]; simp [hyz])⟩
      · exact Or.inl ⟨e', Or.inr heR, hMem⟩
      · by_cases hyz : v ∈ C_yz
        · exfalso; apply hNSh; exact ⟨v, hyz, congrArg Sum.inr (by dsimp only [cm_r]; simp [hyz])⟩
        · exact Or.inr ⟨v, hMemXOfNotYZ_R v hvz hyz,
            congrArg Sum.inr (by dsimp only [cm_r]; simp [hyz])⟩
  let core := disjointUnionCore L.core Rnet.core hDisjV
    ((L.core.boundary ∪ Rnet.core.boundary) \ shYZSet) Finset.sdiff_subset
  have hBcore : core.boundary =
      (BTree.node l r).leaves.toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
      (cutBoundary P (BTree.node l r).leaves).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
    change (L.core.boundary ∪ Rnet.core.boundary) \ shYZSet = _; exact hBOutEq.symm
  have hLoopEval := homSubNet_merge_zeroMM_eval P hq1 hd1 l r hDisjLR v0 m1 cutMode shYZ cm_l cm_r
    hShEven hShInj (fun _ => rfl) (fun _ => rfl) hCmLInj hCmRInj hMemXOfNotYZ_L hMemXOfNotYZ_R
    L Rnet hDisjV hIntL_disj_R hIntR_disj_L hBcore
  refine ⟨{
    core := core
    hB := hBcore
    v1 := Rnet.v1
    m1 := Rnet.m1
    T_core := .node L.T_core Rnet.T_core
    M_int := M_cap
    hv01 := le_trans L.hv01 Rnet.hv01
    hm01 := le_trans hm0Le (le_trans L.hm01 Rnet.hm01)
    hMIntPos := hMCapPos
    hMIntSq := hMCapSq
    hVSub := fun u hu => by
      rcases Finset.mem_union.mp hu with huL | huR
      · have h1 := Finset.mem_Ico.mp (L.hVSub huL); exact Finset.mem_Ico.mpr ⟨h1.1, lt_of_lt_of_le h1.2 Rnet.hv01⟩
      · have h2 := Finset.mem_Ico.mp (Rnet.hVSub huR); exact Finset.mem_Ico.mpr ⟨le_trans L.hv01 h2.1, h2.2⟩
    hInrM := fun n hn => by
      rcases Finset.mem_union.mp hn with hnL | hnR
      · rcases L.hInrM n hnL with ⟨v, hv, rfl⟩ | hnI
        · dsimp only [cm_l]; split_ifs with hyz
          · exact Or.inr (Finset.mem_Ico.mpr ⟨hShGe v, lt_of_lt_of_le (hShLt v) (le_trans L.hm01 Rnet.hm01)⟩)
          · exact Or.inl ⟨v, hMemXOfNotYZ_L v hv hyz, rfl⟩
        · have h1 := Finset.mem_Ico.mp hnI
          exact Or.inr (Finset.mem_Ico.mpr ⟨le_trans hm0Le h1.1, lt_of_lt_of_le h1.2 Rnet.hm01⟩)
      · rcases Rnet.hInrM n hnR with ⟨v, hv, rfl⟩ | hnI
        · dsimp only [cm_r]; split_ifs with hyz
          · exact Or.inr (Finset.mem_Ico.mpr ⟨hShGe v, lt_of_lt_of_le (hShLt v) (le_trans L.hm01 Rnet.hm01)⟩)
          · exact Or.inl ⟨v, hMemXOfNotYZ_R v hv hyz, rfl⟩
        · have h2 := Finset.mem_Ico.mp hnI
          exact Or.inr (Finset.mem_Ico.mpr ⟨le_trans hm0Le (le_trans L.hm01 h2.1), h2.2⟩)
    hInlM := fun p hp => by
      rcases Finset.mem_union.mp hp with hpL | hpR
      · have h1 := L.hInlM p hpL; exact ⟨List.mem_append_left _ h1.1, h1.2⟩
      · have h2 := Rnet.hInlM p hpR; exact ⟨List.mem_append_right _ h2.1, h2.2⟩
    hLoop := hLoopEval.1
    hEval := hLoopEval.2
    hTNd := by
      simp only [BTree.leaves, List.nodup_append]
      refine ⟨L.hTNd, Rnet.hTNd, fun x hxL y hxR hEq => ?_⟩
      subst hEq
      have hx1 := L.hTL ▸ List.mem_toFinset.mpr hxL
      have hx2 := Rnet.hTL ▸ List.mem_toFinset.mpr hxR
      rcases Finset.mem_union.mp hx1 with h1 | h1 <;> rcases Finset.mem_union.mp hx2 with h2 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨u', hu', hEq⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp hDisjV hu (Sum.inl.inj hEq ▸ hu')
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2; cases hEq
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2; cases hEq
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e', he', hEq⟩ := Finset.mem_image.mp h2
        exact hDisjLR e (List.mem_toFinset.mp he) (Sum.inr.inj hEq ▸ List.mem_toFinset.mp he')
    hTL := by
      ext x
      simp only [BTree.leaves, List.toFinset_append, L.hTL, Rnet.hTL, core, disjointUnionCore,
        Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_append]
      constructor
      · rintro ((⟨z, hz, rfl⟩ | ⟨e, he, rfl⟩) | (⟨z, hz, rfl⟩ | ⟨e, he, rfl⟩))
        · exact Or.inl ⟨z, Or.inl hz, rfl⟩
        · exact Or.inr ⟨e, Or.inl he, rfl⟩
        · exact Or.inl ⟨z, Or.inr hz, rfl⟩
        · exact Or.inr ⟨e, Or.inr he, rfl⟩
      · rintro (⟨z, hzL | hzR, rfl⟩ | ⟨e, heL | heR, rfl⟩)
        · exact Or.inl (Or.inl ⟨z, hzL, rfl⟩)
        · exact Or.inr (Or.inl ⟨z, hzR, rfl⟩)
        · exact Or.inl (Or.inr ⟨e, heL, rfl⟩)
        · exact Or.inr (Or.inr ⟨e, heR, rfl⟩)
    hCost := fun D sockId sockSet hS hC hSInj hDisjSC hCNS hSS hBA hIC =>
      homSubNet_merge_zeroMM_cost P hq1 hd1 l r hDisjLR v0 m0 m1 cap M_cap cutMode shYZ cm_l cm_r
        hm0Le hShGe hCutLt (fun _ => rfl) (fun _ => rfl) hCmLEven hCmREven hMemXOfNotYZ_L hMemXOfNotYZ_R
        hPartX hCapCard hPowLeMCap L Rnet hLM hRM hDisjV hIntL_disj_R hIntR_disj_L shYZSet
        D sockId sockSet hS hC hSInj hDisjSC hCNS hSS hBA hIC },
    le_rfl⟩

/-- Leaf `HomSubNet` witness with explicit `M_int = 1`. -/
private theorem homSubNet_of_leaf_unit {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d) (w : Nat) (e : Fin P.numE) (v0 m0 : Nat)
    (cutMode : Fin P.numV → Nat)
    (hCutEven : ∀ v ∈ (cutBoundary P [e]).toFinset, cutMode v % 2 = 0)
    (hCutLt : ∀ v ∈ (cutBoundary P [e]).toFinset, cutMode v < m0) :
    ∃ S : HomSubNet (R := R) P (by omega : 1 ≤ q) (by nlinarith : 1 ≤ d) w (.leaf e) v0 m0 cutMode,
      S.M_int = 1 := by
  have hd1 : 1 ≤ d := by nlinarith
  obtain ⟨core, hB, v1, m1, T_core, hv01, hm01, hVSub, hInrM, hInlM, hLoop, hEval, hTNd, hTL, hCost⟩ :=
    homSubNet_leaf (R := R) P hq hd e v0 m0 cutMode hCutEven hCutLt
  have hSockEq : (BTree.leaf e).leaves.toFinset.biUnion (fun e' => embedModes (homEdgeSocket P e')) =
      embedModes (homEdgeSocket P e) := by simp [BTree.leaves]
  have hB' : core.boundary = (BTree.leaf e).leaves.toFinset.biUnion (fun e' => embedModes (homEdgeSocket P e')) ∪
      (cutBoundary P (BTree.leaf e).leaves).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
    rw [hSockEq]; exact hB
  refine ⟨{
    core := core
    hB := hB'
    v1 := v1
    m1 := m1
    T_core := T_core
    M_int := 1
    hv01 := hv01
    hm01 := hm01
    hMIntPos := le_rfl
    hMIntSq := by simpa using Nat.one_le_pow w d hd1
    hVSub := hVSub
    hInrM := hInrM
    hInlM := fun p hp => by obtain ⟨rfl, hi⟩ := hInlM p hp; exact ⟨List.mem_singleton_self _, hi⟩
    hLoop := hLoop
    hEval := fun i => by
      rw [hEval i]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; apply h2; refine ⟨?_, ?_⟩
        · intro e₁ he1 e₂ he2 v _ _
          have he1' : e₁ = e := List.mem_singleton.mp he1
          have he2' : e₂ = e := List.mem_singleton.mp he2
          subst he1'; subst he2'; rfl
        · intro e' he' v _ hvc
          have heEq : e' = e := List.mem_singleton.mp he'
          subst heEq; exact h1 v hvc
      · exfalso; apply h1; intro v hvc
        have hIncV : P.inc e v = true := by
          obtain ⟨⟨e', he', hi'⟩, _⟩ := (mem_cutBoundary_iff P [e] v).mp (List.mem_toFinset.mp hvc)
          rw [List.mem_singleton.mp he'] at hi'; exact hi'
        exact h3.2 e (List.mem_singleton_self e) v hIncV hvc
      · rfl
    hTNd := hTNd
    hTL := by simpa [BTree.leaves] using hTL
    hCost := fun D sockId sockSet hS hC _ hDisj hCNS hSS hBA hIC => by
      have hImgEq : ([e] : List (Fin P.numE)).toFinset.image sockId = {sockId e} := by simp
      exact hCost D sockId sockSet (hS e List.mem_cons_self) hC (hDisj e List.mem_cons_self)
        hCNS (hSS e List.mem_cons_self)
        (fun v hvc => by simpa [BTree.leaves, hImgEq] using hBA v hvc)
        (fun m hm hnc => by simpa [BTree.leaves, hImgEq] using hIC m hm hnc)
  }, rfl⟩

/-- Builds a left-comb `BTree` and `HomSubNet` over any nonempty duplicate-free edge list `es`
whose incident vertices all lie inside a set `V_cap` of size `≤ cap`, achieving
`M_int ≤ M_cap`. -/
private theorem homSubNet_of_edgeList {R : Type} [CommRing R] (P : FiniteHypergraph) {q d w : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d) (V_cap : Finset (Fin P.numV)) (cap M_cap : Nat)
    (hVCard : V_cap.card ≤ cap) (hMCapPos : 1 ≤ M_cap) (hPowLeMCap : q ^ cap ≤ M_cap)
    (hMCapSq : M_cap * M_cap ≤ d ^ w) :
    let hq1 : 1 ≤ q := by omega
    let hd1 : 1 ≤ d := by nlinarith
    ∀ (es : List (Fin P.numE)), es ≠ [] → es.Nodup →
      (∀ e ∈ es, ∀ v : Fin P.numV, P.inc e v = true → v ∈ V_cap) →
      ∃ t : BTree (Fin P.numE), t.leaves = es ∧
        ∀ (v0 m0 : Nat) (cutMode : Fin P.numV → Nat),
          (∀ v ∈ (cutBoundary P es).toFinset, cutMode v % 2 = 0) →
          (∀ v ∈ (cutBoundary P es).toFinset, cutMode v < m0) →
          (∀ v₁ ∈ (cutBoundary P es).toFinset, ∀ v₂ ∈ (cutBoundary P es).toFinset,
            cutMode v₁ = cutMode v₂ → v₁ = v₂) →
          ∃ S : HomSubNet (R := R) P hq1 hd1 w t v0 m0 cutMode, S.M_int ≤ M_cap := by
  intro hq1 hd1 es
  induction es with
  | nil => intro hne; exact False.elim (hne rfl)
  | cons e tl ih =>
      intro _ hNd hIncCap
      cases tl with
      | nil =>
          refine ⟨.leaf e, rfl, fun v0 m0 cutMode hEv hLt _ => ?_⟩
          obtain ⟨S, hSM⟩ := homSubNet_of_leaf_unit (R := R) P hq hd w e v0 m0 cutMode hEv hLt
          exact ⟨S, hSM.symm ▸ hMCapPos⟩
      | cons e2 tl2 =>
          have hNdCons := List.nodup_cons.mp hNd
          obtain ⟨tR, htR, hBuildR⟩ := ih (List.cons_ne_nil e2 tl2) hNdCons.2
            (fun e' he' => hIncCap e' (List.mem_cons_of_mem e he'))
          refine ⟨.node (.leaf e) tR, by simp [BTree.leaves, htR],
            fun v0 m0 cutMode hEv hLt hInj => ?_⟩
          have hLeavesEq : (BTree.leaf e).leaves ++ tR.leaves = e :: e2 :: tl2 := by
            simp [BTree.leaves, htR]
          have hSubCap : (cutBoundary P (BTree.leaf e).leaves).toFinset ∪
              (cutBoundary P tR.leaves).toFinset ⊆ V_cap := by
            intro v hv; rcases Finset.mem_union.mp hv with h1 | h2
            · obtain ⟨⟨e', he', hi'⟩, _⟩ := (mem_cutBoundary_iff P [e] v).mp (List.mem_toFinset.mp h1)
              rw [List.mem_singleton.mp he'] at hi'
              exact hIncCap e List.mem_cons_self v hi'
            · rw [htR] at h2
              obtain ⟨⟨e', he', hi'⟩, _⟩ := (mem_cutBoundary_iff P (e2 :: tl2) v).mp (List.mem_toFinset.mp h2)
              exact hIncCap e' (List.mem_cons_of_mem e he') v hi'
          exact homSubNet_merge_zeroMM P hq1 hd hd1 (.leaf e) tR
            (fun e' h1 h2 => by
              rw [BTree.leaves, List.mem_singleton] at h1; subst h1
              exact hNdCons.1 (htR ▸ h2))
            v0 m0 cap M_cap cutMode
            (hLeavesEq.symm ▸ hEv) (hLeavesEq.symm ▸ hLt) (hLeavesEq.symm ▸ hInj)
            (le_trans (Finset.card_le_card hSubCap) hVCard) hMCapPos hPowLeMCap hMCapSq
            (fun v_l m_l cm_l hEvL hLtL _ => by
              obtain ⟨S, hSM⟩ := homSubNet_of_leaf_unit (R := R) P hq hd w e v_l m_l cm_l hEvL hLtL
              exact ⟨S, hSM.symm ▸ hMCapPos⟩)
            (fun v_r m_r cm_r hEvR hLtR hInjR =>
              hBuildR v_r m_r cm_r (htR ▸ hEvR) (htR ▸ hLtR) (htR ▸ hInjR))

/-! ## Section 3: Parametric Nešetřil–Poljak Clique MM Merge & `arXiv Lemma 5.11` -/

/-- `btreeMap` commutes with `foldLeftBTree.foldLeftBTreeAux`. -/
private theorem btreeMap_foldLeftBTreeAux {α β : Type} (f : α → β) (acc : BTree α) (xs : List α) :
    btreeMap f (foldLeftBTree.foldLeftBTreeAux acc xs) =
      foldLeftBTree.foldLeftBTreeAux (btreeMap f acc) (xs.map f) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
      simp only [foldLeftBTree.foldLeftBTreeAux, List.map_cons, ih]
      rfl

/-- Staged cost verification helper (`Stages A–D`) for `homSubNet_merge_cliqueMM`, isolated to
keep elaboration fast and well within default heartbeats. -/
private theorem homSubNet_merge_cliqueMM_cost {R : Type} [CommRing R] {q d s u : Nat}
    (hq1 : 1 ≤ q) (hd : q * q ≤ d) (hd1 : 1 ≤ d)
    (l r : BTree (Fin (completeGraphHypergraph (3 * s + u)).numE))
    (hDisjLR : ∀ e, e ∈ l.leaves → e ∈ r.leaves → False)
    (hCy : (cutBoundary (completeGraphHypergraph (3 * s + u)) l.leaves).toFinset =
      Finset.univ.filter fun v : Fin (completeGraphHypergraph (3 * s + u)).numV => v.1 < 2 * s ∨ 3 * s ≤ v.1)
    (hCz : (cutBoundary (completeGraphHypergraph (3 * s + u)) r.leaves).toFinset =
      Finset.univ.filter fun v : Fin (completeGraphHypergraph (3 * s + u)).numV => s ≤ v.1 ∧ v.1 < 3 * s)
    (hCx : (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset =
      Finset.univ.filter fun v : Fin (completeGraphHypergraph (3 * s + u)).numV => v.1 < s ∨ 2 * s ≤ v.1)
    (v0 m0 : Nat) (cutMode : Fin (completeGraphHypergraph (3 * s + u)).numV → Nat)
    (hCutEven : ∀ v ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset,
      cutMode v % 2 = 0)
    (hCutLt : ∀ v ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset,
      cutMode v < m0)
    (L : HomSubNet (R := R) (completeGraphHypergraph (3 * s + u)) hq1 hd1 (2 * s + u) l
      (v0 + 3 * s) (2 * (m0 + 5 * s))
      (fun v => if h1 : v.1 < s then 2 * (m0 + v.1)
        else if h2 : v.1 < 2 * s then 2 * (m0 + s + (v.1 - s)) else cutMode v))
    (Rnet : HomSubNet (R := R) (completeGraphHypergraph (3 * s + u)) hq1 hd1 (2 * s + u) r L.v1 L.m1
      (fun v => if h1 : s ≤ v.1 ∧ v.1 < 2 * s then 2 * (m0 + 2 * s + (v.1 - s))
        else if h2 : 2 * s ≤ v.1 ∧ v.1 < 3 * s then 2 * (m0 + 3 * s + (v.1 - 2 * s)) else cutMode v))
    (hLM : L.M_int ≤ d ^ s * q ^ u) (hRM : Rnet.M_int ≤ d ^ s * q ^ u)
    (core_mm : HyperTensorNet R ((homModeTyping (completeGraphHypergraph (3 * s + u)) q hq1).extendNat
      (homAuxLen q d) (homAuxLen_pos hq1 hd1)))
    (hBMM : core_mm.boundary = Finset.univ.biUnion fun i : Fin s =>
      ({Sum.inr (2 * (m0 + i.1)), Sum.inr (2 * (m0 + s + i.1)), Sum.inr (2 * (m0 + 2 * s + i.1)),
        Sum.inr (2 * (m0 + 3 * s + i.1)),
        Sum.inr (cutMode ⟨i.1, by change i.1 < 3 * s + u; have := i.2; omega⟩),
        Sum.inr (cutMode ⟨2 * s + i.1, by change 2 * s + i.1 < 3 * s + u; have := i.2; omega⟩)} :
        Finset ((Fin (completeGraphHypergraph (3 * s + u)).numE ×
          Fin (completeGraphHypergraph (3 * s + u)).numV) ⊕ Nat)))
    (hVMM : core_mm.verts = Finset.Ico v0 (v0 + 3 * s))
    (hMMM : core_mm.modes = core_mm.boundary ∪
      Finset.univ.image (fun i : Fin s => Sum.inr (2 * (m0 + 4 * s + i.1) + 1)))
    (hIncMM : ∀ i : Fin s,
      core_mm.inc (v0 + 3 * i.1) =
        {Sum.inr (2 * (m0 + i.1)), Sum.inr (2 * (m0 + s + i.1)),
          Sum.inr (2 * (m0 + 4 * s + i.1) + 1)} ∧
      core_mm.inc (v0 + 3 * i.1 + 1) =
        {Sum.inr (2 * (m0 + 2 * s + i.1)), Sum.inr (2 * (m0 + 3 * s + i.1)),
          Sum.inr (2 * (m0 + 4 * s + i.1) + 1)} ∧
      core_mm.inc (v0 + 3 * i.1 + 2) =
        {Sum.inr (cutMode ⟨i.1, by change i.1 < 3 * s + u; have := i.2; omega⟩),
          Sum.inr (cutMode ⟨2 * s + i.1, by change 2 * s + i.1 < 3 * s + u; have := i.2; omega⟩),
          Sum.inr (2 * (m0 + 4 * s + i.1) + 1)})
    (hDisjV_LR : Disjoint L.core.verts Rnet.core.verts)
    (hIntL_R : Disjoint (L.core.modes \ L.core.boundary) Rnet.core.modes)
    (hIntR_L : Disjoint (Rnet.core.modes \ Rnet.core.boundary) L.core.modes)
    (hDisjV_Core : Disjoint
      (disjointUnionCore L.core Rnet.core hDisjV_LR
        (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl).verts core_mm.verts)
    (hIntLR0_MM : Disjoint
      ((disjointUnionCore L.core Rnet.core hDisjV_LR
        (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl).modes \
       (disjointUnionCore L.core Rnet.core hDisjV_LR
        (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl).boundary) core_mm.modes)
    (B_out : Finset ((Fin (completeGraphHypergraph (3 * s + u)).numE ×
      Fin (completeGraphHypergraph (3 * s + u)).numV) ⊕ Nat))
    (hBxSub : B_out ⊆
      (disjointUnionCore L.core Rnet.core hDisjV_LR
        (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl).boundary ∪ core_mm.boundary)
    (T_core : BTree (Nat ⊕ Fin (completeGraphHypergraph (3 * s + u)).numE))
    (hT_eq : T_core = foldLeftBTree.foldLeftBTreeAux
      (.node (foldLeftBTree.foldLeftBTreeAux L.T_core ((List.finRange s).map fun i => Sum.inl (v0 + 3 * i.1)))
             (foldLeftBTree.foldLeftBTreeAux Rnet.T_core ((List.finRange s).map fun i => Sum.inl (v0 + 3 * i.1 + 1))))
      ((List.finRange s).map fun i => Sum.inl (v0 + 3 * i.1 + 2)))
    (hTL_eq : T_core.leaves.toFinset =
      (disjointUnionCore
        (disjointUnionCore L.core Rnet.core hDisjV_LR
          (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl)
        core_mm hDisjV_Core B_out hBxSub).verts.image Sum.inl ∪ (l.leaves ++ r.leaves).toFinset.image Sum.inr)
    (D : HyperTensorNet R ((homModeTyping (completeGraphHypergraph (3 * s + u)) q hq1).extendNat
      (homAuxLen q d) (homAuxLen_pos hq1 hd1)))
    (sockId : Fin (completeGraphHypergraph (3 * s + u)).numE → Nat) (sockSet : Finset Nat)
    (hS : ∀ e ∈ l.leaves ++ r.leaves, sockId e ∈ D.verts ∧
      D.inc (sockId e) = embedModes (homEdgeSocket (completeGraphHypergraph (3 * s + u)) e))
    (hC : ∀ z ∈ (disjointUnionCore
        (disjointUnionCore L.core Rnet.core hDisjV_LR
          (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl)
        core_mm hDisjV_Core B_out hBxSub).verts,
      z ∈ D.verts ∧ D.inc z = (disjointUnionCore
        (disjointUnionCore L.core Rnet.core hDisjV_LR
          (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl)
        core_mm hDisjV_Core B_out hBxSub).inc z)
    (hSInj : ∀ e₁ ∈ l.leaves ++ r.leaves, ∀ e₂ ∈ l.leaves ++ r.leaves, sockId e₁ = sockId e₂ → e₁ = e₂)
    (hDisjSC : ∀ e ∈ l.leaves ++ r.leaves,
      ∀ z ∈ (disjointUnionCore
        (disjointUnionCore L.core Rnet.core hDisjV_LR
          (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl)
        core_mm hDisjV_Core B_out hBxSub).verts, sockId e ≠ z)
    (hCNS : ∀ z ∈ (disjointUnionCore
        (disjointUnionCore L.core Rnet.core hDisjV_LR
          (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl)
        core_mm hDisjV_Core B_out hBxSub).verts, z ∉ sockSet)
    (hSS : ∀ e ∈ l.leaves ++ r.leaves, sockId e ∈ sockSet)
    (hBA : ∀ v ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset,
      Sum.inr (cutMode v) ∈ D.boundary ∨
      ∃ z ∈ D.verts \ ((disjointUnionCore
        (disjointUnionCore L.core Rnet.core hDisjV_LR
          (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl)
        core_mm hDisjV_Core B_out hBxSub).verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId),
        Sum.inr (cutMode v) ∈ D.inc z)
    (hIC : ∀ m0m ∈ (disjointUnionCore
        (disjointUnionCore L.core Rnet.core hDisjV_LR
          (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl)
        core_mm hDisjV_Core B_out hBxSub).modes,
      m0m ∉ (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset.image
        (fun v => (Sum.inr (cutMode v) :
          (Fin (completeGraphHypergraph (3 * s + u)).numE ×
            Fin (completeGraphHypergraph (3 * s + u)).numV) ⊕ Nat)) →
      m0m ∉ D.boundary ∧
      ∀ z ∈ D.verts \ ((disjointUnionCore
        (disjointUnionCore L.core Rnet.core hDisjV_LR
          (L.core.boundary ∪ Rnet.core.boundary) Finset.Subset.rfl)
        core_mm hDisjV_Core B_out hBxSub).verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId), m0m ∉ D.inc z) :
    let P := completeGraphHypergraph (3 * s + u)
    let T_D := btreeMap (Sum.elim id sockId) T_core
    D.subBoundary (leafSet T_D) =
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) ∧
    D.amortizedCost sockSet T_D ≤
      max (Finset.univ.sup fun e' : Fin P.numE => q ^ (P.incVerts e').length) (d ^ s * q ^ u) ∧
    D.treeCost T_D ≤
      d * max (Finset.univ.sup fun e' : Fin P.numE => q ^ (P.incVerts e').length) (d ^ s * q ^ u) := by
  intro P T_D
  let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
  let M_t := d ^ s * q ^ u
  let M_leaf := Finset.univ.sup fun e' : Fin P.numE => q ^ (P.incVerts e').length
  let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  let C_y := (cutBoundary P l.leaves).toFinset
  let C_z := (cutBoundary P r.leaves).toFinset
  let vx : Fin s → Fin P.numV := fun i => ⟨i.1, by have := i.2; change i.1 < 3 * s + u; omega⟩
  let vz : Fin s → Fin P.numV := fun i => ⟨2 * s + i.1, by have := i.2; change 2 * s + i.1 < 3 * s + u; omega⟩
  let xLM : Fin s → Nat := fun i => 2 * (m0 + i.1)
  let yLM : Fin s → Nat := fun i => 2 * (m0 + s + i.1)
  let yRM : Fin s → Nat := fun i => 2 * (m0 + 2 * s + i.1)
  let zRM : Fin s → Nat := fun i => 2 * (m0 + 3 * s + i.1)
  let rM : Fin s → Nat := fun i => 2 * (m0 + 4 * s + i.1) + 1
  let m1 := 2 * (m0 + 5 * s)
  let αV : Fin s → Nat := fun i => v0 + 3 * i.1
  let βV : Fin s → Nat := fun i => v0 + 3 * i.1 + 1
  let γV : Fin s → Nat := fun i => v0 + 3 * i.1 + 2
  let cm_l : Fin P.numV → Nat := fun v =>
    if h1 : v.1 < s then xLM ⟨v.1, h1⟩
    else if h2 : v.1 < 2 * s then yLM ⟨v.1 - s, by omega⟩
    else cutMode v
  let cm_r : Fin P.numV → Nat := fun v =>
    if h1 : s ≤ v.1 ∧ v.1 < 2 * s then yRM ⟨v.1 - s, by omega⟩
    else if h2 : 2 * s ≤ v.1 ∧ v.1 < 3 * s then zRM ⟨v.1 - 2 * s, by omega⟩
    else cutMode v
  let B_lr0 := L.core.boundary ∪ Rnet.core.boundary
  let core_lr0 := disjointUnionCore L.core Rnet.core hDisjV_LR B_lr0 Finset.Subset.rfl
  let core := disjointUnionCore core_lr0 core_mm hDisjV_Core B_out hBxSub
  have hSplitEven : ∀ i : Fin s, xLM i % 2 = 0 ∧ yLM i % 2 = 0 ∧ yRM i % 2 = 0 ∧ zRM i % 2 = 0 :=
    fun i => by dsimp only [xLM, yLM, yRM, zRM]; omega
  have hSplitGe : ∀ i : Fin s, m0 ≤ xLM i ∧ m0 ≤ yLM i ∧ m0 ≤ yRM i ∧ m0 ≤ zRM i :=
    fun i => by dsimp only [xLM, yLM, yRM, zRM]; omega
  have hSplitLt : ∀ i : Fin s, xLM i < m1 ∧ yLM i < m1 ∧ yRM i < m1 ∧ zRM i < m1 ∧ rM i < m1 :=
    fun i => by dsimp only [xLM, yLM, yRM, zRM, rM, m1]; have := i.2; omega
  have hSplitInj : Function.Injective xLM ∧ Function.Injective yLM ∧
      Function.Injective yRM ∧ Function.Injective zRM :=
    ⟨fun _ _ h => Fin.ext (by dsimp only [xLM] at h; omega),
     fun _ _ h => Fin.ext (by dsimp only [yLM] at h; omega),
     fun _ _ h => Fin.ext (by dsimp only [yRM] at h; omega),
     fun _ _ h => Fin.ext (by dsimp only [zRM] at h; omega)⟩
  have hSplitDisj : ∀ i j : Fin s,
      xLM i ≠ yLM j ∧ xLM i ≠ yRM j ∧ xLM i ≠ zRM j ∧
      yLM i ≠ yRM j ∧ yLM i ≠ zRM j ∧ yRM i ≠ zRM j :=
    fun i j => by dsimp only [xLM, yLM, yRM, zRM]; have := i.2; have := j.2; omega
  have hCx' : C_x = Finset.univ.filter fun v : Fin P.numV => v.1 < s ∨ 2 * s ≤ v.1 := hCx
  have hCy' : C_y = Finset.univ.filter fun v : Fin P.numV => v.1 < 2 * s ∨ 3 * s ≤ v.1 := hCy
  have hCz' : C_z = Finset.univ.filter fun v : Fin P.numV => s ≤ v.1 ∧ v.1 < 3 * s := hCz
  have hvxMem : ∀ i : Fin s, vx i ∈ C_x := fun i =>
    hCx'.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl i.2⟩
  have hvzMem : ∀ i : Fin s, vz i ∈ C_x := fun i =>
    hCx'.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only [vz]; omega)⟩
  have hArithAB : ∀ j, j ≤ s → d ^ j * q ^ (2 * (s - j) + u) ≤ M_t := fun j hj => by
    dsimp only [M_t]; rw [Nat.pow_add, Nat.pow_mul]
    calc d ^ j * ((q ^ 2) ^ (s - j) * q ^ u)
        ≤ d ^ j * (d ^ (s - j) * q ^ u) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by simpa [sq] using hd) _))
      _ = d ^ (j + (s - j)) * q ^ u := by rw [Nat.pow_add]; ring
      _ = d ^ s * q ^ u := by rw [show j + (s - j) = s by omega]
  have hArithB0 : ∀ j, j ≤ s → d ^ j * q ^ (2 * (s - j) + 0) ≤ M_t := fun j hj =>
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (by omega))) (hArithAB j hj)
  have hArithD : ∀ j, j ≤ s → d ^ (s - j) * q ^ (2 * j + u) ≤ M_t := fun j hj => by
    dsimp only [M_t]; rw [Nat.pow_add, Nat.pow_mul]
    calc d ^ (s - j) * ((q ^ 2) ^ j * q ^ u)
        ≤ d ^ (s - j) * (d ^ j * q ^ u) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by simpa [sq] using hd) _))
      _ = d ^ ((s - j) + j) * q ^ u := by rw [Nat.pow_add]; ring
      _ = d ^ s * q ^ u := by rw [show (s - j) + j = s by omega]
  let TL := btreeMap (Sum.elim id sockId) L.T_core
  let TR := btreeMap (Sum.elim id sockId) Rnet.T_core
  have hLeafL : leafSet TL = L.core.verts ∪ l.leaves.toFinset.image sockId := by
    ext x; simp only [leafSet, TL, btreeMap_leaves, List.mem_toFinset, List.mem_map, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases Finset.mem_union.mp (L.hTL ▸ List.mem_toFinset.mpr ha) with h1 | h2
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl hz
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr ⟨e, List.mem_toFinset.mp he, rfl⟩
    · rintro (hz | ⟨e, he, rfl⟩)
      · exact ⟨Sum.inl x, List.mem_toFinset.mp
          (L.hTL.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)), rfl⟩
      · exact ⟨Sum.inr e, List.mem_toFinset.mp (L.hTL.symm ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he))), rfl⟩
  have hLeafR : leafSet TR = Rnet.core.verts ∪ r.leaves.toFinset.image sockId := by
    ext x; simp only [leafSet, TR, btreeMap_leaves, List.mem_toFinset, List.mem_map, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases Finset.mem_union.mp (Rnet.hTL ▸ List.mem_toFinset.mpr ha) with h1 | h2
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl hz
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr ⟨e, List.mem_toFinset.mp he, rfl⟩
    · rintro (hz | ⟨e, he, rfl⟩)
      · exact ⟨Sum.inl x, List.mem_toFinset.mp
          (Rnet.hTL.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)), rfl⟩
      · exact ⟨Sum.inr e, List.mem_toFinset.mp (Rnet.hTL.symm ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he))), rfl⟩
  have hIncD_L : ∀ z ∈ L.core.verts, D.inc z = L.core.inc z := fun z hz => by
    rw [(hC z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))).2,
      disjointUnionCore_inc_left core_lr0 core_mm hDisjV_Core B_out hBxSub (Finset.mem_union_left _ hz),
      disjointUnionCore_inc_left L.core Rnet.core hDisjV_LR B_lr0 Finset.Subset.rfl hz]
  have hIncD_R : ∀ z ∈ Rnet.core.verts, D.inc z = Rnet.core.inc z := fun z hz => by
    rw [(hC z (Finset.mem_union_left _ (Finset.mem_union_right _ hz))).2,
      disjointUnionCore_inc_left core_lr0 core_mm hDisjV_Core B_out hBxSub (Finset.mem_union_right _ hz),
      disjointUnionCore_inc_right L.core Rnet.core hDisjV_LR B_lr0 Finset.Subset.rfl hz]
  have hIncD_MM : ∀ z ∈ core_mm.verts, D.inc z = core_mm.inc z := fun z hz => by
    rw [(hC z (Finset.mem_union_right _ hz)).2,
      disjointUnionCore_inc_right core_lr0 core_mm hDisjV_Core B_out hBxSub hz]
  have hInrNotSock : ∀ (n : Nat) (e : Fin P.numE), e ∈ l.leaves ++ r.leaves →
      (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ D.inc (sockId e) := fun n e he h => by
    rw [(hS e he).2] at h; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h; cases hEq
  have hNotCutCx : ∀ n : Nat, m0 ≤ n →
      (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉
        C_x.image (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
    intro n hn hIm; obtain ⟨v, hvc, hEq⟩ := Finset.mem_image.mp hIm
    have := hCutLt v hvc; have := Sum.inr.inj hEq; omega
  have hDisjL_MM : Disjoint (leafSet TL) core_mm.verts := by
    rw [hLeafL]; refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun z hL hMM =>
        Finset.disjoint_left.mp hDisjV_Core (Finset.mem_union_left _ hL) hMM
    · refine Finset.disjoint_left.mpr fun z hIm hMM => ?_
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hIm
      exact hDisjSC e (List.mem_append_left _ (List.mem_toFinset.mp he)) _ (Finset.mem_union_right _ hMM) rfl
  have hDisjR_MM : Disjoint (leafSet TR) core_mm.verts := by
    rw [hLeafR]; refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun z hR hMM =>
        Finset.disjoint_left.mp hDisjV_Core (Finset.mem_union_right _ hR) hMM
    · refine Finset.disjoint_left.mpr fun z hIm hMM => ?_
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hIm
      exact hDisjSC e (List.mem_append_right _ (List.mem_toFinset.mp he)) _ (Finset.mem_union_right _ hMM) rfl
  have hCostL := L.hCost D sockId sockSet
    (fun e he => hS e (List.mem_append_left _ he))
    (fun z hz => ⟨(hC z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))).1, hIncD_L z hz⟩)
    (fun e1 h1 e2 h2 => hSInj e1 (List.mem_append_left _ h1) e2 (List.mem_append_left _ h2))
    (fun e he z hz => hDisjSC e (List.mem_append_left _ he) z (Finset.mem_union_left _ (Finset.mem_union_left _ hz)))
    (fun z hz => hCNS z (Finset.mem_union_left _ (Finset.mem_union_left _ hz)))
    (fun e he => hSS e (List.mem_append_left _ he))
    (fun v hvy => by
      have hv1 := (Finset.mem_filter.mp (hCy ▸ hvy)).2
      split_ifs with a1 a2
      · have hMem : αV ⟨v.1, a1⟩ ∈ core_mm.verts :=
          hVMM.symm ▸ Finset.mem_Ico.mpr ⟨by dsimp [αV]; omega, by dsimp [αV]; omega⟩
        refine Or.inr ⟨αV ⟨v.1, a1⟩, Finset.mem_sdiff.mpr ⟨(hC _ (Finset.mem_union_right _ hMem)).1,
          fun hIn => Finset.disjoint_left.mp hDisjL_MM (hLeafL.symm ▸ hIn) hMem⟩, ?_⟩
        rw [hIncD_MM _ hMem, (hIncMM ⟨v.1, a1⟩).1]; simp
      · have hMem : αV ⟨v.1 - s, by omega⟩ ∈ core_mm.verts :=
          hVMM.symm ▸ Finset.mem_Ico.mpr ⟨by dsimp [αV]; omega, by dsimp [αV]; omega⟩
        refine Or.inr ⟨αV ⟨v.1 - s, by omega⟩, Finset.mem_sdiff.mpr ⟨(hC _ (Finset.mem_union_right _ hMem)).1,
          fun hIn => Finset.disjoint_left.mp hDisjL_MM (hLeafL.symm ▸ hIn) hMem⟩, ?_⟩
        rw [hIncD_MM _ hMem, (hIncMM ⟨v.1 - s, by omega⟩).1]; simp
      · have hvc : v ∈ C_x := hCx'.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩
        rcases hBA v hvc with hDB | ⟨z, hzDiff, hzi⟩
        · exact Or.inl hDB
        · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzDiff).1, fun hIn => ?_⟩, hzi⟩
          apply (Finset.mem_sdiff.mp hzDiff).2
          rcases Finset.mem_union.mp hIn with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp he)))))
    (fun m hmL hNotB => by
      have hmC : m ∈ core.modes := Finset.mem_union_left _ (Finset.mem_union_left _ hmL)
      have hNotCx : m ∉ C_x.image (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
        intro hIm; obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp hIm
        rcases L.hInrM (cutMode v) hmL with ⟨w, hwy, hEq⟩ | hInI
        · exact hNotB (Finset.mem_image.mpr ⟨w, hwy, congrArg Sum.inr hEq⟩)
        · have := (Finset.mem_Ico.mp hInI).1; have := hCutLt v hvc; omega
      obtain ⟨hNB, hNoOut⟩ := hIC m hmC hNotCx
      refine ⟨hNB, fun z hzDiff hzi => ?_⟩
      obtain ⟨hzV, hzNL⟩ := Finset.mem_sdiff.mp hzDiff
      by_cases hzAll : z ∈ core.verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId
      · rcases Finset.mem_union.mp hzAll with hzCore | hzSock
        · rcases Finset.mem_union.mp hzCore with hzLR | hzMM
          · rcases Finset.mem_union.mp hzLR with hzL | hzR
            · exact hzNL (Finset.mem_union_left _ hzL)
            · rw [hIncD_R z hzR] at hzi
              have hmR := Rnet.core.inc_sub z hzR hzi
              have hmLB : m ∈ L.core.boundary := by
                by_contra hNLB; exact Finset.disjoint_left.mp hIntL_R (Finset.mem_sdiff.mpr ⟨hmL, hNLB⟩) hmR
              rw [L.hB] at hmLB; rcases Finset.mem_union.mp hmLB with hS' | hC'
              · obtain ⟨e, he, hIn⟩ := Finset.mem_biUnion.mp hS'
                obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hIn
                exact hDisjLR e (List.mem_toFinset.mp he) (((mem_homEdgeSocket P e p).mp hp).1 ▸ (Rnet.hInlM p hmR).1)
              · exact hNotB hC'
          · rw [hIncD_MM z hzMM] at hzi
            have hmMM := core_mm.inc_sub z hzMM hzi
            have hmLR0B : m ∈ core_lr0.boundary := by
              by_contra hNLB
              exact Finset.disjoint_left.mp hIntLR0_MM
                (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hmL, hNLB⟩) hmMM
            have hmLB : m ∈ L.core.boundary := by
              rcases Finset.mem_union.mp hmLR0B with h1 | h2
              · exact h1
              · by_contra hNLB
                exact Finset.disjoint_left.mp hIntL_R (Finset.mem_sdiff.mpr ⟨hmL, hNLB⟩) (Rnet.core.boundary_sub h2)
            rw [L.hB] at hmLB; rcases Finset.mem_union.mp hmLB with hS' | hC'
            · obtain ⟨e, he, hIn⟩ := Finset.mem_biUnion.mp hS'
              obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hIn
              rw [hMMM] at hmMM; rcases Finset.mem_union.mp hmMM with h1 | h2
              · rw [hBMM] at h1; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with h | h | h | h | h | h <;> cases h
              · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp h2; cases hEq
            · exact hNotB hC'
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzSock
          rcases List.mem_append.mp (List.mem_toFinset.mp he) with heL | heR
          · exact hzNL (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr heL)))
          · rw [(hS e (List.mem_append_right _ heR)).2] at hzi
            obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hzi
            exact hDisjLR e (((mem_homEdgeSocket P e p).mp hp).1 ▸ (L.hInlM p hmL).1) heR
      · exact hNoOut z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩) hzi)
  have hCostR := Rnet.hCost D sockId sockSet
    (fun e he => hS e (List.mem_append_right _ he))
    (fun z hz => ⟨(hC z (Finset.mem_union_left _ (Finset.mem_union_right _ hz))).1, hIncD_R z hz⟩)
    (fun e1 h1 e2 h2 => hSInj e1 (List.mem_append_right _ h1) e2 (List.mem_append_right _ h2))
    (fun e he z hz => hDisjSC e (List.mem_append_right _ he) z (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
    (fun z hz => hCNS z (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
    (fun e he => hSS e (List.mem_append_right _ he))
    (fun v hvz => by
      have hv1 := (Finset.mem_filter.mp (hCz ▸ hvz)).2
      split_ifs with a1 a2
      · have hMem : βV ⟨v.1 - s, by omega⟩ ∈ core_mm.verts :=
          hVMM.symm ▸ Finset.mem_Ico.mpr ⟨by dsimp [βV]; omega, by dsimp [βV]; omega⟩
        refine Or.inr ⟨βV ⟨v.1 - s, by omega⟩, Finset.mem_sdiff.mpr ⟨(hC _ (Finset.mem_union_right _ hMem)).1,
          fun hIn => Finset.disjoint_left.mp hDisjR_MM (hLeafR.symm ▸ hIn) hMem⟩, ?_⟩
        rw [hIncD_MM _ hMem, (hIncMM ⟨v.1 - s, by omega⟩).2.1]; simp
      · have hMem : βV ⟨v.1 - 2 * s, by omega⟩ ∈ core_mm.verts :=
          hVMM.symm ▸ Finset.mem_Ico.mpr ⟨by dsimp [βV]; omega, by dsimp [βV]; omega⟩
        refine Or.inr ⟨βV ⟨v.1 - 2 * s, by omega⟩, Finset.mem_sdiff.mpr ⟨(hC _ (Finset.mem_union_right _ hMem)).1,
          fun hIn => Finset.disjoint_left.mp hDisjR_MM (hLeafR.symm ▸ hIn) hMem⟩, ?_⟩
        rw [hIncD_MM _ hMem, (hIncMM ⟨v.1 - 2 * s, by omega⟩).2.1]; simp
      · omega)
    (fun m hmR hNotB => by
      have hmC : m ∈ core.modes := Finset.mem_union_left _ (Finset.mem_union_right _ hmR)
      have hNotCx : m ∉ C_x.image (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
        intro hIm; obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp hIm
        rcases Rnet.hInrM (cutMode v) hmR with ⟨w, hwz, hEq⟩ | hInI
        · exact hNotB (Finset.mem_image.mpr ⟨w, hwz, congrArg Sum.inr hEq⟩)
        · have := (Finset.mem_Ico.mp hInI).1; have := L.hm01; have := hCutLt v hvc; omega
      obtain ⟨hNB, hNoOut⟩ := hIC m hmC hNotCx
      refine ⟨hNB, fun z hzDiff hzi => ?_⟩
      obtain ⟨hzV, hzNR⟩ := Finset.mem_sdiff.mp hzDiff
      by_cases hzAll : z ∈ core.verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId
      · rcases Finset.mem_union.mp hzAll with hzCore | hzSock
        · rcases Finset.mem_union.mp hzCore with hzLR | hzMM
          · rcases Finset.mem_union.mp hzLR with hzL | hzR
            · rw [hIncD_L z hzL] at hzi
              have hmL := L.core.inc_sub z hzL hzi
              have hmRB : m ∈ Rnet.core.boundary := by
                by_contra hNRB; exact Finset.disjoint_left.mp hIntR_L (Finset.mem_sdiff.mpr ⟨hmR, hNRB⟩) hmL
              rw [Rnet.hB] at hmRB; rcases Finset.mem_union.mp hmRB with hS' | hC'
              · obtain ⟨e, he, hIn⟩ := Finset.mem_biUnion.mp hS'
                obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hIn
                exact hDisjLR e (((mem_homEdgeSocket P e p).mp hp).1 ▸ (L.hInlM p hmL).1) (List.mem_toFinset.mp he)
              · exact hNotB hC'
            · exact hzNR (Finset.mem_union_left _ hzR)
          · rw [hIncD_MM z hzMM] at hzi
            have hmMM := core_mm.inc_sub z hzMM hzi
            have hmLR0B : m ∈ core_lr0.boundary := by
              by_contra hNLB
              exact Finset.disjoint_left.mp hIntLR0_MM
                (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hmR, hNLB⟩) hmMM
            have hmRB : m ∈ Rnet.core.boundary := by
              rcases Finset.mem_union.mp hmLR0B with h1 | h2
              · by_contra hNRB
                exact Finset.disjoint_left.mp hIntR_L (Finset.mem_sdiff.mpr ⟨hmR, hNRB⟩) (L.core.boundary_sub h1)
              · exact h2
            rw [Rnet.hB] at hmRB; rcases Finset.mem_union.mp hmRB with hS' | hC'
            · obtain ⟨e, he, hIn⟩ := Finset.mem_biUnion.mp hS'
              obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hIn
              rw [hMMM] at hmMM; rcases Finset.mem_union.mp hmMM with h1 | h2
              · rw [hBMM] at h1; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with h | h | h | h | h | h <;> cases h
              · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp h2; cases hEq
            · exact hNotB hC'
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzSock
          rcases List.mem_append.mp (List.mem_toFinset.mp he) with heL | heR
          · rw [(hS e (List.mem_append_left _ heL)).2] at hzi
            obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hzi
            exact hDisjLR e heL (((mem_homEdgeSocket P e p).mp hp).1 ▸ (Rnet.hInlM p hmR).1)
          · exact hzNR (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr heR)))
      · exact hNoOut z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩) hzi)
  let U_modes : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
    (Finset.univ.filter fun v : Fin P.numV => 3 * s ≤ v.1).image
      (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))
  have hUCard : U_modes.card ≤ u := by
    have hSub : (Finset.univ.filter fun v : Fin P.numV => 3 * s ≤ v.1) ⊆
        (Finset.univ : Finset (Fin u)).image
          (fun i => (⟨3 * s + i.1, by have := i.2; change 3 * s + i.1 < 3 * s + u; omega⟩ : Fin P.numV)) := by
      intro v hv; have hv3 := (Finset.mem_filter.mp hv).2; have hvLt : v.1 < 3 * s + u := v.2
      exact Finset.mem_image.mpr ⟨⟨v.1 - 3 * s, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    exact le_trans Finset.card_image_le (le_trans (Finset.card_le_card hSub)
      (le_trans Finset.card_image_le (by simp)))
  have hULen : ∀ e ∈ U_modes, J_ext.len e = q := fun e he => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    have hv3 := (Finset.mem_filter.mp hv).2
    have hvc : v ∈ C_x := hCx'.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩
    change homAuxLen q d (cutMode v) = q; unfold homAuxLen; simp [hCutEven v hvc]
  have hExclSplit : ∀ (n : Nat) (vMM : Nat) (hInMM : Sum.inr n ∈ core_mm.modes),
      m0 ≤ n → n < m1 →
      (∀ z ∈ core_mm.verts, z ≠ vMM → Sum.inr n ∉ core_mm.inc z) →
      ∀ (S_keep : Finset Nat),
        (∀ z ∈ L.core.verts, Sum.inr n ∈ L.core.inc z → z ∈ S_keep) →
        (∀ z ∈ Rnet.core.verts, Sum.inr n ∈ Rnet.core.inc z → z ∈ S_keep) →
        (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ D.boundary ∧
        ∀ z ∈ D.verts \ (S_keep ∪ {vMM}), Sum.inr n ∉ D.inc z :=
    fun n vMM hInMM hGe _ hMMOnly S_keep hKL hKR =>
      homNode_splitMode_excl P hq1 hd1 D
        (core.verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId) S_keep vMM (Sum.inr n)
        (hIC _ (Finset.mem_union_right _ hInMM) (hNotCutCx n hGe))
        (fun z hzAll hzNK hzNe hzi => by
          rcases Finset.mem_union.mp hzAll with hzCore | hzSock
          · rcases Finset.mem_union.mp hzCore with hzLR | hzMM
            · rcases Finset.mem_union.mp hzLR with hzL | hzR
              · rw [hIncD_L z hzL] at hzi; exact hzNK (hKL z hzL hzi)
              · rw [hIncD_R z hzR] at hzi; exact hzNK (hKR z hzR hzi)
            · rw [hIncD_MM z hzMM] at hzi; exact hMMOnly z hzMM hzNe hzi
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzSock
            exact hInrNotSock n e (List.mem_toFinset.mp he) hzi)
  have hMMIncVerts : ∀ i : Fin s, αV i ∈ core_mm.verts ∧ βV i ∈ core_mm.verts ∧ γV i ∈ core_mm.verts :=
    fun i => by
      rw [hVMM]; dsimp only [αV, βV, γV]
      refine ⟨Finset.mem_Ico.mpr ⟨by omega, by have := i.2; omega⟩,
        Finset.mem_Ico.mpr ⟨by omega, by have := i.2; omega⟩,
        Finset.mem_Ico.mpr ⟨by omega, by have := i.2; omega⟩⟩
  have hMMNotEq : ∀ (z : Nat) (hz : z ∈ core_mm.verts),
      ∃ i : Fin s, z = αV i ∨ z = βV i ∨ z = γV i := fun z hz => by
    have hI := Finset.mem_Ico.mp (hVMM ▸ hz)
    have hd3 : (z - v0) / 3 < s := by omega
    have hm3 := Nat.div_add_mod (z - v0) 3
    refine ⟨⟨(z - v0) / 3, hd3⟩, ?_⟩
    dsimp only [αV, βV, γV]
    rcases show (z - v0) % 3 = 0 ∨ (z - v0) % 3 = 1 ∨ (z - v0) % 3 = 2 by omega with h0 | h1 | h2
    · left; omega
    · right; left; omega
    · right; right; omega
  have hNotInR_xy : ∀ (n : Nat), (∃ i : Fin s, n = xLM i ∨ n = yLM i) →
      ∀ z ∈ Rnet.core.verts, Sum.inr n ∉ Rnet.core.inc z := fun n hn z hz hzi => by
    have hmR := Rnet.core.inc_sub z hz hzi
    rcases Rnet.hInrM n hmR with ⟨v, hvz, hEq⟩ | hnI
    · have hv1 := (Finset.mem_filter.mp (hCz ▸ hvz)).2
      rcases hn with ⟨i, rfl | rfl⟩ <;>
      · split_ifs at hEq with a1 a2
        · first
          | exact (hSplitDisj i ⟨v.1 - s, by omega⟩).2.1 hEq.symm
          | exact (hSplitDisj i ⟨v.1 - s, by omega⟩).2.2.2.1 hEq.symm
        · first
          | exact (hSplitDisj i ⟨v.1 - 2 * s, by omega⟩).2.2.1 hEq.symm
          | exact (hSplitDisj i ⟨v.1 - 2 * s, by omega⟩).2.2.2.2.1 hEq.symm
        · omega
    · have := (Finset.mem_Ico.mp hnI).1; have := L.hm01
      rcases hn with ⟨i, rfl | rfl⟩
      · have := (hSplitLt i).1; omega
      · have := (hSplitLt i).2.1; omega
  have hNotInL_yz : ∀ (n : Nat), (∃ i : Fin s, n = yRM i ∨ n = zRM i) →
      ∀ z ∈ L.core.verts, Sum.inr n ∉ L.core.inc z := fun n hn z hz hzi => by
    have hmL := L.core.inc_sub z hz hzi
    rcases L.hInrM n hmL with ⟨v, hvy, hEq⟩ | hnI
    · have hv1 := (Finset.mem_filter.mp (hCy ▸ hvy)).2
      rcases hn with ⟨i, rfl | rfl⟩ <;>
      · split_ifs at hEq with a1 a2
        · first
          | exact (hSplitDisj ⟨v.1, a1⟩ i).2.1 hEq
          | exact (hSplitDisj ⟨v.1, a1⟩ i).2.2.1 hEq
        · first
          | exact (hSplitDisj ⟨v.1 - s, by omega⟩ i).2.2.2.1 hEq
          | exact (hSplitDisj ⟨v.1 - s, by omega⟩ i).2.2.2.2.1 hEq
        · have := hCutLt v (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩)
          have := (hSplitGe i).2.2.1; have := (hSplitGe i).2.2.2; omega
    · have := (Finset.mem_Ico.mp hnI).1
      rcases hn with ⟨i, rfl | rfl⟩
      · have := (hSplitLt i).2.2.1; omega
      · have := (hSplitLt i).2.2.2.1; omega
  have hSockL_NE : (leafSet TL ∩ sockSet).Nonempty := by
    cases hLL : l.leaves with
    | nil => exact False.elim (BTree.leaves_ne_nil l hLL)
    | cons e _ =>
        have he : e ∈ l.leaves := hLL ▸ List.mem_cons_self
        exact ⟨sockId e, Finset.mem_inter.mpr
          ⟨hLeafL.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)),
           hSS e (List.mem_append_left _ he)⟩⟩
  have hSockR_NE : (leafSet TR ∩ sockSet).Nonempty := by
    cases hRL : r.leaves with
    | nil => exact False.elim (BTree.leaves_ne_nil r hRL)
    | cons e _ =>
        have he : e ∈ r.leaves := hRL ▸ List.mem_cons_self
        exact ⟨sockId e, Finset.mem_inter.mpr
          ⟨hLeafR.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)),
           hSS e (List.mem_append_right _ he)⟩⟩
  have hStageA := homNode_stageAB_fold (q := q) (d := d) (m := s) (rem := u) (F := M_t)
    hq1 hd1 hArithAB D sockSet TL hSockL_NE αV
    (fun i => Sum.inr (xLM i)) (fun i => Sum.inr (yLM i)) (fun i => Sum.inr (rM i)) U_modes
    (fun i => hCNS _ (Finset.mem_union_right _ (hMMIncVerts i).1))
    (fun i => (hIncD_MM _ (hMMIncVerts i).1).trans (hIncMM i).1)
    (⟨fun i => ⟨by change homAuxLen q d (xLM i) = q; unfold homAuxLen; simp [(hSplitEven i).1],
      by change homAuxLen q d (yLM i) = q; unfold homAuxLen; simp [(hSplitEven i).2.1]⟩, hULen⟩)
    (fun i => by change homAuxLen q d (rM i) = d; unfold homAuxLen; simp [show rM i % 2 ≠ 0 by dsimp [rM]; omega])
    hUCard
    (by
      rw [hCostL.1]; intro e he; obtain ⟨v, hvy, rfl⟩ := Finset.mem_image.mp he
      have hv1 := (Finset.mem_filter.mp (hCy ▸ hvy)).2
      split_ifs with a1 a2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨v.1, a1⟩ : Fin s))))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨v.1 - s, by omega⟩ : Fin s))))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)))
    (fun i => hExclSplit (xLM i) (αV i)
      (core_mm.boundary_sub (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [xLM]⟩))
      (hSplitGe i).1 (hSplitLt i).1
      (fun z hz hne hzi => by
        obtain ⟨j, rfl | rfl | rfl⟩ := hMMNotEq z hz
        · rw [(hIncMM j).1] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · exact hne (congrArg αV (hSplitInj.1 h.symm))
          · exact (hSplitDisj i j).1 h
          · dsimp [xLM, rM] at h; omega
        · rw [(hIncMM j).2.1] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · exact (hSplitDisj i j).2.1 h
          · exact (hSplitDisj i j).2.2.1 h
          · dsimp [xLM, rM] at h; omega
        · rw [(hIncMM j).2.2] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · have := hCutLt (vx j) (hvxMem j); dsimp only [vx] at this; have := (hSplitGe i).1; omega
          · have := hCutLt (vz j) (hvzMem j); dsimp only [vz] at this; have := (hSplitGe i).1; omega
          · dsimp [xLM, rM] at h; omega)
      (leafSet TL) (fun z hz _ => hLeafL.symm ▸ Finset.mem_union_left _ hz)
      (fun z hz hzi => False.elim (hNotInR_xy (xLM i) ⟨i, Or.inl rfl⟩ z hz hzi)))
    (fun i => hExclSplit (yLM i) (αV i)
      (core_mm.boundary_sub (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [yLM]⟩))
      (hSplitGe i).2.1 (hSplitLt i).2.1
      (fun z hz hne hzi => by
        obtain ⟨j, rfl | rfl | rfl⟩ := hMMNotEq z hz
        · rw [(hIncMM j).1] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · exact (hSplitDisj j i).1 h.symm
          · exact hne (congrArg αV (hSplitInj.2.1 h.symm))
          · dsimp [yLM, rM] at h; omega
        · rw [(hIncMM j).2.1] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · exact (hSplitDisj i j).2.2.2.1 h
          · exact (hSplitDisj i j).2.2.2.2.1 h
          · dsimp [yLM, rM] at h; omega
        · rw [(hIncMM j).2.2] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · have := hCutLt (vx j) (hvxMem j); dsimp only [vx] at this; have := (hSplitGe i).2.1; omega
          · have := hCutLt (vz j) (hvzMem j); dsimp only [vz] at this; have := (hSplitGe i).2.1; omega
          · dsimp [yLM, rM] at h; omega)
      (leafSet TL) (fun z hz _ => hLeafL.symm ▸ Finset.mem_union_left _ hz)
      (fun z hz hzi => False.elim (hNotInR_xy (yLM i) ⟨i, Or.inr rfl⟩ z hz hzi)))
  have hStageB := homNode_stageAB_fold (q := q) (d := d) (m := s) (rem := 0) (F := M_t)
    hq1 hd1 hArithB0 D sockSet TR hSockR_NE βV
    (fun i => Sum.inr (yRM i)) (fun i => Sum.inr (zRM i)) (fun i => Sum.inr (rM i)) ∅
    (fun i => hCNS _ (Finset.mem_union_right _ (hMMIncVerts i).2.1))
    (fun i => (hIncD_MM _ (hMMIncVerts i).2.1).trans (hIncMM i).2.1)
    (⟨fun i => ⟨by change homAuxLen q d (yRM i) = q; unfold homAuxLen; simp [(hSplitEven i).2.2.1],
      by change homAuxLen q d (zRM i) = q; unfold homAuxLen; simp [(hSplitEven i).2.2.2]⟩,
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩)
    (fun i => by change homAuxLen q d (rM i) = d; unfold homAuxLen; simp [show rM i % 2 ≠ 0 by dsimp [rM]; omega])
    (by simp)
    (by
      rw [hCostR.1]; intro e he; obtain ⟨v, hvz, rfl⟩ := Finset.mem_image.mp he
      have hv1 := (Finset.mem_filter.mp (hCz ▸ hvz)).2
      split_ifs with a1 a2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨v.1 - s, by omega⟩ : Fin s))))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨v.1 - 2 * s, by omega⟩ : Fin s))))
      · omega)
    (fun i => hExclSplit (yRM i) (βV i)
      (core_mm.boundary_sub (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [yRM]⟩))
      (hSplitGe i).2.2.1 (hSplitLt i).2.2.1
      (fun z hz hne hzi => by
        obtain ⟨j, rfl | rfl | rfl⟩ := hMMNotEq z hz
        · rw [(hIncMM j).1] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · exact (hSplitDisj j i).2.1 h.symm
          · exact (hSplitDisj j i).2.2.2.1 h.symm
          · dsimp [yRM, rM] at h; omega
        · rw [(hIncMM j).2.1] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · exact hne (congrArg βV (hSplitInj.2.2.1 h.symm))
          · exact (hSplitDisj i j).2.2.2.2.2 h
          · dsimp [yRM, rM] at h; omega
        · rw [(hIncMM j).2.2] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · have := hCutLt (vx j) (hvxMem j); dsimp only [vx] at this; have := (hSplitGe i).2.2.1; omega
          · have := hCutLt (vz j) (hvzMem j); dsimp only [vz] at this; have := (hSplitGe i).2.2.1; omega
          · dsimp [yRM, rM] at h; omega)
      (leafSet TR) (fun z hz hzi => False.elim (hNotInL_yz (yRM i) ⟨i, Or.inl rfl⟩ z hz hzi))
      (fun z hz _ => hLeafR.symm ▸ Finset.mem_union_left _ hz))
    (fun i => hExclSplit (zRM i) (βV i)
      (core_mm.boundary_sub (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [zRM]⟩))
      (hSplitGe i).2.2.2 (hSplitLt i).2.2.2.1
      (fun z hz hne hzi => by
        obtain ⟨j, rfl | rfl | rfl⟩ := hMMNotEq z hz
        · rw [(hIncMM j).1] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · exact (hSplitDisj j i).2.2.1 h.symm
          · exact (hSplitDisj j i).2.2.2.2.1 h.symm
          · dsimp [zRM, rM] at h; omega
        · rw [(hIncMM j).2.1] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · exact (hSplitDisj j i).2.2.2.2.2 h.symm
          · exact hne (congrArg βV (hSplitInj.2.2.2 h.symm))
          · dsimp [zRM, rM] at h; omega
        · rw [(hIncMM j).2.2] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
          rcases hzi with h | h | h
          · have := hCutLt (vx j) (hvxMem j); dsimp only [vx] at this; have := (hSplitGe i).2.2.2; omega
          · have := hCutLt (vz j) (hvzMem j); dsimp only [vz] at this; have := (hSplitGe i).2.2.2; omega
          · dsimp [zRM, rM] at h; omega)
      (leafSet TR) (fun z hz hzi => False.elim (hNotInL_yz (zRM i) ⟨i, Or.inr rfl⟩ z hz hzi))
      (fun z hz _ => hLeafR.symm ▸ Finset.mem_union_left _ hz))
  let TL' := foldLeftBTree.foldLeftBTreeAux TL ((List.finRange s).map αV)
  let TR' := foldLeftBTree.foldLeftBTreeAux TR ((List.finRange s).map βV)
  let TMid := BTree.node TL' TR'
  have hMidBndSub : D.subBoundary (leafSet TL') ∪ D.subBoundary (leafSet TR') ⊆
      U_modes ∪ Finset.univ.image (fun i : Fin s => (Sum.inr (rM i) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
    intro e he; rcases Finset.mem_union.mp he with h1 | h2
    · exact hStageA.1 h1
    · have hB2 := hStageB.1 h2; simp only [Finset.empty_union] at hB2; exact Finset.mem_union_right _ hB2
  have hMidVol : J_ext.modeVol (D.subBoundary (leafSet TL') ∪ D.subBoundary (leafSet TR')) ≤ M_t := by
    refine le_trans (J_ext.modeVol_mono hMidBndSub) ?_
    have hDisjUR : Disjoint U_modes (Finset.univ.image fun i : Fin s =>
        (Sum.inr (rM i) : (Fin P.numE × Fin P.numV) ⊕ Nat)) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp h2
        have := Sum.inr.inj hEq
        have := hCutLt v (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by
          have := (Finset.mem_filter.mp hv).2; omega)⟩)
        dsimp [rM] at *; omega
    rw [J_ext.modeVol_union_disjoint hDisjUR]
    have hVU : J_ext.modeVol U_modes ≤ q ^ u := by
      unfold ModeTyping.modeVol; rw [Finset.prod_congr rfl hULen, Finset.prod_const]
      exact Nat.pow_le_pow_right hq1 hUCard
    have hVR : J_ext.modeVol (Finset.univ.image fun i : Fin s =>
        (Sum.inr (rM i) : (Fin P.numE × Fin P.numV) ⊕ Nat)) ≤ d ^ s := by
      unfold ModeTyping.modeVol
      have hLenR : ∀ e ∈ Finset.univ.image (fun i : Fin s =>
          (Sum.inr (rM i) : (Fin P.numE × Fin P.numV) ⊕ Nat)), J_ext.len e = d := fun e he => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        change homAuxLen q d (rM i) = d; unfold homAuxLen; simp [show rM i % 2 ≠ 0 by dsimp [rM]; omega]
      rw [Finset.prod_congr rfl hLenR, Finset.prod_const]
      exact Nat.pow_le_pow_right hd1 (le_trans Finset.card_image_le (by simp))
    calc J_ext.modeVol U_modes * J_ext.modeVol _ ≤ q ^ u * d ^ s := Nat.mul_le_mul hVU hVR
      _ = M_t := Nat.mul_comm _ _
  have hSockMid : (leafSet TMid ∩ sockSet).Nonempty := by
    obtain ⟨x, hx⟩ := hSockL_NE
    refine ⟨x, Finset.mem_inter.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩⟩
    simp only [TMid, TL', leafSet, BTree.leaves, List.toFinset_append, foldLeftBTreeAux_leaves]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  have hStageD := homNode_stageD_fold (q := q) (d := d) (m := s) (rem := u) (F := M_t)
    hq1 hd hd1 hArithD D sockSet TMid hSockMid γV
    (fun i => Sum.inr (cutMode (vx i))) (fun i => Sum.inr (cutMode (vz i))) (fun i => Sum.inr (rM i)) U_modes
    (fun i => hCNS _ (Finset.mem_union_right _ (hMMIncVerts i).2.2))
    (fun i => (hIncD_MM _ (hMMIncVerts i).2.2).trans (hIncMM i).2.2)
    (⟨fun i => ⟨by change homAuxLen q d (cutMode (vx i)) = q; unfold homAuxLen; simp [hCutEven _ (hvxMem i)],
      by change homAuxLen q d (cutMode (vz i)) = q; unfold homAuxLen; simp [hCutEven _ (hvzMem i)]⟩, hULen⟩)
    (fun i => by change homAuxLen q d (rM i) = d; unfold homAuxLen; simp [show rM i % 2 ≠ 0 by dsimp [rM]; omega])
    hUCard
    (by
      have hLeafTMid : leafSet TMid = leafSet TL' ∪ leafSet TR' := by
        simp [TMid, leafSet, BTree.leaves]
      rw [hLeafTMid]
      exact (D.subBoundary_union_sub (leafSet TL') (leafSet TR')).trans hMidBndSub)
    (fun i =>
      homNode_splitMode_excl P hq1 hd1 D
        (core.verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId) (leafSet TMid) (γV i) (Sum.inr (rM i))
        (hIC _ (Finset.mem_union_right _
          (hMMM.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
          (hNotCutCx (rM i) (by dsimp only [rM]; omega)))
        (fun z hzAll hzNK hzNe hzi => by
          have hMemTMid_L : ∀ u ∈ L.core.verts, u ∈ leafSet TMid := fun u hu => by
            simp only [TMid, TL', leafSet, BTree.leaves, List.toFinset_append, foldLeftBTreeAux_leaves]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (by rw [← leafSet, hLeafL]; exact Finset.mem_union_left _ hu))
          have hMemTMid_R : ∀ u ∈ Rnet.core.verts, u ∈ leafSet TMid := fun u hu => by
            simp only [TMid, TR', leafSet, BTree.leaves, List.toFinset_append, foldLeftBTreeAux_leaves]
            exact Finset.mem_union_right _ (Finset.mem_union_left _
              (by rw [← leafSet, hLeafR]; exact Finset.mem_union_left _ hu))
          have hMemTMid_α : ∀ j : Fin s, αV j ∈ leafSet TMid := fun j => by
            simp only [TMid, TL', leafSet, BTree.leaves, List.toFinset_append, foldLeftBTreeAux_leaves,
              List.toFinset_map, List.toFinset_finRange]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          have hMemTMid_β : ∀ j : Fin s, βV j ∈ leafSet TMid := fun j => by
            simp only [TMid, TR', leafSet, BTree.leaves, List.toFinset_append, foldLeftBTreeAux_leaves,
              List.toFinset_map, List.toFinset_finRange]
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          rcases Finset.mem_union.mp hzAll with hzCore | hzSock
          · rcases Finset.mem_union.mp hzCore with hzLR | hzMM
            · rcases Finset.mem_union.mp hzLR with hzL | hzR
              · exact hzNK (hMemTMid_L z hzL)
              · exact hzNK (hMemTMid_R z hzR)
            · rw [hIncD_MM z hzMM] at hzi
              obtain ⟨j, rfl | rfl | rfl⟩ := hMMNotEq z hzMM
              · exact hzNK (hMemTMid_α j)
              · exact hzNK (hMemTMid_β j)
              · rw [(hIncMM j).2.2] at hzi
                simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzi
                rcases hzi with h | h | h
                · have := hCutLt (vx j) (hvxMem j); dsimp only [vx] at this; dsimp only [rM] at h; omega
                · have := hCutLt (vz j) (hvzMem j); dsimp only [vz] at this; dsimp only [rM] at h; omega
                · exact hzNe (congrArg γV (Fin.ext (by dsimp only [rM] at h; omega)))
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzSock
            exact hInrNotSock (rM i) e (List.mem_toFinset.mp he) hzi))
  have hTMapEq : T_D = foldLeftBTree.foldLeftBTreeAux TMid ((List.finRange s).map γV) := by
    dsimp only [T_D, TMid, TL', TR', TL, TR, αV, βV, γV]
    rw [hT_eq, btreeMap_foldLeftBTreeAux]
    change foldLeftBTree.foldLeftBTreeAux (BTree.node (btreeMap _ _) (btreeMap _ _)) _ = _
    rw [btreeMap_foldLeftBTreeAux, btreeMap_foldLeftBTreeAux]
    simp [List.map_map, Function.comp_def]
  rw [hTMapEq]
  have hLeafAll : leafSet (foldLeftBTree.foldLeftBTreeAux TMid ((List.finRange s).map γV)) =
      core.verts ∪ (l.leaves ++ r.leaves).toFinset.image sockId := by
    rw [← hTMapEq]; ext x
    simp only [T_D, leafSet, btreeMap_leaves, List.mem_toFinset, List.mem_map, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases Finset.mem_union.mp (hTL_eq ▸ List.mem_toFinset.mpr ha) with h1 | h2
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl hz
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr ⟨e, List.mem_toFinset.mp he, rfl⟩
    · rintro (hz | ⟨e, he, rfl⟩)
      · exact ⟨Sum.inl x, List.mem_toFinset.mp (hTL_eq.symm ▸ Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hz)), rfl⟩
      · exact ⟨Sum.inr e, List.mem_toFinset.mp (hTL_eq.symm ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he))), rfl⟩
  have hBndEq : D.subBoundary (leafSet (foldLeftBTree.foldLeftBTreeAux TMid ((List.finRange s).map γV))) =
      C_x.image (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
    apply Finset.Subset.antisymm
    · intro e he
      have hS1 := hStageD.1 he
      rcases Finset.mem_union.mp hS1 with hXZ | hU
      · rcases Finset.mem_union.mp hXZ with hX | hZ
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX; exact Finset.mem_image_of_mem _ (hvxMem i)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ; exact Finset.mem_image_of_mem _ (hvzMem i)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hU
        have hv3 := (Finset.mem_filter.mp hv).2
        exact Finset.mem_image_of_mem _ (hCx'.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩)
    · intro e he; obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp he
      have hvx := (Finset.mem_filter.mp (hCx' ▸ hvc)).2
      refine (D.mem_subBoundary _ _).mpr ⟨?_, hLeafAll.symm ▸ hBA v hvc⟩
      by_cases h1 : v.1 < s
      · have hMem : γV ⟨v.1, h1⟩ ∈ core.verts := Finset.mem_union_right _ (hMMIncVerts ⟨v.1, h1⟩).2.2
        have hIn : Sum.inr (cutMode v) ∈ D.inc (γV ⟨v.1, h1⟩) := by
          rw [hIncD_MM _ (hMMIncVerts ⟨v.1, h1⟩).2.2, (hIncMM ⟨v.1, h1⟩).2.2]
          have : (⟨v.1, by change v.1 < 3 * s + u; exact v.2⟩ : Fin P.numV) = v := Fin.ext rfl
          rw [this]; simp
        exact (D.mem_subModes _ _).mpr ⟨D.inc_sub _ (hC _ hMem).1 hIn, γV ⟨v.1, h1⟩,
          Finset.mem_inter.mpr ⟨hLeafAll.symm ▸ Finset.mem_union_left _ hMem, (hC _ hMem).1⟩, hIn⟩
      · by_cases h2 : v.1 < 3 * s
        · have hMem : γV ⟨v.1 - 2 * s, by omega⟩ ∈ core.verts :=
            Finset.mem_union_right _ (hMMIncVerts ⟨v.1 - 2 * s, by omega⟩).2.2
          have hIn : Sum.inr (cutMode v) ∈ D.inc (γV ⟨v.1 - 2 * s, by omega⟩) := by
            rw [hIncD_MM _ (hMMIncVerts ⟨v.1 - 2 * s, by omega⟩).2.2, (hIncMM ⟨v.1 - 2 * s, by omega⟩).2.2]
            have : (⟨2 * s + (v.1 - 2 * s),
                by change 2 * s + (v.1 - 2 * s) < 3 * s + u; have := v.2; change v.1 < 3 * s + u at this; omega⟩ :
                Fin P.numV) = v := Fin.ext (by dsimp; omega)
            rw [this]; simp
          exact (D.mem_subModes _ _).mpr ⟨D.inc_sub _ (hC _ hMem).1 hIn, γV ⟨v.1 - 2 * s, by omega⟩,
            Finset.mem_inter.mpr ⟨hLeafAll.symm ▸ Finset.mem_union_left _ hMem, (hC _ hMem).1⟩, hIn⟩
        · have hvy : v ∈ C_y := hCy'.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩
          have hmL : Sum.inr (cutMode v) ∈ L.core.modes := L.core.boundary_sub
            (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨v, hvy, congrArg Sum.inr (by simp [h1, show ¬v.1 < 2 * s by omega])⟩))
          obtain ⟨z, hzL, hzi⟩ := L.core.nondegenerate _ hmL
          have hMem : z ∈ core.verts := Finset.mem_union_left _ (Finset.mem_union_left _ hzL)
          have hIn : Sum.inr (cutMode v) ∈ D.inc z := (hIncD_L z hzL).symm ▸ hzi
          exact (D.mem_subModes _ _).mpr ⟨D.inc_sub _ (hC _ hMem).1 hIn, z,
            Finset.mem_inter.mpr ⟨hLeafAll.symm ▸ Finset.mem_union_left _ hMem, (hC _ hMem).1⟩, hIn⟩
  have hAmortMid : D.amortizedCost sockSet TMid ≤ max M_leaf M_t := by
    change max (D.amortizedStepCost sockSet TL' TR')
        (max (D.amortizedCost sockSet TL') (D.amortizedCost sockSet TR')) ≤ _
    refine max_le (le_trans (D.amortizedStepCost_le_step sockSet TL' TR') (le_trans hMidVol (le_max_right _ _)))
      (max_le (le_trans hStageA.2.1 (max_le (le_trans hCostL.2.1 (max_le (le_max_left _ _)
          (le_trans hLM (le_max_right _ _)))) (le_max_right _ _)))
        (le_trans hStageB.2.1 (max_le (le_trans hCostR.2.1 (max_le (le_max_left _ _)
          (le_trans hRM (le_max_right _ _)))) (le_max_right _ _))))
  have hTreeMid : D.treeCost TMid ≤ d * max M_leaf M_t := by
    change max (J_ext.modeVol (D.subBoundary (leafSet TL') ∪ D.subBoundary (leafSet TR')))
        (max (D.treeCost TL') (D.treeCost TR')) ≤ _
    refine max_le (le_trans hMidVol (le_trans (le_max_right _ _) (Nat.le_mul_of_pos_left _ hd1)))
      (max_le (le_trans hStageA.2.2 (max_le (le_trans hCostL.2.2 (Nat.mul_le_mul_left d
          (max_le (le_max_left _ _) (le_trans hLM (le_max_right _ _)))))
        (Nat.mul_le_mul_left d (le_max_right _ _))))
        (le_trans hStageB.2.2 (max_le (le_trans hCostR.2.2 (Nat.mul_le_mul_left d
          (max_le (le_max_left _ _) (le_trans hRM (le_max_right _ _)))))
        (Nat.mul_le_mul_left d (le_max_right _ _)))))
  refine ⟨hBndEq,
    le_trans hStageD.2.1 (max_le hAmortMid (le_max_right _ _)),
    le_trans hStageD.2.2 (max_le hTreeMid (Nat.mul_le_mul_left d (le_max_right _ _)))⟩

/-- Merges the `G1` (`C_y = [0, 2s) ∪ [3s, 3s+u)`) and `G3` (`C_z = [s, 3s)`) subnetworks of
`K_{3s+u}` using a single size-`s` matrix-multiplication gadget batch `core_mm`, eliminating the
`s` middle vertices `[s, 2s)` and producing `C_x = [0, s) ∪ [2s, 3s+u)` with `M_int ≤ d^s * q^u`. -/
private theorem homSubNet_merge_cliqueMM {R : Type} [CommRing R] {q d s u : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d) (hs : 1 ≤ s)
    (B : BilinearDecomp R (matMulTensor R q q q) d)
    (l r : BTree (Fin (completeGraphHypergraph (3 * s + u)).numE))
    (hDisjLR : ∀ e, e ∈ l.leaves → e ∈ r.leaves → False)
    (hCy : (cutBoundary (completeGraphHypergraph (3 * s + u)) l.leaves).toFinset =
      Finset.univ.filter fun v : Fin (completeGraphHypergraph (3 * s + u)).numV => v.1 < 2 * s ∨ 3 * s ≤ v.1)
    (hCz : (cutBoundary (completeGraphHypergraph (3 * s + u)) r.leaves).toFinset =
      Finset.univ.filter fun v : Fin (completeGraphHypergraph (3 * s + u)).numV => s ≤ v.1 ∧ v.1 < 3 * s)
    (hCx : (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset =
      Finset.univ.filter fun v : Fin (completeGraphHypergraph (3 * s + u)).numV => v.1 < s ∨ 2 * s ≤ v.1)
    (v0 m0 : Nat) (cutMode : Fin (completeGraphHypergraph (3 * s + u)).numV → Nat)
    (hCutEven : ∀ v ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset,
      cutMode v % 2 = 0)
    (hCutLt : ∀ v ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset,
      cutMode v < m0)
    (hCutInj : ∀ v₁ ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset,
      ∀ v₂ ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) (l.leaves ++ r.leaves)).toFinset,
      cutMode v₁ = cutMode v₂ → v₁ = v₂)
    (hBuildL : let hq1 : 1 ≤ q := by omega
      let hd1 : 1 ≤ d := by nlinarith
      ∀ (v_l m_l : Nat) (cm_l : Fin (completeGraphHypergraph (3 * s + u)).numV → Nat),
        (∀ v ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) l.leaves).toFinset, cm_l v % 2 = 0) →
        (∀ v ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) l.leaves).toFinset, cm_l v < m_l) →
        (∀ v₁ ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) l.leaves).toFinset,
          ∀ v₂ ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) l.leaves).toFinset,
          cm_l v₁ = cm_l v₂ → v₁ = v₂) →
        ∃ L : HomSubNet (R := R) (completeGraphHypergraph (3 * s + u)) hq1 hd1 (2 * s + u) l v_l m_l cm_l,
          L.M_int ≤ d ^ s * q ^ u)
    (hBuildR : let hq1 : 1 ≤ q := by omega
      let hd1 : 1 ≤ d := by nlinarith
      ∀ (v_r m_r : Nat) (cm_r : Fin (completeGraphHypergraph (3 * s + u)).numV → Nat),
        (∀ v ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) r.leaves).toFinset, cm_r v % 2 = 0) →
        (∀ v ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) r.leaves).toFinset, cm_r v < m_r) →
        (∀ v₁ ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) r.leaves).toFinset,
          ∀ v₂ ∈ (cutBoundary (completeGraphHypergraph (3 * s + u)) r.leaves).toFinset,
          cm_r v₁ = cm_r v₂ → v₁ = v₂) →
        ∃ Rnet : HomSubNet (R := R) (completeGraphHypergraph (3 * s + u)) hq1 hd1 (2 * s + u) r v_r m_r cm_r,
          Rnet.M_int ≤ d ^ s * q ^ u) :
    let hq1 : 1 ≤ q := by omega
    let hd1 : 1 ≤ d := by nlinarith
    ∃ S : HomSubNet (R := R) (completeGraphHypergraph (3 * s + u)) hq1 hd1 (2 * s + u) (.node l r) v0 m0 cutMode,
      S.M_int ≤ d ^ s * q ^ u := by
  intro hq1 hd1
  let P := completeGraphHypergraph (3 * s + u)
  let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
  let M_t := d ^ s * q ^ u
  let M_leaf := Finset.univ.sup fun e' : Fin P.numE => q ^ (P.incVerts e').length
  let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  let C_y := (cutBoundary P l.leaves).toFinset
  let C_z := (cutBoundary P r.leaves).toFinset
  let vx : Fin s → Fin P.numV := fun i => ⟨i.1, by have := i.2; change i.1 < 3 * s + u; omega⟩
  let vy : Fin s → Fin P.numV := fun i => ⟨s + i.1, by have := i.2; change s + i.1 < 3 * s + u; omega⟩
  let vz : Fin s → Fin P.numV := fun i => ⟨2 * s + i.1, by have := i.2; change 2 * s + i.1 < 3 * s + u; omega⟩
  let xLM : Fin s → Nat := fun i => 2 * (m0 + i.1)
  let yLM : Fin s → Nat := fun i => 2 * (m0 + s + i.1)
  let yRM : Fin s → Nat := fun i => 2 * (m0 + 2 * s + i.1)
  let zRM : Fin s → Nat := fun i => 2 * (m0 + 3 * s + i.1)
  let rM : Fin s → Nat := fun i => 2 * (m0 + 4 * s + i.1) + 1
  let m1 := 2 * (m0 + 5 * s)
  let v1 := v0 + 3 * s
  let αV : Fin s → Nat := fun i => v0 + 3 * i.1
  let βV : Fin s → Nat := fun i => v0 + 3 * i.1 + 1
  let γV : Fin s → Nat := fun i => v0 + 3 * i.1 + 2
  have hm01 : m0 ≤ m1 := by dsimp only [m1]; omega
  have hv01 : v0 ≤ v1 := by dsimp only [v1]; omega
  have hSplitEven : ∀ i : Fin s, xLM i % 2 = 0 ∧ yLM i % 2 = 0 ∧ yRM i % 2 = 0 ∧ zRM i % 2 = 0 :=
    fun i => by dsimp only [xLM, yLM, yRM, zRM]; omega
  have hSplitGe : ∀ i : Fin s, m0 ≤ xLM i ∧ m0 ≤ yLM i ∧ m0 ≤ yRM i ∧ m0 ≤ zRM i :=
    fun i => by dsimp only [xLM, yLM, yRM, zRM]; omega
  have hSplitLt : ∀ i : Fin s,
      xLM i < m1 ∧ yLM i < m1 ∧ yRM i < m1 ∧ zRM i < m1 ∧ rM i < m1 :=
    fun i => by dsimp only [xLM, yLM, yRM, zRM, rM, m1]; have := i.2; omega
  have hSplitInj : Function.Injective xLM ∧ Function.Injective yLM ∧
      Function.Injective yRM ∧ Function.Injective zRM :=
    ⟨fun _ _ h => Fin.ext (by dsimp only [xLM] at h; omega),
     fun _ _ h => Fin.ext (by dsimp only [yLM] at h; omega),
     fun _ _ h => Fin.ext (by dsimp only [yRM] at h; omega),
     fun _ _ h => Fin.ext (by dsimp only [zRM] at h; omega)⟩
  have hSplitDisj : ∀ i j : Fin s,
      xLM i ≠ yLM j ∧ xLM i ≠ yRM j ∧ xLM i ≠ zRM j ∧
      yLM i ≠ yRM j ∧ yLM i ≠ zRM j ∧ yRM i ≠ zRM j :=
    fun i j => by
      dsimp only [xLM, yLM, yRM, zRM]; have := i.2; have := j.2; omega
  let cm_l : Fin P.numV → Nat := fun v =>
    if h1 : v.1 < s then xLM ⟨v.1, h1⟩
    else if h2 : v.1 < 2 * s then yLM ⟨v.1 - s, by omega⟩
    else cutMode v
  let cm_r : Fin P.numV → Nat := fun v =>
    if h1 : s ≤ v.1 ∧ v.1 < 2 * s then yRM ⟨v.1 - s, by omega⟩
    else if h2 : 2 * s ≤ v.1 ∧ v.1 < 3 * s then zRM ⟨v.1 - 2 * s, by omega⟩
    else cutMode v
  have hvxMem : ∀ i : Fin s, vx i ∈ (C_x ∩ C_y) \ C_z := fun i => by
    simp only [C_x, C_y, C_z, P, hCx, hCy, hCz, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, vx]
    have := i.2; omega
  have hvyMem : ∀ i : Fin s, vy i ∈ (C_y ∩ C_z) \ C_x := fun i => by
    simp only [C_x, C_y, C_z, P, hCx, hCy, hCz, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, vy]
    have := i.2; omega
  have hvzMem : ∀ i : Fin s, vz i ∈ (C_x ∩ C_z) \ C_y := fun i => by
    simp only [C_x, C_y, C_z, P, hCx, hCy, hCz, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, vz]
    have := i.2; omega
  have hRemEmpty : ((C_y ∩ C_z) \ C_x).filter (fun w => ∀ i : Fin s, vy i ≠ w) = ∅ := by
    ext v; simp only [C_x, C_y, C_z, P, hCx, hCy, hCz, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_inter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hv hAll
    exact hAll ⟨v.1 - s, by omega⟩ (Fin.ext (by dsimp only [vy]; omega))
  have hCx' : C_x = Finset.univ.filter fun v : Fin P.numV => v.1 < s ∨ 2 * s ≤ v.1 := hCx
  have hCy' : C_y = Finset.univ.filter fun v : Fin P.numV => v.1 < 2 * s ∨ 3 * s ≤ v.1 := hCy
  have hCz' : C_z = Finset.univ.filter fun v : Fin P.numV => s ≤ v.1 ∧ v.1 < 3 * s := hCz
  have hCmLEven : ∀ v ∈ C_y, cm_l v % 2 = 0 := fun v hv => by
    have hv1 := (Finset.mem_filter.mp (hCy' ▸ hv)).2
    dsimp only [cm_l]; split_ifs with a1 a2
    · exact (hSplitEven ⟨v.1, a1⟩).1
    · exact (hSplitEven ⟨v.1 - s, by omega⟩).2.1
    · exact hCutEven v (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩)
  have hCmLLt : ∀ v ∈ C_y, cm_l v < m1 := fun v hv => by
    have hv1 := (Finset.mem_filter.mp (hCy' ▸ hv)).2
    dsimp only [cm_l]; split_ifs with a1 a2
    · exact (hSplitLt ⟨v.1, a1⟩).1
    · exact (hSplitLt ⟨v.1 - s, by omega⟩).2.1
    · exact lt_of_lt_of_le (hCutLt v (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩)) hm01
  have hCmLInj : ∀ v₁ ∈ C_y, ∀ v₂ ∈ C_y, cm_l v₁ = cm_l v₂ → v₁ = v₂ := fun v₁ h1 v₂ h2 hEq => by
    have hv1 := (Finset.mem_filter.mp (hCy' ▸ h1)).2
    have hv2 := (Finset.mem_filter.mp (hCy' ▸ h2)).2
    dsimp only [cm_l] at hEq
    by_cases a1 : v₁.1 < s <;> by_cases b1 : v₂.1 < s
    · simp only [a1, b1, ↓reduceDIte] at hEq
      exact Fin.ext (by simpa using congrArg Fin.val (hSplitInj.1 hEq))
    · by_cases b2 : v₂.1 < 2 * s
      · simp only [a1, b1, b2, ↓reduceDIte] at hEq
        exact False.elim ((hSplitDisj ⟨v₁.1, a1⟩ ⟨v₂.1 - s, by omega⟩).1 hEq)
      · simp only [a1, b1, b2, ↓reduceDIte] at hEq
        have := (hSplitGe ⟨v₁.1, a1⟩).1
        have := hCutLt v₂ (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, Or.inr (by omega)⟩); omega
    · by_cases a2 : v₁.1 < 2 * s
      · simp only [a1, a2, b1, ↓reduceDIte] at hEq
        exact False.elim ((hSplitDisj ⟨v₂.1, b1⟩ ⟨v₁.1 - s, by omega⟩).1 hEq.symm)
      · simp only [a1, a2, b1, ↓reduceDIte] at hEq
        have := (hSplitGe ⟨v₂.1, b1⟩).1
        have := hCutLt v₁ (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, Or.inr (by omega)⟩); omega
    · by_cases a2 : v₁.1 < 2 * s <;> by_cases b2 : v₂.1 < 2 * s
      · simp only [a1, a2, b1, b2, ↓reduceDIte] at hEq
        have := congrArg Fin.val (hSplitInj.2.1 hEq); exact Fin.ext (by dsimp at this; omega)
      · simp only [a1, a2, b1, b2, ↓reduceDIte] at hEq
        have := (hSplitGe ⟨v₁.1 - s, by omega⟩).2.1
        have := hCutLt v₂ (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, Or.inr (by omega)⟩); omega
      · simp only [a1, a2, b1, b2, ↓reduceDIte] at hEq
        have := (hSplitGe ⟨v₂.1 - s, by omega⟩).2.1
        have := hCutLt v₁ (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, Or.inr (by omega)⟩); omega
      · simp only [a1, a2, b1, b2, ↓reduceDIte] at hEq
        exact hCutInj v₁ (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, Or.inr (by omega)⟩)
          v₂ (hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, Or.inr (by omega)⟩) hEq
  have hCmREven : ∀ v ∈ C_z, cm_r v % 2 = 0 := fun v hv => by
    have hv1 := (Finset.mem_filter.mp (hCz' ▸ hv)).2
    dsimp only [cm_r]; split_ifs with a1 a2
    · exact (hSplitEven ⟨v.1 - s, by omega⟩).2.2.1
    · exact (hSplitEven ⟨v.1 - 2 * s, by omega⟩).2.2.2
    · omega
  have hCmRLt : ∀ v ∈ C_z, cm_r v < m1 := fun v hv => by
    have hv1 := (Finset.mem_filter.mp (hCz' ▸ hv)).2
    dsimp only [cm_r]; split_ifs with a1 a2
    · exact (hSplitLt ⟨v.1 - s, by omega⟩).2.2.1
    · exact (hSplitLt ⟨v.1 - 2 * s, by omega⟩).2.2.2.1
    · omega
  have hCmRInj : ∀ v₁ ∈ C_z, ∀ v₂ ∈ C_z, cm_r v₁ = cm_r v₂ → v₁ = v₂ := fun v₁ h1 v₂ h2 hEq => by
    have hv1 := (Finset.mem_filter.mp (hCz' ▸ h1)).2
    have hv2 := (Finset.mem_filter.mp (hCz' ▸ h2)).2
    dsimp only [cm_r] at hEq; split_ifs at hEq with a1 b1 b2 a2 b1 b2
    · have := congrArg Fin.val (hSplitInj.2.2.1 hEq); exact Fin.ext (by dsimp at this; omega)
    · exact False.elim ((hSplitDisj ⟨v₁.1 - s, by omega⟩ ⟨v₂.1 - 2 * s, by omega⟩).2.2.2.2.2 hEq)
    · omega
    · exact False.elim ((hSplitDisj ⟨v₂.1 - s, by omega⟩ ⟨v₁.1 - 2 * s, by omega⟩).2.2.2.2.2 hEq.symm)
    · have := congrArg Fin.val (hSplitInj.2.2.2 hEq); exact Fin.ext (by dsimp at this; omega)
    · omega
    · omega
    · omega
    · omega
  obtain ⟨L, hLM⟩ := hBuildL v1 m1 cm_l hCmLEven hCmLLt hCmLInj
  obtain ⟨Rnet, hRM⟩ := hBuildR L.v1 L.m1 cm_r hCmREven
    (fun v hv => lt_of_lt_of_le (hCmRLt v hv) L.hm01) hCmRInj
  -- Build the size-`s` matrix-multiplication gadget batch `core_mm`.
  obtain ⟨core_mm, hBMM, hVMM, hMMM, hIncMM, hLoopMM, hEvalMM⟩ :=
    exists_mmBatchCore (J := J_ext) B v0 s
      (fun i => Sum.inr (xLM i)) (fun i => Sum.inr (yLM i))
      (fun i => Sum.inr (yRM i)) (fun i => Sum.inr (zRM i))
      (fun i => Sum.inr (cutMode (vx i))) (fun i => Sum.inr (cutMode (vz i)))
      (fun i => Sum.inr (rM i))
      (fun i => ⟨by change homAuxLen q d (xLM i) = q; unfold homAuxLen; simp [(hSplitEven i).1],
        by change homAuxLen q d (yLM i) = q; unfold homAuxLen; simp [(hSplitEven i).2.1],
        by change homAuxLen q d (yRM i) = q; unfold homAuxLen; simp [(hSplitEven i).2.2.1],
        by change homAuxLen q d (zRM i) = q; unfold homAuxLen; simp [(hSplitEven i).2.2.2],
        by
          have hvc : vx i ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).1
          change homAuxLen q d (cutMode (vx i)) = q; unfold homAuxLen; simp [hCutEven _ hvc],
        by
          have hvc : vz i ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).1
          change homAuxLen q d (cutMode (vz i)) = q; unfold homAuxLen; simp [hCutEven _ hvc],
        by change homAuxLen q d (rM i) = d; unfold homAuxLen; simp [show rM i % 2 ≠ 0 by dsimp [rM]; omega]⟩)
      (fun i j => by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have h := Sum.inr.inj h; dsimp only [rM, xLM] at h; omega
        · intro h; have h := Sum.inr.inj h; dsimp only [rM, yLM] at h; omega
        · intro h; have h := Sum.inr.inj h; dsimp only [rM, yRM] at h; omega
        · intro h; have h := Sum.inr.inj h; dsimp only [rM, zRM] at h; omega
        · intro h; have h := Sum.inr.inj h
          have := hCutLt (vx j) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem j)).1).1
          dsimp only [rM] at h; omega
        · intro h; have h := Sum.inr.inj h
          have := hCutLt (vz j) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem j)).1).1
          dsimp only [rM] at h; omega)
      (fun i j hne h => by
        have h := Sum.inr.inj h
        exact hne (Fin.ext (by dsimp only [rM] at h; omega)))
  -- Pairwise disjointness among `L.core`, `Rnet.core`, and `core_mm`.
  have hDisjV_LR : Disjoint L.core.verts Rnet.core.verts :=
    Finset.disjoint_left.mpr fun z hL hR => by
      have := (Finset.mem_Ico.mp (L.hVSub hL)).2
      have := (Finset.mem_Ico.mp (Rnet.hVSub hR)).1; omega
  have hIntL_R : Disjoint (L.core.modes \ L.core.boundary) Rnet.core.modes :=
    Finset.disjoint_left.mpr fun e heL heR => by
      obtain ⟨heLM, heLNB⟩ := Finset.mem_sdiff.mp heL
      cases e with
      | inl p => exact hDisjLR p.1 (L.hInlM p heLM).1 (Rnet.hInlM p heR).1
      | inr n =>
          rcases L.hInrM n heLM with ⟨v, hv, rfl⟩ | hnL
          · exact heLNB (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
          · rcases Rnet.hInrM n heR with ⟨v, hv, rfl⟩ | hnR
            · have := (Finset.mem_Ico.mp hnL).1; have := hCmRLt v hv; omega
            · have := (Finset.mem_Ico.mp hnL).2; have := (Finset.mem_Ico.mp hnR).1; omega
  have hIntR_L : Disjoint (Rnet.core.modes \ Rnet.core.boundary) L.core.modes :=
    Finset.disjoint_left.mpr fun e heR heL => by
      obtain ⟨heRM, heRNB⟩ := Finset.mem_sdiff.mp heR
      cases e with
      | inl p => exact hDisjLR p.1 (L.hInlM p heL).1 (Rnet.hInlM p heRM).1
      | inr n =>
          rcases Rnet.hInrM n heRM with ⟨v, hv, rfl⟩ | hnR
          · exact heRNB (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
          · rcases L.hInrM n heL with ⟨v, hv, rfl⟩ | hnL
            · have := (Finset.mem_Ico.mp hnR).1; have := hCmLLt v hv; have := L.hm01; omega
            · have := (Finset.mem_Ico.mp hnR).1; have := (Finset.mem_Ico.mp hnL).2; omega
  let shYZ : Fin P.numV → Nat := fun v => 2 * (m0 + 6 * s + v.1)
  have hShEven : ∀ v, shYZ v % 2 = 0 := fun v => by dsimp only [shYZ]; omega
  have hShInj : Function.Injective shYZ := fun _ _ h => Fin.ext (by dsimp only [shYZ] at h; omega)
  let B_lr0 : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) := L.core.boundary ∪ Rnet.core.boundary
  let core_lr0 := disjointUnionCore L.core Rnet.core hDisjV_LR B_lr0 Finset.Subset.rfl
  have hEvalLR0_raw := homNode_evalLR0 P hq1 hd1 l r hDisjLR v1 m1 L.v1 L.m1 cutMode cm_l cm_r L Rnet
    hDisjV_LR hIntL_R hIntR_L vy shYZ hShEven hShInj hCmLInj hCmRInj
    (fun v hv hAll => False.elim (Finset.notMem_empty v (hRemEmpty ▸ Finset.mem_filter.mpr ⟨hv, hAll⟩)))
    (fun v hv => by
      have hvx := (Finset.mem_filter.mp (hCx ▸ (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1)).2
      have hvz := (Finset.mem_filter.mp (hCz ▸ (Finset.mem_inter.mp hv).2)).2
      have hvy := (Finset.mem_filter.mp (hCy ▸ (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2)).2
      omega)
  have hDisjV_Core : Disjoint core_lr0.verts core_mm.verts :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      have hm2 := Finset.mem_Ico.mp (hVMM ▸ h2)
      rcases Finset.mem_union.mp h1 with hL | hR
      · have h1 := Finset.mem_Ico.mp (L.hVSub hL); dsimp only [v1] at h1; omega
      · have h1 := Finset.mem_Ico.mp (Rnet.hVSub hR); have h0 := L.hv01; dsimp only [v1] at h1 h0; omega
  have hIntLR0_MM : Disjoint (core_lr0.modes \ core_lr0.boundary) core_mm.modes :=
    Finset.disjoint_left.mpr fun e he1 he2 => by
      obtain ⟨heM, heNB⟩ := Finset.mem_sdiff.mp he1
      have heMM_lt : ∃ n, e = Sum.inr n ∧ n < m1 := by
        rw [hMMM] at he2; rcases Finset.mem_union.mp he2 with hB | hR
        · rw [hBMM] at hB; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨xLM i, rfl, (hSplitLt i).1⟩
          · exact ⟨yLM i, rfl, (hSplitLt i).2.1⟩
          · exact ⟨yRM i, rfl, (hSplitLt i).2.2.1⟩
          · exact ⟨zRM i, rfl, (hSplitLt i).2.2.2.1⟩
          · exact ⟨cutMode (vx i), rfl, lt_of_lt_of_le (hCutLt (vx i)
              (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).1) hm01⟩
          · exact ⟨cutMode (vz i), rfl, lt_of_lt_of_le (hCutLt (vz i)
              (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).1) hm01⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR; exact ⟨rM i, rfl, (hSplitLt i).2.2.2.2⟩
      obtain ⟨n, rfl, hnLt⟩ := heMM_lt
      rcases Finset.mem_union.mp heM with heL | heR
      · rcases L.hInrM n heL with ⟨v, hv, rfl⟩ | hnI
        · exact heNB (Finset.mem_union_left _ (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
        · have := (Finset.mem_Ico.mp hnI).1; omega
      · rcases Rnet.hInrM n heR with ⟨v, hv, rfl⟩ | hnI
        · exact heNB (Finset.mem_union_right _ (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
        · have := (Finset.mem_Ico.mp hnI).1; have := L.hm01; omega
  have hIntMM_LR0 : Disjoint (core_mm.modes \ core_mm.boundary) core_lr0.modes :=
    Finset.disjoint_left.mpr fun e he1 he2 => by
      obtain ⟨heM, heNB⟩ := Finset.mem_sdiff.mp he1
      rw [hMMM] at heM
      rcases Finset.mem_union.mp heM with hB | hR
      · exact heNB hB
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
        have hrOdd : rM i % 2 = 1 := by dsimp only [rM]; omega
        rcases Finset.mem_union.mp he2 with hL | hR2
        · rcases L.hInrM (rM i) hL with ⟨v, hv, hEq⟩ | hnI
          · have := hCmLEven v hv; omega
          · have := (Finset.mem_Ico.mp hnI).1; have := (hSplitLt i).2.2.2.2; omega
        · rcases Rnet.hInrM (rM i) hR2 with ⟨v, hv, hEq⟩ | hnI
          · have := hCmREven v hv; omega
          · have := (Finset.mem_Ico.mp hnI).1; have := L.hm01; have := (hSplitLt i).2.2.2.2; omega
  let B_out : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
    (l.leaves ++ r.leaves).toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
    C_x.image (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))
  have hBxSub : B_out ⊆ core_lr0.boundary ∪ core_mm.boundary := by
    intro e he; rcases Finset.mem_union.mp he with hSock | hCut
    · obtain ⟨e', he', hIn⟩ := Finset.mem_biUnion.mp hSock
      rcases List.mem_append.mp (List.mem_toFinset.mp he') with heL | heR
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (L.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e', List.mem_toFinset.mpr heL, hIn⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Rnet.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e', List.mem_toFinset.mpr heR, hIn⟩)))
    · obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp hCut
      have hvx := (Finset.mem_filter.mp (hCx' ▸ hvc)).2
      by_cases h1 : v.1 < s
      · exact Finset.mem_union_right _ (hBMM.symm ▸ Finset.mem_biUnion.mpr
          ⟨⟨v.1, h1⟩, Finset.mem_univ _, by
            have : vx ⟨v.1, h1⟩ = v := Fin.ext rfl; rw [this]; simp⟩)
      · by_cases h2 : v.1 < 3 * s
        · exact Finset.mem_union_right _ (hBMM.symm ▸ Finset.mem_biUnion.mpr
            ⟨⟨v.1 - 2 * s, by omega⟩, Finset.mem_univ _, by
              have : vz ⟨v.1 - 2 * s, by omega⟩ = v := Fin.ext (by dsimp only [vz]; omega); rw [this]; simp⟩)
        · have hvy : v ∈ C_y := hCy'.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨v, hvy, congrArg Sum.inr (by dsimp only [cm_l]; simp [h1, show ¬v.1 < 2 * s by omega])⟩)))
  have hKMM_sub : (core_lr0.boundary ∪ core_mm.boundary) \ B_out ⊆ core_lr0.boundary ∩ core_mm.boundary := by
    intro e he; obtain ⟨heU, heNB⟩ := Finset.mem_sdiff.mp he
    rcases Finset.mem_union.mp heU with hLR | hMM
    · rcases Finset.mem_union.mp hLR with hL | hR
      · rw [L.hB] at hL; rcases Finset.mem_union.mp hL with hS | hC
        · obtain ⟨e', he', hIn⟩ := Finset.mem_biUnion.mp hS
          exact False.elim (heNB (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨e', List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp he')), hIn⟩)))
        · obtain ⟨v, hvy, rfl⟩ := Finset.mem_image.mp hC
          have hv1 := (Finset.mem_filter.mp (hCy ▸ hvy)).2
          refine Finset.mem_inter.mpr ⟨Finset.mem_union_left _
            (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)), ?_⟩
          dsimp only [cm_l]; split_ifs with a1 a2
          · exact hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨⟨v.1, a1⟩, Finset.mem_univ _, by simp⟩
          · exact hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨⟨v.1 - s, by omega⟩, Finset.mem_univ _, by simp⟩
          · have hEqCm : cm_l v = cutMode v := by dsimp only [cm_l]; simp [a1, a2]
            rw [hEqCm] at heNB
            exact False.elim (heNB (Finset.mem_union_right _
              (Finset.mem_image_of_mem
                (fun w => (Sum.inr (cutMode w) : (Fin P.numE × Fin P.numV) ⊕ Nat))
                (hCx'.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩))))
      · rw [Rnet.hB] at hR; rcases Finset.mem_union.mp hR with hS | hC
        · obtain ⟨e', he', hIn⟩ := Finset.mem_biUnion.mp hS
          exact False.elim (heNB (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨e', List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp he')), hIn⟩)))
        · obtain ⟨v, hvz, rfl⟩ := Finset.mem_image.mp hC
          have hv1 := (Finset.mem_filter.mp (hCz ▸ hvz)).2
          refine Finset.mem_inter.mpr ⟨Finset.mem_union_right _
            (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz)), ?_⟩
          dsimp only [cm_r]; split_ifs with a1 a2
          · exact hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨⟨v.1 - s, by omega⟩, Finset.mem_univ _, by simp⟩
          · exact hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨⟨v.1 - 2 * s, by omega⟩, Finset.mem_univ _, by simp⟩
          · omega
    · refine Finset.mem_inter.mpr ⟨?_, hMM⟩
      rw [hBMM] at hMM; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hMM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨vx i, (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).2,
            congrArg Sum.inr (by dsimp only [cm_l, vx]; simp [i.2])⟩))
      · exact Finset.mem_union_left _ (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨vy i, (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvyMem i)).1).1,
            congrArg Sum.inr (by
              dsimp only [cm_l, vy]
              simp [show ¬s + i.1 < s by omega, show s + i.1 < 2 * s by have := i.2; omega])⟩))
      · exact Finset.mem_union_right _ (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨vy i, (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvyMem i)).1).2,
            congrArg Sum.inr (by
              dsimp only [cm_r, vy]; simp [show s ≤ s + i.1 ∧ s + i.1 < 2 * s by have := i.2; omega])⟩))
      · exact Finset.mem_union_right _ (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨vz i, (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).2,
            congrArg Sum.inr (by
              dsimp only [cm_r, vz]
              simp [show ¬(s ≤ 2 * s + i.1 ∧ 2 * s + i.1 < 2 * s) by omega,
                show 2 * s ≤ 2 * s + i.1 ∧ 2 * s + i.1 < 3 * s by have := i.2; omega])⟩))
      · exact False.elim (heNB (Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).1)))
      · exact False.elim (heNB (Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).1)))
  let core := disjointUnionCore core_lr0 core_mm hDisjV_Core B_out hBxSub
  have hInlLR0 : ∀ (e : Fin P.numE), e ∈ l.leaves ++ r.leaves → ∀ (v : Fin P.numV), P.inc e v = true →
      (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ core_lr0.boundary := fun e he v hv => by
    rcases List.mem_append.mp he with heL | heR
    · exact Finset.mem_union_left _ (L.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨e, List.mem_toFinset.mpr heL, Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩))
    · exact Finset.mem_union_right _ (Rnet.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨e, List.mem_toFinset.mpr heR, Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩))
  have hCutLInLR0 : ∀ v ∈ C_y, v ∉ ((C_y ∩ C_z) \ C_x).filter (fun w => ∀ i : Fin s, vy i ≠ w) →
      (Sum.inr (cm_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ core_lr0.boundary := fun v hvy _ =>
    Finset.mem_union_left _ (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy))
  have hCutRInLR0 : ∀ v ∈ C_z, v ∉ ((C_y ∩ C_z) \ C_x).filter (fun w => ∀ i : Fin s, vy i ≠ w) →
      (Sum.inr (cm_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ core_lr0.boundary := fun v hvz _ =>
    Finset.mem_union_right _ (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz))
  have hLoopLR0 : core_lr0.IsLoopless :=
    disjointUnionCore_isLoopless L.core Rnet.core hDisjV_LR B_lr0 Finset.Subset.rfl L.hLoop Rnet.hLoop
      (by intro e he; rw [Finset.sdiff_self] at he; exact False.elim (Finset.notMem_empty _ he))
  have hEvalCore := homNode_evalCore P hq1 hd1 l r hDisjLR m0 cutMode cm_l cm_r vx vy vz xLM yLM yRM zRM
    hCutEven hCutLt hvxMem hvyMem hvzMem
    (fun i => by dsimp only [cm_l, vx]; simp [i.2])
    (fun i => by dsimp only [cm_l, vy]; simp [show ¬s + i.1 < s by omega, show s + i.1 < 2 * s by have := i.2; omega])
    (fun i => by dsimp only [cm_r, vy]; simp [show s ≤ s + i.1 ∧ s + i.1 < 2 * s by have := i.2; omega])
    (fun i => by
      dsimp only [cm_r, vz]
      simp [show ¬(s ≤ 2 * s + i.1 ∧ 2 * s + i.1 < 2 * s) by omega,
        show 2 * s ≤ 2 * s + i.1 ∧ 2 * s + i.1 < 3 * s by have := i.2; omega])
    (fun v hvy hnyz hnvx => by
      have hv1 := (Finset.mem_filter.mp (hCy ▸ hvy)).2
      have h1 : ¬v.1 < s := fun h => hnvx ⟨v.1, h⟩ (Fin.ext rfl)
      have h2 : ¬v.1 < 2 * s := fun h => hnyz (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvy,
        hCz.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩⟩,
        fun hX => by have := (Finset.mem_filter.mp (hCx ▸ hX)).2; omega⟩)
      dsimp only [cm_l]; simp [h1, h2])
    (fun v hvz hnyz hnvz => by
      have hv1 := (Finset.mem_filter.mp (hCz ▸ hvz)).2
      have h1 : ¬(s ≤ v.1 ∧ v.1 < 2 * s) := fun h => hnyz (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨
        hCy.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl h.2⟩, hvz⟩,
        fun hX => by have := (Finset.mem_filter.mp (hCx ▸ hX)).2; omega⟩)
      have h2 : ¬(2 * s ≤ v.1 ∧ v.1 < 3 * s) := fun h =>
        hnvz ⟨v.1 - 2 * s, by omega⟩ (Fin.ext (by dsimp only [vz]; omega))
      omega)
    hSplitEven hSplitGe hSplitInj hSplitDisj core_lr0 core_mm hDisjV_Core hIntLR0_MM hIntMM_LR0
    hBMM B_out rfl hBxSub hKMM_sub hInlLR0 hCutLInLR0 hCutRInLR0
    (fun pMid => by
      classical
      have hShEm : ((C_y ∩ C_z) \ C_x).filter (fun w => ∀ i : Fin s, vy i ≠ w) = ∅ := hRemEmpty
      let B_rhs := (L.core.boundary ∪ Rnet.core.boundary) \
          ((((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
            (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter
              fun w => ∀ i : Fin s, vy i ≠ w).image
            (fun v => (Sum.inr (shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat))
      have hBndEq : core_lr0.boundary =
          (disjointUnionCore L.core Rnet.core hDisjV_LR B_rhs Finset.sdiff_subset).boundary := by
        change L.core.boundary ∪ Rnet.core.boundary = B_rhs
        dsimp only [B_rhs]
        rw [show (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
          (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ i : Fin s, vy i ≠ w) = ∅
          from hShEm, Finset.image_empty, Finset.sdiff_empty]
      have hCastAux : ∀ (B1 B2 : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat))
          (h1 : B1 ⊆ L.core.boundary ∪ Rnet.core.boundary)
          (h2 : B2 ⊆ L.core.boundary ∪ Rnet.core.boundary)
          (hEq : (disjointUnionCore L.core Rnet.core hDisjV_LR B1 h1).boundary =
            (disjointUnionCore L.core Rnet.core hDisjV_LR B2 h2).boundary)
          (p : ModePos J_ext (disjointUnionCore L.core Rnet.core hDisjV_LR B1 h1).boundary),
          (disjointUnionCore L.core Rnet.core hDisjV_LR B1 h1).evalTensor p =
          (disjointUnionCore L.core Rnet.core hDisjV_LR B2 h2).evalTensor (equivPosOfEq hEq p) := by
        intro B1 B2 h1 h2 hEq p
        have hEq' : B1 = B2 := hEq
        subst hEq'; rfl
      have hCast := hCastAux B_lr0 B_rhs Finset.Subset.rfl Finset.sdiff_subset hBndEq pMid
      have hEv := hEvalLR0_raw.2 (equivPosOfEq hBndEq pMid)
      refine hCast.trans (hEv.trans (if_congr
        ⟨fun h => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_, ?_, ?_⟩⟩ rfl rfl))
      · intro e1 h1 e2 h2 v hv1 hv2 hnv; exact h.1 e1 h1 e2 h2 v hv1 hv2 hnv
      · intro e1 h1 e2 h2 v hv1 hv2; exact h.2.1 e1 h1 e2 h2 v hv1 hv2
      · intro e1 h1 e2 h2 v hv1 hv2; exact h.2.2.1 e1 h1 e2 h2 v hv1 hv2
      · intro e he v hv hvy hnr; exact h.2.2.2.1 e he v hv hvy hnr
      · intro e he v hv hvz hnr; exact h.2.2.2.2 e he v hv hvz hnr
      · intro e1 h1 e2 h2 v hv1 hv2 hnv; exact h.1 e1 h1 e2 h2 v hv1 hv2 hnv
      · intro e1 h1 e2 h2 v hv1 hv2; exact h.2.1 e1 h1 e2 h2 v hv1 hv2
      · intro e1 h1 e2 h2 v hv1 hv2; exact h.2.2.1 e1 h1 e2 h2 v hv1 hv2
      · intro e he v hv hvy hnr; exact h.2.2.2.1 e he v hv hvy hnr
      · intro e he v hv hvz hnr; exact h.2.2.2.2 e he v hv hvz hnr)
    hEvalMM
  let αList : List (Nat ⊕ Fin P.numE) := (List.finRange s).map fun i => Sum.inl (αV i)
  let βList : List (Nat ⊕ Fin P.numE) := (List.finRange s).map fun i => Sum.inl (βV i)
  let γList : List (Nat ⊕ Fin P.numE) := (List.finRange s).map fun i => Sum.inl (γV i)
  let T_core : BTree (Nat ⊕ Fin P.numE) :=
    foldLeftBTree.foldLeftBTreeAux
      (.node (foldLeftBTree.foldLeftBTreeAux L.T_core αList)
             (foldLeftBTree.foldLeftBTreeAux Rnet.T_core βList)) γList
  have hTL_eq : T_core.leaves.toFinset = core.verts.image Sum.inl ∪ (l.leaves ++ r.leaves).toFinset.image Sum.inr := by
    ext x
    simp only [T_core, foldLeftBTreeAux_leaves, BTree.leaves, List.toFinset_append, L.hTL, Rnet.hTL,
      core, core_lr0, disjointUnionCore, hVMM, αList, βList, γList, αV, βV, γV,
      List.toFinset_map, List.toFinset_finRange, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_Ico, List.mem_toFinset, List.mem_append]
    constructor
    · rintro ((((⟨z, hz, rfl⟩ | ⟨e, he, rfl⟩) | ⟨i, rfl⟩) | ((⟨z, hz, rfl⟩ | ⟨e, he, rfl⟩) | ⟨i, rfl⟩)) | ⟨i, rfl⟩)
      · exact Or.inl ⟨z, Or.inl (Or.inl hz), rfl⟩
      · exact Or.inr ⟨e, Or.inl he, rfl⟩
      · exact Or.inl ⟨v0 + 3 * i.1, Or.inr ⟨by omega, by have := i.2; omega⟩, rfl⟩
      · exact Or.inl ⟨z, Or.inl (Or.inr hz), rfl⟩
      · exact Or.inr ⟨e, Or.inr he, rfl⟩
      · exact Or.inl ⟨v0 + 3 * i.1 + 1, Or.inr ⟨by omega, by have := i.2; omega⟩, rfl⟩
      · exact Or.inl ⟨v0 + 3 * i.1 + 2, Or.inr ⟨by omega, by have := i.2; omega⟩, rfl⟩
    · rintro (⟨z, (hzL | hzR) | ⟨hlo, hhi⟩, rfl⟩ | ⟨e, heL | heR, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hzL, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨z, hzR, rfl⟩)))
      · have hd3 : (z - v0) / 3 < s := by omega
        have hm3 := Nat.div_add_mod (z - v0) 3
        rcases show (z - v0) % 3 = 0 ∨ (z - v0) % 3 = 1 ∨ (z - v0) % 3 = 2 by omega with h0 | h1 | h2
        · exact Or.inl (Or.inl (Or.inr ⟨⟨(z - v0) / 3, hd3⟩, congrArg Sum.inl (by dsimp; omega)⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨⟨(z - v0) / 3, hd3⟩, congrArg Sum.inl (by dsimp; omega)⟩))
        · exact Or.inr ⟨⟨(z - v0) / 3, hd3⟩, congrArg Sum.inl (by dsimp; omega)⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, heL, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨e, heR, rfl⟩)))
  have hArithAB : ∀ j, j ≤ s → d ^ j * q ^ (2 * (s - j) + u) ≤ M_t := fun j hj => by
    dsimp only [M_t]
    rw [Nat.pow_add, Nat.pow_mul]
    calc d ^ j * ((q ^ 2) ^ (s - j) * q ^ u)
        ≤ d ^ j * (d ^ (s - j) * q ^ u) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by simpa [sq] using hd) _))
      _ = d ^ (j + (s - j)) * q ^ u := by rw [Nat.pow_add]; ring
      _ = d ^ s * q ^ u := by rw [show j + (s - j) = s by omega]
  have hArithB0 : ∀ j, j ≤ s → d ^ j * q ^ (2 * (s - j) + 0) ≤ M_t := fun j hj => by
    refine le_trans ?_ (hArithAB j hj)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (by omega))
  have hArithD : ∀ j, j ≤ s → d ^ (s - j) * q ^ (2 * j + u) ≤ M_t := fun j hj => by
    dsimp only [M_t]
    rw [Nat.pow_add, Nat.pow_mul]
    calc d ^ (s - j) * ((q ^ 2) ^ j * q ^ u)
        ≤ d ^ (s - j) * (d ^ j * q ^ u) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by simpa [sq] using hd) _))
      _ = d ^ ((s - j) + j) * q ^ u := by rw [Nat.pow_add]; ring
      _ = d ^ s * q ^ u := by rw [show (s - j) + j = s by omega]
  have hMtPos : 1 ≤ M_t := Nat.mul_pos (Nat.one_le_pow s d hd1) (Nat.one_le_pow u q hq1)
  have hMtSq : M_t * M_t ≤ d ^ (2 * s + u) := by
    have hU : q ^ u * q ^ u ≤ d ^ u := by
      rw [← Nat.pow_add, show u + u = 2 * u by omega, Nat.pow_mul]
      exact Nat.pow_le_pow_left (by simpa [sq] using hd) u
    calc (d ^ s * q ^ u) * (d ^ s * q ^ u) = (d ^ s * d ^ s) * (q ^ u * q ^ u) := by ring
      _ = d ^ (2 * s) * (q ^ u * q ^ u) := by rw [← Nat.pow_add, show s + s = 2 * s by omega]
      _ ≤ d ^ (2 * s) * d ^ u := Nat.mul_le_mul_left _ hU
      _ = d ^ (2 * s + u) := (Nat.pow_add d (2 * s) u).symm
  refine ⟨{
    core := core
    hB := rfl
    v1 := Rnet.v1
    m1 := Rnet.m1
    T_core := T_core
    M_int := M_t
    hv01 := le_trans hv01 (le_trans L.hv01 Rnet.hv01)
    hm01 := le_trans hm01 (le_trans L.hm01 Rnet.hm01)
    hMIntPos := hMtPos
    hMIntSq := hMtSq
    hVSub := fun z hz => by
      rcases Finset.mem_union.mp hz with hLR | hMM
      · rcases Finset.mem_union.mp hLR with hL | hR
        · have := Finset.mem_Ico.mp (L.hVSub hL)
          exact Finset.mem_Ico.mpr ⟨le_trans hv01 this.1, lt_of_lt_of_le this.2 Rnet.hv01⟩
        · have := Finset.mem_Ico.mp (Rnet.hVSub hR)
          exact Finset.mem_Ico.mpr ⟨le_trans hv01 (le_trans L.hv01 this.1), this.2⟩
      · have := Finset.mem_Ico.mp (hVMM ▸ hMM)
        exact Finset.mem_Ico.mpr ⟨this.1, lt_of_lt_of_le this.2 (le_trans L.hv01 Rnet.hv01)⟩
    hInrM := fun n hn => by
      rcases Finset.mem_union.mp hn with hLR | hMM
      · rcases Finset.mem_union.mp hLR with hL | hR
        · rcases L.hInrM n hL with ⟨v, hv, rfl⟩ | hnI
          · have hv1 := (Finset.mem_filter.mp (hCy ▸ hv)).2
            dsimp only [cm_l]; split_ifs with a1 a2
            · exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitGe ⟨v.1, a1⟩).1,
                lt_of_lt_of_le (hSplitLt ⟨v.1, a1⟩).1 (le_trans L.hm01 Rnet.hm01)⟩)
            · exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitGe ⟨v.1 - s, by omega⟩).2.1,
                lt_of_lt_of_le (hSplitLt ⟨v.1 - s, by omega⟩).2.1 (le_trans L.hm01 Rnet.hm01)⟩)
            · exact Or.inl ⟨v, hCx.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr (by omega)⟩, rfl⟩
          · have := Finset.mem_Ico.mp hnI
            exact Or.inr (Finset.mem_Ico.mpr ⟨le_trans hm01 this.1, lt_of_lt_of_le this.2 Rnet.hm01⟩)
        · rcases Rnet.hInrM n hR with ⟨v, hv, rfl⟩ | hnI
          · have hv1 := (Finset.mem_filter.mp (hCz ▸ hv)).2
            dsimp only [cm_r]; split_ifs with a1 a2
            · exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitGe ⟨v.1 - s, by omega⟩).2.2.1,
                lt_of_lt_of_le (hSplitLt ⟨v.1 - s, by omega⟩).2.2.1 (le_trans L.hm01 Rnet.hm01)⟩)
            · exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitGe ⟨v.1 - 2 * s, by omega⟩).2.2.2,
                lt_of_lt_of_le (hSplitLt ⟨v.1 - 2 * s, by omega⟩).2.2.2.1 (le_trans L.hm01 Rnet.hm01)⟩)
            · omega
          · have := Finset.mem_Ico.mp hnI
            exact Or.inr (Finset.mem_Ico.mpr ⟨le_trans hm01 (le_trans L.hm01 this.1), this.2⟩)
      · rw [hMMM] at hMM; rcases Finset.mem_union.mp hMM with hB | hR
        · rw [hBMM] at hB; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitGe i).1,
              lt_of_lt_of_le (hSplitLt i).1 (le_trans L.hm01 Rnet.hm01)⟩)
          · exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitGe i).2.1,
              lt_of_lt_of_le (hSplitLt i).2.1 (le_trans L.hm01 Rnet.hm01)⟩)
          · exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitGe i).2.2.1,
              lt_of_lt_of_le (hSplitLt i).2.2.1 (le_trans L.hm01 Rnet.hm01)⟩)
          · exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitGe i).2.2.2,
              lt_of_lt_of_le (hSplitLt i).2.2.2.1 (le_trans L.hm01 Rnet.hm01)⟩)
          · exact Or.inl ⟨vx i, (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).1, rfl⟩
          · exact Or.inl ⟨vz i, (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).1, rfl⟩
        · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hR; cases hEq
          exact Or.inr (Finset.mem_Ico.mpr ⟨by dsimp only [rM]; omega,
            lt_of_lt_of_le (hSplitLt i).2.2.2.2 (le_trans L.hm01 Rnet.hm01)⟩)
    hInlM := fun p hp => by
      rcases Finset.mem_union.mp hp with hLR | hMM
      · rcases Finset.mem_union.mp hLR with hL | hR
        · have := L.hInlM p hL; exact ⟨List.mem_append_left _ this.1, this.2⟩
        · have := Rnet.hInlM p hR; exact ⟨List.mem_append_right _ this.1, this.2⟩
      · rw [hMMM] at hMM; rcases Finset.mem_union.mp hMM with hB | hR
        · rw [hBMM] at hB; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with h | h | h | h | h | h <;> cases h
        · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hR; cases hEq
    hLoop := disjointUnionCore_isLoopless core_lr0 core_mm hDisjV_Core B_out hBxSub
      hLoopLR0 hLoopMM hKMM_sub
    hEval := hEvalCore
    hTNd := by
      have hNdα : αList.Nodup := (List.nodup_finRange s).map fun a b h =>
        Fin.ext (by have := Sum.inl.inj h; dsimp only [αV] at this; omega)
      have hNdβ : βList.Nodup := (List.nodup_finRange s).map fun a b h =>
        Fin.ext (by have := Sum.inl.inj h; dsimp only [βV] at this; omega)
      have hNdγ : γList.Nodup := (List.nodup_finRange s).map fun a b h =>
        Fin.ext (by have := Sum.inl.inj h; dsimp only [γV] at this; omega)
      have hDisjLα : ∀ x ∈ L.T_core.leaves, x ∉ αList := fun x hx hα => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hα
        rcases Finset.mem_union.mp (L.hTL ▸ List.mem_toFinset.mpr hx) with h1 | h2
        · obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp h1
          have hz1 := (Finset.mem_Ico.mp (L.hVSub hz)).1; have hz2 := Sum.inl.inj hEq
          dsimp only [v1, αV] at hz1 hz2; have := i.2; omega
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2; cases hEq
      have hDisjRβ : ∀ x ∈ Rnet.T_core.leaves, x ∉ βList := fun x hx hβ => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hβ
        rcases Finset.mem_union.mp (Rnet.hTL ▸ List.mem_toFinset.mpr hx) with h1 | h2
        · obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp h1
          have hz1 := (Finset.mem_Ico.mp (Rnet.hVSub hz)).1; have hz0 := L.hv01; have hz2 := Sum.inl.inj hEq
          dsimp only [v1, βV] at hz1 hz0 hz2; have := i.2; omega
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2; cases hEq
      have hNdLα : (foldLeftBTree.foldLeftBTreeAux L.T_core αList).leaves.Nodup := by
        rw [foldLeftBTreeAux_leaves, List.nodup_append]
        exact ⟨L.hTNd, hNdα, fun x hx y hy hEq => hDisjLα x hx (hEq ▸ hy)⟩
      have hNdRβ : (foldLeftBTree.foldLeftBTreeAux Rnet.T_core βList).leaves.Nodup := by
        rw [foldLeftBTreeAux_leaves, List.nodup_append]
        exact ⟨Rnet.hTNd, hNdβ, fun x hx y hy hEq => hDisjRβ x hx (hEq ▸ hy)⟩
      have hDisjLαRβ : ∀ x ∈ (foldLeftBTree.foldLeftBTreeAux L.T_core αList).leaves,
          x ∉ (foldLeftBTree.foldLeftBTreeAux Rnet.T_core βList).leaves := fun x h1 h2 => by
        rw [foldLeftBTreeAux_leaves, List.mem_append] at h1 h2
        rcases h1 with hL | hα <;> rcases h2 with hR | hβ
        · rcases Finset.mem_union.mp (L.hTL ▸ List.mem_toFinset.mpr hL) with a | a <;>
          rcases Finset.mem_union.mp (Rnet.hTL ▸ List.mem_toFinset.mpr hR) with b | b
          · obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp a; obtain ⟨u2, hu2, hEq⟩ := Finset.mem_image.mp b
            exact Finset.disjoint_left.mp hDisjV_LR hu1 (Sum.inl.inj hEq ▸ hu2)
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp a; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp b; cases hEq
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp a; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp b; cases hEq
          · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp a; obtain ⟨e2, he2, hEq⟩ := Finset.mem_image.mp b
            exact hDisjLR e1 (List.mem_toFinset.mp he1) (Sum.inr.inj hEq ▸ List.mem_toFinset.mp he2)
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hβ
          rcases Finset.mem_union.mp (L.hTL ▸ List.mem_toFinset.mpr hL) with a | a
          · obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp a
            have hz1 := (Finset.mem_Ico.mp (L.hVSub hz)).1; have hz2 := Sum.inl.inj hEq
            dsimp only [v1, βV] at hz1 hz2; have := i.2; omega
          · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp a; cases hEq
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hα
          rcases Finset.mem_union.mp (Rnet.hTL ▸ List.mem_toFinset.mpr hR) with b | b
          · obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp b
            have hz1 := (Finset.mem_Ico.mp (Rnet.hVSub hz)).1; have hz0 := L.hv01; have hz2 := Sum.inl.inj hEq
            dsimp only [v1, αV] at hz1 hz0 hz2; have := i.2; omega
          · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp b; cases hEq
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hα; obtain ⟨j, _, hEq⟩ := List.mem_map.mp hβ
          have := Sum.inl.inj hEq; dsimp only [αV, βV] at this; omega
      dsimp only [T_core]
      rw [foldLeftBTreeAux_leaves, List.nodup_append]
      refine ⟨?_, hNdγ, fun x hx y hy hEq => ?_⟩
      · rw [BTree.leaves, List.nodup_append]
        exact ⟨hNdLα, hNdRβ, fun x hx y hy hEq => hDisjLαRβ x hx (hEq ▸ hy)⟩
      · subst hEq
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        rw [BTree.leaves, List.mem_append, foldLeftBTreeAux_leaves, foldLeftBTreeAux_leaves,
          List.mem_append, List.mem_append] at hx
        rcases hx with (hL | hα) | (hR | hβ)
        · rcases Finset.mem_union.mp (L.hTL ▸ List.mem_toFinset.mpr hL) with a | a
          · obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp a
            have hz1 := (Finset.mem_Ico.mp (L.hVSub hz)).1; have hz2 := Sum.inl.inj hEq
            dsimp only [v1, γV] at hz1 hz2; have := j.2; omega
          · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp a; cases hEq
        · obtain ⟨i, _, hEq⟩ := List.mem_map.mp hα
          have := Sum.inl.inj hEq; dsimp only [αV, γV] at this; omega
        · rcases Finset.mem_union.mp (Rnet.hTL ▸ List.mem_toFinset.mpr hR) with b | b
          · obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp b
            have hz1 := (Finset.mem_Ico.mp (Rnet.hVSub hz)).1; have hz0 := L.hv01; have hz2 := Sum.inl.inj hEq
            dsimp only [v1, γV] at hz1 hz0 hz2; have := j.2; omega
          · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp b; cases hEq
        · obtain ⟨i, _, hEq⟩ := List.mem_map.mp hβ
          have := Sum.inl.inj hEq; dsimp only [βV, γV] at this; omega
    hTL := hTL_eq
    hCost := fun D sockId sockSet hS hC hSInj hDisjSC hCNS hSS hBA hIC =>
      homSubNet_merge_cliqueMM_cost hq1 hd hd1 l r hDisjLR hCy hCz hCx v0 m0 cutMode hCutEven hCutLt
        L Rnet hLM hRM core_mm hBMM hVMM hMMM hIncMM hDisjV_LR hIntL_R hIntR_L hDisjV_Core hIntLR0_MM
        B_out hBxSub T_core rfl hTL_eq D sockId sockSet hS hC hSInj hDisjSC hCNS hSS hBA hIC },
    le_rfl⟩

/-- **Parametric Nešetřil–Poljak Clique Tensor Network (`arXiv Lemma 5.11`):**
for every `[CommRing R]`, every rank-`d` `q × q` matrix-multiplication decomposition
`B : BilinearDecomp R (matMulTensor R q q q) d` (`2 ≤ q`, `q^2 ≤ d`), every `s ≥ 1`, `u ≥ 0`
(so `v = 3 * s + u ≥ 3`), and every `k ≥ 1`, the `k`-th Kronecker power of the `K_v` homomorphism
count form has tensor-network complexity at most `d * (d^s * q^u)^k`. -/
theorem clique_kroneckerPow_cost_le {R : Type} [CommRing R] {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d)
    (B : BilinearDecomp R (matMulTensor R q q q) d)
    (s u : Nat) (hs : 1 ≤ s) (k : Nat) (hk : 1 ≤ k) :
    let hq1 : 1 ≤ q := by omega
    ((homCountMap R (completeGraphHypergraph (3 * s + u)) q hq1).kroneckerPow k).mapCost ≤
      d * (d ^ s * q ^ u) ^ k := by
  intro hq1
  have hd1 : 1 ≤ d := by nlinarith
  let P := completeGraphHypergraph (3 * s + u)
  let A := homCountMap R P q hq1
  let M_t := d ^ s * q ^ u
  let inP1 : Fin (3 * s + u) → Bool := fun x => decide (x.1 < 2 * s ∨ 3 * s ≤ x.1)
  let inP2 : Fin (3 * s + u) → Bool := fun x => decide (x.1 < s ∨ 2 * s ≤ x.1)
  let isG1 : Fin P.numE → Bool := fun e =>
    let p := (cliquePairs (3 * s + u)).get e; inP1 p.1 && inP1 p.2
  let isG2 : Fin P.numE → Bool := fun e =>
    let p := (cliquePairs (3 * s + u)).get e; !isG1 e && (inP2 p.1 && inP2 p.2)
  let isG3 : Fin P.numE → Bool := fun e => !isG1 e && !isG2 e
  let G1 : List (Fin P.numE) := (List.finRange P.numE).filter isG1
  let G2 : List (Fin P.numE) := (List.finRange P.numE).filter isG2
  let G3 : List (Fin P.numE) := (List.finRange P.numE).filter isG3
  have hP1Card : (Finset.univ.filter fun v : Fin P.numV => v.1 < 2 * s ∨ 3 * s ≤ v.1).card ≤ 2 * s + u := by
    have hSub : (Finset.univ.filter fun v : Fin P.numV => v.1 < 2 * s ∨ 3 * s ≤ v.1) ⊆
        (Finset.univ : Finset (Fin (2 * s + u))).image (fun i =>
          if h1 : i.1 < 2 * s then (⟨i.1, by change i.1 < 3 * s + u; omega⟩ : Fin P.numV)
          else (⟨i.1 + s, by have := i.2; change i.1 + s < 3 * s + u; omega⟩ : Fin P.numV)) := by
      intro v hv; have hv1 := (Finset.mem_filter.mp hv).2; have hvLt : v.1 < 3 * s + u := v.2
      by_cases h1 : v.1 < 2 * s
      · exact Finset.mem_image.mpr ⟨⟨v.1, by omega⟩, Finset.mem_univ _, by simp [h1]⟩
      · exact Finset.mem_image.mpr ⟨⟨v.1 - s, by omega⟩, Finset.mem_univ _,
          by simp only [show ¬(v.1 - s < 2 * s) by omega, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)⟩
    exact le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le (by simp))
  have hP2Card : (Finset.univ.filter fun v : Fin P.numV => v.1 < s ∨ 2 * s ≤ v.1).card ≤ 2 * s + u := by
    have hSub : (Finset.univ.filter fun v : Fin P.numV => v.1 < s ∨ 2 * s ≤ v.1) ⊆
        (Finset.univ : Finset (Fin (2 * s + u))).image (fun i =>
          if h1 : i.1 < s then (⟨i.1, by change i.1 < 3 * s + u; omega⟩ : Fin P.numV)
          else (⟨i.1 + s, by have := i.2; change i.1 + s < 3 * s + u; omega⟩ : Fin P.numV)) := by
      intro v hv; have hv1 := (Finset.mem_filter.mp hv).2; have hvLt : v.1 < 3 * s + u := v.2
      by_cases h1 : v.1 < s
      · exact Finset.mem_image.mpr ⟨⟨v.1, by omega⟩, Finset.mem_univ _, by simp [h1]⟩
      · exact Finset.mem_image.mpr ⟨⟨v.1 - s, by omega⟩, Finset.mem_univ _,
          by simp only [show ¬(v.1 - s < s) by omega, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)⟩
    exact le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le (by simp))
  have hP3Card : (Finset.univ.filter fun v : Fin P.numV => s ≤ v.1 ∧ v.1 < 3 * s).card ≤ 2 * s + u := by
    have hSub : (Finset.univ.filter fun v : Fin P.numV => s ≤ v.1 ∧ v.1 < 3 * s) ⊆
        (Finset.univ : Finset (Fin (2 * s))).image
          (fun i => (⟨s + i.1, by have := i.2; change s + i.1 < 3 * s + u; omega⟩ : Fin P.numV)) := by
      intro v hv; have := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨⟨v.1 - s, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    exact le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le (by simp))
  have hMtPos : 1 ≤ M_t := Nat.mul_pos (Nat.one_le_pow s d hd1) (Nat.one_le_pow u q hq1)
  have hPowLeMt : q ^ (2 * s + u) ≤ M_t := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith) s)
  have hMtSq : M_t * M_t ≤ d ^ (2 * s + u) := by
    have hU : q ^ u * q ^ u ≤ d ^ u := by
      rw [← Nat.pow_add, show u + u = 2 * u by omega, Nat.pow_mul]
      exact Nat.pow_le_pow_left (by nlinarith) u
    calc (d ^ s * q ^ u) * (d ^ s * q ^ u) = (d ^ s * d ^ s) * (q ^ u * q ^ u) := by ring
      _ = d ^ (2 * s) * (q ^ u * q ^ u) := by rw [← Nat.pow_add, show s + s = 2 * s by omega]
      _ ≤ d ^ (2 * s) * d ^ u := Nat.mul_le_mul_left _ hU
      _ = d ^ (2 * s + u) := (Nat.pow_add d (2 * s) u).symm
  -- Partition facts for `G1`, `G2`, `G3`: nonempty, nodup, pairwise disjoint, cover all edges, exact vertex supports.
  have hG1NE : G1 ≠ [] := by
    obtain ⟨e, he⟩ := List.mem_iff_get.mp (mem_cliquePairs_iff.mpr
      (show (⟨0, by omega⟩ : Fin (3 * s + u)).1 < (⟨1, by omega⟩ : Fin (3 * s + u)).1 by dsimp; omega))
    intro hNil; have hMem : e ∈ G1 := List.mem_filter.mpr ⟨List.mem_finRange e, by
      dsimp only [isG1, inP1]; rw [he]; simp [show 0 < 2 * s by omega, show 1 < 2 * s by omega]⟩
    rw [hNil] at hMem; cases hMem
  have hG2NE : G2 ≠ [] := by
    obtain ⟨e, he⟩ := List.mem_iff_get.mp (mem_cliquePairs_iff.mpr
      (show (⟨0, by omega⟩ : Fin (3 * s + u)).1 < (⟨2 * s, by omega⟩ : Fin (3 * s + u)).1 by dsimp; omega))
    intro hNil; have hMem : e ∈ G2 := List.mem_filter.mpr ⟨List.mem_finRange e, by
      dsimp only [isG2, isG1, inP1, inP2]; rw [he]
      simp [show 0 < s by omega, show ¬(2 * s < 2 * s ∨ 3 * s ≤ 2 * s) by omega]⟩
    rw [hNil] at hMem; cases hMem
  have hG3NE : G3 ≠ [] := by
    obtain ⟨e, he⟩ := List.mem_iff_get.mp (mem_cliquePairs_iff.mpr
      (show (⟨s, by omega⟩ : Fin (3 * s + u)).1 < (⟨2 * s, by omega⟩ : Fin (3 * s + u)).1 by dsimp; omega))
    intro hNil; have hMem : e ∈ G3 := List.mem_filter.mpr ⟨List.mem_finRange e, by
      dsimp only [isG3, isG2, isG1, inP1, inP2]; rw [he]
      simp [show ¬(2 * s < 2 * s ∨ 3 * s ≤ 2 * s) by omega, show ¬(s < s ∨ 2 * s ≤ s) by omega]
      omega⟩
    rw [hNil] at hMem; cases hMem
  have hIncG1 : ∀ e ∈ G1, ∀ v : Fin (3 * s + u), P.inc e v = true → v.1 < 2 * s ∨ 3 * s ≤ v.1 := by
    intro e he v hv
    have h1 := (List.mem_filter.mp he).2; dsimp only [isG1, inP1] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases (completeGraphHypergraph_inc_iff e v).mp hv with rfl | rfl <;> [exact h1.1; exact h1.2]
  have hIncG2 : ∀ e ∈ G2, ∀ v : Fin (3 * s + u), P.inc e v = true → v.1 < s ∨ 2 * s ≤ v.1 := by
    intro e he v hv
    have h1 := (List.mem_filter.mp he).2; dsimp only [isG2, inP2] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases (completeGraphHypergraph_inc_iff e v).mp hv with rfl | rfl <;> [exact h1.2.1; exact h1.2.2]
  have hIncG3 : ∀ e ∈ G3, ∀ v : Fin (3 * s + u), P.inc e v = true → s ≤ v.1 ∧ v.1 < 3 * s := by
    intro e he v hv
    have h1 := (List.mem_filter.mp he).2; dsimp only [isG3, isG2, isG1, inP1, inP2] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_false_iff_not, decide_eq_true_eq] at h1
    have hlt := cliquePairs_get_lt e
    rcases (completeGraphHypergraph_inc_iff e v).mp hv with rfl | rfl <;> omega
  have hCover : ∀ e : Fin P.numE, e ∈ G1 ∨ e ∈ G2 ∨ e ∈ G3 := fun e => by
    by_cases h1 : isG1 e = true
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange e, h1⟩)
    · by_cases h2 : isG2 e = true
      · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨List.mem_finRange e, h2⟩))
      · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨List.mem_finRange e, by
          dsimp only [isG3]; simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]⟩))
  have hDisj13 : ∀ e, e ∈ G1 → e ∈ G3 → False := fun e h1 h3 => by
    have a := (List.mem_filter.mp h1).2; have b := (List.mem_filter.mp h3).2
    dsimp only [isG3] at b; simp [a] at b
  have hDisj12 : ∀ e, e ∈ G1 → e ∈ G2 → False := fun e h1 h2 => by
    have a := (List.mem_filter.mp h1).2; have b := (List.mem_filter.mp h2).2
    dsimp only [isG2] at b; simp [a] at b
  have hDisj32 : ∀ e, e ∈ G3 → e ∈ G2 → False := fun e h3 h2 => by
    have a := (List.mem_filter.mp h3).2; have b := (List.mem_filter.mp h2).2
    dsimp only [isG3] at a; simp [b] at a
  -- Exact cut boundaries of `G1`, `G3`, and `G1 ++ G3`.
  have hCutG1 : (cutBoundary P G1).toFinset =
      Finset.univ.filter fun v : Fin P.numV => v.1 < 2 * s ∨ 3 * s ≤ v.1 := by
    ext v
    have hvLt : v.1 < 3 * s + u := v.2
    simp only [List.mem_toFinset, mem_cutBoundary_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e1, he1, hi1⟩, _⟩; exact hIncG1 e1 he1 v hi1
    · intro hv
      have hOut : ∃ e2, e2 ∉ G1 ∧ P.inc e2 v = true := by
        obtain ⟨e2, hi2, hi2'⟩ := completeGraphHypergraph_exists_edge (v := 3 * s + u) (i := (v : Fin (3 * s + u)))
          (j := (⟨2 * s, by omega⟩ : Fin (3 * s + u)))
          (fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega)
        exact ⟨e2, fun hIn => by have := hIncG1 e2 hIn ⟨2 * s, by omega⟩ hi2'; dsimp at this; omega, hi2⟩
      refine ⟨?_, hOut⟩
      by_cases hv0 : v.1 = 0
      · let v1' : Fin (3 * s + u) := ⟨1, by omega⟩
        obtain ⟨e1, hi1, hi1'⟩ := completeGraphHypergraph_exists_edge (v := 3 * s + u) (i := (v : Fin (3 * s + u)))
          (j := v1') (fun hEq => by have := congrArg Fin.val hEq; dsimp only [v1'] at this; omega)
        refine ⟨e1, List.mem_filter.mpr ⟨List.mem_finRange e1, ?_⟩, hi1⟩
        have h1 := (completeGraphHypergraph_inc_iff e1 v).mp hi1
        have h2 := (completeGraphHypergraph_inc_iff e1 v1').mp hi1'
        have hne : (v : Fin (3 * s + u)) ≠ v1' := fun h => by
          have := congrArg Fin.val h; dsimp only [v1'] at this; omega
        dsimp only [isG1, inP1]; simp only [Bool.and_eq_true, decide_eq_true_eq]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact False.elim (hne (h1.trans h2.symm))
        · rw [← h1, ← h2]; exact ⟨hv, Or.inl (by dsimp only [v1']; omega)⟩
        · rw [← h1, ← h2]; exact ⟨Or.inl (by dsimp only [v1']; omega), hv⟩
        · exact False.elim (hne (h1.trans h2.symm))
      · let v0' : Fin (3 * s + u) := ⟨0, by omega⟩
        obtain ⟨e1, hi1, hi1'⟩ := completeGraphHypergraph_exists_edge (v := 3 * s + u) (i := (v : Fin (3 * s + u)))
          (j := v0') (fun hEq => by have := congrArg Fin.val hEq; dsimp only [v0'] at this; omega)
        refine ⟨e1, List.mem_filter.mpr ⟨List.mem_finRange e1, ?_⟩, hi1⟩
        have h1 := (completeGraphHypergraph_inc_iff e1 v).mp hi1
        have h2 := (completeGraphHypergraph_inc_iff e1 v0').mp hi1'
        have hne : (v : Fin (3 * s + u)) ≠ v0' := fun h => by
          have := congrArg Fin.val h; dsimp only [v0'] at this; omega
        dsimp only [isG1, inP1]; simp only [Bool.and_eq_true, decide_eq_true_eq]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact False.elim (hne (h1.trans h2.symm))
        · rw [← h1, ← h2]; exact ⟨hv, Or.inl (by dsimp only [v0']; omega)⟩
        · rw [← h1, ← h2]; exact ⟨Or.inl (by dsimp only [v0']; omega), hv⟩
        · exact False.elim (hne (h1.trans h2.symm))
  have hCutG3 : (cutBoundary P G3).toFinset =
      Finset.univ.filter fun v : Fin P.numV => s ≤ v.1 ∧ v.1 < 3 * s := by
    ext v
    have hvLt : v.1 < 3 * s + u := v.2
    simp only [List.mem_toFinset, mem_cutBoundary_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e1, he1, hi1⟩, _⟩; exact hIncG3 e1 he1 v hi1
    · intro hv
      have hOut : ∃ e2, e2 ∉ G3 ∧ P.inc e2 v = true := by
        obtain ⟨e2, hi2, hi2'⟩ := completeGraphHypergraph_exists_edge (v := 3 * s + u) (i := (v : Fin (3 * s + u)))
          (j := (⟨0, by omega⟩ : Fin (3 * s + u)))
          (fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega)
        exact ⟨e2, fun hIn => by have := hIncG3 e2 hIn ⟨0, by omega⟩ hi2'; dsimp at this; omega, hi2⟩
      refine ⟨?_, hOut⟩
      by_cases hv2 : v.1 < 2 * s
      · obtain ⟨e1, hi1, hi1'⟩ := completeGraphHypergraph_exists_edge (v := 3 * s + u) (i := (v : Fin (3 * s + u)))
          (j := (⟨2 * s, by omega⟩ : Fin (3 * s + u)))
          (fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega)
        refine ⟨e1, ?_, hi1⟩
        rcases hCover e1 with h1 | h2 | h3
        · exact False.elim (by have := hIncG1 e1 h1 ⟨2 * s, by omega⟩ hi1'; dsimp at this; omega)
        · exact False.elim (by have := hIncG2 e1 h2 v hi1; omega)
        · exact h3
      · obtain ⟨e1, hi1, hi1'⟩ := completeGraphHypergraph_exists_edge (v := 3 * s + u) (i := (v : Fin (3 * s + u)))
          (j := (⟨s, by omega⟩ : Fin (3 * s + u)))
          (fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega)
        refine ⟨e1, ?_, hi1⟩
        rcases hCover e1 with h1 | h2 | h3
        · exact False.elim (by have := hIncG1 e1 h1 v hi1; omega)
        · exact False.elim (by have := hIncG2 e1 h2 ⟨s, by omega⟩ hi1'; dsimp at this; omega)
        · exact h3
  have hCutG13 : (cutBoundary P (G1 ++ G3)).toFinset =
      Finset.univ.filter fun v : Fin P.numV => v.1 < s ∨ 2 * s ≤ v.1 := by
    ext v
    have hvLt : v.1 < 3 * s + u := v.2
    simp only [List.mem_toFinset, mem_cutBoundary_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨e2, he2N, hi2⟩⟩
      have he2 : e2 ∈ G2 := by
        rcases hCover e2 with h1 | h2 | h3
        · exact False.elim (he2N (List.mem_append_left _ h1))
        · exact h2
        · exact False.elim (he2N (List.mem_append_right _ h3))
      exact hIncG2 e2 he2 v hi2
    · intro hv
      constructor
      · by_cases hv2 : v.1 < 2 * s ∨ 3 * s ≤ v.1
        · have hvG1 : v ∈ (cutBoundary P G1).toFinset := hCutG1.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩
          obtain ⟨⟨e1, he1, hi1⟩, _⟩ := (mem_cutBoundary_iff P G1 v).mp (List.mem_toFinset.mp hvG1)
          exact ⟨e1, List.mem_append_left _ he1, hi1⟩
        · have hvG3 : v ∈ (cutBoundary P G3).toFinset :=
            hCutG3.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
          obtain ⟨⟨e1, he1, hi1⟩, _⟩ := (mem_cutBoundary_iff P G3 v).mp (List.mem_toFinset.mp hvG3)
          exact ⟨e1, List.mem_append_right _ he1, hi1⟩
      · by_cases hvs : v.1 < s ∨ 3 * s ≤ v.1
        · obtain ⟨e2, hi2, hi2'⟩ := completeGraphHypergraph_exists_edge (v := 3 * s + u) (i := (v : Fin (3 * s + u)))
            (j := (⟨2 * s, by omega⟩ : Fin (3 * s + u)))
            (fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega)
          refine ⟨e2, fun hIn => ?_, hi2⟩
          rcases List.mem_append.mp hIn with h1 | h3
          · have := hIncG1 e2 h1 ⟨2 * s, by omega⟩ hi2'; dsimp at this; omega
          · have := hIncG3 e2 h3 v hi2; omega
        · obtain ⟨e2, hi2, hi2'⟩ := completeGraphHypergraph_exists_edge (v := 3 * s + u) (i := (v : Fin (3 * s + u)))
            (j := (⟨0, by omega⟩ : Fin (3 * s + u)))
            (fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega)
          refine ⟨e2, fun hIn => ?_, hi2⟩
          rcases List.mem_append.mp hIn with h1 | h3
          · have := hIncG1 e2 h1 v hi2; omega
          · have := hIncG3 e2 h3 ⟨0, by omega⟩ hi2'; dsimp at this; omega
  -- Build `t1`, `t3`, `t2` via `homSubNet_of_edgeList`.
  obtain ⟨t1, ht1, hBuild1⟩ := homSubNet_of_edgeList (R := R) P hq hd
    (Finset.univ.filter fun v : Fin (3 * s + u) => v.1 < 2 * s ∨ 3 * s ≤ v.1) (2 * s + u) M_t
    hP1Card hMtPos hPowLeMt hMtSq G1 hG1NE ((List.nodup_finRange P.numE).filter _)
    (fun e he v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hIncG1 e he v hv⟩)
  obtain ⟨t3, ht3, hBuild3⟩ := homSubNet_of_edgeList (R := R) P hq hd
    (Finset.univ.filter fun v : Fin (3 * s + u) => s ≤ v.1 ∧ v.1 < 3 * s) (2 * s + u) M_t
    hP3Card hMtPos hPowLeMt hMtSq G3 hG3NE ((List.nodup_finRange P.numE).filter _)
    (fun e he v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hIncG3 e he v hv⟩)
  obtain ⟨t2, ht2, hBuild2⟩ := homSubNet_of_edgeList (R := R) P hq hd
    (Finset.univ.filter fun v : Fin (3 * s + u) => v.1 < s ∨ 2 * s ≤ v.1) (2 * s + u) M_t
    hP2Card hMtPos hPowLeMt hMtSq G2 hG2NE ((List.nodup_finRange P.numE).filter _)
    (fun e he v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hIncG2 e he v hv⟩)
  -- Build `S_root` for `.node (.node t1 t3) t2`!
  let rootTree : BTree (Fin P.numE) := .node (.node t1 t3) t2
  have hCov : ∀ e : Fin P.numE, e ∈ rootTree.leaves := fun e => by
    simp only [rootTree, BTree.leaves, ht1, ht3, ht2, List.mem_append]
    rcases hCover e with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
    · exact Or.inl (Or.inr h3)
  have hCutEmpty : (cutBoundary P ((BTree.node t1 t3).leaves ++ t2.leaves)).toFinset = ∅ := by
    ext v; simp only [List.mem_toFinset, Finset.notMem_empty, iff_false]
    intro hv; obtain ⟨_, ⟨e2, he2, _⟩⟩ := (mem_cutBoundary_iff P _ v).mp hv
    exact he2 (hCov e2)
  have hCutG2Sub : (cutBoundary P t2.leaves).toFinset ⊆
      Finset.univ.filter fun v : Fin (3 * s + u) => v.1 < s ∨ 2 * s ≤ v.1 := by
    rw [ht2]; intro v hv
    obtain ⟨⟨e1, he1, hi1⟩, _⟩ := (mem_cutBoundary_iff P G2 v).mp (List.mem_toFinset.mp hv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hIncG2 e1 he1 v hi1⟩
  obtain ⟨S_root, hSM⟩ := homSubNet_merge_zeroMM (R := R) P hq1 hd hd1 (.node t1 t3) t2
    (fun e h1 h2 => by
      simp only [BTree.leaves, ht1, ht3, ht2, List.mem_append] at h1 h2
      rcases h1 with hG1 | hG3
      · exact hDisj12 e hG1 h2
      · exact hDisj32 e hG3 h2)
    0 0 (2 * s + u) M_t (fun _ => 0)
    (fun _ _ => rfl)
    (fun v hv => by rw [hCutEmpty] at hv; exact False.elim (Finset.notMem_empty _ hv))
    (fun v hv => by rw [hCutEmpty] at hv; exact False.elim (Finset.notMem_empty _ hv))
    (by
      have hSub : (cutBoundary P (BTree.node t1 t3).leaves).toFinset ∪ (cutBoundary P t2.leaves).toFinset ⊆
          Finset.univ.filter fun v : Fin (3 * s + u) => v.1 < s ∨ 2 * s ≤ v.1 := by
        refine Finset.union_subset ?_ hCutG2Sub
        change (cutBoundary P (t1.leaves ++ t3.leaves)).toFinset ⊆ _
        rw [ht1, ht3, hCutG13]; exact Finset.Subset.rfl
      exact le_trans (Finset.card_le_card hSub) hP2Card)
    hMtPos hPowLeMt hMtSq
    (fun v_l m_l cm_l hEv hLt hInj =>
      homSubNet_merge_cliqueMM hq hd hs B t1 t3 (fun e h1 h3 => hDisj13 e (ht1 ▸ h1) (ht3 ▸ h3))
        (ht1.symm ▸ hCutG1) (ht3.symm ▸ hCutG3) (by rw [ht1, ht3]; exact hCutG13)
        v_l m_l cm_l hEv hLt hInj
        (fun vl ml cml he hl hi => hBuild1 vl ml cml (ht1 ▸ he) (ht1 ▸ hl) (ht1 ▸ hi))
        (fun vr mr cmr he hl hi => hBuild3 vr mr cmr (ht3 ▸ he) (ht3 ▸ hl) (ht3 ▸ hi)))
    (fun v_r m_r cm_r hEv hLt hInj => hBuild2 v_r m_r cm_r (ht2 ▸ hEv) (ht2 ▸ hLt) (ht2 ▸ hInj))
  -- Convert `S_root` into `R_base : A.Realization` and scale via `mapCost_kroneckerPow_le`.
  have hLeavesUniv : rootTree.leaves.toFinset = Finset.univ := by ext e; simp [hCov e]
  have hCoreBnd : S_root.core.boundary = embedModes A.allModes := by
    rw [S_root.hB]; change _ ∪ (cutBoundary P ((BTree.node t1 t3).leaves ++ t2.leaves)).toFinset.image _ = _
    rw [hCutEmpty, Finset.image_empty, Finset.union_empty, hLeavesUniv]
    ext m; simp [embedModes, SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes, A, homCountMap]
  have hCoreNE : S_root.core.verts.Nonempty := by
    obtain ⟨e, he1, _⟩ := completeGraphHypergraph_exists_edge (v := 3 * s + u)
      (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hp : (e, (⟨0, by omega⟩ : Fin (3 * s + u))) ∈ A.allModes :=
      (mem_homCountMap_allModes (R := R) P q hq1 _).mpr he1
    obtain ⟨w', hw', _⟩ := S_root.core.nondegenerate _
      (S_root.core.boundary_sub (hCoreBnd.symm ▸ (mem_embedModes A.allModes _).mpr hp))
    exact ⟨w', hw'⟩
  let R_base : A.Realization :=
    { auxLen := homAuxLen q d
      auxLen_pos := homAuxLen_pos hq1 hd1
      core := S_root.core
      core_nonempty := hCoreNE
      core_boundary := hCoreBnd
      core_eval := fun j => by
        let i' : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
            S_root.core.boundary :=
          (equivPosOfEq hCoreBnd).symm ((embedModePos _ (homAuxLen q d) (homAuxLen_pos hq1 hd1)).symm j)
        change S_root.core.evalTensor i' = A.coeff j
        rw [S_root.hEval i']; dsimp only [A, homCountMap]
        have hValI' : ∀ (p : Fin P.numE × Fin P.numV) (hpA : p ∈ A.allModes) (hpB : Sum.inl p ∈ S_root.core.boundary),
            (i' ⟨Sum.inl p, hpB⟩).1 = (j ⟨p, hpA⟩).1 := fun p hpA hpB => by
          dsimp only [i', equivPosOfEq, Equiv.coe_fn_symm_mk, resPos]
          have hEqS : (⟨Sum.inl p, hCoreBnd ▸ hpB⟩ : {m // m ∈ embedModes A.allModes}) =
              ⟨Sum.inl p, (mem_embedModes A.allModes p).mpr hpA⟩ := rfl
          change ((embedModePos _ (homAuxLen q d) (homAuxLen_pos hq1 hd1)).symm j
            ⟨Sum.inl p, hCoreBnd ▸ hpB⟩).1 = (j ⟨p, hpA⟩).1
          rw [hEqS, embedModePos_symm_inl]
        split_ifs with h1 h2 h3
        · rfl
        · exfalso; apply h2; intro p₁ p₂ hv
          have hp1 : P.inc p₁.1.1 p₁.1.2 = true := (mem_homCountMap_allModes (R := R) P q hq1 p₁.1).mp p₁.2
          have hp2 : P.inc p₂.1.1 p₂.1.2 = true := (mem_homCountMap_allModes (R := R) P q hq1 p₂.1).mp p₂.2
          have hEqV := h1.1 p₁.1.1 (hCov p₁.1.1) p₂.1.1 (hCov p₂.1.1) p₁.1.2 hp1 (hv ▸ hp2)
          have h1' := hValI' p₁.1 p₁.2 (S_root.hB.symm ▸ Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨p₁.1.1, List.mem_toFinset.mpr (hCov p₁.1.1),
              Finset.mem_map.mpr ⟨p₁.1, (mem_homEdgeSocket P p₁.1.1 _).mpr ⟨rfl, hp1⟩, rfl⟩⟩))
          have hP2Eq : (p₂.1.1, p₁.1.2) = p₂.1 := Prod.ext rfl hv
          have h2' := hValI' p₂.1 p₂.2 (S_root.hB.symm ▸ Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨p₂.1.1, List.mem_toFinset.mpr (hCov p₂.1.1),
              Finset.mem_map.mpr ⟨p₂.1, (mem_homEdgeSocket P p₂.1.1 _).mpr ⟨rfl, hp2⟩, rfl⟩⟩))
          have hEqAt : ∀ (q₁ q₂ : Fin P.numE × Fin P.numV)
              (hq₁ : Sum.inl q₁ ∈ S_root.core.boundary) (hq₂ : Sum.inl q₂ ∈ S_root.core.boundary),
              q₁ = q₂ → (i' ⟨Sum.inl q₁, hq₁⟩).1 = (i' ⟨Sum.inl q₂, hq₂⟩).1 := by
            rintro q₁ _ hq₁ hq₂ rfl; rfl
          exact h1'.symm.trans (hEqV.trans ((hEqAt _ _ _ _ hP2Eq).trans h2'))
        · exfalso; apply h1
          refine ⟨fun e₁ _ e₂ _ v hv1 hv2 => ?_, fun _ _ v _ hvc => by
            change v ∈ (cutBoundary P ((BTree.node t1 t3).leaves ++ t2.leaves)).toFinset at hvc
            rw [hCutEmpty] at hvc; exact False.elim (Finset.notMem_empty _ hvc)⟩
          have hm1 : (e₁, v) ∈ A.allModes := (mem_homCountMap_allModes (R := R) P q hq1 (e₁, v)).mpr hv1
          have hm2 : (e₂, v) ∈ A.allModes := (mem_homCountMap_allModes (R := R) P q hq1 (e₂, v)).mpr hv2
          exact (hValI' (e₁, v) hm1 _).trans ((h3 ⟨(e₁, v), hm1⟩ ⟨(e₂, v), hm2⟩ rfl).trans
            (hValI' (e₂, v) hm2 _).symm)
        · rfl }
  have hLoopNet : R_base.net.IsLoopless := R_base.isLoopless_netWith S_root.hLoop (fun _ _ => 0)
  let T_base : BTree Nat := btreeMap (Sum.elim id R_base.sockVert) S_root.T_core
  have hCostBase := S_root.hCost R_base.net R_base.sockVert R_base.sockVertSet
    (fun e _ => by
      refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)), ?_⟩
      have hNC : R_base.sockVert e ∉ R_base.core.verts :=
        Finset.disjoint_right.mp R_base.disjoint_core_sockVertSet
          (Finset.mem_image_of_mem _ (Finset.mem_univ e))
      have hsV : R_base.core.freshVert ≤ R_base.sockVert e ∧
          R_base.sockVert e - R_base.core.freshVert < P.numE := by
        dsimp only [SocketedMultilinearMap.Realization.sockVert]; exact ⟨by omega, by omega⟩
      have hIdx : (⟨R_base.sockVert e - R_base.core.freshVert, hsV.2⟩ : Fin P.numE) = e :=
        Fin.ext (by dsimp only [SocketedMultilinearMap.Realization.sockVert]; omega)
      dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
        SocketedMultilinearMap.attachInputs]
      simp only [hNC, hsV, and_self, ↓reduceIte, ↓reduceDIte, hIdx]; rfl)
    (fun z hz => ⟨Finset.mem_union_left _ hz, by
      dsimp only [R_base, SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
        SocketedMultilinearMap.attachInputs]
      simp only [hz, ↓reduceIte]⟩)
    (fun _ _ _ _ h => R_base.sockVert_injective h)
    (fun e _ z hz hEq => Finset.disjoint_left.mp R_base.disjoint_core_sockVertSet hz
      (hEq ▸ Finset.mem_image_of_mem R_base.sockVert (Finset.mem_univ e)))
    (fun z hz => Finset.disjoint_left.mp R_base.disjoint_core_sockVertSet hz)
    (fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ e))
    (fun v hv => by
      change v ∈ (cutBoundary P ((BTree.node t1 t3).leaves ++ t2.leaves)).toFinset at hv
      rw [hCutEmpty] at hv; exact False.elim (Finset.notMem_empty _ hv))
    (fun m _ _ => by
      have hNetVerts : R_base.net.verts = S_root.core.verts ∪ rootTree.leaves.toFinset.image R_base.sockVert := by
        rw [hLeavesUniv]; rfl
      have hNetBnd : R_base.net.boundary = ∅ := by
        change embedModes A.outSocket = ∅; simp [embedModes, A, homCountMap]
      refine ⟨by rw [hNetBnd]; exact Finset.notMem_empty _, fun z hz => ?_⟩
      rw [hNetVerts, Finset.sdiff_self] at hz; exact False.elim (Finset.notMem_empty _ hz))
  have hExec : R_base.net.IsExecTree T_base := by
    refine ⟨?_, ?_⟩
    · rw [btreeMap_leaves]
      refine S_root.hTNd.map_on fun x hx y hy hEq => ?_
      have hxF := S_root.hTL ▸ List.mem_toFinset.mpr hx
      have hyF := S_root.hTL ▸ List.mem_toFinset.mpr hy
      rcases Finset.mem_union.mp hxF with hx1 | hx2 <;> rcases Finset.mem_union.mp hyF with hy1 | hy2
      · obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hy1
        exact congrArg Sum.inl hEq
      · obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨e2, _, rfl⟩ := Finset.mem_image.mp hy2
        dsimp only [Sum.elim, id] at hEq
        exact False.elim (Finset.disjoint_left.mp R_base.disjoint_core_sockVertSet hu1
          (hEq ▸ Finset.mem_image_of_mem R_base.sockVert (Finset.mem_univ e2)))
      · obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp hx2; obtain ⟨u2, hu2, rfl⟩ := Finset.mem_image.mp hy1
        dsimp only [Sum.elim, id] at hEq
        exact False.elim (Finset.disjoint_left.mp R_base.disjoint_core_sockVertSet hu2
          (hEq.symm ▸ Finset.mem_image_of_mem R_base.sockVert (Finset.mem_univ e1)))
      · obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp hx2; obtain ⟨e2, _, rfl⟩ := Finset.mem_image.mp hy2
        exact congrArg Sum.inr (R_base.sockVert_injective hEq)
    · ext x; simp only [leafSet, T_base, btreeMap_leaves, List.mem_toFinset, List.mem_map]
      change (∃ a ∈ S_root.T_core.leaves, Sum.elim id R_base.sockVert a = x) ↔
        x ∈ S_root.core.verts ∪ R_base.sockVertSet
      simp only [Finset.mem_union, SocketedMultilinearMap.Realization.sockVertSet, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rcases Finset.mem_union.mp (S_root.hTL ▸ List.mem_toFinset.mpr ha) with h1 | h2
        · obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl hu1
        · obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr ⟨e1, rfl⟩
      · rintro (hu | ⟨e1, rfl⟩)
        · exact ⟨Sum.inl x, List.mem_toFinset.mp (S_root.hTL.symm ▸ Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hu)), rfl⟩
        · exact ⟨Sum.inr e1, List.mem_toFinset.mp (S_root.hTL.symm ▸ Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (hCov e1)))), rfl⟩
  have hLeafLeMt : Finset.univ.sup (fun e' : Fin P.numE => q ^ (P.incVerts e').length) ≤ M_t := by
    refine Finset.sup_le fun e' _ => ?_
    rw [completeGraphHypergraph_incVerts_length]
    have h1 : q ^ 2 ≤ d ^ 1 := by simp [sq]; exact hd
    have h2 : d ^ 1 ≤ d ^ s := Nat.pow_le_pow_right hd1 hs
    exact le_trans (le_trans h1 h2) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow u q hq1))
  have hMaxEq : max (Finset.univ.sup fun e' : Fin P.numE => q ^ (P.incVerts e').length) S_root.M_int ≤ M_t :=
    max_le hLeafLeMt hSM
  have hE1 : 1 ≤ P.numE := by
    have := completeGraphHypergraph_numE_ge_two (v := 3 * s + u) (by omega)
    change 1 ≤ (completeGraphHypergraph (3 * s + u)).numE; omega
  have hKron := (A.mapCost_kroneckerPow_le hE1 R_base hLoopNet T_base hExec k hk).1
  refine le_trans hKron ?_
  have hA : R_base.net.amortizedCost R_base.sockVertSet T_base ≤ M_t := le_trans hCostBase.2.1 hMaxEq
  have hC : R_base.net.treeCost T_base ≤ d * M_t := le_trans hCostBase.2.2 (Nat.mul_le_mul_left d hMaxEq)
  calc R_base.net.amortizedCost R_base.sockVertSet T_base ^ (k - 1) * R_base.net.treeCost T_base
      ≤ M_t ^ (k - 1) * (d * M_t) := Nat.mul_le_mul (Nat.pow_le_pow_left hA _) hC
    _ = d * (M_t ^ (k - 1) * M_t) := by ring
    _ = d * M_t ^ ((k - 1) + 1) := by rw [← Nat.pow_succ]
    _ = d * M_t ^ k := by congr 2; omega

/-! ## Section 4: Concrete `K_4` Three-Way Separation & `K_5` Branchwidth Improvement -/

/-- **Concrete `K_4` Three-Way Separation (Strassen `(2, 7)` on `K_4`):**
instantiating `clique_kroneckerPow_cost_le` with Strassen's `2 × 2` rank-`7` decomposition at
`s = 1, u = 1` (`K_4`, `6` edges) yields `mapCost ≤ 7 * 14^k` (amortized `14 = 7 * 2`), strictly
separating socket-width `2^3 = 8 < 14 < 16 = 2^4` (tensor rank) and beating generic `bw(K_4) = 3`
squared (`14^2 = 196 < 343 = 7^3`), while `K_5` (`s = 1, u = 2`) yields `mapCost ≤ 7 * 28^k`
strictly beating generic `bw(K_5) = 4` (`28 < 49 = 7^2`). -/
theorem k4_three_way_separation (R : Type) [CommRing R] (k : Nat) (hk : 1 ≤ k) :
    ((homCountMap R (completeGraphHypergraph 4) 2 (by decide)).kroneckerPow k).mapCost ≤
      7 * 14 ^ k ∧
    ((homCountMap R (completeGraphHypergraph 5) 2 (by decide)).kroneckerPow k).mapCost ≤
      7 * 28 ^ k ∧
    (2 ^ 3 < 7 * 2 ∧ 7 * 2 < 2 ^ 4) ∧
    (14 ^ 2 < 7 ^ 3 ∧ 28 < 7 ^ 2) := by
  let B := strassenBilinearDecomp R
  have h4 := clique_kroneckerPow_cost_le (R := R) (q := 2) (d := 7) (by decide) (by decide) B 1 1 le_rfl k hk
  have h5 := clique_kroneckerPow_cost_le (R := R) (q := 2) (d := 7) (by decide) (by decide) B 1 2 le_rfl k hk
  refine ⟨by simpa using h4, by simpa using h5, by decide, by decide⟩

end PNP.AKK19CliqueNetworksCore
