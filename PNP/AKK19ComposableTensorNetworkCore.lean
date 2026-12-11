/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19ParametricMatMulYatesRyserCore
import PNP.GraphBranchWidthAndTreeWidthCore

/-!
# AKK '19 Module 2B: Composable Tensor Networks, Bilinear Gadgets, & Homomorphism Forms

This module formalizes composable tensor-network construction, hypergraph homomorphism-counting
forms, and parametric branchwidth contraction over arbitrary commutative rings `[CommRing R]`,
following Sections 3.6 and 5.3 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Verified Results (Zero Black-Boxes, Zero `Spec`s)

1. **Composable Disjoint-Union Subnetworks & Matrix-Multiply Gadgets (`Section 1`):**
   - `disjointUnionCore`: general vertex-disjoint network composition with exact boundary contraction
     (`disjointUnionCore_evalTensor`, `disjointUnionCore_evalTensor_full`) and looplessness
     preservation (`disjointUnionCore_isLoopless`).
   - `subNet_subBoundary_eq`, `subNet_treeCost_eq`, `subNet_amortizedCost_eq`: subnetwork locality
     showing execution-tree and amortized costs are invariant under ambient network embedding.
   - `mmGadgetNet` & `exists_mmBatchCore`: parallel batches of 3-vertex `(α, β, γ)` bilinear
     matrix-multiplication gadgets parameterized by any `B : BilinearDecomp R (matMulTensor R q q q) d`.
2. **Homomorphism-Counting Forms, Three-Way Cut Partitions, & Leaf Subnetworks (`Section 2`):**
   - Defines `homCountMap R P n` (`Eq. (21)`), proves `evalMap_homCountMap_eq` (`Eq. (20)`) under
     `NoIsolatedVerts P`, and proves `homCountMap_maxSocketVol`.
   - Exports `foldLeftBTreeAux_cost_le`, `cut_three_way_partition`, `sum_ite_pin`,
     `modeVol_le_of_q_d_partition`, `exists_mmBatchCore`, and the leaf subnetwork contraction
     builder `homSubNet_leaf` used by `AKK19BranchwidthHomomorphismContractionCore` and
     `AKK19KruskalAndCliqueNetworksCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19ComposableTensorNetworkCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.HK71BilinearTensorRankCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.AKK19ParametricMatMulYatesRyserCore

/-! ## Section 1: Disjoint-Union Network Composition, Locality, & Bilinear Gadgets -/

/-- Map a function over the leaves of a `BTree`. -/
def btreeMap {α β : Type} (f : α → β) : BTree α → BTree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (btreeMap f l) (btreeMap f r)

/-- Leaves of `btreeMap f t` equal `t.leaves.map f`. -/
theorem btreeMap_leaves {α β : Type} (f : α → β) (t : BTree α) :
    (btreeMap f t).leaves = t.leaves.map f := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [btreeMap, BTree.leaves, ihl, ihr]

/-- Leaf set of `btreeMap f t` (when targeting `Nat`) equals `t.leaves.toFinset.image f`. -/
theorem leafSet_btreeMap {α : Type} [DecidableEq α] (f : α → Nat) (t : BTree α) :
    leafSet (btreeMap f t) = t.leaves.toFinset.image f := by
  ext x
  simp [leafSet, btreeMap_leaves]

/-- Left-associated binary tree folding a nonempty list `x :: xs` into a comb. -/
def foldLeftBTree {α : Type} : α → List α → BTree α
  | a, [] => .leaf a
  | a, b :: bs => foldLeftBTreeAux (.leaf a) (b :: bs)
where
  -- Accumulator helper for `foldLeftBTree`.
  foldLeftBTreeAux {α : Type} : BTree α → List α → BTree α
    | acc, [] => acc
    | acc, b :: bs => foldLeftBTreeAux (.node acc (.leaf b)) bs

/-- Leaves of `foldLeftBTree.foldLeftBTreeAux acc xs` equal `acc.leaves ++ xs`. -/
theorem foldLeftBTreeAux_leaves {α : Type} (acc : BTree α) (xs : List α) :
    (foldLeftBTree.foldLeftBTreeAux acc xs).leaves = acc.leaves ++ xs := by
  induction xs generalizing acc with
  | nil => simp [foldLeftBTree.foldLeftBTreeAux]
  | cons b bs ih =>
      simp only [foldLeftBTree.foldLeftBTreeAux, ih, BTree.leaves, List.append_assoc,
        List.singleton_append]

/-- Leaves of `foldLeftBTree a xs` equal `a :: xs`. -/
theorem foldLeftBTree_leaves {α : Type} (a : α) (xs : List α) :
    (foldLeftBTree a xs).leaves = a :: xs := by
  cases xs with
  | nil => rfl
  | cons b bs =>
      dsimp only [foldLeftBTree]
      rw [foldLeftBTreeAux_leaves]
      rfl

/-- **Subnetwork Locality:** If `D_sub` is embedded inside a larger network `D_full` whose
additional vertices never touch `D_sub`'s internal modes while every boundary mode of `D_sub`
remains alive outside `D_sub` in `D_full`, then `D_full.subBoundary W = D_sub.subBoundary W` for
every `W ⊆ D_sub.verts`. -/
theorem subNet_subBoundary_eq {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D_sub D_full : HyperTensorNet R J)
    (hVerts : D_sub.verts ⊆ D_full.verts)
    (hInc : ∀ u ∈ D_sub.verts, D_full.inc u = D_sub.inc u)
    (hBndAlive : ∀ e ∈ D_sub.boundary,
      e ∈ D_full.boundary ∨ ∃ v ∈ D_full.verts \ D_sub.verts, e ∈ D_full.inc v)
    (hIntClosed : ∀ e ∈ D_sub.modes, e ∉ D_sub.boundary →
      e ∉ D_full.boundary ∧ ∀ v ∈ D_full.verts \ D_sub.verts, e ∉ D_full.inc v)
    (W : Finset Nat) (hW : W ⊆ D_sub.verts) :
    D_full.subBoundary W = D_sub.subBoundary W := by
  have hSubModes : D_full.subModes W = D_sub.subModes W := by
    ext e
    rw [HyperTensorNet.mem_subModes, HyperTensorNet.mem_subModes]
    constructor
    · rintro ⟨_, u, hu, hue⟩
      have huW : u ∈ W := (Finset.mem_inter.mp hu).1
      have huSub : u ∈ D_sub.verts := hW huW
      rw [hInc u huSub] at hue
      exact ⟨D_sub.inc_sub u huSub hue, u, Finset.mem_inter.mpr ⟨huW, huSub⟩, hue⟩
    · rintro ⟨_, u, hu, hue⟩
      have huW : u ∈ W := (Finset.mem_inter.mp hu).1
      have huSub : u ∈ D_sub.verts := hW huW
      have huFull : u ∈ D_full.verts := hVerts huSub
      have hue' : e ∈ D_full.inc u := (hInc u huSub).symm ▸ hue
      exact ⟨D_full.inc_sub u huFull hue', u, Finset.mem_inter.mpr ⟨huW, huFull⟩, hue'⟩
  ext e
  rw [HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subBoundary, hSubModes]
  constructor
  · rintro ⟨heM, hOut⟩
    refine ⟨heM, ?_⟩
    by_cases heB : e ∈ D_sub.boundary
    · exact Or.inl heB
    · have hCl := hIntClosed e (D_sub.subModes_sub_modes W heM) heB
      rcases hOut with heFullB | ⟨v, hvDiff, hvInc⟩
      · exact False.elim (hCl.1 heFullB)
      · have hvFull : v ∈ D_full.verts := (Finset.mem_sdiff.mp hvDiff).1
        have hvNW : v ∉ W := (Finset.mem_sdiff.mp hvDiff).2
        by_cases hvSub : v ∈ D_sub.verts
        · exact Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvSub, hvNW⟩, (hInc v hvSub) ▸ hvInc⟩
        · exact False.elim (hCl.2 v (Finset.mem_sdiff.mpr ⟨hvFull, hvSub⟩) hvInc)
  · rintro ⟨heM, hOut⟩
    refine ⟨heM, ?_⟩
    rcases hOut with heB | ⟨v, hvDiff, hvInc⟩
    · rcases hBndAlive e heB with heFullB | ⟨v, hvDiff, hvInc⟩
      · exact Or.inl heFullB
      · have hvFull : v ∈ D_full.verts := (Finset.mem_sdiff.mp hvDiff).1
        have hvNSub : v ∉ D_sub.verts := (Finset.mem_sdiff.mp hvDiff).2
        exact Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvFull, fun h => hvNSub (hW h)⟩, hvInc⟩
    · have hvSub : v ∈ D_sub.verts := (Finset.mem_sdiff.mp hvDiff).1
      have hvNW : v ∉ W := (Finset.mem_sdiff.mp hvDiff).2
      exact Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hVerts hvSub, hvNW⟩, (hInc v hvSub).symm ▸ hvInc⟩

/-- Under subnetwork locality, `treeCost` of any tree `T` whose leaves lie inside `D_sub.verts` is
identical in `D_full` and `D_sub`. -/
theorem subNet_treeCost_eq {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D_sub D_full : HyperTensorNet R J)
    (hVerts : D_sub.verts ⊆ D_full.verts)
    (hInc : ∀ u ∈ D_sub.verts, D_full.inc u = D_sub.inc u)
    (hBndAlive : ∀ e ∈ D_sub.boundary,
      e ∈ D_full.boundary ∨ ∃ v ∈ D_full.verts \ D_sub.verts, e ∈ D_full.inc v)
    (hIntClosed : ∀ e ∈ D_sub.modes, e ∉ D_sub.boundary →
      e ∉ D_full.boundary ∧ ∀ v ∈ D_full.verts \ D_sub.verts, e ∉ D_full.inc v)
    (T : BTree Nat) (hT : leafSet T ⊆ D_sub.verts) :
    D_full.treeCost T = D_sub.treeCost T := by
  induction T with
  | leaf v => rfl
  | node l r ihl ihr =>
      rw [leafSet_node] at hT
      have hl : leafSet l ⊆ D_sub.verts := Finset.Subset.trans Finset.subset_union_left hT
      have hr : leafSet r ⊆ D_sub.verts := Finset.Subset.trans Finset.subset_union_right hT
      dsimp only [HyperTensorNet.treeCost, HyperTensorNet.treeStepModes]
      rw [subNet_subBoundary_eq D_sub D_full hVerts hInc hBndAlive hIntClosed (leafSet l) hl,
        subNet_subBoundary_eq D_sub D_full hVerts hInc hBndAlive hIntClosed (leafSet r) hr,
        ihl hl, ihr hr]

/-- Under subnetwork locality, `amortizedCost` of any tree `T` whose leaves lie inside `D_sub.verts`
is identical in `D_full` and `D_sub` whenever `sockFull ∩ D_sub.verts = sockSub`. -/
theorem subNet_amortizedCost_eq {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D_sub D_full : HyperTensorNet R J)
    (hVerts : D_sub.verts ⊆ D_full.verts)
    (hInc : ∀ u ∈ D_sub.verts, D_full.inc u = D_sub.inc u)
    (hBndAlive : ∀ e ∈ D_sub.boundary,
      e ∈ D_full.boundary ∨ ∃ v ∈ D_full.verts \ D_sub.verts, e ∈ D_full.inc v)
    (hIntClosed : ∀ e ∈ D_sub.modes, e ∉ D_sub.boundary →
      e ∉ D_full.boundary ∧ ∀ v ∈ D_full.verts \ D_sub.verts, e ∉ D_full.inc v)
    (sockSub sockFull : Finset Nat) (hSock : ∀ u ∈ D_sub.verts, u ∈ sockFull ↔ u ∈ sockSub)
    (T : BTree Nat) (hT : leafSet T ⊆ D_sub.verts) :
    D_full.amortizedCost sockFull T = D_sub.amortizedCost sockSub T := by
  have hInterEq : ∀ W : Finset Nat, W ⊆ D_sub.verts → W ∩ sockFull = W ∩ sockSub := by
    intro W hW; ext u
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hSock u (hW h1)).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (hSock u (hW h1)).mpr h2⟩⟩
  induction T with
  | leaf v => rfl
  | node l r ihl ihr =>
      have hNode : leafSet (.node l r) ⊆ D_sub.verts := hT
      rw [leafSet_node] at hT
      have hl : leafSet l ⊆ D_sub.verts := Finset.Subset.trans Finset.subset_union_left hT
      have hr : leafSet r ⊆ D_sub.verts := Finset.Subset.trans Finset.subset_union_right hT
      dsimp only [HyperTensorNet.amortizedCost, HyperTensorNet.amortizedStepCost,
        HyperTensorNet.treeStepModes]
      rw [hInterEq (leafSet l) hl, hInterEq (leafSet r) hr,
        subNet_subBoundary_eq D_sub D_full hVerts hInc hBndAlive hIntClosed (leafSet l) hl,
        subNet_subBoundary_eq D_sub D_full hVerts hInc hBndAlive hIntClosed (leafSet r) hr,
        subNet_subBoundary_eq D_sub D_full hVerts hInc hBndAlive hIntClosed
          (leafSet (.node l r)) hNode,
        ihl hl, ihr hr]

/-- **Vertex-Disjoint Network Composition (`disjointUnionCore`):** combines two networks `D₁` and
`D₂` with disjoint vertex sets and disjoint internal modes, designating a new boundary
`B_new ⊆ D₁.boundary ∪ D₂.boundary` (contracting the omitted interface modes
`(D₁.boundary ∪ D₂.boundary) \ B_new`). -/
def disjointUnionCore {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D₁ D₂ : HyperTensorNet R J) (hDisjV : Disjoint D₁.verts D₂.verts)
    (B_new : Finset M) (hBSub : B_new ⊆ D₁.boundary ∪ D₂.boundary) :
    HyperTensorNet R J where
  verts := D₁.verts ∪ D₂.verts
  modes := D₁.modes ∪ D₂.modes
  boundary := B_new
  inc v := if v ∈ D₁.verts then D₁.inc v else D₂.inc v
  boundary_sub := Finset.Subset.trans hBSub
    (Finset.union_subset_union D₁.boundary_sub D₂.boundary_sub)
  inc_sub v hv := by
    by_cases hv1 : v ∈ D₁.verts
    · simp only [hv1, ↓reduceIte]
      exact Finset.Subset.trans (D₁.inc_sub v hv1) Finset.subset_union_left
    · simp only [hv1, ↓reduceIte]
      have hv2 : v ∈ D₂.verts := (Finset.mem_union.mp hv).resolve_left hv1
      exact Finset.Subset.trans (D₂.inc_sub v hv2) Finset.subset_union_right
  inc_outside v hv := by
    have hv1 : v ∉ D₁.verts := fun h => hv (Finset.mem_union_left _ h)
    have hv2 : v ∉ D₂.verts := fun h => hv (Finset.mem_union_right _ h)
    simp only [hv1, ↓reduceIte]
    exact D₂.inc_outside v hv2
  nondegenerate e he := by
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨v, hv1, hinc⟩ := D₁.nondegenerate e h1
      exact ⟨v, Finset.mem_union_left _ hv1, by simp only [hv1, ↓reduceIte]; exact hinc⟩
    · obtain ⟨v, hv2, hinc⟩ := D₂.nondegenerate e h2
      have hv1 : v ∉ D₁.verts := Finset.disjoint_right.mp hDisjV hv2
      exact ⟨v, Finset.mem_union_right _ hv2, by simp only [hv1, ↓reduceIte]; exact hinc⟩
  tensor v p :=
    if hv1 : v ∈ D₁.verts then
      D₁.tensor v (fun m => p ⟨m.1, by simp only [hv1, ↓reduceIte]; exact m.2⟩)
    else
      D₂.tensor v (fun m => p ⟨m.1, by simp only [hv1, ↓reduceIte]; exact m.2⟩)

/-- Incidence of a vertex in `D₁.verts` inside `disjointUnionCore`. -/
theorem disjointUnionCore_inc_left {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D₁ D₂ : HyperTensorNet R J) (hDisjV : Disjoint D₁.verts D₂.verts)
    (B_new : Finset M) (hBSub : B_new ⊆ D₁.boundary ∪ D₂.boundary)
    {v : Nat} (hv1 : v ∈ D₁.verts) :
    (disjointUnionCore D₁ D₂ hDisjV B_new hBSub).inc v = D₁.inc v := by
  dsimp only [disjointUnionCore]; simp only [hv1, ↓reduceIte]

/-- Incidence of a vertex in `D₂.verts` inside `disjointUnionCore`. -/
theorem disjointUnionCore_inc_right {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D₁ D₂ : HyperTensorNet R J) (hDisjV : Disjoint D₁.verts D₂.verts)
    (B_new : Finset M) (hBSub : B_new ⊆ D₁.boundary ∪ D₂.boundary)
    {v : Nat} (hv2 : v ∈ D₂.verts) :
    (disjointUnionCore D₁ D₂ hDisjV B_new hBSub).inc v = D₂.inc v := by
  have hv1 : v ∉ D₁.verts := Finset.disjoint_right.mp hDisjV hv2
  dsimp only [disjointUnionCore]; simp only [hv1, ↓reduceIte]

/-- `disjointUnionCore` preserves looplessness whenever both components are loopless and every
newly contracted interface mode lies in `D₁.boundary ∩ D₂.boundary`. -/
theorem disjointUnionCore_isLoopless {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D₁ D₂ : HyperTensorNet R J) (hDisjV : Disjoint D₁.verts D₂.verts)
    (B_new : Finset M) (hBSub : B_new ⊆ D₁.boundary ∪ D₂.boundary)
    (hL₁ : D₁.IsLoopless) (hL₂ : D₂.IsLoopless)
    (hKInter : (D₁.boundary ∪ D₂.boundary) \ B_new ⊆ D₁.boundary ∩ D₂.boundary) :
    (disjointUnionCore D₁ D₂ hDisjV B_new hBSub).IsLoopless := by
  let D := disjointUnionCore D₁ D₂ hDisjV B_new hBSub
  intro e ⟨heM, heNB, hCard1⟩
  have hSub₁ : ∀ e, D₁.incVerts e ⊆ D.incVerts e := fun e v hv => by
    obtain ⟨hv1, hinc⟩ := (D₁.mem_incVerts e v).mp hv
    exact (D.mem_incVerts e v).mpr ⟨Finset.mem_union_left _ hv1,
      (disjointUnionCore_inc_left D₁ D₂ hDisjV B_new hBSub hv1).symm ▸ hinc⟩
  have hSub₂ : ∀ e, D₂.incVerts e ⊆ D.incVerts e := fun e v hv => by
    obtain ⟨hv2, hinc⟩ := (D₂.mem_incVerts e v).mp hv
    exact (D.mem_incVerts e v).mpr ⟨Finset.mem_union_right _ hv2,
      (disjointUnionCore_inc_right D₁ D₂ hDisjV B_new hBSub hv2).symm ▸ hinc⟩
  by_cases heB12 : e ∈ D₁.boundary ∪ D₂.boundary
  · have hIn := Finset.mem_inter.mp (hKInter (Finset.mem_sdiff.mpr ⟨heB12, heNB⟩))
    obtain ⟨v₁, hv₁, hi₁⟩ := D₁.nondegenerate e (D₁.boundary_sub hIn.1)
    obtain ⟨v₂, hv₂, hi₂⟩ := D₂.nondegenerate e (D₂.boundary_sub hIn.2)
    have hne : v₁ ≠ v₂ := fun h => Finset.disjoint_left.mp hDisjV hv₁ (h ▸ hv₂)
    have h2le : 2 ≤ (D.incVerts e).card := by
      have hPair : ({v₁, v₂} : Finset Nat) ⊆ D.incVerts e := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hu1 | hu'
        · rw [hu1]; exact hSub₁ e ((D₁.mem_incVerts e v₁).mpr ⟨hv₁, hi₁⟩)
        · rw [Finset.mem_singleton.mp hu']
          exact hSub₂ e ((D₂.mem_incVerts e v₂).mpr ⟨hv₂, hi₂⟩)
      have := Finset.card_le_card hPair
      rw [Finset.card_pair hne] at this
      exact this
    have hCard1' : (D.incVerts e).card = 1 := hCard1
    omega
  · rcases Finset.mem_union.mp heM with h1 | h2
    · have hNB1 : e ∉ D₁.boundary := fun h => heB12 (Finset.mem_union_left _ h)
      obtain ⟨v₁, hv₁, hi₁⟩ := D₁.nondegenerate e h1
      have hPos1 : 1 ≤ (D₁.incVerts e).card :=
        Finset.card_pos.mpr ⟨v₁, (D₁.mem_incVerts e v₁).mpr ⟨hv₁, hi₁⟩⟩
      have hLe1 : (D₁.incVerts e).card ≤ 1 := hCard1 ▸ Finset.card_le_card (hSub₁ e)
      exact hL₁ e ⟨h1, hNB1, by omega⟩
    · have hNB2 : e ∉ D₂.boundary := fun h => heB12 (Finset.mem_union_right _ h)
      obtain ⟨v₂, hv₂, hi₂⟩ := D₂.nondegenerate e h2
      have hPos2 : 1 ≤ (D₂.incVerts e).card :=
        Finset.card_pos.mpr ⟨v₂, (D₂.mem_incVerts e v₂).mpr ⟨hv₂, hi₂⟩⟩
      have hLe2 : (D₂.incVerts e).card ≤ 1 := hCard1 ▸ Finset.card_le_card (hSub₂ e)
      exact hL₂ e ⟨h2, hNB2, by omega⟩

/-- **Exact Tensor Evaluation of `disjointUnionCore`:** whenever the internal modes of `D₁` are
disjoint from `D₂.modes` and the internal modes of `D₂` are disjoint from `D₁.modes`, evaluating
`disjointUnionCore D₁ D₂` sums the product `D₁.evalTensor * D₂.evalTensor` over all positions on the
newly contracted interface `K = (D₁.boundary ∪ D₂.boundary) \ B_new`. -/
theorem disjointUnionCore_evalTensor {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (D₁ D₂ : HyperTensorNet R J) (hDisjV : Disjoint D₁.verts D₂.verts)
    (B_new : Finset M) (hBSub : B_new ⊆ D₁.boundary ∪ D₂.boundary)
    (hInt1Disj : Disjoint (D₁.modes \ D₁.boundary) D₂.modes)
    (hInt2Disj : Disjoint (D₂.modes \ D₂.boundary) D₁.modes)
    (i : ModePos J B_new) :
    (disjointUnionCore D₁ D₂ hDisjV B_new hBSub).evalTensor i =
      ∑ k : ModePos J ((D₁.boundary ∪ D₂.boundary) \ B_new),
        D₁.evalTensor (gluePos
          (Finset.Subset.trans Finset.subset_union_left (by rw [Finset.union_sdiff_of_subset hBSub]))
          i k) *
        D₂.evalTensor (gluePos
          (Finset.Subset.trans Finset.subset_union_right (by rw [Finset.union_sdiff_of_subset hBSub]))
          i k) := by
  let D := disjointUnionCore D₁ D₂ hDisjV B_new hBSub
  let I₁ := D₁.modes \ D₁.boundary
  let I₂ := D₂.modes \ D₂.boundary
  let K := (D₁.boundary ∪ D₂.boundary) \ B_new
  have hI1DisjK : Disjoint I₁ K := by
    refine Finset.disjoint_left.mpr fun e h1 hK => ?_
    have hB12 := (Finset.mem_sdiff.mp hK).1
    rcases Finset.mem_union.mp hB12 with hb1 | hb2
    · exact (Finset.mem_sdiff.mp h1).2 hb1
    · exact Finset.disjoint_left.mp hInt1Disj h1 (D₂.boundary_sub hb2)
  have hI2DisjK : Disjoint I₂ K := by
    refine Finset.disjoint_left.mpr fun e h2 hK => ?_
    have hB12 := (Finset.mem_sdiff.mp hK).1
    rcases Finset.mem_union.mp hB12 with hb1 | hb2
    · exact Finset.disjoint_left.mp hInt2Disj h2 (D₁.boundary_sub hb1)
    · exact (Finset.mem_sdiff.mp h2).2 hb2
  have hI1DisjI2 : Disjoint I₁ I₂ :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset hInt1Disj
  have hSplit : D.modes \ D.boundary = K ∪ (I₁ ∪ I₂) := by
    ext e
    change e ∈ (D₁.modes ∪ D₂.modes) \ B_new ↔ e ∈ K ∪ (I₁ ∪ I₂)
    simp only [Finset.mem_sdiff, Finset.mem_union, K, I₁, I₂]
    constructor
    · rintro ⟨h1 | h2, hNB⟩
      · by_cases hb1 : e ∈ D₁.boundary
        · exact Or.inl ⟨Or.inl hb1, hNB⟩
        · exact Or.inr (Or.inl ⟨h1, hb1⟩)
      · by_cases hb2 : e ∈ D₂.boundary
        · exact Or.inl ⟨Or.inr hb2, hNB⟩
        · exact Or.inr (Or.inr ⟨h2, hb2⟩)
    · rintro (⟨hb1 | hb2, hNB⟩ | ⟨h1, hb1⟩ | ⟨h2, hb2⟩)
      · exact ⟨Or.inl (D₁.boundary_sub hb1), hNB⟩
      · exact ⟨Or.inr (D₂.boundary_sub hb2), hNB⟩
      · refine ⟨Or.inl h1, fun hB => ?_⟩
        rcases Finset.mem_union.mp (hBSub hB) with h | h
        · exact hb1 h
        · exact Finset.disjoint_left.mp hInt1Disj (Finset.mem_sdiff.mpr ⟨h1, hb1⟩)
            (D₂.boundary_sub h)
      · refine ⟨Or.inr h2, fun hB => ?_⟩
        rcases Finset.mem_union.mp (hBSub hB) with h | h
        · exact Finset.disjoint_left.mp hInt2Disj (Finset.mem_sdiff.mpr ⟨h2, hb2⟩)
            (D₁.boundary_sub h)
        · exact hb2 h
  let eqvAll : ModePos J (D.modes \ D.boundary) ≃ ModePos J K × (ModePos J I₁ × ModePos J I₂) :=
    { toFun := fun j =>
        (fun m => j ⟨m.1, hSplit.symm ▸ Finset.mem_union_left _ m.2⟩,
         (fun m => j ⟨m.1, hSplit.symm ▸ Finset.mem_union_right _ (Finset.mem_union_left _ m.2)⟩,
          fun m => j ⟨m.1, hSplit.symm ▸ Finset.mem_union_right _ (Finset.mem_union_right _ m.2)⟩))
      invFun := fun ⟨k, j₁, j₂⟩ m =>
        if hmK : m.1 ∈ K then k ⟨m.1, hmK⟩
        else if hm1 : m.1 ∈ I₁ then j₁ ⟨m.1, hm1⟩
        else j₂ ⟨m.1, by
          have hmU : m.1 ∈ K ∪ (I₁ ∪ I₂) := hSplit ▸ m.2
          rcases Finset.mem_union.mp hmU with hK | h12
          · exact False.elim (hmK hK)
          · exact (Finset.mem_union.mp h12).resolve_left hm1⟩
      left_inv := fun j => by
        funext ⟨e, he⟩
        by_cases hK : e ∈ K
        · simp only [hK, ↓reduceDIte]
        · by_cases h1 : e ∈ I₁
          · simp only [hK, h1, ↓reduceDIte]
          · simp only [hK, h1, ↓reduceDIte]
      right_inv := fun ⟨k, j₁, j₂⟩ => by
        refine Prod.ext (funext fun ⟨e, heK⟩ => by simp only [heK, ↓reduceDIte]) ?_
        refine Prod.ext (funext fun ⟨e, he1⟩ => ?_) (funext fun ⟨e, he2⟩ => ?_)
        · have heNK : e ∉ K := Finset.disjoint_left.mp hI1DisjK he1
          simp only [heNK, he1, ↓reduceDIte]
        · have heNK : e ∉ K := Finset.disjoint_left.mp hI2DisjK he2
          have heN1 : e ∉ I₁ := Finset.disjoint_right.mp hI1DisjI2 he2
          simp only [heNK, heN1, ↓reduceDIte] }
  change (∑ j : ModePos J (D.modes \ D.boundary),
    ∏ v ∈ D.verts, D.tensor v (gluePos (D.inc_sub_boundary_union_sdiff v) i j)) = _
  rw [← Equiv.sum_comp eqvAll.symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  dsimp only [HyperTensorNet.evalTensor]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  change (∏ v ∈ D₁.verts ∪ D₂.verts, _) = _
  rw [Finset.prod_union hDisjV]
  have hEqvK : ∀ m (hmK : m.1 ∈ K), eqvAll.symm (k, j₁, j₂) m = k ⟨m.1, hmK⟩ := by
    intro m hmK; change (if h : m.1 ∈ K then _ else _) = _; simp only [hmK, ↓reduceDIte]
  have hEqv1 : ∀ m (hmNK : m.1 ∉ K) (hm1 : m.1 ∈ I₁), eqvAll.symm (k, j₁, j₂) m = j₁ ⟨m.1, hm1⟩ := by
    intro m hmNK hm1; change (if h : m.1 ∈ K then _ else _) = _; simp only [hmNK, hm1, ↓reduceDIte]
  have hEqv2 : ∀ m (hmNK : m.1 ∉ K) (hmN1 : m.1 ∉ I₁) (hm2 : m.1 ∈ I₂),
      eqvAll.symm (k, j₁, j₂) m = j₂ ⟨m.1, hm2⟩ := by
    intro m hmNK hmN1 hm2; change (if h : m.1 ∈ K then _ else _) = _; simp only [hmNK, hmN1, ↓reduceDIte]
  congr 1
  · refine Finset.prod_congr rfl fun v hv1 => ?_
    dsimp only [D, disjointUnionCore]
    simp only [hv1, ↓reduceDIte]
    congr 1; funext ⟨e, he⟩
    have he1 : e ∈ D₁.modes := D₁.inc_sub v hv1 he
    dsimp only [gluePos]
    by_cases heB : e ∈ B_new
    · have heB1 : e ∈ D₁.boundary := by
        rcases Finset.mem_union.mp (hBSub heB) with h | h
        · exact h
        · by_contra hnb
          exact Finset.disjoint_left.mp hInt1Disj (Finset.mem_sdiff.mpr ⟨he1, hnb⟩)
            (D₂.boundary_sub h)
      simp only [heB, heB1, ↓reduceDIte]
    · simp only [heB, ↓reduceDIte]
      by_cases heB1 : e ∈ D₁.boundary
      · have heK : e ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ heB1, heB⟩
        simp only [heB1, ↓reduceDIte]
        exact hEqvK _ heK
      · have heI1 : e ∈ I₁ := Finset.mem_sdiff.mpr ⟨he1, heB1⟩
        have heNK : e ∉ K := Finset.disjoint_left.mp hI1DisjK heI1
        simp only [heB1, ↓reduceDIte]
        exact hEqv1 _ heNK heI1
  · refine Finset.prod_congr rfl fun v hv2 => ?_
    have hv1 : v ∉ D₁.verts := Finset.disjoint_right.mp hDisjV hv2
    dsimp only [D, disjointUnionCore]
    simp only [hv1, ↓reduceDIte]
    congr 1; funext ⟨e, he⟩
    have he2 : e ∈ D₂.modes := D₂.inc_sub v hv2 he
    dsimp only [gluePos]
    by_cases heB : e ∈ B_new
    · have heB2 : e ∈ D₂.boundary := by
        rcases Finset.mem_union.mp (hBSub heB) with h | h
        · by_contra hnb
          exact Finset.disjoint_left.mp hInt2Disj (Finset.mem_sdiff.mpr ⟨he2, hnb⟩)
            (D₁.boundary_sub h)
        · exact h
      simp only [heB, heB2, ↓reduceDIte]
    · simp only [heB, ↓reduceDIte]
      by_cases heB2 : e ∈ D₂.boundary
      · have heK : e ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ heB2, heB⟩
        simp only [heB2, ↓reduceDIte]
        exact hEqvK _ heK
      · have heI2 : e ∈ I₂ := Finset.mem_sdiff.mpr ⟨he2, heB2⟩
        have heNK : e ∉ K := Finset.disjoint_left.mp hI2DisjK heI2
        have heNI1 : e ∉ I₁ := Finset.disjoint_right.mp hI1DisjI2 heI2
        simp only [heB2, ↓reduceDIte]
        exact hEqv2 _ heNK heNI1 heI2

/-- Specialization of `disjointUnionCore_evalTensor` when `B_new = D₁.boundary ∪ D₂.boundary`
(zero contracted interface modes): evaluation factors directly into `D₁.evalTensor * D₂.evalTensor`. -/
theorem disjointUnionCore_evalTensor_full {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (D₁ D₂ : HyperTensorNet R J) (hDisjV : Disjoint D₁.verts D₂.verts)
    (hInt1Disj : Disjoint (D₁.modes \ D₁.boundary) D₂.modes)
    (hInt2Disj : Disjoint (D₂.modes \ D₂.boundary) D₁.modes)
    (i : ModePos J (D₁.boundary ∪ D₂.boundary)) :
    (disjointUnionCore D₁ D₂ hDisjV (D₁.boundary ∪ D₂.boundary) (Finset.Subset.refl _)).evalTensor i =
      D₁.evalTensor (resPos Finset.subset_union_left i) *
      D₂.evalTensor (resPos Finset.subset_union_right i) := by
  rw [disjointUnionCore_evalTensor D₁ D₂ hDisjV _ _ hInt1Disj hInt2Disj]
  have hSdiff : (D₁.boundary ∪ D₂.boundary) \ (D₁.boundary ∪ D₂.boundary) = ∅ := Finset.sdiff_self _
  have hUniq : Unique (ModePos J ((D₁.boundary ∪ D₂.boundary) \ (D₁.boundary ∪ D₂.boundary))) :=
    { default := fun m => False.elim (Finset.notMem_empty m.1 (hSdiff ▸ m.2))
      uniq := fun f => funext fun m => False.elim (Finset.notMem_empty m.1 (hSdiff ▸ m.2)) }
  rw [Fintype.sum_unique]
  congr 1
  · congr 1; funext ⟨e, he1⟩
    simp only [gluePos, resPos, Finset.mem_union_left _ he1, ↓reduceDIte]
  · congr 1; funext ⟨e, he2⟩
    simp only [gluePos, resPos, Finset.mem_union_right _ he2, ↓reduceDIte]

/-- Single-vertex loopless network carrying a tensor `T_v` on boundary `S` (requires `S.Nonempty`
or empty `modes = boundary = S`). -/
def singleVertCore {R M : Type} [Zero R] [DecidableEq M] {J : ModeTyping M}
    (v : Nat) (S : Finset M) (T_v : ModePos J S → R) : HyperTensorNet R J where
  verts := {v}
  modes := S
  boundary := S
  inc u := if u = v then S else ∅
  boundary_sub := Finset.Subset.refl _
  inc_sub u hu := by rw [Finset.mem_singleton.mp hu]; simp
  inc_outside u hu := by
    have hne : u ≠ v := fun h => hu (Finset.mem_singleton.mpr h)
    simp only [hne, ↓reduceIte]
  nondegenerate e he := ⟨v, Finset.mem_singleton_self v, by simp [he]⟩
  tensor u p :=
    if hu : u = v then
      T_v (fun m => p ⟨m.1, by simp only [hu, ↓reduceIte]; exact m.2⟩)
    else 0

/-- `singleVertCore` is always loopless (`modes = boundary`). -/
theorem singleVertCore_isLoopless {R M : Type} [Zero R] [DecidableEq M] {J : ModeTyping M}
    (v : Nat) (S : Finset M) (T_v : ModePos J S → R) :
    (singleVertCore v S T_v).IsLoopless :=
  fun _ ⟨heM, heNB, _⟩ => heNB heM

/-- Evaluation of `singleVertCore v S T_v` equals `T_v` directly. -/
theorem singleVertCore_evalTensor {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (v : Nat) (S : Finset M) (T_v : ModePos J S → R) (i : ModePos J S) :
    (singleVertCore v S T_v).evalTensor i = T_v i := by
  dsimp only [HyperTensorNet.evalTensor, singleVertCore]
  have hSdiff : S \ S = ∅ := Finset.sdiff_self S
  have hUniq : Unique (ModePos J (S \ S)) :=
    { default := fun m => False.elim (Finset.notMem_empty m.1 (hSdiff ▸ m.2))
      uniq := fun f => funext fun m => False.elim (Finset.notMem_empty m.1 (hSdiff ▸ m.2)) }
  rw [Fintype.sum_unique]
  simp only [Finset.prod_singleton, ↓reduceDIte]
  congr 1; funext ⟨e, he⟩
  simp only [gluePos, he, ↓reduceDIte]

/-- Empty-vertex, empty-mode scalar-`1` core network (`[AKK19-E1]`). -/
def emptyCore {R M : Type} [CommRing R] [DecidableEq M] (J : ModeTyping M) :
    HyperTensorNet R J where
  verts := ∅
  modes := ∅
  boundary := ∅
  inc _ := ∅
  boundary_sub := Finset.Subset.refl _
  inc_sub _ hv := False.elim (Finset.notMem_empty _ hv)
  inc_outside _ _ := rfl
  nondegenerate _ he := False.elim (Finset.notMem_empty _ he)
  tensor _ _ := 1

/-- `emptyCore` is loopless. -/
theorem emptyCore_isLoopless {R M : Type} [CommRing R] [DecidableEq M] (J : ModeTyping M) :
    (emptyCore (R := R) J).IsLoopless :=
  fun _ ⟨heM, _, _⟩ => False.elim (Finset.notMem_empty _ heM)

/-- Evaluation of `emptyCore` equals `1`. -/
theorem emptyCore_evalTensor {R M : Type} [CommRing R] [DecidableEq M] (J : ModeTyping M)
    (i : ModePos J ∅) :
    (emptyCore (R := R) J).evalTensor i = 1 := by
  dsimp only [HyperTensorNet.evalTensor, emptyCore]
  have hUniq : Unique (ModePos J (∅ \ ∅ : Finset M)) :=
    { default := fun m => False.elim (Finset.notMem_empty m.1 (by simpa using m.2))
      uniq := fun f => funext fun m => False.elim (Finset.notMem_empty m.1 (by simpa using m.2)) }
  rw [Fintype.sum_unique]
  exact Finset.prod_empty

/-- Degree-2 identity core `I_q` on two distinct modes `m₁ ≠ m₂` of length `q`. -/
def idVertCore {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (v : Nat) (m₁ m₂ : M) : HyperTensorNet R J :=
  singleVertCore v {m₁, m₂} fun p =>
    if (p ⟨m₁, Finset.mem_insert_self _ _⟩).1 =
       (p ⟨m₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).1
    then 1 else 0

/-- Evaluation of `idVertCore v m₁ m₂` equals `1` iff `i m₁ = i m₂` (as `Nat` indices). -/
theorem idVertCore_evalTensor {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (v : Nat) (m₁ m₂ : M) (i : ModePos J {m₁, m₂}) :
    (idVertCore (R := R) v m₁ m₂).evalTensor i =
      if (i ⟨m₁, Finset.mem_insert_self _ _⟩).1 =
         (i ⟨m₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).1
      then 1 else 0 :=
  singleVertCore_evalTensor v {m₁, m₂} _ i

/-- Degree-1 all-ones core `1_q` on a single mode `m`. -/
def oneVertCore {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (v : Nat) (m : M) : HyperTensorNet R J :=
  singleVertCore v {m} fun _ => 1

/-- Evaluation of `oneVertCore v m` equals `1`. -/
theorem oneVertCore_evalTensor {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (v : Nat) (m : M) (i : ModePos J {m}) :
    (oneVertCore (R := R) v m).evalTensor i = 1 :=
  singleVertCore_evalTensor v {m} _ i

/-- **3-Vertex Matrix-Multiplication Gadget (`mmGadgetNet`):**
given any rank-`d` bilinear decomposition `B : BilinearDecomp R (matMulTensor R q q q) d`, three
distinct vertices `vα, vβ, vγ`, six pairwise distinct `q`-modes `(xL, yL, yR, zR, xO, zO)`, and one
distinct `d`-mode `rMode`, constructs the 3-vertex core whose boundary is `{xL, yL, yR, zR, xO, zO}`,
whose unique internal mode is `rMode`, and whose evaluated tensor is `1` iff
`xL = xO ∧ yL = yR ∧ zR = zO` (`Eq. (30)` / `(35)` of AKK '19). -/
def mmGadgetNet {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {q d : Nat} (B : BilinearDecomp R (matMulTensor R q q q) d)
    (vα vβ vγ : Nat) (hvαβ : vα ≠ vβ) (hvαγ : vα ≠ vγ) (hvβγ : vβ ≠ vγ)
    (xL yL yR zR xO zO rMode : M)
    (hLen : J.len xL = q ∧ J.len yL = q ∧ J.len yR = q ∧ J.len zR = q ∧
      J.len xO = q ∧ J.len zO = q ∧ J.len rMode = d)
    (hRDisj : rMode ∉ ({xL, yL, yR, zR, xO, zO} : Finset M)) :
    HyperTensorNet R J where
  verts := {vα, vβ, vγ}
  modes := {xL, yL, yR, zR, xO, zO, rMode}
  boundary := {xL, yL, yR, zR, xO, zO}
  inc v :=
    if v = vα then {xL, yL, rMode}
    else if v = vβ then {yR, zR, rMode}
    else if v = vγ then {xO, zO, rMode}
    else ∅
  boundary_sub := by intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
  inc_sub v hv := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simp only [↓reduceIte]
      intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    · simp only [hvαβ.symm, ↓reduceIte]
      intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    · simp only [hvαγ.symm, hvβγ.symm, ↓reduceIte]
      intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
  inc_outside v hv := by
    have h1 : v ≠ vα := fun h => hv (by simp [h])
    have h2 : v ≠ vβ := fun h => hv (by simp [h])
    have h3 : v ≠ vγ := fun h => hv (by simp [h])
    simp only [h1, h2, h3, ↓reduceIte]
  nondegenerate e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨vα, by simp, by simp⟩
    · exact ⟨vα, by simp, by simp⟩
    · exact ⟨vβ, by simp, by simp [hvαβ.symm]⟩
    · exact ⟨vβ, by simp, by simp [hvαβ.symm]⟩
    · exact ⟨vγ, by simp, by simp [hvαγ.symm, hvβγ.symm]⟩
    · exact ⟨vγ, by simp, by simp [hvαγ.symm, hvβγ.symm]⟩
    · exact ⟨vα, by simp, by simp⟩
  tensor v p :=
    if h1 : v = vα then
      let a : Fin q := Fin.cast hLen.1 (p ⟨xL, by simp [h1]⟩)
      let b : Fin q := Fin.cast hLen.2.1 (p ⟨yL, by simp [h1]⟩)
      let t : Fin d := Fin.cast hLen.2.2.2.2.2.2 (p ⟨rMode, by simp [h1]⟩)
      B.left t (finProdFinEquiv (a, b))
    else if h2 : v = vβ then
      let b : Fin q := Fin.cast hLen.2.2.1 (p ⟨yR, by simp only [hvαβ.symm, h2, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩)
      let c : Fin q := Fin.cast hLen.2.2.2.1 (p ⟨zR, by simp only [hvαβ.symm, h2, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩)
      let t : Fin d := Fin.cast hLen.2.2.2.2.2.2 (p ⟨rMode, by simp only [hvαβ.symm, h2, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩)
      B.mid t (finProdFinEquiv (b, c))
    else if h3 : v = vγ then
      let a : Fin q := Fin.cast hLen.2.2.2.2.1 (p ⟨xO, by simp only [hvαγ.symm, hvβγ.symm, h3,
        ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩)
      let c : Fin q := Fin.cast hLen.2.2.2.2.2.1 (p ⟨zO, by simp only [hvαγ.symm, hvβγ.symm, h3,
        ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩)
      let t : Fin d := Fin.cast hLen.2.2.2.2.2.2 (p ⟨rMode, by simp only [hvαγ.symm, hvβγ.symm, h3,
        ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩)
      B.right t (finProdFinEquiv (a, c))
    else 0

/-- `mmGadgetNet` is always loopless (`rMode` is incident to all three vertices `vα, vβ, vγ`). -/
theorem mmGadgetNet_isLoopless {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {q d : Nat} (B : BilinearDecomp R (matMulTensor R q q q) d)
    (vα vβ vγ : Nat) (hvαβ : vα ≠ vβ) (hvαγ : vα ≠ vγ) (hvβγ : vβ ≠ vγ)
    (xL yL yR zR xO zO rMode : M)
    (hLen : J.len xL = q ∧ J.len yL = q ∧ J.len yR = q ∧ J.len zR = q ∧
      J.len xO = q ∧ J.len zO = q ∧ J.len rMode = d)
    (hRDisj : rMode ∉ ({xL, yL, yR, zR, xO, zO} : Finset M)) :
    (mmGadgetNet B vα vβ vγ hvαβ hvαγ hvβγ xL yL yR zR xO zO rMode hLen hRDisj).IsLoopless := by
  let D := mmGadgetNet B vα vβ vγ hvαβ hvαγ hvβγ xL yL yR zR xO zO rMode hLen hRDisj
  intro e ⟨heM, heNB, hCard1⟩
  have heR : e = rMode := by
    change e ∈ ({xL, yL, yR, zR, xO, zO, rMode} : Finset M) at heM
    change e ∉ ({xL, yL, yR, zR, xO, zO} : Finset M) at heNB
    simp only [Finset.mem_insert, Finset.mem_singleton] at heM heNB
    tauto
  rw [heR] at hCard1
  have hPair : ({vα, vβ} : Finset Nat) ⊆ D.incVerts rMode := by
    intro u hu
    rcases Finset.mem_insert.mp hu with hu1 | hu'
    · rw [hu1]; exact (D.mem_incVerts rMode vα).mpr ⟨by simp [D, mmGadgetNet], by simp [D, mmGadgetNet]⟩
    · rw [Finset.mem_singleton.mp hu']
      exact (D.mem_incVerts rMode vβ).mpr
        ⟨by simp [D, mmGadgetNet], by simp [D, mmGadgetNet, hvαβ.symm]⟩
  have h2 := Finset.card_le_card hPair
  rw [Finset.card_pair hvαβ, hCard1] at h2
  omega

/-- Exact tensor evaluation of `mmGadgetNet`: equals `1` iff `xL = xO ∧ yL = yR ∧ zR = zO`
(as `Nat` indices), and `0` otherwise (`Eq. (30)` of AKK '19). -/
theorem mmGadgetNet_evalTensor {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {q d : Nat} (B : BilinearDecomp R (matMulTensor R q q q) d)
    (vα vβ vγ : Nat) (hvαβ : vα ≠ vβ) (hvαγ : vα ≠ vγ) (hvβγ : vβ ≠ vγ)
    (xL yL yR zR xO zO rMode : M)
    (hLen : J.len xL = q ∧ J.len yL = q ∧ J.len yR = q ∧ J.len zR = q ∧
      J.len xO = q ∧ J.len zO = q ∧ J.len rMode = d)
    (hRDisj : rMode ∉ ({xL, yL, yR, zR, xO, zO} : Finset M))
    (i : ModePos J {xL, yL, yR, zR, xO, zO}) :
    (mmGadgetNet B vα vβ vγ hvαβ hvαγ hvβγ xL yL yR zR xO zO rMode hLen hRDisj).evalTensor i =
      if (i ⟨xL, by simp⟩).1 = (i ⟨xO, by simp⟩).1 ∧
         (i ⟨yL, by simp⟩).1 = (i ⟨yR, by simp⟩).1 ∧
         (i ⟨zR, by simp⟩).1 = (i ⟨zO, by simp⟩).1
      then 1 else 0 := by
  let D := mmGadgetNet B vα vβ vγ hvαβ hvαγ hvβγ xL yL yR zR xO zO rMode hLen hRDisj
  have hInt : D.modes \ D.boundary = {rMode} := by
    ext e
    change e ∈ ({xL, yL, yR, zR, xO, zO, rMode} : Finset M) \ {xL, yL, yR, zR, xO, zO} ↔
      e ∈ ({rMode} : Finset M)
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; tauto
    · rintro rfl; exact ⟨by tauto, by simpa using hRDisj⟩
  let eqvR : Fin d ≃ ModePos J (D.modes \ D.boundary) :=
    { toFun := fun t m =>
        have hm : m.1 = rMode := Finset.mem_singleton.mp (hInt ▸ m.2)
        Fin.cast (hm ▸ hLen.2.2.2.2.2.2.symm) t
      invFun := fun j => Fin.cast hLen.2.2.2.2.2.2 (j ⟨rMode, hInt ▸ Finset.mem_singleton_self _⟩)
      left_inv := fun t => by apply Fin.ext; simp
      right_inv := fun j => by
        funext ⟨e, he⟩
        have hre : e = rMode := Finset.mem_singleton.mp (hInt ▸ he)
        subst hre; apply Fin.ext; simp }
  change (∑ j : ModePos J (D.modes \ D.boundary),
    ∏ v ∈ ({vα, vβ, vγ} : Finset Nat), D.tensor v (gluePos (D.inc_sub_boundary_union_sdiff v) i j)) = _
  rw [← Equiv.sum_comp eqvR]
  have hProd : ∀ t : Fin d,
      (∏ v ∈ ({vα, vβ, vγ} : Finset Nat),
        D.tensor v (gluePos (D.inc_sub_boundary_union_sdiff v) i (eqvR t))) =
      B.left t (finProdFinEquiv (Fin.cast hLen.1 (i ⟨xL, by simp⟩),
          Fin.cast hLen.2.1 (i ⟨yL, by simp⟩))) *
      B.mid t (finProdFinEquiv (Fin.cast hLen.2.2.1 (i ⟨yR, by simp⟩),
          Fin.cast hLen.2.2.2.1 (i ⟨zR, by simp⟩))) *
      B.right t (finProdFinEquiv (Fin.cast hLen.2.2.2.2.1 (i ⟨xO, by simp⟩),
          Fin.cast hLen.2.2.2.2.2.1 (i ⟨zO, by simp⟩))) := by
    intro t
    rw [Finset.prod_insert (by simp [hvαβ, hvαγ]), Finset.prod_pair hvβγ, ← mul_assoc]
    have hxL : xL ∈ ({xL, yL, yR, zR, xO, zO} : Finset M) := by simp
    have hyL : yL ∈ ({xL, yL, yR, zR, xO, zO} : Finset M) := by simp
    have hyR : yR ∈ ({xL, yL, yR, zR, xO, zO} : Finset M) := by simp
    have hzR : zR ∈ ({xL, yL, yR, zR, xO, zO} : Finset M) := by simp
    have hxO : xO ∈ ({xL, yL, yR, zR, xO, zO} : Finset M) := by simp
    have hzO : zO ∈ ({xL, yL, yR, zR, xO, zO} : Finset M) := by simp
    have hα : D.tensor vα (gluePos (D.inc_sub_boundary_union_sdiff vα) i (eqvR t)) =
        B.left t (finProdFinEquiv (Fin.cast hLen.1 (i ⟨xL, hxL⟩),
          Fin.cast hLen.2.1 (i ⟨yL, hyL⟩))) := by
      dsimp only [D, mmGadgetNet]
      simp only [↓reduceDIte, gluePos, hxL, hyL, hRDisj]
      rfl
    have hβ : D.tensor vβ (gluePos (D.inc_sub_boundary_union_sdiff vβ) i (eqvR t)) =
        B.mid t (finProdFinEquiv (Fin.cast hLen.2.2.1 (i ⟨yR, hyR⟩),
          Fin.cast hLen.2.2.2.1 (i ⟨zR, hzR⟩))) := by
      dsimp only [D, mmGadgetNet]
      simp only [hvαβ.symm, ↓reduceDIte, gluePos, hyR, hzR, hRDisj]
      rfl
    have hγ : D.tensor vγ (gluePos (D.inc_sub_boundary_union_sdiff vγ) i (eqvR t)) =
        B.right t (finProdFinEquiv (Fin.cast hLen.2.2.2.2.1 (i ⟨xO, hxO⟩),
          Fin.cast hLen.2.2.2.2.2.1 (i ⟨zO, hzO⟩))) := by
      dsimp only [D, mmGadgetNet]
      simp only [hvαγ.symm, hvβγ.symm, ↓reduceDIte, gluePos, hxO, hzO, hRDisj]
      rfl
    rw [hα, hβ, hγ]
  simp_rw [hProd]
  have hD := (B.decomp
    (finProdFinEquiv (Fin.cast hLen.1 (i ⟨xL, by simp⟩), Fin.cast hLen.2.1 (i ⟨yL, by simp⟩)))
    (finProdFinEquiv (Fin.cast hLen.2.2.1 (i ⟨yR, by simp⟩), Fin.cast hLen.2.2.2.1 (i ⟨zR, by simp⟩)))
    (finProdFinEquiv (Fin.cast hLen.2.2.2.2.1 (i ⟨xO, by simp⟩),
      Fin.cast hLen.2.2.2.2.2.1 (i ⟨zO, by simp⟩)))).symm
  rw [hD]
  unfold matMulTensor
  dsimp only
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hCond :
      (Fin.cast hLen.1 (i ⟨xL, by simp⟩) = Fin.cast hLen.2.2.2.2.1 (i ⟨xO, by simp⟩) ∧
       Fin.cast hLen.2.1 (i ⟨yL, by simp⟩) = Fin.cast hLen.2.2.1 (i ⟨yR, by simp⟩) ∧
       Fin.cast hLen.2.2.2.1 (i ⟨zR, by simp⟩) = Fin.cast hLen.2.2.2.2.2.1 (i ⟨zO, by simp⟩)) ↔
      ((i ⟨xL, by simp⟩).1 = (i ⟨xO, by simp⟩).1 ∧
       (i ⟨yL, by simp⟩).1 = (i ⟨yR, by simp⟩).1 ∧
       (i ⟨zR, by simp⟩).1 = (i ⟨zO, by simp⟩).1) := by
    simp only [Fin.ext_iff, Fin.val_cast]
  by_cases hc : (i ⟨xL, by simp⟩).1 = (i ⟨xO, by simp⟩).1 ∧
      (i ⟨yL, by simp⟩).1 = (i ⟨yR, by simp⟩).1 ∧
      (i ⟨zR, by simp⟩).1 = (i ⟨zO, by simp⟩).1
  · simp only [hc, hCond.mpr hc, ↓reduceIte]
  · simp only [hc, mt hCond.mp hc, ↓reduceIte]

/-! ## Section 2: Homomorphism-Counting Forms & Parametric Branchwidth Contraction (`Lemma 5.6`) -/

/-- Uniform mode typing of length `n` on hyperedge-vertex pairs `Fin P.numE × Fin P.numV`
(`Eq. (21)` of AKK '19). -/
def homModeTyping (P : FiniteHypergraph) (n : Nat) (hn : 1 ≤ n) :
    ModeTyping (Fin P.numE × Fin P.numV) :=
  constModeTyping (Fin P.numE × Fin P.numV) n hn

/-- Input socket `E_e = {(e, v) | v ∈ e}` for hyperedge `e` of `P`. -/
def homEdgeSocket (P : FiniteHypergraph) (e : Fin P.numE) : Finset (Fin P.numE × Fin P.numV) :=
  Finset.univ.filter fun p => p.1 = e ∧ P.inc e p.2 = true

/-- Membership characterization for `homEdgeSocket P e`. -/
@[simp] theorem mem_homEdgeSocket (P : FiniteHypergraph) (e : Fin P.numE)
    (p : Fin P.numE × Fin P.numV) :
    p ∈ homEdgeSocket P e ↔ p.1 = e ∧ P.inc e p.2 = true := by
  simp [homEdgeSocket]

/-- Exact cardinality `(homEdgeSocket P e).card = (P.incVerts e).length`. -/
theorem homEdgeSocket_card (P : FiniteHypergraph) (e : Fin P.numE) :
    (homEdgeSocket P e).card = (P.incVerts e).length := by
  have hEq : homEdgeSocket P e = (P.incVerts e).toFinset.image (fun v => (e, v)) := by
    ext ⟨e', v⟩
    simp only [mem_homEdgeSocket, Finset.mem_image, List.mem_toFinset, FiniteHypergraph.incVerts,
      mem_canonSubset, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hinc⟩; exact ⟨v, hinc, rfl, rfl⟩
    · rintro ⟨v', hinc, rfl, rfl⟩; exact ⟨rfl, hinc⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  dsimp only [FiniteHypergraph.incVerts]
  exact List.toFinset_card_of_nodup (canonSubset_nodup _ _)

/-- Exact socket volume `(homModeTyping P n hn).modeVol (homEdgeSocket P e) = n ^ |e|`. -/
theorem homEdgeSocket_modeVol (P : FiniteHypergraph) (n : Nat) (hn : 1 ≤ n) (e : Fin P.numE) :
    (homModeTyping P n hn).modeVol (homEdgeSocket P e) = n ^ (P.incVerts e).length := by
  dsimp only [ModeTyping.modeVol, homModeTyping, constModeTyping]
  rw [Finset.prod_const, homEdgeSocket_card]

/-- **Homomorphism-Counting Multilinear Form `⟨n⟩_P` (`Eq. (21)` of AKK '19):**
an `|E(P)|`-linear form (`outSocket = ∅`) whose entry at `j` is `1` iff every pair of incident
modes sharing the same vertex `v ∈ V(P)` carries the same index in `Fin n`. -/
def homCountMap (R : Type) [CommRing R] (P : FiniteHypergraph) (n : Nat) (hn : 1 ≤ n) :
    SocketedMultilinearMap R (homModeTyping P n hn) P.numE where
  inSockets := homEdgeSocket P
  outSocket := ∅
  pairwise_disjoint_in e₁ e₂ hne := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    exact hne (((mem_homEdgeSocket P e₁ p).mp h1).1.symm.trans ((mem_homEdgeSocket P e₂ p).mp h2).1)
  disjoint_in_out _ := Finset.disjoint_empty_right _
  coeff j :=
    if ∀ (p₁ p₂ : {m // m ∈ (Finset.univ.biUnion (homEdgeSocket P)) ∪ ∅}),
      p₁.1.2 = p₂.1.2 → (j p₁).1 = (j p₂).1
    then 1 else 0

/-- Membership in `(homCountMap R P n hn).allModes`. -/
theorem mem_homCountMap_allModes {R : Type} [CommRing R] (P : FiniteHypergraph) (n : Nat)
    (hn : 1 ≤ n) (p : Fin P.numE × Fin P.numV) :
    p ∈ (homCountMap R P n hn).allModes ↔ P.inc p.1 p.2 = true := by
  simp only [SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes, homCountMap,
    Finset.union_empty, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_homEdgeSocket]
  constructor
  · rintro ⟨e, rfl, hinc⟩; exact hinc
  · intro hinc; exact ⟨p.1, rfl, hinc⟩

/-- Predicate stating that every vertex of `P` is incident to at least one hyperedge. -/
def NoIsolatedVerts (P : FiniteHypergraph) : Prop :=
  ∀ v : Fin P.numV, ∃ e : Fin P.numE, P.inc e v = true

/-- **Exact Homomorphism-Counting Evaluation (`Eq. (20)` of AKK '19):**
whenever `NoIsolatedVerts P` holds, evaluating `homCountMap R P n hn` on input tensors `X` equals
`∑_{σ : V(P) → [n]} ∏_{e ∈ E(P)} X^{(e)}_{σ|_e}`. -/
theorem evalMap_homCountMap_eq {R : Type} [CommRing R] (P : FiniteHypergraph) (n : Nat)
    (hn : 1 ≤ n) (hNoIso : NoIsolatedVerts P)
    (X : ∀ e : Fin P.numE, ModeTensor R (homModeTyping P n hn) (homEdgeSocket P e))
    (jOut : ModePos (homModeTyping P n hn) ∅) :
    (homCountMap R P n hn).evalMap X jOut =
      ∑ σ : Fin P.numV → Fin n,
        ∏ e : Fin P.numE, X e (fun m => σ m.1.2) := by
  let A := homCountMap R P n hn
  let toPos : (Fin P.numV → Fin n) → ModePos (homModeTyping P n hn) A.inModes :=
    fun σ m => σ m.1.2
  have hInj : Function.Injective toPos := by
    intro σ₁ σ₂ hEq
    funext v
    obtain ⟨e, hev⟩ := hNoIso v
    have hm : (e, v) ∈ A.inModes := by
      have : (e, v) ∈ A.allModes := (mem_homCountMap_allModes (R := R) P n hn (e, v)).mpr hev
      simpa [SocketedMultilinearMap.allModes, A, homCountMap] using this
    exact congrFun hEq ⟨(e, v), hm⟩
  dsimp only [SocketedMultilinearMap.evalMap]
  change (∑ j : ModePos (homModeTyping P n hn) A.inModes,
    A.coeff (gluePos (Finset.Subset.refl _) j jOut) *
      ∏ e : Fin P.numE, X e (resPos (A.inSocket_sub_inModes e) j)) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : ModePos (homModeTyping P n hn) A.inModes => ∃ σ, toPos σ = j)]
  have hZero : (∑ j ∈ Finset.univ.filter
      (fun j : ModePos (homModeTyping P n hn) A.inModes => ¬∃ σ, toPos σ = j),
      A.coeff (gluePos (Finset.Subset.refl _) j jOut) *
        ∏ e : Fin P.numE, X e (resPos (A.inSocket_sub_inModes e) j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hNotEx : ¬∃ σ, toPos σ = j := (Finset.mem_filter.mp hj).2
    have hCoeff0 : A.coeff (gluePos (Finset.Subset.refl _) j jOut) = 0 := by
      dsimp only [A, homCountMap]
      split_ifs with hc
      · exfalso
        let σ : Fin P.numV → Fin n := fun v =>
          let e := (hNoIso v).choose
          have hev : P.inc e v = true := (hNoIso v).choose_spec
          have hm : (e, v) ∈ A.inModes := by
            have := (mem_homCountMap_allModes (R := R) P n hn (e, v)).mpr hev
            simpa [SocketedMultilinearMap.allModes, A, homCountMap] using this
          j ⟨(e, v), hm⟩
        refine hNotEx ⟨σ, funext fun ⟨⟨e, v⟩, hm⟩ => ?_⟩
        have hev : P.inc (hNoIso v).choose v = true := (hNoIso v).choose_spec
        have hm' : ((hNoIso v).choose, v) ∈ A.inModes := by
          have := (mem_homCountMap_allModes (R := R) P n hn ((hNoIso v).choose, v)).mpr hev
          simpa [SocketedMultilinearMap.allModes, A, homCountMap] using this
        have hEqVal := hc ⟨((hNoIso v).choose, v), Finset.mem_union_left _ hm'⟩
          ⟨(e, v), Finset.mem_union_left _ hm⟩ rfl
        have hm1 : ((hNoIso v).choose, v) ∈ Finset.univ.biUnion (homEdgeSocket P) := hm'
        have hm2 : (e, v) ∈ Finset.univ.biUnion (homEdgeSocket P) := hm
        simp only [gluePos, hm1, hm2, ↓reduceDIte] at hEqVal
        exact Fin.ext hEqVal
      · rfl
    rw [hCoeff0, zero_mul]
  rw [hZero, add_zero]
  refine (Finset.sum_bij (fun σ _ => toPos σ) ?_ ?_ ?_ ?_).symm
  · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, rfl⟩⟩
  · intro σ₁ _ σ₂ _ h; exact hInj h
  · intro j hj
    obtain ⟨σ, rfl⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨σ, Finset.mem_univ _, rfl⟩
  · intro σ _
    have hCoeff1 : A.coeff (gluePos (Finset.Subset.refl _) (toPos σ) jOut) = 1 := by
      dsimp only [A, homCountMap]
      split_ifs with hc
      · rfl
      · exfalso; apply hc; intro p₁ p₂ hv
        have hp1 : p₁.1 ∈ Finset.univ.biUnion (homEdgeSocket P) := by
          simpa using p₁.2
        have hp2 : p₂.1 ∈ Finset.univ.biUnion (homEdgeSocket P) := by
          simpa using p₂.2
        simp only [gluePos, hp1, hp2, ↓reduceDIte, toPos, hv]
    rw [hCoeff1, one_mul]
    rfl

/-- Exact maximum socket volume of `homCountMap R P n hn` (`1 ≤ P.numE`):
equals `max_{e ∈ E(P)} n ^ |e|`. -/
theorem homCountMap_maxSocketVol {R : Type} [CommRing R] (P : FiniteHypergraph) (hE : 1 ≤ P.numE)
    (n : Nat) (hn : 1 ≤ n) :
    (homCountMap R P n hn).maxSocketVol =
      Finset.univ.sup (fun e : Fin P.numE => n ^ (P.incVerts e).length) := by
  dsimp only [SocketedMultilinearMap.maxSocketVol]
  have hOut : (homModeTyping P n hn).modeVol (homCountMap R P n hn).outSocket = 1 := by
    change (homModeTyping P n hn).modeVol ∅ = 1
    simp [ModeTyping.modeVol]
  have hSupEq : (Finset.univ.sup fun e : Fin P.numE =>
      (homModeTyping P n hn).modeVol ((homCountMap R P n hn).inSockets e)) =
      Finset.univ.sup (fun e : Fin P.numE => n ^ (P.incVerts e).length) := by
    refine Finset.sup_congr rfl fun e _ => homEdgeSocket_modeVol P n hn e
  rw [hOut, hSupEq]
  have h1Le : 1 ≤ Finset.univ.sup (fun e : Fin P.numE => n ^ (P.incVerts e).length) := by
    have h0 : 1 ≤ n ^ (P.incVerts ⟨0, hE⟩).length := Nat.one_le_pow _ _ hn
    exact le_trans h0 (Finset.le_sup (f := fun e : Fin P.numE => n ^ (P.incVerts e).length)
      (Finset.mem_univ (⟨0, hE⟩ : Fin P.numE)))
  exact max_eq_right h1Le

/-- Reusable cost bound for folding a list of non-socket vertices `vs` into a socket-bearing
base tree `T₀` via `foldLeftBTree.foldLeftBTreeAux`: each step is Case (ii) of `amortizedStepCost`,
so amortized cost is bounded by prefix `subBoundary` volumes and `treeCost` by prefix step modes. -/
theorem foldLeftBTreeAux_cost_le {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (sockSet : Finset Nat) (A_bd C_bd : Nat) :
    ∀ (vs : List Nat) (T₀ : BTree Nat),
      (leafSet T₀ ∩ sockSet).Nonempty →
      (∀ v ∈ vs, v ∉ sockSet) →
      (∀ k (hk : k < vs.length),
        J.modeVol (D.subBoundary (leafSet T₀ ∪ (vs.take k).toFinset)) ≤ A_bd ∧
        J.modeVol (D.subBoundary (leafSet T₀ ∪ (vs.take (k + 1)).toFinset)) ≤ A_bd ∧
        J.modeVol (D.subBoundary (leafSet T₀ ∪ (vs.take k).toFinset) ∪ D.subBoundary {vs[k]}) ≤ C_bd) →
      D.amortizedCost sockSet (foldLeftBTree.foldLeftBTreeAux T₀ vs) ≤
        max (D.amortizedCost sockSet T₀) A_bd ∧
      D.treeCost (foldLeftBTree.foldLeftBTreeAux T₀ vs) ≤ max (D.treeCost T₀) C_bd
  | [], T₀, _, _, _ => ⟨le_max_left _ _, le_max_left _ _⟩
  | v :: vs, T₀, hSock0, hNoSock, hStep => by
      have h0 := hStep 0 (by simp)
      simp only [List.take_zero, List.toFinset_nil, Finset.union_empty, List.take_succ_cons,
        List.toFinset_cons, List.getElem_cons_zero] at h0
      have hvNS : v ∉ sockSet := hNoSock v List.mem_cons_self
      have hLeafEmpty : ¬(leafSet (.leaf v) ∩ sockSet).Nonempty := by
        intro ⟨u, hu⟩
        have hu' := Finset.mem_inter.mp hu
        have huv : u = v := by simpa [leafSet, BTree.leaves] using hu'.1
        exact hvNS (huv ▸ hu'.2)
      have hNodeLeaf : leafSet (.node T₀ (.leaf v)) = leafSet T₀ ∪ {v} := by
        rw [leafSet_node]; simp [leafSet, BTree.leaves]
      have hSock1 : (leafSet (.node T₀ (.leaf v)) ∩ sockSet).Nonempty := by
        obtain ⟨s, hs⟩ := hSock0
        have hs' := Finset.mem_inter.mp hs
        exact ⟨s, Finset.mem_inter.mpr ⟨hNodeLeaf ▸ Finset.mem_union_left _ hs'.1, hs'.2⟩⟩
      have hAmort1 : D.amortizedCost sockSet (.node T₀ (.leaf v)) ≤
          max (D.amortizedCost sockSet T₀) A_bd := by
        dsimp only [HyperTensorNet.amortizedCost, HyperTensorNet.amortizedStepCost]
        simp only [hSock0, hLeafEmpty, ↓reduceIte]
        have h1 : J.modeVol (D.subBoundary (leafSet (.node T₀ (.leaf v)))) ≤ A_bd := by
          rw [hNodeLeaf]; simpa [Finset.union_comm] using h0.2.1
        have hLeaf1 : 1 ≤ D.amortizedCost sockSet T₀ := D.one_le_amortizedCost sockSet T₀
        exact max_le (max_le (le_trans h1 (le_max_right _ _)) (le_trans h0.1 (le_max_right _ _)))
          (max_le (le_max_left _ _) (le_trans hLeaf1 (le_max_left _ _)))
      have hTree1 : D.treeCost (.node T₀ (.leaf v)) ≤ max (D.treeCost T₀) C_bd := by
        dsimp only [HyperTensorNet.treeCost, HyperTensorNet.treeStepModes]
        have hStepEq : D.subBoundary (leafSet (.leaf v)) = D.subBoundary {v} := by
          simp [leafSet, BTree.leaves]
        rw [hStepEq]
        exact max_le (le_trans h0.2.2 (le_max_right _ _))
          (max_le (le_max_left _ _) (Nat.zero_le _))
      have hStepRec : ∀ k (hk : k < vs.length),
          J.modeVol (D.subBoundary (leafSet (.node T₀ (.leaf v)) ∪ (vs.take k).toFinset)) ≤ A_bd ∧
          J.modeVol (D.subBoundary (leafSet (.node T₀ (.leaf v)) ∪ (vs.take (k + 1)).toFinset)) ≤ A_bd ∧
          J.modeVol (D.subBoundary (leafSet (.node T₀ (.leaf v)) ∪ (vs.take k).toFinset) ∪
            D.subBoundary {vs[k]}) ≤ C_bd := by
        intro k hk
        have hk' := hStep (k + 1) (Nat.succ_lt_succ hk)
        have hEqK : leafSet (.node T₀ (.leaf v)) ∪ (vs.take k).toFinset =
            leafSet T₀ ∪ ((v :: vs).take (k + 1)).toFinset := by
          rw [hNodeLeaf, List.take_succ_cons, List.toFinset_cons]
          ext x; simp [or_left_comm, or_comm]
        have hEqK1 : leafSet (.node T₀ (.leaf v)) ∪ (vs.take (k + 1)).toFinset =
            leafSet T₀ ∪ ((v :: vs).take (k + 2)).toFinset := by
          rw [hNodeLeaf, List.take_succ_cons, List.toFinset_cons]
          ext x; simp [or_left_comm, or_comm]
        rw [hEqK, hEqK1]
        exact hk'
      have hIH := foldLeftBTreeAux_cost_le D sockSet A_bd C_bd vs (.node T₀ (.leaf v)) hSock1
        (fun u hu => hNoSock u (List.mem_cons_of_mem v hu)) hStepRec
      exact ⟨le_trans hIH.1 (max_le hAmort1 (le_max_right _ _)),
        le_trans hIH.2 (max_le hTree1 (le_max_right _ _))⟩

/-- Auxiliary mode length function for branchwidth homomorphism contraction: even `Nat` modes have
length `q` (vertex-consistency modes) and odd `Nat` modes have length `d` (bilinear rank modes). -/
def homAuxLen (q d : Nat) (m : Nat) : Nat :=
  if m % 2 = 0 then q else d

/-- `homAuxLen q d m ≥ 1` whenever `1 ≤ q` and `1 ≤ d`. -/
theorem homAuxLen_pos {q d : Nat} (hq : 1 ≤ q) (hd : 1 ≤ d) (m : Nat) : 1 ≤ homAuxLen q d m := by
  dsimp only [homAuxLen]; split_ifs <;> assumption

/-- Three-way partition of the three incident cut boundaries `C_x, C_y, C_z` at an internal node
`.node l r` of a branch decomposition (`l.leaves` and `r.leaves` disjoint). -/
theorem cut_three_way_partition (P : FiniteHypergraph) (L R : List (Fin P.numE))
    (hDisj : ∀ e : Fin P.numE, e ∈ L → e ∈ R → False) :
    let Cx := (cutBoundary P (L ++ R)).toFinset
    let Cy := (cutBoundary P L).toFinset
    let Cz := (cutBoundary P R).toFinset
    let Cxyz := Cx ∩ Cy ∩ Cz
    let Cxy := (Cx ∩ Cy) \ Cz
    let Cxz := (Cx ∩ Cz) \ Cy
    let Cyz := (Cy ∩ Cz) \ Cx
    Cx = Cxy ∪ Cxz ∪ Cxyz ∧
    Cy = Cxy ∪ Cyz ∪ Cxyz ∧
    Cz = Cxz ∪ Cyz ∪ Cxyz ∧
    Disjoint Cxy Cxz ∧ Disjoint Cxy Cyz ∧ Disjoint Cxy Cxyz ∧
    Disjoint Cxz Cyz ∧ Disjoint Cxz Cxyz ∧ Disjoint Cyz Cxyz := by
  intro Cx Cy Cz Cxyz Cxy Cxz Cyz
  have hCovX : ∀ v ∈ Cx, v ∈ Cy ∨ v ∈ Cz := by
    intro v hv
    have hv' := (mem_cutBoundary_iff P (L ++ R) v).mp (List.mem_toFinset.mp hv)
    obtain ⟨⟨e₁, h1, hi1⟩, ⟨e₂, h2, hi2⟩⟩ := hv'
    rcases List.mem_append.mp h1 with h1L | h1R
    · exact Or.inl (List.mem_toFinset.mpr ((mem_cutBoundary_iff P L v).mpr
        ⟨⟨e₁, h1L, hi1⟩, ⟨e₂, fun h => h2 (List.mem_append_left _ h), hi2⟩⟩))
    · exact Or.inr (List.mem_toFinset.mpr ((mem_cutBoundary_iff P R v).mpr
        ⟨⟨e₁, h1R, hi1⟩, ⟨e₂, fun h => h2 (List.mem_append_right _ h), hi2⟩⟩))
  have hCovY : ∀ v ∈ Cy, v ∈ Cx ∨ v ∈ Cz := by
    intro v hv
    obtain ⟨⟨e₁, h1, hi1⟩, ⟨e₂, h2, hi2⟩⟩ := (mem_cutBoundary_iff P L v).mp (List.mem_toFinset.mp hv)
    by_cases h2R : e₂ ∈ R
    · exact Or.inr (List.mem_toFinset.mpr ((mem_cutBoundary_iff P R v).mpr
        ⟨⟨e₂, h2R, hi2⟩, ⟨e₁, fun h => hDisj e₁ h1 h, hi1⟩⟩))
    · exact Or.inl (List.mem_toFinset.mpr ((mem_cutBoundary_iff P (L ++ R) v).mpr
        ⟨⟨e₁, List.mem_append_left _ h1, hi1⟩,
         ⟨e₂, fun h => (List.mem_append.mp h).elim h2 h2R, hi2⟩⟩))
  have hCovZ : ∀ v ∈ Cz, v ∈ Cx ∨ v ∈ Cy := by
    intro v hv
    obtain ⟨⟨e₁, h1, hi1⟩, ⟨e₂, h2, hi2⟩⟩ := (mem_cutBoundary_iff P R v).mp (List.mem_toFinset.mp hv)
    by_cases h2L : e₂ ∈ L
    · exact Or.inr (List.mem_toFinset.mpr ((mem_cutBoundary_iff P L v).mpr
        ⟨⟨e₂, h2L, hi2⟩, ⟨e₁, fun h => hDisj e₁ h h1, hi1⟩⟩))
    · exact Or.inl (List.mem_toFinset.mpr ((mem_cutBoundary_iff P (L ++ R) v).mpr
        ⟨⟨e₁, List.mem_append_right _ h1, hi1⟩,
         ⟨e₂, fun h => (List.mem_append.mp h).elim h2L h2, hi2⟩⟩))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Cxy, Cxz, Cxyz]
    constructor
    · intro hx; rcases hCovX v hx with hy | hz
      · by_cases hz' : v ∈ Cz <;> tauto
      · by_cases hy' : v ∈ Cy <;> tauto
    · tauto
  · ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Cxy, Cyz, Cxyz]
    constructor
    · intro hy; rcases hCovY v hy with hx | hz
      · by_cases hz' : v ∈ Cz <;> tauto
      · by_cases hx' : v ∈ Cx <;> tauto
    · tauto
  · ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Cxz, Cyz, Cxyz]
    constructor
    · intro hz; rcases hCovZ v hz with hx | hy
      · by_cases hy' : v ∈ Cy <;> tauto
      · by_cases hx' : v ∈ Cx <;> tauto
    · tauto
  · exact Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
  · exact Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
  · exact Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  · exact Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
  · exact Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).2
  · exact Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).1

/-- Leaf core network for a single hyperedge `e : Fin P.numE` in `homCountMap R P q`:
places a degree-2 `I_q` vertex `(v0 + v)` on `{Sum.inl (e, v), Sum.inr (cutMode v)}` for each
crossing vertex `v ∈ C_e`, and a degree-1 all-ones vertex `(v0 + v)` on `{Sum.inl (e, v)}` for
each edge-private vertex `v ∈ e \ C_e`. -/
private def homLeafCore {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq1 : 1 ≤ q) (hd1 : 1 ≤ d) (e : Fin P.numE) (C_e : Finset (Fin P.numV))
    (hCeSub : ∀ v ∈ C_e, P.inc e v = true)
    (cutMode : Fin P.numV → Nat) (v0 : Nat) :
    HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)) where
  verts := (P.incVerts e).toFinset.image fun v => v0 + v.1
  modes := embedModes (homEdgeSocket P e) ∪ C_e.image fun v => Sum.inr (cutMode v)
  boundary := embedModes (homEdgeSocket P e) ∪ C_e.image fun v => Sum.inr (cutMode v)
  inc u :=
    if h : v0 ≤ u ∧ u - v0 < P.numV then
      let v : Fin P.numV := ⟨u - v0, h.2⟩
      if P.inc e v = true then
        if v ∈ C_e then {Sum.inl (e, v), Sum.inr (cutMode v)} else {Sum.inl (e, v)}
      else ∅
    else ∅
  boundary_sub := Finset.Subset.refl _
  inc_sub u hu := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hIncV : P.inc e v = true := by
      simpa [FiniteHypergraph.incVerts, mem_canonSubset] using List.mem_toFinset.mp hv
    have hSub : v0 ≤ v0 + v.1 ∧ v0 + v.1 - v0 < P.numV := ⟨Nat.le_add_right _ _, by simp⟩
    have hFin : (⟨v0 + v.1 - v0, hSub.2⟩ : Fin P.numV) = v := Fin.ext (by simp)
    simp only [hSub, ↓reduceDIte, hFin, hIncV, ↓reduceIte]
    by_cases hvc : v ∈ C_e
    · simp only [hvc, ↓reduceIte]
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hIncV⟩, rfl⟩)
      · rw [Finset.mem_singleton.mp hm']
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc)
    · simp only [hvc, ↓reduceIte]
      intro m hm
      rw [Finset.mem_singleton.mp hm]
      exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hIncV⟩, rfl⟩)
  inc_outside u hu := by
    by_cases h : v0 ≤ u ∧ u - v0 < P.numV
    · by_cases hIncV : P.inc e ⟨u - v0, h.2⟩ = true
      · exfalso; apply hu
        refine Finset.mem_image.mpr ⟨⟨u - v0, h.2⟩, ?_, by dsimp; omega⟩
        exact List.mem_toFinset.mpr (by simpa [FiniteHypergraph.incVerts, mem_canonSubset] using hIncV)
      · simp [h, hIncV]
    · simp only [h, ↓reduceDIte]
  nondegenerate m hm := by
    rcases Finset.mem_union.mp hm with h1 | h2
    · obtain ⟨⟨e', v⟩, hp, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨he', hIncV⟩ := (mem_homEdgeSocket P e (e', v)).mp hp
      dsimp only at he'; rw [he'] at hIncV ⊢
      have hvMem : v ∈ (P.incVerts e).toFinset :=
        List.mem_toFinset.mpr (by simpa [FiniteHypergraph.incVerts, mem_canonSubset] using hIncV)
      refine ⟨v0 + v.1, Finset.mem_image_of_mem _ hvMem, ?_⟩
      have hSub : v0 ≤ v0 + v.1 ∧ v0 + v.1 - v0 < P.numV := ⟨Nat.le_add_right _ _, by simp⟩
      have hFin : (⟨v0 + v.1 - v0, hSub.2⟩ : Fin P.numV) = v := Fin.ext (by simp)
      simp only [hSub, ↓reduceDIte, hFin, hIncV, ↓reduceIte]
      by_cases hvc : v ∈ C_e <;> simp [hvc]
    · obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp h2
      have hIncV : P.inc e v = true := hCeSub v hvc
      have hvMem : v ∈ (P.incVerts e).toFinset :=
        List.mem_toFinset.mpr (by simpa [FiniteHypergraph.incVerts, mem_canonSubset] using hIncV)
      refine ⟨v0 + v.1, Finset.mem_image_of_mem _ hvMem, ?_⟩
      have hSub : v0 ≤ v0 + v.1 ∧ v0 + v.1 - v0 < P.numV := ⟨Nat.le_add_right _ _, by simp⟩
      have hFin : (⟨v0 + v.1 - v0, hSub.2⟩ : Fin P.numV) = v := Fin.ext (by simp)
      simp only [hSub, ↓reduceDIte, hFin, hIncV, hvc, ↓reduceIte]
      simp
  tensor u p :=
    if h : v0 ≤ u ∧ u - v0 < P.numV then
      if hIncV : P.inc e ⟨u - v0, h.2⟩ = true then
        if hvc : ⟨u - v0, h.2⟩ ∈ C_e then
          if (p ⟨Sum.inl (e, ⟨u - v0, h.2⟩), by simp only [h, ↓reduceDIte, hIncV, hvc, ↓reduceIte]; simp⟩).1 =
             (p ⟨Sum.inr (cutMode ⟨u - v0, h.2⟩), by simp only [h, ↓reduceDIte, hIncV, hvc, ↓reduceIte]; simp⟩).1
          then 1 else 0
        else 1
      else 0
    else 0

/-- Exact evaluation of `homLeafCore`: `1` iff every `v ∈ C_e` satisfies `i (e, v) = i (cutMode v)`. -/
private theorem homLeafCore_evalTensor {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq1 : 1 ≤ q) (hd1 : 1 ≤ d) (e : Fin P.numE) (C_e : Finset (Fin P.numV))
    (hCeSub : ∀ v ∈ C_e, P.inc e v = true) (cutMode : Fin P.numV → Nat) (v0 : Nat)
    (i : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
      (homLeafCore (R := R) P hq1 hd1 e C_e hCeSub cutMode v0).boundary) :
    (homLeafCore (R := R) P hq1 hd1 e C_e hCeSub cutMode v0).evalTensor i =
      if ∀ (v : Fin P.numV) (hvc : v ∈ C_e),
          (i ⟨Sum.inl (e, v), Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hCeSub v hvc⟩, rfl⟩)⟩).1 =
          (i ⟨Sum.inr (cutMode v), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc)⟩).1
      then 1 else 0 := by
  let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
  let D := homLeafCore (R := R) P hq1 hd1 e C_e hCeSub cutMode v0
  have hSdiff : D.modes \ D.boundary = ∅ := Finset.sdiff_self _
  have hUniq : Unique (ModePos J_ext (D.modes \ D.boundary)) :=
    { default := fun m => False.elim (Finset.notMem_empty m.1 (hSdiff ▸ m.2))
      uniq := fun f => funext fun m => False.elim (Finset.notMem_empty m.1 (hSdiff ▸ m.2)) }
  dsimp only [HyperTensorNet.evalTensor]
  rw [Fintype.sum_unique]
  change (∏ u ∈ (P.incVerts e).toFinset.image (fun v => v0 + v.1),
    D.tensor u (gluePos (D.inc_sub_boundary_union_sdiff u) i default)) = _
  rw [Finset.prod_image (fun v₁ _ v₂ _ h => Fin.ext (by omega))]
  have hTerm : ∀ v ∈ (P.incVerts e).toFinset,
      D.tensor (v0 + v.1) (gluePos (D.inc_sub_boundary_union_sdiff (v0 + v.1)) i default) =
        if hvc : v ∈ C_e then
          if (i ⟨Sum.inl (e, v), Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hCeSub v hvc⟩, rfl⟩)⟩).1 =
             (i ⟨Sum.inr (cutMode v), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc)⟩).1
          then 1 else 0
        else 1 := by
    intro v hv
    have hIncV : P.inc e v = true := by
      simpa [FiniteHypergraph.incVerts, mem_canonSubset] using List.mem_toFinset.mp hv
    have hSub : v0 ≤ v0 + v.1 ∧ v0 + v.1 - v0 < P.numV := ⟨Nat.le_add_right _ _, by simp⟩
    have hFin : (⟨v0 + v.1 - v0, hSub.2⟩ : Fin P.numV) = v := Fin.ext (by simp)
    have hIncU : P.inc e ⟨v0 + v.1 - v0, hSub.2⟩ = true := hFin.symm ▸ hIncV
    dsimp only [D, homLeafCore]
    simp only [hSub.1, hSub.2, and_self, ↓reduceDIte, hIncU]
    by_cases hvc : v ∈ C_e
    · have hvcU : (⟨v0 + v.1 - v0, hSub.2⟩ : Fin P.numV) ∈ C_e := hFin.symm ▸ hvc
      simp only [hvc, hvcU, ↓reduceDIte, gluePos]
      have h1 : (Sum.inl (e, (⟨v0 + v.1 - v0, hSub.2⟩ : Fin P.numV)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈
          D.boundary :=
        Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨(e, _), (mem_homEdgeSocket P e _).mpr ⟨rfl, hIncU⟩, rfl⟩)
      have h2 : (Sum.inr (cutMode ⟨v0 + v.1 - v0, hSub.2⟩) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈
          D.boundary :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvcU)
      have h1' : (Sum.inl (e, (⟨v0 + v.1 - v0, hSub.2⟩ : Fin P.numV)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈
          embedModes (homEdgeSocket P e) ∪ C_e.image fun v => Sum.inr (cutMode v) := h1
      have h2' : (Sum.inr (cutMode ⟨v0 + v.1 - v0, hSub.2⟩) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈
          embedModes (homEdgeSocket P e) ∪ C_e.image fun v => Sum.inr (cutMode v) := h2
      simp only [h1', h2', ↓reduceDIte]
      have hEq1 : ∀ (v' : Fin P.numV) (hv' : v' = v) (hm : Sum.inl (e, v') ∈ D.boundary),
          (i ⟨Sum.inl (e, v'), hm⟩).1 =
          (i ⟨Sum.inl (e, v), Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hCeSub v hvc⟩, rfl⟩)⟩).1 :=
        fun _ hv' _ => by subst hv'; rfl
      have hEq2 : ∀ (v' : Fin P.numV) (hv' : v' = v) (hm : Sum.inr (cutMode v') ∈ D.boundary),
          (i ⟨Sum.inr (cutMode v'), hm⟩).1 =
          (i ⟨Sum.inr (cutMode v), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc)⟩).1 :=
        fun _ hv' _ => by subst hv'; rfl
      exact if_congr (by
        have hE1 := hEq1 _ hFin h1
        have hE2 := hEq2 _ hFin h2
        exact Iff.intro (fun h => hE1.symm.trans (h.trans hE2))
          (fun h => hE1.trans (h.trans hE2.symm))) rfl rfl
    · have hvcU : (⟨v0 + v.1 - v0, hSub.2⟩ : Fin P.numV) ∉ C_e := fun h => hvc (hFin ▸ h)
      simp only [hvc, hvcU, ↓reduceDIte]
  rw [Finset.prod_congr rfl hTerm]
  have hSubInc : C_e ⊆ (P.incVerts e).toFinset := fun v hvc =>
    List.mem_toFinset.mpr (by simpa [FiniteHypergraph.incVerts, mem_canonSubset] using hCeSub v hvc)
  rw [← Finset.prod_subset hSubInc (fun v _ hnv => by simp only [hnv, ↓reduceDIte])]
  have hProdC : (∏ v ∈ C_e, if hvc : v ∈ C_e then
      (if (i ⟨Sum.inl (e, v), Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hCeSub v hvc⟩, rfl⟩)⟩).1 =
       (i ⟨Sum.inr (cutMode v), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc)⟩).1
       then (1 : R) else 0) else 1) =
      (∏ v ∈ C_e.attach, if (i ⟨Sum.inl (e, v.1), Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨(e, v.1), (mem_homEdgeSocket P e _).mpr ⟨rfl, hCeSub v.1 v.2⟩, rfl⟩)⟩).1 =
       (i ⟨Sum.inr (cutMode v.1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ v.2)⟩).1
       then (1 : R) else 0) := by
    rw [← Finset.prod_attach C_e]
    refine Finset.prod_congr rfl fun v _ => by simp only [v.2, ↓reduceDIte]
  rw [hProdC, prod_ite_one_zero]
  split_ifs with h1 h2 h3
  · rfl
  · exact False.elim (h2 fun v hvc => h1 ⟨v, hvc⟩ (Finset.mem_attach _ _))
  · exact False.elim (h1 fun v _ => h3 v.1 v.2)
  · rfl

/-- Unique-pin sum collapse: if `Q k ↔ k = target ∧ P_rest`, summing `if Q k then 1 else 0` over
`k : ModePos J S` collapses to `if P_rest then 1 else 0`. -/
theorem sum_ite_pin {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (S : Finset M) (target : ModePos J S) (P_rest : Prop) [Decidable P_rest]
    (Q : ModePos J S → Prop) [DecidablePred Q]
    (hEquiv : ∀ k : ModePos J S, Q k ↔ k = target ∧ P_rest) :
    (∑ k : ModePos J S, if Q k then (1 : R) else 0) = if P_rest then 1 else 0 := by
  rw [Finset.sum_eq_single target]
  · by_cases hp : P_rest
    · simp only [hp, (hEquiv target).mpr ⟨rfl, hp⟩, ↓reduceIte]
    · have hnq : ¬Q target := fun h => hp ((hEquiv target).mp h).2
      simp only [hp, hnq, ↓reduceIte]
  · intro k _ hne
    have hnq : ¬Q k := fun h => hne ((hEquiv k).mp h).1
    simp only [hnq, ↓reduceIte]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Disjoint parallel batch of `m` matrix-multiplication gadgets (`mmGadgetNet`) on vertices
`v0 + 3 * i + {0, 1, 2}` and pairwise disjoint modes `(xL i, yL i, yR i, zR i, xO i, zO i, rM i)`. -/
theorem exists_mmBatchCore {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {q d : Nat} (B : BilinearDecomp R (matMulTensor R q q q) d) (v0 : Nat) :
    ∀ (m : Nat) (xL yL yR zR xO zO rM : Fin m → M),
      (∀ i, J.len (xL i) = q ∧ J.len (yL i) = q ∧ J.len (yR i) = q ∧ J.len (zR i) = q ∧
        J.len (xO i) = q ∧ J.len (zO i) = q ∧ J.len (rM i) = d) →
      (∀ i j, rM i ≠ xL j ∧ rM i ≠ yL j ∧ rM i ≠ yR j ∧ rM i ≠ zR j ∧ rM i ≠ xO j ∧ rM i ≠ zO j) →
      (∀ i j, i ≠ j → rM i ≠ rM j) →
      ∃ (core : HyperTensorNet R J)
        (hB : core.boundary = Finset.univ.biUnion
          (fun i : Fin m => ({xL i, yL i, yR i, zR i, xO i, zO i} : Finset M))),
        core.verts = Finset.Ico v0 (v0 + 3 * m) ∧
        core.modes = core.boundary ∪ Finset.univ.image rM ∧
        (∀ i : Fin m,
          core.inc (v0 + 3 * i.1) = {xL i, yL i, rM i} ∧
          core.inc (v0 + 3 * i.1 + 1) = {yR i, zR i, rM i} ∧
          core.inc (v0 + 3 * i.1 + 2) = {xO i, zO i, rM i}) ∧
        core.IsLoopless ∧
        (∀ p : ModePos J core.boundary,
          core.evalTensor p =
            if ∀ i : Fin m,
              (p ⟨xL i, hB.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 =
              (p ⟨xO i, hB.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 ∧
              (p ⟨yL i, hB.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 =
              (p ⟨yR i, hB.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 ∧
              (p ⟨zR i, hB.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 =
              (p ⟨zO i, hB.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1
            then 1 else 0)
  | 0, _, _, _, _, _, _, _, _, _, _ => by
      refine ⟨emptyCore J, by simp [emptyCore], by simp [emptyCore], by simp [emptyCore],
        fun i => Fin.elim0 i, emptyCore_isLoopless J, fun p => ?_⟩
      exact (emptyCore_evalTensor J p).trans (by simp)
  | m + 1, xL, yL, yR, zR, xO, zO, rM, hLen, hRDisj, hRInj => by
      let c : Fin m → Fin (m + 1) := Fin.castSucc
      obtain ⟨D₁, hB1, hV1, hM1, hInc1, hL1, hEval1⟩ :=
        exists_mmBatchCore B v0 m (xL ∘ c) (yL ∘ c) (yR ∘ c) (zR ∘ c) (xO ∘ c) (zO ∘ c) (rM ∘ c)
          (fun i => hLen (c i)) (fun i j => hRDisj (c i) (c j))
          (fun i j hne => hRInj (c i) (c j) (fun h => hne (Fin.castSucc_inj.mp h)))
      let last : Fin (m + 1) := Fin.last m
      have hRDLast : rM last ∉ ({xL last, yL last, yR last, zR last, xO last, zO last} : Finset M) := by
        have h := hRDisj last last
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      let D₂ := mmGadgetNet B (v0 + 3 * m) (v0 + 3 * m + 1) (v0 + 3 * m + 2)
        (by omega) (by omega) (by omega)
        (xL last) (yL last) (yR last) (zR last) (xO last) (zO last) (rM last)
        (hLen last) hRDLast
      have hDisjV : Disjoint D₁.verts D₂.verts := by
        refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
        rw [hV1, Finset.mem_Ico] at hu1
        change u ∈ ({v0 + 3 * m, v0 + 3 * m + 1, v0 + 3 * m + 2} : Finset Nat) at hu2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
        omega
      let D := disjointUnionCore D₁ D₂ hDisjV (D₁.boundary ∪ D₂.boundary) (Finset.Subset.refl _)
      have hV : D.verts = Finset.Ico v0 (v0 + 3 * (m + 1)) := by
        change D₁.verts ∪ D₂.verts = _
        rw [hV1]
        ext u
        change u ∈ Finset.Ico v0 (v0 + 3 * m) ∪ {v0 + 3 * m, v0 + 3 * m + 1, v0 + 3 * m + 2} ↔ _
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hB : D.boundary = Finset.univ.biUnion
          (fun i : Fin (m + 1) => ({xL i, yL i, yR i, zR i, xO i, zO i} : Finset M)) := by
        change D₁.boundary ∪ D₂.boundary = _
        rw [hB1]
        ext e
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, D₂, mmGadgetNet]
        constructor
        · rintro (⟨i, hi⟩ | hlast)
          · exact ⟨c i, hi⟩
          · exact ⟨last, hlast⟩
        · rintro ⟨i, hi⟩
          exact Fin.lastCases (fun h => Or.inr h) (fun j h => Or.inl ⟨j, h⟩) i hi
      have hM : D.modes = D.boundary ∪ Finset.univ.image rM := by
        change D₁.modes ∪ D₂.modes = (D₁.boundary ∪ D₂.boundary) ∪ Finset.univ.image rM
        rw [hM1]
        have hM2 : D₂.modes = D₂.boundary ∪ {rM last} := by
          ext e; change e ∈ ({xL last, yL last, yR last, zR last, xO last, zO last, rM last} : Finset M) ↔
            e ∈ ({xL last, yL last, yR last, zR last, xO last, zO last} : Finset M) ∪ {rM last}
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hM2]
        ext e
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton, Function.comp_apply]
        constructor
        · rintro ((hb1 | ⟨i, rfl⟩) | (hb2 | rfl))
          · exact Or.inl (Or.inl hb1)
          · exact Or.inr ⟨c i, rfl⟩
          · exact Or.inl (Or.inr hb2)
          · exact Or.inr ⟨last, rfl⟩
        · rintro ((hb1 | hb2) | ⟨i, rfl⟩)
          · exact Or.inl (Or.inl hb1)
          · exact Or.inr (Or.inl hb2)
          · refine Fin.lastCases (Or.inr (Or.inr rfl)) (fun j => Or.inl (Or.inr ⟨j, rfl⟩)) i
      have hInc : ∀ i : Fin (m + 1),
          D.inc (v0 + 3 * i.1) = {xL i, yL i, rM i} ∧
          D.inc (v0 + 3 * i.1 + 1) = {yR i, zR i, rM i} ∧
          D.inc (v0 + 3 * i.1 + 2) = {xO i, zO i, rM i} := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · dsimp only [D]; simp only [Fin.val_last]
          have hv0 : v0 + 3 * m ∈ D₂.verts := by simp [D₂, mmGadgetNet]
          have hv1 : v0 + 3 * m + 1 ∈ D₂.verts := by simp [D₂, mmGadgetNet]
          have hv2 : v0 + 3 * m + 2 ∈ D₂.verts := by simp [D₂, mmGadgetNet]
          rw [disjointUnionCore_inc_right D₁ D₂ hDisjV _ _ hv0,
            disjointUnionCore_inc_right D₁ D₂ hDisjV _ _ hv1,
            disjointUnionCore_inc_right D₁ D₂ hDisjV _ _ hv2]
          refine ⟨by simp [D₂, mmGadgetNet, last], by simp [D₂, mmGadgetNet, last],
            by simp [D₂, mmGadgetNet, last]⟩
        · dsimp only [D]; simp only [Fin.val_castSucc]
          have hv0 : v0 + 3 * j.1 ∈ D₁.verts := hV1 ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hv1 : v0 + 3 * j.1 + 1 ∈ D₁.verts := hV1 ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hv2 : v0 + 3 * j.1 + 2 ∈ D₁.verts := hV1 ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          rw [disjointUnionCore_inc_left D₁ D₂ hDisjV _ _ hv0,
            disjointUnionCore_inc_left D₁ D₂ hDisjV _ _ hv1,
            disjointUnionCore_inc_left D₁ D₂ hDisjV _ _ hv2]
          exact hInc1 j
      have hLoop : D.IsLoopless :=
        disjointUnionCore_isLoopless D₁ D₂ hDisjV _ _ hL1 (mmGadgetNet_isLoopless _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (by rw [Finset.sdiff_self]; exact Finset.empty_subset _)
      have hInt1Disj : Disjoint (D₁.modes \ D₁.boundary) D₂.modes := by
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        have he1 := Finset.mem_sdiff.mp h1
        rw [hM1] at he1
        have heR := (Finset.mem_union.mp he1.1).resolve_left he1.2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp heR
        change rM (c i) ∈ ({xL last, yL last, yR last, zR last, xO last, zO last, rM last} : Finset M) at h2
        have hd := hRDisj (c i) last
        have hne : rM (c i) ≠ rM last := hRInj (c i) last (Fin.castSucc_ne_last i)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        tauto
      have hInt2Disj : Disjoint (D₂.modes \ D₂.boundary) D₁.modes := by
        refine Finset.disjoint_left.mpr fun e h2 h1 => ?_
        have he2 := Finset.mem_sdiff.mp h2
        have hEq : e = rM last := by
          have ha := he2.1; have hb := he2.2
          change e ∈ ({xL last, yL last, yR last, zR last, xO last, zO last, rM last} : Finset M) at ha
          change e ∉ ({xL last, yL last, yR last, zR last, xO last, zO last} : Finset M) at hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hb (by simp))
          · exact False.elim (hb (by simp))
          · exact False.elim (hb (by simp))
          · exact False.elim (hb (by simp))
          · exact False.elim (hb (by simp))
          · exact False.elim (hb (by simp))
          · rfl
        subst hEq
        rw [hM1, hB1] at h1
        rcases Finset.mem_union.mp h1 with hb | hr
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
          have hd := hRDisj last (c i)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with h | h | h | h | h | h
          · exact hd.1 h
          · exact hd.2.1 h
          · exact hd.2.2.1 h
          · exact hd.2.2.2.1 h
          · exact hd.2.2.2.2.1 h
          · exact hd.2.2.2.2.2 h
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
          exact hRInj (c i) last (Fin.castSucc_ne_last i) hi
      refine ⟨D, hB, hV, hM, hInc, hLoop, fun p => ?_⟩
      refine (disjointUnionCore_evalTensor_full D₁ D₂ hDisjV hInt1Disj hInt2Disj p).trans ?_
      rw [hEval1]
      have hEval2 : D₂.evalTensor (resPos Finset.subset_union_right p) =
          if ((resPos Finset.subset_union_right p) ⟨xL last, by simp [D₂, mmGadgetNet]⟩).1 =
             ((resPos Finset.subset_union_right p) ⟨xO last, by simp [D₂, mmGadgetNet]⟩).1 ∧
             ((resPos Finset.subset_union_right p) ⟨yL last, by simp [D₂, mmGadgetNet]⟩).1 =
             ((resPos Finset.subset_union_right p) ⟨yR last, by simp [D₂, mmGadgetNet]⟩).1 ∧
             ((resPos Finset.subset_union_right p) ⟨zR last, by simp [D₂, mmGadgetNet]⟩).1 =
             ((resPos Finset.subset_union_right p) ⟨zO last, by simp [D₂, mmGadgetNet]⟩).1
          then 1 else 0 :=
        mmGadgetNet_evalTensor B (v0 + 3 * m) (v0 + 3 * m + 1) (v0 + 3 * m + 2)
          (by omega) (by omega) (by omega)
          (xL last) (yL last) (yR last) (zR last) (xO last) (zO last) (rM last)
          (hLen last) hRDLast (resPos Finset.subset_union_right p)
      rw [hEval2]
      have hRes1 : ∀ (e : M) (he1 : e ∈ D₁.boundary) (he : e ∈ D.boundary),
          (resPos Finset.subset_union_left p ⟨e, he1⟩).1 = (p ⟨e, he⟩).1 := fun _ _ _ => rfl
      have hRes2 : ∀ (e : M) (he2 : e ∈ D₂.boundary) (he : e ∈ D.boundary),
          (resPos Finset.subset_union_right p ⟨e, he2⟩).1 = (p ⟨e, he⟩).1 := fun _ _ _ => rfl
      split_ifs with h1 h2 hAll hAll h2' hAll hAll
      · exact mul_one 1
      · exfalso; apply hAll; intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact ⟨(hRes2 _ _ _).symm.trans (h2.1.trans (hRes2 _ _ _)),
            (hRes2 _ _ _).symm.trans (h2.2.1.trans (hRes2 _ _ _)),
            (hRes2 _ _ _).symm.trans (h2.2.2.trans (hRes2 _ _ _))⟩
        · have hj := h1 j
          exact ⟨(hRes1 _ _ _).symm.trans (hj.1.trans (hRes1 _ _ _)),
            (hRes1 _ _ _).symm.trans (hj.2.1.trans (hRes1 _ _ _)),
            (hRes1 _ _ _).symm.trans (hj.2.2.trans (hRes1 _ _ _))⟩
      · exfalso; apply h2
        have hl := hAll last
        exact ⟨(hRes2 _ _ _).trans (hl.1.trans (hRes2 _ _ _).symm),
          (hRes2 _ _ _).trans (hl.2.1.trans (hRes2 _ _ _).symm),
          (hRes2 _ _ _).trans (hl.2.2.trans (hRes2 _ _ _).symm)⟩
      · exact mul_zero 1
      · exfalso; apply h1; intro j
        have hj := hAll (c j)
        exact ⟨(hRes1 _ _ _).trans (hj.1.trans (hRes1 _ _ _).symm),
          (hRes1 _ _ _).trans (hj.2.1.trans (hRes1 _ _ _).symm),
          (hRes1 _ _ _).trans (hj.2.2.trans (hRes1 _ _ _).symm)⟩
      · exact zero_mul _
      · exfalso; apply h1; intro j
        have hj := hAll (c j)
        exact ⟨(hRes1 _ _ _).trans (hj.1.trans (hRes1 _ _ _).symm),
          (hRes1 _ _ _).trans (hj.2.1.trans (hRes1 _ _ _).symm),
          (hRes1 _ _ _).trans (hj.2.2.trans (hRes1 _ _ _).symm)⟩
      · exact zero_mul _

/-- Volume upper bound for any mode set covered by a `q`-mode set `Q` and a `d`-mode set `D_set`:
`|J(S)| ≤ d ^ |D_set| * q ^ |Q|`. -/
theorem modeVol_le_of_q_d_partition {M : Type} [DecidableEq M] {J : ModeTyping M}
    (q d : Nat) (S Q D_set : Finset M) (hSub : S ⊆ Q ∪ D_set)
    (hQ : ∀ m ∈ Q, J.len m = q) (hD : ∀ m ∈ D_set, J.len m = d) :
    J.modeVol S ≤ d ^ D_set.card * q ^ Q.card := by
  have h1 : J.modeVol S ≤ J.modeVol (Q ∪ D_set) := J.modeVol_mono hSub
  have h2 : J.modeVol (Q ∪ D_set) ≤ J.modeVol Q * J.modeVol D_set := by
    have hEq : Q ∪ D_set = Q ∪ (D_set \ Q) := (Finset.union_sdiff_self_eq_union).symm
    have hSplit : J.modeVol (Q ∪ (D_set \ Q)) = J.modeVol Q * J.modeVol (D_set \ Q) := by
      dsimp only [ModeTyping.modeVol]; exact Finset.prod_union Finset.disjoint_sdiff
    rw [hEq, hSplit]
    exact Nat.mul_le_mul_left _ (J.modeVol_mono Finset.sdiff_subset)
  have hVQ : J.modeVol Q = q ^ Q.card := by
    dsimp only [ModeTyping.modeVol]
    rw [Finset.prod_congr rfl fun m hm => hQ m hm, Finset.prod_const]
  have hVD : J.modeVol D_set = d ^ D_set.card := by
    dsimp only [ModeTyping.modeVol]
    rw [Finset.prod_congr rfl fun m hm => hD m hm, Finset.prod_const]
  rw [hVQ, hVD, Nat.mul_comm] at h2
  exact le_trans h1 h2

/-- Leaf case of the inductive branch-decomposition subnetwork construction for `homCountMap`:
builds `homLeafCore` and its left-comb execution tree `foldLeftBTree (Sum.inr e) ...` with
`amortizedCost ≤ max M_leaf 1` and `treeCost ≤ d * max M_leaf 1`. -/
theorem homSubNet_leaf {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d) (e : Fin P.numE) (v0 m0 : Nat) (cutMode : Fin P.numV → Nat)
    (hCutEven : ∀ v ∈ (cutBoundary P [e]).toFinset, cutMode v % 2 = 0)
    (_hCutLt : ∀ v ∈ (cutBoundary P [e]).toFinset, cutMode v < m0) :
    let hq1 : 1 ≤ q := by omega
    let hd1 : 1 ≤ d := by nlinarith
    let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
    let M_leaf := Finset.univ.sup (fun e' : Fin P.numE => q ^ (P.incVerts e').length)
    let C_e := (cutBoundary P [e]).toFinset
    ∃ (core : HyperTensorNet R J_ext)
      (hB : core.boundary = embedModes (homEdgeSocket P e) ∪ C_e.image (fun v => Sum.inr (cutMode v)))
      (v1 m1 : Nat) (T_core : BTree (Nat ⊕ Fin P.numE)),
      v0 ≤ v1 ∧ m0 ≤ m1 ∧
      core.verts ⊆ Finset.Ico v0 v1 ∧
      (∀ n : Nat, Sum.inr n ∈ core.modes → (∃ v ∈ C_e, cutMode v = n) ∨ n ∈ Finset.Ico m0 m1) ∧
      (∀ p : Fin P.numE × Fin P.numV, Sum.inl p ∈ core.modes → p.1 = e ∧ P.inc e p.2 = true) ∧
      core.IsLoopless ∧
      (∀ i : ModePos J_ext core.boundary,
        core.evalTensor i =
          if ∀ (v : Fin P.numV) (hvc : v ∈ C_e),
            (i ⟨Sum.inl (e, v), hB.symm ▸ Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, by
                obtain ⟨⟨e', he', hi'⟩, _⟩ := (mem_cutBoundary_iff P [e] v).mp (List.mem_toFinset.mp hvc)
                rw [List.mem_singleton.mp he'] at hi'; exact hi'⟩, rfl⟩)⟩).1 =
            (i ⟨Sum.inr (cutMode v), hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc)⟩).1
          then 1 else 0) ∧
      T_core.leaves.Nodup ∧
      T_core.leaves.toFinset = core.verts.image Sum.inl ∪ {Sum.inr e} ∧
      (∀ (D : HyperTensorNet R J_ext) (sockId : Fin P.numE → Nat) (sockSet : Finset Nat),
        (sockId e ∈ D.verts ∧ D.inc (sockId e) = embedModes (homEdgeSocket P e)) →
        (∀ u ∈ core.verts, u ∈ D.verts ∧ D.inc u = core.inc u) →
        (∀ u ∈ core.verts, sockId e ≠ u) →
        (∀ u ∈ core.verts, u ∉ sockSet) →
        sockId e ∈ sockSet →
        (∀ v ∈ C_e, Sum.inr (cutMode v) ∈ D.boundary ∨
          ∃ z ∈ D.verts \ (core.verts ∪ {sockId e}), Sum.inr (cutMode v) ∈ D.inc z) →
        (∀ m ∈ core.modes,
          m ∉ C_e.image (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) →
          m ∉ D.boundary ∧ ∀ z ∈ D.verts \ (core.verts ∪ {sockId e}), m ∉ D.inc z) →
        let T := btreeMap (Sum.elim id sockId) T_core
        D.subBoundary (leafSet T) = C_e.image (fun v => Sum.inr (cutMode v)) ∧
        D.amortizedCost sockSet T ≤ max M_leaf 1 ∧
        D.treeCost T ≤ d * max M_leaf 1) := by
  intro hq1 hd1 J_ext M_leaf C_e
  have hCeSub : ∀ v ∈ C_e, P.inc e v = true := fun v hvc => by
    obtain ⟨⟨e', he', hi'⟩, _⟩ := (mem_cutBoundary_iff P [e] v).mp (List.mem_toFinset.mp hvc)
    rw [List.mem_singleton.mp he'] at hi'; exact hi'
  let core := homLeafCore (R := R) P hq1 hd1 e C_e hCeSub cutMode v0
  let vsList : List (Nat ⊕ Fin P.numE) := (P.incVerts e).map fun v => Sum.inl (v0 + v.1)
  let T_core : BTree (Nat ⊕ Fin P.numE) := foldLeftBTree (Sum.inr e) vsList
  have hB : core.boundary = embedModes (homEdgeSocket P e) ∪ C_e.image (fun v => Sum.inr (cutMode v)) := rfl
  refine ⟨core, hB, v0 + P.numV, m0, T_core, Nat.le_add_right _ _, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left v.2 _⟩
  · intro n hn
    change Sum.inr n ∈ embedModes (homEdgeSocket P e) ∪ C_e.image (fun v => Sum.inr (cutMode v)) at hn
    rcases Finset.mem_union.mp hn with h1 | h2
    · obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h1; cases hEq
    · obtain ⟨v, hvc, hEq⟩ := Finset.mem_image.mp h2
      exact Or.inl ⟨v, hvc, Sum.inr.inj hEq⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨p', hp', hEq⟩ := Finset.mem_map.mp h1
      have hpe : p' = p := Sum.inl.inj hEq
      subst hpe
      exact (mem_homEdgeSocket P e p').mp hp'
    · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2; cases hEq
  · intro _ ⟨hM, hNB, _⟩; exact hNB hM
  · intro i; exact homLeafCore_evalTensor P hq1 hd1 e C_e hCeSub cutMode v0 i
  · rw [foldLeftBTree_leaves]
    refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
    · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h; cases hEq
    · exact (canonSubset_nodup _ _).map (fun _ _ h => Fin.ext (by
        have := Sum.inl.inj h; omega))
  · ext x
    dsimp only [T_core]
    rw [foldLeftBTree_leaves]
    simp only [List.toFinset_cons, List.toFinset_map, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Finset.mem_singleton, core, homLeafCore, vsList]
    constructor
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl ⟨v0 + v.1, ⟨v, hv, rfl⟩, rfl⟩
    · rintro (⟨u, ⟨v, hv, rfl⟩, rfl⟩ | rfl)
      · exact Or.inr ⟨v, hv, rfl⟩
      · exact Or.inl rfl
  · intro D sockId sockSet hSock hCore hDisjS hCoreNS hSockS hBndAlive hIntClosed T
    let vsNat : List Nat := (P.incVerts e).map fun v => v0 + v.1
    have hTEq : T = foldLeftBTree.foldLeftBTreeAux (.leaf (sockId e)) vsNat := by
      have hMapAux : ∀ (acc : BTree (Nat ⊕ Fin P.numE)) (xs : List (Nat ⊕ Fin P.numE)),
          btreeMap (Sum.elim id sockId) (foldLeftBTree.foldLeftBTreeAux acc xs) =
            foldLeftBTree.foldLeftBTreeAux (btreeMap (Sum.elim id sockId) acc)
              (xs.map (Sum.elim id sockId)) := by
        intro acc xs; induction xs generalizing acc with
        | nil => rfl
        | cons a as ih => simp only [foldLeftBTree.foldLeftBTreeAux, List.map_cons, ih]; rfl
      have hMapList : vsList.map (Sum.elim id sockId) = vsNat := by
        simp [vsList, vsNat, List.map_map, Function.comp_def]
      cases hL : P.incVerts e with
      | nil => simp [T, T_core, vsList, vsNat, hL, foldLeftBTree, foldLeftBTree.foldLeftBTreeAux, btreeMap]
      | cons v vs =>
          dsimp only [T, T_core, foldLeftBTree]
          have h1 : vsList = Sum.inl (v0 + v.1) :: vs.map (fun w => Sum.inl (v0 + w.1)) := by
            simp [vsList, hL]
          rw [h1, hMapAux]
          have h2 : (Sum.inl (v0 + v.1) :: vs.map (fun w => Sum.inl (v0 + w.1))).map (Sum.elim id sockId) =
              vsNat := by rw [← h1, hMapList]
          rw [h2]; rfl
    have hIncCoreV : ∀ v : Fin P.numV, P.inc e v = true →
        D.inc (v0 + v.1) = if v ∈ C_e then {Sum.inl (e, v), Sum.inr (cutMode v)} else {Sum.inl (e, v)} := by
      intro v hIncV
      have hvMem : v0 + v.1 ∈ core.verts := Finset.mem_image_of_mem _
        (List.mem_toFinset.mpr (by simpa [FiniteHypergraph.incVerts, mem_canonSubset] using hIncV))
      rw [(hCore _ hvMem).2]
      dsimp only [core, homLeafCore]
      have hSub : v0 ≤ v0 + v.1 ∧ v0 + v.1 - v0 < P.numV := ⟨Nat.le_add_right _ _, by simp⟩
      have hFin : (⟨v0 + v.1 - v0, hSub.2⟩ : Fin P.numV) = v := Fin.ext (by simp)
      simp only [hSub.1, hSub.2, and_self, ↓reduceDIte, hFin, hIncV, ↓reduceIte]
    have hLeafSubBnd : ∀ k (hk : k ≤ (P.incVerts e).length),
        let Wk := ({sockId e} : Finset Nat) ∪ (vsNat.take k).toFinset
        let Sk := (((P.incVerts e).take k).toFinset.filter (· ∈ C_e)).image (fun v => Sum.inr (cutMode v)) ∪
          ((P.incVerts e).drop k).toFinset.image (fun v => Sum.inl (e, v))
        D.subBoundary Wk ⊆ Sk ∧
        J_ext.modeVol Sk ≤ q ^ (P.incVerts e).length := by
      intro k hk Wk Sk
      have hTakeSub : ∀ v ∈ (P.incVerts e).take k, P.inc e v = true := fun v hv => by
        have := List.mem_of_mem_take hv
        simpa [FiniteHypergraph.incVerts, mem_canonSubset] using this
      have hSub : D.subBoundary Wk ⊆ Sk := by
        intro m hm
        obtain ⟨hSubM, hOut⟩ := (D.mem_subBoundary Wk m).mp hm
        obtain ⟨_, u, hu, hmu⟩ := (D.mem_subModes Wk m).mp hSubM
        have huW : u ∈ Wk := (Finset.mem_inter.mp hu).1
        rcases Finset.mem_union.mp huW with huS | huT
        · rw [Finset.mem_singleton.mp huS, hSock.2] at hmu
          obtain ⟨⟨e', v⟩, hp, rfl⟩ := Finset.mem_map.mp hmu
          obtain ⟨he', hIncV⟩ := (mem_homEdgeSocket P e (e', v)).mp hp
          dsimp only at he'; rw [he'] at hIncV hOut ⊢
          have hvIn : v ∈ P.incVerts e := by simpa [FiniteHypergraph.incVerts, mem_canonSubset] using hIncV
          by_cases hvDrop : v ∈ (P.incVerts e).drop k
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hvDrop))
          · exfalso
            have hvTake : v ∈ (P.incVerts e).take k := by
              have hApp := List.take_append_drop k (P.incVerts e)
              rw [← hApp] at hvIn
              exact (List.mem_append.mp hvIn).resolve_right hvDrop
            have hInCoreM : (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ core.modes :=
              Finset.mem_union_left _
                (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hIncV⟩, rfl⟩)
            have hNotCut : (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉
                C_e.image (fun w => (Sum.inr (cutMode w) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
              intro h; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
            have hCl := hIntClosed _ hInCoreM hNotCut
            rcases hOut with hDB | ⟨z, hzDiff, hmz⟩
            · exact hCl.1 hDB
            · have hzV : z ∈ D.verts := (Finset.mem_sdiff.mp hzDiff).1
              have hzNW : z ∉ Wk := (Finset.mem_sdiff.mp hzDiff).2
              by_cases hzCS : z ∈ core.verts ∪ {sockId e}
              · rcases Finset.mem_union.mp hzCS with hzC | hzS
                · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzC
                  have hIncW : P.inc e w = true := by
                    simpa [FiniteHypergraph.incVerts, mem_canonSubset] using List.mem_toFinset.mp hw
                  rw [hIncCoreV w hIncW] at hmz
                  have hwv : w = v := by
                    by_cases hwc : w ∈ C_e <;> simp [hwc] at hmz
                    · exact hmz.symm
                    · exact hmz.symm
                  subst hwv
                  apply hzNW
                  refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
                  rw [show vsNat.take k = ((P.incVerts e).take k).map (fun v => v0 + v.1) by simp [vsNat]]
                  exact List.mem_map_of_mem hvTake
                · exact hzNW (Finset.mem_union_left _ hzS)
              · exact hCl.2 z (Finset.mem_sdiff.mpr ⟨hzV, hzCS⟩) hmz
        · have huList := List.mem_toFinset.mp huT
          rw [show vsNat.take k = ((P.incVerts e).take k).map (fun v => v0 + v.1) by simp [vsNat]] at huList
          obtain ⟨v, hvTake, rfl⟩ := List.mem_map.mp huList
          have hIncV : P.inc e v = true := hTakeSub v hvTake
          rw [hIncCoreV v hIncV] at hmu
          by_cases hvc : v ∈ C_e
          · simp only [hvc, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmu
            rcases hmu with rfl | rfl
            · exfalso
              have hInCoreM : (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ core.modes :=
                Finset.mem_union_left _
                  (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hIncV⟩, rfl⟩)
              have hNotCut : (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉
                  C_e.image (fun w => (Sum.inr (cutMode w) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
                intro h; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
              have hCl := hIntClosed _ hInCoreM hNotCut
              rcases hOut with hDB | ⟨z, hzDiff, hmz⟩
              · exact hCl.1 hDB
              · have hzV : z ∈ D.verts := (Finset.mem_sdiff.mp hzDiff).1
                have hzNW : z ∉ Wk := (Finset.mem_sdiff.mp hzDiff).2
                by_cases hzCS : z ∈ core.verts ∪ {sockId e}
                · rcases Finset.mem_union.mp hzCS with hzC | hzS
                  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzC
                    have hIncW : P.inc e w = true := by
                      simpa [FiniteHypergraph.incVerts, mem_canonSubset] using List.mem_toFinset.mp hw
                    rw [hIncCoreV w hIncW] at hmz
                    have hwv : w = v := by by_cases hwc : w ∈ C_e <;> simp [hwc] at hmz <;> exact hmz.symm
                    subst hwv
                    exact hzNW (Finset.mem_union_right _ huT)
                  · exact hzNW (Finset.mem_union_left _ hzS)
                · exact hCl.2 z (Finset.mem_sdiff.mpr ⟨hzV, hzCS⟩) hmz
            · exact Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvTake, hvc⟩))
          · simp only [hvc, ↓reduceIte, Finset.mem_singleton] at hmu
            subst hmu
            exfalso
            have hInCoreM : (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ core.modes :=
              Finset.mem_union_left _
                (Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hIncV⟩, rfl⟩)
            have hNotCut : (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉
                C_e.image (fun w => (Sum.inr (cutMode w) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
              intro h; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
            have hCl := hIntClosed _ hInCoreM hNotCut
            rcases hOut with hDB | ⟨z, hzDiff, hmz⟩
            · exact hCl.1 hDB
            · have hzV : z ∈ D.verts := (Finset.mem_sdiff.mp hzDiff).1
              have hzNW : z ∉ Wk := (Finset.mem_sdiff.mp hzDiff).2
              by_cases hzCS : z ∈ core.verts ∪ {sockId e}
              · rcases Finset.mem_union.mp hzCS with hzC | hzS
                · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzC
                  have hIncW : P.inc e w = true := by
                    simpa [FiniteHypergraph.incVerts, mem_canonSubset] using List.mem_toFinset.mp hw
                  rw [hIncCoreV w hIncW] at hmz
                  have hwv : w = v := by by_cases hwc : w ∈ C_e <;> simp [hwc] at hmz <;> exact hmz.symm
                  subst hwv
                  exact hzNW (Finset.mem_union_right _ huT)
                · exact hzNW (Finset.mem_union_left _ hzS)
              · exact hCl.2 z (Finset.mem_sdiff.mpr ⟨hzV, hzCS⟩) hmz
      have hVol : J_ext.modeVol Sk ≤ q ^ (P.incVerts e).length := by
        have hLenSk : ∀ m ∈ Sk, J_ext.len m = q := by
          intro m hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
            have hvc : v ∈ C_e := (Finset.mem_filter.mp hv).2
            change homAuxLen q d (cutMode v) = q
            simp [homAuxLen, hCutEven v hvc]
          · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2; rfl
        have hCard : Sk.card ≤ (P.incVerts e).length := by
          have hC1 : ((((P.incVerts e).take k).toFinset.filter (· ∈ C_e)).image
              (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
              ((P.incVerts e).take k).length :=
            le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) (List.toFinset_card_le _))
          have hC2 : (((P.incVerts e).drop k).toFinset.image
              (fun v => (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
              ((P.incVerts e).drop k).length :=
            le_trans Finset.card_image_le (List.toFinset_card_le _)
          calc Sk.card
              ≤ _ := Finset.card_union_le _ _
            _ ≤ ((P.incVerts e).take k).length + ((P.incVerts e).drop k).length := Nat.add_le_add hC1 hC2
            _ = (P.incVerts e).length := by rw [← List.length_append, List.take_append_drop]
        dsimp only [ModeTyping.modeVol]
        rw [Finset.prod_congr rfl hLenSk, Finset.prod_const]
        exact Nat.pow_le_pow_right hq1 hCard
      exact ⟨hSub, hVol⟩
    have hLeafEq : leafSet T = core.verts ∪ {sockId e} := by
      rw [hTEq]
      ext u
      simp only [leafSet, foldLeftBTreeAux_leaves, BTree.leaves, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
        Finset.notMem_empty, or_false, Finset.mem_singleton, vsNat, List.toFinset_map, core, homLeafCore]
      tauto
    have hFullBnd : D.subBoundary (leafSet T) = C_e.image (fun v => Sum.inr (cutMode v)) := by
      apply Finset.Subset.antisymm
      · have hEnd := (hLeafSubBnd (P.incVerts e).length le_rfl).1
        have hWEq : ({sockId e} : Finset Nat) ∪ (vsNat.take (P.incVerts e).length).toFinset = leafSet T := by
          rw [hLeafEq, List.take_of_length_le (by simp [vsNat])]
          ext u; simp [vsNat, core, homLeafCore, or_comm]
        rw [hWEq] at hEnd
        refine Finset.Subset.trans hEnd ?_
        rw [List.drop_length, List.toFinset_nil, Finset.image_empty, Finset.union_empty]
        intro m hm
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv).2
      · intro m hm
        obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp hm
        have hIncV : P.inc e v = true := hCeSub v hvc
        have hvMem : v0 + v.1 ∈ core.verts := Finset.mem_image_of_mem _
          (List.mem_toFinset.mpr (by simpa [FiniteHypergraph.incVerts, mem_canonSubset] using hIncV))
        have hInV : Sum.inr (cutMode v) ∈ D.inc (v0 + v.1) := by
          rw [hIncCoreV v hIncV]; simp [hvc]
        refine (D.mem_subBoundary _ _).mpr ⟨(D.mem_subModes _ _).mpr ⟨D.inc_sub _ (hCore _ hvMem).1 hInV,
          v0 + v.1, Finset.mem_inter.mpr ⟨hLeafEq ▸ Finset.mem_union_left _ hvMem, (hCore _ hvMem).1⟩, hInV⟩, ?_⟩
        rw [hLeafEq]
        exact hBndAlive v hvc
    have hLeLeaf : q ^ (P.incVerts e).length ≤ max M_leaf 1 :=
      le_trans (Finset.le_sup (f := fun e' : Fin P.numE => q ^ (P.incVerts e').length) (Finset.mem_univ e))
        (le_max_left _ _)
    have hFold := foldLeftBTreeAux_cost_le D sockSet (max M_leaf 1) (d * max M_leaf 1)
      vsNat (.leaf (sockId e))
      ⟨sockId e, Finset.mem_inter.mpr ⟨by simp [leafSet, BTree.leaves], hSockS⟩⟩
      (fun u hu => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact hCoreNS _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)))
      (fun k hk => by
        have hk' : k < (P.incVerts e).length := by simpa [vsNat] using hk
        have hB1 := hLeafSubBnd k (Nat.le_of_lt hk')
        have hB2 := hLeafSubBnd (k + 1) hk'
        have hLeaf0 : leafSet (.leaf (sockId e)) = {sockId e} := by simp [leafSet, BTree.leaves]
        rw [hLeaf0]
        refine ⟨le_trans (J_ext.modeVol_mono hB1.1) (le_trans hB1.2 hLeLeaf),
          le_trans (J_ext.modeVol_mono hB2.1) (le_trans hB2.2 hLeLeaf), ?_⟩
        let incL := P.incVerts e
        have hkL : k < incL.length := hk'
        let vk : Fin P.numV := incL[k]'hkL
        have hvkMem : vk ∈ P.incVerts e := List.getElem_mem hkL
        have hvkInc : P.inc e vk = true := by
          simpa [FiniteHypergraph.incVerts, mem_canonSubset] using hvkMem
        have hGet : vsNat[k] = v0 + vk.1 := by simp [vsNat, vk, incL]
        have hSing : D.subBoundary {vsNat[k]} ⊆ D.inc (v0 + vk.1) := by
          rw [hGet]
          intro m hm
          obtain ⟨_, u, hu, hmu⟩ := (D.mem_subModes _ _).mp (D.subBoundary_sub_subModes _ hm)
          rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1] at hmu
          exact hmu
        have hvkDrop : vk ∈ (P.incVerts e).drop k := by
          rw [List.mem_iff_getElem]
          refine ⟨0, by simp [hk'], by simp [vk, incL]⟩
        let Sk := (((P.incVerts e).take k).toFinset.filter (· ∈ C_e)).image (fun v => Sum.inr (cutMode v)) ∪
          ((P.incVerts e).drop k).toFinset.image (fun v => Sum.inl (e, v))
        by_cases hvkC : vk ∈ C_e
        · have hUnionSub : D.subBoundary ({sockId e} ∪ (vsNat.take k).toFinset) ∪ D.subBoundary {vsNat[k]} ⊆
              insert (Sum.inr (cutMode vk)) Sk := by
            intro m hm
            rcases Finset.mem_union.mp hm with hm1 | hm2
            · exact Finset.mem_insert_of_mem (hB1.1 hm1)
            · have hmi := hSing hm2
              rw [hIncCoreV vk hvkInc] at hmi
              simp only [hvkC, ↓reduceIte] at hmi
              rcases Finset.mem_insert.mp hmi with rfl | hmi'
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hvkDrop)))
              · rw [Finset.mem_singleton.mp hmi']; exact Finset.mem_insert_self _ _
          have hStepVol : J_ext.modeVol (insert (Sum.inr (cutMode vk)) Sk) ≤ q * J_ext.modeVol Sk := by
            by_cases hIn : Sum.inr (cutMode vk) ∈ Sk
            · rw [Finset.insert_eq_of_mem hIn]; exact Nat.le_mul_of_pos_left _ hq1
            · have hIns : J_ext.modeVol (insert (Sum.inr (cutMode vk)) Sk) =
                  J_ext.len (Sum.inr (cutMode vk)) * J_ext.modeVol Sk := by
                dsimp only [ModeTyping.modeVol]; exact Finset.prod_insert hIn
              rw [hIns]
              have hLenVk : J_ext.len (Sum.inr (cutMode vk)) = q := by
                change homAuxLen q d (cutMode vk) = q; simp [homAuxLen, hCutEven vk hvkC]
              rw [hLenVk]
          exact le_trans (J_ext.modeVol_mono hUnionSub)
            (le_trans hStepVol (Nat.mul_le_mul (by nlinarith) (le_trans hB1.2 hLeLeaf)))
        · have hUnionSub : D.subBoundary ({sockId e} ∪ (vsNat.take k).toFinset) ∪ D.subBoundary {vsNat[k]} ⊆ Sk := by
            intro m hm
            rcases Finset.mem_union.mp hm with hm1 | hm2
            · exact hB1.1 hm1
            · have hmi := hSing hm2
              rw [hIncCoreV vk hvkInc] at hmi
              simp only [hvkC, ↓reduceIte] at hmi
              rw [Finset.mem_singleton.mp hmi]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hvkDrop))
          exact le_trans (J_ext.modeVol_mono hUnionSub)
            (le_trans (le_trans hB1.2 hLeLeaf) (Nat.le_mul_of_pos_left _ hd1)))
    refine ⟨hFullBnd, ?_, ?_⟩
    · rw [hTEq]
      exact le_trans hFold.1 (max_le (le_max_right _ _) le_rfl)
    · rw [hTEq]
      exact le_trans hFold.2 (max_le (Nat.zero_le _) le_rfl)

end PNP.AKK19ComposableTensorNetworkCore
