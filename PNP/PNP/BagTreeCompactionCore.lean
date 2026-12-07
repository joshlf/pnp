/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreewidthPermanentAndPlanarMatchCore

/-!
# Binary Bag-Tree Compaction (`dedupBagTree`, `pruneBagTree`, `toBinBagTree`)

This companion core module for `PNP.PlanarMatchingsAndABPDualityCore` implements the linear-size
binary bag-tree compaction used in Flarup–Koiran–Lyaudet (*WG '07*,
`doi:10.1007/978-3-540-77120-3_13`; *Theory Comput. Syst.* 2010,
`doi:10.1007/s00224-009-9241-3`):

- `dedupBagTree`: deduplicates every bag in an arbitrary `BagTree N` preserving `maxBagCard` and
  `LocalRI`.
- `pruneBagTree`: bottom-up splicing removing redundant subbags (`pruned_treeSize_le_succ`, bounding
  node count to `≤ N + 1`).
- `toBinBagTree`: binarizes any pruned `BagTree N` into a `BinBagTree N` of size `≤ 2 * N + 1`
  preserving vertex coverage, edge coverage, and `LocalRI`.

We credit `https://github.com/cslib-community/cslib-frontier` (`Horn/BoundedTreewidth.lean`),
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`,
`@859c009a`), `open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

namespace PNP.BagTreeCompactionCore

open PNP.DAGResolutionWidthSize
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.TreewidthPermanentAndPlanarMatchCore


/-- Compact binary bag tree where every node has 0, 1, or 2 children and distinct-element
bags of length `≤ k + 1`. -/
inductive BinBagTree (N : Nat) where
  | leaf (bag : List (Fin N))
  | unary (bag : List (Fin N)) (child : BinBagTree N)
  | binary (bag : List (Fin N)) (left right : BinBagTree N)
  deriving Repr

/-- Root bag of a `BinBagTree N`. -/
def BinBagTree.bag {N : Nat} : BinBagTree N → List (Fin N)
  | .leaf b => b
  | .unary b _ => b
  | .binary b _ _ => b

/-- Number of nodes in a `BinBagTree N`. -/
def BinBagTree.size {N : Nat} : BinBagTree N → Nat
  | .leaf _ => 1
  | .unary _ c => 1 + c.size
  | .binary _ l r => 1 + l.size + r.size

/-- Every `BinBagTree` has `size ≥ 1`. -/
theorem BinBagTree.one_le_size {N : Nat} : ∀ t : BinBagTree N, 1 ≤ t.size
  | .leaf _ => Nat.le_refl 1
  | .unary _ c => by dsimp [BinBagTree.size]; omega
  | .binary _ l r => by dsimp [BinBagTree.size]; omega

/-- Maximum bag length across all nodes of a `BinBagTree N`. -/
def BinBagTree.maxLen {N : Nat} : BinBagTree N → Nat
  | .leaf b => b.length
  | .unary b c => max b.length c.maxLen
  | .binary b l r => max b.length (max l.maxLen r.maxLen)

/-- Vertex occurrence predicate in a `BinBagTree N`. -/
def BinBagTree.hasVert {N : Nat} (v : Fin N) : BinBagTree N → Bool
  | .leaf b => memBool v b
  | .unary b c => memBool v b || c.hasVert v
  | .binary b l r => memBool v b || l.hasVert v || r.hasVert v

/-- Pair occurrence predicate: both `u` and `w` appear together in some bag of `t`. -/
def BinBagTree.coversPair {N : Nat} (u w : Fin N) : BinBagTree N → Bool
  | .leaf b => memBool u b && memBool w b
  | .unary b c => (memBool u b && memBool w b) || c.coversPair u w
  | .binary b l r => (memBool u b && memBool w b) || l.coversPair u w || r.coversPair u w

/-- Running-intersection property for `BinBagTree N`. -/
def BinBagTree.LocalRI {N : Nat} (v : Fin N) : BinBagTree N → Prop
  | .leaf _ => True
  | .unary b c =>
      c.LocalRI v ∧ (v ∈ b → c.hasVert v = true → v ∈ c.bag)
  | .binary b l r =>
      l.LocalRI v ∧ r.LocalRI v ∧
      (v ∈ b → l.hasVert v = true → v ∈ l.bag) ∧
      (v ∈ b → r.hasVert v = true → v ∈ r.bag) ∧
      (l.hasVert v = true → r.hasVert v = true → v ∈ b)

/-- List of all node paths (`List Bool`: `false` = left/unary, `true` = right) in `t`. -/
def BinBagTree.allPaths {N : Nat} : BinBagTree N → List (List Bool)
  | .leaf _ => [[]]
  | .unary _ c => [] :: (c.allPaths.map (false :: ·))
  | .binary _ l r => [] :: ((l.allPaths.map (false :: ·)) ++ (r.allPaths.map (true :: ·)))

/-- Extract the subtree of `t` at path `p`. -/
def BinBagTree.subtreeAt {N : Nat} : BinBagTree N → List Bool → Option (BinBagTree N)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .unary _ c, false :: ps => c.subtreeAt ps
  | .unary _ _, true :: _ => none
  | .binary _ l _, false :: ps => l.subtreeAt ps
  | .binary _ _ r, true :: ps => r.subtreeAt ps

/-- Membership in a `List (Fin N)` reflected by `memBool`. -/
theorem memBool_iff {N : Nat} {v : Fin N} {b : List (Fin N)} :
    memBool v b = true ↔ v ∈ b := by
  dsimp only [memBool]
  simp [List.any_eq_true]

/-- `dedupLits` acts as the identity on duplicate-free lists. -/
theorem dedupLits_of_nodup {α : Type} [DecidableEq α] :
    ∀ xs : List α, xs.Nodup → dedupLits xs = xs
  | [], _ => rfl
  | x :: xs, h => by
      rw [List.nodup_cons] at h
      dsimp only [dedupLits]
      split_ifs with hm
      · exfalso
        apply h.1
        dsimp only [memBool] at hm
        simpa [List.any_eq_true] using hm
      · exact congrArg (x :: ·) (dedupLits_of_nodup xs h.2)

private theorem subtreeAt_allPaths_isSome {N : Nat} :
    ∀ (t : BinBagTree N) (p : List Bool), p ∈ t.allPaths → (t.subtreeAt p).isSome = true
  | .leaf _, p, hp => by
      simp only [BinBagTree.allPaths, List.mem_singleton] at hp
      subst hp; rfl
  | .unary _ c, p, hp => by
      simp only [BinBagTree.allPaths, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · rfl
      · exact subtreeAt_allPaths_isSome c q hq
  | .binary _ l r, p, hp => by
      simp only [BinBagTree.allPaths, List.mem_cons, List.mem_append, List.mem_map] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · rfl
      · exact subtreeAt_allPaths_isSome l q hq
      · exact subtreeAt_allPaths_isSome r q hq

private theorem coversPair_iff_exists_path {N : Nat} (u w : Fin N) :
    ∀ t : BinBagTree N,
      t.coversPair u w = true ↔
        ∃ p ∈ t.allPaths, ∃ s, t.subtreeAt p = some s ∧ u ∈ s.bag ∧ w ∈ s.bag
  | .leaf b => by
      simp only [BinBagTree.coversPair, BinBagTree.allPaths, Bool.and_eq_true, memBool_iff,
        List.mem_singleton]
      constructor
      · intro h; exact ⟨[], rfl, .leaf b, rfl, h⟩
      · rintro ⟨_, rfl, s, hs, hu, hw⟩
        injection hs with hs'; subst hs'; exact ⟨hu, hw⟩
  | .unary b c => by
      simp only [BinBagTree.coversPair, BinBagTree.allPaths, Bool.or_eq_true, Bool.and_eq_true,
        memBool_iff, List.mem_cons, List.mem_map]
      constructor
      · rintro (⟨hu, hw⟩ | hc)
        · exact ⟨[], Or.inl rfl, .unary b c, rfl, hu, hw⟩
        · obtain ⟨q, hq, s, hs, hu, hw⟩ := (coversPair_iff_exists_path u w c).mp hc
          exact ⟨false :: q, Or.inr ⟨q, hq, rfl⟩, s, hs, hu, hw⟩
      · rintro ⟨p, hp, s, hs, hu, hw⟩
        rcases hp with rfl | ⟨q, hq, rfl⟩
        · injection hs with hs'; subst hs'; exact Or.inl ⟨hu, hw⟩
        · exact Or.inr ((coversPair_iff_exists_path u w c).mpr ⟨q, hq, s, hs, hu, hw⟩)
  | .binary b l r => by
      simp only [BinBagTree.coversPair, BinBagTree.allPaths, Bool.or_eq_true, Bool.and_eq_true,
        memBool_iff, List.mem_cons, List.mem_append, List.mem_map]
      constructor
      · rintro ((⟨hu, hw⟩ | hl) | hr)
        · exact ⟨[], Or.inl rfl, .binary b l r, rfl, hu, hw⟩
        · obtain ⟨q, hq, s, hs, hu, hw⟩ := (coversPair_iff_exists_path u w l).mp hl
          exact ⟨false :: q, Or.inr (Or.inl ⟨q, hq, rfl⟩), s, hs, hu, hw⟩
        · obtain ⟨q, hq, s, hs, hu, hw⟩ := (coversPair_iff_exists_path u w r).mp hr
          exact ⟨true :: q, Or.inr (Or.inr ⟨q, hq, rfl⟩), s, hs, hu, hw⟩
      · rintro ⟨p, hp, s, hs, hu, hw⟩
        rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · injection hs with hs'; subst hs'; exact Or.inl (Or.inl ⟨hu, hw⟩)
        · exact Or.inl (Or.inr ((coversPair_iff_exists_path u w l).mpr ⟨q, hq, s, hs, hu, hw⟩))
        · exact Or.inr ((coversPair_iff_exists_path u w r).mpr ⟨q, hq, s, hs, hu, hw⟩)

private theorem hasVert_iff_exists_path {N : Nat} (v : Fin N) :
    ∀ t : BinBagTree N,
      t.hasVert v = true ↔
        ∃ p ∈ t.allPaths, ∃ s, t.subtreeAt p = some s ∧ v ∈ s.bag
  | .leaf b => by
      simp only [BinBagTree.hasVert, BinBagTree.allPaths, memBool_iff, List.mem_singleton]
      constructor
      · intro hv; exact ⟨[], rfl, .leaf b, rfl, hv⟩
      · rintro ⟨_, rfl, s, hs, hv⟩; injection hs with hs'; subst hs'; exact hv
  | .unary b c => by
      simp only [BinBagTree.hasVert, BinBagTree.allPaths, Bool.or_eq_true, memBool_iff,
        List.mem_cons, List.mem_map]
      constructor
      · rintro (hv | hc)
        · exact ⟨[], Or.inl rfl, .unary b c, rfl, hv⟩
        · obtain ⟨q, hq, s, hs, hv⟩ := (hasVert_iff_exists_path v c).mp hc
          exact ⟨false :: q, Or.inr ⟨q, hq, rfl⟩, s, hs, hv⟩
      · rintro ⟨p, hp, s, hs, hv⟩
        rcases hp with rfl | ⟨q, hq, rfl⟩
        · injection hs with hs'; subst hs'; exact Or.inl hv
        · exact Or.inr ((hasVert_iff_exists_path v c).mpr ⟨q, hq, s, hs, hv⟩)
  | .binary b l r => by
      simp only [BinBagTree.hasVert, BinBagTree.allPaths, Bool.or_eq_true, memBool_iff,
        List.mem_cons, List.mem_append, List.mem_map]
      constructor
      · rintro ((hv | hl) | hr)
        · exact ⟨[], Or.inl rfl, .binary b l r, rfl, hv⟩
        · obtain ⟨q, hq, s, hs, hv⟩ := (hasVert_iff_exists_path v l).mp hl
          exact ⟨false :: q, Or.inr (Or.inl ⟨q, hq, rfl⟩), s, hs, hv⟩
        · obtain ⟨q, hq, s, hs, hv⟩ := (hasVert_iff_exists_path v r).mp hr
          exact ⟨true :: q, Or.inr (Or.inr ⟨q, hq, rfl⟩), s, hs, hv⟩
      · rintro ⟨p, hp, s, hs, hv⟩
        rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · injection hs with hs'; subst hs'; exact Or.inl (Or.inl hv)
        · exact Or.inl (Or.inr ((hasVert_iff_exists_path v l).mpr ⟨q, hq, s, hs, hv⟩))
        · exact Or.inr ((hasVert_iff_exists_path v r).mpr ⟨q, hq, s, hs, hv⟩)

mutual
  /-- Deduplicate all bags inside a `BagTree N` using `dedupLits`. -/
  def dedupBagTree {N : Nat} : BagTree N → BagTree N
    | .node bag children => .node (dedupLits bag) (dedupBagTreeList children)

  /-- Deduplicate a list of child `BagTree N`s. -/
  def dedupBagTreeList {N : Nat} : List (BagTree N) → List (BagTree N)
    | [] => []
    | c :: cs => dedupBagTree c :: dedupBagTreeList cs
end

private theorem dedupBagTreeList_eq {N : Nat} :
    ∀ cs : List (BagTree N), dedupBagTreeList cs = cs.map dedupBagTree
  | [] => rfl
  | c :: cs => by simp [dedupBagTreeList, dedupBagTreeList_eq cs]

/-- Prune any child `c` whose bag is a subset of its parent's bag by splicing `c.children` in
place of `c`, bounding total node count to `≤ N + 1`. -/
private def spliceSubBags {N : Nat} (pbag : List (Fin N)) : List (BagTree N) → List (BagTree N)
  | [] => []
  | c :: cs =>
      if c.bag.all (fun v => memBool v pbag) then c.children ++ spliceSubBags pbag cs
      else c :: spliceSubBags pbag cs

private theorem treeSize_spliceSubBags_le {N : Nat} (pbag : List (Fin N)) :
    ∀ cs : List (BagTree N),
      BagTree.treeSizeList (spliceSubBags pbag cs) ≤ BagTree.treeSizeList cs
  | [] => Nat.le_refl 0
  | c :: cs => by
      dsimp only [spliceSubBags]
      by_cases hsub : c.bag.all (fun v => memBool v pbag)
      · simp only [hsub, ↓reduceIte]
        have happ : ∀ xs ys : List (BagTree N),
            BagTree.treeSizeList (xs ++ ys) = BagTree.treeSizeList xs + BagTree.treeSizeList ys := by
          intro xs ys; induction xs with
          | nil => simp [BagTree.treeSizeList]
          | cons x xs ih => simp [BagTree.treeSizeList, ih, Nat.add_assoc]
        rw [happ]
        cases c with
        | node cb gcs =>
            have ih := treeSize_spliceSubBags_le pbag cs
            dsimp only [BagTree.children, BagTree.treeSizeList, BagTree.treeSize]
            omega
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte, BagTree.treeSizeList]
        have ih := treeSize_spliceSubBags_le pbag cs
        omega

private theorem has_subbag_splice_lt {N : Nat} (pbag : List (Fin N)) :
    ∀ cs : List (BagTree N),
      (∃ c ∈ cs, c.bag.all (fun v => memBool v pbag) = true) →
      BagTree.treeSizeList (spliceSubBags pbag cs) < BagTree.treeSizeList cs
  | [], ⟨_, h, _⟩ => nomatch h
  | c :: cs, hex => by
      dsimp only [spliceSubBags]
      by_cases hsub : c.bag.all (fun v => memBool v pbag)
      · simp only [hsub, ↓reduceIte]
        have happ : ∀ xs ys : List (BagTree N),
            BagTree.treeSizeList (xs ++ ys) = BagTree.treeSizeList xs + BagTree.treeSizeList ys := by
          intro xs ys; induction xs with
          | nil => simp [BagTree.treeSizeList]
          | cons x xs ih => simp [BagTree.treeSizeList, ih, Nat.add_assoc]
        rw [happ]
        cases c with
        | node cb gcs =>
            have hle := treeSize_spliceSubBags_le pbag cs
            dsimp only [BagTree.children, BagTree.treeSizeList, BagTree.treeSize]
            omega
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte, BagTree.treeSizeList]
        rcases hex with ⟨c', hc', hsub'⟩
        rcases List.mem_cons.mp hc' with rfl | hc'_cs
        · exact absurd hsub' hsub
        · have hlt := has_subbag_splice_lt pbag cs ⟨c', hc'_cs, hsub'⟩
          omega

private theorem dedupLits_idemp_card {N : Nat} (b : List (Fin N)) :
    bagCard (dedupLits b) = bagCard b := by
  dsimp only [bagCard]
  rw [dedupLits_of_nodup _ (nodup_dedupLits b)]

/-- Vertex occurrence is invariant under `dedupBagTree`. -/
theorem dedupBagTree_hasVert {N : Nat} (v : Fin N) :
    ∀ t : BagTree N, (dedupBagTree t).hasVert v = t.hasVert v
  | .node bag cs => by
      rw [BagTree.hasVert_node, dedupBagTree, BagTree.hasVert_node, dedupBagTreeList_eq]
      have hb : memBool v (dedupLits bag) = memBool v bag :=
        Bool.eq_iff_iff.mpr (by rw [memBool_iff, memBool_iff, mem_dedupLits])
      have hc : (cs.map dedupBagTree).any (BagTree.hasVert v) = cs.any (BagTree.hasVert v) := by
        rw [List.any_map]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Function.comp_def]
        exact ⟨fun ⟨c, hc, hv⟩ => ⟨c, hc, by rwa [← dedupBagTree_hasVert v c]⟩,
          fun ⟨c, hc, hv⟩ => ⟨c, hc, by rwa [dedupBagTree_hasVert v c]⟩⟩
      rw [hb, hc]

/-- All bags of `dedupBagTree t` are deduplicated original bags of `t`. -/
theorem dedupBagTree_allBags {N : Nat} :
    ∀ (t : BagTree N) (b : List (Fin N)),
      b ∈ (dedupBagTree t).allBags ↔ ∃ b₀ ∈ t.allBags, b = dedupLits b₀
  | .node bag cs, b => by
      rw [dedupBagTree, BagTree.allBags_node, BagTree.allBags_node, dedupBagTreeList_eq]
      simp only [List.mem_cons, List.mem_flatMap, List.mem_map]
      constructor
      · rintro (rfl | ⟨_, ⟨c, hc, rfl⟩, hbc⟩)
        · exact ⟨bag, Or.inl rfl, rfl⟩
        · obtain ⟨b₀, hb₀, rfl⟩ := (dedupBagTree_allBags c b).mp hbc
          exact ⟨b₀, Or.inr ⟨c, hc, hb₀⟩, rfl⟩
      · rintro ⟨b₀, rfl | ⟨c, hc, hbc⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨dedupBagTree c, ⟨c, hc, rfl⟩, (dedupBagTree_allBags c _).mpr ⟨b₀, hbc, rfl⟩⟩

/-- `dedupBagTree` produces duplicate-free bags preserving `maxBagCard` and `LocalRI`. -/
theorem dedupBagTree_props {N : Nat} :
    ∀ t : BagTree N,
      (∀ b ∈ (dedupBagTree t).allBags, b.Nodup) ∧
      (dedupBagTree t).maxBagCard = t.maxBagCard ∧
      (∀ v : Fin N, t.LocalRI v → (dedupBagTree t).LocalRI v)
  | .node bag cs => by
      have hih := fun (c : BagTree N) (_hc : c ∈ cs) => dedupBagTree_props c
      refine ⟨fun b hb => ?_, ?_, fun v hri => ?_⟩
      · obtain ⟨b₀, _, rfl⟩ := (dedupBagTree_allBags (.node bag cs) b).mp hb
        exact nodup_dedupLits b₀
      · refine Nat.le_antisymm
          (BagTree.maxBagCard_le_of_allBags _ _ fun b hb => by
            obtain ⟨b₀, hb₀, rfl⟩ := (dedupBagTree_allBags (.node bag cs) b).mp hb
            rw [dedupLits_idemp_card]
            exact BagTree.bagCard_le_maxBagCard _ hb₀)
          (BagTree.maxBagCard_le_of_allBags _ _ fun b₀ hb₀ => by
            rw [← dedupLits_idemp_card b₀]
            exact BagTree.bagCard_le_maxBagCard _
              ((dedupBagTree_allBags (.node bag cs) _).mpr ⟨b₀, hb₀, rfl⟩))
      · rw [dedupBagTree, dedupBagTreeList_eq, BagTree.localRI_node]
        rw [BagTree.localRI_node] at hri
        refine ⟨?_, ?_, ?_⟩
        · intro c' hc'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          exact (hih c hc).2.2 v (hri.1 c hc)
        · intro c' hc' hvb hvc
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          rw [dedupBagTree_hasVert] at hvc
          have hvb₀ : v ∈ bag := mem_dedupLits.mp hvb
          have hc_bag : v ∈ c.bag := hri.2.1 c hc hvb₀ hvc
          cases c with
          | node cbag ccs => exact mem_dedupLits.mpr hc_bag
        · intro i j hi hj hne hi_v hj_v
          rw [List.length_map] at hi hj
          rw [List.getElem_map, dedupBagTree_hasVert] at hi_v
          rw [List.getElem_map, dedupBagTree_hasVert] at hj_v
          exact mem_dedupLits.mpr (hri.2.2 i j hi hj hne hi_v hj_v)

mutual
  /-- Bottom-up pruning eliminating every child whose bag is a subset of its parent's bag. -/
  def pruneBagTree {N : Nat} : BagTree N → BagTree N
    | .node bag cs => .node bag (spliceSubBags bag (pruneBagTreeList cs))

  /-- Prune a list of child `BagTree N`s. -/
  def pruneBagTreeList {N : Nat} : List (BagTree N) → List (BagTree N)
    | [] => []
    | c :: cs => pruneBagTree c :: pruneBagTreeList cs
end

private theorem pruneBagTreeList_eq {N : Nat} :
    ∀ cs : List (BagTree N), pruneBagTreeList cs = cs.map pruneBagTree
  | [] => rfl
  | c :: cs => by simp [pruneBagTreeList, pruneBagTreeList_eq cs]

mutual
  /-- Structural invariant of a pruned `BagTree`: no child bag is a subset of its parent's bag. -/
  def bagTreePruned {N : Nat} : BagTree N → Prop
    | .node bag cs => bagTreePrunedList bag cs

  /-- Recursive pruned invariant across a child list relative to parent bag `pbag`. -/
  def bagTreePrunedList {N : Nat} (pbag : List (Fin N)) : List (BagTree N) → Prop
    | [] => True
    | c :: cs => bagTreePruned c ∧ (∃ v ∈ c.bag, v ∉ pbag) ∧ bagTreePrunedList pbag cs
end

private theorem bagTreePrunedList_iff {N : Nat} (pbag : List (Fin N)) :
    ∀ cs : List (BagTree N),
      bagTreePrunedList pbag cs ↔ ∀ c ∈ cs, bagTreePruned c ∧ ∃ v ∈ c.bag, v ∉ pbag
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => trivial)
  | c :: cs => by
      dsimp only [bagTreePrunedList]
      rw [bagTreePrunedList_iff pbag cs, List.forall_mem_cons]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

private theorem bagTreePruned_node {N : Nat} (bag : List (Fin N)) (cs : List (BagTree N)) :
    bagTreePruned (.node bag cs) ↔ ∀ c ∈ cs, bagTreePruned c ∧ ∃ v ∈ c.bag, v ∉ bag := by
  dsimp only [bagTreePruned]
  exact bagTreePrunedList_iff bag cs

private theorem mem_spliceSubBags_of_mem {N : Nat} (pbag : List (Fin N)) (c : BagTree N) :
    ∀ L : List (BagTree N), c ∈ L →
      (c.bag.all (fun v => memBool v pbag) = true →
        ∀ x ∈ c.children, x ∈ spliceSubBags pbag L) ∧
      (c.bag.all (fun v => memBool v pbag) = false →
        c ∈ spliceSubBags pbag L)
  | [], hc => nomatch hc
  | y :: ys, hc => by
      dsimp only [spliceSubBags]
      rcases List.mem_cons.mp hc with rfl | hy
      · constructor
        · intro h1 x hx; simp [h1, hx]
        · intro h0; simp [h0]
      · have ih := mem_spliceSubBags_of_mem pbag c ys hy
        by_cases hsy : y.bag.all (fun v => memBool v pbag)
        · exact ⟨fun h1 x hx => by simp [hsy, ih.1 h1 x hx], fun h0 => by simp [hsy, ih.2 h0]⟩
        · exact ⟨fun h1 x hx => by simp [hsy, ih.1 h1 x hx], fun h0 => by simp [hsy, ih.2 h0]⟩

private theorem hasVert_spliceSubBags {N : Nat} (pbag : List (Fin N)) (v : Fin N) :
    ∀ cs : List (BagTree N),
      (spliceSubBags pbag cs).any (BagTree.hasVert v) = true →
      cs.any (BagTree.hasVert v) = true
  | [], h => by simp [spliceSubBags] at h
  | c :: cs, h => by
      dsimp only [spliceSubBags] at h
      by_cases hsub : c.bag.all (fun w => memBool w pbag)
      · simp only [hsub, ↓reduceIte, List.any_append, Bool.or_eq_true] at h
        rw [List.any_cons, Bool.or_eq_true]
        rcases h with hch | htl
        · left
          cases c with
          | node cb ccs =>
              rw [BagTree.hasVert_node, Bool.or_eq_true]
              exact Or.inr hch
        · exact Or.inr (hasVert_spliceSubBags pbag v cs htl)
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.or_eq_true] at h
        rw [List.any_cons, Bool.or_eq_true]
        rcases h with hc | htl
        · exact Or.inl hc
        · exact Or.inr (hasVert_spliceSubBags pbag v cs htl)

private theorem hasVert_spliceSubBags_mpr {N : Nat} (pbag : List (Fin N)) (v : Fin N)
    (hv_not : v ∉ pbag) :
    ∀ cs : List (BagTree N),
      cs.any (BagTree.hasVert v) = true →
      (spliceSubBags pbag cs).any (BagTree.hasVert v) = true
  | [], h => by simp at h
  | c :: cs, h => by
      rw [List.any_cons, Bool.or_eq_true] at h
      dsimp only [spliceSubBags]
      by_cases hsub : c.bag.all (fun w => memBool w pbag)
      · simp only [hsub, ↓reduceIte, List.any_append, Bool.or_eq_true]
        rcases h with hc | htl
        · left
          cases c with
          | node cb ccs =>
              rw [BagTree.hasVert_node, Bool.or_eq_true] at hc
              rcases hc with hvb | hch
              · exfalso
                rw [List.all_eq_true] at hsub
                exact hv_not (memBool_iff.mp (hsub v (memBool_iff.mp hvb)))
              · exact hch
        · exact Or.inr (hasVert_spliceSubBags_mpr pbag v hv_not cs htl)
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.or_eq_true]
        rcases h with hc | htl
        · exact Or.inl hc
        · exact Or.inr (hasVert_spliceSubBags_mpr pbag v hv_not cs htl)

private theorem mem_spliceSubBags_cases {N : Nat} (pbag : List (Fin N)) (x : BagTree N) :
    ∀ cs : List (BagTree N),
      x ∈ spliceSubBags pbag cs →
      (x ∈ cs ∧ x.bag.all (fun v => memBool v pbag) = false) ∨
      (∃ c ∈ cs, c.bag.all (fun v => memBool v pbag) = true ∧ x ∈ c.children)
  | [], hx => by simp [spliceSubBags] at hx
  | c :: cs, hx => by
      dsimp only [spliceSubBags] at hx
      by_cases hsub : c.bag.all (fun v => memBool v pbag)
      · simp only [hsub, ↓reduceIte, List.mem_append] at hx
        rcases hx with hxc | hxtl
        · exact Or.inr ⟨c, List.mem_cons_self, hsub, hxc⟩
        · rcases mem_spliceSubBags_cases pbag x cs hxtl with ⟨hxcs, hf⟩ | ⟨c', hc', ht', hx'⟩
          · exact Or.inl ⟨List.mem_cons_of_mem _ hxcs, hf⟩
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', ht', hx'⟩
      · have hfb : c.bag.all (fun v => memBool v pbag) = false := Bool.eq_false_iff.mpr hsub
        simp only [hfb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hxtl
        · exact Or.inl ⟨List.mem_cons_self, hfb⟩
        · rcases mem_spliceSubBags_cases pbag x cs hxtl with ⟨hxcs, hf⟩ | ⟨c', hc', ht', hx'⟩
          · exact Or.inl ⟨List.mem_cons_of_mem _ hxcs, hf⟩
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', ht', hx'⟩

private abbrev listGet {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) : α :=
  xs[i]'hi

private theorem getElem_spliceSubBags_origin {N : Nat} (pbag : List (Fin N))
    (cs : List (BagTree N)) (i : Nat) (hi : i < (spliceSubBags pbag cs).length) :
    ∃ (cidx : Nat) (hcidx : cidx < cs.length),
      listGet (spliceSubBags pbag cs) i hi = cs[cidx] ∨
      ∃ gcidx : Nat, ∃ hgc : gcidx < cs[cidx].children.length,
        listGet (spliceSubBags pbag cs) i hi = cs[cidx].children[gcidx] ∧
        cs[cidx].bag.all (fun v => memBool v pbag) = true := by
  induction cs generalizing i with
  | nil => simp [spliceSubBags] at hi
  | cons c cs ih =>
      dsimp only [listGet, spliceSubBags] at hi ⊢
      by_cases hsub : c.bag.all (fun v => memBool v pbag)
      · simp only [hsub, ↓reduceIte] at hi ⊢
        by_cases hic : i < c.children.length
        · rw [List.getElem_append_left hic]
          exact ⟨0, Nat.zero_lt_succ _, Or.inr ⟨i, hic, rfl, hsub⟩⟩
        · rw [List.length_append] at hi
          rw [List.getElem_append_right (Nat.le_of_not_lt hic)]
          obtain ⟨cidx, hcidx, hres⟩ := ih (i - c.children.length) (by omega)
          exact ⟨cidx + 1, Nat.succ_lt_succ hcidx, hres⟩
      · have hfb : c.bag.all (fun v => memBool v pbag) = false := Bool.eq_false_iff.mpr hsub
        simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        cases i with
        | zero => exact ⟨0, Nat.zero_lt_succ _, Or.inl rfl⟩
        | succ i' =>
            obtain ⟨cidx, hcidx, hres⟩ := ih i' (Nat.lt_of_succ_lt_succ hi)
            exact ⟨cidx + 1, Nat.succ_lt_succ hcidx, hres⟩

private theorem getElem_spliceSubBags_distinct_same_parent {N : Nat} (pbag : List (Fin N)) :
    ∀ (cs : List (BagTree N)) (i j : Nat) (hi : i < (spliceSubBags pbag cs).length)
      (hj : j < (spliceSubBags pbag cs).length), i < j →
      ∃ (ci cj : Nat) (hci : ci < cs.length) (hcj : cj < cs.length),
        ((ci < cj ∧
          (listGet (spliceSubBags pbag cs) i hi = cs[ci] ∨
            (cs[ci].bag.all (fun v => memBool v pbag) = true ∧
             listGet (spliceSubBags pbag cs) i hi ∈ cs[ci].children)) ∧
          (listGet (spliceSubBags pbag cs) j hj = cs[cj] ∨
            (cs[cj].bag.all (fun v => memBool v pbag) = true ∧
             listGet (spliceSubBags pbag cs) j hj ∈ cs[cj].children))) ∨
         (ci = cj ∧ cs[ci].bag.all (fun v => memBool v pbag) = true ∧
          ∃ gi gj : Nat, ∃ (hgi : gi < cs[ci].children.length)
            (hgj : gj < cs[ci].children.length),
            gi ≠ gj ∧
            listGet (spliceSubBags pbag cs) i hi = cs[ci].children[gi] ∧
            listGet (spliceSubBags pbag cs) j hj = cs[ci].children[gj]))
  | [], _, _, hi, _, _ => by simp [spliceSubBags] at hi
  | c :: cs, i, j, hi, hj, hij => by
      dsimp only [listGet, spliceSubBags] at hi hj ⊢
      by_cases hsub : c.bag.all (fun v => memBool v pbag)
      · simp only [hsub, ↓reduceIte] at hi hj ⊢
        by_cases hjc : j < c.children.length
        · have hic : i < c.children.length := Nat.lt_trans hij hjc
          rw [List.getElem_append_left hic, List.getElem_append_left hjc]
          exact ⟨0, 0, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
            Or.inr ⟨rfl, hsub, i, j, hic, hjc, Nat.ne_of_lt hij, rfl, rfl⟩⟩
        · rw [List.length_append] at hj
          by_cases hic : i < c.children.length
          · rw [List.getElem_append_left hic, List.getElem_append_right (Nat.le_of_not_lt hjc)]
            obtain ⟨cj, hcj, hres⟩ := getElem_spliceSubBags_origin pbag cs (j - c.children.length) (by omega)
            refine ⟨0, cj + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hcj, Or.inl ⟨Nat.zero_lt_succ _, ?_, ?_⟩⟩
            · exact Or.inr ⟨hsub, List.getElem_mem hic⟩
            · rcases hres with h | ⟨gj, hgj, heq, ht⟩
              · exact Or.inl h
              · dsimp only [listGet] at heq; exact Or.inr ⟨ht, heq ▸ List.getElem_mem hgj⟩
          · rw [List.length_append] at hi
            rw [List.getElem_append_right (Nat.le_of_not_lt hic),
              List.getElem_append_right (Nat.le_of_not_lt hjc)]
            obtain ⟨ci, cj, hci, hcj, hdisj⟩ := getElem_spliceSubBags_distinct_same_parent pbag cs
              (i - c.children.length) (j - c.children.length) (by omega) (by omega) (by omega)
            exact ⟨ci + 1, cj + 1, Nat.succ_lt_succ hci, Nat.succ_lt_succ hcj, by
              rcases hdisj with ⟨hlt, ha, hb⟩ | ⟨heq, hs, gi, gj, hgi, hgj, hne, h1, h2⟩
              · exact Or.inl ⟨Nat.succ_lt_succ hlt, ha, hb⟩
              · exact Or.inr ⟨congrArg Nat.succ heq, hs, gi, gj, hgi, hgj, hne, h1, h2⟩⟩
      · have hfb : c.bag.all (fun v => memBool v pbag) = false := Bool.eq_false_iff.mpr hsub
        simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hi hj ⊢
        cases i with
        | zero =>
            cases j with
            | zero => omega
            | succ j' =>
                obtain ⟨cj, hcj, hres⟩ := getElem_spliceSubBags_origin pbag cs j' (Nat.lt_of_succ_lt_succ hj)
                refine ⟨0, cj + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hcj,
                  Or.inl ⟨Nat.zero_lt_succ _, Or.inl rfl, ?_⟩⟩
                rcases hres with h | ⟨gj, hgj, heq, ht⟩
                · exact Or.inl h
                · dsimp only [listGet] at heq; exact Or.inr ⟨ht, heq ▸ List.getElem_mem hgj⟩
        | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
                obtain ⟨ci, cj, hci, hcj, hdisj⟩ := getElem_spliceSubBags_distinct_same_parent pbag cs
                  i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
                exact ⟨ci + 1, cj + 1, Nat.succ_lt_succ hci, Nat.succ_lt_succ hcj, by
                  rcases hdisj with ⟨hlt, ha, hb⟩ | ⟨heq, hs, gi, gj, hgi, hgj, hne, h1, h2⟩
                  · exact Or.inl ⟨Nat.succ_lt_succ hlt, ha, hb⟩
                  · exact Or.inr ⟨congrArg Nat.succ heq, hs, gi, gj, hgi, hgj, hne, h1, h2⟩⟩

/-- `pruneBagTree` preserves vertex/pair coverage, `LocalRI`, and establishes `bagTreePruned`. -/
theorem pruneBagTree_props {N : Nat} :
    ∀ t : BagTree N,
      (∀ v : Fin N, t.LocalRI v) →
      (∀ b ∈ (pruneBagTree t).allBags, b ∈ t.allBags) ∧
      (∀ v : Fin N, (pruneBagTree t).hasVert v = t.hasVert v) ∧
      (∀ v : Fin N, (pruneBagTree t).LocalRI v) ∧
      bagTreePruned (pruneBagTree t) ∧
      (∀ u w : Fin N, (∃ b ∈ t.allBags, u ∈ b ∧ w ∈ b) →
        ∃ b ∈ (pruneBagTree t).allBags, u ∈ b ∧ w ∈ b)
  | .node bag cs, hri => by
      have hih : ∀ c ∈ cs,
          (∀ b ∈ (pruneBagTree c).allBags, b ∈ c.allBags) ∧
          (∀ v : Fin N, (pruneBagTree c).hasVert v = c.hasVert v) ∧
          (∀ v : Fin N, (pruneBagTree c).LocalRI v) ∧
          bagTreePruned (pruneBagTree c) ∧
          (∀ u w : Fin N, (∃ b ∈ c.allBags, u ∈ b ∧ w ∈ b) →
            ∃ b ∈ (pruneBagTree c).allBags, u ∈ b ∧ w ∈ b) :=
        fun c hc => pruneBagTree_props c fun v => ((BagTree.localRI_node v bag cs).mp (hri v)).1 c hc
      let cs1 := cs.map pruneBagTree
      have hcs1_eq : pruneBagTreeList cs = cs1 := pruneBagTreeList_eq cs
      have hroot_eq : pruneBagTree (.node bag cs) = .node bag (spliceSubBags bag cs1) := by
        dsimp only [pruneBagTree]; rw [hcs1_eq]
      rw [hroot_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro b hb
        rw [BagTree.allBags_node] at hb ⊢
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact List.mem_cons_self
        · obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.mp hmem
          rcases mem_spliceSubBags_cases bag x cs1 hx with ⟨hx1, _⟩ | ⟨c', hc', _, hxgc⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx1
            exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, (hih c hc).1 b hbx⟩)
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, (hih c hc).1 b ?_⟩)
            cases hp : pruneBagTree c with
            | node cbag ccs =>
                rw [hp] at hxgc
                rw [BagTree.allBags_node]
                exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hxgc, hbx⟩)
      · intro v
        rw [BagTree.hasVert_node, BagTree.hasVert_node]
        apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, Bool.or_eq_true]
        constructor
        · rintro (h | hsp)
          · exact Or.inl h
          · right
            have h1 := hasVert_spliceSubBags bag v cs1 hsp
            rw [List.any_map] at h1
            rw [List.any_eq_true] at h1 ⊢
            obtain ⟨c, hc, hvc⟩ := h1
            exact ⟨c, hc, (hih c hc).2.1 v ▸ hvc⟩
        · rintro (h | hcs)
          · exact Or.inl h
          · by_cases hvp : memBool v bag = true
            · exact Or.inl hvp
            · right
              have hnot : v ∉ bag := fun hm => absurd (memBool_iff.mpr hm) (by simp [hvp])
              refine hasVert_spliceSubBags_mpr bag v hnot cs1 ?_
              rw [List.any_map]
              rw [List.any_eq_true] at hcs ⊢
              obtain ⟨c, hc, hvc⟩ := hcs
              exact ⟨c, hc, by dsimp only [Function.comp_def]; rw [(hih c hc).2.1 v]; exact hvc⟩
      · intro v
        rw [BagTree.localRI_node]
        have hri_v := (BagTree.localRI_node v bag cs).mp (hri v)
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases mem_spliceSubBags_cases bag x cs1 hx with ⟨hx1, _⟩ | ⟨c', hc', _, hxgc⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx1
            exact (hih c hc).2.2.1 v
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            have hc_ri := (hih c hc).2.2.1 v
            cases hp : pruneBagTree c with
            | node cb ccs =>
                rw [hp] at hxgc hc_ri
                exact ((BagTree.localRI_node v cb ccs).mp hc_ri).1 x hxgc
        · intro x hx hvb hvx
          rcases mem_spliceSubBags_cases bag x cs1 hx with ⟨hx1, _⟩ | ⟨c', hc', hsub', hxgc⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx1
            have hv_c : c.hasVert v = true := (hih c hc).2.1 v ▸ hvx
            have hvb_c : v ∈ c.bag := hri_v.2.1 c hc hvb hv_c
            cases hp : pruneBagTree c with
            | node cb ccs =>
                have hbag_eq : (pruneBagTree c).bag = c.bag := by cases c; rfl
                rw [hp] at hbag_eq
                exact hbag_eq ▸ hvb_c
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            have hhas_p : (pruneBagTree c).hasVert v = true := by
              cases hp : pruneBagTree c with
              | node cb ccs =>
                  rw [hp] at hxgc
                  rw [BagTree.hasVert_node, Bool.or_eq_true]
                  exact Or.inr (List.any_eq_true.mpr ⟨x, hxgc, hvx⟩)
            have hv_c : c.hasVert v = true := (hih c hc).2.1 v ▸ hhas_p
            have hvb_c : v ∈ c.bag := hri_v.2.1 c hc hvb hv_c
            have hc_ri := (hih c hc).2.2.1 v
            cases hp : pruneBagTree c with
            | node cb ccs =>
                rw [hp] at hxgc hc_ri
                have hbag_eq : (pruneBagTree c).bag = c.bag := by cases c; rfl
                rw [hp] at hbag_eq
                dsimp only [BagTree.bag] at hbag_eq
                exact ((BagTree.localRI_node v cb ccs).mp hc_ri).2.1 x hxgc (hbag_eq ▸ hvb_c) hvx
        · intro i j hi hj hne hi_v hj_v
          have hlt_case : ∀ a b : Nat, ∀ ha : a < (spliceSubBags bag cs1).length,
              ∀ hb : b < (spliceSubBags bag cs1).length, a < b →
              (listGet (spliceSubBags bag cs1) a ha).hasVert v = true →
              (listGet (spliceSubBags bag cs1) b hb).hasVert v = true → v ∈ bag := by
            intro a b ha hb hab ha_v hb_v
            obtain ⟨ci, cj, hci, hcj, hdisj⟩ :=
              getElem_spliceSubBags_distinct_same_parent bag cs1 a b ha hb hab
            have hcs1_len : cs1.length = cs.length := List.length_map _
            have hmem_v : ∀ (idx : Nat) (hidx : idx < cs.length) (x : BagTree N),
                (x = cs1[idx]'(hcs1_len.symm ▸ hidx) ∨
                  ((cs1[idx]'(hcs1_len.symm ▸ hidx)).bag.all (fun w => memBool w bag) = true ∧
                  x ∈ (cs1[idx]'(hcs1_len.symm ▸ hidx)).children)) →
                x.hasVert v = true → cs[idx].hasVert v = true := by
              intro idx hidx x hx hvx
              have hcs1_get : cs1[idx]'(hcs1_len.symm ▸ hidx) = pruneBagTree cs[idx] :=
                List.getElem_map _
              rcases hx with rfl | ⟨_, hxgc⟩
              · rw [hcs1_get] at hvx; exact (hih cs[idx] (List.getElem_mem hidx)).2.1 v ▸ hvx
              · rw [← (hih cs[idx] (List.getElem_mem hidx)).2.1 v]
                cases hp : pruneBagTree cs[idx] with
                | node cb ccs =>
                    rw [hcs1_get, hp] at hxgc
                    rw [BagTree.hasVert_node, Bool.or_eq_true]
                    exact Or.inr (List.any_eq_true.mpr ⟨x, hxgc, hvx⟩)
            rcases hdisj with ⟨hlt_c, hx1, hx2⟩ | ⟨heq_c, hsub_c, gi, gj, hgi, hgj, hneg, h1, h2⟩
            · have hv_ci := hmem_v ci (hcs1_len ▸ hci) _ hx1 ha_v
              have hv_cj := hmem_v cj (hcs1_len ▸ hcj) _ hx2 hb_v
              exact hri_v.2.2 ci cj (hcs1_len ▸ hci) (hcs1_len ▸ hcj) (Nat.ne_of_lt hlt_c) hv_ci hv_cj
            · subst heq_c
              have hci' : ci < cs.length := hcs1_len ▸ hci
              have hcs1_get : cs1[ci]'hci = pruneBagTree cs[ci] := List.getElem_map _
              have hc_ri := (hih cs[ci] (List.getElem_mem hci')).2.2.1 v
              cases hp : pruneBagTree cs[ci] with
              | node cb ccs =>
                  have hpi : cs1[ci]'hci = BagTree.node cb ccs := hcs1_get.trans hp
                  simp only [hpi] at hsub_c hgi hgj h1 h2
                  rw [hp] at hc_ri
                  have hvc_cb : v ∈ cb := ((BagTree.localRI_node v cb ccs).mp hc_ri).2.2 gi gj
                    hgi hgj hneg (h1 ▸ ha_v) (h2 ▸ hb_v)
                  rw [List.all_eq_true] at hsub_c
                  exact memBool_iff.mp (hsub_c v hvc_cb)
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact hlt_case i j hi hj hij (by simpa [listGet] using hi_v) (by simpa [listGet] using hj_v)
          · exact absurd rfl hne
          · exact hlt_case j i hj hi hji (by simpa [listGet] using hj_v) (by simpa [listGet] using hi_v)
      · rw [bagTreePruned_node]
        intro x hx
        rcases mem_spliceSubBags_cases bag x cs1 hx with ⟨hx1, hfb⟩ | ⟨c', hc', hsub', hxgc⟩
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx1
          refine ⟨(hih c hc).2.2.2.1, ?_⟩
          by_contra hnone
          have hall : (pruneBagTree c).bag.all (fun v => memBool v bag) = true := by
            rw [List.all_eq_true]; intro v hv
            by_contra hf; apply hnone; refine ⟨v, hv, fun hm => hf (memBool_iff.mpr hm)⟩
          rw [hall] at hfb; cases hfb
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          have hpc := (hih c hc).2.2.2.1
          have hri_c := (hih c hc).2.2.1
          cases hp : pruneBagTree c with
          | node cb ccs =>
              rw [hp] at hxgc hpc hri_c hsub'
              obtain ⟨hpx, v, hvx, hv_not_cb⟩ := (bagTreePruned_node cb ccs).mp hpc x hxgc
              refine ⟨hpx, v, hvx, fun hv_bag => hv_not_cb ?_⟩
              have hvc : (pruneBagTree c).hasVert v = true := by
                rw [hp, BagTree.hasVert_node, Bool.or_eq_true]
                exact Or.inr (List.any_eq_true.mpr ⟨x, hxgc, by
                  cases x with
                  | node xb xcs =>
                      dsimp only [BagTree.bag] at hvx
                      rw [BagTree.hasVert_node, Bool.or_eq_true]
                      exact Or.inl (memBool_iff.mpr hvx)⟩)
              have hvc₀ : c.hasVert v = true := (hih c hc).2.1 v ▸ hvc
              have hbag_eq : (pruneBagTree c).bag = c.bag := by cases c; rfl
              rw [hp] at hbag_eq
              dsimp only [BagTree.bag] at hbag_eq
              have hri_v := (BagTree.localRI_node v bag cs).mp (hri v)
              exact hbag_eq ▸ hri_v.2.1 c hc hv_bag hvc₀
      · intro u w ⟨b₀, hb₀, hu, hw⟩
        rw [BagTree.allBags_node] at hb₀ ⊢
        rcases List.mem_cons.mp hb₀ with rfl | hmem
        · exact ⟨b₀, List.mem_cons_self, hu, hw⟩
        · obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hmem
          obtain ⟨b', hb', hu', hw'⟩ := (hih c hc).2.2.2.2 u w ⟨b₀, hbc, hu, hw⟩
          have hc'_mem : pruneBagTree c ∈ cs1 := List.mem_map.mpr ⟨c, hc, rfl⟩
          have hsp_c := mem_spliceSubBags_of_mem bag (pruneBagTree c) cs1 hc'_mem
          by_cases hsub : (pruneBagTree c).bag.all (fun v => memBool v bag)
          · cases hp : pruneBagTree c with
            | node cb ccs =>
                rw [hp] at hb' hsub hsp_c
                rw [BagTree.allBags_node] at hb'
                rcases List.mem_cons.mp hb' with rfl | hm'
                · rw [List.all_eq_true] at hsub
                  exact ⟨bag, List.mem_cons_self,
                    memBool_iff.mp (hsub u hu'), memBool_iff.mp (hsub w hw')⟩
                · obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.mp hm'
                  exact ⟨b', List.mem_cons_of_mem _
                    (List.mem_flatMap.mpr ⟨x, hsp_c.1 hsub x hx, hbx⟩), hu', hw'⟩
          · have hfb : (pruneBagTree c).bag.all (fun v => memBool v bag) = false :=
              Bool.eq_false_iff.mpr hsub
            exact ⟨b', List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨pruneBagTree c, hsp_c.2 hfb, hb'⟩), hu', hw'⟩

/-- `pruneBagTree` never increases `maxBagCard`. -/
theorem pruneBagTree_maxBagCard_le {N : Nat} (t : BagTree N)
    (hsub : ∀ b ∈ (pruneBagTree t).allBags, b ∈ t.allBags) :
    (pruneBagTree t).maxBagCard ≤ t.maxBagCard :=
  BagTree.maxBagCard_le_of_allBags _ _ fun b hb =>
    BagTree.bagCard_le_maxBagCard t (hsub b hb)

private theorem treeSizeList_eq_sum {N : Nat} :
    ∀ cs : List (BagTree N),
      BagTree.treeSizeList cs = ∑ i : Fin cs.length, (listGet cs i.1 i.2).treeSize
  | [] => by simp [BagTree.treeSizeList]
  | c :: cs => by
      have heq : (∑ i : Fin (c :: cs).length, (listGet (c :: cs) i.1 i.2).treeSize) =
          ∑ i : Fin (cs.length + 1), (listGet (c :: cs) i.1 (by rw [List.length_cons]; exact i.2)).treeSize :=
        Fintype.sum_equiv (finCongr List.length_cons) _ _ fun _ => rfl
      rw [heq, Fin.sum_univ_succ, BagTree.treeSizeList]
      simp only [listGet, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      exact congrArg (c.treeSize + ·) (treeSizeList_eq_sum cs)

private theorem pruned_treeSize_le_verts_card {N : Nat} :
    ∀ t : BagTree N, (∀ v : Fin N, t.LocalRI v) → bagTreePruned t →
      t.treeSize ≤ (Finset.univ.filter (fun v : Fin N => t.hasVert v = true ∧ v ∉ t.bag)).card + 1
  | .node bag cs, hri, hpr => by
      have hpr' := (bagTreePruned_node bag cs).mp hpr
      have hsub : ∀ c ∈ cs,
          Finset.univ.filter (fun v : Fin N => c.hasVert v = true ∧ v ∉ c.bag) ⊂
          Finset.univ.filter (fun v : Fin N => c.hasVert v = true ∧ v ∉ bag) := by
        intro c hc
        rw [Finset.ssubset_iff_of_subset]
        · obtain ⟨_, v, hvc, hv_nb⟩ := hpr' c hc
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hv_nb⟩, ?_⟩
          · exact (BagTree.hasVert_iff_mem_allBags v c).mpr ⟨c.bag, by
              cases c; rw [BagTree.allBags_node]; exact List.mem_cons_self, hvc⟩
          · simp [hvc]
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          refine ⟨hw.1, fun hwb => hw.2 (((BagTree.localRI_node w bag cs).mp (hri w)).2.1 c hc hwb hw.1)⟩
      have hcard_c : ∀ c ∈ cs,
          c.treeSize ≤ (Finset.univ.filter (fun v : Fin N => c.hasVert v = true ∧ v ∉ bag)).card := by
        intro c hc
        have hih := pruned_treeSize_le_verts_card c
          (fun v => ((BagTree.localRI_node v bag cs).mp (hri v)).1 c hc) (hpr' c hc).1
        have hlt := Finset.card_lt_card (hsub c hc)
        omega
      let S_c : Fin cs.length → Finset (Fin N) := fun i =>
        Finset.univ.filter fun v : Fin N => (cs[i.1]'i.2).hasVert v = true ∧ v ∉ bag
      have hdisj : ∀ i j : Fin cs.length, i ≠ j → Disjoint (S_c i) (S_c j) := by
        intro i j hne
        rw [Finset.disjoint_left]
        intro v hvi hvj
        simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
        exact hvi.2 (((BagTree.localRI_node v bag cs).mp (hri v)).2.2 i.1 j.1 i.2 j.2
          (Fin.val_ne_of_ne hne) hvi.1 hvj.1)
      let target := Finset.univ.filter
        (fun v : Fin N => (BagTree.node bag cs).hasVert v = true ∧ v ∉ (BagTree.node bag cs).bag)
      have hunion_sub : (Finset.univ : Finset (Fin cs.length)).biUnion S_c ⊆ target := by
        intro v hv
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
        obtain ⟨i, hvi⟩ := hv
        simp only [S_c, target, Finset.mem_filter, Finset.mem_univ, true_and,
          BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true] at hvi ⊢
        exact ⟨Or.inr ⟨cs[i.1], List.getElem_mem i.2, hvi.1⟩, hvi.2⟩
      have hsum_le : ∑ i : Fin cs.length, (S_c i).card ≤ target.card := by
        rw [← Finset.card_biUnion (fun i _ j _ h => hdisj i j h)]
        exact Finset.card_le_card hunion_sub
      have hlist_le : BagTree.treeSizeList cs ≤ ∑ i : Fin cs.length, (S_c i).card := by
        rw [treeSizeList_eq_sum cs]
        refine Finset.sum_le_sum fun i _ => hcard_c cs[i.1] (List.getElem_mem i.2)
      have htot := Nat.le_trans hlist_le hsum_le
      change 1 + BagTree.treeSizeList cs ≤ target.card + 1
      omega

/-- Any pruned `BagTree N` with `LocalRI` has at most `N + 1` nodes. -/
theorem pruned_treeSize_le_succ {N : Nat} (t : BagTree N)
    (hri : ∀ v : Fin N, t.LocalRI v) (hpr : bagTreePruned t) :
    t.treeSize ≤ N + 1 := by
  have h1 := pruned_treeSize_le_verts_card t hri hpr
  have h2 : (Finset.univ.filter (fun v : Fin N => t.hasVert v = true ∧ v ∉ t.bag)).card ≤ N := by
    calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := Fintype.card_fin N
  omega

/-- Binarize a child list of `BinBagTree N` under parent bag `bag`, duplicating `bag` along a
right-branching spine so every node has arity `0`, `1`, or `2`. -/
private def toBinChain {N : Nat} (bag : List (Fin N)) : List (BinBagTree N) → BinBagTree N
  | [] => .leaf bag
  | [c] => .unary bag c
  | c :: cs => .binary bag c (toBinChain bag cs)

private theorem toBinChain_bag {N : Nat} (bag : List (Fin N)) :
    ∀ cs : List (BinBagTree N), (toBinChain bag cs).bag = bag
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

private theorem toBinChain_size_le {N : Nat} (bag : List (Fin N)) :
    ∀ cs : List (BinBagTree N),
      (toBinChain bag cs).size ≤ (cs.map BinBagTree.size).sum + max 1 cs.length
  | [] => by simp [toBinChain, BinBagTree.size]
  | [c] => by simp [toBinChain, BinBagTree.size]; omega
  | c :: c' :: cs => by
      have ih := toBinChain_size_le bag (c' :: cs)
      change (BinBagTree.binary bag c (toBinChain bag (c' :: cs))).size ≤
        ((c :: c' :: cs).map BinBagTree.size).sum + max 1 (c :: c' :: cs).length
      dsimp only [BinBagTree.size]
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have hlen : (c' :: cs).length = cs.length + 1 := List.length_cons
      rw [hlen] at ih ⊢
      omega

private theorem toBinChain_hasVert {N : Nat} (bag : List (Fin N)) (v : Fin N) :
    ∀ cs : List (BinBagTree N),
      (toBinChain bag cs).hasVert v = (memBool v bag || cs.any (BinBagTree.hasVert v))
  | [] => by simp [toBinChain, BinBagTree.hasVert]
  | [c] => by simp [toBinChain, BinBagTree.hasVert]
  | c :: c' :: cs => by
      have ih := toBinChain_hasVert bag v (c' :: cs)
      change (BinBagTree.binary bag c (toBinChain bag (c' :: cs))).hasVert v =
        (memBool v bag || (c :: c' :: cs).any (BinBagTree.hasVert v))
      dsimp only [BinBagTree.hasVert]
      rw [ih]
      change (memBool v bag || c.hasVert v || (memBool v bag || (c' :: cs).any (BinBagTree.hasVert v))) =
        (memBool v bag || (c.hasVert v || (c' :: cs).any (BinBagTree.hasVert v)))
      cases memBool v bag <;> cases c.hasVert v <;> cases (c' :: cs).any (BinBagTree.hasVert v) <;> rfl

private theorem toBinChain_coversPair {N : Nat} (bag : List (Fin N)) (u w : Fin N) :
    ∀ cs : List (BinBagTree N),
      (toBinChain bag cs).coversPair u w =
        ((memBool u bag && memBool w bag) || cs.any (BinBagTree.coversPair u w))
  | [] => by simp [toBinChain, BinBagTree.coversPair]
  | [c] => by simp [toBinChain, BinBagTree.coversPair]
  | c :: c' :: cs => by
      have ih := toBinChain_coversPair bag u w (c' :: cs)
      change (BinBagTree.binary bag c (toBinChain bag (c' :: cs))).coversPair u w =
        ((memBool u bag && memBool w bag) || (c :: c' :: cs).any (BinBagTree.coversPair u w))
      dsimp only [BinBagTree.coversPair]
      rw [ih]
      change ((memBool u bag && memBool w bag) || c.coversPair u w ||
          ((memBool u bag && memBool w bag) || (c' :: cs).any (BinBagTree.coversPair u w))) =
        ((memBool u bag && memBool w bag) ||
          (c.coversPair u w || (c' :: cs).any (BinBagTree.coversPair u w)))
      cases (memBool u bag && memBool w bag) <;> cases c.coversPair u w <;>
        cases (c' :: cs).any (BinBagTree.coversPair u w) <;> rfl

private theorem toBinChain_allPaths_bag {N : Nat} (bag : List (Fin N)) :
    ∀ (cs : List (BinBagTree N)) (p : List Bool) (s : BinBagTree N),
      (toBinChain bag cs).subtreeAt p = some s →
      s.bag = bag ∨ ∃ c ∈ cs, ∃ q, c.subtreeAt q = some s
  | [], [], s, hs => by
      injection hs with h; subst h; exact Or.inl rfl
  | [], _ :: _, _, hs => by simp [toBinChain, BinBagTree.subtreeAt] at hs
  | [c], [], s, hs => by
      injection hs with h; subst h; exact Or.inl rfl
  | [c], false :: q, s, hs => by
      exact Or.inr ⟨c, List.mem_singleton_self _, q, hs⟩
  | [_], true :: _, _, hs => by simp [toBinChain, BinBagTree.subtreeAt] at hs
  | _ :: _ :: _, [], s, hs => by
      injection hs with h; subst h; exact Or.inl rfl
  | c :: _ :: _, false :: q, s, hs => by
      exact Or.inr ⟨c, List.mem_cons_self, q, hs⟩
  | _ :: c' :: cs, true :: q, s, hs => by
      rcases toBinChain_allPaths_bag bag (c' :: cs) q s hs with h | ⟨c, hc, q', hq'⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, q', hq'⟩

private theorem toBinChain_localRI {N : Nat} (bag : List (Fin N)) (v : Fin N) :
    ∀ cs : List (BinBagTree N),
      (∀ c ∈ cs, c.LocalRI v) →
      (∀ c ∈ cs, v ∈ bag → c.hasVert v = true → v ∈ c.bag) →
      (∀ i j : Nat, ∀ (hi : i < cs.length) (hj : j < cs.length),
        i ≠ j → cs[i].hasVert v = true → cs[j].hasVert v = true → v ∈ bag) →
      (toBinChain bag cs).LocalRI v
  | [], _, _, _ => trivial
  | [c], hri, hpar, _ => ⟨hri c (List.mem_singleton_self c), hpar c (List.mem_singleton_self c)⟩
  | c :: c' :: cs, hri, hpar, hsib => by
      have hri_tl := toBinChain_localRI bag v (c' :: cs)
        (fun x hx => hri x (List.mem_cons_of_mem _ hx))
        (fun x hx => hpar x (List.mem_cons_of_mem _ hx))
        (fun i j hi hj hne h1 h2 =>
          hsib (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) h1 h2)
      refine ⟨hri c List.mem_cons_self, hri_tl, hpar c List.mem_cons_self, ?_, ?_⟩
      · intro hvb _; rw [toBinChain_bag]; exact hvb
      · intro hvc hvt
        rw [toBinChain_hasVert] at hvt
        rw [Bool.or_eq_true] at hvt
        rcases hvt with hvb | hany
        · exact memBool_iff.mp hvb
        · rw [List.any_eq_true] at hany
          obtain ⟨d, hd, hvd⟩ := hany
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
          exact hsib 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega) hvc hvd

mutual
  /-- Binarize an arbitrary `BagTree N` into a `BinBagTree N`. -/
  def toBinBagTree {N : Nat} : BagTree N → BinBagTree N
    | .node bag cs => toBinChain bag (toBinBagTreeList cs)

  /-- Binarize a list of `BagTree N` children. -/
  def toBinBagTreeList {N : Nat} : List (BagTree N) → List (BinBagTree N)
    | [] => []
    | c :: cs => toBinBagTree c :: toBinBagTreeList cs
end

private theorem toBinBagTreeList_eq {N : Nat} :
    ∀ cs : List (BagTree N), toBinBagTreeList cs = cs.map toBinBagTree
  | [] => rfl
  | c :: cs => by simp [toBinBagTreeList, toBinBagTreeList_eq cs]

private theorem toBinBagTree_bag {N : Nat} (t : BagTree N) :
    (toBinBagTree t).bag = t.bag := by
  cases t with
  | node bag cs => exact toBinChain_bag bag _

/-- Vertex occurrence is preserved under `toBinBagTree`. -/
theorem toBinBagTree_hasVert {N : Nat} (v : Fin N) :
    ∀ t : BagTree N, (toBinBagTree t).hasVert v = t.hasVert v
  | .node bag cs => by
      dsimp only [toBinBagTree]
      rw [toBinBagTreeList_eq, toBinChain_hasVert, BagTree.hasVert_node]
      congr 1
      rw [List.any_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Function.comp_def]
      exact ⟨fun ⟨c, hc, hvc⟩ => ⟨c, hc, by rwa [← toBinBagTree_hasVert v c]⟩,
        fun ⟨c, hc, hvc⟩ => ⟨c, hc, by rwa [toBinBagTree_hasVert v c]⟩⟩

/-- Pair coverage transfers from `t.allBags` to `(toBinBagTree t).coversPair`. -/
theorem toBinBagTree_coversPair {N : Nat} (u w : Fin N) :
    ∀ t : BagTree N,
      (∃ b ∈ t.allBags, u ∈ b ∧ w ∈ b) → (toBinBagTree t).coversPair u w = true
  | .node bag cs, ⟨b, hb, hu, hw⟩ => by
      dsimp only [toBinBagTree]
      rw [toBinBagTreeList_eq, toBinChain_coversPair, Bool.or_eq_true]
      rw [BagTree.allBags_node] at hb
      rcases List.mem_cons.mp hb with rfl | hcs
      · exact Or.inl (Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hu, memBool_iff.mpr hw⟩)
      · obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hcs
        right
        rw [List.any_map, List.any_eq_true]
        exact ⟨c, hc, toBinBagTree_coversPair u w c ⟨b, hbc, hu, hw⟩⟩

/-- `toBinBagTree` preserves bags, `LocalRI`, and bounds `size ≤ 2 * t.treeSize - 1`. -/
theorem toBinBagTree_props {N : Nat} :
    ∀ t : BagTree N,
      (∀ p s, (toBinBagTree t).subtreeAt p = some s → s.bag ∈ t.allBags) ∧
      (∀ v : Fin N, t.LocalRI v → (toBinBagTree t).LocalRI v) ∧
      (1 ≤ (toBinBagTree t).size ∧ (toBinBagTree t).size ≤ 2 * t.treeSize - 1)
  | .node bag cs => by
      have hih := fun (c : BagTree N) (_hc : c ∈ cs) => toBinBagTree_props c
      refine ⟨?_, ?_, BinBagTree.one_le_size _, ?_⟩
      · intro p s hs
        rw [toBinBagTree, toBinBagTreeList_eq] at hs
        rcases toBinChain_allPaths_bag bag (cs.map toBinBagTree) p s hs with h | ⟨bc, hbc, q, hq⟩
        · rw [h, BagTree.allBags_node]; exact List.mem_cons_self
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hbc
          rw [BagTree.allBags_node]
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, (hih c hc).1 q s hq⟩)
      · intro v hri
        rw [toBinBagTree, toBinBagTreeList_eq]
        rw [BagTree.localRI_node] at hri
        refine toBinChain_localRI bag v (cs.map toBinBagTree) ?_ ?_ ?_
        · intro bc hbc; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hbc
          exact (hih c hc).2.1 v (hri.1 c hc)
        · intro bc hbc hvb hvc
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hbc
          rw [toBinBagTree_hasVert] at hvc
          rw [toBinBagTree_bag]
          exact hri.2.1 c hc hvb hvc
        · intro i j hi hj hne hi_v hj_v
          rw [List.length_map] at hi hj
          rw [List.getElem_map, toBinBagTree_hasVert] at hi_v
          rw [List.getElem_map, toBinBagTree_hasVert] at hj_v
          exact hri.2.2 i j hi hj hne hi_v hj_v
      · dsimp only [toBinBagTree, BagTree.treeSize]
        rw [toBinBagTreeList_eq]
        have hch : ((cs.map toBinBagTree).map BinBagTree.size).sum + max 1 (cs.map toBinBagTree).length ≤
            2 * BagTree.treeSizeList cs + 1 := by
          have hsum : ∀ L : List (BagTree N),
              (∀ c ∈ L, (toBinBagTree c).size ≤ 2 * c.treeSize - 1) →
              (L.map (fun c => (toBinBagTree c).size)).sum + L.length ≤
                2 * BagTree.treeSizeList L := by
            intro L
            induction L with
            | nil => intro _; simp [BagTree.treeSizeList]
            | cons x xs ihx =>
                intro hx
                have h1 := hx x List.mem_cons_self
                have h2 := ihx fun y hy => hx y (List.mem_cons_of_mem _ hy)
                have hpos : 1 ≤ x.treeSize := by cases x; dsimp only [BagTree.treeSize]; omega
                simp only [List.map_cons, List.sum_cons, List.length_cons, BagTree.treeSizeList]
                omega
          have hbind := hsum cs fun c hc => (hih c hc).2.2.2
          rw [List.map_map, List.length_map]
          have : max 1 cs.length ≤ cs.length + 1 := by omega
          dsimp only [Function.comp_def] at hbind ⊢
          omega
        exact Nat.le_trans (toBinChain_size_le bag _) (by omega)

/-- `pruneBagTree` preserves single-bag coverage of any finite vertex list `vs : List (Fin N)`
when `t` satisfies `LocalRI`. -/
theorem pruneBagTree_coversList {N : Nat} (vs : List (Fin N)) :
    ∀ t : BagTree N,
      (∀ v : Fin N, t.LocalRI v) →
      (∃ b ∈ t.allBags, ∀ v ∈ vs, v ∈ b) →
      ∃ b ∈ (pruneBagTree t).allBags, ∀ v ∈ vs, v ∈ b
  | .node bag cs, hri, ⟨b₀, hb₀, hcov₀⟩ => by
      have hih : ∀ c ∈ cs,
          (∃ b ∈ c.allBags, ∀ v ∈ vs, v ∈ b) →
          ∃ b ∈ (pruneBagTree c).allBags, ∀ v ∈ vs, v ∈ b :=
        fun c hc hcov_c => pruneBagTree_coversList vs c
          (fun v => ((BagTree.localRI_node v bag cs).mp (hri v)).1 c hc) hcov_c
      let cs1 := cs.map pruneBagTree
      have hroot_eq : pruneBagTree (.node bag cs) = .node bag (spliceSubBags bag cs1) := by
        dsimp only [pruneBagTree]; rw [pruneBagTreeList_eq cs]
      rw [hroot_eq, BagTree.allBags_node]
      rw [BagTree.allBags_node] at hb₀
      rcases List.mem_cons.mp hb₀ with rfl | hmem
      · exact ⟨b₀, List.mem_cons_self, hcov₀⟩
      · obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hmem
        obtain ⟨b', hb', hcov'⟩ := hih c hc ⟨b₀, hbc, hcov₀⟩
        have hc'_mem : pruneBagTree c ∈ cs1 := List.mem_map.mpr ⟨c, hc, rfl⟩
        have hsp_c := mem_spliceSubBags_of_mem bag (pruneBagTree c) cs1 hc'_mem
        by_cases hsub : (pruneBagTree c).bag.all (fun v => memBool v bag)
        · cases hp : pruneBagTree c with
          | node cb ccs =>
              rw [hp] at hb' hsub hsp_c
              rw [BagTree.allBags_node] at hb'
              rcases List.mem_cons.mp hb' with rfl | hm'
              · rw [List.all_eq_true] at hsub
                exact ⟨bag, List.mem_cons_self,
                  fun v hv => memBool_iff.mp (hsub v (hcov' v hv))⟩
              · obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.mp hm'
                exact ⟨b', List.mem_cons_of_mem _
                  (List.mem_flatMap.mpr ⟨x, hsp_c.1 hsub x hx, hbx⟩), hcov'⟩
        · have hfb : (pruneBagTree c).bag.all (fun v => memBool v bag) = false :=
            Bool.eq_false_iff.mpr hsub
          exact ⟨b', List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨pruneBagTree c, hsp_c.2 hfb, hb'⟩), hcov'⟩

private theorem toBinChain_mem_subtreeAt {N : Nat} (bag : List (Fin N)) :
    ∀ (cs : List (BinBagTree N)) (c : BinBagTree N) (q : List Bool) (s : BinBagTree N),
      c ∈ cs → c.subtreeAt q = some s →
      ∃ p : List Bool, (toBinChain bag cs).subtreeAt p = some s
  | [], _, _, _, hc, _ => by cases hc
  | [d], c, q, s, hc, hq => by
      rcases List.mem_singleton.mp hc with rfl
      exact ⟨false :: q, hq⟩
  | d :: d' :: cs, c, q, s, hc, hq => by
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact ⟨false :: q, hq⟩
      · obtain ⟨p, hp⟩ := toBinChain_mem_subtreeAt bag (d' :: cs) c q s hmem hq
        exact ⟨true :: p, hp⟩

/-- Every bag appearing in `t.allBags` appears at some subtree path of `toBinBagTree t`. -/
theorem toBinBagTree_exists_subtreeAt_of_mem_allBags {N : Nat} :
    ∀ (t : BagTree N) (b : List (Fin N)),
      b ∈ t.allBags → ∃ p s, (toBinBagTree t).subtreeAt p = some s ∧ s.bag = b
  | .node bag cs, b, hb => by
      rw [BagTree.allBags_node] at hb
      rcases List.mem_cons.mp hb with rfl | hmem
      · refine ⟨[], toBinBagTree (.node b cs), ?_, toBinBagTree_bag (.node b cs)⟩
        cases toBinBagTree (.node b cs) <;> rfl
      · obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hmem
        obtain ⟨q, s, hqs, hbag⟩ := toBinBagTree_exists_subtreeAt_of_mem_allBags c b hbc
        have hmem_bc : toBinBagTree c ∈ cs.map toBinBagTree := List.mem_map.mpr ⟨c, hc, rfl⟩
        obtain ⟨p, hp⟩ := toBinChain_mem_subtreeAt bag (cs.map toBinBagTree)
          (toBinBagTree c) q s hmem_bc hqs
        rw [toBinBagTree, toBinBagTreeList_eq]
        exact ⟨p, s, hp, hbag⟩

/-- Single-bag coverage of any finite vertex list `vs : List (Fin N)` transfers from `t.allBags`
to `(toBinBagTree t).subtreeAt`. -/
theorem toBinBagTree_coversList {N : Nat} (vs : List (Fin N)) (t : BagTree N)
    (hcov : ∃ b ∈ t.allBags, ∀ v ∈ vs, v ∈ b) :
    ∃ p s, (toBinBagTree t).subtreeAt p = some s ∧ ∀ v ∈ vs, v ∈ s.bag := by
  obtain ⟨b, hb, hsub⟩ := hcov
  obtain ⟨p, s, hp, rfl⟩ := toBinBagTree_exists_subtreeAt_of_mem_allBags t b hb
  exact ⟨p, s, hp, hsub⟩

end PNP.BagTreeCompactionCore
