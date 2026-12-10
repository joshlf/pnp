/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LSTSetMultilinearImbalancedCore
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Defs

/-!
# Lopsided `Treebias`, Generalized Dirichlet Principle, & Zero-Weight Imbalance Core

This module formalizes the foundational combinatorial tree-bias framework, Generalized Dirichlet
Principle, and zero-weight relative-rank decay from Nutan Limaye, Srikanth Srinivasan, and
Sébastien Tavenas, *On the Partial Derivative Method Applied to Lopsided Set-Multilinear
Polynomials* (*CCC* 2022, LIPIcs Vol. 234, Art. 32,
`https://doi.org/10.4230/LIPIcs.CCC.2022.32`; ECCC Report TR22-090,
`https://eccc.weizmann.ac.il/report/2022/090/`):

1. **`WTree`, `Pathbias`, `Nodebias`, `Treebias`, `Proposition 8`, & `Proposition 17` (`Section 1`):**
   - Defines rooted `WTree ι` trees, `ValidOn S`, unary-contraction `reduce`, canonical
     child-sorted `Reduced` trees, and an injective parent-sequence encoding bounded by
     `d ^ (3 * d)` (`Lemma 12` canonical tree-count bound `card_allValidCanonicalTreesOn_le`),
     yielding finite-minimum definitions `treeBias` (`Treebias_Δ`) and `nodeBiasDelta`
     (`Nodebias_Δ`) over `ℚ`, together with integer `WTree.natSumVal` and `WTree.natPathBias`.
   - Proves `lst22_prop8_pathBias_eq` (`Proposition 8`) and `lst22_prop17_nodeBias_treeBias_equiv`
     (`Proposition 17`, handling depth-`0` vs depth-`≥ 1` trees explicitly).
2. **Generalized Dirichlet Principle (`Lemma 9`, `Section 2`):**
   - Proves `lst22_lemma9_generalized_dirichlet` over `ℚ` by 2D integer-grid pigeonhole on
     `(Fin (ℓ + 1) × Fin (ℓ + 1))` into `ℓ ^ 2` intervals (`ℓ = t / 2`, `2 ≤ t ≤ 2 * d`),
     producing a nonempty subset `T` with `1 ≤ T.card ≤ t` and `|∑ i ∈ T, α i| ≤ 4 / (t - 1)`.
3. **Zero-Weight Imbalance Decay (`Section 3`):**
   - Generalizes `evalImbalancedRelRank_le_imbalance` and `evalImbalancedRelRank_le_one` to
     arbitrary `WordSig d` weight tuples allowing zero entries (`w j = 0`).

(`SetMultilinFormula` unfolding, `Lemma 12` / `Lemma 13` / `Lemma 14` / `Theorem 3`, greedy-permuted
`IMM` projection `Lemma 7`, optimal depth-3 `Theorem 4`, and higher-depth `Theorem 27` follow in
`PNP.LST22LopsidedOptimalBarrierTheorem`.)
-/

namespace PNP.LST22TreebiasDirichletCore

open scoped BigOperators
open Matrix
open PNP.PartialDerivMatrixRankBounds
open PNP.LSTSetMultilinearImbalancedCore

/-! ## Section 1: `WTree`, `Pathbias`, `Nodebias`, `Treebias`, `Proposition 8`, & `Proposition 17` -/

/-- Rooted, directed tree whose leaves carry labels in `ι`. -/
inductive WTree (ι : Type) where
  | leaf (i : ι)
  | node (children : List (WTree ι))
  deriving Repr

/-- Structural induction principle for `WTree` over child lists. -/
@[elab_as_elim]
theorem WTree.ind {ι : Type} {motive : WTree ι → Prop}
    (leaf : ∀ i, motive (.leaf i))
    (node : ∀ cs, (∀ c ∈ cs, motive c) → motive (.node cs)) :
    ∀ T, motive T
  | .leaf i => leaf i
  | .node cs => node cs (fun c _ => WTree.ind leaf node c)
  termination_by T => sizeOf T
  decreasing_by
    have hmem := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

mutual
  /-- Decidable equality for `WTree ι`. -/
  def WTree.decEq {ι : Type} [DecidableEq ι] : (a b : WTree ι) → Decidable (a = b)
    | .leaf i, .leaf j =>
        if h : i = j then isTrue (by rw [h]) else isFalse (fun heq => h (WTree.leaf.inj heq))
    | .leaf _, .node _ => isFalse (fun h => by cases h)
    | .node _, .leaf _ => isFalse (fun h => by cases h)
    | .node xs, .node ys =>
        match WTree.listDecEq xs ys with
        | isTrue h => isTrue (by rw [h])
        | isFalse hne => isFalse (fun heq => hne (WTree.node.inj heq))

  /-- Decidable equality for `List (WTree ι)`. -/
  def WTree.listDecEq {ι : Type} [DecidableEq ι] :
      (xs ys : List (WTree ι)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | x :: xs, y :: ys =>
        match WTree.decEq x y with
        | isFalse hne => isFalse (fun h => hne (List.cons.inj h).1)
        | isTrue hx =>
            match WTree.listDecEq xs ys with
            | isFalse hne => isFalse (fun h => hne (List.cons.inj h).2)
            | isTrue hxs => isTrue (by rw [hx, hxs])
end

instance {ι : Type} [DecidableEq ι] : DecidableEq (WTree ι) := WTree.decEq

private theorem list_perm_cons_eraseIdx {α : Type*} (cs : List α) {k : Nat} (hk : k < cs.length) :
    cs.Perm (cs[k] :: cs.eraseIdx k) := by
  induction cs generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      cases k with
      | zero => simp
      | succ k' =>
          simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
          exact ((ih (by simp at hk; exact hk)).cons a).trans (List.Perm.swap _ _ _)

/-- Maximum over a `List ℚ`, defaulting to `0` on `[]`. -/
def listMaxQ : List ℚ → ℚ
  | [] => 0
  | a :: as => max a (listMaxQ as)

/-- Every element of `xs` is at most `listMaxQ xs`. -/
theorem le_listMaxQ {xs : List ℚ} {x : ℚ} (hx : x ∈ xs) : x ≤ listMaxQ xs := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
      simp only [listMaxQ]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)

/-- `listMaxQ xs ≤ b` iff `0 ≤ b` and every element of `xs` is at most `b`. -/
theorem listMaxQ_le_iff {xs : List ℚ} {b : ℚ} (hb : 0 ≤ b) :
    listMaxQ xs ≤ b ↔ ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => simp [listMaxQ, hb]
  | cons a as ih =>
      simp only [listMaxQ, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Nonnegativity of `listMaxQ` whenever all entries are nonnegative. -/
theorem listMaxQ_nonneg {xs : List ℚ} (hnn : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listMaxQ xs := by
  induction xs with
  | nil => simp [listMaxQ]
  | cons a as _ =>
      simp only [listMaxQ]
      exact le_trans (hnn a List.mem_cons_self) (le_max_left _ _)

/-- When `xs ≠ []` and all entries are nonnegative, some `x ∈ xs` attains `listMaxQ xs`. -/
theorem exists_mem_eq_listMaxQ_of_nonneg {xs : List ℚ} (hne : xs ≠ [])
    (hnn : ∀ x ∈ xs, 0 ≤ x) : ∃ x ∈ xs, listMaxQ xs = x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a as ih =>
      cases as with
      | nil =>
          refine ⟨a, List.mem_cons_self, ?_⟩
          simp only [listMaxQ]
          exact max_eq_left (hnn a List.mem_cons_self)
      | cons b bs =>
          obtain ⟨y, hy, hy_eq⟩ := ih (by simp) (fun z hz => hnn z (List.mem_cons_of_mem a hz))
          have hstep : listMaxQ (a :: b :: bs) = max a (listMaxQ (b :: bs)) := rfl
          rw [hstep]
          by_cases ha : listMaxQ (b :: bs) ≤ a
          · exact ⟨a, List.mem_cons_self, max_eq_left ha⟩
          · refine ⟨y, List.mem_cons_of_mem a hy, ?_⟩
            rw [max_eq_right (le_of_not_ge ha), hy_eq]

/-- Total node count of a `WTree`. -/
def WTree.treeSize {ι : Type} : WTree ι → Nat
  | .leaf _ => 1
  | .node cs => 1 + (cs.map WTree.treeSize).sum
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Tree size of a leaf is `1`. -/
@[simp] theorem WTree.treeSize_leaf {ι : Type} (i : ι) : (WTree.leaf i).treeSize = 1 := by
  rw [WTree.treeSize]

/-- Tree size of an internal node is `1` plus the sum of children's sizes. -/
@[simp] theorem WTree.treeSize_node {ι : Type} (cs : List (WTree ι)) :
    (WTree.node cs).treeSize = 1 + (cs.map WTree.treeSize).sum := by
  rw [WTree.treeSize]

/-- Child tree has strictly smaller `treeSize` than its parent node. -/
theorem WTree.treeSize_lt_of_mem {ι : Type} {cs : List (WTree ι)} {c : WTree ι} (hc : c ∈ cs) :
    c.treeSize < (WTree.node cs).treeSize := by
  rw [WTree.treeSize_node]
  have hle : c.treeSize ≤ (cs.map WTree.treeSize).sum := by
    induction cs with
    | nil => cases hc
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact Nat.le_add_right _ _
        · exact (ih hmem).trans (Nat.le_add_left _ _)
  omega

/-- Depth of a `WTree`: `0` on a leaf, `max_{c ∈ children} depth c + 1` on internal nodes. -/
def WTree.depth {ι : Type} : WTree ι → Nat
  | .leaf _ => 0
  | .node cs => listMax (cs.map WTree.depth) + 1
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Depth of a leaf is `0`. -/
@[simp] theorem WTree.depth_leaf {ι : Type} (i : ι) : (WTree.leaf i).depth = 0 := by
  rw [WTree.depth]

/-- Depth of an internal node is `1` plus the maximum child depth. -/
@[simp] theorem WTree.depth_node {ι : Type} (cs : List (WTree ι)) :
    (WTree.node cs).depth = listMax (cs.map WTree.depth) + 1 := by
  rw [WTree.depth]

/-- Flat list of leaf labels in left-to-right order. -/
def WTree.leafList {ι : Type} : WTree ι → List ι
  | .leaf i => [i]
  | .node cs => (cs.map WTree.leafList).flatten
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Leaf list of a single leaf is `[i]`. -/
@[simp] theorem WTree.leafList_leaf {ι : Type} (i : ι) : (WTree.leaf i).leafList = [i] := by
  rw [WTree.leafList]

/-- Leaf list of an internal node is the concatenation of its children's leaf lists. -/
@[simp] theorem WTree.leafList_node {ι : Type} (cs : List (WTree ι)) :
    (WTree.node cs).leafList = (cs.map WTree.leafList).flatten := by
  rw [WTree.leafList]

/-- Finset of leaf labels of a `WTree`. -/
def WTree.leafSet {ι : Type} [DecidableEq ι] (T : WTree ι) : Finset ι :=
  T.leafList.toFinset

/-- Structural condition that every internal `node` has at least one child. -/
def WTree.NonEmptyChildren {ι : Type} : WTree ι → Prop
  | .leaf _ => True
  | .node cs => cs ≠ [] ∧ ∀ c ∈ cs, c.NonEmptyChildren
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Every leaf trivially has `NonEmptyChildren`. -/
@[simp] theorem WTree.nonEmptyChildren_leaf {ι : Type} (i : ι) :
    (WTree.leaf i).NonEmptyChildren := by
  rw [WTree.NonEmptyChildren]; trivial

/-- Internal node characterization of `NonEmptyChildren`. -/
@[simp] theorem WTree.nonEmptyChildren_node {ι : Type} (cs : List (WTree ι)) :
    (WTree.node cs).NonEmptyChildren ↔ cs ≠ [] ∧ ∀ c ∈ cs, c.NonEmptyChildren := by
  rw [WTree.NonEmptyChildren]

/-- `T.ValidOn S`: every internal node is nonempty, leaf labels are duplicate-free, and the set
of leaf labels equals `S`. -/
def WTree.ValidOn {ι : Type} [DecidableEq ι] (S : Finset ι) (T : WTree ι) : Prop :=
  T.NonEmptyChildren ∧ T.leafList.Nodup ∧ T.leafList.toFinset = S

/-- `T.Reduced`: every internal `node` has at least `2` children (and inductively for subtrees). -/
def WTree.Reduced {ι : Type} : WTree ι → Prop
  | .leaf _ => True
  | .node cs => 2 ≤ cs.length ∧ ∀ c ∈ cs, c.Reduced
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Every leaf is `Reduced`. -/
@[simp] theorem WTree.reduced_leaf {ι : Type} (i : ι) : (WTree.leaf i).Reduced := by
  rw [WTree.Reduced]; trivial

/-- Internal node characterization of `Reduced` (`2 ≤ cs.length`). -/
@[simp] theorem WTree.reduced_node {ι : Type} (cs : List (WTree ι)) :
    (WTree.node cs).Reduced ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, c.Reduced := by
  rw [WTree.Reduced]

/-- Every `Reduced` tree has `NonEmptyChildren`. -/
theorem WTree.Reduced.nonEmptyChildren {ι : Type} {T : WTree ι} (hR : T.Reduced) :
    T.NonEmptyChildren := by
  induction T using WTree.ind with
  | leaf _ => simp
  | node cs ih =>
      rw [WTree.reduced_node] at hR
      rw [WTree.nonEmptyChildren_node]
      exact ⟨fun h => by simp [h] at hR, fun c hmem => ih c hmem (hR.2 c hmem)⟩

/-- If `T.NonEmptyChildren`, then `T.leafList ≠ []` and `T.leafSet.Nonempty`. -/
theorem WTree.leafList_ne_nil_of_nonEmpty {ι : Type} [DecidableEq ι] {T : WTree ι}
    (h : T.NonEmptyChildren) : T.leafList ≠ [] := by
  induction T using WTree.ind with
  | leaf i => simp
  | node cs ih =>
      rw [WTree.nonEmptyChildren_node] at h
      cases cs with
      | nil => exact absurd rfl h.1
      | cons c cs' =>
          have h1 := ih c List.mem_cons_self (h.2 c List.mem_cons_self)
          simp only [WTree.leafList_node, List.map_cons, List.flatten_cons, ne_eq,
            List.append_eq_nil_iff]
          exact fun hnil => h1 hnil.1

/-- Children of a `ValidOn` node inherit `ValidOn` on their own `leafSet`s, which are nonempty
and pairwise disjoint. -/
theorem WTree.validOn_children {ι : Type} [DecidableEq ι] {S : Finset ι} {cs : List (WTree ι)}
    (hV : (WTree.node cs).ValidOn S) :
    cs ≠ [] ∧
    (∀ c ∈ cs, c.ValidOn c.leafSet ∧ c.leafSet.Nonempty) ∧
    cs.Pairwise (fun a b => Disjoint a.leafSet b.leafSet) ∧
    cs.foldr (fun c acc => c.leafSet ∪ acc) ∅ = S := by
  rcases hV with ⟨hnec, hnd, hset⟩
  rw [WTree.nonEmptyChildren_node] at hnec
  rcases hnec with ⟨hne, hc_ne⟩
  rw [WTree.leafList_node] at hnd hset
  have hnd_flat : (cs.map WTree.leafList).flatten.Nodup := hnd
  have hpw_lists : (cs.map WTree.leafList).Pairwise List.Disjoint :=
    (List.nodup_flatten.mp hnd_flat).2
  have hnd_each : ∀ c ∈ cs, c.leafList.Nodup := fun c hc =>
    (List.nodup_flatten.mp hnd_flat).1 c.leafList (List.mem_map.mpr ⟨c, hc, rfl⟩)
  refine ⟨hne, fun c hc => ⟨⟨hc_ne c hc, hnd_each c hc, rfl⟩, ?_⟩, ?_, ?_⟩
  · have hne_l := WTree.leafList_ne_nil_of_nonEmpty (hc_ne c hc)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne_l
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  · rw [List.pairwise_map] at hpw_lists
    refine List.Pairwise.imp (fun {a b} hab => ?_) hpw_lists
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab (List.mem_toFinset.mp hxa) (List.mem_toFinset.mp hxb)
  · rw [← hset]
    clear hne hc_ne hnd hset hnd_flat hpw_lists hnd_each
    induction cs with
    | nil => simp
    | cons a as ih =>
        simp only [List.foldr_cons, List.map_cons, List.flatten_cons, List.toFinset_append,
          WTree.leafSet]
        congr 1

/-- Sum of `α : ι → ℚ` over all leaf occurrences of `T`. -/
def WTree.sumVal {ι : Type} (α : ι → ℚ) : WTree ι → ℚ
  | .leaf i => α i
  | .node cs => (cs.map (WTree.sumVal α)).sum
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Leaf value `sumVal α (.leaf i) = α i`. -/
@[simp] theorem WTree.sumVal_leaf {ι : Type} (α : ι → ℚ) (i : ι) :
    (WTree.leaf i).sumVal α = α i := by
  rw [WTree.sumVal]

/-- Node value `sumVal α (.node cs)` is the sum of children's values. -/
@[simp] theorem WTree.sumVal_node {ι : Type} (α : ι → ℚ) (cs : List (WTree ι)) :
    (WTree.node cs).sumVal α = (cs.map (WTree.sumVal α)).sum := by
  rw [WTree.sumVal]

/-- `T.sumVal α` equals `(T.leafList.map α).sum`. -/
theorem WTree.sumVal_eq_leafList_sum {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    T.sumVal α = (T.leafList.map α).sum := by
  induction T using WTree.ind with
  | leaf i => simp
  | node cs ih =>
      simp only [WTree.sumVal_node, WTree.leafList_node, List.map_flatten, List.sum_flatten,
        List.map_map]
      congr 1
      exact List.map_congr_left fun c hc => ih c hc

/-- When `T.ValidOn S`, `T.sumVal α = ∑ i ∈ S, α i`. -/
theorem WTree.sumVal_eq_finset_sum {ι : Type} [DecidableEq ι] {S : Finset ι} (α : ι → ℚ)
    {T : WTree ι} (hV : T.ValidOn S) :
    T.sumVal α = ∑ i ∈ S, α i := by
  rw [WTree.sumVal_eq_leafList_sum, ← hV.2.2, List.sum_toFinset _ hV.2.1]

/-- Off-path subtree lists `Offpath(π)` generated by all internal paths `π` of `T`. -/
def WTree.internalOffpaths {ι : Type} : WTree ι → List (List (WTree ι))
  | .leaf _ => []
  | .node cs =>
      let rootOp : List (WTree ι) := cs
      let subOps : List (List (WTree ι)) :=
        (List.finRange cs.length).flatMap fun k =>
          let c := cs[k]
          let others := cs.eraseIdx k.val
          c.internalOffpaths.map fun op => op ++ others
      rootOp :: subOps
  termination_by T => sizeOf T
  decreasing_by
    have hmem := List.getElem_mem k.isLt
    have hsz := List.sizeOf_lt_of_mem hmem
    simp_wf
    omega

/-- A leaf has no internal off-path lists. -/
@[simp] theorem WTree.internalOffpaths_leaf {ι : Type} (i : ι) :
    (WTree.leaf i).internalOffpaths = [] := by
  rw [WTree.internalOffpaths]

/-- Recursive equation for `internalOffpaths` at an internal node. -/
theorem WTree.internalOffpaths_node {ι : Type} (cs : List (WTree ι)) :
    (WTree.node cs).internalOffpaths =
      cs :: (List.finRange cs.length).flatMap fun k =>
        cs[k].internalOffpaths.map fun op => op ++ cs.eraseIdx k.val := by
  conv_lhs => rw [WTree.internalOffpaths]

/-- Bias of a single off-path node list `op` relative to root `T`:
`∑_{v ∈ op} |sumVal α v| - |sumVal α T|`. -/
def WTree.offpathBias {ι : Type} (α : ι → ℚ) (T : WTree ι) (op : List (WTree ι)) : ℚ :=
  (op.map (fun v => |v.sumVal α|)).sum - |T.sumVal α|

/-- **Path bias** of a `WTree` (`Definition 2`): maximum of `offpathBias` over all internal
paths of `T`, and `0` when `T` has depth `0` (`leaf`). -/
def WTree.pathBias {ι : Type} (α : ι → ℚ) (T : WTree ι) : ℚ :=
  listMaxQ (T.internalOffpaths.map (WTree.offpathBias α T))

/-- Sum of `sumVal α` over any off-path list `op ∈ T.internalOffpaths` equals `T.sumVal α`. -/
theorem WTree.offpath_sumVal_eq {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    ∀ op ∈ T.internalOffpaths, (op.map (WTree.sumVal α)).sum = T.sumVal α := by
  induction T using WTree.ind with
  | leaf _ => intro _ h; simp at h
  | node cs ih =>
      intro op hop
      rw [WTree.internalOffpaths_node, List.mem_cons] at hop
      rcases hop with rfl | hsub
      · simp
      · rcases List.mem_flatMap.mp hsub with ⟨k, _, hmem_map⟩
        rcases List.mem_map.mp hmem_map with ⟨op', hop', rfl⟩
        have hck : cs[k] ∈ cs := List.getElem_mem k.isLt
        have hop_sum := ih cs[k] hck op' hop'
        have hsplit : (cs.map (WTree.sumVal α)).sum =
            cs[k].sumVal α + ((cs.eraseIdx k.val).map (WTree.sumVal α)).sum := by
          have hperm := list_perm_cons_eraseIdx cs k.isLt
          simpa using (hperm.map (WTree.sumVal α)).sum_eq
        simp only [List.map_append, List.sum_append, hop_sum, WTree.sumVal_node, hsplit]

/-- Every off-path bias is nonnegative by triangle inequality. -/
theorem WTree.offpathBias_nonneg {ι : Type} (α : ι → ℚ) (T : WTree ι)
    {op : List (WTree ι)} (hop : op ∈ T.internalOffpaths) :
    0 ≤ WTree.offpathBias α T op := by
  unfold WTree.offpathBias
  have hsum := WTree.offpath_sumVal_eq α T op hop
  have htri : |T.sumVal α| ≤ (op.map (fun v => |v.sumVal α|)).sum := by
    rw [← hsum]
    clear hop hsum
    induction op with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
  linarith

/-- `Pathbias α T` is always nonnegative. -/
theorem WTree.pathBias_nonneg {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    0 ≤ T.pathBias α := by
  cases T with
  | leaf _ => simp [WTree.pathBias, listMaxQ]
  | node cs =>
      unfold WTree.pathBias
      have hroot : cs ∈ (WTree.node cs).internalOffpaths := by
        rw [WTree.internalOffpaths_node]; exact List.mem_cons_self
      have hmem : WTree.offpathBias α (.node cs) cs ∈
          ((WTree.node cs).internalOffpaths.map (WTree.offpathBias α (.node cs))) :=
        List.mem_map.mpr ⟨cs, hroot, rfl⟩
      exact (WTree.offpathBias_nonneg α (.node cs) hroot).trans (le_listMaxQ hmem)

/-- **Proposition 8 (`lst22_prop8_pathBias_eq`):**
For any internal node `node cs`, `Pathbias(node cs) = max_{c ∈ cs} Pathbias(c) +
∑_{c ∈ cs} |Sum(c)| - |Sum(node cs)|`. -/
theorem lst22_prop8_pathBias_eq {ι : Type} (α : ι → ℚ) (cs : List (WTree ι)) :
    (WTree.node cs).pathBias α =
      listMaxQ (cs.map (WTree.pathBias α)) +
        (cs.map (fun c => |c.sumVal α|)).sum - |(WTree.node cs).sumVal α| := by
  set S : ℚ := (cs.map (fun c => |c.sumVal α|)).sum
  set R : ℚ := |(WTree.node cs).sumVal α|
  have hroot : cs ∈ (WTree.node cs).internalOffpaths := by
    rw [WTree.internalOffpaths_node]; exact List.mem_cons_self
  have hSR : R ≤ S := by
    have h0 := WTree.offpathBias_nonneg α (.node cs) hroot
    unfold WTree.offpathBias at h0
    linarith
  have hsplit_abs : ∀ k : Fin cs.length,
      S = |cs[k].sumVal α| + ((cs.eraseIdx k.val).map (fun c => |c.sumVal α|)).sum := fun k => by
    have hperm := list_perm_cons_eraseIdx cs k.isLt
    simpa [S] using (hperm.map (fun c => |c.sumVal α|)).sum_eq
  have hmem_le : ∀ op ∈ (WTree.node cs).internalOffpaths,
      WTree.offpathBias α (.node cs) op ≤
        listMaxQ (cs.map (WTree.pathBias α)) + S - R := by
    intro op hop
    rw [WTree.internalOffpaths_node, List.mem_cons] at hop
    rcases hop with hroot_eq | hsub
    · have hmax_nn : 0 ≤ listMaxQ (cs.map (WTree.pathBias α)) :=
        listMaxQ_nonneg fun _ hx => by
          rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
          exact WTree.pathBias_nonneg α c
      unfold WTree.offpathBias
      rw [hroot_eq]
      change S - R ≤ listMaxQ (cs.map (WTree.pathBias α)) + S - R
      linarith
    · rcases List.mem_flatMap.mp hsub with ⟨k, _, hmem_map⟩
      rcases List.mem_map.mp hmem_map with ⟨op', hop', rfl⟩
      have hbias_le : WTree.offpathBias α cs[k] op' ≤ cs[k].pathBias α := by
        unfold WTree.pathBias
        exact le_listMaxQ (List.mem_map.mpr ⟨op', hop', rfl⟩)
      have hpb_le : cs[k].pathBias α ≤ listMaxQ (cs.map (WTree.pathBias α)) :=
        le_listMaxQ (List.mem_map.mpr ⟨cs[k], List.getElem_mem k.isLt, rfl⟩)
      unfold WTree.offpathBias at hbias_le ⊢
      simp only [List.map_append, List.sum_append]
      rw [hsplit_abs k]
      change (op'.map (fun v => |v.sumVal α|)).sum +
          ((cs.eraseIdx k.val).map (fun v => |v.sumVal α|)).sum - R ≤ _
      linarith
  have hle : (WTree.node cs).pathBias α ≤ listMaxQ (cs.map (WTree.pathBias α)) + S - R := by
    conv_lhs => unfold WTree.pathBias
    have hmax_nn : 0 ≤ listMaxQ (cs.map (WTree.pathBias α)) :=
      listMaxQ_nonneg fun _ hx => by
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        exact WTree.pathBias_nonneg α c
    have hbound_nn : 0 ≤ listMaxQ (cs.map (WTree.pathBias α)) + S - R := by linarith
    refine (listMaxQ_le_iff hbound_nn).mpr ?_
    intro y hy
    rcases List.mem_map.mp hy with ⟨op, hop, rfl⟩
    exact hmem_le op hop
  have hge : listMaxQ (cs.map (WTree.pathBias α)) + S - R ≤ (WTree.node cs).pathBias α := by
    by_cases hcs : cs = []
    · subst hcs
      simp [S, R, WTree.pathBias, WTree.internalOffpaths_node, WTree.offpathBias, listMaxQ]
    · have hmap_ne : cs.map (WTree.pathBias α) ≠ [] := by
        cases cs with | nil => exact absurd rfl hcs | cons _ _ => simp
      obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_eq_listMaxQ_of_nonneg
        hmap_ne (fun z hz => by
          rcases List.mem_map.mp hz with ⟨c, _, rfl⟩
          exact WTree.pathBias_nonneg α c)
      rcases List.mem_map.mp hy_mem with ⟨c, hc_mem, rfl⟩
      obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem.mp hc_mem
      let kf : Fin cs.length := ⟨k, hk_eq.1⟩
      have hck : cs[kf] = c := hk_eq.2
      rw [hy_eq]
      cases hc_ops : c.internalOffpaths with
      | nil =>
          have hpb0 : c.pathBias α = 0 := by simp [WTree.pathBias, hc_ops, listMaxQ]
          rw [hpb0, zero_add]
          unfold WTree.pathBias
          exact le_listMaxQ (List.mem_map.mpr ⟨cs, hroot, rfl⟩)
      | cons op0 ops =>
          have hmap_ops : (c.internalOffpaths.map (WTree.offpathBias α c)) ≠ [] := by
            rw [hc_ops]; simp
          obtain ⟨z, hz_mem, hz_eq⟩ := exists_mem_eq_listMaxQ_of_nonneg
            hmap_ops (fun w hw => by
              rcases List.mem_map.mp hw with ⟨op', hop', rfl⟩
              exact WTree.offpathBias_nonneg α c hop')
          rcases List.mem_map.mp hz_mem with ⟨op', hop', rfl⟩
          have hc_pb : c.pathBias α = WTree.offpathBias α c op' := by
            unfold WTree.pathBias
            exact hz_eq
          have hop_in : op' ++ cs.eraseIdx kf.val ∈ (WTree.node cs).internalOffpaths := by
            rw [WTree.internalOffpaths_node, List.mem_cons]
            refine Or.inr (List.mem_flatMap.mpr ⟨kf, List.mem_finRange _, ?_⟩)
            rw [hck]
            exact List.mem_map.mpr ⟨op', hop', rfl⟩
          have hle_max : WTree.offpathBias α (.node cs) (op' ++ cs.eraseIdx kf.val) ≤
              (WTree.node cs).pathBias α := by
            unfold WTree.pathBias
            exact le_listMaxQ (List.mem_map.mpr ⟨_, hop_in, rfl⟩)
          rw [hc_pb]
          unfold WTree.offpathBias at hle_max ⊢
          simp only [List.map_append, List.sum_append] at hle_max
          have hsp := hsplit_abs kf
          rw [hck] at hsp
          change (op'.map (fun v => |v.sumVal α|)).sum - |c.sumVal α| + S - R ≤ _
          linarith
  exact le_antisymm hle hge

/-- **Node bias** of a `WTree` (`Definition 16`): maximum over all internal nodes `v` of
`∑_{u child of v} |Sum(u)|`, and `0` on a single leaf. -/
def WTree.nodeBias {ι : Type} (α : ι → ℚ) : WTree ι → ℚ
  | .leaf _ => 0
  | .node cs => max ((cs.map (fun c => |c.sumVal α|)).sum) (listMaxQ (cs.map (WTree.nodeBias α)))
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Node bias of a leaf is `0`. -/
@[simp] theorem WTree.nodeBias_leaf {ι : Type} (α : ι → ℚ) (i : ι) :
    (WTree.leaf i).nodeBias α = 0 := by
  rw [WTree.nodeBias]

/-- Recursive equation for `nodeBias` at an internal node. -/
@[simp] theorem WTree.nodeBias_node {ι : Type} (α : ι → ℚ) (cs : List (WTree ι)) :
    (WTree.node cs).nodeBias α =
      max ((cs.map (fun c => |c.sumVal α|)).sum) (listMaxQ (cs.map (WTree.nodeBias α))) := by
  rw [WTree.nodeBias]

/-- `Nodebias α T` is always nonnegative. -/
theorem WTree.nodeBias_nonneg {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    0 ≤ T.nodeBias α := by
  cases T with
  | leaf _ => simp
  | node cs =>
      rw [WTree.nodeBias_node]
      refine le_max_of_le_left ?_
      induction cs with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (abs_nonneg _) ih

private theorem list_sum_abs_nonneg {ι : Type} (α : ι → ℚ) (cs : List (WTree ι)) :
    0 ≤ (cs.map (fun c => |c.sumVal α|)).sum := by
  induction cs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (abs_nonneg _) ih

private theorem list_abs_le_sum_abs {ι : Type} (α : ι → ℚ) {cs : List (WTree ι)} {c : WTree ι}
    (hc : c ∈ cs) : |c.sumVal α| ≤ (cs.map (fun v => |v.sumVal α|)).sum := by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact le_add_of_nonneg_right (list_sum_abs_nonneg α as)
      · exact (ih hmem).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- Helper: `Nodebias α T ≤ Pathbias α T + |Sum(T)|` for every `WTree`. -/
theorem WTree.nodeBias_le_pathBias_add_abs {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    T.nodeBias α ≤ T.pathBias α + |T.sumVal α| := by
  induction T using WTree.ind with
  | leaf i => simp [WTree.pathBias, listMaxQ]
  | node cs ih =>
      rw [lst22_prop8_pathBias_eq, WTree.nodeBias_node]
      refine max_le ?_ ?_
      · have hmax_nn : 0 ≤ listMaxQ (cs.map (WTree.pathBias α)) :=
          listMaxQ_nonneg fun _ hx => by
            rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
            exact WTree.pathBias_nonneg α c
        linarith
      · refine (listMaxQ_le_iff ?_).mpr ?_
        · have hmax_nn : 0 ≤ listMaxQ (cs.map (WTree.pathBias α)) :=
            listMaxQ_nonneg fun _ hx => by
              rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
              exact WTree.pathBias_nonneg α c
          have hS_nn := list_sum_abs_nonneg α cs
          linarith
        · intro y hy
          rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
          have h1 := ih c hc
          have hpb : c.pathBias α ≤ listMaxQ (cs.map (WTree.pathBias α)) :=
            le_listMaxQ (List.mem_map.mpr ⟨c, hc, rfl⟩)
          have hsum_le := list_abs_le_sum_abs α hc
          linarith

/-- Helper: `Pathbias α T + |Sum(T)| ≤ T.depth * Nodebias α T` whenever `1 ≤ T.depth`. -/
theorem WTree.pathBias_add_abs_le_depth_mul_nodeBias {ι : Type} (α : ι → ℚ) :
    ∀ T : WTree ι, 1 ≤ T.depth → T.pathBias α + |T.sumVal α| ≤ (T.depth : ℚ) * T.nodeBias α := by
  intro T
  induction T using WTree.ind with
  | leaf _ => intro h; simp at h
  | node cs ih =>
      intro _
      rw [lst22_prop8_pathBias_eq]
      set S : ℚ := (cs.map (fun c => |c.sumVal α|)).sum
      have hnb_S : S ≤ (WTree.node cs).nodeBias α := by
        rw [WTree.nodeBias_node]; exact le_max_left _ _
      have hnb_c : ∀ c ∈ cs, c.nodeBias α ≤ (WTree.node cs).nodeBias α := fun c hc => by
        rw [WTree.nodeBias_node]
        exact (le_listMaxQ (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans (le_max_right _ _)
      have hmax_le : listMaxQ (cs.map (WTree.pathBias α)) ≤
          ((listMax (cs.map WTree.depth) : ℚ) * (WTree.node cs).nodeBias α) := by
        refine (listMaxQ_le_iff (mul_nonneg (Nat.cast_nonneg _) (WTree.nodeBias_nonneg α _))).mpr ?_
        intro y hy
        rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
        by_cases hcd : c.depth = 0
        · cases c with
          | leaf i =>
              simp only [WTree.pathBias, WTree.internalOffpaths_leaf, List.map_nil, listMaxQ]
              exact mul_nonneg (Nat.cast_nonneg _) (WTree.nodeBias_nonneg α _)
          | node cs' => simp at hcd
        · have hc1 : 1 ≤ c.depth := Nat.pos_of_ne_zero hcd
          have hih := ih c hc hc1
          have hdep : c.depth ≤ listMax (cs.map WTree.depth) :=
            le_listMax (List.mem_map.mpr ⟨c, hc, rfl⟩)
          have hdep_q : (c.depth : ℚ) ≤ (listMax (cs.map WTree.depth) : ℚ) := by
            exact_mod_cast hdep
          calc c.pathBias α ≤ c.pathBias α + |c.sumVal α| := le_add_of_nonneg_right (abs_nonneg _)
            _ ≤ (c.depth : ℚ) * c.nodeBias α := hih
            _ ≤ (listMax (cs.map WTree.depth) : ℚ) * (WTree.node cs).nodeBias α :=
                mul_le_mul hdep_q (hnb_c c hc) (WTree.nodeBias_nonneg α c) (Nat.cast_nonneg _)
      have hdep_eq : ((WTree.node cs).depth : ℚ) = (listMax (cs.map WTree.depth) : ℚ) + 1 := by
        simp [WTree.depth_node]
      rw [hdep_eq, add_mul, one_mul]
      linarith

/-- **Proposition 17 (`lst22_prop17_tree_nodeBias_equiv`, tree level):**
For every `WTree` of depth `1 ≤ T.depth ≤ Δ`,
`Nodebias α T ≤ Pathbias α T + |Sum(T)| ≤ Δ * Nodebias α T`. -/
theorem lst22_prop17_tree_nodeBias_equiv {ι : Type} (α : ι → ℚ) {T : WTree ι} {Δ : Nat}
    (hdep1 : 1 ≤ T.depth) (hdepΔ : T.depth ≤ Δ) :
    T.nodeBias α ≤ T.pathBias α + |T.sumVal α| ∧
      T.pathBias α + |T.sumVal α| ≤ (Δ : ℚ) * T.nodeBias α := by
  refine ⟨T.nodeBias_le_pathBias_add_abs α, ?_⟩
  refine (T.pathBias_add_abs_le_depth_mul_nodeBias α hdep1).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdepΔ) (WTree.nodeBias_nonneg α T)

/-- Contract unary internal nodes (`node [c] ↦ c`) recursively without increasing depth,
`pathBias`, or `nodeBias`. -/
def WTree.reduce {ι : Type} : WTree ι → WTree ι
  | .leaf i => .leaf i
  | .node cs =>
      match cs.map WTree.reduce with
      | [c] => c
      | cs' => .node cs'
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Unary reduction leaves a leaf unchanged. -/
@[simp] theorem WTree.reduce_leaf {ι : Type} (i : ι) : (WTree.leaf i).reduce = .leaf i := by
  rw [WTree.reduce]

/-- Unary reduction at an internal node contracts `[c]` to `c`. -/
theorem WTree.reduce_node {ι : Type} (cs : List (WTree ι)) :
    (WTree.node cs).reduce = match cs.map WTree.reduce with | [c] => c | cs' => .node cs' := by
  conv_lhs => rw [WTree.reduce]

/-- `T.reduce` preserves `leafList`. -/
theorem WTree.reduce_leafList {ι : Type} (T : WTree ι) : T.reduce.leafList = T.leafList := by
  induction T using WTree.ind with
  | leaf i => simp
  | node cs ih =>
      rw [WTree.reduce_node]
      have hmap : (cs.map WTree.reduce).map WTree.leafList = cs.map WTree.leafList := by
        rw [List.map_map]
        exact List.map_congr_left fun c hc => ih c hc
      cases hcs : cs.map WTree.reduce with
      | nil => simp [← hmap, hcs]
      | cons c cs' =>
          cases cs' with
          | nil =>
              have h1 : (cs.map WTree.leafList).flatten = c.leafList := by
                rw [← hmap, hcs]; simp
              simp [h1]
          | cons c2 cs'' =>
              simp only [WTree.leafList_node]
              rw [← hmap, hcs]

/-- If `T.NonEmptyChildren`, then `T.reduce.Reduced`. -/
theorem WTree.reduce_reduced {ι : Type} {T : WTree ι} (hne : T.NonEmptyChildren) :
    T.reduce.Reduced := by
  induction T using WTree.ind with
  | leaf _ => simp
  | node cs ih =>
      rw [WTree.nonEmptyChildren_node] at hne
      rcases hne with ⟨hcs_ne, hc_ne⟩
      rw [WTree.reduce_node]
      have hrc : ∀ c ∈ cs.map WTree.reduce, c.Reduced := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨orig, horig, rfl⟩
        exact ih orig horig (hc_ne orig horig)
      cases hcs : cs.map WTree.reduce with
      | nil =>
          exfalso; apply hcs_ne
          cases cs with
          | nil => rfl
          | cons _ _ => simp at hcs
      | cons c cs' =>
          cases cs' with
          | nil => exact hrc c (by rw [hcs]; simp)
          | cons c2 cs'' =>
              rw [WTree.reduced_node]
              exact ⟨by simp, fun x hx => hrc x (by rw [hcs]; exact hx)⟩

/-- `T.reduce` preserves `ValidOn S`. -/
theorem WTree.reduce_validOn {ι : Type} [DecidableEq ι] {S : Finset ι} {T : WTree ι}
    (hV : T.ValidOn S) : T.reduce.ValidOn S :=
  ⟨(WTree.reduce_reduced hV.1).nonEmptyChildren, by rw [WTree.reduce_leafList]; exact hV.2.1,
    by rw [WTree.reduce_leafList]; exact hV.2.2⟩

/-- `T.reduce.depth ≤ T.depth`. -/
theorem WTree.reduce_depth_le {ι : Type} (T : WTree ι) : T.reduce.depth ≤ T.depth := by
  induction T using WTree.ind with
  | leaf _ => simp
  | node cs ih =>
      rw [WTree.reduce_node]
      have hmap : listMax ((cs.map WTree.reduce).map WTree.depth) ≤ listMax (cs.map WTree.depth) := by
        rw [listMax_le_iff]
        intro d hd
        rcases List.mem_map.mp hd with ⟨c', hc', rfl⟩
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        exact (ih c hc).trans (le_listMax (List.mem_map.mpr ⟨c, hc, rfl⟩))
      cases hcs : cs.map WTree.reduce with
      | nil =>
          have hcs0 : cs = [] := by cases cs with | nil => rfl | cons _ _ => simp at hcs
          subst hcs0; simp [WTree.depth_node]
      | cons c cs' =>
          cases cs' with
          | nil =>
              have hle : c.depth ≤ listMax (cs.map WTree.depth) := by
                have h1 : c.depth ≤ listMax ((cs.map WTree.reduce).map WTree.depth) := by
                  rw [hcs]; simp [listMax]
                exact h1.trans hmap
              simp only [WTree.depth_node]; omega
          | cons c2 cs'' =>
              simp only [WTree.depth_node]
              rw [hcs] at hmap
              omega

/-- `T.reduce.sumVal α = T.sumVal α`. -/
theorem WTree.reduce_sumVal {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    T.reduce.sumVal α = T.sumVal α := by
  rw [WTree.sumVal_eq_leafList_sum, WTree.sumVal_eq_leafList_sum, WTree.reduce_leafList]

/-- `T.reduce` preserves `pathBias` identically. -/
theorem WTree.reduce_pathBias {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    T.reduce.pathBias α = T.pathBias α := by
  induction T using WTree.ind with
  | leaf _ => simp
  | node cs ih =>
      rw [WTree.reduce_node]
      have hsum_eq : (cs.map (fun c => |c.sumVal α|)).sum =
          ((cs.map WTree.reduce).map (fun c => |c.sumVal α|)).sum := by
        rw [List.map_map]
        congr 1
        exact List.map_congr_left fun c _ => congrArg abs (WTree.reduce_sumVal α c).symm
      have hmax_eq : listMaxQ ((cs.map WTree.reduce).map (WTree.pathBias α)) =
          listMaxQ (cs.map (WTree.pathBias α)) := by
        rw [List.map_map]
        congr 1
        exact List.map_congr_left fun c hc => ih c hc
      cases hcs : cs.map WTree.reduce with
      | nil =>
          have hcs0 : cs = [] := by cases cs with | nil => rfl | cons _ _ => simp at hcs
          subst hcs0; simp [WTree.pathBias, WTree.internalOffpaths_node, listMaxQ]
      | cons c cs' =>
          cases cs' with
          | nil =>
              have h1c : cs.length = 1 := by
                have := congrArg List.length hcs; simp at this; exact this
              rcases List.length_eq_one_iff.mp h1c with ⟨orig, rfl⟩
              simp only [List.map_cons, List.map_nil] at hcs
              have hc_eq : c = orig.reduce := (List.cons.inj hcs).1.symm
              rw [hc_eq, ih orig List.mem_cons_self, lst22_prop8_pathBias_eq]
              simp [listMaxQ, max_eq_left (WTree.pathBias_nonneg α orig)]
          | cons c2 cs'' =>
              rw [lst22_prop8_pathBias_eq, lst22_prop8_pathBias_eq]
              have hroot : (WTree.node (c :: c2 :: cs'')).sumVal α = (WTree.node cs).sumVal α := by
                rw [WTree.sumVal_node, WTree.sumVal_node, ← hcs, List.map_map]
                congr 1
                exact List.map_congr_left fun x _ => WTree.reduce_sumVal α x
              rw [hcs] at hmax_eq hsum_eq
              rw [hmax_eq, ← hsum_eq, hroot]

/-- `T.reduce.nodeBias α ≤ T.nodeBias α`. -/
theorem WTree.reduce_nodeBias_le {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    T.reduce.nodeBias α ≤ T.nodeBias α := by
  induction T using WTree.ind with
  | leaf _ => simp
  | node cs ih =>
      rw [WTree.reduce_node]
      have hmax_le : listMaxQ ((cs.map WTree.reduce).map (WTree.nodeBias α)) ≤
          listMaxQ (cs.map (WTree.nodeBias α)) := by
        refine (listMaxQ_le_iff (listMaxQ_nonneg fun _ hx => by
          rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact WTree.nodeBias_nonneg α c)).mpr ?_
        intro y hy
        rcases List.mem_map.mp hy with ⟨c', hc', rfl⟩
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        exact (ih c hc).trans (le_listMaxQ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      cases hcs : cs.map WTree.reduce with
      | nil =>
          have hcs0 : cs = [] := by cases cs with | nil => rfl | cons _ _ => simp at hcs
          subst hcs0; simp
      | cons c cs' =>
          cases cs' with
          | nil =>
              have hc_mem : c ∈ cs.map WTree.reduce := by rw [hcs]; simp
              exact (le_listMaxQ (List.mem_map.mpr ⟨c, hc_mem, rfl⟩)).trans
                (hmax_le.trans (by rw [WTree.nodeBias_node]; exact le_max_right _ _))
          | cons c2 cs'' =>
              rw [WTree.nodeBias_node, WTree.nodeBias_node]
              have hsum_eq : ((c :: c2 :: cs'').map (fun x => |x.sumVal α|)).sum =
                  (cs.map (fun x => |x.sumVal α|)).sum := by
                rw [← hcs, List.map_map]
                congr 1
                exact List.map_congr_left fun x _ => congrArg abs (WTree.reduce_sumVal α x)
              rw [hcs] at hmax_le
              exact max_le (hsum_eq ▸ le_max_left _ _) (hmax_le.trans (le_max_right _ _))

/-- Minimum leaf index of a `WTree (Fin d)`. -/
def WTree.minLeaf {d : Nat} (hd : 0 < d) (T : WTree (Fin d)) : Fin d :=
  match T.leafList with
  | [] => ⟨0, hd⟩
  | x :: xs => xs.foldl min x

private theorem foldl_min_mem {α : Type} [LinearOrder α] (x : α) (xs : List α) :
    xs.foldl min x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp (ih (min x y)) with h | h
      · rw [h]
        rcases le_total x y with hxy | hxy
        · rw [min_eq_left hxy]; exact List.mem_cons_self
        · rw [min_eq_right hxy]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

private theorem foldl_min_le {α : Type} [LinearOrder α] (x : α) (xs : List α) :
    ∀ z ∈ x :: xs, xs.foldl min x ≤ z := by
  induction xs generalizing x with
  | nil => intro z hz; simp at hz; subst hz; rfl
  | cons y ys ih =>
      intro z hz
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hz with hz | hmem
      · rw [hz]
        exact (ih (min x y) (min x y) List.mem_cons_self).trans (min_le_left _ _)
      · rcases List.mem_cons.mp hmem with hy | hys
        · rw [hy]
          exact (ih (min x y) (min x y) List.mem_cons_self).trans (min_le_right _ _)
        · exact ih (min x y) z (List.mem_cons_of_mem _ hys)

/-- For a tree with `NonEmptyChildren`, `T.minLeaf hd ∈ T.leafSet` and is minimal in `T.leafSet`. -/
theorem WTree.minLeaf_spec {d : Nat} (hd : 0 < d) {T : WTree (Fin d)} (hne : T.NonEmptyChildren) :
    T.minLeaf hd ∈ T.leafSet ∧ ∀ x ∈ T.leafSet, T.minLeaf hd ≤ x := by
  have hll := WTree.leafList_ne_nil_of_nonEmpty hne
  unfold WTree.minLeaf WTree.leafSet
  cases hl : T.leafList with
  | nil => exact absurd hl hll
  | cons x xs =>
      refine ⟨List.mem_toFinset.mpr (foldl_min_mem x xs), fun z hz =>
        foldl_min_le x xs z (List.mem_toFinset.mp hz)⟩

/-- Strict child-ordering predicate: every internal node's children are strictly ordered by
`minLeaf`. -/
def WTree.Sorted {d : Nat} (hd : 0 < d) : WTree (Fin d) → Prop
  | .leaf _ => True
  | .node cs => (cs.map (WTree.minLeaf hd)).Pairwise (· < ·) ∧ ∀ c ∈ cs, c.Sorted hd
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Every leaf is `Sorted`. -/
@[simp] theorem WTree.sorted_leaf {d : Nat} (hd : 0 < d) (i : Fin d) :
    (WTree.leaf i).Sorted hd := by
  rw [WTree.Sorted]; trivial

/-- Internal node characterization of `Sorted` by `minLeaf`. -/
@[simp] theorem WTree.sorted_node {d : Nat} (hd : 0 < d) (cs : List (WTree (Fin d))) :
    (WTree.node cs).Sorted hd ↔
      (cs.map (WTree.minLeaf hd)).Pairwise (· < ·) ∧ ∀ c ∈ cs, c.Sorted hd := by
  rw [WTree.Sorted]

/-- Canonicalize a `WTree (Fin d)` by sorting every internal node's children by `minLeaf`. -/
def WTree.canonicalize {d : Nat} (hd : 0 < d) : WTree (Fin d) → WTree (Fin d)
  | .leaf i => .leaf i
  | .node cs =>
      .node ((cs.map (WTree.canonicalize hd)).mergeSort
        (fun a b => decide (a.minLeaf hd ≤ b.minLeaf hd)))
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Canonicalization leaves a leaf unchanged. -/
@[simp] theorem WTree.canonicalize_leaf {d : Nat} (hd : 0 < d) (i : Fin d) :
    (WTree.leaf i).canonicalize hd = .leaf i := by
  rw [WTree.canonicalize]

/-- Recursive equation for `canonicalize` at an internal node. -/
theorem WTree.canonicalize_node {d : Nat} (hd : 0 < d) (cs : List (WTree (Fin d))) :
    (WTree.node cs).canonicalize hd =
      .node ((cs.map (WTree.canonicalize hd)).mergeSort
        (fun a b => decide (a.minLeaf hd ≤ b.minLeaf hd))) := by
  conv_lhs => rw [WTree.canonicalize]

/-- `(T.canonicalize hd).leafList` is a permutation of `T.leafList`. -/
theorem WTree.canonicalize_leafList_perm {d : Nat} (hd : 0 < d) (T : WTree (Fin d)) :
    (T.canonicalize hd).leafList.Perm T.leafList := by
  induction T using WTree.ind with
  | leaf i => simp
  | node cs ih =>
      rw [WTree.canonicalize_node, WTree.leafList_node, WTree.leafList_node]
      have hperm : ((cs.map (WTree.canonicalize hd)).mergeSort
          (fun a b => decide (a.minLeaf hd ≤ b.minLeaf hd))).Perm
          (cs.map (WTree.canonicalize hd)) := List.mergeSort_perm _ _
      refine (List.Perm.flatten (hperm.map WTree.leafList)).trans ?_
      rw [List.map_map]
      clear hperm
      induction cs with
      | nil => simp
      | cons a as iha =>
          simp only [List.map_cons, List.flatten_cons]
          exact List.Perm.append (ih a List.mem_cons_self)
            (iha fun c hc => ih c (List.mem_cons_of_mem a hc))

private theorem list_pairwise_of_perm_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ {a b}, R a b → R b a) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Perm l₁ → l₂.Pairwise R := by
  intro l₁ l₂ hp hperm
  induction hperm with
  | nil => exact .nil
  | cons x h ih =>
      rw [List.pairwise_cons] at hp ⊢
      exact ⟨fun b hb => hp.1 b (h.mem_iff.mp hb), ih hp.2⟩
  | swap x y l =>
      rw [List.pairwise_cons] at hp
      rcases hp with ⟨h1, hp2⟩
      rw [List.pairwise_cons] at hp2
      rcases hp2 with ⟨h2, hl⟩
      refine List.pairwise_cons.mpr
        ⟨?_, List.pairwise_cons.mpr ⟨fun c hc => h1 c (List.mem_cons_of_mem y hc), hl⟩⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hsymm (h1 y List.mem_cons_self)
      · exact h2 c hc'
  | trans _ _ ih₁₂ ih₂₃ =>
      exact ih₁₂ (ih₂₃ hp)

/-- `T.canonicalize` preserves `leafSet`. -/
theorem WTree.canonicalize_leafSet {d : Nat} (hd : 0 < d) (T : WTree (Fin d)) :
    (T.canonicalize hd).leafSet = T.leafSet := by
  ext x
  simp only [WTree.leafSet, List.mem_toFinset]
  exact (WTree.canonicalize_leafList_perm hd T).mem_iff

/-- `T.canonicalize` preserves `ValidOn S`, `Reduced`, `depth`, `pathBias`, `nodeBias`, and
establishes `Sorted hd`. -/
theorem WTree.canonicalize_spec {d : Nat} (hd : 0 < d) {S : Finset (Fin d)} (α : Fin d → ℚ)
    {T : WTree (Fin d)} (hV : T.ValidOn S) (hR : T.Reduced) :
    (T.canonicalize hd).ValidOn S ∧ (T.canonicalize hd).Reduced ∧ (T.canonicalize hd).Sorted hd ∧
      (T.canonicalize hd).depth = T.depth ∧
      (T.canonicalize hd).pathBias α = T.pathBias α ∧
      (T.canonicalize hd).nodeBias α = T.nodeBias α := by
  induction T using WTree.ind generalizing S with
  | leaf i =>
      simpa using hV
  | node cs ih =>
      rw [WTree.canonicalize_node]
      obtain ⟨hne, hc_v, hpw, _⟩ := WTree.validOn_children hV
      rw [WTree.reduced_node] at hR
      rcases hR with ⟨hcs_len, hcs_R⟩
      let cs1 := cs.map (WTree.canonicalize hd)
      let cs2 := cs1.mergeSort (fun a b => decide (a.minLeaf hd ≤ b.minLeaf hd))
      have hperm : cs2.Perm cs1 := List.mergeSort_perm _ _
      have hih : ∀ c ∈ cs,
          (c.canonicalize hd).ValidOn c.leafSet ∧ (c.canonicalize hd).Reduced ∧
          (c.canonicalize hd).Sorted hd ∧ (c.canonicalize hd).depth = c.depth ∧
          (c.canonicalize hd).pathBias α = c.pathBias α ∧
          (c.canonicalize hd).nodeBias α = c.nodeBias α := fun c hc =>
        ih c hc (hc_v c hc).1 (hcs_R c hc)
      have hcs1_v : ∀ c' ∈ cs1, c'.ValidOn c'.leafSet ∧ c'.leafSet.Nonempty := by
        intro c' hc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        rw [WTree.canonicalize_leafSet]
        exact ⟨(hih c hc).1, (hc_v c hc).2⟩
      have hcs2_v : ∀ c' ∈ cs2, c'.ValidOn c'.leafSet ∧ c'.leafSet.Nonempty := fun c' hc' =>
        hcs1_v c' (hperm.mem_iff.mp hc')
      have hcs1_pw : cs1.Pairwise (fun a b => Disjoint a.leafSet b.leafSet) := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp (fun {a b} hab => ?_) hpw
        rwa [WTree.canonicalize_leafSet, WTree.canonicalize_leafSet]
      have hcs2_pw : cs2.Pairwise (fun a b => Disjoint a.leafSet b.leafSet) :=
        list_pairwise_of_perm_symm (fun hab => hab.symm) hcs1_pw hperm
      have hV2 : (WTree.node cs2).ValidOn S := by
        have hperm_ll := WTree.canonicalize_leafList_perm hd (WTree.node cs)
        rw [WTree.canonicalize_node] at hperm_ll
        refine ⟨?_, hperm_ll.nodup_iff.mpr hV.2.1, ?_⟩
        · rw [WTree.nonEmptyChildren_node]
          refine ⟨fun h => ?_, fun c' hc' => (hcs2_v c' hc').1.1⟩
          have := hperm.length_eq
          simp [cs1] at this
          rw [h] at this
          exact hne (List.eq_nil_of_length_eq_zero this.symm)
        · ext x
          rw [← hV.2.2]
          simp only [List.mem_toFinset]
          exact hperm_ll.mem_iff
      have hR2 : (WTree.node cs2).Reduced := by
        rw [WTree.reduced_node]
        refine ⟨by have := hperm.length_eq; simp [cs1] at this; omega, fun c' hc' => ?_⟩
        rcases List.mem_map.mp (hperm.mem_iff.mp hc') with ⟨c, hc, rfl⟩
        exact (hih c hc).2.1
      have hsorted_le : cs2.Pairwise (fun a b => a.minLeaf hd ≤ b.minLeaf hd) := by
        have hms := List.pairwise_mergeSort (l := cs1)
          (le := fun a b => decide (a.minLeaf hd ≤ b.minLeaf hd))
          (fun _ _ _ => by simp only [decide_eq_true_eq]; exact le_trans)
          (fun a b => by
            rcases le_total (a.minLeaf hd) (b.minLeaf hd) with h | h <;> simp [h])
        exact List.Pairwise.imp (fun {a b} h => of_decide_eq_true h) hms
      have hS2 : (WTree.node cs2).Sorted hd := by
        rw [WTree.sorted_node]
        refine ⟨?_, fun c' hc' => ?_⟩
        · rw [List.pairwise_map]
          refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
          have hle_ij : cs2[i].minLeaf hd ≤ cs2[j].minLeaf hd :=
            List.pairwise_iff_getElem.mp hsorted_le i j hi hj hij
          have hdisj_ij : Disjoint cs2[i].leafSet cs2[j].leafSet :=
            List.pairwise_iff_getElem.mp hcs2_pw i j hi hj hij
          have ha_mem := (WTree.minLeaf_spec hd (hcs2_v cs2[i] (List.getElem_mem hi)).1.1).1
          have hb_mem := (WTree.minLeaf_spec hd (hcs2_v cs2[j] (List.getElem_mem hj)).1.1).1
          have hne_ab : cs2[i].minLeaf hd ≠ cs2[j].minLeaf hd := fun heq =>
            Finset.disjoint_left.mp hdisj_ij ha_mem (heq ▸ hb_mem)
          exact lt_of_le_of_ne hle_ij hne_ab
        · rcases List.mem_map.mp (hperm.mem_iff.mp hc') with ⟨c, hc, rfl⟩
          exact (hih c hc).2.2.1
      have hdep_eq : (WTree.node cs2).depth = (WTree.node cs).depth := by
        simp only [WTree.depth_node]
        congr 1
        have hmap_eq : cs1.map WTree.depth = cs.map WTree.depth := by
          rw [List.map_map]
          exact List.map_congr_left fun c hc => (hih c hc).2.2.2.1
        have hp_d : (cs2.map WTree.depth).Perm (cs.map WTree.depth) :=
          (hperm.map WTree.depth).trans (by rw [hmap_eq])
        exact le_antisymm
          (listMax_le_iff.mpr fun x hx => le_listMax (hp_d.mem_iff.mp hx))
          (listMax_le_iff.mpr fun x hx => le_listMax (hp_d.mem_iff.mpr hx))
      have hsum_c : ∀ c ∈ cs, (c.canonicalize hd).sumVal α = c.sumVal α := fun c _ => by
        rw [WTree.sumVal_eq_leafList_sum, WTree.sumVal_eq_leafList_sum]
        exact ((WTree.canonicalize_leafList_perm hd c).map α).sum_eq
      have hsum_root : (WTree.node cs2).sumVal α = (WTree.node cs).sumVal α := by
        rw [WTree.sumVal_node, WTree.sumVal_node, (hperm.map (WTree.sumVal α)).sum_eq,
          List.map_map]
        congr 1
        exact List.map_congr_left fun c hc => hsum_c c hc
      have hsum_abs_eq : (cs2.map (fun x => |x.sumVal α|)).sum =
          (cs.map (fun x => |x.sumVal α|)).sum := by
        rw [(hperm.map (fun x => |x.sumVal α|)).sum_eq, List.map_map]
        congr 1
        exact List.map_congr_left fun c hc => congrArg abs (hsum_c c hc)
      have hpb_eq : (WTree.node cs2).pathBias α = (WTree.node cs).pathBias α := by
        rw [lst22_prop8_pathBias_eq, lst22_prop8_pathBias_eq, hsum_abs_eq, hsum_root]
        congr 1; congr 1
        have hmap_pb : cs1.map (WTree.pathBias α) = cs.map (WTree.pathBias α) := by
          rw [List.map_map]
          exact List.map_congr_left fun c hc => (hih c hc).2.2.2.2.1
        have hp_pb : (cs2.map (WTree.pathBias α)).Perm (cs.map (WTree.pathBias α)) :=
          (hperm.map (WTree.pathBias α)).trans (by rw [hmap_pb])
        have hnn2 : 0 ≤ listMaxQ (cs2.map (WTree.pathBias α)) :=
          listMaxQ_nonneg fun _ hx => by
            rcases List.mem_map.mp hx with ⟨x, _, rfl⟩; exact WTree.pathBias_nonneg α x
        have hnn1 : 0 ≤ listMaxQ (cs.map (WTree.pathBias α)) :=
          listMaxQ_nonneg fun _ hx => by
            rcases List.mem_map.mp hx with ⟨x, _, rfl⟩; exact WTree.pathBias_nonneg α x
        exact le_antisymm
          ((listMaxQ_le_iff hnn1).mpr fun x hx => le_listMaxQ (hp_pb.mem_iff.mp hx))
          ((listMaxQ_le_iff hnn2).mpr fun x hx => le_listMaxQ (hp_pb.mem_iff.mpr hx))
      have hnb_eq : (WTree.node cs2).nodeBias α = (WTree.node cs).nodeBias α := by
        rw [WTree.nodeBias_node, WTree.nodeBias_node, hsum_abs_eq]
        congr 1
        have hmap_nb : cs1.map (WTree.nodeBias α) = cs.map (WTree.nodeBias α) := by
          rw [List.map_map]
          exact List.map_congr_left fun c hc => (hih c hc).2.2.2.2.2
        have hp_nb : (cs2.map (WTree.nodeBias α)).Perm (cs.map (WTree.nodeBias α)) :=
          (hperm.map (WTree.nodeBias α)).trans (by rw [hmap_nb])
        have hnn2 : 0 ≤ listMaxQ (cs2.map (WTree.nodeBias α)) :=
          listMaxQ_nonneg fun _ hx => by
            rcases List.mem_map.mp hx with ⟨x, _, rfl⟩; exact WTree.nodeBias_nonneg α x
        have hnn1 : 0 ≤ listMaxQ (cs.map (WTree.nodeBias α)) :=
          listMaxQ_nonneg fun _ hx => by
            rcases List.mem_map.mp hx with ⟨x, _, rfl⟩; exact WTree.nodeBias_nonneg α x
        exact le_antisymm
          ((listMaxQ_le_iff hnn1).mpr fun x hx => le_listMaxQ (hp_nb.mem_iff.mp hx))
          ((listMaxQ_le_iff hnn2).mpr fun x hx => le_listMaxQ (hp_nb.mem_iff.mpr hx))
      exact ⟨hV2, hR2, hS2, hdep_eq, hpb_eq, hnb_eq⟩

/-- Number of internal nodes in a `WTree`. -/
def WTree.internalCount {ι : Type} : WTree ι → Nat
  | .leaf _ => 0
  | .node cs => 1 + (cs.map WTree.internalCount).sum
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Internal node count of a leaf is `0`. -/
@[simp] theorem WTree.internalCount_leaf {ι : Type} (i : ι) :
    (WTree.leaf i).internalCount = 0 := by
  rw [WTree.internalCount]

/-- Internal node count of an internal node is `1` plus children's internal counts. -/
@[simp] theorem WTree.internalCount_node {ι : Type} (cs : List (WTree ι)) :
    (WTree.node cs).internalCount = 1 + (cs.map WTree.internalCount).sum := by
  rw [WTree.internalCount]

/-- Any `Reduced` tree satisfies `internalCount + 1 ≤ leafList.length`. -/
theorem WTree.internalCount_succ_le_leafList_length {ι : Type} {T : WTree ι} (hR : T.Reduced) :
    T.internalCount + 1 ≤ T.leafList.length := by
  induction T using WTree.ind with
  | leaf _ => simp
  | node cs ih =>
      rw [WTree.reduced_node] at hR
      rw [WTree.internalCount_node, WTree.leafList_node, List.length_flatten]
      have hsum : (cs.map WTree.internalCount).sum + cs.length ≤
          (cs.map (fun c => c.leafList.length)).sum := by
        have hle_map : ∀ c ∈ cs, c.internalCount + 1 ≤ c.leafList.length := fun c hc =>
          ih c hc (hR.2 c hc)
        clear ih hR
        induction cs with
        | nil => simp
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hle_map ⊢
            have ha := hle_map a List.mem_cons_self
            have has := iha fun x hx => hle_map x (List.mem_cons_of_mem a hx)
            omega
      simp only [List.map_map, Function.comp_def] at hsum ⊢
      omega

private theorem list_treeSize_le_sum {ι : Type} {c : WTree ι} {cs : List (WTree ι)}
    (hc : c ∈ cs) : c.treeSize ≤ (cs.map WTree.treeSize).sum := by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Nat.le_add_right _ _
      · exact (ih hmem).trans (Nat.le_add_left _ _)

/-- Collect `(leaf_label, parent_id)`, `(child_id, parent_id)`, `(node_id, subtree)` triples
from a child list in preorder starting at `nextId`. -/
def WTree.collectParentLists {ι : Type} :
    (pid : Nat) → (nextId : Nat) → List (WTree ι) →
      List (ι × Nat) × List (Nat × Nat) × List (Nat × WTree ι) × Nat
  | _, nextId, [] => ([], [], [], nextId)
  | pid, nextId, .leaf i :: rest =>
      let r := WTree.collectParentLists pid nextId rest
      ((i, pid) :: r.1, r.2.1, r.2.2.1, r.2.2.2)
  | pid, nextId, .node cs :: rest =>
      let cid := nextId
      let sub := WTree.collectParentLists cid (nextId + 1) cs
      let r := WTree.collectParentLists pid sub.2.2.2 rest
      (sub.1 ++ r.1, (cid, pid) :: (sub.2.1 ++ r.2.1),
        (cid, .node cs) :: (sub.2.2.1 ++ r.2.2.1), r.2.2.2)
  termination_by _ _ l => sizeOf l
  decreasing_by
    all_goals
      simp_wf
      try omega

@[simp] private theorem collectParentLists_nil {ι : Type} (pid nextId : Nat) :
    (WTree.collectParentLists (ι := ι) pid nextId []) = ([], [], [], nextId) := by
  rw [WTree.collectParentLists]

@[simp] private theorem collectParentLists_leaf {ι : Type} (pid nextId : Nat)
    (i : ι) (rest : List (WTree ι)) :
    WTree.collectParentLists pid nextId (.leaf i :: rest) =
      let r := WTree.collectParentLists pid nextId rest
      ((i, pid) :: r.1, r.2.1, r.2.2.1, r.2.2.2) := by
  conv_lhs => rw [WTree.collectParentLists]

@[simp] private theorem collectParentLists_node {ι : Type} (pid nextId : Nat)
    (cs rest : List (WTree ι)) :
    WTree.collectParentLists pid nextId (.node cs :: rest) =
      let cid := nextId
      let sub := WTree.collectParentLists cid (nextId + 1) cs
      let r := WTree.collectParentLists pid sub.2.2.2 rest
      (sub.1 ++ r.1, (cid, pid) :: (sub.2.1 ++ r.2.1),
        (cid, .node cs) :: (sub.2.2.1 ++ r.2.2.1), r.2.2.2) := by
  conv_lhs => rw [WTree.collectParentLists]

private theorem collectParentLists_nextId {ι : Type} :
    ∀ (sz : Nat) (pid nextId : Nat) (cs : List (WTree ι)),
      (cs.map WTree.treeSize).sum ≤ sz →
      (WTree.collectParentLists pid nextId cs).2.2.2 =
        nextId + (cs.map WTree.internalCount).sum := by
  intro sz
  induction sz with
  | zero =>
      intro pid nextId cs hsz
      cases cs with
      | nil => simp
      | cons a rest =>
          exfalso
          simp only [List.map_cons, List.sum_cons] at hsz
          have ha : 1 ≤ a.treeSize := by cases a <;> simp
          omega
  | succ sz ih =>
      intro pid nextId cs hsz
      cases cs with
      | nil => simp
      | cons a rest =>
          cases a with
          | leaf i =>
              simp only [collectParentLists_leaf, List.map_cons, List.sum_cons,
                WTree.internalCount_leaf, zero_add]
              exact ih pid nextId rest (by
                simp only [List.map_cons, List.sum_cons, WTree.treeSize_leaf] at hsz; omega)
          | node sub =>
              have hsub := ih nextId (nextId + 1) sub (by
                simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hsz; omega)
              have hrest := ih pid (WTree.collectParentLists nextId (nextId + 1) sub).2.2.2 rest (by
                simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hsz; omega)
              rw [collectParentLists_node]
              dsimp only
              rw [hrest, hsub, List.map_cons, List.sum_cons, WTree.internalCount_node]
              omega

/-- Canonical reduced tree family `ValidCanonicalTreeOn hd S Δ`. -/
def ValidCanonicalTreeOn {d : Nat} (hd : 0 < d) (S : Finset (Fin d)) (Δ : Nat)
    (T : WTree (Fin d)) : Prop :=
  T.ValidOn S ∧ T.Reduced ∧ T.Sorted hd ∧ T.depth ≤ Δ

private theorem list_eq_of_perm_pairwise_lt {α β : Type*} [LinearOrder β] (f : α → β) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      l₁.Pairwise (fun a b => f a < f b) → l₂.Pairwise (fun a b => f a < f b) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ hperm _ _
      exact List.Perm.nil_eq hperm
  | cons a as ih =>
      intro l₂ hperm hp1 hp2
      cases l₂ with
      | nil => exact absurd hperm (by simp)
      | cons b bs =>
          rw [List.pairwise_cons] at hp1 hp2
          have hab : a = b := by
            have ha_mem : a ∈ b :: bs := hperm.subset List.mem_cons_self
            rcases List.mem_cons.mp ha_mem with rfl | ha_bs
            · rfl
            · exfalso
              have hlt1 : f b < f a := hp2.1 a ha_bs
              have hb_mem : b ∈ a :: as := hperm.symm.subset List.mem_cons_self
              rcases List.mem_cons.mp hb_mem with rfl | hb_as
              · exact lt_irrefl _ hlt1
              · exact lt_asymm hlt1 (hp1.1 b hb_as)
          subst hab
          congr 1
          exact ih ((List.perm_cons a).mp hperm) hp1.2 hp2.2

private theorem collectParentLists_fst_eq {ι : Type} :
    ∀ (sz : Nat) (pid nextId : Nat) (cs : List (WTree ι)),
      (cs.map WTree.treeSize).sum ≤ sz →
      (WTree.collectParentLists pid nextId cs).1.map Prod.fst = (cs.map WTree.leafList).flatten := by
  intro sz
  induction sz with
  | zero =>
      intro pid nextId cs hsz
      cases cs with
      | nil => simp
      | cons a rest =>
          exfalso
          simp only [List.map_cons, List.sum_cons] at hsz
          have ha : 1 ≤ a.treeSize := by cases a <;> simp
          omega
  | succ sz ih =>
      intro pid nextId cs hsz
      cases cs with
      | nil => simp
      | cons a rest =>
          cases a with
          | leaf i =>
              simp only [collectParentLists_leaf, List.map_cons, List.flatten_cons,
                WTree.leafList_leaf, List.cons_append, List.nil_append]
              congr 1
              exact ih pid nextId rest (by
                simp only [List.map_cons, List.sum_cons, WTree.treeSize_leaf] at hsz; omega)
          | node sub =>
              simp only [collectParentLists_node, List.map_append, List.map_cons,
                List.flatten_cons, WTree.leafList_node]
              rw [ih nextId (nextId + 1) sub (by
                  simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hsz; omega),
                ih pid (WTree.collectParentLists nextId (nextId + 1) sub).2.2.2 rest (by
                  simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hsz; omega)]

private theorem collectParentLists_invariants {ι : Type} :
    ∀ (sz : Nat) (pid nextId : Nat) (cs : List (WTree ι)),
      (cs.map WTree.treeSize).sum ≤ sz → pid < nextId →
      let res := WTree.collectParentLists pid nextId cs
      (∀ p ∈ res.1, p.2 = pid ∨ (nextId ≤ p.2 ∧ p.2 < res.2.2.2)) ∧
      (∀ e ∈ res.2.1, nextId ≤ e.1 ∧ e.1 < res.2.2.2 ∧
        (e.2 = pid ∨ (nextId ≤ e.2 ∧ e.2 < res.2.2.2))) ∧
      (res.2.1.map Prod.fst).Nodup ∧
      (∀ i, (i, pid) ∈ res.1 ↔ WTree.leaf i ∈ cs) ∧
      (∀ cid, (cid, pid) ∈ res.2.1 ↔ ∃ sub, WTree.node sub ∈ cs ∧
        ∃ k, cs[k]? = some (.node sub) ∧
          cid = nextId + ((cs.take k).map WTree.internalCount).sum) ∧
      (∀ cid sub_cs, (cid, .node sub_cs) ∈ res.2.2.1 →
        nextId ≤ cid ∧
        cid + 1 + (sub_cs.map WTree.internalCount).sum ≤ res.2.2.2 ∧
        (∀ x, x ∈ (WTree.collectParentLists cid (cid + 1) sub_cs).1 ↔
          x ∈ res.1 ∧ cid ≤ x.2 ∧ x.2 < cid + 1 + (sub_cs.map WTree.internalCount).sum) ∧
        (∀ e, e ∈ (WTree.collectParentLists cid (cid + 1) sub_cs).2.1 ↔
          e ∈ res.2.1 ∧ cid ≤ e.2 ∧ e.2 < cid + 1 + (sub_cs.map WTree.internalCount).sum) ∧
        (∀ e, e ∈ (WTree.collectParentLists cid (cid + 1) sub_cs).2.1 ↔
          e ∈ res.2.1 ∧ cid + 1 ≤ e.1 ∧ e.1 < cid + 1 + (sub_cs.map WTree.internalCount).sum)) := by
  intro sz
  induction sz with
  | zero =>
      intro pid nextId cs hsz _
      cases cs with
      | nil => simp
      | cons a rest =>
          exfalso
          simp only [List.map_cons, List.sum_cons] at hsz
          have ha : 1 ≤ a.treeSize := by cases a <;> simp
          omega
  | succ sz ih =>
      intro pid nextId cs hsz hlt
      cases cs with
      | nil => simp
      | cons a rest =>
          have hnxt_eq : ∀ (p n : Nat) (l : List (WTree ι)), (l.map WTree.treeSize).sum ≤ sz →
              (WTree.collectParentLists p n l).2.2.2 = n + (l.map WTree.internalCount).sum :=
            fun p n l hl => collectParentLists_nextId sz p n l hl
          cases a with
          | leaf i =>
              have hrest_sz : (rest.map WTree.treeSize).sum ≤ sz := by
                simp only [List.map_cons, List.sum_cons, WTree.treeSize_leaf] at hsz; omega
              have hrest := ih pid nextId rest hrest_sz hlt
              dsimp only at hrest
              simp only [collectParentLists_leaf]
              refine ⟨?_, hrest.2.1, hrest.2.2.1, ?_, ?_, ?_⟩
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact Or.inl rfl
                · exact hrest.1 p hp'
              · intro j
                rw [List.mem_cons, List.mem_cons]
                constructor
                · rintro (h | h)
                  · exact Or.inl (by cases h; rfl)
                  · exact Or.inr (hrest.2.2.2.1 j |>.mp h)
                · rintro (h | h)
                  · exact Or.inl (by cases h; rfl)
                  · exact Or.inr (hrest.2.2.2.1 j |>.mpr h)
              · intro cid
                rw [hrest.2.2.2.2.1 cid]
                constructor
                · rintro ⟨sub, hmem, k, hk, rfl⟩
                  exact ⟨sub, List.mem_cons_of_mem _ hmem, k + 1, hk, by simp⟩
                · rintro ⟨sub, hmem, k, hk, hcid⟩
                  cases k with
                  | zero => simp at hk
                  | succ k' =>
                      exact ⟨sub, by rcases List.mem_cons.mp hmem with h0 | h0; cases h0; exact h0,
                        k', hk, by simpa using hcid⟩
              · intro cid sub_cs hc
                have hspec := hrest.2.2.2.2.2 cid sub_cs hc
                refine ⟨hspec.1, hspec.2.1, fun x => ?_, hspec.2.2.2.1, hspec.2.2.2.2⟩
                rw [hspec.2.2.1 x, List.mem_cons]
                constructor
                · rintro ⟨hx1, hx2, hx3⟩
                  exact ⟨Or.inr hx1, hx2, hx3⟩
                · rintro ⟨hx1 | hx1, hx2, hx3⟩
                  · subst hx1; exfalso; omega
                  · exact ⟨hx1, hx2, hx3⟩
          | node sub =>
              let cid0 := nextId
              have hsub_sz : (sub.map WTree.treeSize).sum ≤ sz := by
                simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hsz; omega
              have hrest_sz : (rest.map WTree.treeSize).sum ≤ sz := by
                simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hsz; omega
              set sub_res := WTree.collectParentLists cid0 (nextId + 1) sub
              have hsub_end : sub_res.2.2.2 = nextId + 1 + (sub.map WTree.internalCount).sum :=
                hnxt_eq cid0 (nextId + 1) sub hsub_sz
              set rest_res := WTree.collectParentLists pid sub_res.2.2.2 rest
              have hrest_end : rest_res.2.2.2 = sub_res.2.2.2 + (rest.map WTree.internalCount).sum :=
                hnxt_eq pid sub_res.2.2.2 rest hrest_sz
              have hsub_inv := ih cid0 (nextId + 1) sub hsub_sz (by omega)
              have hrest_inv := ih pid sub_res.2.2.2 rest hrest_sz (by omega)
              dsimp only at hsub_inv hrest_inv
              rw [show WTree.collectParentLists cid0 (nextId + 1) sub = sub_res from rfl] at hsub_inv
              rw [show WTree.collectParentLists pid sub_res.2.2.2 rest = rest_res from rfl] at hrest_inv
              dsimp only
              rw [collectParentLists_node]
              dsimp only
              change (∀ p ∈ (sub_res.1 ++ rest_res.1),
                  p.2 = pid ∨ (nextId ≤ p.2 ∧ p.2 < rest_res.2.2.2)) ∧
                (∀ e ∈ ((cid0, pid) :: (sub_res.2.1 ++ rest_res.2.1)),
                  nextId ≤ e.1 ∧ e.1 < rest_res.2.2.2 ∧
                  (e.2 = pid ∨ (nextId ≤ e.2 ∧ e.2 < rest_res.2.2.2))) ∧
                (((cid0, pid) :: (sub_res.2.1 ++ rest_res.2.1)).map Prod.fst).Nodup ∧
                (∀ i, (i, pid) ∈ (sub_res.1 ++ rest_res.1) ↔
                  WTree.leaf i ∈ WTree.node sub :: rest) ∧
                (∀ cid, (cid, pid) ∈ ((cid0, pid) :: (sub_res.2.1 ++ rest_res.2.1)) ↔
                  ∃ sub_x, WTree.node sub_x ∈ WTree.node sub :: rest ∧
                  ∃ k, GetElem?.getElem? (WTree.node sub :: rest) k = some (.node sub_x) ∧
                    cid = nextId + (((WTree.node sub :: rest).take k).map WTree.internalCount).sum) ∧
                (∀ cid sub_cs, (cid, .node sub_cs) ∈ ((cid0, .node sub) :: (sub_res.2.2.1 ++ rest_res.2.2.1)) →
                  nextId ≤ cid ∧
                  cid + 1 + (sub_cs.map WTree.internalCount).sum ≤ rest_res.2.2.2 ∧
                  (∀ x, x ∈ (WTree.collectParentLists cid (cid + 1) sub_cs).1 ↔
                    x ∈ (sub_res.1 ++ rest_res.1) ∧ cid ≤ x.2 ∧
                    x.2 < cid + 1 + (sub_cs.map WTree.internalCount).sum) ∧
                  (∀ e, e ∈ (WTree.collectParentLists cid (cid + 1) sub_cs).2.1 ↔
                    e ∈ ((cid0, pid) :: (sub_res.2.1 ++ rest_res.2.1)) ∧ cid ≤ e.2 ∧
                    e.2 < cid + 1 + (sub_cs.map WTree.internalCount).sum) ∧
                  (∀ e, e ∈ (WTree.collectParentLists cid (cid + 1) sub_cs).2.1 ↔
                    e ∈ ((cid0, pid) :: (sub_res.2.1 ++ rest_res.2.1)) ∧ cid + 1 ≤ e.1 ∧
                    e.1 < cid + 1 + (sub_cs.map WTree.internalCount).sum))
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro p hp
                rcases List.mem_append.mp hp with hp_s | hp_r
                · rcases hsub_inv.1 p hp_s with h0 | ⟨h1, h2⟩
                  · exact Or.inr ⟨h0 ▸ le_rfl, by omega⟩
                  · exact Or.inr ⟨by omega, by omega⟩
                · rcases hrest_inv.1 p hp_r with h0 | ⟨h1, h2⟩
                  · exact Or.inl h0
                  · exact Or.inr ⟨by omega, by omega⟩
              · intro e he
                rcases List.mem_cons.mp he with rfl | he'
                · exact ⟨le_rfl, by omega, Or.inl rfl⟩
                · rcases List.mem_append.mp he' with he_s | he_r
                  · have hs := hsub_inv.2.1 e he_s
                    refine ⟨by omega, by omega, ?_⟩
                    rcases hs.2.2 with h0 | ⟨h1, h2⟩
                    · exact Or.inr ⟨h0 ▸ le_rfl, by omega⟩
                    · exact Or.inr ⟨by omega, by omega⟩
                  · have hr := hrest_inv.2.1 e he_r
                    refine ⟨by omega, by omega, ?_⟩
                    rcases hr.2.2 with h0 | ⟨h1, h2⟩
                    · exact Or.inl h0
                    · exact Or.inr ⟨by omega, by omega⟩
              · rw [List.map_cons, List.nodup_cons, List.map_append, List.nodup_append]
                refine ⟨?_, hsub_inv.2.2.1, hrest_inv.2.2.1, ?_⟩
                · intro hmem
                  rcases List.mem_append.mp hmem with hm | hm
                  · rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
                    have hs := hsub_inv.2.1 e he; omega
                  · rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
                    have hr := hrest_inv.2.1 e he; omega
                · intro x hx y hy hxy
                  subst hxy
                  rcases List.mem_map.mp hx with ⟨e1, he1, rfl⟩
                  rcases List.mem_map.mp hy with ⟨e2, he2, he_eq⟩
                  have hs := hsub_inv.2.1 e1 he1
                  have hr := hrest_inv.2.1 e2 he2
                  omega
              · intro j
                rw [List.mem_append, List.mem_cons]
                constructor
                · rintro (hj | hj)
                  · exfalso
                    rcases hsub_inv.1 (j, pid) hj with h0 | ⟨h1, _⟩ <;> omega
                  · exact Or.inr (hrest_inv.2.2.2.1 j |>.mp hj)
                · rintro (h0 | hj)
                  · cases h0
                  · exact Or.inr (hrest_inv.2.2.2.1 j |>.mpr hj)
              · intro cid
                rw [List.mem_cons, List.mem_append]
                constructor
                · rintro (h0 | hs | hr)
                  · cases h0
                    exact ⟨sub, List.mem_cons_self, 0, rfl, by simp [cid0]⟩
                  · exfalso
                    have h := hsub_inv.2.1 (cid, pid) hs
                    rcases h.2.2 with hp0 | ⟨hp1, _⟩ <;> omega
                  · rcases (hrest_inv.2.2.2.2.1 cid).mp hr with ⟨s', hm, k, hk, hcid⟩
                    refine ⟨s', List.mem_cons_of_mem _ hm, k + 1, hk, ?_⟩
                    simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
                      WTree.internalCount_node]
                    omega
                · rintro ⟨s', hm, k, hk, rfl⟩
                  cases k with
                  | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq, WTree.node.injEq] at hk
                      subst hk
                      exact Or.inl (by simp [cid0])
                  | succ k' =>
                      simp only [List.getElem?_cons_succ] at hk
                      have hm' : WTree.node s' ∈ rest := List.mem_of_getElem? hk
                      refine Or.inr (Or.inr ((hrest_inv.2.2.2.2.1 _).mpr ⟨s', hm', k', hk, ?_⟩))
                      simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
                        WTree.internalCount_node]
                      omega
              · intro cid sub_cs hmem
                rcases List.mem_cons.mp hmem with hhead | htail
                · have hcid : cid = nextId := (Prod.mk.inj hhead).1
                  have hsub_eq : sub_cs = sub := WTree.node.inj (Prod.mk.inj hhead).2
                  subst hcid; subst hsub_eq
                  refine ⟨le_rfl, by omega, fun x => ?_, fun e => ?_, fun e => ?_⟩
                  · rw [List.mem_append]
                    constructor
                    · intro hx
                      refine ⟨Or.inl hx, ?_, ?_⟩
                      · rcases hsub_inv.1 x hx with h0 | ⟨h1, _⟩ <;> omega
                      · rcases hsub_inv.1 x hx with h0 | ⟨_, h2⟩ <;> omega
                    · rintro ⟨hx | hx, hlo, hhi⟩
                      · exact hx
                      · exfalso
                        rcases hrest_inv.1 x hx with h0 | ⟨h1, _⟩ <;> omega
                  · rw [List.mem_cons, List.mem_append]
                    constructor
                    · intro he
                      refine ⟨Or.inr (Or.inl he), ?_, ?_⟩
                      · rcases (hsub_inv.2.1 e he).2.2 with h0 | ⟨h1, _⟩ <;> omega
                      · rcases (hsub_inv.2.1 e he).2.2 with h0 | ⟨_, h2⟩ <;> omega
                    · rintro ⟨he0 | he_s | he_r, hlo, hhi⟩
                      · exfalso; have h2 : e.2 = pid := (Prod.mk.inj he0).2 ▸ rfl; omega
                      · exact he_s
                      · exfalso
                        rcases (hrest_inv.2.1 e he_r).2.2 with h0 | ⟨h1, _⟩ <;> omega
                  · rw [List.mem_cons, List.mem_append]
                    constructor
                    · intro he
                      have hb := hsub_inv.2.1 e he
                      exact ⟨Or.inr (Or.inl he), hb.1, by omega⟩
                    · rintro ⟨he0 | he_s | he_r, hlo, hhi⟩
                      · exfalso; have h1 : e.1 = cid0 := (Prod.mk.inj he0).1 ▸ rfl; omega
                      · exact he_s
                      · exfalso; have hb := hrest_inv.2.1 e he_r; omega
                · rcases List.mem_append.mp htail with hs | hr
                  · have hspec := hsub_inv.2.2.2.2.2 cid sub_cs hs
                    refine ⟨by omega, by omega, fun x => ?_, fun e => ?_, fun e => ?_⟩
                    · rw [hspec.2.2.1 x, List.mem_append]
                      constructor
                      · rintro ⟨hx, hlo, hhi⟩; exact ⟨Or.inl hx, hlo, hhi⟩
                      · rintro ⟨hx | hx, hlo, hhi⟩
                        · exact ⟨hx, hlo, hhi⟩
                        · exfalso
                          rcases hrest_inv.1 x hx with h0 | ⟨h1, _⟩ <;> omega
                    · rw [hspec.2.2.2.1 e, List.mem_cons, List.mem_append]
                      constructor
                      · rintro ⟨he, hlo, hhi⟩; exact ⟨Or.inr (Or.inl he), hlo, hhi⟩
                      · rintro ⟨he0 | he_s | he_r, hlo, hhi⟩
                        · exfalso; have h2 : e.2 = pid := (Prod.mk.inj he0).2 ▸ rfl; omega
                        · exact ⟨he_s, hlo, hhi⟩
                        · exfalso
                          rcases (hrest_inv.2.1 e he_r).2.2 with h0 | ⟨h1, _⟩ <;> omega
                    · rw [hspec.2.2.2.2 e, List.mem_cons, List.mem_append]
                      constructor
                      · rintro ⟨he, hlo, hhi⟩; exact ⟨Or.inr (Or.inl he), hlo, hhi⟩
                      · rintro ⟨he0 | he_s | he_r, hlo, hhi⟩
                        · exfalso; have h1 : e.1 = cid0 := (Prod.mk.inj he0).1 ▸ rfl; omega
                        · exact ⟨he_s, hlo, hhi⟩
                        · exfalso; have hb := hrest_inv.2.1 e he_r; omega
                  · have hspec := hrest_inv.2.2.2.2.2 cid sub_cs hr
                    refine ⟨by omega, by omega, fun x => ?_, fun e => ?_, fun e => ?_⟩
                    · rw [hspec.2.2.1 x, List.mem_append]
                      constructor
                      · rintro ⟨hx, hlo, hhi⟩; exact ⟨Or.inr hx, hlo, hhi⟩
                      · rintro ⟨hx | hx, hlo, hhi⟩
                        · exfalso
                          rcases hsub_inv.1 x hx with h0 | ⟨_, h2⟩ <;> omega
                        · exact ⟨hx, hlo, hhi⟩
                    · rw [hspec.2.2.2.1 e, List.mem_cons, List.mem_append]
                      constructor
                      · rintro ⟨he, hlo, hhi⟩; exact ⟨Or.inr (Or.inr he), hlo, hhi⟩
                      · rintro ⟨he0 | he_s | he_r, hlo, hhi⟩
                        · exfalso; have h2 : e.2 = pid := (Prod.mk.inj he0).2 ▸ rfl; omega
                        · exfalso
                          rcases (hsub_inv.2.1 e he_s).2.2 with h0 | ⟨_, h2⟩ <;> omega
                        · exact ⟨he_r, hlo, hhi⟩
                    · rw [hspec.2.2.2.2 e, List.mem_cons, List.mem_append]
                      constructor
                      · rintro ⟨he, hlo, hhi⟩; exact ⟨Or.inr (Or.inr he), hlo, hhi⟩
                      · rintro ⟨he0 | he_s | he_r, hlo, hhi⟩
                        · exfalso; have h1 : e.1 = cid0 := (Prod.mk.inj he0).1 ▸ rfl; omega
                        · exfalso; have hb := hsub_inv.2.1 e he_s; omega
                        · exact ⟨he_r, hlo, hhi⟩

private theorem list_find?_fst_some_iff {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
      ∀ (a : α) (b : β), l.find? (fun p => decide (p.1 = a)) = some (a, b) ↔ (a, b) ∈ l := by
  intro l hnd a b
  induction l with
  | nil => simp
  | cons p tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases p with ⟨pa, pb⟩
      simp only [List.find?]
      by_cases hpa : pa = a
      · subst hpa
        have hdt : decide (pa = pa) = true := by simp
        rw [hdt]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and, List.mem_cons]
        constructor
        · intro hb; exact Or.inl hb.symm
        · rintro (h | h)
          · exact h.symm
          · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(pa, b), h, rfl⟩)
      · have hd : decide (pa = a) = false := decide_eq_false hpa
        simp only [hd]
        rw [ih hnd.2, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd (Prod.mk.inj h).1.symm hpa
          · exact h

/-- Encode a canonical reduced `WTree (Fin d)` as `(internalCount, leafParent, nodeParent)` in
`Fin d × (Fin d → Fin d) × (Fin d → Fin d)`. -/
def WTree.canonEncode {d : Nat} (hd : 0 < d) (T : WTree (Fin d)) :
    Fin d × (Fin d → Fin d) × (Fin d → Fin d) :=
  match T with
  | .leaf _ => (⟨0, hd⟩, fun _ => ⟨0, hd⟩, fun _ => ⟨0, hd⟩)
  | .node cs =>
      let res := WTree.collectParentLists 0 1 cs
      let k : Nat := 1 + (cs.map WTree.internalCount).sum
      let kFin : Fin d := if hk : k < d then ⟨k, hk⟩ else ⟨0, hd⟩
      let lp : Fin d → Fin d := fun i =>
        match res.1.find? (fun p => decide (p.1 = i)) with
        | some (_, pid) => if hp : pid < d then ⟨pid, hp⟩ else ⟨0, hd⟩
        | none => ⟨0, hd⟩
      let np : Fin d → Fin d := fun c =>
        match res.2.1.find? (fun p => decide (p.1 = c.val)) with
        | some (_, pid) => if hp : pid < d then ⟨pid, hp⟩ else ⟨0, hd⟩
        | none => ⟨0, hd⟩
      (kFin, lp, np)

-- Preorder-interval tree reconstruction from `(k, lp, np)` starting at node `id`.
private noncomputable def decodeNode {d : Nat} (hd : 0 < d) (S : Finset (Fin d)) (k : Nat)
    (lp np : Fin d → Fin d) (id : Nat) : WTree (Fin d) :=
  let leaves : List (WTree (Fin d)) :=
    ((Finset.univ.filter fun i : Fin d => i ∈ S ∧ (lp i).val = id).toList).map WTree.leaf
  let subIds : List Nat :=
    (List.range k).filter fun cid =>
      id < cid ∧ ∃ hcid : cid < d, (np ⟨cid, hcid⟩).val = id
  let childNodes : List (WTree (Fin d)) :=
    subIds.attach.map fun (p : { cid : Nat // cid ∈ subIds }) =>
      have _ : id < p.1 ∧ p.1 < k := by
        have hmem := p.2
        simp only [subIds, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
        exact ⟨hmem.2.1, hmem.1⟩
      decodeNode hd S k lp np p.1
  .node ((leaves ++ childNodes).mergeSort fun a b => decide (a.minLeaf hd ≤ b.minLeaf hd))
termination_by k - id
decreasing_by
  omega

private theorem decodeNode_eq {d : Nat} (hd : 0 < d) (S : Finset (Fin d)) (k : Nat)
    (lp np : Fin d → Fin d) (id : Nat) :
    decodeNode hd S k lp np id =
      let leaves : List (WTree (Fin d)) :=
        ((Finset.univ.filter fun i : Fin d => i ∈ S ∧ (lp i).val = id).toList).map WTree.leaf
      let subIds : List Nat :=
        (List.range k).filter fun cid =>
          id < cid ∧ ∃ hcid : cid < d, (np ⟨cid, hcid⟩).val = id
      let childNodes : List (WTree (Fin d)) :=
        subIds.attach.map fun (p : { cid : Nat // cid ∈ subIds }) =>
          decodeNode hd S k lp np p.1
      .node ((leaves ++ childNodes).mergeSort fun a b => decide (a.minLeaf hd ≤ b.minLeaf hd)) := by
  conv_lhs => rw [decodeNode]

/-- Decoder inverse to `WTree.canonEncode` on all canonical reduced trees on `S`. -/
noncomputable def decodeCanon {d : Nat} (hd : 0 < d) (S : Finset (Fin d))
    (enc : Fin d × (Fin d → Fin d) × (Fin d → Fin d)) : WTree (Fin d) :=
  if enc.1.val = 0 then
    .leaf (S.toList.head?.getD ⟨0, hd⟩)
  else
    decodeNode hd S enc.1.val enc.2.1 enc.2.2 0

private theorem decodeNode_of_collect {d : Nat} (hd : 0 < d) (S : Finset (Fin d))
    (k : Nat) (hkd : k < d) (lp np : Fin d → Fin d) :
    ∀ (sz : Nat) (S_sub : Finset (Fin d)) (_hS_sub : S_sub ⊆ S) (id : Nat)
      (cs : List (WTree (Fin d))),
      (cs.map WTree.treeSize).sum ≤ sz →
      (WTree.collectParentLists id (id + 1) cs).2.2.2 ≤ k →
      (WTree.node cs).ValidOn S_sub →
      (WTree.node cs).Sorted hd →
      (∀ i ∈ S, i ∈ (WTree.node cs).leafSet →
        ∃ p, (i, p) ∈ (WTree.collectParentLists id (id + 1) cs).1 ∧ (lp i).val = p) →
      (∀ i ∈ S, i ∉ (WTree.node cs).leafSet →
        ¬ (id ≤ (lp i).val ∧ (lp i).val < (WTree.collectParentLists id (id + 1) cs).2.2.2)) →
      (∀ cid < k, id < cid → cid < (WTree.collectParentLists id (id + 1) cs).2.2.2 →
        ∃ p, (cid, p) ∈ (WTree.collectParentLists id (id + 1) cs).2.1 ∧
          ∀ hcid : cid < d, (np ⟨cid, hcid⟩).val = p) →
      (∀ cid < k, (WTree.collectParentLists id (id + 1) cs).2.2.2 ≤ cid →
        ∀ hcid : cid < d, ¬ (id ≤ (np ⟨cid, hcid⟩).val ∧
          (np ⟨cid, hcid⟩).val < (WTree.collectParentLists id (id + 1) cs).2.2.2)) →
      decodeNode hd S k lp np id = WTree.node cs := by
  intro sz
  induction sz with
  | zero =>
      intro S_sub _ id cs hsz _ hV _ _ _ _ _
      exfalso
      have hne := hV.1
      rw [WTree.nonEmptyChildren_node] at hne
      cases cs with
      | nil => exact hne.1 rfl
      | cons a rest =>
          simp only [List.map_cons, List.sum_cons] at hsz
          have ha : 1 ≤ a.treeSize := by cases a <;> simp
          omega
  | succ sz ih =>
      intro S_sub hS_sub id cs hsz hres_k hV hSort hl_in hl_out hn_in hn_out
      set res := WTree.collectParentLists id (id + 1) cs
      have hinv := collectParentLists_invariants ((cs.map WTree.treeSize).sum) id (id + 1) cs
        (le_refl _) (by omega)
      dsimp only at hinv
      have hV_ch := WTree.validOn_children hV
      rw [WTree.sorted_node] at hSort
      rw [decodeNode_eq]
      dsimp only
      let leaves : List (WTree (Fin d)) :=
        ((Finset.univ.filter fun i : Fin d => i ∈ S ∧ (lp i).val = id).toList).map WTree.leaf
      let subIds : List Nat :=
        (List.range k).filter fun cid =>
          id < cid ∧ ∃ hcid : cid < d, (np ⟨cid, hcid⟩).val = id
      let childNodes : List (WTree (Fin d)) :=
        subIds.attach.map fun (p : { cid : Nat // cid ∈ subIds }) => decodeNode hd S k lp np p.1
      have hres_next : res.2.2.2 = id + 1 + (cs.map WTree.internalCount).sum :=
        collectParentLists_nextId ((cs.map WTree.treeSize).sum) id (id + 1) cs (le_refl _)
      have hleaf_iff : ∀ T0, T0 ∈ leaves ↔ (∃ i, T0 = .leaf i ∧ WTree.leaf i ∈ cs) := by
        intro T0
        simp only [leaves, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨i, ⟨hiS, hlp⟩, rfl⟩
          refine ⟨i, rfl, ?_⟩
          have hi_in : i ∈ (WTree.node cs).leafSet := by
            by_contra hnot
            exact hl_out i hiS hnot ⟨hlp ▸ le_rfl, by rw [hlp, hres_next]; omega⟩
          obtain ⟨p, hp_mem, hp_eq⟩ := hl_in i hiS hi_in
          rw [hlp] at hp_eq
          subst hp_eq
          exact (hinv.2.2.2.1 i).mp hp_mem
        · rintro ⟨i, rfl, hi_cs⟩
          have hi_ls : i ∈ (WTree.node cs).leafSet := by
            simp only [WTree.leafSet, List.mem_toFinset, WTree.leafList_node]
            exact List.mem_flatten.mpr ⟨[i], List.mem_map.mpr ⟨.leaf i, hi_cs,
              WTree.leafList_leaf i⟩, List.mem_cons_self⟩
          have hiS : i ∈ S := hS_sub (hV.2.2 ▸ hi_ls)
          obtain ⟨p, hp_mem, hp_eq⟩ := hl_in i hiS hi_ls
          have hp_id : p = id := by
            have hid_mem : (i, id) ∈ res.1 := (hinv.2.2.2.1 i).mpr hi_cs
            have hfst_nd : (res.1.map Prod.fst).Nodup := by
              rw [collectParentLists_fst_eq ((cs.map WTree.treeSize).sum) id (id + 1) cs (le_refl _)]
              simpa [WTree.leafList_node] using hV.2.1
            have h1 := (list_find?_fst_some_iff hfst_nd i p).mpr hp_mem
            have h2 := (list_find?_fst_some_iff hfst_nd i id).mpr hid_mem
            rw [h1] at h2; exact (Prod.mk.inj (Option.some.inj h2)).2
          exact ⟨i, ⟨hiS, hp_eq.trans hp_id⟩, rfl⟩
      have hleaves_nd : leaves.Nodup :=
        (Finset.nodup_toList _).map fun a b h => WTree.leaf.inj h
      have hcs_nd : cs.Nodup := by
        have aux : ∀ (l : List (WTree (Fin d))),
            (∀ c ∈ l, c.leafSet.Nonempty) →
            l.Pairwise (fun a b => Disjoint a.leafSet b.leafSet) → l.Nodup := by
          intro l
          induction l with
          | nil => intro _ _; exact .nil
          | cons a as ihl =>
              intro hne_l hpw_l
              rw [List.pairwise_cons] at hpw_l
              rw [List.nodup_cons]
              refine ⟨fun ha_in => ?_, ihl (fun c hc => hne_l c (List.mem_cons_of_mem a hc))
                hpw_l.2⟩
              obtain ⟨x, hx⟩ := hne_l a List.mem_cons_self
              exact Finset.disjoint_left.mp (hpw_l.1 a ha_in) hx hx
        exact aux cs (fun c hc => (hV_ch.2.1 c hc).2) hV_ch.2.2.1
      have hchild_iff : ∀ cid, cid ∈ subIds ↔ ∃ sub_cs,
          WTree.node sub_cs ∈ cs ∧
          ∃ idx, cs[idx]? = some (.node sub_cs) ∧
            cid = id + 1 + ((cs.take idx).map WTree.internalCount).sum := by
        intro cid
        simp only [subIds, List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨hcid_k, hgt, hcid_d, hnp⟩
          have hlt_res : cid < res.2.2.2 := by
            by_contra hge
            exact hn_out cid hcid_k (Nat.le_of_not_lt hge) hcid_d
              ⟨hnp ▸ le_rfl, by rw [hnp, hres_next]; omega⟩
          obtain ⟨p, hp_mem, hp_eq⟩ := hn_in cid hcid_k hgt hlt_res
          have hp_id : p = id := by
            have hpe := hp_eq hcid_d
            rw [hnp] at hpe
            exact hpe.symm
          subst hp_id
          exact (hinv.2.2.2.2.1 cid).mp hp_mem
        · rintro ⟨sub_cs, hm, idx, hidx, rfl⟩
          have hid_mem : (id + 1 + ((cs.take idx).map WTree.internalCount).sum, id) ∈ res.2.1 :=
            (hinv.2.2.2.2.1 _).mpr ⟨sub_cs, hm, idx, hidx, rfl⟩
          have hbd := hinv.2.1 _ hid_mem
          have hcid_k : id + 1 + ((cs.take idx).map WTree.internalCount).sum < k :=
            lt_of_lt_of_le hbd.2.1 hres_k
          have hcid_d : id + 1 + ((cs.take idx).map WTree.internalCount).sum < d :=
            lt_trans hcid_k hkd
          obtain ⟨p, hp_mem, hp_eq⟩ := hn_in _ hcid_k hbd.1 hbd.2.1
          have hp_id : p = id := by
            have h1 := (list_find?_fst_some_iff hinv.2.2.1 _ p).mpr hp_mem
            have h2 := (list_find?_fst_some_iff hinv.2.2.1 _ id).mpr hid_mem
            rw [h1] at h2; exact (Prod.mk.inj (Option.some.inj h2)).2
          exact ⟨hcid_k, hbd.1, ⟨hcid_d, (hp_eq hcid_d).trans hp_id⟩⟩
      have hsubIds_nd : subIds.Nodup := (List.nodup_range).filter _
      have hdec_cid : ∀ cid ∈ subIds, ∃ sub_cs,
          WTree.node sub_cs ∈ cs ∧
          (∃ idx, cs[idx]? = some (.node sub_cs) ∧
            cid = id + 1 + ((cs.take idx).map WTree.internalCount).sum) ∧
          decodeNode hd S k lp np cid = .node sub_cs := by
        intro cid hcid
        obtain ⟨sub_cs, hm, idx, hidx, hcid_eq⟩ := (hchild_iff cid).mp hcid
        refine ⟨sub_cs, hm, ⟨idx, hidx, hcid_eq⟩, ?_⟩
        have hsub_sz : (sub_cs.map WTree.treeSize).sum ≤ sz := by
          have hle := list_treeSize_le_sum hm
          rw [WTree.treeSize_node] at hle
          omega
        have hnode_mem : (cid, WTree.node sub_cs) ∈ res.2.2.1 := by
          have hsub_in : ∀ (sz' pid' nextId' : Nat) (l : List (WTree (Fin d))),
              (l.map WTree.treeSize).sum ≤ sz' →
              ∀ k0, l[k0]? = some (.node sub_cs) →
                (nextId' + ((l.take k0).map WTree.internalCount).sum, WTree.node sub_cs) ∈
                  (WTree.collectParentLists pid' nextId' l).2.2.1 := by
            intro sz'
            induction sz' with
            | zero =>
                intro p' n' l hl k0 hk0
                cases l with
                | nil => simp at hk0
                | cons a rest =>
                    exfalso
                    simp only [List.map_cons, List.sum_cons] at hl
                    have ha : 1 ≤ a.treeSize := by cases a <;> simp
                    omega
            | succ sz' ih' =>
                intro p' n' l hl k0 hk0
                cases l with
                | nil => simp at hk0
                | cons b rest =>
                    cases k0 with
                    | zero =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk0
                        rw [hk0, collectParentLists_node]
                        exact List.mem_cons_self
                    | succ k0' =>
                        simp only [List.getElem?_cons_succ] at hk0
                        cases b with
                        | leaf j =>
                            simpa only [collectParentLists_leaf, List.take_succ_cons,
                              List.map_cons, List.sum_cons, WTree.internalCount_leaf, zero_add]
                              using ih' p' n' rest (by
                                simp only [List.map_cons, List.sum_cons, WTree.treeSize_leaf] at hl
                                omega) k0' hk0
                        | node s0 =>
                            rw [collectParentLists_node]
                            refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
                            have h1 := ih' p' (WTree.collectParentLists n' (n' + 1) s0).2.2.2 rest (by
                              simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hl; omega)
                              k0' hk0
                            have h2 := collectParentLists_nextId sz' n' (n' + 1) s0 (by
                              simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hl; omega)
                            simpa [h2, List.take_succ_cons, WTree.internalCount_node, add_assoc] using h1
          simpa [hcid_eq] using hsub_in ((cs.map WTree.treeSize).sum) id (id + 1) cs (le_refl _) idx hidx
        have hnode_inv := hinv.2.2.2.2.2 cid sub_cs hnode_mem
        have hcs_V : (WTree.node sub_cs).ValidOn (WTree.node sub_cs).leafSet :=
          (hV_ch.2.1 (.node sub_cs) hm).1
        have hcs_S : (WTree.node sub_cs).Sorted hd := hSort.2 (.node sub_cs) hm
        have hend_eq : (WTree.collectParentLists cid (cid + 1) sub_cs).2.2.2 =
            cid + 1 + (sub_cs.map WTree.internalCount).sum :=
          collectParentLists_nextId ((sub_cs.map WTree.treeSize).sum) cid (cid + 1) sub_cs (le_refl _)
        have hsub_sub : (WTree.node sub_cs).leafSet ⊆ (WTree.node cs).leafSet := by
          intro x hx
          simp only [WTree.leafSet, List.mem_toFinset] at hx ⊢
          rw [WTree.leafList_node, List.mem_flatten]
          exact ⟨(WTree.node sub_cs).leafList, List.mem_map.mpr ⟨.node sub_cs, hm, rfl⟩, hx⟩
        have hsub_lt : (WTree.node sub_cs).leafSet ⊆ S := by
          have hSub := hS_sub
          rw [← hV.2.2] at hSub
          exact hsub_sub.trans hSub
        have hsub_inv2 := collectParentLists_invariants ((sub_cs.map WTree.treeSize).sum) cid
          (cid + 1) sub_cs (le_refl _) (by omega)
        dsimp only at hsub_inv2
        have hfst_nd : (res.1.map Prod.fst).Nodup := by
          rw [collectParentLists_fst_eq ((cs.map WTree.treeSize).sum) id (id + 1) cs (le_refl _)]
          simpa [WTree.leafList_node] using hV.2.1
        have hni1 := hnode_inv.1
        have hni2 := hnode_inv.2.1
        apply ih (WTree.node sub_cs).leafSet hsub_lt cid sub_cs hsub_sz
          (hend_eq ▸ le_trans hnode_inv.2.1 hres_k) hcs_V hcs_S
        · intro i hiS hi_sub
          obtain ⟨p, hp_mem, hp_eq⟩ := hl_in i hiS (hsub_sub hi_sub)
          have hi_fst : i ∈ (WTree.collectParentLists cid (cid + 1) sub_cs).1.map Prod.fst := by
            rw [collectParentLists_fst_eq ((sub_cs.map WTree.treeSize).sum) cid (cid + 1) sub_cs
              (le_refl _)]
            simpa [WTree.leafList_node, WTree.leafSet, List.mem_toFinset] using hi_sub
          rcases List.mem_map.mp hi_fst with ⟨⟨i', p'⟩, hp'_mem, rfl⟩
          have hp'_res := ((hnode_inv.2.2.1 (i', p')).mp hp'_mem).1
          have h1 := (list_find?_fst_some_iff hfst_nd i' p).mpr hp_mem
          have h2 := (list_find?_fst_some_iff hfst_nd i' p').mpr hp'_res
          rw [h1] at h2
          have hpe : p = p' := (Prod.mk.inj (Option.some.inj h2)).2
          exact ⟨p, hpe ▸ hp'_mem, hp_eq⟩
        · intro i hiS hi_not hbd
          rw [hend_eq] at hbd
          by_cases hi_cs : i ∈ (WTree.node cs).leafSet
          · obtain ⟨p, hp_mem, hp_eq⟩ := hl_in i hiS hi_cs
            rw [hp_eq] at hbd
            have hp_sub := (hnode_inv.2.2.1 (i, p)).mpr ⟨hp_mem, hbd⟩
            have hi_fst : i ∈ (WTree.collectParentLists cid (cid + 1) sub_cs).1.map Prod.fst :=
              List.mem_map.mpr ⟨(i, p), hp_sub, rfl⟩
            rw [collectParentLists_fst_eq ((sub_cs.map WTree.treeSize).sum) cid (cid + 1) sub_cs
              (le_refl _)] at hi_fst
            apply hi_not
            simpa [WTree.leafSet, List.mem_toFinset, WTree.leafList_node] using hi_fst
          · exact hl_out i hiS hi_cs ⟨le_trans (Nat.le_of_succ_le hni1) hbd.1,
              lt_of_lt_of_le hbd.2 hni2⟩
        · intro cid' hcid'_k hgt' hlt'
          rw [hend_eq] at hlt'
          obtain ⟨p, hp_mem, hp_eq⟩ := hn_in cid' hcid'_k
            (lt_of_le_of_lt (Nat.le_of_succ_le hni1) hgt') (lt_of_lt_of_le hlt' hni2)
          exact ⟨p, (hnode_inv.2.2.2.2 (cid', p)).mpr ⟨hp_mem, hgt', hlt'⟩, hp_eq⟩
        · intro cid' hcid'_k hge' hcid'_d hbd
          rw [hend_eq] at hge' hbd
          by_cases hlt_res : cid' < res.2.2.2
          · obtain ⟨p, hp_mem, hp_eq⟩ := hn_in cid' hcid'_k (by omega) hlt_res
            rw [hp_eq hcid'_d] at hbd
            have he_sub := (hnode_inv.2.2.2.1 (cid', p)).mpr ⟨hp_mem, hbd⟩
            have hbound := hsub_inv2.2.1 (cid', p) he_sub
            dsimp only at hbound
            rw [hend_eq] at hbound
            omega
          · exact hn_out cid' hcid'_k (Nat.le_of_not_lt hlt_res) hcid'_d
              ⟨le_trans (Nat.le_of_succ_le hni1) hbd.1, lt_of_lt_of_le hbd.2 hni2⟩
      have hchild_nd : childNodes.Nodup := by
        dsimp only [childNodes]
        rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hsubIds_nd)]
        intro ⟨c₁, hc₁⟩ _ ⟨c₂, hc₂⟩ _ hdec_eq
        obtain ⟨s₁, _, ⟨idx₁, hidx₁, hc1_eq⟩, hdec1⟩ := hdec_cid c₁ hc₁
        obtain ⟨s₂, _, ⟨idx₂, hidx₂, hc2_eq⟩, hdec2⟩ := hdec_cid c₂ hc₂
        dsimp only at hdec_eq
        rw [hdec1, hdec2] at hdec_eq
        have hs_eq : s₁ = s₂ := WTree.node.inj hdec_eq
        subst hs_eq
        have hidx_eq : idx₁ = idx₂ := by
          have hget1 : cs[idx₁]? = some (.node s₁) := hidx₁
          have hget2 : cs[idx₂]? = some (.node s₁) := hidx₂
          have hi1_lt : idx₁ < cs.length := by
            by_contra h; simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget1
          have hi2_lt : idx₂ < cs.length := by
            by_contra h; simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget2
          rcases lt_trichotomy idx₁ idx₂ with hlt | heq | hgt
          · exact absurd (hget1.trans hget2.symm)
              (List.nodup_iff_getElem?_ne_getElem?.mp hcs_nd idx₁ idx₂ hlt hi2_lt)
          · exact heq
          · exact absurd (hget2.trans hget1.symm)
              (List.nodup_iff_getElem?_ne_getElem?.mp hcs_nd idx₂ idx₁ hgt hi1_lt)
        apply Subtype.ext
        dsimp only
        rw [hc1_eq, hc2_eq, hidx_eq]
      have hcomb_nd : (leaves ++ childNodes).Nodup := by
        rw [List.nodup_append]
        refine ⟨hleaves_nd, hchild_nd, fun a ha b hb heq => ?_⟩
        subst heq
        rcases (hleaf_iff a).mp ha with ⟨i, rfl, _⟩
        rcases List.mem_map.mp hb with ⟨⟨cid, hcid⟩, _, hdec⟩
        obtain ⟨sub_cs, _, _, hdec'⟩ := hdec_cid cid hcid
        dsimp only at hdec
        have hcontra := hdec.symm.trans hdec'
        cases hcontra
      have hcomb_perm : (leaves ++ childNodes).Perm cs := by
        refine (List.perm_ext_iff_of_nodup hcomb_nd hcs_nd).mpr fun T0 => ?_
        rw [List.mem_append, hleaf_iff]
        constructor
        · rintro (⟨i, rfl, hi⟩ | hb)
          · exact hi
          · rcases List.mem_map.mp hb with ⟨⟨cid, hcid⟩, _, hdec⟩
            obtain ⟨sub_cs, hm, _, hdec'⟩ := hdec_cid cid hcid
            dsimp only at hdec
            exact (hdec.symm.trans hdec') ▸ hm
        · intro hT0
          cases T0 with
          | leaf i => exact Or.inl ⟨i, rfl, hT0⟩
          | node sub_cs =>
              refine Or.inr ?_
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hT0
              let cid := id + 1 + ((cs.take idx).map WTree.internalCount).sum
              have hcid_mem : cid ∈ subIds :=
                (hchild_iff cid).mpr ⟨sub_cs, hT0, idx, List.getElem?_eq_getElem hidx_lt ▸
                  congrArg some hidx_eq, rfl⟩
              refine List.mem_map.mpr ⟨⟨cid, hcid_mem⟩, List.mem_attach _ _, ?_⟩
              obtain ⟨s', _, ⟨idx', hidx', hcid_eq'⟩, hdec⟩ := hdec_cid cid hcid_mem
              dsimp only [cid] at hdec hcid_eq' ⊢
              have hs'_eq : s' = sub_cs := by
                have hi1 : idx' < cs.length := by
                  by_contra h; simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hidx'
                by_cases hidx_lt' : idx < idx'
                · exfalso
                  have hle : ((cs.take idx).map WTree.internalCount).sum +
                      (cs[idx].internalCount) ≤ ((cs.take idx').map WTree.internalCount).sum := by
                    have hsplit := List.take_append_drop idx (cs.take idx')
                    have htake_eq : (cs.take idx').take idx = cs.take idx :=
                      List.take_take.trans (by simp [Nat.min_eq_left hidx_lt'.le])
                    have hmem_drop : cs[idx] ∈ (cs.take idx').drop idx := by
                      rw [List.mem_iff_getElem]
                      refine ⟨0, by simp [Nat.min_eq_left hi1.le]; omega, ?_⟩
                      simp
                    have hsum_d := congrArg (fun l : List (WTree (Fin d)) =>
                      (l.map WTree.internalCount).sum) hsplit
                    rw [htake_eq, List.map_append, List.sum_append] at hsum_d
                    have hmem_s := List.single_le_sum (fun x _ => Nat.zero_le _)
                      (cs[idx].internalCount) (List.mem_map.mpr ⟨cs[idx], hmem_drop, rfl⟩)
                    omega
                  have hpos : 1 ≤ cs[idx].internalCount := by rw [hidx_eq]; simp
                  omega
                · by_cases hidx_gt : idx' < idx
                  · exfalso
                    have hle : ((cs.take idx').map WTree.internalCount).sum +
                        (cs[idx'].internalCount) ≤ ((cs.take idx).map WTree.internalCount).sum := by
                      have hsplit := List.take_append_drop idx' (cs.take idx)
                      have htake_eq : (cs.take idx).take idx' = cs.take idx' :=
                        List.take_take.trans (by simp [Nat.min_eq_left hidx_gt.le])
                      have hmem_drop : cs[idx'] ∈ (cs.take idx).drop idx' := by
                        rw [List.mem_iff_getElem]
                        refine ⟨0, by simp [Nat.min_eq_left hidx_lt.le]; omega, ?_⟩
                        simp
                      have hsum_d := congrArg (fun l : List (WTree (Fin d)) =>
                        (l.map WTree.internalCount).sum) hsplit
                      rw [htake_eq, List.map_append, List.sum_append] at hsum_d
                      have hmem_s := List.single_le_sum (fun x _ => Nat.zero_le _)
                        (cs[idx'].internalCount) (List.mem_map.mpr ⟨cs[idx'], hmem_drop, rfl⟩)
                      omega
                    have hget' : cs[idx'] = .node s' := by
                      have := List.getElem?_eq_getElem hi1; rw [this] at hidx'; exact Option.some.inj hidx'
                    have hpos : 1 ≤ cs[idx'].internalCount := by rw [hget']; simp
                    omega
                  · have heq_idx : idx = idx' := by omega
                    subst heq_idx
                    have := List.getElem?_eq_getElem hidx_lt; rw [this, hidx_eq] at hidx'
                    exact (WTree.node.inj (Option.some.inj hidx')).symm
              rw [hdec, hs'_eq]
      let sorted := (leaves ++ childNodes).mergeSort (fun a b => decide (a.minLeaf hd ≤ b.minLeaf hd))
      have hms_perm : sorted.Perm cs := (List.mergeSort_perm _ _).trans hcomb_perm
      have hsorted_le : sorted.Pairwise (fun a b => a.minLeaf hd ≤ b.minLeaf hd) := by
        have hms := List.pairwise_mergeSort (l := leaves ++ childNodes)
          (le := fun a b => decide (a.minLeaf hd ≤ b.minLeaf hd))
          (fun _ _ _ => by simp only [decide_eq_true_eq]; exact le_trans)
          (fun a b => by
            rcases le_total (a.minLeaf hd) (b.minLeaf hd) with h | h <;> simp [h])
        exact List.Pairwise.imp (fun {a b} h => of_decide_eq_true h) hms
      have hcs_pw_disj : sorted.Pairwise (fun a b => Disjoint a.leafSet b.leafSet) :=
        list_pairwise_of_perm_symm (fun hab => hab.symm) hV_ch.2.2.1 hms_perm
      have hsorted_lt : sorted.Pairwise (fun a b => a.minLeaf hd < b.minLeaf hd) := by
        refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
        have hle := List.pairwise_iff_getElem.mp hsorted_le i j hi hj hij
        have hdisj := List.pairwise_iff_getElem.mp hcs_pw_disj i j hi hj hij
        have hi_cs : sorted[i] ∈ cs := hms_perm.subset (List.getElem_mem hi)
        have hj_cs : sorted[j] ∈ cs := hms_perm.subset (List.getElem_mem hj)
        have ha_mem := (WTree.minLeaf_spec hd (hV_ch.2.1 sorted[i] hi_cs).1.1).1
        have hb_mem := (WTree.minLeaf_spec hd (hV_ch.2.1 sorted[j] hj_cs).1.1).1
        have hne : sorted[i].minLeaf hd ≠ sorted[j].minLeaf hd := fun heq =>
          Finset.disjoint_left.mp hdisj ha_mem (heq ▸ hb_mem)
        exact lt_of_le_of_ne hle hne
      have hcs_lt : cs.Pairwise (fun a b => a.minLeaf hd < b.minLeaf hd) := by
        rw [← List.pairwise_map]
        exact hSort.1
      congr 1
      exact list_eq_of_perm_pairwise_lt (WTree.minLeaf hd) hms_perm hsorted_lt hcs_lt

/-- `decodeCanon` is a left inverse to `WTree.canonEncode` on all canonical reduced trees on `S`. -/
theorem decodeCanon_canonEncode {d : Nat} (hd : 0 < d) {S : Finset (Fin d)}
    {T : WTree (Fin d)} (hV : T.ValidOn S) (hR : T.Reduced) (hS : T.Sorted hd) :
    decodeCanon hd S (T.canonEncode hd) = T := by
  cases T with
  | leaf i =>
      simp only [WTree.canonEncode, decodeCanon, ↓reduceIte]
      have hls : [i].Perm S.toList := by
        have hnd : S.toList.Nodup := Finset.nodup_toList S
        refine (List.perm_ext_iff_of_nodup (List.nodup_singleton i) hnd).mpr fun x => ?_
        have hxs : (WTree.leaf i).leafSet = S := hV.2.2
        rw [← hxs]
        simp only [WTree.leafSet, List.mem_toFinset, WTree.leafList_leaf, Finset.mem_toList,
          List.mem_singleton]
      have hS_eq : S.toList = [i] := (List.perm_singleton.mp hls.symm)
      simp [hS_eq]
  | node cs =>
      have hk_bd : (WTree.node cs).internalCount < d := by
        have h1 := WTree.internalCount_succ_le_leafList_length hR
        have hll_len : (WTree.node cs).leafList.length = S.card := by
          rw [← hV.2.2]
          simp only [List.toFinset_card_of_nodup hV.2.1]
        have hScard : S.card ≤ d := (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
        omega
      have hk_val : (WTree.node cs).internalCount = 1 + (cs.map WTree.internalCount).sum :=
        WTree.internalCount_node cs
      have hk_pos : 0 < 1 + (cs.map WTree.internalCount).sum := by omega
      have hres_next := collectParentLists_nextId ((cs.map WTree.treeSize).sum) 0 1 cs (le_refl _)
      have hk_lt : 1 + (cs.map WTree.internalCount).sum < d := by omega
      simp only [WTree.canonEncode, decodeCanon, dite_eq_left hk_lt, hk_pos.ne', ↓reduceIte]
      set res := WTree.collectParentLists 0 1 cs
      have hinv := collectParentLists_invariants ((cs.map WTree.treeSize).sum) 0 1 cs
        (le_refl _) (by omega)
      dsimp only at hinv
      have hfst_nd : (res.1.map Prod.fst).Nodup := by
        rw [collectParentLists_fst_eq ((cs.map WTree.treeSize).sum) 0 1 cs (le_refl _)]
        simpa [WTree.leafList_node] using hV.2.1
      refine decodeNode_of_collect hd S _ hk_lt _ _ ((cs.map WTree.treeSize).sum) S
        (Finset.Subset.refl S) 0 cs (le_refl _) (by rw [hres_next]) hV hS ?_
        (fun i hS_mem hnot => absurd (by
          change i ∈ (WTree.node cs).leafList.toFinset
          rw [hV.2.2]; exact hS_mem) hnot) ?_ ?_
      · intro i _ hi_ls
        have hi_fst : i ∈ res.1.map Prod.fst := by
          rw [collectParentLists_fst_eq ((cs.map WTree.treeSize).sum) 0 1 cs (le_refl _)]
          simpa [WTree.leafList_node, WTree.leafSet, List.mem_toFinset] using hi_ls
        rcases List.mem_map.mp hi_fst with ⟨⟨i', p⟩, hp_mem, rfl⟩
        refine ⟨p, hp_mem, ?_⟩
        rw [((list_find?_fst_some_iff hfst_nd i' p).mpr hp_mem)]
        have hp_bd : p < d := by
          dsimp only [res] at hres_next
          rcases hinv.1 (i', p) hp_mem with h0 | ⟨_, h2⟩ <;> omega
        simp [hp_bd]
      · intro cid _ hgt hlt_res
        have hcid_mem : cid ∈ res.2.1.map Prod.fst := by
          have hcov : ∀ (sz pid nextId : Nat) (l : List (WTree (Fin d))),
              (l.map WTree.treeSize).sum ≤ sz → ∀ c, nextId ≤ c →
                c < (WTree.collectParentLists pid nextId l).2.2.2 →
                c ∈ (WTree.collectParentLists pid nextId l).2.1.map Prod.fst := by
            intro sz
            induction sz with
            | zero =>
                intro pid nextId l hl c hc1 hc2
                cases l with
                | nil => simp [collectParentLists_nil] at hc2; omega
                | cons a rest =>
                    exfalso
                    simp only [List.map_cons, List.sum_cons] at hl
                    have ha : 1 ≤ a.treeSize := by cases a <;> simp
                    omega
            | succ sz ih' =>
                intro pid nextId l hl c hc1 hc2
                cases l with
                | nil => simp [collectParentLists_nil] at hc2; omega
                | cons a rest =>
                    cases a with
                    | leaf _ =>
                        rw [collectParentLists_leaf] at hc2 ⊢
                        exact ih' pid nextId rest (by
                          simp only [List.map_cons, List.sum_cons, WTree.treeSize_leaf] at hl; omega)
                          c hc1 hc2
                    | node sub =>
                        rw [collectParentLists_node] at hc2 ⊢
                        rw [List.map_cons, List.mem_cons, List.map_append, List.mem_append]
                        by_cases hcz : c = nextId
                        · exact Or.inl hcz
                        · have hnext_sub := collectParentLists_nextId sz nextId (nextId + 1) sub (by
                              simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hl; omega)
                          by_cases hcs : c < (WTree.collectParentLists nextId (nextId + 1) sub).2.2.2
                          · exact Or.inr (Or.inl (ih' nextId (nextId + 1) sub (by
                                simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hl
                                omega) c (by omega) hcs))
                          · exact Or.inr (Or.inr (ih' pid _ rest (by
                                simp only [List.map_cons, List.sum_cons, WTree.treeSize_node] at hl
                                omega) c (Nat.le_of_not_lt hcs) hc2))
          exact hcov ((cs.map WTree.treeSize).sum) 0 1 cs (le_refl _) cid hgt hlt_res
        rcases List.mem_map.mp hcid_mem with ⟨⟨c', p⟩, hp_mem, hce⟩
        dsimp only at hce
        rw [hce] at hp_mem
        refine ⟨p, hp_mem, fun hcid_d => ?_⟩
        rw [(list_find?_fst_some_iff hinv.2.2.1 cid p).mpr hp_mem]
        have hp_bd : p < d := by
          dsimp only [res] at hres_next
          rcases (hinv.2.1 (cid, p) hp_mem).2.2 with h0 | ⟨_, h2⟩ <;> omega
        simp [hp_bd]
      · intro cid hcid_k hge _ _
        exfalso; rw [hres_next] at hge; omega

/-- Finite collection of all canonical reduced `WTree (Fin d)` trees on `S` of depth `≤ Δ`. -/
noncomputable def allValidCanonicalTreesOn {d : Nat} (hd : 0 < d) (S : Finset (Fin d))
    (Δ : Nat) : Finset (WTree (Fin d)) :=
  @Finset.filter (WTree (Fin d)) (ValidCanonicalTreeOn hd S Δ) (Classical.decPred _)
    ((Finset.univ : Finset (Fin d × (Fin d → Fin d) × (Fin d → Fin d))).image
      (decodeCanon hd S))

/-- Membership in `allValidCanonicalTreesOn hd S Δ` characterizes `ValidCanonicalTreeOn`. -/
theorem mem_allValidCanonicalTreesOn {d : Nat} (hd : 0 < d) {S : Finset (Fin d)} {Δ : Nat}
    {T : WTree (Fin d)} :
    T ∈ allValidCanonicalTreesOn hd S Δ ↔ ValidCanonicalTreeOn hd S Δ T := by
  unfold allValidCanonicalTreesOn
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hV⟩; exact hV
  · intro hV
    exact ⟨⟨T.canonEncode hd, decodeCanon_canonEncode hd hV.1 hV.2.1 hV.2.2.1⟩, hV⟩

/-- **`Lemma 12` Canonical Tree Count Upper Bound:**
`(allValidCanonicalTreesOn hd S Δ).card ≤ d ^ (3 * d)`. -/
theorem card_allValidCanonicalTreesOn_le {d : Nat} (hd : 0 < d) (S : Finset (Fin d)) (Δ : Nat) :
    (allValidCanonicalTreesOn hd S Δ).card ≤ d ^ (3 * d) := by
  unfold allValidCanonicalTreesOn
  refine (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans ((Finset.card_image_le).trans ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const]
  have h1 : d * (d ^ d * d ^ d) = d ^ (2 * d + 1) := by
    rw [← pow_add, ← pow_succ']
    ring_nf
  rw [h1]
  exact Nat.pow_le_pow_right hd (by omega)

/-- Existence of a canonical reduced tree on `S` of depth `≤ 1` whenever `S.Nonempty`. -/
theorem exists_validCanonicalTreeOn_depth_one {d : Nat} (hd : 0 < d) {S : Finset (Fin d)}
    (hS : S.Nonempty) :
    ∃ T : WTree (Fin d), ValidCanonicalTreeOn hd S 1 T := by
  rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr hS) with h1 | h2
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1.symm
    refine ⟨.leaf x, ?_, by simp, by simp, by simp⟩
    exact ⟨WTree.nonEmptyChildren_leaf x, by simp [WTree.leafList_leaf], by simp⟩
  · let T0 : WTree (Fin d) := .node (S.toList.map WTree.leaf)
    have hV0 : T0.ValidOn S := by
      have hll : T0.leafList = S.toList := by
        simp only [T0, WTree.leafList_node, List.map_map, Function.comp_def, WTree.leafList_leaf]
        have hflat : ∀ l : List (Fin d), (l.map fun x => [x]).flatten = l := fun l => by
          induction l with | nil => rfl | cons a as ih => simp [ih]
        exact hflat S.toList
      refine ⟨?_, ?_, ?_⟩
      · rw [WTree.nonEmptyChildren_node]
        exact ⟨by simp [Finset.nonempty_iff_ne_empty.mp hS], fun c hc => by
          rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; simp⟩
      · rw [hll]; exact Finset.nodup_toList S
      · rw [hll]; exact Finset.toList_toFinset S
    have hR0 : T0.Reduced := by
      rw [WTree.reduced_node]
      refine ⟨?_, fun c hc => by rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; simp⟩
      simp only [List.length_map, Finset.length_toList]; omega
    have hD0 : T0.depth ≤ 1 := by
      simp only [T0, WTree.depth_node, List.map_map, Function.comp_def, WTree.depth_leaf]
      have : listMax (S.toList.map fun _ => 0) ≤ 0 := listMax_le_iff.mpr fun x hx => by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
      omega
    have hcan := WTree.canonicalize_spec hd (fun _ => (0 : ℚ)) hV0 hR0
    exact ⟨T0.canonicalize hd, hcan.1, hcan.2.1, hcan.2.2.1, hcan.2.2.2.1 ▸ hD0⟩

/-- `Treebias_Δ(α)`: minimum `T.pathBias α` over canonical reduced trees of depth `≤ Δ` covering
`Finset.univ` (returning `0` when `Δ = 0` and `2 ≤ d` or `d = 0`). -/
noncomputable def treeBias (Δ : Nat) {d : Nat} (α : Fin d → ℚ) : ℚ :=
  if h : 0 < d ∧ 1 ≤ Δ then
    letI : Nonempty (Fin d) := ⟨⟨0, h.1⟩⟩
    ((allValidCanonicalTreesOn h.1 Finset.univ Δ).image (WTree.pathBias α)).min'
      (Finset.image_nonempty.mpr (by
        obtain ⟨T, hT⟩ := exists_validCanonicalTreeOn_depth_one h.1 Finset.univ_nonempty
        exact ⟨T, (mem_allValidCanonicalTreesOn h.1).mpr
          ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.trans h.2⟩⟩))
  else 0

/-- `Nodebias_Δ(α)`: minimum `T.nodeBias α` over canonical reduced trees of depth `≤ Δ` covering
`Finset.univ`. -/
noncomputable def nodeBiasDelta (Δ : Nat) {d : Nat} (α : Fin d → ℚ) : ℚ :=
  if h : 0 < d ∧ 1 ≤ Δ then
    letI : Nonempty (Fin d) := ⟨⟨0, h.1⟩⟩
    ((allValidCanonicalTreesOn h.1 Finset.univ Δ).image (WTree.nodeBias α)).min'
      (Finset.image_nonempty.mpr (by
        obtain ⟨T, hT⟩ := exists_validCanonicalTreeOn_depth_one h.1 Finset.univ_nonempty
        exact ⟨T, (mem_allValidCanonicalTreesOn h.1).mpr
          ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.trans h.2⟩⟩))
  else 0

/-- Any valid reduced tree on `Finset.univ` of depth `≤ Δ` upper-bounds `treeBias Δ α`. -/
theorem treeBias_le_of_valid {d Δ : Nat} (hd : 0 < d) (hΔ : 1 ≤ Δ) (α : Fin d → ℚ)
    {T : WTree (Fin d)} (hV : T.ValidOn Finset.univ) (hR : T.Reduced) (hD : T.depth ≤ Δ) :
    treeBias Δ α ≤ T.pathBias α := by
  have hcan := WTree.canonicalize_spec hd α hV hR
  rw [← hcan.2.2.2.2.1]
  unfold treeBias
  rw [dite_eq_left ⟨hd, hΔ⟩]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨T.canonicalize hd,
    (mem_allValidCanonicalTreesOn hd).mpr ⟨hcan.1, hcan.2.1, hcan.2.2.1, hcan.2.2.2.1 ▸ hD⟩, rfl⟩)

/-- `treeBias Δ α` is attained by some `ValidCanonicalTreeOn`. -/
theorem exists_tree_eq_treeBias {d Δ : Nat} (hd : 0 < d) (hΔ : 1 ≤ Δ) (α : Fin d → ℚ) :
    ∃ T : WTree (Fin d), ValidCanonicalTreeOn hd Finset.univ Δ T ∧ T.pathBias α = treeBias Δ α := by
  unfold treeBias
  rw [dite_eq_left ⟨hd, hΔ⟩]
  obtain ⟨T, hT, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((allValidCanonicalTreesOn hd Finset.univ Δ).image (WTree.pathBias α)) _)
  exact ⟨T, (mem_allValidCanonicalTreesOn hd).mp hT, hEq⟩

/-- Any valid reduced tree on `Finset.univ` of depth `≤ Δ` upper-bounds `nodeBiasDelta Δ α`. -/
theorem nodeBiasDelta_le_of_valid {d Δ : Nat} (hd : 0 < d) (hΔ : 1 ≤ Δ) (α : Fin d → ℚ)
    {T : WTree (Fin d)} (hV : T.ValidOn Finset.univ) (hR : T.Reduced) (hD : T.depth ≤ Δ) :
    nodeBiasDelta Δ α ≤ T.nodeBias α := by
  have hcan := WTree.canonicalize_spec hd α hV hR
  rw [← hcan.2.2.2.2.2]
  unfold nodeBiasDelta
  rw [dite_eq_left ⟨hd, hΔ⟩]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨T.canonicalize hd,
    (mem_allValidCanonicalTreesOn hd).mpr ⟨hcan.1, hcan.2.1, hcan.2.2.1, hcan.2.2.2.1 ▸ hD⟩, rfl⟩)

/-- `nodeBiasDelta Δ α` is attained by some `ValidCanonicalTreeOn`. -/
theorem exists_tree_eq_nodeBiasDelta {d Δ : Nat} (hd : 0 < d) (hΔ : 1 ≤ Δ) (α : Fin d → ℚ) :
    ∃ T : WTree (Fin d), ValidCanonicalTreeOn hd Finset.univ Δ T ∧
      T.nodeBias α = nodeBiasDelta Δ α := by
  unfold nodeBiasDelta
  rw [dite_eq_left ⟨hd, hΔ⟩]
  obtain ⟨T, hT, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((allValidCanonicalTreesOn hd Finset.univ Δ).image (WTree.nodeBias α)) _)
  exact ⟨T, (mem_allValidCanonicalTreesOn hd).mp hT, hEq⟩

/-- `0 ≤ treeBias Δ α`. -/
theorem treeBias_nonneg (Δ : Nat) {d : Nat} (α : Fin d → ℚ) : 0 ≤ treeBias Δ α := by
  by_cases h : 0 < d ∧ 1 ≤ Δ
  · obtain ⟨T, _, hEq⟩ := exists_tree_eq_treeBias h.1 h.2 α
    rw [← hEq]; exact WTree.pathBias_nonneg α T
  · simp [treeBias, h]

/-- `0 ≤ nodeBiasDelta Δ α`. -/
theorem nodeBiasDelta_nonneg (Δ : Nat) {d : Nat} (α : Fin d → ℚ) : 0 ≤ nodeBiasDelta Δ α := by
  by_cases h : 0 < d ∧ 1 ≤ Δ
  · obtain ⟨T, _, hEq⟩ := exists_tree_eq_nodeBiasDelta h.1 h.2 α
    rw [← hEq]; exact WTree.nodeBias_nonneg α T
  · simp [nodeBiasDelta, h]

/-- **Proposition 17 (`lst22_prop17_nodeBias_treeBias_equiv`):**
For `2 ≤ d` and `1 ≤ Δ`:
`Nodebias_Δ(α) ≤ Treebias_Δ(α) + |∑ i : Fin d, α i| ≤ Δ · Nodebias_Δ(α)`. -/
theorem lst22_prop17_nodeBias_treeBias_equiv {d Δ : Nat} (hd : 2 ≤ d) (hΔ : 1 ≤ Δ)
    (α : Fin d → ℚ) :
    nodeBiasDelta Δ α ≤ treeBias Δ α + |∑ i : Fin d, α i| ∧
      treeBias Δ α + |∑ i : Fin d, α i| ≤ (Δ : ℚ) * nodeBiasDelta Δ α := by
  have hd0 : 0 < d := by omega
  obtain ⟨T_pb, hV_pb, hEq_pb⟩ := exists_tree_eq_treeBias hd0 hΔ α
  obtain ⟨T_nb, hV_nb, hEq_nb⟩ := exists_tree_eq_nodeBiasDelta hd0 hΔ α
  have hsum_eq_of_valid : ∀ {T : WTree (Fin d)}, T.ValidOn Finset.univ →
      T.sumVal α = ∑ i : Fin d, α i := fun {T} hV => by
    rw [WTree.sumVal_eq_leafList_sum, ← List.sum_toFinset α hV.2.1]
    have hls : T.leafList.toFinset = Finset.univ := hV.2.2
    rw [hls]
  have hdep_ge1 : ∀ {T : WTree (Fin d)}, T.ValidOn Finset.univ → 1 ≤ T.depth := fun {T} hV => by
    cases hT : T with
    | leaf i =>
        exfalso
        have hls := hV.2.2
        rw [hT, WTree.leafList_leaf, List.toFinset_cons, List.toFinset_nil] at hls
        have hc := congrArg Finset.card hls
        simp at hc; omega
    | node _ => simp
  have h1 := lst22_prop17_tree_nodeBias_equiv α (hdep_ge1 hV_pb.1) hV_pb.2.2.2
  have hsum_pb := hsum_eq_of_valid hV_pb.1
  have hle_nb : nodeBiasDelta Δ α ≤ T_pb.nodeBias α :=
    nodeBiasDelta_le_of_valid hd0 hΔ α hV_pb.1 hV_pb.2.1 hV_pb.2.2.2
  have hnb_ub : nodeBiasDelta Δ α ≤ treeBias Δ α + |∑ i : Fin d, α i| := by
    rw [hsum_pb, hEq_pb] at h1
    linarith [h1.1, hle_nb]
  have h2 := lst22_prop17_tree_nodeBias_equiv α (hdep_ge1 hV_nb.1) hV_nb.2.2.2
  have hsum_nb := hsum_eq_of_valid hV_nb.1
  have hle_pb : treeBias Δ α ≤ T_nb.pathBias α :=
    treeBias_le_of_valid hd0 hΔ α hV_nb.1 hV_nb.2.1 hV_nb.2.2.2
  have hpb_ub : treeBias Δ α + |∑ i : Fin d, α i| ≤ (Δ : ℚ) * nodeBiasDelta Δ α := by
    rw [hsum_nb, hEq_nb] at h2
    linarith [h2.2, hle_pb]
  exact ⟨hnb_ub, hpb_ub⟩


private def qFloor (r : ℚ) : Nat :=
  r.num.toNat / r.den

private theorem qFloor_le {r : ℚ} (hr : 0 ≤ r) : ((qFloor r : Nat) : ℚ) ≤ r := by
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.den_pos
  have hnum_nn : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr hr
  have hdiv : ((qFloor r * r.den : Nat) : ℚ) ≤ (r.num.toNat : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self r.num.toNat r.den
  have hnum_q : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  rw [Nat.cast_mul] at hdiv
  nth_rw 2 [← Rat.num_div_den r]
  rw [le_div_iff₀ hden_pos, ← hnum_q]
  exact hdiv

private theorem lt_qFloor_add_one {r : ℚ} (hr : 0 ≤ r) : r < ((qFloor r : Nat) : ℚ) + 1 := by
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.den_pos
  have hnum_nn : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr hr
  have hdiv_lt : r.num.toNat < (qFloor r + 1) * r.den := by
    have hdm := Nat.div_add_mod r.num.toNat r.den
    have hmod := Nat.mod_lt r.num.toNat r.den_pos
    dsimp only [qFloor]
    nlinarith
  have hdiv_q : (r.num.toNat : ℚ) < ((qFloor r : ℚ) + 1) * (r.den : ℚ) := by
    have : (r.num.toNat : ℚ) < (((qFloor r + 1) * r.den : Nat) : ℚ) := by exact_mod_cast hdiv_lt
    push_cast at this; exact this
  have hnum_q : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  nth_rw 1 [← Rat.num_div_den r]
  rw [div_lt_iff₀ hden_pos, ← hnum_q]
  exact hdiv_q

/-- **Generalized Dirichlet Principle (`lst22_lemma9_generalized_dirichlet`, Lemma 9):**
For `α : Fin N → ℚ` with `∀ i ∈ P ∪ Q, |α i| ≤ 1`, disjoint sets `P` (nonnegative elements,
`|P| ≥ d`) and `Q` (nonpositive elements, `|Q| ≥ d`), and any integer `2 ≤ t ≤ 2 * d`, there
exists a nonempty subset `T ⊆ P ∪ Q` with `1 ≤ T.card ≤ t` and
`|∑ i ∈ T, α i| ≤ 4 / (t - 1)`. -/
theorem lst22_lemma9_generalized_dirichlet {N d t : Nat}
    (α : Fin N → ℚ) (P Q : Finset (Fin N)) (hdisj : Disjoint P Q)
    (hdP : d ≤ P.card) (hdQ : d ≤ Q.card)
    (hP_nn : ∀ i ∈ P, 0 ≤ α i) (hQ_np : ∀ j ∈ Q, α j ≤ 0)
    (hbnd : ∀ i ∈ P ∪ Q, |α i| ≤ 1)
    (ht2 : 2 ≤ t) (ht2d : t ≤ 2 * d) :
    ∃ T : Finset (Fin N), T ⊆ P ∪ Q ∧ T.Nonempty ∧ T.card ≤ t ∧
      |∑ i ∈ T, α i| ≤ 4 / ((t : ℚ) - 1) := by
  classical
  let ℓ : Nat := t / 2
  have hℓ1 : 1 ≤ ℓ := by dsimp only [ℓ]; omega
  have h2ℓ_le : 2 * ℓ ≤ t := by dsimp only [ℓ]; omega
  have ht1_le : t - 1 ≤ 2 * ℓ := by dsimp only [ℓ]; omega
  have hℓ_le_d : ℓ ≤ d := by omega
  have hℓ_pos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
  have ht1_pos : (0 : ℚ) < (t : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht2
    linarith
  have h2div_le : 2 / (ℓ : ℚ) ≤ 4 / ((t : ℚ) - 1) := by
    rw [div_le_div_iff₀ hℓ_pos ht1_pos]
    have ht1_q : (t : ℚ) - 1 ≤ 2 * (ℓ : ℚ) := by
      have : ((t - 1 : Nat) : ℚ) ≤ ((2 * ℓ : Nat) : ℚ) := by exact_mod_cast ht1_le
      rw [Nat.cast_sub (by omega), Nat.cast_one] at this
      push_cast at this; linarith
    linarith
  by_cases hsmall : ∃ x ∈ P ∪ Q, |α x| ≤ 2 / (ℓ : ℚ)
  · rcases hsmall with ⟨x, hx, hax⟩
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.singleton_nonempty x, ?_, ?_⟩
    · simp; omega
    · simpa using hax.trans h2div_le
  · push Not at hsmall
    obtain ⟨P0, hP0_sub, hP0_card⟩ := Finset.exists_subset_card_eq (hℓ_le_d.trans hdP)
    obtain ⟨Q0, hQ0_sub, hQ0_card⟩ := Finset.exists_subset_card_eq (hℓ_le_d.trans hdQ)
    let xs : Fin ℓ → Fin N := fun k => (P0.orderEmbOfFin hP0_card) k
    let ys : Fin ℓ → Fin N := fun k => (Q0.orderEmbOfFin hQ0_card) k
    have hxs_inj : Function.Injective xs := (P0.orderEmbOfFin hP0_card).injective
    have hys_inj : Function.Injective ys := (Q0.orderEmbOfFin hQ0_card).injective
    have hxs_mem : ∀ k : Fin ℓ, xs k ∈ P := fun k =>
      hP0_sub (Finset.orderEmbOfFin_mem P0 hP0_card k)
    have hys_mem : ∀ k : Fin ℓ, ys k ∈ Q := fun k =>
      hQ0_sub (Finset.orderEmbOfFin_mem Q0 hQ0_card k)
    let xval : Fin ℓ → ℚ := fun k => α (xs k)
    let yval : Fin ℓ → ℚ := fun k => -α (ys k)
    have hx_gt : ∀ k : Fin ℓ, 2 / (ℓ : ℚ) < xval k := fun k => by
      have hmem := hxs_mem k
      have hgt := hsmall (xs k) (Finset.mem_union_left Q hmem)
      have hnn := hP_nn (xs k) hmem
      dsimp only [xval]; rwa [abs_of_nonneg hnn] at hgt
    have hx_le : ∀ k : Fin ℓ, xval k ≤ 1 := fun k => by
      have hmem := hxs_mem k
      have hb := hbnd (xs k) (Finset.mem_union_left Q hmem)
      have hnn := hP_nn (xs k) hmem
      dsimp only [xval]; rwa [abs_of_nonneg hnn] at hb
    have hy_gt : ∀ k : Fin ℓ, 2 / (ℓ : ℚ) < yval k := fun k => by
      have hmem := hys_mem k
      have hgt := hsmall (ys k) (Finset.mem_union_right P hmem)
      have hnp := hQ_np (ys k) hmem
      dsimp only [yval]; rwa [abs_of_nonpos hnp] at hgt
    have hy_le : ∀ k : Fin ℓ, yval k ≤ 1 := fun k => by
      have hmem := hys_mem k
      have hb := hbnd (ys k) (Finset.mem_union_right P hmem)
      have hnp := hQ_np (ys k) hmem
      dsimp only [yval]; rwa [abs_of_nonpos hnp] at hb
    let u : Fin (ℓ + 1) → ℚ := fun i => ∑ k : Fin ℓ, if k.val < i.val then xval k else 0
    let v : Fin (ℓ + 1) → ℚ := fun j => ∑ k : Fin ℓ, if k.val < j.val then yval k else 0
    have hu_nn : ∀ i, 0 ≤ u i := fun i =>
      Finset.sum_nonneg fun k _ => by split_ifs; exact le_trans (by positivity) (hx_gt k).le; exact le_rfl
    have hv_nn : ∀ j, 0 ≤ v j := fun j =>
      Finset.sum_nonneg fun k _ => by split_ifs; exact le_trans (by positivity) (hy_gt k).le; exact le_rfl
    have hu_le : ∀ i, u i ≤ (ℓ : ℚ) := fun i => by
      calc u i ≤ ∑ _k : Fin ℓ, (1 : ℚ) := Finset.sum_le_sum fun k _ => by
            split_ifs; exact hx_le k; exact zero_le_one
        _ = (ℓ : ℚ) := by simp
    have hv_le : ∀ j, v j ≤ (ℓ : ℚ) := fun j => by
      calc v j ≤ ∑ _k : Fin ℓ, (1 : ℚ) := Finset.sum_le_sum fun k _ => by
            split_ifs; exact hy_le k; exact zero_le_one
        _ = (ℓ : ℚ) := by simp
    have hu_strict : ∀ {i₁ i₂ : Fin (ℓ + 1)}, i₁ < i₂ → 2 / (ℓ : ℚ) < u i₂ - u i₁ := by
      intro i₁ i₂ hlt
      have hsub : u i₂ - u i₁ =
          ∑ k : Fin ℓ, if i₁.val ≤ k.val ∧ k.val < i₂.val then xval k else 0 := by
        dsimp only [u]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt_v : i₁.val < i₂.val := hlt
        by_cases h1 : k.val < i₁.val
        · have h2 : k.val < i₂.val := lt_trans h1 hlt_v
          simp [h1, h2, Nat.not_le_of_gt h1]
        · have h1ge : i₁.val ≤ k.val := Nat.le_of_not_gt h1
          by_cases h2 : k.val < i₂.val <;> simp [h1, h2, h1ge]
      rw [hsub]
      let k0 : Fin ℓ := ⟨i₁.val, by have := i₂.isLt; omega⟩
      have hk0_cond : i₁.val ≤ k0.val ∧ k0.val < i₂.val := ⟨le_rfl, hlt⟩
      have hterm : xval k0 ≤ ∑ k : Fin ℓ, if i₁.val ≤ k.val ∧ k.val < i₂.val then xval k else 0 := by
        have hle := Finset.single_le_sum
          (f := fun k : Fin ℓ => if i₁.val ≤ k.val ∧ k.val < i₂.val then xval k else 0)
          (fun k _ => by split_ifs; exact le_trans (by positivity) (hx_gt k).le; exact le_rfl)
          (Finset.mem_univ k0)
        simpa [hk0_cond] using hle
      exact (hx_gt k0).trans_le hterm
    have hv_strict : ∀ {j₁ j₂ : Fin (ℓ + 1)}, j₁ < j₂ → 2 / (ℓ : ℚ) < v j₂ - v j₁ := by
      intro j₁ j₂ hlt
      have hsub : v j₂ - v j₁ =
          ∑ k : Fin ℓ, if j₁.val ≤ k.val ∧ k.val < j₂.val then yval k else 0 := by
        dsimp only [v]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt_v : j₁.val < j₂.val := hlt
        by_cases h1 : k.val < j₁.val
        · have h2 : k.val < j₂.val := lt_trans h1 hlt_v
          simp [h1, h2, Nat.not_le_of_gt h1]
        · have h1ge : j₁.val ≤ k.val := Nat.le_of_not_gt h1
          by_cases h2 : k.val < j₂.val <;> simp [h1, h2, h1ge]
      rw [hsub]
      let k0 : Fin ℓ := ⟨j₁.val, by have := j₂.isLt; omega⟩
      have hk0_cond : j₁.val ≤ k0.val ∧ k0.val < j₂.val := ⟨le_rfl, hlt⟩
      have hterm : yval k0 ≤ ∑ k : Fin ℓ, if j₁.val ≤ k.val ∧ k.val < j₂.val then yval k else 0 := by
        have hle := Finset.single_le_sum
          (f := fun k : Fin ℓ => if j₁.val ≤ k.val ∧ k.val < j₂.val then yval k else 0)
          (fun k _ => by split_ifs; exact le_trans (by positivity) (hy_gt k).le; exact le_rfl)
          (Finset.mem_univ k0)
        simpa [hk0_cond] using hle
      exact (hy_gt k0).trans_le hterm
    let w : Fin (ℓ + 1) × Fin (ℓ + 1) → ℚ := fun p => u p.1 + v p.2
    have hℓ2_pos : 0 < ℓ * ℓ := Nat.mul_pos hℓ1 hℓ1
    let bucket : Fin (ℓ + 1) × Fin (ℓ + 1) → Fin (ℓ * ℓ) := fun p =>
      ⟨min (qFloor (w p * (ℓ : ℚ) / 2)) (ℓ * ℓ - 1),
        lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hℓ2_pos Nat.one_pos)⟩
    have hcard_lt : Fintype.card (Fin (ℓ * ℓ)) < Fintype.card (Fin (ℓ + 1) × Fin (ℓ + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      nlinarith
    obtain ⟨p₁, p₂, hp_ne, hp_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt
    have hbucket_bnd : ∀ p : Fin (ℓ + 1) × Fin (ℓ + 1),
        2 * ((bucket p).val : ℚ) / (ℓ : ℚ) ≤ w p ∧
          w p ≤ 2 * (((bucket p).val : ℚ) + 1) / (ℓ : ℚ) := fun p => by
      have hw_nn : 0 ≤ w p := add_nonneg (hu_nn p.1) (hv_nn p.2)
      have hw_le2 : w p ≤ 2 * (ℓ : ℚ) := by
        have := add_le_add (hu_le p.1) (hv_le p.2); dsimp only [w]; linarith
      have hscaled_nn : 0 ≤ w p * (ℓ : ℚ) / 2 := by positivity
      have hscaled_le : w p * (ℓ : ℚ) / 2 ≤ ((ℓ * ℓ : Nat) : ℚ) := by
        push_cast; nlinarith
      by_cases htop : qFloor (w p * (ℓ : ℚ) / 2) < ℓ * ℓ - 1
      · have hbv : (bucket p).val = qFloor (w p * (ℓ : ℚ) / 2) :=
          Nat.min_eq_left htop.le
        rw [hbv]
        have hf_lo : ((qFloor (w p * (ℓ : ℚ) / 2) : Nat) : ℚ) ≤ w p * (ℓ : ℚ) / 2 :=
          qFloor_le hscaled_nn
        have hf_hi : w p * (ℓ : ℚ) / 2 < ((qFloor (w p * (ℓ : ℚ) / 2) : Nat) : ℚ) + 1 :=
          lt_qFloor_add_one hscaled_nn
        constructor
        · rw [div_le_iff₀ hℓ_pos]; linarith
        · rw [le_div_iff₀ hℓ_pos]; linarith
      · have hge : ℓ * ℓ - 1 ≤ qFloor (w p * (ℓ : ℚ) / 2) := Nat.le_of_not_lt htop
        have hbv : (bucket p).val = ℓ * ℓ - 1 := Nat.min_eq_right hge
        rw [hbv]
        have h1 : ((ℓ * ℓ - 1 : Nat) : ℚ) ≤ w p * (ℓ : ℚ) / 2 :=
          (by exact_mod_cast hge : ((ℓ * ℓ - 1 : Nat) : ℚ) ≤ _).trans (qFloor_le hscaled_nn)
        have h2 : (((ℓ * ℓ - 1 : Nat) : ℚ) + 1) = ((ℓ * ℓ : Nat) : ℚ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ * ℓ), Nat.cast_one]; ring
        constructor
        · rw [div_le_iff₀ hℓ_pos]; linarith
        · rw [le_div_iff₀ hℓ_pos, h2]; push_cast at hscaled_le ⊢; linarith
    have hw_diff : |w p₁ - w p₂| ≤ 2 / (ℓ : ℚ) := by
      have hb1 := hbucket_bnd p₁
      have hb2 := hbucket_bnd p₂
      have hbv_eq : ((bucket p₁).val : ℚ) = ((bucket p₂).val : ℚ) := by
        exact_mod_cast congrArg Fin.val hp_eq
      rw [hbv_eq] at hb1
      have hadd1 : 2 * (((bucket p₂).val : ℚ) + 1) / (ℓ : ℚ) -
          2 * ((bucket p₂).val : ℚ) / (ℓ : ℚ) = 2 / (ℓ : ℚ) := by ring
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have extract_pair : ∀ (a₁ a₂ : Fin (ℓ + 1) × Fin (ℓ + 1)),
        a₁.1 < a₂.1 → |w a₁ - w a₂| ≤ 2 / (ℓ : ℚ) →
        ∃ T : Finset (Fin N), T ⊆ P ∪ Q ∧ T.Nonempty ∧ T.card ≤ t ∧
          |∑ i ∈ T, α i| ≤ 4 / ((t : ℚ) - 1) := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hi hwd
      have hj_lt : j₂ < j₁ := by
        by_contra hge
        have hj_le : j₁ ≤ j₂ := Nat.le_of_not_gt hge
        have hu_g := hu_strict hi
        have hv_g : 0 ≤ v j₂ - v j₁ := by
          rcases eq_or_lt_of_le hj_le with rfl | hlt_j
          · simp
          · exact le_trans (by positivity) (hv_strict hlt_j).le
        have hdiff_g : 2 / (ℓ : ℚ) < w (i₂, j₂) - w (i₁, j₁) := by
          dsimp only [w]; linarith
        have := (abs_sub_le_iff.mp hwd).2
        linarith
      let S_pos := (Finset.univ.filter (fun k : Fin ℓ => i₁.val ≤ k.val ∧ k.val < i₂.val)).image xs
      let S_neg := (Finset.univ.filter (fun k : Fin ℓ => j₂.val ≤ k.val ∧ k.val < j₁.val)).image ys
      have hS_pos_sub : S_pos ⊆ P := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hxs_mem k
      have hS_neg_sub : S_neg ⊆ Q := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact hys_mem k
      have hS_disj : Disjoint S_pos S_neg :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.disjoint_left.mp hdisj (hS_pos_sub hx1) (hS_neg_sub hx2)
      have hi1_lt_ℓ : i₁.val < ℓ := by
        have hi_lt : i₁.val < i₂.val := hi
        have hi2_lt : i₂.val < ℓ + 1 := i₂.isLt
        omega
      refine ⟨S_pos ∪ S_neg, Finset.union_subset (hS_pos_sub.trans Finset.subset_union_left)
          (hS_neg_sub.trans Finset.subset_union_right), ?_, ?_, ?_⟩
      · refine ⟨xs ⟨i₁.val, hi1_lt_ℓ⟩, Finset.mem_union_left _ ?_⟩
        exact Finset.mem_image.mpr ⟨⟨i₁.val, hi1_lt_ℓ⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hi⟩, rfl⟩
      · have hc1 : S_pos.card ≤ ℓ := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin ℓ) |>
          le_trans Finset.card_image_le
        have hc2 : S_neg.card ≤ ℓ := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin ℓ) |>
          le_trans Finset.card_image_le
        calc (S_pos ∪ S_neg).card ≤ S_pos.card + S_neg.card := Finset.card_union_le _ _
          _ ≤ ℓ + ℓ := Nat.add_le_add hc1 hc2
          _ ≤ t := by omega
      · rw [Finset.sum_union hS_disj, Finset.sum_image (fun a _ b _ h => hxs_inj h),
          Finset.sum_image (fun a _ b _ h => hys_inj h)]
        have hsp_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin ℓ => i₁.val ≤ k.val ∧ k.val < i₂.val),
            α (xs k)) = u i₂ - u i₁ := by
          change (∑ k ∈ Finset.univ.filter (fun k : Fin ℓ => i₁.val ≤ k.val ∧ k.val < i₂.val),
            xval k) = u i₂ - u i₁
          rw [Finset.sum_filter]
          dsimp only [u]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hi_v : i₁.val < i₂.val := hi
          by_cases h1 : k.val < i₁.val
          · have h2 : k.val < i₂.val := lt_trans h1 hi_v
            simp [h1, h2, Nat.not_le_of_gt h1]
          · have h1ge : i₁.val ≤ k.val := Nat.le_of_not_gt h1
            by_cases h2 : k.val < i₂.val <;> simp [h1, h2, h1ge]
        have hsn_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin ℓ => j₂.val ≤ k.val ∧ k.val < j₁.val),
            α (ys k)) = -(v j₁ - v j₂) := by
          have hneg : (∑ k ∈ Finset.univ.filter (fun k : Fin ℓ => j₂.val ≤ k.val ∧ k.val < j₁.val),
              α (ys k)) =
              -(∑ k ∈ Finset.univ.filter (fun k : Fin ℓ => j₂.val ≤ k.val ∧ k.val < j₁.val),
                yval k) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [yval]
          rw [hneg]
          congr 1
          rw [Finset.sum_filter]
          dsimp only [v]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hj_v : j₂.val < j₁.val := hj_lt
          by_cases h1 : k.val < j₂.val
          · have h2 : k.val < j₁.val := lt_trans h1 hj_v
            simp [h1, h2, Nat.not_le_of_gt h1]
          · have h1ge : j₂.val ≤ k.val := Nat.le_of_not_gt h1
            by_cases h2 : k.val < j₁.val <;> simp [h1, h2, h1ge]
        rw [hsp_eq, hsn_eq]
        have heq_w : u i₂ - u i₁ + -(v j₁ - v j₂) = w (i₂, j₂) - w (i₁, j₁) := by
          dsimp only [w]; ring
        rw [heq_w, abs_sub_comm]
        exact hwd.trans h2div_le
    rcases lt_trichotomy p₁.1 p₂.1 with hi | hi | hi
    · exact extract_pair p₁ p₂ hi hw_diff
    · exfalso
      have hj_ne : p₁.2 ≠ p₂.2 := fun hj => hp_ne (Prod.ext hi hj)
      rcases lt_or_gt_of_ne hj_ne with hj | hj
      · have hgt := hv_strict hj
        have heq : w p₂ - w p₁ = v p₂.2 - v p₁.2 := by dsimp only [w]; rw [hi]; ring
        have := (abs_sub_le_iff.mp hw_diff).2
        linarith
      · have hgt := hv_strict hj
        have heq : w p₁ - w p₂ = v p₁.2 - v p₂.2 := by dsimp only [w]; rw [hi]; ring
        have := (abs_sub_le_iff.mp hw_diff).1
        linarith
    · rw [abs_sub_comm] at hw_diff
      exact extract_pair p₂ p₁ hi hw_diff

/-! ## Section 3: Zero-Weight Imbalance Decay & Integer `WTree` Bias -/

/-- For any word signature `w` (including zero entries `w i = 0`),
`totalAbsWeight w S = posWeight w S + negWeight w S`. -/
theorem totalAbsWeight_eq_pos_add_neg_any {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    totalAbsWeight w S = posWeight w S + negWeight w S := by
  classical
  unfold totalAbsWeight posWeight negWeight posIndices negIndices
  have hdisj : Disjoint (S.filter fun i => 0 < w i) (S.filter fun i => w i < 0) :=
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have hp := (Finset.mem_filter.mp h1).2
      have hn := (Finset.mem_filter.mp h2).2
      omega
  rw [← Finset.sum_union hdisj]
  have hsub : (S.filter (fun i => 0 < w i) ∪ S.filter (fun i => w i < 0)) ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S)
  symm
  refine Finset.sum_subset hsub fun i hi hnotin => ?_
  have h1 : ¬ (0 < w i) := fun h => hnotin (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩))
  have h2 : ¬ (w i < 0) := fun h => hnotin (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))
  have hw0 : w i = 0 := by omega
  simp [hw0]

/-- For any word signature `w` (including zero entries `w i = 0`),
`signedWeight w S = (posWeight w S : ℤ) - (negWeight w S : ℤ)`. -/
theorem signedWeight_eq_pos_sub_neg_any {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    signedWeight w S = (posWeight w S : ℤ) - (negWeight w S : ℤ) := by
  classical
  unfold signedWeight posWeight negWeight
  have hdisj := disjoint_posIndices_negIndices w S
  have hsub : posIndices w S ∪ negIndices w S ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S)
  have hzero : ∑ i ∈ S, w i = ∑ i ∈ posIndices w S ∪ negIndices w S, w i := by
    symm
    refine Finset.sum_subset hsub fun i hi hnotin => ?_
    have h1 : ¬ (0 < w i) := fun h =>
      hnotin (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩))
    have h2 : ¬ (w i < 0) := fun h =>
      hnotin (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))
    omega
  rw [hzero, Finset.sum_union hdisj]
  simp only [Nat.cast_sum]
  have hpos : ∑ i ∈ posIndices w S, w i = ∑ i ∈ posIndices w S, ((w i).natAbs : ℤ) :=
    Finset.sum_congr rfl fun i hi => by have hgt := (Finset.mem_filter.mp hi).2; omega
  have hneg : ∑ i ∈ negIndices w S, w i = -(∑ i ∈ negIndices w S, ((w i).natAbs : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by have hlt := (Finset.mem_filter.mp hi).2; omega
  rw [hpos, hneg]
  ring

/-- **Zero-Weight Imbalance Decay Bound (`evalImbalancedRelRank_le_imbalance_any`):**
For *every* word signature `w` (even when `w j = 0`), every subset `S`, and every polynomial `f`,
`evalImbalancedRelRank F w S f ≤ (1 / 2) ^ (signedWeight w S).natAbs`. -/
theorem evalImbalancedRelRank_le_imbalance_any (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (f : MvPolynomial (WordVar w) F) :
    evalImbalancedRelRank F w S f ≤ (1 / 2 : ℚ) ^ (signedWeight w S).natAbs := by
  unfold evalImbalancedRelRank
  have hrow : (imbalPDMatrix w S f).rank ≤ 2 ^ (2 * posWeight w S) := by
    calc (imbalPDMatrix w S f).rank ≤ Fintype.card (PosMono w S) := matrix_rank_le_card_height _
      _ = 2 ^ (2 * posWeight w S) := card_posMono w S
  have hcol : (imbalPDMatrix w S f).rank ≤ 2 ^ (2 * negWeight w S) := by
    calc (imbalPDMatrix w S f).rank ≤ Fintype.card (NegMono w S) := Matrix.rank_le_card_width _
      _ = 2 ^ (2 * negWeight w S) := card_negMono w S
  have htot := totalAbsWeight_eq_pos_add_neg_any w S
  have hsgn := signedWeight_eq_pos_sub_neg_any w S
  have hexp : 2 * min (posWeight w S) (negWeight w S) + (signedWeight w S).natAbs =
      totalAbsWeight w S := by
    rw [htot, hsgn]
    omega
  have hmin : (imbalPDMatrix w S f).rank ≤ 2 ^ (2 * min (posWeight w S) (negWeight w S)) := by
    by_cases h : posWeight w S ≤ negWeight w S
    · rwa [min_eq_left h]
    · rwa [min_eq_right (Nat.le_of_not_ge h)]
  have hpos_den : (0 : ℚ) < (2 : ℚ) ^ totalAbsWeight w S := by positivity
  rw [div_le_iff₀ hpos_den]
  have h2pow : (1 / 2 : ℚ) ^ (signedWeight w S).natAbs * (2 : ℚ) ^ totalAbsWeight w S =
      (2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) := by
    rw [← hexp, pow_add]
    have hmul : (1 / 2 : ℚ) ^ (signedWeight w S).natAbs * (2 : ℚ) ^ (signedWeight w S).natAbs = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 / 2 : ℚ) ^ (signedWeight w S).natAbs *
          ((2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) *
            (2 : ℚ) ^ (signedWeight w S).natAbs)
        = (2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) *
            ((1 / 2 : ℚ) ^ (signedWeight w S).natAbs * (2 : ℚ) ^ (signedWeight w S).natAbs) := by
          ring
      _ = (2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) := by rw [hmul, mul_one]
  rw [h2pow]
  exact_mod_cast hmin

/-- For *every* word signature `w` (even with `w j = 0`), `evalImbalancedRelRank F w S f ≤ 1`. -/
theorem evalImbalancedRelRank_le_one_any (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (f : MvPolynomial (WordVar w) F) :
    evalImbalancedRelRank F w S f ≤ 1 :=
  (evalImbalancedRelRank_le_imbalance_any F w S f).trans (pow_le_one₀ (by norm_num) (by norm_num))

/-- Integer-valued subtree sum `WTree.natSumVal w T = ∑_{i ∈ T} w i`. -/
def WTree.natSumVal {d : Nat} (w : WordSig d) : WTree (Fin d) → ℤ
  | .leaf i => w i
  | .node cs => (cs.map (WTree.natSumVal w)).sum

/-- Base case of `WTree.natSumVal` at a leaf. -/
@[simp] theorem WTree.natSumVal_leaf {d : Nat} (w : WordSig d) (i : Fin d) :
    WTree.natSumVal w (.leaf i) = w i := by
  rw [WTree.natSumVal]

/-- Recursive equation for `WTree.natSumVal` at an internal node. -/
@[simp] theorem WTree.natSumVal_node {d : Nat} (w : WordSig d) (cs : List (WTree (Fin d))) :
    WTree.natSumVal w (.node cs) = (cs.map (WTree.natSumVal w)).sum := by
  rw [WTree.natSumVal]

/-- Integer `natSumVal` casts directly to `WTree.sumVal (fun i => (w i : ℚ))`. -/
theorem WTree.natSumVal_cast {d : Nat} (w : WordSig d) :
    ∀ T : WTree (Fin d), (T.natSumVal w : ℚ) = T.sumVal (fun i => (w i : ℚ))
  | .leaf i => by simp [WTree.natSumVal_leaf]
  | .node cs => by
      rw [WTree.natSumVal_node, WTree.sumVal_node, Int.cast_list_sum, List.map_map]
      congr 1
      exact List.map_congr_left fun c _ => WTree.natSumVal_cast w c

/-- For any tree `T.ValidOn S`, `T.natSumVal w = signedWeight w S`. -/
theorem WTree.natSumVal_eq_signedWeight {d : Nat} (w : WordSig d) {S : Finset (Fin d)}
    {T : WTree (Fin d)} (hV : T.ValidOn S) :
    T.natSumVal w = signedWeight w S := by
  have hcast : ((T.natSumVal w : ℤ) : ℚ) = ((signedWeight w S : ℤ) : ℚ) := by
    rw [WTree.natSumVal_cast, WTree.sumVal_eq_leafList_sum, ← List.sum_toFinset _ hV.2.1]
    have hls : T.leafList.toFinset = S := hV.2.2
    rw [hls]
    unfold signedWeight
    push_cast
    rfl
  exact_mod_cast hcast

/-- Integer path bias `WTree.natPathBias w T : Nat`, agreeing exactly with
`T.pathBias (fun i => (w i : ℚ))`. -/
def WTree.natPathBias {d : Nat} (w : WordSig d) : WTree (Fin d) → Nat
  | .leaf _ => 0
  | .node cs =>
      listMax (cs.map (WTree.natPathBias w)) +
        (cs.map fun c => (c.natSumVal w).natAbs).sum -
          (cs.map (WTree.natSumVal w)).sum.natAbs

/-- Base case of `WTree.natPathBias` at a leaf. -/
@[simp] theorem WTree.natPathBias_leaf {d : Nat} (w : WordSig d) (i : Fin d) :
    WTree.natPathBias w (.leaf i) = 0 := by
  rw [WTree.natPathBias]

/-- Recursive equation for `WTree.natPathBias` at an internal node. -/
@[simp] theorem WTree.natPathBias_node {d : Nat} (w : WordSig d) (cs : List (WTree (Fin d))) :
    WTree.natPathBias w (.node cs) =
      listMax (cs.map (WTree.natPathBias w)) +
        (cs.map fun c => (c.natSumVal w).natAbs).sum -
          (cs.map (WTree.natSumVal w)).sum.natAbs := by
  rw [WTree.natPathBias]

private theorem int_list_sum_natAbs_le (l : List ℤ) :
    l.sum.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem natAbs_cast_eq_abs_rat (z : ℤ) :
    ((z.natAbs : Nat) : ℚ) = |(z : ℚ)| := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
      simp only [Int.natAbs_negSucc, Int.cast_negSucc, abs_neg]
      rw [abs_of_nonneg (by positivity)]

private theorem listMaxQ_nat_cast (l : List Nat) :
    ((listMax l : Nat) : ℚ) = listMaxQ (l.map (fun n : Nat => (n : ℚ))) := by
  induction l with
  | nil => simp [listMax, listMaxQ]
  | cons a tl ih =>
      simp only [listMax, List.map_cons, listMaxQ]
      rw [Nat.cast_max, ih]

/-- `(T.natPathBias w : ℚ) = T.pathBias (fun i => (w i : ℚ))` for all `T`. -/
theorem WTree.natPathBias_cast {d : Nat} (w : WordSig d) :
    ∀ T : WTree (Fin d), (T.natPathBias w : ℚ) = T.pathBias (fun i => (w i : ℚ))
  | .leaf i => by simp [WTree.natPathBias_leaf, WTree.pathBias, listMaxQ]
  | .node cs => by
      rw [WTree.natPathBias_node, lst22_prop8_pathBias_eq]
      have hsub_le : (cs.map (WTree.natSumVal w)).sum.natAbs ≤
          listMax (cs.map (WTree.natPathBias w)) + (cs.map fun c => (c.natSumVal w).natAbs).sum := by
        have htri : (cs.map (WTree.natSumVal w)).sum.natAbs ≤
            (cs.map fun c => (c.natSumVal w).natAbs).sum := by
          simpa [List.map_map, Function.comp_def] using
            int_list_sum_natAbs_le (cs.map (WTree.natSumVal w))
        omega
      rw [Nat.cast_sub hsub_le, Nat.cast_add, listMaxQ_nat_cast, List.map_map,
        Nat.cast_list_sum, List.map_map]
      simp only [Function.comp_def]
      have hmax : List.map (fun x => (WTree.natPathBias w x : ℚ)) cs =
          List.map (WTree.pathBias fun i => (w i : ℚ)) cs :=
        List.map_congr_left fun c _ => WTree.natPathBias_cast w c
      have hsums : List.map (fun x => ((WTree.natSumVal w x).natAbs : ℚ)) cs =
          List.map (fun u => |u.sumVal (fun i => (w i : ℚ))|) cs :=
        List.map_congr_left fun c _ => by
          rw [← WTree.natSumVal_cast w c, natAbs_cast_eq_abs_rat]
      have hroot : (((cs.map (WTree.natSumVal w)).sum.natAbs : Nat) : ℚ) =
          |(WTree.node cs).sumVal (fun i => (w i : ℚ))| := by
        rw [← WTree.natSumVal_node, ← WTree.natSumVal_cast w (.node cs), natAbs_cast_eq_abs_rat]
      rw [hmax, hsums, hroot]

end PNP.LST22TreebiasDirichletCore
