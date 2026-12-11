/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19CliqueNetworksCore
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# AKK '19 Module 3A: Socket Trees, Cut Flattening Rank, `Claim 6.1`, & `Theorem 1.4 / Lemma 6.2`

This module formalizes the socket-width flattening rank lower-bound framework over arbitrary fields
`[Field K]` (including characteristic `2`), following Section 6 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Verified Results (Zero Black-Boxes, Zero `Spec`s)

1. **Socket Trees & Cut Flattening Rank:** `SocketId`, `socketModes`, `activeSockets`,
   `socketCutFlattening`, `socketCutRank`, `SocketTree`, and `socketWidth`.
2. **`Claim 6.1` (`formOfMap`):** `mapCost_formOfMap_le` (`1 ≤ ℓ ⟹ c(F(A)) ≤ c(A)`) and
   `socketWidth_formOfMap_eq` (`w(F(A)) = w(A)`).
3. **Loop-Agnostic Execution Trees, Pruning, & `Theorem 1.4 / Lemma 6.2`:**
   `exists_execTree_of_binary_exec` (valid with or without loops), `pruneBTree`,
   `socketCutRank_le_subBoundary_vol` (handling empty `W_R`/`W_C` via `Finset.prod_empty = 1`),
   `socketWidth_le_mapCost_of_form`, and `socketWidth_le_mapCost` (`2 ≤ A.numSockets`, `[AKK19-E1]`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19SocketWidthCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.HK71BilinearTensorRankCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.AKK19ParametricMatMulYatesRyserCore
open PNP.AKK19ComposableTensorNetworkCore
open PNP.AKK19KruskalAndCliqueNetworksCore
open PNP.AKK19CliqueNetworksCore

/-! ## Section 1: Socket Trees, Cut Flattenings, `Claim 6.1`, & `Theorem 1.4 / Lemma 6.2` -/

/-- Identifier for the sockets of an `ℓ`-linear map: `some s` denotes the `s`-th input socket
`E_s`, and `none` denotes the output socket `E'`. -/
abbrev SocketId (ℓ : Nat) : Type := Option (Fin ℓ)

/-- Mode set attached to socket `id : SocketId ℓ` of `A`. -/
def _root_.PNP.AKK19SocketedMultilinearNetworkCore.SocketedMultilinearMap.socketModes
    {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) : SocketId ℓ → Finset M
  | some s => A.inSockets s
  | none => A.outSocket

/-- Set of non-empty (active) sockets of `A` (`[AKK19-E1]`). -/
def _root_.PNP.AKK19SocketedMultilinearNetworkCore.SocketedMultilinearMap.activeSockets
    {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) : Finset (SocketId ℓ) :=
  Finset.univ.filter fun id => (A.socketModes id).Nonempty

/-- Membership in `A.activeSockets`. -/
@[simp] theorem _root_.PNP.AKK19SocketedMultilinearNetworkCore.SocketedMultilinearMap.mem_activeSockets
    {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) (id : SocketId ℓ) :
    id ∈ A.activeSockets ↔ (A.socketModes id).Nonempty := by
  unfold SocketedMultilinearMap.activeSockets
  rw [Finset.mem_filter]
  simp

/-- `A.activeSockets.card = A.numSockets`. -/
theorem _root_.PNP.AKK19SocketedMultilinearNetworkCore.SocketedMultilinearMap.activeSockets_card
    {R M : Type} [DecidableEq M] {J : ModeTyping M}
    {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) :
    A.activeSockets.card = A.numSockets := by
  classical
  let inPart : Finset (SocketId ℓ) :=
    ((Finset.univ : Finset (Fin ℓ)).filter fun s => (A.inSockets s).Nonempty).image Option.some
  let outPart : Finset (SocketId ℓ) :=
    if A.outSocket.Nonempty then {none} else ∅
  have hEq : A.activeSockets = inPart ∪ outPart := by
    ext id
    rw [A.mem_activeSockets]
    cases id with
    | none =>
        dsimp only [SocketedMultilinearMap.socketModes, inPart, outPart]
        split_ifs with h <;> simp [h]
    | some s =>
        dsimp only [SocketedMultilinearMap.socketModes, inPart, outPart]
        split_ifs with h <;> simp
  have hDisj : Disjoint inPart outPart := by
    refine Finset.disjoint_left.mpr fun id h1 h2 => ?_
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1
    dsimp only [outPart] at h2
    split_ifs at h2 with h <;> simp at h2
  rw [hEq, Finset.card_union_of_disjoint hDisj]
  have hInCard : inPart.card =
      ((Finset.univ : Finset (Fin ℓ)).filter fun s => (A.inSockets s).Nonempty).card :=
    Finset.card_image_of_injective _ (Option.some_injective _)
  have hOutCard : outPart.card = if A.outSocket.Nonempty then 1 else 0 := by
    dsimp only [outPart]; split_ifs <;> simp
  rw [hInCard, hOutCard]
  rfl

/-- Distinct sockets of `A` have pairwise-disjoint mode sets. -/
theorem _root_.PNP.AKK19SocketedMultilinearNetworkCore.SocketedMultilinearMap.socketModes_pairwise_disjoint
    {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ)
    {id₁ id₂ : SocketId ℓ} (hne : id₁ ≠ id₂) :
    Disjoint (A.socketModes id₁) (A.socketModes id₂) := by
  cases id₁ with
  | none =>
      cases id₂ with
      | none => exact False.elim (hne rfl)
      | some s₂ => exact (A.disjoint_in_out s₂).symm
  | some s₁ =>
      cases id₂ with
      | none => exact A.disjoint_in_out s₁
      | some s₂ => exact A.pairwise_disjoint_in s₁ s₂ (fun h => hne (congrArg Option.some h))

/-- Disjoint sets of sockets have disjoint mode unions. -/
theorem _root_.PNP.AKK19SocketedMultilinearNetworkCore.SocketedMultilinearMap.biUnion_socketModes_disjoint
    {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ)
    {S₁ S₂ : Finset (SocketId ℓ)} (hDisj : Disjoint S₁ S₂) :
    Disjoint (S₁.biUnion A.socketModes) (S₂.biUnion A.socketModes) := by
  refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
  obtain ⟨id₁, hid₁, he₁⟩ := Finset.mem_biUnion.mp h1
  obtain ⟨id₂, hid₂, he₂⟩ := Finset.mem_biUnion.mp h2
  have hne : id₁ ≠ id₂ := fun h => Finset.disjoint_left.mp hDisj hid₁ (h ▸ hid₂)
  exact Finset.disjoint_left.mp (A.socketModes_pairwise_disjoint hne) he₁ he₂

/-- The union of `socketModes` across `activeSockets` equals `A.allModes`. -/
theorem _root_.PNP.AKK19SocketedMultilinearNetworkCore.SocketedMultilinearMap.activeSockets_biUnion_socketModes
    {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) :
    A.activeSockets.biUnion A.socketModes = A.allModes := by
  ext e
  simp only [SocketedMultilinearMap.mem_activeSockets, Finset.mem_biUnion,
    Finset.mem_univ, true_and, SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes,
    Finset.mem_union]
  constructor
  · rintro ⟨id, _, he⟩
    cases id with
    | some s => exact Or.inl ⟨s, he⟩
    | none => exact Or.inr he
  · rintro (⟨s, hes⟩ | hOut)
    · exact ⟨some s, ⟨e, hes⟩, hes⟩
    · exact ⟨none, ⟨e, hOut⟩, hOut⟩

/-- Any subset `S : Finset (SocketId ℓ)` induces a bipartition covering `A.allModes`. -/
theorem _root_.PNP.AKK19SocketedMultilinearNetworkCore.SocketedMultilinearMap.allModes_sub_cut_union
    {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) (S : Finset (SocketId ℓ)) :
    A.allModes ⊆ S.biUnion A.socketModes ∪ (A.activeSockets \ S).biUnion A.socketModes := by
  intro e he
  rw [← A.activeSockets_biUnion_socketModes] at he
  obtain ⟨id, hid, heid⟩ := Finset.mem_biUnion.mp he
  by_cases hS : id ∈ S
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨id, hS, heid⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨id, Finset.mem_sdiff.mpr ⟨hid, hS⟩, heid⟩)

/-- **Cut Flattening Matrix `M(T_S, e)` (`Section 6` of AKK '19):**
flattens `A.coeff` into a matrix with rows indexed by modes in `S` and columns indexed by modes in
`A.activeSockets \ S`. -/
def socketCutFlattening {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap F J ℓ) (S : Finset (SocketId ℓ)) :
    Matrix (ModePos J (S.biUnion A.socketModes))
      (ModePos J ((A.activeSockets \ S).biUnion A.socketModes)) F :=
  fun jR jC => A.coeff (gluePos (A.allModes_sub_cut_union S) jR jC)

/-- **Flattening Rank `rk(M(T_S, e))`:** linear-algebraic rank of `socketCutFlattening A S`. -/
noncomputable def socketCutRank {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap F J ℓ) (S : Finset (SocketId ℓ)) : Nat :=
  (socketCutFlattening A S).rank

/-- Cut flattening rank is invariant under complementation `S ↦ A.activeSockets \ S`. -/
theorem socketCutRank_compl {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap F J ℓ) {S : Finset (SocketId ℓ)} (hS : S ⊆ A.activeSockets) :
    socketCutRank A (A.activeSockets \ S) = socketCutRank A S := by
  have hCompl : A.activeSockets \ (A.activeSockets \ S) = S := Finset.sdiff_sdiff_eq_self hS
  have hColEq : (A.activeSockets \ (A.activeSockets \ S)).biUnion A.socketModes =
      S.biUnion A.socketModes := congrArg (fun X => X.biUnion A.socketModes) hCompl
  have hDisj : Disjoint (S.biUnion A.socketModes) ((A.activeSockets \ S).biUnion A.socketModes) :=
    A.biUnion_socketModes_disjoint Finset.disjoint_sdiff
  have hMat : socketCutFlattening A (A.activeSockets \ S) =
      Matrix.reindex (Equiv.refl _) (equivPosOfEq hColEq.symm)
        (socketCutFlattening A S).transpose := by
    ext jC jR
    simp only [socketCutFlattening, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, Equiv.refl_symm, Equiv.refl_apply]
    congr 1
    funext ⟨e, he⟩
    simp only [gluePos]
    by_cases h1 : e ∈ (A.activeSockets \ S).biUnion A.socketModes
    · have h2 : e ∉ S.biUnion A.socketModes := fun hm => Finset.disjoint_left.mp hDisj hm h1
      simp only [h1, h2, ↓reduceDIte]
    · have h2 : e ∈ S.biUnion A.socketModes := by
        rcases Finset.mem_union.mp (A.allModes_sub_cut_union S he) with hm | hm
        · exact hm
        · exact False.elim (h1 hm)
      simp only [h1, h2, ↓reduceDIte, equivPosOfEq, Equiv.coe_fn_symm_mk, resPos]
  unfold socketCutRank
  rw [hMat, Matrix.rank_reindex, Matrix.rank_transpose]

/-- Cut flattening rank is bounded above by the row mode volume. -/
theorem socketCutRank_le_rowVol {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap F J ℓ) (S : Finset (SocketId ℓ)) :
    socketCutRank A S ≤ J.modeVol (S.biUnion A.socketModes) := by
  have hCard := card_modePos J (S.biUnion A.socketModes)
  exact hCard ▸ Matrix.rank_le_card_height (socketCutFlattening A S)

/-- Cut flattening rank is bounded above by the column mode volume. -/
theorem socketCutRank_le_colVol {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap F J ℓ) (S : Finset (SocketId ℓ)) :
    socketCutRank A S ≤ J.modeVol ((A.activeSockets \ S).biUnion A.socketModes) := by
  have hCard := card_modePos J ((A.activeSockets \ S).biUnion A.socketModes)
  exact hCard ▸ Matrix.rank_le_card_width (socketCutFlattening A S)

/-- A **socket tree** `T_S ∈ S(A)` (`Section 6` of AKK '19): a full binary tree whose leaves are in
bijection with the non-empty sockets `A.activeSockets` (representing a subcubic unrooted tree by
splitting one edge at the root). -/
structure SocketTree {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) where
  -- Underlying binary tree over `SocketId ℓ`.
  tree : BTree (SocketId ℓ)
  -- Every active socket appears at most once as a leaf.
  leaves_nodup : tree.leaves.Nodup
  -- The leaf set equals `A.activeSockets`.
  leaves_eq_active : tree.leaves.toFinset = A.activeSockets

/-- Maximum cut flattening rank over all proper subtrees (i.e., all edges) of a `BTree`. -/
noncomputable def _root_.PNP.GraphBranchWidthAndTreeWidthCore.BTree.socketCutMaxRank
    {F M : Type} [Field F] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap F J ℓ) : BTree (SocketId ℓ) → Nat
  | .leaf _ => 0
  | .node l r =>
      max (socketCutRank A l.leaves.toFinset)
        (max (socketCutRank A r.leaves.toFinset)
          (max (l.socketCutMaxRank A) (r.socketCutMaxRank A)))

/-- Inductive characterization of `BTree.socketCutMaxRank A t ≤ w`. -/
theorem _root_.PNP.GraphBranchWidthAndTreeWidthCore.BTree.socketCutMaxRank_le_iff
    {F M : Type} [Field F] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap F J ℓ) (w : Nat) :
    ∀ t : BTree (SocketId ℓ),
      t.socketCutMaxRank A ≤ w ↔
        match t with
        | .leaf _ => True
        | .node l r =>
            socketCutRank A l.leaves.toFinset ≤ w ∧
            socketCutRank A r.leaves.toFinset ≤ w ∧
            l.socketCutMaxRank A ≤ w ∧
            r.socketCutMaxRank A ≤ w
  | .leaf _ => ⟨fun _ => trivial, fun _ => Nat.zero_le w⟩
  | .node l r => by
      dsimp only [BTree.socketCutMaxRank]
      simp only [Nat.max_le, and_assoc]

/-- Predicate indicating that `sub` is a **proper** subtree of `t` (representing an edge cut of the
unrooted subcubic tree represented by `t`). -/
inductive ProperSubtree {α : Type} : BTree α → BTree α → Prop
  | left_child (l r : BTree α) : ProperSubtree l (.node l r)
  | right_child (l r : BTree α) : ProperSubtree r (.node l r)
  | in_left {sub l r : BTree α} (h : ProperSubtree sub l) : ProperSubtree sub (.node l r)
  | in_right {sub l r : BTree α} (h : ProperSubtree sub r) : ProperSubtree sub (.node l r)

/-- A proper subtree `sub` of `t` satisfies `sub.leaves ⊆ t.leaves` (and `toFinset ⊆`). -/
theorem ProperSubtree.leaves_subset {α : Type} {sub t : BTree α} (h : ProperSubtree sub t) :
    ∀ x, x ∈ sub.leaves → x ∈ t.leaves := by
  induction h with
  | left_child l r => intro x hx; exact List.mem_append_left r.leaves hx
  | right_child l r => intro x hx; exact List.mem_append_right l.leaves hx
  | in_left _ ih => intro x hx; exact List.mem_append_left _ (ih x hx)
  | in_right _ ih => intro x hx; exact List.mem_append_right _ (ih x hx)

/-- `socketCutRank A sub.leaves.toFinset ≤ t.socketCutMaxRank A` for every proper subtree `sub`. -/
theorem socketCutRank_le_socketCutMaxRank {F M : Type} [Field F] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap F J ℓ)
    {sub t : BTree (SocketId ℓ)} (h : ProperSubtree sub t) :
    socketCutRank A sub.leaves.toFinset ≤ t.socketCutMaxRank A := by
  induction h with
  | left_child l r =>
      dsimp only [BTree.socketCutMaxRank]; exact le_max_left _ _
  | right_child l r =>
      dsimp only [BTree.socketCutMaxRank]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  | in_left _ ih =>
      dsimp only [BTree.socketCutMaxRank]
      exact le_trans ih (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  | in_right _ ih =>
      dsimp only [BTree.socketCutMaxRank]
      exact le_trans ih (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Conversely, if `socketCutRank A sub.leaves.toFinset ≤ w` for every proper subtree `sub` of `t`,
then `t.socketCutMaxRank A ≤ w`. -/
theorem socketCutMaxRank_le_of_properSubtrees {F M : Type} [Field F] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap F J ℓ) (w : Nat)
    (t : BTree (SocketId ℓ))
    (hAll : ∀ sub, ProperSubtree sub t → socketCutRank A sub.leaves.toFinset ≤ w) :
    t.socketCutMaxRank A ≤ w := by
  induction t with
  | leaf _ => exact Nat.zero_le w
  | node l r ihl ihr =>
      rw [BTree.socketCutMaxRank_le_iff]
      exact ⟨hAll l (.left_child l r), hAll r (.right_child l r),
        ihl (fun sub hs => hAll sub (.in_left hs)),
        ihr (fun sub hs => hAll sub (.in_right hs))⟩

/-- Width `w(T_S)` of a socket tree `T_S : SocketTree A`. -/
noncomputable def SocketTree.width {F M : Type} [Field F] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap F J ℓ} (T : SocketTree A) : Nat :=
  T.tree.socketCutMaxRank A

/-- Every map with at least one active socket admits a socket tree. -/
theorem _root_.PNP.AKK19SocketedMultilinearNetworkCore.SocketedMultilinearMap.exists_socketTree
    {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ)
    (hne : A.activeSockets.Nonempty) : Nonempty (SocketTree A) := by
  classical
  cases hL : A.activeSockets.toList with
  | nil =>
      obtain ⟨id, hid⟩ := hne
      have hMem : id ∈ A.activeSockets.toList := Finset.mem_toList.mpr hid
      rw [hL] at hMem; cases hMem
  | cons a xs =>
      refine ⟨{
        tree := foldLeftBTree a xs
        leaves_nodup := by
          rw [foldLeftBTree_leaves, ← hL]
          exact Finset.nodup_toList A.activeSockets
        leaves_eq_active := by
          rw [foldLeftBTree_leaves, ← hL]
          ext id; simp
      }⟩

open Classical in
/-- **Socket-Width `w(A)` (`Section 6` of AKK '19):**
minimum width `min_{T_S ∈ S(A)} w(T_S)` across all socket trees of `A` (defined whenever
`A.activeSockets.Nonempty`, i.e., `1 ≤ A.numSockets`). -/
noncomputable def socketWidth {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap F J ℓ) (hne : A.activeSockets.Nonempty) : Nat :=
  Nat.find (show ∃ w : Nat, ∃ T : SocketTree A, T.width ≤ w from
    let ⟨T⟩ := A.exists_socketTree hne; ⟨T.width, T, le_rfl⟩)

open Classical in
/-- `socketWidth A hne ≤ T.width` for every socket tree `T : SocketTree A`. -/
theorem socketWidth_le_of_tree {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap F J ℓ) (hne : A.activeSockets.Nonempty) (T : SocketTree A) :
    socketWidth A hne ≤ T.width := by
  unfold socketWidth
  exact Nat.find_min' (p := fun w => ∃ T' : SocketTree A, T'.width ≤ w) _ ⟨T, le_rfl⟩

open Classical in
/-- Every `A` with `A.activeSockets.Nonempty` admits a minimum-width socket tree. -/
theorem exists_minWidth_socketTree {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M}
    {ℓ : Nat} (A : SocketedMultilinearMap F J ℓ) (hne : A.activeSockets.Nonempty) :
    ∃ T : SocketTree A, T.width = socketWidth A hne := by
  have hSpec : ∃ T : SocketTree A, T.width ≤ socketWidth A hne := by
    unfold socketWidth
    exact Nat.find_spec (p := fun w => ∃ T' : SocketTree A, T'.width ≤ w) _
  obtain ⟨T, hLe⟩ := hSpec
  exact ⟨T, le_antisymm hLe (socketWidth_le_of_tree A hne T)⟩

/-- Lower bound helper: if every socket tree `T : SocketTree A` has width `≥ b`, then
`b ≤ socketWidth A hne`. -/
theorem le_socketWidth_of_forall_tree {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M}
    {ℓ : Nat} (A : SocketedMultilinearMap F J ℓ) (hne : A.activeSockets.Nonempty) (b : Nat)
    (hAll : ∀ T : SocketTree A, b ≤ T.width) :
    b ≤ socketWidth A hne := by
  obtain ⟨T, hEq⟩ := exists_minWidth_socketTree A hne
  exact hEq ▸ hAll T

/-! ### `Claim 6.1`: Reduction from `ℓ`-Linear Maps to `(ℓ + 1)`-Linear Forms -/

/-- The associated `(ℓ + 1)`-linear form `F(A)` of a socketed `ℓ`-linear map `A`, obtained by
turning `A.outSocket` into the `(ℓ)`-th input socket and setting `outSocket := ∅`. -/
def formOfMap {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) : SocketedMultilinearMap R J (ℓ + 1) where
  inSockets s := if h : s.1 < ℓ then A.inSockets ⟨s.1, h⟩ else A.outSocket
  outSocket := ∅
  pairwise_disjoint_in s₁ s₂ hne := by
    by_cases h1 : s₁.1 < ℓ <;> by_cases h2 : s₂.1 < ℓ
    · simp only [h1, h2, ↓reduceDIte]
      exact A.pairwise_disjoint_in ⟨s₁.1, h1⟩ ⟨s₂.1, h2⟩
        (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [h1, h2, ↓reduceDIte]
      exact A.disjoint_in_out ⟨s₁.1, h1⟩
    · simp only [h1, h2, ↓reduceDIte]
      exact (A.disjoint_in_out ⟨s₂.1, h2⟩).symm
    · exact False.elim (hne (Fin.ext (by omega)))
  disjoint_in_out _ := Finset.disjoint_empty_right _
  coeff p := A.coeff (equivPosOfEq (by
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨s, hs⟩
      by_cases hlt : s.1 < ℓ
      · simp only [hlt, ↓reduceDIte] at hs
        exact Or.inl ⟨⟨s.1, hlt⟩, hs⟩
      · simp only [hlt, ↓reduceDIte] at hs
        exact Or.inr hs
    · rintro (⟨s, hs⟩ | hOut)
      · exact ⟨⟨s.1, Nat.lt_succ_of_lt s.2⟩, by simp [s.2, hs]⟩
      · exact ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, by simp [hOut]⟩) p)

/-- `(formOfMap A).allModes = A.allModes`. -/
theorem formOfMap_allModes {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) :
    (formOfMap A).allModes = A.allModes := by
  ext e
  simp only [SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes, formOfMap,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨s, hs⟩
    by_cases hlt : s.1 < ℓ
    · simp only [hlt, ↓reduceDIte] at hs; exact Or.inl ⟨⟨s.1, hlt⟩, hs⟩
    · simp only [hlt, ↓reduceDIte] at hs; exact Or.inr hs
  · rintro (⟨s, hs⟩ | hOut)
    · exact ⟨⟨s.1, Nat.lt_succ_of_lt s.2⟩, by simp [s.2, hs]⟩
    · exact ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, by simp [hOut]⟩

/-- Canonical socket equivalence `SocketId ℓ ≃ Fin (ℓ + 1)` identifying `some s ↦ s` and
`none ↦ ℓ`. -/
def socketIdEquivFinSucc (ℓ : Nat) : SocketId ℓ ≃ Fin (ℓ + 1) where
  toFun
    | some s => ⟨s.1, Nat.lt_succ_of_lt s.2⟩
    | none => ⟨ℓ, Nat.lt_succ_self ℓ⟩
  invFun s := if h : s.1 < ℓ then some ⟨s.1, h⟩ else none
  left_inv id := by
    cases id with
    | none => simp
    | some s => simp [s.2]
  right_inv s := by
    by_cases h : s.1 < ℓ
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by dsimp only; have := s.2; omega)

/-- Socket modes of `formOfMap A` at `some (socketIdEquivFinSucc ℓ id)` match `A.socketModes id`. -/
theorem formOfMap_socketModes {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) (id : SocketId ℓ) :
    (formOfMap A).socketModes (some (socketIdEquivFinSucc ℓ id)) = A.socketModes id := by
  cases id with
  | none => simp [formOfMap, SocketedMultilinearMap.socketModes, socketIdEquivFinSucc]
  | some s => simp [formOfMap, SocketedMultilinearMap.socketModes, socketIdEquivFinSucc, s.2]

/-- Active sockets of `formOfMap A` are the image of `A.activeSockets` under
`some ∘ socketIdEquivFinSucc ℓ`. -/
theorem formOfMap_activeSockets {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) :
    (formOfMap A).activeSockets =
      A.activeSockets.image (fun id => some (socketIdEquivFinSucc ℓ id)) := by
  ext id
  cases id with
  | none =>
      simp [SocketedMultilinearMap.mem_activeSockets, SocketedMultilinearMap.socketModes, formOfMap]
  | some s =>
      simp only [SocketedMultilinearMap.mem_activeSockets, Finset.mem_image, Option.some.injEq]
      constructor
      · intro h
        refine ⟨(socketIdEquivFinSucc ℓ).symm s, ?_, (socketIdEquivFinSucc ℓ).apply_symm_apply s⟩
        rw [← formOfMap_socketModes A ((socketIdEquivFinSucc ℓ).symm s),
          (socketIdEquivFinSucc ℓ).apply_symm_apply s]
        exact h
      · rintro ⟨id₀, hid₀, rfl⟩
        rw [formOfMap_socketModes A id₀]; exact hid₀

/-- `(formOfMap A).numSockets = A.numSockets`. -/
theorem formOfMap_numSockets {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) :
    (formOfMap A).numSockets = A.numSockets := by
  rw [← A.activeSockets_card, ← (formOfMap A).activeSockets_card, formOfMap_activeSockets]
  exact Finset.card_image_of_injective _
    ((Option.some_injective _).comp (socketIdEquivFinSucc ℓ).injective)

/-- `socketWidth (formOfMap A) = socketWidth A` (`Section 6` of AKK '19). -/
theorem socketWidth_formOfMap_eq {F M : Type} [Field F] [DecidableEq M] {J : ModeTyping M}
    {ℓ : Nat} (A : SocketedMultilinearMap F J ℓ)
    (hA : A.activeSockets.Nonempty) (hF : (formOfMap A).activeSockets.Nonempty) :
    socketWidth (formOfMap A) hF = socketWidth A hA := by
  let f : SocketId ℓ → SocketId (ℓ + 1) := fun id => some (socketIdEquivFinSucc ℓ id)
  have hfInj : Function.Injective f :=
    (Option.some_injective _).comp (socketIdEquivFinSucc ℓ).injective
  let g : SocketId (ℓ + 1) → SocketId ℓ := fun id =>
    match id with
    | some s => (socketIdEquivFinSucc ℓ).symm s
    | none => none
  have hgf : ∀ id, g (f id) = id := fun id => (socketIdEquivFinSucc ℓ).symm_apply_apply id
  have hfg : ∀ id ∈ (formOfMap A).activeSockets, f (g id) = id := fun id hid => by
    rw [formOfMap_activeSockets] at hid
    obtain ⟨id₀, _, rfl⟩ := Finset.mem_image.mp hid
    rw [hgf]
  have hRankEq : ∀ S : Finset (SocketId ℓ),
      socketCutRank (formOfMap A) (S.image f) = socketCutRank A S := by
    intro S
    have hRow : (S.image f).biUnion (formOfMap A).socketModes = S.biUnion A.socketModes := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨id, hid, rfl⟩, he⟩
        exact ⟨id, hid, (formOfMap_socketModes A id) ▸ he⟩
      · rintro ⟨id, hid, he⟩
        exact ⟨f id, ⟨id, hid, rfl⟩, (formOfMap_socketModes A id).symm ▸ he⟩
    have hCompl : (formOfMap A).activeSockets \ S.image f = (A.activeSockets \ S).image f := by
      rw [formOfMap_activeSockets, Finset.image_sdiff _ _ hfInj]
    have hCol : ((formOfMap A).activeSockets \ S.image f).biUnion (formOfMap A).socketModes =
        (A.activeSockets \ S).biUnion A.socketModes := by
      rw [hCompl]; ext e
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨id, hid, rfl⟩, he⟩
        exact ⟨id, hid, (formOfMap_socketModes A id) ▸ he⟩
      · rintro ⟨id, hid, he⟩
        exact ⟨f id, ⟨id, hid, rfl⟩, (formOfMap_socketModes A id).symm ▸ he⟩
    have hMat : socketCutFlattening (formOfMap A) (S.image f) =
        Matrix.reindex (equivPosOfEq hRow.symm) (equivPosOfEq hCol.symm)
          (socketCutFlattening A S) := by
      ext jR jC
      dsimp only [socketCutFlattening, Matrix.reindex_apply, Matrix.submatrix_apply]
      change A.coeff (equivPosOfEq _ (gluePos _ jR jC)) =
        A.coeff (gluePos _ ((equivPosOfEq hRow.symm).symm jR) ((equivPosOfEq hCol.symm).symm jC))
      congr 1
      funext ⟨e, he⟩
      simp only [equivPosOfEq, Equiv.symm, Equiv.coe_fn_mk, resPos, gluePos]
      by_cases h1 : e ∈ (S.image f).biUnion (formOfMap A).socketModes
      · have h2 : e ∈ S.biUnion A.socketModes := hRow ▸ h1
        simp only [h1, h2, ↓reduceDIte]
      · have h2 : e ∉ S.biUnion A.socketModes := fun hm => h1 (hRow.symm ▸ hm)
        simp only [h1, h2, ↓reduceDIte]
    unfold socketCutRank
    rw [hMat, Matrix.rank_reindex]
  apply le_antisymm
  · obtain ⟨T, hTw⟩ := exists_minWidth_socketTree A hA
    let TF : SocketTree (formOfMap A) :=
      { tree := btreeMap f T.tree
        leaves_nodup := by rw [btreeMap_leaves]; exact T.leaves_nodup.map hfInj
        leaves_eq_active := by
          rw [btreeMap_leaves, List.toFinset_map, T.leaves_eq_active, formOfMap_activeSockets] }
    have hW : TF.width = T.width := by
      change (btreeMap f T.tree).socketCutMaxRank (formOfMap A) = T.tree.socketCutMaxRank A
      induction T.tree with
      | leaf _ => rfl
      | node l r ihl ihr =>
          dsimp only [btreeMap, BTree.socketCutMaxRank]
          rw [btreeMap_leaves, btreeMap_leaves, List.toFinset_map, List.toFinset_map,
            hRankEq, hRankEq, ihl, ihr]
    exact le_trans (socketWidth_le_of_tree (formOfMap A) hF TF) (hW.trans hTw).le
  · obtain ⟨TF, hTFw⟩ := exists_minWidth_socketTree (formOfMap A) hF
    let TA : SocketTree A :=
      { tree := btreeMap g TF.tree
        leaves_nodup := by
          rw [btreeMap_leaves]
          refine (List.nodup_map_iff_inj_on TF.leaves_nodup).mpr fun a ha b hb hEq => ?_
          have ha' : a ∈ (formOfMap A).activeSockets := TF.leaves_eq_active ▸ List.mem_toFinset.mpr ha
          have hb' : b ∈ (formOfMap A).activeSockets := TF.leaves_eq_active ▸ List.mem_toFinset.mpr hb
          rw [← hfg a ha', ← hfg b hb', hEq]
        leaves_eq_active := by
          rw [btreeMap_leaves, List.toFinset_map, TF.leaves_eq_active, formOfMap_activeSockets]
          ext id; simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨id₀, hid₀, rfl⟩, rfl⟩; rwa [hgf]
          · intro hid; exact ⟨f id, ⟨id, hid, rfl⟩, hgf id⟩ }
    have hEqTree : ∀ t : BTree (SocketId (ℓ + 1)),
        (∀ x ∈ t.leaves, x ∈ (formOfMap A).activeSockets) →
        (btreeMap g t).socketCutMaxRank A = t.socketCutMaxRank (formOfMap A) := by
      intro t ht
      induction t with
      | leaf _ => rfl
      | node l r ihl ihr =>
          have hl : ∀ x ∈ l.leaves, x ∈ (formOfMap A).activeSockets :=
            fun x hx => ht x (List.mem_append_left _ hx)
          have hr : ∀ x ∈ r.leaves, x ∈ (formOfMap A).activeSockets :=
            fun x hx => ht x (List.mem_append_right _ hx)
          have hImgL : (btreeMap g l).leaves.toFinset.image f = l.leaves.toFinset := by
            rw [btreeMap_leaves, List.toFinset_map]; ext x
            simp only [Finset.mem_image, List.mem_toFinset]
            exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ => hEq ▸ (hfg a (hl a ha)).symm ▸ ha,
              fun hx => ⟨g x, ⟨x, hx, rfl⟩, hfg x (hl x hx)⟩⟩
          have hImgR : (btreeMap g r).leaves.toFinset.image f = r.leaves.toFinset := by
            rw [btreeMap_leaves, List.toFinset_map]; ext x
            simp only [Finset.mem_image, List.mem_toFinset]
            exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ => hEq ▸ (hfg a (hr a ha)).symm ▸ ha,
              fun hx => ⟨g x, ⟨x, hx, rfl⟩, hfg x (hr x hx)⟩⟩
          dsimp only [btreeMap, BTree.socketCutMaxRank]
          rw [← hRankEq, hImgL, ← hRankEq, hImgR, ihl hl, ihr hr]
    have hW : TA.width = TF.width :=
      hEqTree TF.tree (fun x hx => TF.leaves_eq_active ▸ List.mem_toFinset.mpr hx)
    exact le_trans (socketWidth_le_of_tree A hA TA) (hW.trans hTFw).le

/-- Every execution of a network `D` with `2 ≤ D.verts.card` pays at least `J.modeVol D.boundary`. -/
theorem boundary_vol_le_exec_cost {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {D : HyperTensorNet R J} (E : NetExec D) (h2 : 2 ≤ D.verts.card) :
    J.modeVol D.boundary ≤ E.cost := by
  induction E with
  | done hCard _ => omega
  | @step D W hSub hValid rest ih =>
      dsimp only [NetExec.cost]
      by_cases hRest : 2 ≤ (D.contractSubset W).verts.card
      · have hBnd : (D.contractSubset W).boundary = D.boundary := rfl
        exact le_trans (hBnd ▸ ih hRest) (le_max_right _ _)
      · have hPos : 1 ≤ (D.contractSubset W).verts.card :=
          Finset.card_pos.mpr ⟨D.freshVert, Finset.mem_insert_self _ _⟩
        have hCard1 : (D.contractSubset W).verts.card = 1 := by omega
        have hVertsEq : (D.contractSubset W).verts = {D.freshVert} := by
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hCard1
          have hIn : D.freshVert ∈ (D.contractSubset W).verts := Finset.mem_insert_self _ _
          rw [hv, Finset.mem_singleton] at hIn
          rw [hv, hIn]
        have hBndSub : D.boundary ⊆ D.subModes W := by
          intro e he
          have heM : e ∈ (D.contractSubset W).modes :=
            (D.contractSubset W).boundary_sub he
          obtain ⟨v, hv, hvi⟩ := (D.contractSubset W).nondegenerate e heM
          rw [hVertsEq, Finset.mem_singleton] at hv; subst hv
          rw [D.contractSubset_inc_fresh W] at hvi
          exact D.subBoundary_sub_subModes W hvi
        exact le_trans (J.modeVol_mono hBndSub) (le_max_left _ _)

/-- Attaching a fresh boundary-capping vertex `v_out` with `inc v_out = D.boundary` and empty
boundary adds at most `max E.cost (J.modeVol D.boundary)` to the execution cost. -/
private theorem attachBoundaryVertex_netCost_le {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {D : HyperTensorNet R J} (E : NetExec D) :
    ∀ (D_F : HyperTensorNet R J) (v_out : Nat) (φ : Nat → Nat),
      v_out ∉ D.verts.image φ →
      D_F.verts = insert v_out (D.verts.image φ) →
      (∀ u₁ ∈ D.verts, ∀ u₂ ∈ D.verts, φ u₁ = φ u₂ → u₁ = u₂) →
      D_F.modes = D.modes →
      D_F.boundary = ∅ →
      D_F.inc v_out = D.boundary →
      (∀ u ∈ D.verts, D_F.inc (φ u) = D.inc u) →
      D_F.netCost ≤ max E.cost (J.modeVol D.boundary) := by
  induction E with
  | @done D hCard hLoop =>
      intro D_F v_out φ hvOut hV hInj hM hB hIncOut hInc
      obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hCard
      have hImg : D.verts.image φ = {φ u} := by rw [huEq, Finset.image_singleton]
      have hNe : v_out ≠ φ u := fun h => hvOut (hImg ▸ Finset.mem_singleton.mpr h)
      have hCard2 : 2 ≤ D_F.verts.card := by
        rw [hV, hImg, Finset.card_pair hNe]
      obtain ⟨hc, hl⟩ := D_F.contractSubset_all_single_loopless
      let E_F : NetExec D_F := .step D_F.verts (Finset.Subset.refl _) (Or.inl hCard2) (.done hc hl)
      have hModesEq : D.modes = D.boundary := by
        apply Finset.Subset.antisymm _ D.boundary_sub
        intro e he
        by_contra heNB
        apply hLoop e
        refine ⟨he, heNB, ?_⟩
        have hSub : D.incVerts e ⊆ {u} := by
          intro v hv; rw [← huEq]; exact (D.mem_incVerts e v).mp hv |>.1
        have hPos : 1 ≤ (D.incVerts e).card := Finset.card_pos.mpr (by
          obtain ⟨v, hv, hvi⟩ := D.nondegenerate e he
          exact ⟨v, (D.mem_incVerts e v).mpr ⟨hv, hvi⟩⟩)
        exact le_antisymm (le_trans (Finset.card_le_card hSub) (by simp)) hPos
      have hStep : D_F.stepCost D_F.verts ≤ J.modeVol D.boundary := by
        unfold HyperTensorNet.stepCost
        have hSub : D_F.subModes D_F.verts ⊆ D.boundary := by
          rw [← hModesEq, ← hM]; exact D_F.subModes_sub_modes _
        exact J.modeVol_mono hSub
      have hNE : D_F.verts.Nonempty := ⟨v_out, hV ▸ Finset.mem_insert_self _ _⟩
      have hLe := D_F.netCost_le_of_exec hNE E_F
      dsimp only [E_F, NetExec.cost] at hLe
      simp only [Nat.max_zero] at hLe
      exact le_trans hLe (le_trans hStep (le_max_right _ _))
  | @step D W hSub hValid rest ih =>
      intro D_F v_out φ hvOut hV hInj hM hB hIncOut hInc
      let WF : Finset Nat := W.image φ
      have hWFSub : WF ⊆ D_F.verts := by
        intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        rw [hV]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ (hSub hu))
      have hWFCard : WF.card = W.card :=
        Finset.card_image_of_injOn (fun a ha b hb h => hInj a (hSub ha) b (hSub hb) h)
      have hvOutNWF : v_out ∉ WF := fun h => hvOut (Finset.image_subset_image hSub h)
      have hSubModesEq : D_F.subModes WF = D.subModes W := by
        ext e
        rw [D_F.mem_subModes, D.mem_subModes, hM]
        constructor
        · rintro ⟨heM, x, hx, hxi⟩
          have hxWF : x ∈ WF := (Finset.mem_inter.mp hx).1
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxWF
          rw [hInc u (hSub hu)] at hxi
          exact ⟨heM, u, Finset.mem_inter.mpr ⟨hu, hSub hu⟩, hxi⟩
        · rintro ⟨heM, u, hu, hui⟩
          have huW : u ∈ W := (Finset.mem_inter.mp hu).1
          have hxWF : φ u ∈ WF := Finset.mem_image_of_mem φ huW
          exact ⟨heM, φ u, Finset.mem_inter.mpr ⟨hxWF, hWFSub hxWF⟩, (hInc u (hSub huW)).symm ▸ hui⟩
      have hSubBndEq : D_F.subBoundary WF = D.subBoundary W := by
        ext e
        rw [D_F.mem_subBoundary, D.mem_subBoundary, hSubModesEq, hB]
        constructor
        · rintro ⟨heM, hEmpty | ⟨z, hzDiff, hzi⟩⟩
          · exact False.elim (Finset.notMem_empty _ hEmpty)
          · refine ⟨heM, ?_⟩
            obtain ⟨hzV, hzNWF⟩ := Finset.mem_sdiff.mp hzDiff
            rw [hV] at hzV
            rcases Finset.mem_insert.mp hzV with rfl | hzImg
            · exact Or.inl (hIncOut ▸ hzi)
            · obtain ⟨u, huV, rfl⟩ := Finset.mem_image.mp hzImg
              have huNW : u ∉ W := fun h => hzNWF (Finset.mem_image_of_mem φ h)
              exact Or.inr ⟨u, Finset.mem_sdiff.mpr ⟨huV, huNW⟩, (hInc u huV) ▸ hzi⟩
        · rintro ⟨heM, heDB | ⟨u, huDiff, hui⟩⟩
          · refine ⟨heM, Or.inr ⟨v_out, Finset.mem_sdiff.mpr ⟨hV ▸ Finset.mem_insert_self _ _,
              hvOutNWF⟩, hIncOut.symm ▸ heDB⟩⟩
          · obtain ⟨huV, huNW⟩ := Finset.mem_sdiff.mp huDiff
            have hNWF : φ u ∉ WF := by
              intro h; obtain ⟨w, hwW, hwEq⟩ := Finset.mem_image.mp h
              exact huNW (hInj w (hSub hwW) u huV hwEq ▸ hwW)
            exact ⟨heM, Or.inr ⟨φ u, Finset.mem_sdiff.mpr
              ⟨hV ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ huV), hNWF⟩,
              (hInc u huV).symm ▸ hui⟩⟩
      have hValidF : 2 ≤ WF.card ∨ (WF.card = 1 ∧ ∃ v ∈ WF, ∃ e, D_F.isLoop e ∧ e ∈ D_F.inc v) := by
        rcases hValid with h2 | ⟨h1, u, huW, e, heLoop, hei⟩
        · exact Or.inl (hWFCard ▸ h2)
        · refine Or.inr ⟨hWFCard ▸ h1, φ u, Finset.mem_image_of_mem φ huW, e, ?_,
            (hInc u (hSub huW)).symm ▸ hei⟩
          refine ⟨hM.symm ▸ heLoop.1, by rw [hB]; exact Finset.notMem_empty _, ?_⟩
          have hSubInc : D_F.incVerts e ⊆ {φ u} := by
            intro z hz
            obtain ⟨hzV, hzi⟩ := (D_F.mem_incVerts e z).mp hz
            rw [hV] at hzV
            rcases Finset.mem_insert.mp hzV with rfl | hzImg
            · exact False.elim (heLoop.2.1 (hIncOut ▸ hzi))
            · obtain ⟨w, hwV, rfl⟩ := Finset.mem_image.mp hzImg
              have hwInc : w ∈ D.incVerts e :=
                (D.mem_incVerts e w).mpr ⟨hwV, (hInc w hwV) ▸ hzi⟩
              have huInc : u ∈ D.incVerts e := (D.mem_incVerts e u).mpr ⟨hSub huW, hei⟩
              have hEqUW : w = u := Finset.card_le_one.mp heLoop.2.2.le w hwInc u huInc
              rw [hEqUW, Finset.mem_singleton]
          have hPos : 1 ≤ (D_F.incVerts e).card := Finset.card_pos.mpr
            ⟨φ u, (D_F.mem_incVerts e (φ u)).mpr
              ⟨hWFSub (Finset.mem_image_of_mem φ huW), (hInc u (hSub huW)).symm ▸ hei⟩⟩
          exact le_antisymm (le_trans (Finset.card_le_card hSubInc) (by simp)) hPos
      let D' := D.contractSubset W
      let DF' := D_F.contractSubset WF
      let φ' : Nat → Nat := fun u => if u = D.freshVert then D_F.freshVert else φ u
      have hFreshNotW : D.freshVert ∉ D.verts := D.freshVert_notMem
      have hV' : DF'.verts = insert v_out (D'.verts.image φ') := by
        ext x
        simp only [DF', D', HyperTensorNet.contractSubset, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_image]
        constructor
        · rintro (rfl | ⟨hxV, hxNWF⟩)
          · exact Or.inr ⟨D.freshVert, Or.inl rfl, by simp [φ']⟩
          · rw [hV] at hxV
            rcases Finset.mem_insert.mp hxV with rfl | hxImg
            · exact Or.inl rfl
            · obtain ⟨u, huV, rfl⟩ := Finset.mem_image.mp hxImg
              have huNW : u ∉ W := fun h => hxNWF (Finset.mem_image_of_mem φ h)
              have huNF : u ≠ D.freshVert := fun h => hFreshNotW (h ▸ huV)
              exact Or.inr ⟨u, Or.inr ⟨huV, huNW⟩, by simp [φ', huNF]⟩
        · rintro (rfl | ⟨u, rfl | ⟨huV, huNW⟩, rfl⟩)
          · exact Or.inr ⟨hV ▸ Finset.mem_insert_self _ _, hvOutNWF⟩
          · simp [φ']
          · have huNF : u ≠ D.freshVert := fun h => hFreshNotW (h ▸ huV)
            simp only [φ', huNF, ↓reduceIte]
            refine Or.inr ⟨hV ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ huV), fun h => ?_⟩
            obtain ⟨w, hwW, hwEq⟩ := Finset.mem_image.mp h
            exact huNW (hInj w (hSub hwW) u huV hwEq ▸ hwW)
      have hvOutN' : v_out ∉ D'.verts.image φ' := by
        intro h
        obtain ⟨u, hu', hEq⟩ := Finset.mem_image.mp h
        rcases Finset.mem_insert.mp hu' with rfl | huDiff
        · simp only [φ', ↓reduceIte] at hEq
          exact D_F.freshVert_notMem (hEq ▸ hV ▸ Finset.mem_insert_self _ _)
        · have huV := (Finset.mem_sdiff.mp huDiff).1
          have huNF : u ≠ D.freshVert := fun h => hFreshNotW (h ▸ huV)
          simp only [φ', huNF, ↓reduceIte] at hEq
          exact hvOut (hEq ▸ Finset.mem_image_of_mem φ huV)
      have hInj' : ∀ u₁ ∈ D'.verts, ∀ u₂ ∈ D'.verts, φ' u₁ = φ' u₂ → u₁ = u₂ := by
        intro u₁ h1 u₂ h2 hEq
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
        · rfl
        · have hu2V := (Finset.mem_sdiff.mp h2').1
          have hne : u₂ ≠ D.freshVert := fun h => hFreshNotW (h ▸ hu2V)
          simp only [φ', hne, ↓reduceIte] at hEq
          exact False.elim (D_F.freshVert_notMem
            (hEq ▸ hV ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ hu2V)))
        · have hu1V := (Finset.mem_sdiff.mp h1').1
          have hne : u₁ ≠ D.freshVert := fun h => hFreshNotW (h ▸ hu1V)
          simp only [φ', hne, ↓reduceIte] at hEq
          exact False.elim (D_F.freshVert_notMem
            (hEq.symm ▸ hV ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ hu1V)))
        · have hu1V := (Finset.mem_sdiff.mp h1').1
          have hu2V := (Finset.mem_sdiff.mp h2').1
          have hne1 : u₁ ≠ D.freshVert := fun h => hFreshNotW (h ▸ hu1V)
          have hne2 : u₂ ≠ D.freshVert := fun h => hFreshNotW (h ▸ hu2V)
          simp only [φ', hne1, hne2, ↓reduceIte] at hEq
          exact hInj u₁ hu1V u₂ hu2V hEq
      have hM' : DF'.modes = D'.modes := by
        change D_F.modes \ (D_F.subModes WF \ D_F.subBoundary WF) =
          D.modes \ (D.subModes W \ D.subBoundary W)
        rw [hM, hSubModesEq, hSubBndEq]
      have hIncOut' : DF'.inc v_out = D'.boundary := by
        have hvNeF : v_out ≠ D_F.freshVert := fun h =>
          D_F.freshVert_notMem (h ▸ hV ▸ Finset.mem_insert_self _ _)
        have hvMem : v_out ∈ D_F.verts \ WF :=
          Finset.mem_sdiff.mpr ⟨hV ▸ Finset.mem_insert_self _ _, hvOutNWF⟩
        rw [D_F.contractSubset_inc_rem WF hvMem, hIncOut]; rfl
      have hInc' : ∀ u ∈ D'.verts, DF'.inc (φ' u) = D'.inc u := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huDiff
        · simp only [φ', ↓reduceIte]
          rw [D_F.contractSubset_inc_fresh WF, D.contractSubset_inc_fresh W, hSubBndEq]
        · have huV := (Finset.mem_sdiff.mp huDiff).1
          have huNW := (Finset.mem_sdiff.mp huDiff).2
          have huNF : u ≠ D.freshVert := fun h => hFreshNotW (h ▸ huV)
          simp only [φ', huNF, ↓reduceIte]
          have hMem : φ u ∈ D_F.verts \ WF := Finset.mem_sdiff.mpr
            ⟨hV ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ huV), fun h => by
              obtain ⟨w, hwW, hwEq⟩ := Finset.mem_image.mp h
              exact huNW (hInj w (hSub hwW) u huV hwEq ▸ hwW)⟩
          rw [D_F.contractSubset_inc_rem WF hMem, D.contractSubset_inc_rem W huDiff, hInc u huV]
      have hRestCost := ih DF' v_out φ' hvOutN' hV' hInj' hM' hB hIncOut' hInc'
      obtain ⟨ERest, hERest⟩ := DF'.exists_minCost_exec
        ⟨D_F.freshVert, Finset.mem_insert_self _ _⟩
      let E_F : NetExec D_F := .step WF hWFSub hValidF ERest
      have hNE : D_F.verts.Nonempty := ⟨v_out, hV ▸ Finset.mem_insert_self _ _⟩
      have hStepEq : D_F.stepCost WF = D.stepCost W := by
        unfold HyperTensorNet.stepCost; rw [hSubModesEq]
      have hBound : D_F.netCost ≤ max (D.stepCost W) DF'.netCost := by
        have h1 := D_F.netCost_le_of_exec hNE E_F
        dsimp only [E_F, NetExec.cost] at h1
        rw [hStepEq, hERest] at h1
        exact h1
      dsimp only [NetExec.cost]
      exact le_trans hBound (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans hRestCost (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
          (le_max_right _ _))))

/-- **`Claim 6.1` of AKK '19 (`mapCost_formOfMap_le`):**
for every socketed `ℓ`-linear map `A` with `1 ≤ ℓ`, converting `A` to the `(ℓ + 1)`-linear form
`formOfMap A` does not increase tensor-network complexity: `c(F(A)) ≤ c(A)`. -/
theorem mapCost_formOfMap_le {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (hℓ : 1 ≤ ℓ) (A : SocketedMultilinearMap R J ℓ) :
    (formOfMap A).mapCost ≤ A.mapCost := by
  obtain ⟨R_A, hCostEq⟩ := A.exists_minCost_realization
  let R_F : (formOfMap A).Realization :=
    { auxLen := R_A.auxLen
      auxLen_pos := R_A.auxLen_pos
      core := R_A.core
      core_nonempty := R_A.core_nonempty
      core_boundary := by rw [formOfMap_allModes]; exact R_A.core_boundary
      core_eval := fun j => by
        have hEq := R_A.core_eval (equivPosOfEq (formOfMap_allModes A) j)
        have hArg : (equivPosOfEq (by rw [formOfMap_allModes]; exact R_A.core_boundary)).symm
            ((embedModePos J R_A.auxLen R_A.auxLen_pos).symm j) =
            (equivPosOfEq R_A.core_boundary).symm
            ((embedModePos J R_A.auxLen R_A.auxLen_pos).symm
              (equivPosOfEq (formOfMap_allModes A) j)) := by
          funext ⟨e, he⟩
          cases e with
          | inl a => rfl
          | inr m => exact False.elim (inr_notMem_embedModes _ m (R_A.core_boundary ▸ he))
        rw [hArg]
        exact hEq }
  let D_A := R_A.net
  let D_F := R_F.net
  have h2 : 2 ≤ D_A.verts.card := by
    have hC := R_A.netWith_verts_card (fun _ _ => 0)
    have hCore1 : 1 ≤ R_A.core.verts.card := Finset.card_pos.mpr R_A.core_nonempty
    change 2 ≤ (R_A.netWith (fun _ _ => 0)).verts.card
    omega
  obtain ⟨E_A, hEA⟩ := D_A.exists_minCost_exec (Finset.card_pos.mp (by omega))
  let v_out := R_A.core.freshVert + ℓ
  have hvOut : v_out ∉ D_A.verts.image id := by
    rw [Finset.image_id]
    intro hMem
    rcases Finset.mem_union.mp hMem with hCore | hSock
    · have hLt : v_out < R_A.core.freshVert := R_A.core.lt_freshVert hCore
      dsimp only [v_out] at hLt; omega
    · obtain ⟨s, _, hEq⟩ := Finset.mem_image.mp hSock
      dsimp only [v_out] at hEq; have := s.2; omega
  have hVF : D_F.verts = insert v_out (D_A.verts.image id) := by
    rw [Finset.image_id]
    ext x
    rw [Finset.mem_insert]
    change x ∈ R_A.core.verts ∪
        (Finset.univ : Finset (Fin (ℓ + 1))).image (fun s => R_A.core.freshVert + s.1) ↔
      x = R_A.core.freshVert + ℓ ∨
      x ∈ R_A.core.verts ∪ (Finset.univ : Finset (Fin ℓ)).image (fun s => R_A.core.freshVert + s.1)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (hc | ⟨s, rfl⟩)
      · exact Or.inr (Or.inl hc)
      · by_cases hlt : s.1 < ℓ
        · exact Or.inr (Or.inr ⟨⟨s.1, hlt⟩, rfl⟩)
        · exact Or.inl (by omega)
    · rintro (rfl | hc | ⟨s, rfl⟩)
      · exact Or.inr ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, rfl⟩
      · exact Or.inl hc
      · exact Or.inr ⟨⟨s.1, Nat.lt_succ_of_lt s.2⟩, rfl⟩
  have hIncOut : D_F.inc v_out = D_A.boundary := by
    have hvNC : v_out ∉ R_A.core.verts := fun h =>
      hvOut ((Finset.image_id (s := D_A.verts)).symm ▸ Finset.mem_union_left _ h)
    have hCond : R_A.core.freshVert ≤ v_out ∧ v_out - R_A.core.freshVert < ℓ + 1 := by
      dsimp only [v_out]; omega
    change (if v_out ∈ R_A.core.verts then R_A.core.inc v_out
      else if hs : R_A.core.freshVert ≤ v_out ∧ v_out - R_A.core.freshVert < ℓ + 1 then
        embedModes ((formOfMap A).inSockets ⟨v_out - R_A.core.freshVert, hs.2⟩)
      else ∅) = embedModes A.outSocket
    simp only [hvNC, hCond, and_self, ↓reduceIte, ↓reduceDIte, formOfMap]
    have hNotLt : ¬(v_out - R_A.core.freshVert < ℓ) := by dsimp only [v_out]; omega
    simp only [hNotLt, ↓reduceDIte]
  have hInc : ∀ u ∈ D_A.verts, D_F.inc (id u) = D_A.inc u := by
    intro u hu
    change (if u ∈ R_A.core.verts then R_A.core.inc u
      else if hs : R_A.core.freshVert ≤ u ∧ u - R_A.core.freshVert < ℓ + 1 then
        embedModes ((formOfMap A).inSockets ⟨u - R_A.core.freshVert, hs.2⟩)
      else ∅) =
      (if u ∈ R_A.core.verts then R_A.core.inc u
      else if hs : R_A.core.freshVert ≤ u ∧ u - R_A.core.freshVert < ℓ then
        embedModes (A.inSockets ⟨u - R_A.core.freshVert, hs.2⟩)
      else ∅)
    by_cases huc : u ∈ R_A.core.verts
    · simp only [huc, ↓reduceIte]
    · have huS : u ∈ (Finset.univ : Finset (Fin ℓ)).image (fun s => R_A.core.freshVert + s.1) := by
        rcases Finset.mem_union.mp hu with h | h
        · exact False.elim (huc h)
        · exact h
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp huS
      have h1 : R_A.core.freshVert ≤ R_A.core.freshVert + s.1 ∧
          (R_A.core.freshVert + s.1) - R_A.core.freshVert < ℓ := by have := s.2; omega
      have h2 : R_A.core.freshVert ≤ R_A.core.freshVert + s.1 ∧
          (R_A.core.freshVert + s.1) - R_A.core.freshVert < ℓ + 1 := by have := s.2; omega
      simp only [huc, h1, h2, and_self, ↓reduceIte, ↓reduceDIte, formOfMap, h1.2]
  have hDFLe := attachBoundaryVertex_netCost_le E_A D_F v_out id hvOut hVF
    (fun _ _ _ _ h => h) rfl (by change embedModes ∅ = ∅; exact embedModes_empty) hIncOut hInc
  have hBndLe : (J.extendNat R_A.auxLen R_A.auxLen_pos).modeVol D_A.boundary ≤ E_A.cost :=
    boundary_vol_le_exec_cost E_A h2
  have hFinal : R_F.cost ≤ R_A.cost := by
    change D_F.netCost ≤ D_A.netCost
    rw [← hEA]
    exact le_trans hDFLe (max_le le_rfl hBndLe)
  exact le_trans ((formOfMap A).mapCost_le_of_realization R_F) (hCostEq ▸ hFinal)

/-! ### Loop-Agnostic Execution Trees, Pruning, & 4-Part Factorization (`Lemma 6.2` / `Thm 1.4`) -/

/-- Replace every leaf equal to `w` in `t : BTree Nat` with subtree `rep`. -/
private def replaceLeaf (w : Nat) (rep : BTree Nat) : BTree Nat → BTree Nat
  | .leaf v => if v = w then rep else .leaf v
  | .node l r => .node (replaceLeaf w rep l) (replaceLeaf w rep r)

/-- Leaves of `replaceLeaf w rep t` when `w ∉ t.leaves`. -/
private theorem replaceLeaf_eq_of_notMem (w : Nat) (rep : BTree Nat) (t : BTree Nat)
    (hNot : w ∉ t.leaves) : replaceLeaf w rep t = t := by
  induction t with
  | leaf v =>
      dsimp only [replaceLeaf]
      have hne : v ≠ w := fun h => hNot (h ▸ List.mem_singleton_self _)
      simp only [hne, ↓reduceIte]
  | node l r ihl ihr =>
      dsimp only [replaceLeaf]
      rw [ihl (fun h => hNot (List.mem_append_left _ h)),
        ihr (fun h => hNot (List.mem_append_right _ h))]

/-- Leaf set of `replaceLeaf w rep t` when `t.leaves.Nodup` and `w ∈ t.leaves`. -/
private theorem leafSet_replaceLeaf_of_mem (w : Nat) (rep : BTree Nat) (t : BTree Nat)
    (hNd : t.leaves.Nodup) (hMem : w ∈ t.leaves) :
    leafSet (replaceLeaf w rep t) = (leafSet t \ {w}) ∪ leafSet rep := by
  induction t with
  | leaf v =>
      have hv : v = w := (List.mem_singleton.mp hMem).symm
      subst hv
      simp [replaceLeaf, leafSet, BTree.leaves]
  | node l r ihl ihr =>
      have hApp := List.nodup_append.mp hNd
      have hNodeEq : ∀ a b : BTree Nat, leafSet (.node a b) = leafSet a ∪ leafSet b :=
        fun a b => by simp [leafSet, BTree.leaves]
      rcases List.mem_append.mp hMem with hl | hr
      · have hnr : w ∉ r.leaves := fun h => hApp.2.2 w hl w h rfl
        have hEqR := replaceLeaf_eq_of_notMem w rep r hnr
        have hwNR : w ∉ leafSet r := fun h => hnr (List.mem_toFinset.mp h)
        dsimp only [replaceLeaf]
        rw [hNodeEq, ihl hApp.1 hl, hEqR]
        ext x; simp only [leafSet, BTree.leaves, List.toFinset_append, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_singleton] at hwNR ⊢
        by_cases hxw : x = w
        · subst hxw; simp_all
        · simp [hxw, or_right_comm]
      · have hnl : w ∉ l.leaves := fun h => hApp.2.2 w h w hr rfl
        have hEqL := replaceLeaf_eq_of_notMem w rep l hnl
        have hwNL : w ∉ leafSet l := fun h => hnl (List.mem_toFinset.mp h)
        dsimp only [replaceLeaf]
        rw [hNodeEq, hEqL, ihr hApp.2.1 hr]
        ext x; simp only [leafSet, BTree.leaves, List.toFinset_append, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_singleton] at hwNL ⊢
        by_cases hxw : x = w
        · subst hxw; simp_all
        · simp [hxw, or_assoc]

/-- Duplicate-freeness of `replaceLeaf w rep t`. -/
private theorem nodup_replaceLeaf (w : Nat) (rep : BTree Nat) (t : BTree Nat)
    (hNdT : t.leaves.Nodup) (hNdR : rep.leaves.Nodup)
    (hDisj : Disjoint (leafSet t \ {w}) (leafSet rep)) :
    (replaceLeaf w rep t).leaves.Nodup := by
  induction t with
  | leaf v =>
      dsimp only [replaceLeaf]
      split_ifs with hv
      · exact hNdR
      · exact List.nodup_singleton v
  | node l r ihl ihr =>
      have hApp := List.nodup_append.mp hNdT
      have hSubL : leafSet l \ {w} ⊆ leafSet (.node l r) \ {w} :=
        Finset.sdiff_subset_sdiff (by simp [leafSet, BTree.leaves]) Finset.Subset.rfl
      have hSubR : leafSet r \ {w} ⊆ leafSet (.node l r) \ {w} :=
        Finset.sdiff_subset_sdiff (by simp [leafSet, BTree.leaves]) Finset.Subset.rfl
      dsimp only [replaceLeaf, BTree.leaves]
      rw [List.nodup_append]
      refine ⟨ihl hApp.1 (Finset.disjoint_of_subset_left hSubL hDisj),
        ihr hApp.2.1 (Finset.disjoint_of_subset_left hSubR hDisj), fun x hx y hy hEq => ?_⟩
      subst hEq
      have hx' : x ∈ leafSet (replaceLeaf w rep l) := List.mem_toFinset.mpr hx
      have hy' : x ∈ leafSet (replaceLeaf w rep r) := List.mem_toFinset.mpr hy
      by_cases hwl : w ∈ l.leaves
      · have hnr : w ∉ r.leaves := fun h => hApp.2.2 w hwl w h rfl
        rw [leafSet_replaceLeaf_of_mem w rep l hApp.1 hwl] at hx'
        rw [replaceLeaf_eq_of_notMem w rep r hnr] at hy'
        rcases Finset.mem_union.mp hx' with hxL | hxRep
        · exact hApp.2.2 x (List.mem_toFinset.mp (Finset.mem_sdiff.mp hxL).1) x
            (List.mem_toFinset.mp hy') rfl
        · have hxNotW : x ≠ w := fun h => hnr (h ▸ List.mem_toFinset.mp hy')
          exact Finset.disjoint_left.mp (Finset.disjoint_of_subset_left hSubR hDisj)
            (Finset.mem_sdiff.mpr ⟨hy', Finset.notMem_singleton.mpr hxNotW⟩) hxRep
      · rw [replaceLeaf_eq_of_notMem w rep l hwl] at hx'
        by_cases hwr : w ∈ r.leaves
        · rw [leafSet_replaceLeaf_of_mem w rep r hApp.2.1 hwr] at hy'
          rcases Finset.mem_union.mp hy' with hyR | hyRep
          · exact hApp.2.2 x (List.mem_toFinset.mp hx') x
              (List.mem_toFinset.mp (Finset.mem_sdiff.mp hyR).1) rfl
          · have hxNotW : x ≠ w := fun h => hwl (h ▸ List.mem_toFinset.mp hx')
            exact Finset.disjoint_left.mp (Finset.disjoint_of_subset_left hSubL hDisj)
              (Finset.mem_sdiff.mpr ⟨hx', Finset.notMem_singleton.mpr hxNotW⟩) hyRep
        · rw [replaceLeaf_eq_of_notMem w rep r hwr] at hy'
          exact hApp.2.2 x (List.mem_toFinset.mp hx') x (List.mem_toFinset.mp hy') rfl

/-- Every proper subtree of `replaceLeaf w rep t` is either a proper subtree of `rep`, or equals
`replaceLeaf w rep sub'` for some proper subtree `sub'` of `t` (or equals `rep` itself when
`t ≠ .leaf w`). -/
private theorem properSubtree_replaceLeaf (w : Nat) (rep : BTree Nat) (t : BTree Nat) :
    ∀ sub, ProperSubtree sub (replaceLeaf w rep t) →
      ProperSubtree sub rep ∨ ∃ sub', ProperSubtree sub' t ∧ sub = replaceLeaf w rep sub' := by
  induction t with
  | leaf v =>
      intro sub hSub
      dsimp only [replaceLeaf] at hSub
      split_ifs at hSub with hv
      · exact Or.inl hSub
      · cases hSub
  | node l r ihl ihr =>
      intro sub hSub
      dsimp only [replaceLeaf] at hSub
      cases hSub with
      | left_child => exact Or.inr ⟨l, .left_child l r, rfl⟩
      | right_child => exact Or.inr ⟨r, .right_child l r, rfl⟩
      | in_left hL =>
          rcases ihl sub hL with hRep | ⟨sub', hs', rfl⟩
          · exact Or.inl hRep
          · exact Or.inr ⟨sub', .in_left hs', rfl⟩
      | in_right hR =>
          rcases ihr sub hR with hRep | ⟨sub', hs', rfl⟩
          · exact Or.inl hRep
          · exact Or.inr ⟨sub', .in_right hs', rfl⟩

/-- Exact boundary preservation under `contractSubset W` for ANY subset `S' ⊆ (D.contractSubset W).verts`
(works even when `D` contains loops!). -/
private theorem subBoundary_contractSubset_eq {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) {W : Finset Nat} (_hW : W ⊆ D.verts)
    (S' : Finset Nat) (hS' : S' ⊆ (D.contractSubset W).verts) :
    let D' := D.contractSubset W
    let S := if D.freshVert ∈ S' then (S' \ {D.freshVert}) ∪ W else S'
    D.subBoundary S = D'.subBoundary S' := by
  intro D' S
  have hDiffEq : D'.verts \ S' =
      if D.freshVert ∈ S' then D.verts \ S else insert D.freshVert (D.verts \ (S ∪ W)) := by
    ext z
    by_cases hf : D.freshVert ∈ S'
    · simp only [hf, ↓reduceIte, S, D', HyperTensorNet.contractSubset, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨hzV, hzNW⟩, hzNS⟩
        · exact False.elim (hzNS hf)
        · exact ⟨hzV, fun h => by
            rcases h with ⟨hzS, _⟩ | hzW
            · exact hzNS hzS
            · exact hzNW hzW⟩
      · rintro ⟨hzV, hzNS⟩
        have hzNW : z ∉ W := fun h => hzNS (Or.inr h)
        have hzNS' : z ∉ S' := fun h => by
          have hzNe : z ≠ D.freshVert := fun hEq => D.freshVert_notMem (hEq ▸ hzV)
          exact hzNS (Or.inl ⟨h, hzNe⟩)
        exact ⟨Or.inr ⟨hzV, hzNW⟩, hzNS'⟩
    · simp only [hf, ↓reduceIte, S, D', HyperTensorNet.contractSubset, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | ⟨hzV, hzNW⟩, hzNS⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzV, fun h => h.elim hzNS hzNW⟩
      · rintro (rfl | ⟨hzV, hzNS⟩)
        · exact ⟨Or.inl rfl, hf⟩
        · exact ⟨Or.inr ⟨hzV, fun h => hzNS (Or.inr h)⟩, fun h => hzNS (Or.inl h)⟩
  ext e
  rw [D.mem_subBoundary, D'.mem_subBoundary]
  by_cases hf : D.freshVert ∈ S'
  · have hSEq : S = (S' \ {D.freshVert}) ∪ W := by dsimp only [S]; simp [hf]
    have hD'Diff : D'.verts \ S' = D.verts \ S := by rw [hDiffEq]; simp [hf]
    constructor
    · rintro ⟨heSub, heOut⟩
      have heNotInt : e ∉ D.subModes W \ D.subBoundary W := by
        intro hInt
        have hNB := (Finset.mem_sdiff.mp hInt).2
        have hSubW := (Finset.mem_sdiff.mp hInt).1
        apply hNB
        rw [D.mem_subBoundary]
        refine ⟨hSubW, ?_⟩
        rcases heOut with heB | ⟨z, hzDiff, hzi⟩
        · exact Or.inl heB
        · obtain ⟨hzV, hzNS⟩ := Finset.mem_sdiff.mp hzDiff
          exact Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hzV, fun hzW => hzNS (hSEq ▸ Finset.mem_union_right _ hzW)⟩, hzi⟩
      have heM' : e ∈ D'.modes := Finset.mem_sdiff.mpr ⟨D.subModes_sub_modes S heSub, heNotInt⟩
      have heSub' : e ∈ D'.subModes S' := by
        rw [D'.mem_subModes]
        obtain ⟨_, u, hu, hui⟩ := (D.mem_subModes S e).mp heSub
        obtain ⟨huS, huV⟩ := Finset.mem_inter.mp hu
        rw [hSEq] at huS
        rcases Finset.mem_union.mp huS with hu1 | huW
        · have huS' := (Finset.mem_sdiff.mp hu1).1
          have huNeF : u ≠ D.freshVert := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu1).2
          have huD' : u ∈ D'.verts := hS' huS'
          have huRem : u ∈ D.verts \ W := by
            rcases Finset.mem_insert.mp huD' with h | h
            · exact False.elim (huNeF h)
            · exact h
          exact ⟨heM', u, Finset.mem_inter.mpr ⟨huS', huD'⟩,
            (D.contractSubset_inc_rem W huRem).symm ▸ hui⟩
        · have heBW : e ∈ D.subBoundary W := by
            by_contra hNB
            exact heNotInt (Finset.mem_sdiff.mpr
              ⟨(D.mem_subModes W e).mpr ⟨D.inc_sub u huV hui, u, Finset.mem_inter.mpr ⟨huW, huV⟩, hui⟩, hNB⟩)
          exact ⟨heM', D.freshVert, Finset.mem_inter.mpr ⟨hf, Finset.mem_insert_self _ _⟩,
            (D.contractSubset_inc_fresh W).symm ▸ heBW⟩
      refine ⟨heSub', ?_⟩
      rcases heOut with heB | ⟨z, hzDiff, hzi⟩
      · exact Or.inl heB
      · have hzD'Diff : z ∈ D'.verts \ S' := hD'Diff.symm ▸ hzDiff
        have hzRem : z ∈ D.verts \ W := by
          obtain ⟨hzV, hzNS⟩ := Finset.mem_sdiff.mp hzDiff
          exact Finset.mem_sdiff.mpr ⟨hzV, fun hzW => hzNS (hSEq ▸ Finset.mem_union_right _ hzW)⟩
        exact Or.inr ⟨z, hzD'Diff, (D.contractSubset_inc_rem W hzRem).symm ▸ hzi⟩
    · rintro ⟨heSub', heOut'⟩
      have heM : e ∈ D.modes := (Finset.mem_sdiff.mp (D'.subModes_sub_modes S' heSub')).1
      have heSub : e ∈ D.subModes S := by
        rw [D.mem_subModes]
        obtain ⟨_, u, hu, hui⟩ := (D'.mem_subModes S' e).mp heSub'
        obtain ⟨huS', huD'⟩ := Finset.mem_inter.mp hu
        rcases Finset.mem_insert.mp huD' with rfl | huRem
        · rw [D.contractSubset_inc_fresh W] at hui
          obtain ⟨_, w, hw, hwi⟩ := (D.mem_subModes W e).mp (D.subBoundary_sub_subModes W hui)
          exact ⟨heM, w, Finset.mem_inter.mpr
            ⟨hSEq ▸ Finset.mem_union_right _ (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw).2⟩, hwi⟩
        · rw [D.contractSubset_inc_rem W huRem] at hui
          have huV := (Finset.mem_sdiff.mp huRem).1
          have huNeF : u ≠ D.freshVert := fun h => D.freshVert_notMem (h ▸ huV)
          exact ⟨heM, u, Finset.mem_inter.mpr
            ⟨hSEq ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huS', Finset.notMem_singleton.mpr huNeF⟩),
             huV⟩, hui⟩
      refine ⟨heSub, ?_⟩
      rcases heOut' with heB | ⟨z, hzDiff', hzi'⟩
      · exact Or.inl heB
      · have hzDiff : z ∈ D.verts \ S := hD'Diff ▸ hzDiff'
        have hzRem : z ∈ D.verts \ W := by
          obtain ⟨hzV, hzNS⟩ := Finset.mem_sdiff.mp hzDiff
          exact Finset.mem_sdiff.mpr ⟨hzV, fun hzW => hzNS (hSEq ▸ Finset.mem_union_right _ hzW)⟩
        exact Or.inr ⟨z, hzDiff, (D.contractSubset_inc_rem W hzRem) ▸ hzi'⟩
  · have hSEq : S = S' := by dsimp only [S]; simp [hf]
    have hS'SubRem : S' ⊆ D.verts \ W := fun u hu => by
      rcases Finset.mem_insert.mp (hS' hu) with rfl | hRem
      · exact False.elim (hf hu)
      · exact hRem
    have hD'Diff : D'.verts \ S' = insert D.freshVert (D.verts \ (S ∪ W)) := by
      rw [hDiffEq]; simp [hf]
    constructor
    · rintro ⟨heSub, heOut⟩
      obtain ⟨heM, u, hu, hui⟩ := (D.mem_subModes S e).mp heSub
      have huS' : u ∈ S' := hSEq ▸ (Finset.mem_inter.mp hu).1
      have huRem : u ∈ D.verts \ W := hS'SubRem huS'
      have heNotInt : e ∉ D.subModes W \ D.subBoundary W := by
        intro hInt
        exact (Finset.mem_sdiff.mp hInt).2 ((D.mem_subBoundary W e).mpr
          ⟨(Finset.mem_sdiff.mp hInt).1, Or.inr ⟨u, huRem, hui⟩⟩)
      have heM' : e ∈ D'.modes := Finset.mem_sdiff.mpr ⟨heM, heNotInt⟩
      have heSub' : e ∈ D'.subModes S' := (D'.mem_subModes S' e).mpr
        ⟨heM', u, Finset.mem_inter.mpr ⟨huS', hS' huS'⟩, (D.contractSubset_inc_rem W huRem).symm ▸ hui⟩
      refine ⟨heSub', ?_⟩
      rcases heOut with heB | ⟨z, hzDiff, hzi⟩
      · exact Or.inl heB
      · obtain ⟨hzV, hzNS⟩ := Finset.mem_sdiff.mp hzDiff
        by_cases hzW : z ∈ W
        · have heBW : e ∈ D.subBoundary W := (D.mem_subBoundary W e).mpr
            ⟨(D.mem_subModes W e).mpr ⟨heM, z, Finset.mem_inter.mpr ⟨hzW, hzV⟩, hzi⟩,
             Or.inr ⟨u, huRem, hui⟩⟩
          exact Or.inr ⟨D.freshVert, hD'Diff.symm ▸ Finset.mem_insert_self _ _,
            (D.contractSubset_inc_fresh W).symm ▸ heBW⟩
        · have hzRem : z ∈ D.verts \ W := Finset.mem_sdiff.mpr ⟨hzV, hzW⟩
          have hzD'Diff : z ∈ D'.verts \ S' :=
            hD'Diff.symm ▸ Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzV, fun h =>
              (Finset.mem_union.mp h).elim hzNS hzW⟩)
          exact Or.inr ⟨z, hzD'Diff, (D.contractSubset_inc_rem W hzRem).symm ▸ hzi⟩
    · rintro ⟨heSub', heOut'⟩
      obtain ⟨heM', u, hu, hui'⟩ := (D'.mem_subModes S' e).mp heSub'
      have huS' : u ∈ S' := (Finset.mem_inter.mp hu).1
      have huRem : u ∈ D.verts \ W := hS'SubRem huS'
      have hui : e ∈ D.inc u := (D.contractSubset_inc_rem W huRem) ▸ hui'
      have heM : e ∈ D.modes := (Finset.mem_sdiff.mp heM').1
      have heSub : e ∈ D.subModes S := (D.mem_subModes S e).mpr
        ⟨heM, u, Finset.mem_inter.mpr ⟨hSEq.symm ▸ huS', (Finset.mem_sdiff.mp huRem).1⟩, hui⟩
      refine ⟨heSub, ?_⟩
      rcases heOut' with heB | ⟨z, hzDiff', hzi'⟩
      · exact Or.inl heB
      · rw [hD'Diff] at hzDiff'
        rcases Finset.mem_insert.mp hzDiff' with rfl | hzOut
        · rw [D.contractSubset_inc_fresh W] at hzi'
          obtain ⟨_, w, hw, hwi⟩ := (D.mem_subModes W e).mp (D.subBoundary_sub_subModes W hzi')
          have hwW := (Finset.mem_inter.mp hw).1
          have hwNS : w ∉ S := fun h => (Finset.mem_sdiff.mp (hS'SubRem (hSEq ▸ h))).2 hwW
          exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, hwNS⟩, hwi⟩
        · obtain ⟨hzV, hzNU⟩ := Finset.mem_sdiff.mp hzOut
          have hzNS : z ∉ S := fun h => hzNU (Finset.mem_union_left _ h)
          have hzNW : z ∉ W := fun h => hzNU (Finset.mem_union_right _ h)
          exact Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hzV, hzNS⟩,
            (D.contractSubset_inc_rem W (Finset.mem_sdiff.mpr ⟨hzV, hzNW⟩)) ▸ hzi'⟩

/-- **Loop-Agnostic Execution Tree Extraction (`exists_execTree_of_binary_exec`):**
every binary execution `E : NetExec D` (`E.maxSetCard ≤ 2`, valid WITH OR WITHOUT loops) yields an
execution tree `T : BTree Nat` over `D.verts` whose every proper subtree `sub` satisfies
`J.modeVol (D.subBoundary (leafSet sub)) ≤ E.cost`. -/
theorem exists_execTree_of_binary_exec {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {D : HyperTensorNet R J} (E : NetExec D) (hBin : E.maxSetCard ≤ 2) :
    ∃ T : BTree Nat, T.leaves.Nodup ∧ leafSet T = D.verts ∧
      ∀ sub, ProperSubtree sub T → J.modeVol (D.subBoundary (leafSet sub)) ≤ E.cost := by
  induction E with
  | @done D hCard _ =>
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hCard
      refine ⟨.leaf v, List.nodup_singleton v, by simp [leafSet, BTree.leaves, hv],
        fun sub hSub => by cases hSub⟩
  | @step D W hSub hValid rest ih =>
      dsimp only [NetExec.maxSetCard, NetExec.cost] at hBin ⊢
      have hWLe2 : W.card ≤ 2 := le_trans (le_max_left _ _) hBin
      have hRestBin : rest.maxSetCard ≤ 2 := le_trans (le_max_right _ _) hBin
      obtain ⟨T', hNd', hLeaf', hSub'⟩ := ih hRestBin
      have hWPos : 1 ≤ W.card := by
        rcases hValid with h2 | ⟨h1, _⟩ <;> omega
      have hFreshIn : D.freshVert ∈ T'.leaves :=
        List.mem_toFinset.mp (show D.freshVert ∈ leafSet T' from hLeaf'.symm ▸ Finset.mem_insert_self _ _)
      have hSubEq : ∀ (rep : BTree Nat) (hRepLeaf : leafSet rep = W) (hRepNd : rep.leaves.Nodup)
          (hRepProper : ∀ sub, ProperSubtree sub rep → J.modeVol (D.subBoundary (leafSet sub)) ≤ D.stepCost W),
          ∃ T : BTree Nat, T.leaves.Nodup ∧ leafSet T = D.verts ∧
            ∀ sub, ProperSubtree sub T →
              J.modeVol (D.subBoundary (leafSet sub)) ≤ max (D.stepCost W) rest.cost := by
        intro rep hRepLeaf hRepNd hRepProper
        let T := replaceLeaf D.freshVert rep T'
        have hDisj : Disjoint (leafSet T' \ {D.freshVert}) (leafSet rep) := by
          rw [hLeaf', hRepLeaf]
          refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
          obtain ⟨hxV, hxNF⟩ := Finset.mem_sdiff.mp h1
          rcases Finset.mem_insert.mp hxV with rfl | hxRem
          · exact hxNF (Finset.mem_singleton_self _)
          · exact (Finset.mem_sdiff.mp hxRem).2 h2
        have hNdT : T.leaves.Nodup := nodup_replaceLeaf D.freshVert rep T' hNd' hRepNd hDisj
        have hLeafT : leafSet T = D.verts := by
          rw [leafSet_replaceLeaf_of_mem D.freshVert rep T' hNd' hFreshIn, hLeaf', hRepLeaf]
          ext x; simp only [HyperTensorNet.contractSubset, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨rfl | ⟨hxV, _⟩, hxNF⟩ | hxW)
            · exact False.elim (hxNF rfl)
            · exact hxV
            · exact hSub hxW
          · intro hxV
            by_cases hxW : x ∈ W
            · exact Or.inr hxW
            · exact Or.inl ⟨Or.inr ⟨hxV, hxW⟩, fun h => D.freshVert_notMem (h ▸ hxV)⟩
        refine ⟨T, hNdT, hLeafT, fun sub hSubT => ?_⟩
        rcases properSubtree_replaceLeaf D.freshVert rep T' sub hSubT with hInRep | ⟨sub', hs', rfl⟩
        · exact le_trans (hRepProper sub hInRep) (le_max_left _ _)
        · have hSub'Verts : leafSet sub' ⊆ (D.contractSubset W).verts := by
            rw [← hLeaf']
            intro x hx; exact List.mem_toFinset.mpr (hs'.leaves_subset x (List.mem_toFinset.mp hx))
          have hSub'Nd : sub'.leaves.Nodup := by
            have hAux : ∀ {t₁ t₂ : BTree Nat}, ProperSubtree t₁ t₂ → t₂.leaves.Nodup → t₁.leaves.Nodup := by
              intro t₁ t₂ hp hn
              induction hp with
              | left_child l r => exact (List.nodup_append.mp hn).1
              | right_child l r => exact (List.nodup_append.mp hn).2.1
              | in_left _ ihp => exact ihp (List.nodup_append.mp hn).1
              | in_right _ ihp => exact ihp (List.nodup_append.mp hn).2.1
            exact hAux hs' hNd'
          have hLeafSub : leafSet (replaceLeaf D.freshVert rep sub') =
              if D.freshVert ∈ leafSet sub' then (leafSet sub' \ {D.freshVert}) ∪ W else leafSet sub' := by
            by_cases hIn : D.freshVert ∈ sub'.leaves
            · have hInF : D.freshVert ∈ leafSet sub' := List.mem_toFinset.mpr hIn
              simp only [hInF, ↓reduceIte]
              rw [leafSet_replaceLeaf_of_mem D.freshVert rep sub' hSub'Nd hIn, hRepLeaf]
            · have hInF : D.freshVert ∉ leafSet sub' := fun h => hIn (List.mem_toFinset.mp h)
              simp only [hInF, ↓reduceIte]
              rw [replaceLeaf_eq_of_notMem D.freshVert rep sub' hIn]
          rw [hLeafSub, subBoundary_contractSubset_eq D hSub (leafSet sub') hSub'Verts]
          exact le_trans (hSub' sub' hs') (le_max_right _ _)
      by_cases h1 : W.card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        exact hSubEq (.leaf u) (by simp [leafSet, BTree.leaves, hu]) (List.nodup_singleton u)
          (fun _ h => by cases h)
      · have h2 : W.card = 2 := by omega
        obtain ⟨u, v, huv, hWuv⟩ := Finset.card_eq_two.mp h2
        refine hSubEq (.node (.leaf u) (.leaf v)) (by simp [leafSet, BTree.leaves, hWuv])
          (by simp [BTree.leaves, huv]) (fun sub hSubRep => ?_)
        cases hSubRep with
        | left_child =>
            have hSubM : D.subBoundary (leafSet (.leaf u)) ⊆ D.subModes W := by
              refine (D.subBoundary_sub_subModes _).trans ?_
              intro e he; obtain ⟨heM, z, hz, hzi⟩ := (D.mem_subModes _ e).mp he
              have hzu : z = u := by simpa [leafSet, BTree.leaves] using (Finset.mem_inter.mp hz).1
              subst hzu
              exact (D.mem_subModes W e).mpr ⟨heM, z, Finset.mem_inter.mpr
                ⟨hWuv ▸ Finset.mem_insert_self _ _, (Finset.mem_inter.mp hz).2⟩, hzi⟩
            exact J.modeVol_mono hSubM
        | right_child =>
            have hSubM : D.subBoundary (leafSet (.leaf v)) ⊆ D.subModes W := by
              refine (D.subBoundary_sub_subModes _).trans ?_
              intro e he; obtain ⟨heM, z, hz, hzi⟩ := (D.mem_subModes _ e).mp he
              have hzv : z = v := by simpa [leafSet, BTree.leaves] using (Finset.mem_inter.mp hz).1
              subst hzv
              exact (D.mem_subModes W e).mpr ⟨heM, z, Finset.mem_inter.mpr
                ⟨hWuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (Finset.mem_inter.mp hz).2⟩, hzi⟩
            exact J.modeVol_mono hSubM
        | in_left h => cases h
        | in_right h => cases h

/-- Prune a `BTree α` to the topological minor induced by leaves satisfying predicate `p`. -/
def pruneBTree {α : Type} (p : α → Bool) : BTree α → Option (BTree α)
  | .leaf a => if p a then some (.leaf a) else none
  | .node l r =>
      match pruneBTree p l, pruneBTree p r with
      | none, none => none
      | some l', none => some l'
      | none, some r' => some r'
      | some l', some r' => some (.node l' r')

/-- `pruneBTree p t = none` iff no leaf of `t` satisfies `p`. -/
theorem pruneBTree_eq_none_iff {α : Type} (p : α → Bool) (t : BTree α) :
    pruneBTree p t = none ↔ ∀ a ∈ t.leaves, p a = false := by
  induction t with
  | leaf a =>
      dsimp only [pruneBTree, BTree.leaves]
      cases h : p a <;> simp [h]
  | node l r ihl ihr =>
      dsimp only [pruneBTree, BTree.leaves]
      cases hl : pruneBTree p l <;> cases hr : pruneBTree p r <;> simp only [reduceCtorEq, false_iff,
        true_iff, List.mem_append, or_imp, forall_and]
      · exact ⟨ihl.mp hl, ihr.mp hr⟩
      · intro h; exact Option.some_ne_none _ (hr.symm.trans (ihr.mpr h.2))
      · intro h; exact Option.some_ne_none _ (hl.symm.trans (ihl.mpr h.1))
      · intro h; exact Option.some_ne_none _ (hl.symm.trans (ihl.mpr h.1))

/-- When `pruneBTree p t = some t'`, the leaves of `t'` are `t.leaves.filter p`. -/
theorem pruneBTree_leaves {α : Type} (p : α → Bool) (t t' : BTree α)
    (h : pruneBTree p t = some t') :
    t'.leaves = t.leaves.filter p := by
  induction t generalizing t' with
  | leaf a =>
      dsimp only [pruneBTree] at h
      cases hp : p a <;> simp only [hp, ↓reduceIte, Bool.false_eq_true, Option.some.injEq,
        reduceCtorEq] at h
      subst h; simp [BTree.leaves, hp]
  | node l r ihl ihr =>
      dsimp only [pruneBTree] at h
      rw [BTree.leaves, List.filter_append]
      cases hl : pruneBTree p l <;> cases hr : pruneBTree p r <;>
        simp only [hl, hr, Option.some.injEq, reduceCtorEq] at h
      · subst h
        have hfl : l.leaves.filter p = [] := List.filter_eq_nil_iff.mpr fun a ha => by
          rw [(pruneBTree_eq_none_iff p l).mp hl a ha]; decide
        rw [hfl, List.nil_append]; exact ihr _ hr
      · subst h
        have hfr : r.leaves.filter p = [] := List.filter_eq_nil_iff.mpr fun a ha => by
          rw [(pruneBTree_eq_none_iff p r).mp hr a ha]; decide
        rw [hfr, List.append_nil]; exact ihl _ hl
      · subst h
        rw [BTree.leaves, ihl _ hl, ihr _ hr]

/-- **Topological Minor Edge Correspondence:**
every proper subtree `sub'` of `pruneBTree p t = some t'` lifts to a proper subtree `sub` of `t`
with `sub.leaves.filter p = sub'.leaves`. -/
theorem pruneBTree_properSubtree {α : Type} (p : α → Bool) (t t' : BTree α)
    (h : pruneBTree p t = some t') :
    ∀ sub', ProperSubtree sub' t' →
      ∃ sub, ProperSubtree sub t ∧ sub.leaves.filter p = sub'.leaves := by
  induction t generalizing t' with
  | leaf a =>
      dsimp only [pruneBTree] at h
      cases hp : p a <;> simp only [hp, ↓reduceIte, Bool.false_eq_true, Option.some.injEq,
        reduceCtorEq] at h
      subst h; intro sub' hs'; cases hs'
  | node l r ihl ihr =>
      dsimp only [pruneBTree] at h
      cases hl : pruneBTree p l <;> cases hr : pruneBTree p r <;>
        simp only [hl, hr, Option.some.injEq, reduceCtorEq] at h
      · subst h
        intro sub' hs'
        obtain ⟨sub, hs, hEq⟩ := ihr _ hr sub' hs'
        exact ⟨sub, .in_right hs, hEq⟩
      · subst h
        intro sub' hs'
        obtain ⟨sub, hs, hEq⟩ := ihl _ hl sub' hs'
        exact ⟨sub, .in_left hs, hEq⟩
      · subst h
        intro sub' hs'
        cases hs' with
        | left_child => exact ⟨l, .left_child l r, (pruneBTree_leaves p l _ hl).symm⟩
        | right_child => exact ⟨r, .right_child l r, (pruneBTree_leaves p r _ hr).symm⟩
        | in_left hL =>
            obtain ⟨sub, hs, hEq⟩ := ihl _ hl sub' hL
            exact ⟨sub, .in_left hs, hEq⟩
        | in_right hR =>
            obtain ⟨sub, hs, hEq⟩ := ihr _ hr sub' hR
            exact ⟨sub, .in_right hs, hEq⟩

/-- Helper multiplying two zero-default conditionals into a single conjunction conditional. -/
private theorem ite_mul_ite_zero {α : Type} [MulZeroClass α] (P Q : Prop) [Decidable P]
    [Decidable Q] (x y : α) :
    (if P then x else 0) * (if Q then y else 0) = if P ∧ Q then x * y else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Direct evaluation formula for `(equivPosOfEq h).symm`. -/
private theorem equivPosOfEq_symm_apply {M : Type} {J : ModeTyping M} {S₁ S₂ : Finset M}
    (h : S₁ = S₂) (p : ModePos J S₂) (x : S₁) :
    (equivPosOfEq h).symm p x = p ⟨x.1, h.subset x.2⟩ :=
  rfl

/-- **Opaque 4-Part Tensor-Network Evaluation Factorization (`Lemma 6.2` core):**
factors `core.evalTensor (gluePos hBnd.subset pR pC)` as `(A_mat * B_mat) pR pC` across `B_cut`
whenever `core.verts = W_R ∪ W_C` separates `B_R` from `B_C` and `I_R` from `I_C` across `B_cut`. -/
private theorem evalTensor_four_part_factor {K N : Type} [Field K] [DecidableEq N]
    {J_ext : ModeTyping N} (core : HyperTensorNet K J_ext)
    (B_R B_C B_cut : Finset N) (W_R W_C : Finset Nat)
    (hBnd : core.boundary = B_R ∪ B_C) (hDisjBC : Disjoint B_R B_C)
    (hBCutSub : B_cut ⊆ core.modes)
    (hVPart : core.verts = W_R ∪ W_C) (hVDisj : Disjoint W_R W_C)
    (hWR_Sub : W_R ⊆ core.verts) (hWC_Sub : W_C ⊆ core.verts)
    (hWR_BC : ∀ v ∈ W_R, ∀ e ∈ core.inc v, e ∈ B_C → e ∈ B_cut)
    (hWC_BR : ∀ v ∈ W_C, ∀ e ∈ core.inc v, e ∈ B_R → e ∈ B_cut)
    (hWC_not_IR : ∀ v ∈ W_C, ∀ e ∈ core.inc v,
      e ∉ (core.subModes W_R) \ (core.boundary ∪ B_cut)) :
    ∃ (A_mat : Matrix (ModePos J_ext B_R) (ModePos J_ext B_cut) K)
      (B_mat : Matrix (ModePos J_ext B_cut) (ModePos J_ext B_C) K),
      ∀ (pR : ModePos J_ext B_R) (pC : ModePos J_ext B_C),
        core.evalTensor (gluePos hBnd.subset pR pC) = (A_mat * B_mat) pR pC := by
  classical
  let B_cut_R := B_cut ∩ B_R
  let B_cut_C := B_cut ∩ B_C
  let I_cut := B_cut \ core.boundary
  let I_all := core.modes \ core.boundary
  let I_R := (core.subModes W_R) \ (core.boundary ∪ B_cut)
  let I_C := I_all \ (I_cut ∪ I_R)
  have hWR_inc_sub : ∀ v ∈ W_R, core.inc v ⊆ B_R ∪ B_cut ∪ I_R := by
    intro v hv e hvi
    have hvC := hWR_Sub hv
    by_cases heB : e ∈ core.boundary
    · rw [hBnd] at heB
      rcases Finset.mem_union.mp heB with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hWR_BC v hv e hvi h2))
    · by_cases heC : e ∈ B_cut
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ heC)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨(core.mem_subModes W_R e).mpr ⟨core.inc_sub v hvC hvi, v,
            Finset.mem_inter.mpr ⟨hv, hvC⟩, hvi⟩,
           fun h => (Finset.mem_union.mp h).elim heB heC⟩)
  have hWC_inc_sub : ∀ v ∈ W_C, core.inc v ⊆ B_C ∪ B_cut ∪ I_C := by
    intro v hv e hvi
    have hvC := hWC_Sub hv
    by_cases heB : e ∈ core.boundary
    · rw [hBnd] at heB
      rcases Finset.mem_union.mp heB with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hWC_BR v hv e hvi h1))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
    · by_cases heC : e ∈ B_cut
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ heC)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨core.inc_sub v hvC hvi, heB⟩, fun h => ?_⟩)
        rcases Finset.mem_union.mp h with h1 | h2
        · exact heC (Finset.mem_sdiff.mp h1).1
        · exact hWC_not_IR v hv e hvi h2
  have hBCutPart : B_cut = B_cut_R ∪ B_cut_C ∪ I_cut := by
    ext e; simp only [B_cut_R, B_cut_C, I_cut, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro he
      by_cases hb : e ∈ core.boundary
      · rw [hBnd] at hb
        rcases Finset.mem_union.mp hb with h1 | h2
        · exact Or.inl (Or.inl ⟨he, h1⟩)
        · exact Or.inl (Or.inr ⟨he, h2⟩)
      · exact Or.inr ⟨he, hb⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hIAllPart : I_all = I_cut ∪ I_R ∪ I_C := by
    ext e; simp only [I_all, I_cut, I_R, I_C, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro ⟨heM, heNB⟩
      by_cases h1 : e ∈ B_cut
      · exact Or.inl (Or.inl ⟨h1, heNB⟩)
      · by_cases h2 : e ∈ core.subModes W_R
        · exact Or.inl (Or.inr ⟨h2, fun h => h.elim heNB h1⟩)
        · exact Or.inr ⟨⟨heM, heNB⟩, fun h => h.elim (fun hc => h1 hc.1) (fun hr => h2 hr.1)⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, _⟩)
      · exact ⟨hBCutSub h1, h2⟩
      · exact ⟨core.subModes_sub_modes W_R h1, fun hb => h2 (Or.inl hb)⟩
      · exact h1
  let A_mat : Matrix (ModePos J_ext B_R) (ModePos J_ext B_cut) K := fun pR c =>
    if ∀ e (h1 : e ∈ B_cut_R),
        pR ⟨e, (Finset.mem_inter.mp h1).2⟩ = c ⟨e, (Finset.mem_inter.mp h1).1⟩
    then
      ∑ qR : ModePos J_ext I_R,
        ∏ v ∈ W_R.attach, core.tensor v.1
          (gluePos (hWR_inc_sub v.1 v.2) (gluePos (Finset.Subset.refl _) pR c) qR)
    else 0
  let B_mat : Matrix (ModePos J_ext B_cut) (ModePos J_ext B_C) K := fun c pC =>
    if ∀ e (h1 : e ∈ B_cut_C),
        pC ⟨e, (Finset.mem_inter.mp h1).2⟩ = c ⟨e, (Finset.mem_inter.mp h1).1⟩
    then
      ∑ qC : ModePos J_ext I_C,
        ∏ v ∈ W_C.attach, core.tensor v.1
          (gluePos (hWC_inc_sub v.1 v.2) (gluePos (Finset.Subset.refl _) pC c) qC)
    else 0
  refine ⟨A_mat, B_mat, fun pR pC => ?_⟩
  dsimp only [Matrix.mul_apply]
  unfold HyperTensorNet.evalTensor
  let eInt : (ModePos J_ext I_cut × ModePos J_ext I_R × ModePos J_ext I_C) ≃
      ModePos J_ext I_all :=
    { toFun := fun ⟨qI, qR, qC⟩ =>
        gluePos hIAllPart.subset (gluePos (Finset.Subset.refl _) qI qR) qC
      invFun := fun q =>
        (resPos (hIAllPart.symm ▸ Finset.subset_union_left.trans Finset.subset_union_left) q,
         resPos (hIAllPart.symm ▸ Finset.subset_union_right.trans Finset.subset_union_left) q,
         resPos (hIAllPart.symm ▸ Finset.subset_union_right) q)
      left_inv := fun ⟨qI, qR, qC⟩ => by
        ext ⟨e, he⟩
        · simp [resPos, gluePos, he]
        · have hNotI : e ∉ I_cut := fun h =>
            (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
          simp [resPos, gluePos, he, hNotI]
        · have hNotIR : e ∉ I_cut ∪ I_R := (Finset.mem_sdiff.mp he).2
          simp [resPos, gluePos, hNotIR]
      right_inv := fun q => by
        funext ⟨e, he⟩
        simp only [gluePos, resPos]
        split_ifs with h1 h2 <;> rfl }
  rw [← Fintype.sum_equiv eInt _ _ (fun _ => rfl)]
  have hEIntI : ∀ qI qR qC e (he : e ∈ I_cut),
      eInt (qI, qR, qC) ⟨e, hIAllPart.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ he)⟩ =
        qI ⟨e, he⟩ := fun qI qR qC e he => by
    have hIn : e ∈ I_cut ∪ I_R := Finset.mem_union_left _ he
    simp only [eInt, Equiv.coe_fn_mk, gluePos, hIn, he, ↓reduceDIte]
  have hEIntR : ∀ qI qR qC e (he : e ∈ I_R) (hNI : e ∉ I_cut),
      eInt (qI, qR, qC) ⟨e, hIAllPart.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ he)⟩ =
        qR ⟨e, he⟩ := fun qI qR qC e he hNI => by
    have hIn : e ∈ I_cut ∪ I_R := Finset.mem_union_right _ he
    simp only [eInt, Equiv.coe_fn_mk, gluePos, hIn, hNI, ↓reduceDIte]
  have hEIntC : ∀ qI qR qC e (he : e ∈ I_C),
      eInt (qI, qR, qC) ⟨e, hIAllPart.symm ▸ Finset.mem_union_right _ he⟩ =
        qC ⟨e, he⟩ := fun qI qR qC e he => by
    have hNot : e ∉ I_cut ∪ I_R := (Finset.mem_sdiff.mp he).2
    simp only [eInt, Equiv.coe_fn_mk, gluePos, hNot, ↓reduceDIte]
  let mkC : ModePos J_ext I_cut → ModePos J_ext B_cut := fun qI =>
    gluePos hBCutPart.subset
      (gluePos (Finset.Subset.refl _)
        (resPos Finset.inter_subset_right pR)
        (resPos Finset.inter_subset_right pC)) qI
  have hMkCR : ∀ qI e (h1 : e ∈ B_cut_R),
      mkC qI ⟨e, (Finset.mem_inter.mp h1).1⟩ = pR ⟨e, (Finset.mem_inter.mp h1).2⟩ :=
    fun qI e h1 => by
      have hInU : e ∈ B_cut_R ∪ B_cut_C := Finset.mem_union_left _ h1
      simp only [mkC, gluePos, hInU, h1, ↓reduceDIte, resPos]
  have hMkCC : ∀ qI e (h1 : e ∈ B_cut_C),
      mkC qI ⟨e, (Finset.mem_inter.mp h1).1⟩ = pC ⟨e, (Finset.mem_inter.mp h1).2⟩ :=
    fun qI e h1 => by
      have hInU : e ∈ B_cut_R ∪ B_cut_C := Finset.mem_union_right _ h1
      have hNotR : e ∉ B_cut_R := fun hR =>
        Finset.disjoint_left.mp hDisjBC (Finset.mem_inter.mp hR).2 (Finset.mem_inter.mp h1).2
      simp only [mkC, gluePos, hInU, hNotR, ↓reduceDIte, resPos]
  have hMkCI : ∀ qI e (he : e ∈ I_cut),
      mkC qI ⟨e, (Finset.mem_sdiff.mp he).1⟩ = qI ⟨e, he⟩ := fun qI e he => by
    have hNotU : e ∉ B_cut_R ∪ B_cut_C := by
      intro hU
      have hNB := (Finset.mem_sdiff.mp he).2
      rcases Finset.mem_union.mp hU with h1 | h2
      · exact hNB (hBnd ▸ Finset.mem_union_left _ (Finset.mem_inter.mp h1).2)
      · exact hNB (hBnd ▸ Finset.mem_union_right _ (Finset.mem_inter.mp h2).2)
    simp only [mkC, gluePos, hNotU, ↓reduceDIte]
  have hSumC : (∑ c : ModePos J_ext B_cut, A_mat pR c * B_mat c pC) =
      ∑ qI : ModePos J_ext I_cut,
        (∑ qR : ModePos J_ext I_R,
          ∏ v ∈ W_R.attach, core.tensor v.1
            (gluePos (hWR_inc_sub v.1 v.2) (gluePos (Finset.Subset.refl _) pR (mkC qI)) qR)) *
        (∑ qC : ModePos J_ext I_C,
          ∏ v ∈ W_C.attach, core.tensor v.1
            (gluePos (hWC_inc_sub v.1 v.2) (gluePos (Finset.Subset.refl _) pC (mkC qI)) qC)) := by
    have hPin : ∀ c : ModePos J_ext B_cut,
        A_mat pR c * B_mat c pC =
        if (∀ e (h1 : e ∈ B_cut_R), pR ⟨e, (Finset.mem_inter.mp h1).2⟩ = c ⟨e, (Finset.mem_inter.mp h1).1⟩) ∧
           (∀ e (h1 : e ∈ B_cut_C), pC ⟨e, (Finset.mem_inter.mp h1).2⟩ = c ⟨e, (Finset.mem_inter.mp h1).1⟩)
        then
          (∑ qR : ModePos J_ext I_R,
            ∏ v ∈ W_R.attach, core.tensor v.1
              (gluePos (hWR_inc_sub v.1 v.2) (gluePos (Finset.Subset.refl _) pR c) qR)) *
          (∑ qC : ModePos J_ext I_C,
            ∏ v ∈ W_C.attach, core.tensor v.1
              (gluePos (hWC_inc_sub v.1 v.2) (gluePos (Finset.Subset.refl _) pC c) qC))
        else 0 := fun c => ite_mul_ite_zero _ _ _ _
    simp_rw [hPin]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij mkC (fun qI _ => ?_) (fun q1 _ q2 _ hEq => ?_)
      (fun c hc => ?_) (fun qI _ => rfl)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun e h1 => (hMkCR qI e h1).symm, fun e h1 => (hMkCC qI e h1).symm⟩⟩
    · funext ⟨e, he⟩
      have hAt := congrFun hEq ⟨e, (Finset.mem_sdiff.mp he).1⟩
      rwa [hMkCI q1 e he, hMkCI q2 e he] at hAt
    · obtain ⟨_, hAgreeR, hAgreeC⟩ := Finset.mem_filter.mp hc
      refine ⟨resPos Finset.sdiff_subset c, Finset.mem_univ _, ?_⟩
      funext ⟨e, he⟩
      by_cases hR : e ∈ B_cut_R
      · exact (hMkCR _ e hR).trans (hAgreeR e hR)
      · by_cases hC : e ∈ B_cut_C
        · exact (hMkCC _ e hC).trans (hAgreeC e hC)
        · have hIC : e ∈ I_cut := Finset.mem_sdiff.mpr ⟨he, fun hB => by
            rw [hBnd] at hB
            rcases Finset.mem_union.mp hB with h1 | h2
            · exact hR (Finset.mem_inter.mpr ⟨he, h1⟩)
            · exact hC (Finset.mem_inter.mpr ⟨he, h2⟩)⟩
          exact hMkCI _ e hIC
  rw [hSumC, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun qI _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun qR _ => Finset.sum_congr rfl fun qC _ => ?_
  rw [hVPart, Finset.prod_union hVDisj]
  congr 1
  · rw [← Finset.prod_attach W_R]
    refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
    congr 1; funext ⟨e, hei⟩
    by_cases heB : e ∈ core.boundary
    · rw [gluePos_apply_left (core.inc_sub_boundary_union_sdiff v) _ _ _ heB]
      by_cases heBR : e ∈ B_R
      · have heInL : e ∈ B_R ∪ B_cut := Finset.mem_union_left _ heBR
        rw [gluePos_apply_left hBnd.subset _ _ _ heBR,
          gluePos_apply_left (hWR_inc_sub v hv) _ _ _ heInL,
          gluePos_apply_left (Finset.Subset.refl (B_R ∪ B_cut)) _ _ _ heBR]
      · have heBC : e ∈ B_C := (Finset.mem_union.mp (hBnd ▸ heB)).resolve_left heBR
        have heCut : e ∈ B_cut := hWR_BC v hv e hei heBC
        have heCutC : e ∈ B_cut_C := Finset.mem_inter.mpr ⟨heCut, heBC⟩
        have heInL : e ∈ B_R ∪ B_cut := Finset.mem_union_right _ heCut
        rw [gluePos_apply_right hBnd.subset _ _ _ heBR heBC,
          gluePos_apply_left (hWR_inc_sub v hv) _ _ _ heInL,
          gluePos_apply_right (Finset.Subset.refl (B_R ∪ B_cut)) _ _ _ heBR heCut,
          hMkCC qI e heCutC]
    · have heIAll : e ∈ I_all := Finset.mem_sdiff.mpr ⟨core.inc_sub v (hWR_Sub hv) hei, heB⟩
      rw [gluePos_apply_right (core.inc_sub_boundary_union_sdiff v) _ _ _ heB heIAll]
      have heNBR : e ∉ B_R := fun h => heB (hBnd ▸ Finset.mem_union_left _ h)
      by_cases heCut : e ∈ B_cut
      · have heIC : e ∈ I_cut := Finset.mem_sdiff.mpr ⟨heCut, heB⟩
        have heInL : e ∈ B_R ∪ B_cut := Finset.mem_union_right _ heCut
        rw [hEIntI qI qR qC e heIC,
          gluePos_apply_left (hWR_inc_sub v hv) _ _ _ heInL,
          gluePos_apply_right (Finset.Subset.refl (B_R ∪ B_cut)) _ _ _ heNBR heCut,
          hMkCI qI e heIC]
      · have heNL : e ∉ B_R ∪ B_cut := fun h => (Finset.mem_union.mp h).elim heNBR heCut
        have heIR : e ∈ I_R := Finset.mem_sdiff.mpr
          ⟨(core.mem_subModes W_R e).mpr ⟨core.inc_sub v (hWR_Sub hv) hei, v,
            Finset.mem_inter.mpr ⟨hv, hWR_Sub hv⟩, hei⟩,
           fun h => (Finset.mem_union.mp h).elim heB heCut⟩
        have heNIC : e ∉ I_cut := fun h => heCut (Finset.mem_sdiff.mp h).1
        rw [hEIntR qI qR qC e heIR heNIC,
          gluePos_apply_right (hWR_inc_sub v hv) _ _ _ heNL heIR]
  · rw [← Finset.prod_attach W_C]
    refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
    congr 1; funext ⟨e, hei⟩
    by_cases heB : e ∈ core.boundary
    · rw [gluePos_apply_left (core.inc_sub_boundary_union_sdiff v) _ _ _ heB]
      by_cases heBC : e ∈ B_C
      · have heNBR : e ∉ B_R := fun h => Finset.disjoint_left.mp hDisjBC h heBC
        have heInL : e ∈ B_C ∪ B_cut := Finset.mem_union_left _ heBC
        rw [gluePos_apply_right hBnd.subset _ _ _ heNBR heBC,
          gluePos_apply_left (hWC_inc_sub v hv) _ _ _ heInL,
          gluePos_apply_left (Finset.Subset.refl (B_C ∪ B_cut)) _ _ _ heBC]
      · have heBR : e ∈ B_R := (Finset.mem_union.mp (hBnd ▸ heB)).resolve_right heBC
        have heCut : e ∈ B_cut := hWC_BR v hv e hei heBR
        have heCutR : e ∈ B_cut_R := Finset.mem_inter.mpr ⟨heCut, heBR⟩
        have heInL : e ∈ B_C ∪ B_cut := Finset.mem_union_right _ heCut
        rw [gluePos_apply_left hBnd.subset _ _ _ heBR,
          gluePos_apply_left (hWC_inc_sub v hv) _ _ _ heInL,
          gluePos_apply_right (Finset.Subset.refl (B_C ∪ B_cut)) _ _ _ heBC heCut,
          hMkCR qI e heCutR]
    · have heIAll : e ∈ I_all := Finset.mem_sdiff.mpr ⟨core.inc_sub v (hWC_Sub hv) hei, heB⟩
      rw [gluePos_apply_right (core.inc_sub_boundary_union_sdiff v) _ _ _ heB heIAll]
      have heNBC : e ∉ B_C := fun h => heB (hBnd ▸ Finset.mem_union_right _ h)
      by_cases heCut : e ∈ B_cut
      · have heIC : e ∈ I_cut := Finset.mem_sdiff.mpr ⟨heCut, heB⟩
        have heInL : e ∈ B_C ∪ B_cut := Finset.mem_union_right _ heCut
        rw [hEIntI qI qR qC e heIC,
          gluePos_apply_left (hWC_inc_sub v hv) _ _ _ heInL,
          gluePos_apply_right (Finset.Subset.refl (B_C ∪ B_cut)) _ _ _ heNBC heCut,
          hMkCI qI e heIC]
      · have heNL : e ∉ B_C ∪ B_cut := fun h => (Finset.mem_union.mp h).elim heNBC heCut
        have heNIR : e ∉ I_R := hWC_not_IR v hv e hei
        have heNIC : e ∉ I_cut := fun h => heCut (Finset.mem_sdiff.mp h).1
        have heIC' : e ∈ I_C := Finset.mem_sdiff.mpr
          ⟨heIAll, fun h => (Finset.mem_union.mp h).elim heNIC heNIR⟩
        rw [hEIntC qI qR qC e heIC',
          gluePos_apply_right (hWC_inc_sub v hv) _ _ _ heNL heIC']

/-- **4-Part Flattening Factorization Core (`Lemma 6.2` algebraic core):**
for a multilinear form `F` (`F.outSocket = ∅`), any realization `R_F : F.Realization`, and any
vertex subset `U ⊆ R_F.net.verts`, letting `S_R` be the active sockets whose socket vertices lie
in `U`, the cut flattening `socketCutFlattening F S_R` factors through
`ModePos J_ext (R_F.net.subBoundary U)`, so `socketCutRank F S_R ≤ J_ext.modeVol (R_F.net.subBoundary U)`
(handling empty `W_R`/`W_C` automatically via `Finset.prod_empty = 1`). -/
theorem socketCutRank_le_subBoundary_vol {K M : Type} [Field K] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (F : SocketedMultilinearMap K J ℓ)
    (hOut : F.outSocket = ∅) (R_F : F.Realization) (U : Finset Nat) (_hU : U ⊆ R_F.net.verts) :
    let J_ext := J.extendNat R_F.auxLen R_F.auxLen_pos
    let S_R : Finset (SocketId ℓ) := F.activeSockets.filter fun id =>
      (match id with
      | some s => decide (R_F.sockVert s ∈ U)
      | none => false) = true
    socketCutRank F S_R ≤ J_ext.modeVol (R_F.net.subBoundary U) := by
  classical
  intro J_ext S_R
  let D := R_F.net
  let core := R_F.core
  let B_cut := D.subBoundary U
  let S_C := F.activeSockets \ S_R
  let E_R := S_R.biUnion F.socketModes
  let E_C := S_C.biUnion F.socketModes
  let W_R := core.verts ∩ U
  let W_C := core.verts \ U
  have hS_RSub : S_R ⊆ F.activeSockets := Finset.filter_subset _ _
  have hNoneNotAct : (none : SocketId ℓ) ∉ F.activeSockets := by
    simp [SocketedMultilinearMap.activeSockets, SocketedMultilinearMap.socketModes, hOut]
  have hEAllEq : E_R ∪ E_C = F.allModes := by
    apply Finset.Subset.antisymm _ (F.allModes_sub_cut_union S_R)
    intro e he
    rw [← F.activeSockets_biUnion_socketModes]
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨id, hid, heid⟩ := Finset.mem_biUnion.mp h1
      exact Finset.mem_biUnion.mpr ⟨id, hS_RSub hid, heid⟩
    · obtain ⟨id, hid, heid⟩ := Finset.mem_biUnion.mp h2
      exact Finset.mem_biUnion.mpr ⟨id, (Finset.mem_sdiff.mp hid).1, heid⟩
  have hERECDisj : Disjoint E_R E_C := F.biUnion_socketModes_disjoint Finset.disjoint_sdiff
  have hEmbBnd : core.boundary = embedModes E_R ∪ embedModes E_C := by
    rw [R_F.core_boundary, ← hEAllEq, embedModes_union]
  have hDIncCore : ∀ v ∈ core.verts, D.inc v = core.inc v := fun v hv => by
    change (if v ∈ core.verts then core.inc v else _) = core.inc v
    simp only [hv, ↓reduceIte]
  have hDIncSock : ∀ s : Fin ℓ, D.inc (R_F.sockVert s) = embedModes (F.inSockets s) := fun s => by
    have hNC : R_F.sockVert s ∉ core.verts := Finset.disjoint_right.mp
      R_F.disjoint_core_sockVertSet (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    have hCond : core.freshVert ≤ R_F.sockVert s ∧ R_F.sockVert s - core.freshVert < ℓ := by
      dsimp only [SocketedMultilinearMap.Realization.sockVert, core]; have := s.2; omega
    change (if R_F.sockVert s ∈ core.verts then core.inc _
      else if hs : core.freshVert ≤ R_F.sockVert s ∧ R_F.sockVert s - core.freshVert < ℓ then
        embedModes (F.inSockets ⟨R_F.sockVert s - core.freshVert, hs.2⟩)
      else ∅) = embedModes (F.inSockets s)
    simp only [hNC, hCond, and_self, ↓reduceIte, ↓reduceDIte]
    have hFin : (⟨R_F.sockVert s - core.freshVert, hCond.2⟩ : Fin ℓ) = s := by
      apply Fin.ext
      dsimp only [SocketedMultilinearMap.Realization.sockVert, core]; omega
    rw [hFin]
  have hSockVertMemD : ∀ s : Fin ℓ, R_F.sockVert s ∈ D.verts := fun s =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hWR_BC : ∀ v ∈ W_R, ∀ e ∈ core.inc v, e ∈ embedModes E_C → e ∈ B_cut := by
    intro v hv e hvi heC
    have hvC := (Finset.mem_inter.mp hv).1
    have hvU := (Finset.mem_inter.mp hv).2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp heC
    obtain ⟨id, hidC, haid⟩ := Finset.mem_biUnion.mp ha
    cases id with
    | none => exact False.elim (hNoneNotAct (Finset.mem_sdiff.mp hidC).1)
    | some s =>
        have hsNU : R_F.sockVert s ∉ U := fun hIn =>
          (Finset.mem_sdiff.mp hidC).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hidC).1, decide_eq_true hIn⟩)
        rw [D.mem_subBoundary]
        exact ⟨(D.mem_subModes U _).mpr ⟨core.inc_sub v hvC hvi, v,
          Finset.mem_inter.mpr ⟨hvU, Finset.mem_union_left _ hvC⟩, (hDIncCore v hvC).symm ▸ hvi⟩,
          Or.inr ⟨R_F.sockVert s, Finset.mem_sdiff.mpr ⟨hSockVertMemD s, hsNU⟩,
            (hDIncSock s).symm ▸ (mem_embedModes _ _).mpr haid⟩⟩
  have hWC_BR : ∀ v ∈ W_C, ∀ e ∈ core.inc v, e ∈ embedModes E_R → e ∈ B_cut := by
    intro v hv e hvi heR
    have hvC := (Finset.mem_sdiff.mp hv).1
    have hvNU := (Finset.mem_sdiff.mp hv).2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp heR
    obtain ⟨id, hidR, haid⟩ := Finset.mem_biUnion.mp ha
    cases id with
    | none => exact False.elim (hNoneNotAct (hS_RSub hidR))
    | some s =>
        have hsU : R_F.sockVert s ∈ U := of_decide_eq_true (Finset.mem_filter.mp hidR).2
        rw [D.mem_subBoundary]
        exact ⟨(D.mem_subModes U _).mpr ⟨core.inc_sub v hvC hvi, R_F.sockVert s,
          Finset.mem_inter.mpr ⟨hsU, hSockVertMemD s⟩,
          (hDIncSock s).symm ▸ (mem_embedModes _ _).mpr haid⟩,
          Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvC, hvNU⟩,
            (hDIncCore v hvC).symm ▸ hvi⟩⟩
  have hWC_not_IR : ∀ v ∈ W_C, ∀ e ∈ core.inc v,
      e ∉ (core.subModes W_R) \ (core.boundary ∪ B_cut) := by
    intro v hv e hvi heIR
    have hvC := (Finset.mem_sdiff.mp hv).1
    have hvNU := (Finset.mem_sdiff.mp hv).2
    obtain ⟨heSubR, heNBU⟩ := Finset.mem_sdiff.mp heIR
    obtain ⟨heM, u, hu, hui⟩ := (core.mem_subModes W_R e).mp heSubR
    have huC := (Finset.mem_inter.mp hu).2
    have huU := (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).2
    have heBCut : e ∈ B_cut := by
      rw [D.mem_subBoundary]
      exact ⟨(D.mem_subModes U e).mpr ⟨heM, u, Finset.mem_inter.mpr
        ⟨huU, Finset.mem_union_left _ huC⟩, (hDIncCore u huC).symm ▸ hui⟩,
        Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvC, hvNU⟩,
          (hDIncCore v hvC).symm ▸ hvi⟩⟩
    exact heNBU (Finset.mem_union_right _ heBCut)
  have hVPart : core.verts = W_R ∪ W_C := by
    ext v; simp only [W_R, W_C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun hv => if h : v ∈ U then Or.inl ⟨hv, h⟩ else Or.inr ⟨hv, h⟩,
      fun h => h.elim And.left And.left⟩
  have hVDisj : Disjoint W_R W_C :=
    Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hBCutSub : B_cut ⊆ core.modes :=
    D.subBoundary_sub_subModes U |>.trans (D.subModes_sub_modes U)
  obtain ⟨A_mat, B_mat, hEvalEq⟩ := evalTensor_four_part_factor core
    (embedModes E_R) (embedModes E_C) B_cut W_R W_C hEmbBnd (embedModes_disjoint hERECDisj)
    hBCutSub hVPart hVDisj Finset.inter_subset_left Finset.sdiff_subset hWR_BC hWC_BR hWC_not_IR
  let embR : ModePos J E_R → ModePos J_ext (embedModes E_R) :=
    (embedModePos J R_F.auxLen R_F.auxLen_pos).symm
  let embC : ModePos J E_C → ModePos J_ext (embedModes E_C) :=
    (embedModePos J R_F.auxLen R_F.auxLen_pos).symm
  let A_mat' : Matrix (ModePos J E_R) (ModePos J_ext B_cut) K := fun jR c => A_mat (embR jR) c
  let B_mat' : Matrix (ModePos J_ext B_cut) (ModePos J E_C) K := fun c jC => B_mat c (embC jC)
  have hFactor : socketCutFlattening F S_R = A_mat' * B_mat' := by
    ext jR jC
    change F.coeff (gluePos (F.allModes_sub_cut_union S_R) jR jC) =
      (A_mat * B_mat) (embR jR) (embC jC)
    rw [← R_F.core_eval (gluePos (F.allModes_sub_cut_union S_R) jR jC),
      ← hEvalEq (embR jR) (embC jC)]
    congr 1; funext ⟨e, he⟩
    cases e with
    | inr m =>
        exact False.elim (inr_notMem_embedModes _ m (R_F.core_boundary.subset he))
    | inl a =>
        dsimp only
        rw [equivPosOfEq_symm_apply, embedModePos_symm_inl]
        by_cases haR : a ∈ E_R
        · have heER : Sum.inl a ∈ embedModes E_R := (mem_embedModes _ _).mpr haR
          rw [gluePos_apply_left (F.allModes_sub_cut_union S_R) _ _ _ haR,
            gluePos_apply_left hEmbBnd.subset _ _ _ heER]
          dsimp only [embR]; rw [embedModePos_symm_inl]
        · have ha : a ∈ F.allModes :=
            (mem_embedModes F.allModes a).mp (R_F.core_boundary.subset he)
          have haC : a ∈ E_C := (Finset.mem_union.mp (hEAllEq.symm ▸ ha)).resolve_left haR
          have heNER : Sum.inl a ∉ embedModes E_R := fun h => haR ((mem_embedModes _ _).mp h)
          have heEC : Sum.inl a ∈ embedModes E_C := (mem_embedModes _ _).mpr haC
          rw [gluePos_apply_right (F.allModes_sub_cut_union S_R) _ _ _ haR haC,
            gluePos_apply_right hEmbBnd.subset _ _ _ heNER heEC]
          dsimp only [embC]; rw [embedModePos_symm_inl]
  unfold socketCutRank
  rw [hFactor]
  have hCard := card_modePos J_ext B_cut
  exact le_trans (Matrix.rank_mul_le_left A_mat' B_mat') (hCard ▸ Matrix.rank_le_card_width A_mat')

/-- **`Lemma 6.2` of AKK '19 (`socketWidth_le_mapCost_of_form`):**
for every multilinear form `F` (`F.outSocket = ∅`) with `2 ≤ F.numSockets` over any field `[Field K]`,
the socket-width is a lower bound on tensor-network complexity: `w(F) ≤ c(F)`. -/
theorem socketWidth_le_mapCost_of_form {K M : Type} [Field K] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (F : SocketedMultilinearMap K J ℓ)
    (hOut : F.outSocket = ∅) (h2 : 2 ≤ F.numSockets) :
    socketWidth F (Finset.card_pos.mp (by rw [F.activeSockets_card]; omega)) ≤ F.mapCost := by
  classical
  have hNE : F.activeSockets.Nonempty := Finset.card_pos.mp (by rw [F.activeSockets_card]; omega)
  obtain ⟨R_F, hCostEq⟩ := F.exists_minCost_realization
  let D := R_F.net
  have hDNE : D.verts.Nonempty := R_F.netWith_verts_nonempty _
  obtain ⟨E, hECost, hEBin, _⟩ := D.exists_binary_minCost_exec hDNE
  obtain ⟨T, hTNd, hTLeaf, hTBound⟩ := exists_execTree_of_binary_exec E hEBin
  let actSockVerts : Finset Nat :=
    ((Finset.univ : Finset (Fin ℓ)).filter fun s => (F.inSockets s).Nonempty).image R_F.sockVert
  let p : Nat → Bool := fun v => decide (v ∈ actSockVerts)
  have hActSubD : actSockVerts ⊆ D.verts := by
    intro x hx; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hHasLeaf : ∃ v ∈ T.leaves, p v = true := by
    obtain ⟨id, hid⟩ := hNE
    cases id with
    | none =>
        have : F.outSocket.Nonempty := (Finset.mem_filter.mp hid).2
        rw [hOut] at this; exact False.elim (Finset.not_nonempty_empty this)
    | some s =>
        have hs : (F.inSockets s).Nonempty := (Finset.mem_filter.mp hid).2
        have hvA : R_F.sockVert s ∈ actSockVerts :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
        have hvLeaf : R_F.sockVert s ∈ leafSet T := hTLeaf.symm ▸ hActSubD hvA
        exact ⟨R_F.sockVert s, List.mem_toFinset.mp hvLeaf, decide_eq_true hvA⟩
  cases hPr : pruneBTree p T with
  | none =>
      obtain ⟨v, hv, hpv⟩ := hHasLeaf
      rw [(pruneBTree_eq_none_iff p T).mp hPr v hv] at hpv; cases hpv
  | some T' =>
      -- Relabel each active socket vertex `R_F.sockVert s` back to `some s : SocketId ℓ`.
      let toSockId : Nat → SocketId ℓ := fun v =>
        if h : R_F.core.freshVert ≤ v ∧ v - R_F.core.freshVert < ℓ then
          some ⟨v - R_F.core.freshVert, h.2⟩
        else none
      have hToSockVert : ∀ s : Fin ℓ, toSockId (R_F.sockVert s) = some s := fun s => by
        have h1 : R_F.core.freshVert ≤ R_F.sockVert s ∧ R_F.sockVert s - R_F.core.freshVert < ℓ := by
          dsimp only [SocketedMultilinearMap.Realization.sockVert]; have := s.2; omega
        dsimp only [toSockId]; simp only [h1, and_self, ↓reduceDIte]
        congr 1; apply Fin.ext
        dsimp only [SocketedMultilinearMap.Realization.sockVert]; omega
      have hT'Leaves : T'.leaves = T.leaves.filter p := pruneBTree_leaves p T T' hPr
      have hT'Set : T'.leaves.toFinset = actSockVerts := by
        rw [hT'Leaves]; ext x
        simp only [List.mem_toFinset, List.mem_filter, p, decide_eq_true_eq]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        have hxLeaf : x ∈ leafSet T := hTLeaf.symm ▸ hActSubD h
        exact List.mem_toFinset.mp hxLeaf
      let TS : SocketTree F :=
        { tree := btreeMap toSockId T'
          leaves_nodup := by
            rw [btreeMap_leaves]
            refine (List.nodup_map_iff_inj_on (hT'Leaves ▸ hTNd.filter p)).mpr fun a ha b hb hEq => ?_
            have ha' : a ∈ actSockVerts := hT'Set ▸ List.mem_toFinset.mpr ha
            have hb' : b ∈ actSockVerts := hT'Set ▸ List.mem_toFinset.mpr hb
            obtain ⟨sa, _, rfl⟩ := Finset.mem_image.mp ha'
            obtain ⟨sb, _, rfl⟩ := Finset.mem_image.mp hb'
            rw [hToSockVert sa, hToSockVert sb] at hEq
            rw [Option.some.inj hEq]
          leaves_eq_active := by
            rw [btreeMap_leaves, List.toFinset_map, hT'Set]
            ext id; cases id with
            | none =>
                simp only [Finset.mem_image, SocketedMultilinearMap.mem_activeSockets,
                  SocketedMultilinearMap.socketModes, hOut, Finset.not_nonempty_empty, iff_false,
                  not_exists, not_and]
                intro x hx hEq
                obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
                rw [hToSockVert s] at hEq; cases hEq
            | some s =>
                simp only [Finset.mem_image, SocketedMultilinearMap.mem_activeSockets,
                  SocketedMultilinearMap.socketModes]
                constructor
                · rintro ⟨x, hx, hEq⟩
                  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hx
                  rw [hToSockVert s'] at hEq
                  have : s' = s := Option.some.inj hEq
                  subst this; exact (Finset.mem_filter.mp hs').2
                · intro hs
                  exact ⟨R_F.sockVert s, Finset.mem_image_of_mem _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩), hToSockVert s⟩ }
      have hWidthLe : TS.width ≤ F.mapCost := by
        change (btreeMap toSockId T').socketCutMaxRank F ≤ F.mapCost
        refine socketCutMaxRank_le_of_properSubtrees F F.mapCost _ fun subS hSubS => ?_
        -- Lift `subS` back through `btreeMap` and `pruneBTree` to a proper subtree `sub` of `T`.
        have hLiftMap : ∀ {α β : Type} (f : α → β) {t₁ : BTree α} {u : BTree β},
            ProperSubtree u (btreeMap f t₁) → ∃ v, ProperSubtree v t₁ ∧ u = btreeMap f v := by
          intro α β f t₁
          induction t₁ with
          | leaf _ => intro _ hu; cases hu
          | node l r ihl ihr =>
              intro u hu
              cases hu with
              | left_child => exact ⟨l, .left_child l r, rfl⟩
              | right_child => exact ⟨r, .right_child l r, rfl⟩
              | in_left hL => obtain ⟨v, hv, rfl⟩ := ihl hL; exact ⟨v, .in_left hv, rfl⟩
              | in_right hR => obtain ⟨v, hv, rfl⟩ := ihr hR; exact ⟨v, .in_right hv, rfl⟩
        obtain ⟨sub', hSub', rfl⟩ := hLiftMap toSockId hSubS
        obtain ⟨sub, hSub, hFilt⟩ := pruneBTree_properSubtree p T T' hPr sub' hSub'
        have hUSub : leafSet sub ⊆ D.verts := by
          rw [← hTLeaf]
          intro x hx; exact List.mem_toFinset.mpr (hSub.leaves_subset x (List.mem_toFinset.mp hx))
        have hSREq : (btreeMap toSockId sub').leaves.toFinset =
            F.activeSockets.filter fun id =>
              (match id with
              | some s => decide (R_F.sockVert s ∈ leafSet sub)
              | none => false) = true := by
          rw [btreeMap_leaves, List.toFinset_map]
          ext id
          cases id with
          | none =>
              simp only [Finset.mem_image, Finset.mem_filter, Bool.false_eq_true, and_false,
                iff_false, not_exists, not_and]
              intro x hx hEq
              have hxA : x ∈ actSockVerts := hT'Set ▸ List.mem_toFinset.mpr
                (hSub'.leaves_subset x (List.mem_toFinset.mp hx))
              obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hxA
              rw [hToSockVert s] at hEq; cases hEq
          | some s =>
              simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
              constructor
              · rintro ⟨x, hx, hEq⟩
                have hxF : x ∈ sub.leaves.filter p := hFilt.symm ▸ hx
                obtain ⟨hxSub, hpx⟩ := List.mem_filter.mp hxF
                have hxA : x ∈ actSockVerts := of_decide_eq_true hpx
                obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hxA
                rw [hToSockVert s'] at hEq
                have : s' = s := Option.some.inj hEq
                subst this
                have hAct : some s' ∈ F.activeSockets :=
                  (F.mem_activeSockets (some s')).mpr (Finset.mem_filter.mp hs').2
                exact ⟨hAct, List.mem_toFinset.mpr hxSub⟩
              · rintro ⟨hsAct, hsSub⟩
                have hsNE : (F.inSockets s).Nonempty := (F.mem_activeSockets (some s)).mp hsAct
                have hvA : R_F.sockVert s ∈ actSockVerts :=
                  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsNE⟩)
                have hvSub' : R_F.sockVert s ∈ sub'.leaves :=
                  hFilt ▸ List.mem_filter.mpr ⟨List.mem_toFinset.mp hsSub, decide_eq_true hvA⟩
                exact ⟨R_F.sockVert s, hvSub', hToSockVert s⟩
        rw [hSREq]
        have hStep1 := socketCutRank_le_subBoundary_vol F hOut R_F (leafSet sub) hUSub
        have hStep2 := hTBound sub hSub
        have hCostD : E.cost = F.mapCost := by
          rw [hECost]; exact hCostEq
        exact le_trans hStep1 (hCostD ▸ hStep2)
      exact le_trans (socketWidth_le_of_tree F hNE TS) hWidthLe

/-- **`Theorem 1.4` of AKK '19 (`socketWidth_le_mapCost`, `[AKK19-E1]`-Guarded):**
for every socketed `ℓ`-linear map `A` with at least two non-empty sockets (`2 ≤ A.numSockets`) over
any field `[Field K]`, its tensor-network complexity is at least its socket-width: `w(A) ≤ c(A)`. -/
theorem socketWidth_le_mapCost {K M : Type} [Field K] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap K J ℓ) (h2 : 2 ≤ A.numSockets) :
    socketWidth A (Finset.card_pos.mp (by rw [A.activeSockets_card]; omega)) ≤ A.mapCost := by
  have hℓ : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    have hLe1 : A.numSockets ≤ 1 := by
      unfold SocketedMultilinearMap.numSockets
      have : ((Finset.univ : Finset (Fin 0)).filter fun s => (A.inSockets s).Nonempty).card = 0 := by
        simp
      rw [this]; split_ifs <;> omega
    omega
  have hA : A.activeSockets.Nonempty := Finset.card_pos.mp (by rw [A.activeSockets_card]; omega)
  have hF : (formOfMap A).activeSockets.Nonempty :=
    Finset.card_pos.mp (by rw [(formOfMap A).activeSockets_card, formOfMap_numSockets]; omega)
  calc socketWidth A hA
      = socketWidth (formOfMap A) hF := (socketWidth_formOfMap_eq A hA hF).symm
    _ ≤ (formOfMap A).mapCost :=
        socketWidth_le_mapCost_of_form (formOfMap A) rfl (by rw [formOfMap_numSockets]; exact h2)
    _ ≤ A.mapCost := mapCost_formOfMap_le hℓ A

end PNP.AKK19SocketWidthCore
