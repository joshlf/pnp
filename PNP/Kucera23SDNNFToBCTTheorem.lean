/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kucera23BCTAndMVSDNNFCore
import PNP.Kucera23BCTToSDNNFTheorem

/-!
# Compiling Smooth Structured DNNFs to Binary Constraint Trees (`Kučera 2023`, `Theorems 14 & 21`)

Formalizes Section 4 (`Lemmas 16–20`, `Theorem 14`, `Theorem 21`) of Petr Kučera, *"Binary
Constraint Trees and Structured Decomposability"* (*29th CP 2023*, LIPIcs Vol. 280, Art. 22,
pp. 22:1–22:19, `doi:10.4230/LIPIcs.CP.2023.22`):

1. **Computable Reachability & Compaction (`mvCompactReachable`):** Eliminates unreachable DAG
   vertices while preserving `MVIsSmoothSDNNF`, `MVNoConst`, `MVNonEmptyOr`, variable support,
   evaluation, and size (`≤ D.size`), guarding against unreachable `∧`-gate leakage into `Λ(t)`.
2. **V-Tree D-Nodes & `∨`-Paths (`Lemmas 16–17`):** Proves `mvVarsAt D.nodes v = (mvDnodeOf T D v).vars`
   for every reachable vertex `v`, exact child d-node alignment for conjunctions and disjunctions,
   and `∨`-path d-node invariance.
3. **Derivation-Tree Certificates, `Lemma 18`, & Surjection onto Models:** Proves every certificate
   tree contains a unique `∧`-gate in `Λ(t)` for every internal v-tree node `t`, establishes the
   surjection from certificates onto satisfying assignments, proves the exact bijection between BCT
   solutions and `CertSkeleton` (and `MVIsMinimalCert` under `MVNoNestedOr ∧ MVUniqueLitPerVal`),
   correcting the over-strong 1-to-1 certificate-to-model claim for non-deterministic SDNNFs.
4. **Preorder V-Tree `ConstraintTree` & `(C1)`–`(C2)` BCT (`Lemmas 19–20`, `Theorems 14 & 21`):**
   Constructs the `2n - 1`-variable BCT encoding with reachable-leaf `n = 1` guard and total domain
   sum `∑ |dom(z_k)| ≤ D.size`, proving `Theorem 21` and the bidirectional polynomial equivalence
   `Theorem 14` with `Theorem 9`.
-/

set_option autoImplicit false

namespace PNP.Kucera23SDNNFToBCTTheorem

open scoped BigOperators
open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.BF21StructuredDDNNFAndSimpleSmoothCore
open PNP.Kucera23BCTAndMVSDNNFCore
open PNP.Kucera23BCTToSDNNFTheorem

/-! ## Section 1: V-Tree D-Nodes, `∨`-Paths, and `Lemmas 16–17` -/

/-- The unique lowest v-tree node covering vertex `i`'s variable support (`Section 2.3`). -/
def mvDnodeOf {n : Nat} (T : Vtree n) (D : MVNNF n) (i : Nat) : Vtree n :=
  T.lowestCover (mvVarsAt D.nodes i)

/-- Every vertex in a constant-free, non-empty-or well-formed `MVNNF` has nonempty support. -/
theorem mvVarsAt_nonempty {n : Nat} {D : MVNNF n} (hwf : MVWellFormed D) (hbin : MVBinaryAnd D)
    (hnc : MVNoConst D) (hneo : MVNonEmptyOr D) {i : Nat} (hi : i < D.nodes.length) :
    (mvVarsAt D.nodes i).Nonempty := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hnd : D.nodes[i]? with
    | none => rw [List.getElem?_eq_getElem hi] at hnd; cases hnd
    | some nd =>
      have hlt := hwf.2 i nd hnd
      cases nd with
      | const b => exact False.elim (hnc i b hnd)
      | lit v a => rw [mvVarsAt_lit _ hnd]; exact ⟨v, Finset.mem_singleton_self v⟩
      | andNode kids =>
        rcases hbin i kids hnd with ⟨l, r, rfl⟩
        have hl : l < i := hlt l (List.mem_cons_self ..)
        have hr : r < i := hlt r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [mvVarsAt_and2 hnd hl hr]
        exact (ih l hl (Nat.lt_trans hl hi)).mono Finset.subset_union_left
      | orNode kids =>
        rcases List.exists_cons_of_ne_nil (hneo i kids hnd) with ⟨c0, _, hkl⟩
        have hc0 : c0 ∈ kids := by rw [hkl]; exact List.mem_cons_self ..
        have hlt0 : c0 < i := hlt c0 hc0
        exact (ih c0 hlt0 (Nat.lt_trans hlt0 hi)).mono (mvVarsAt_child_subset hwf.2 hnd hc0)

/-- Exact d-node characterization for binary conjunctions with nonempty child supports. -/
theorem mvDnodeOf_andNode {n : Nat} {T : Vtree n} {D : MVNNF n} (hsm : MVIsSmoothSDNNF T D)
    (hnc : MVNoConst D) (hneo : MVNonEmptyOr D) {i l r : Nat} (hi : i < D.nodes.length)
    (hnd : D.nodes[i]? = some (.andNode [l, r])) :
    ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧ mvDnodeOf T D i = .node vL vR ∧
      ((mvVarsAt D.nodes l ⊆ vL.vars ∧ mvVarsAt D.nodes r ⊆ vR.vars) ∨
       (mvVarsAt D.nodes l ⊆ vR.vars ∧ mvVarsAt D.nodes r ⊆ vL.vars)) := by
  have hwf := hsm.1.1; have hbin := hsm.1.2.1; have hresp := hsm.1.2.2
  have hlt := hwf.2 i _ hnd
  have hlLt : l < i := hlt l (List.mem_cons_self ..)
  have hrLt : r < i := hlt r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hlne := mvVarsAt_nonempty hwf hbin hnc hneo (Nat.lt_trans hlLt hi)
  have hrne := mvVarsAt_nonempty hwf hbin hnc hneo (Nat.lt_trans hrLt hi)
  rcases hresp.2.2 i l r hnd with ⟨vL, vR, hsub, hdir⟩
  have hvars : mvVarsAt D.nodes i = mvVarsAt D.nodes l ∪ mvVarsAt D.nodes r := mvVarsAt_and2 hnd hlLt hrLt
  have hsubT : mvVarsAt D.nodes i ⊆ (Vtree.node vL vR).vars := by
    rw [hvars, Vtree.vars]
    rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Finset.union_subset_union hl hr
    · exact (Finset.union_subset_union hl hr).trans fun w hw => by
        simp only [Finset.mem_union] at hw ⊢; exact hw.symm
  have hlc := T.lowestCover_spec hresp.1 (mvVarsAt D.nodes i)
    (by rw [hvars]; exact hlne.mono Finset.subset_union_left) (hsubT.trans hsub.vars_subset)
  have hlc1 : (mvDnodeOf T D i).Subtree (.node vL vR) := (hlc.2.2.2 (.node vL vR) hsub).1 hsubT
  have hval := hsub.isValid hresp.1
  refine ⟨vL, vR, hsub, ?_, hdir⟩
  rcases hlc1 with heq | hll | hrr
  · exact heq
  · exfalso; rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rcases hrne with ⟨w, hw⟩
      exact Finset.disjoint_left.1 hval.2.2
        (hll.vars_subset (hlc.2.1 (by rw [hvars]; exact Finset.mem_union_right _ hw))) (hr hw)
    · rcases hlne with ⟨w, hw⟩
      exact Finset.disjoint_left.1 hval.2.2
        (hll.vars_subset (hlc.2.1 (by rw [hvars]; exact Finset.mem_union_left _ hw))) (hl hw)
  · exfalso; rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rcases hlne with ⟨w, hw⟩
      exact Finset.disjoint_left.1 hval.2.2 (hl hw)
        (hrr.vars_subset (hlc.2.1 (by rw [hvars]; exact Finset.mem_union_left _ hw)))
    · rcases hrne with ⟨w, hw⟩
      exact Finset.disjoint_left.1 hval.2.2 (hr hw)
        (hrr.vars_subset (hlc.2.1 (by rw [hvars]; exact Finset.mem_union_right _ hw)))

/-- **Lemma 16 (`Kučera 2023`):** For every vertex `v` reachable from the root of a constant-free,
non-empty-or smooth SDNNF `D` covering `T.vars`, `mvDnodeOf T D v` is a subtree of `T` with
`mvVarsAt D.nodes v = (mvDnodeOf T D v).vars`, conjunctions split onto the two children of their
d-node, disjunctions preserve d-node on all children, and literals map to leaf d-nodes. -/
theorem lemma16_dnode_vars_eq {n : Nat} {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) :
    (∀ v : Nat, MVReach D.nodes D.root v →
      (mvDnodeOf T D v).Subtree T ∧ mvVarsAt D.nodes v = (mvDnodeOf T D v).vars) ∧
    (∀ v l r : Nat, MVReach D.nodes D.root v → D.nodes[v]? = some (.andNode [l, r]) →
      ∃ tL tR : Vtree n, (Vtree.node tL tR).Subtree T ∧ mvDnodeOf T D v = .node tL tR ∧
        ((mvDnodeOf T D l = tL ∧ mvDnodeOf T D r = tR) ∨
         (mvDnodeOf T D l = tR ∧ mvDnodeOf T D r = tL))) ∧
    (∀ v : Nat, ∀ kids : List Nat, D.nodes[v]? = some (.orNode kids) →
      ∀ c ∈ kids, mvDnodeOf T D c = mvDnodeOf T D v) ∧
    (∀ v : Nat, ∀ w : Fin n, ∀ a : Nat, D.nodes[v]? = some (.lit w a) →
      mvDnodeOf T D v = .leaf w) := by
  have hwf := hsm.1.1
  have hpart : ∀ {A B X Y : Finset (Fin n)}, A ⊆ X → B ⊆ Y → Disjoint X Y →
      A ∪ B = X ∪ Y → A = X ∧ B = Y := by
    intro A B X Y hAX hBY hdisj hunion
    constructor
    · ext x; refine ⟨fun hx => hAX hx, fun hx => ?_⟩
      have h1 : x ∈ A ∪ B := hunion.symm ▸ Finset.mem_union_left Y hx
      rcases Finset.mem_union.1 h1 with hA | hB
      · exact hA
      · exact False.elim (Finset.disjoint_left.1 hdisj hx (hBY hB))
    · ext x; refine ⟨fun hx => hBY hx, fun hx => ?_⟩
      have h1 : x ∈ A ∪ B := hunion.symm ▸ Finset.mem_union_right X hx
      rcases Finset.mem_union.1 h1 with hA | hB
      · exact False.elim (Finset.disjoint_left.1 hdisj (hAX hA) hx)
      · exact hB
  have hgen : ∀ {u v : Nat}, u < D.nodes.length → (mvDnodeOf T D u).Subtree T →
      mvVarsAt D.nodes u = (mvDnodeOf T D u).vars → MVReach D.nodes u v →
      (mvDnodeOf T D v).Subtree T ∧ mvVarsAt D.nodes v = (mvDnodeOf T D v).vars := by
    intro u v hu hsubU hvarsU hr; induction hr with
    | refl _ => exact ⟨hsubU, hvarsU⟩
    | @step u₀ c w nd hnd hc hrest ih =>
      have hlt := hwf.2 u₀ nd hnd; have hcLt : c < D.nodes.length := Nat.lt_trans (hlt c hc) hu
      cases nd with
      | const b => exact False.elim (hnc u₀ b hnd)
      | lit _ _ => simp [MVNNFNode.children] at hc
      | orNode kids =>
        have hvc : mvVarsAt D.nodes c = mvVarsAt D.nodes u₀ := hsm.2 u₀ kids hnd c hc
        have hdc : mvDnodeOf T D c = mvDnodeOf T D u₀ := by unfold mvDnodeOf; rw [hvc]
        exact ih hcLt (hdc ▸ hsubU) (by rw [hvc, hdc, hvarsU])
      | andNode kids =>
        rcases hsm.1.2.1 u₀ kids hnd with ⟨l, r, rfl⟩
        rcases mvDnodeOf_andNode hsm hnc hneo hu hnd with ⟨tL, tR, hsubLR, hdEq, hdir⟩
        have hvalLR := hsubLR.isValid hT.1
        have hlLt : l < u₀ := hlt l (List.mem_cons_self ..)
        have hrLt : r < u₀ := hlt r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hunion : mvVarsAt D.nodes l ∪ mvVarsAt D.nodes r = tL.vars ∪ tR.vars := by
          rw [← mvVarsAt_and2 hnd hlLt hrLt, hvarsU, hdEq, Vtree.vars]
        have hsubL := vtree_subtree_left hsubLR; have hsubR := vtree_subtree_right hsubLR
        simp only [MVNNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hdir with ⟨hlS, hrS⟩ | ⟨hlS, hrS⟩
        · have ⟨heqL, heqR⟩ := hpart hlS hrS hvalLR.2.2 hunion
          rcases hc with rfl | rfl
          · have hdl : mvDnodeOf T D c = tL := by
              unfold mvDnodeOf; rw [heqL]; exact lowestCover_of_subtree_vars hT.1 hsubL
            exact ih hcLt (hdl ▸ hsubL) (by rw [hdl, heqL])
          · have hdr : mvDnodeOf T D c = tR := by
              unfold mvDnodeOf; rw [heqR]; exact lowestCover_of_subtree_vars hT.1 hsubR
            exact ih hcLt (hdr ▸ hsubR) (by rw [hdr, heqR])
        · have hunion' : mvVarsAt D.nodes l ∪ mvVarsAt D.nodes r = tR.vars ∪ tL.vars := by
            rw [hunion, Finset.union_comm]
          have ⟨heqL, heqR⟩ := hpart hlS hrS hvalLR.2.2.symm hunion'
          rcases hc with rfl | rfl
          · have hdl : mvDnodeOf T D c = tR := by
              unfold mvDnodeOf; rw [heqL]; exact lowestCover_of_subtree_vars hT.1 hsubR
            exact ih hcLt (hdl ▸ hsubR) (by rw [hdl, heqL])
          · have hdr : mvDnodeOf T D c = tL := by
              unfold mvDnodeOf; rw [heqR]; exact lowestCover_of_subtree_vars hT.1 hsubL
            exact ih hcLt (hdr ▸ hsubL) (by rw [hdr, heqR])
  have hrootV : mvVarsAt D.nodes D.root = T.vars := by rw [hT.2]; exact hroot
  have hrootD : mvDnodeOf T D D.root = T := by
    unfold mvDnodeOf; rw [hrootV]; exact lowestCover_of_subtree_vars hT.1 (Vtree.Subtree.refl T)
  have hreachSpec : ∀ v, MVReach D.nodes D.root v →
      (mvDnodeOf T D v).Subtree T ∧ mvVarsAt D.nodes v = (mvDnodeOf T D v).vars :=
    fun v hr => hgen hwf.1 (by rw [hrootD]; exact Vtree.Subtree.refl T) (by rw [hrootD, hrootV]) hr
  refine ⟨hreachSpec, fun v l r hr hnd => ?_, fun v kids hnd c hc => by
      unfold mvDnodeOf; rw [hsm.2 v kids hnd c hc],
    fun v w a hnd => by
      unfold mvDnodeOf; rw [mvVarsAt_lit _ hnd]
      exact lowestCover_of_subtree_vars hT.1 (vtree_leaf_subtree_of_mem hT.1 (hT.2 ▸ Finset.mem_univ w))⟩
  have hvLt : v < D.nodes.length := mvReach_lt_length hwf.2 hr hwf.1
  rcases mvDnodeOf_andNode hsm hnc hneo hvLt hnd with ⟨tL, tR, hsubLR, hdEq, hdir⟩
  have hvalLR := hsubLR.isValid hT.1
  have hlt := hwf.2 v _ hnd
  have hlLt : l < v := hlt l (List.mem_cons_self ..)
  have hrLt : r < v := hlt r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hunion : mvVarsAt D.nodes l ∪ mvVarsAt D.nodes r = tL.vars ∪ tR.vars := by
    rw [← mvVarsAt_and2 hnd hlLt hrLt, (hreachSpec v hr).2, hdEq, Vtree.vars]
  have hsubL := vtree_subtree_left hsubLR; have hsubR := vtree_subtree_right hsubLR
  refine ⟨tL, tR, hsubLR, hdEq, ?_⟩
  rcases hdir with ⟨hlS, hrS⟩ | ⟨hlS, hrS⟩
  · have ⟨heqL, heqR⟩ := hpart hlS hrS hvalLR.2.2 hunion
    exact Or.inl ⟨by unfold mvDnodeOf; rw [heqL]; exact lowestCover_of_subtree_vars hT.1 hsubL,
      by unfold mvDnodeOf; rw [heqR]; exact lowestCover_of_subtree_vars hT.1 hsubR⟩
  · have ⟨heqL, heqR⟩ := hpart hlS hrS hvalLR.2.2.symm (by rw [hunion, Finset.union_comm])
    exact Or.inr ⟨by unfold mvDnodeOf; rw [heqL]; exact lowestCover_of_subtree_vars hT.1 hsubR,
      by unfold mvDnodeOf; rw [heqR]; exact lowestCover_of_subtree_vars hT.1 hsubL⟩

/-- Chain of zero or more `∨`-gate steps from `u` to `w` in `nodes`. -/
inductive MVOrChain {n : Nat} (nodes : List (MVNNFNode n)) : Nat → Nat → Prop where
  | refl (u : Nat) : MVOrChain nodes u u
  | step {u c w : Nat} {kids : List Nat} (hnd : nodes[u]? = some (.orNode kids))
      (hc : c ∈ kids) (hrest : MVOrChain nodes c w) : MVOrChain nodes u w

/-- Every `MVOrChain` is a directed reachability path (`MVReach`). -/
theorem MVOrChain.toReach {n : Nat} {nodes : List (MVNNFNode n)} {u w : Nat}
    (h : MVOrChain nodes u w) : MVReach nodes u w := by
  induction h with | refl _ => exact .refl _ | step hnd hc _ ih => exact .step hnd hc ih

/-- Satisfaction propagates upward along any `MVOrChain`. -/
theorem MVOrChain.eval_true {n : Nat} {nodes : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    {τ : Fin n → Nat} {u w : Nat} (h : MVOrChain nodes u w) (hw : mvEvalAt nodes τ w = true) :
    mvEvalAt nodes τ u = true := by
  induction h with
  | refl _ => exact hw
  | step hnd hc _ ih =>
    rw [mvEvalAt_orNode hnd (hwf _ _ hnd), List.any_eq_true]; exact ⟨_, hc, ih hw⟩

/-- Computable `MVOrChain` predicate on topologically ordered `MVNNF` prefixes. -/
def mvOrChainBool {n : Nat} (nodes : List (MVNNFNode n)) (u w : Nat) : Bool :=
  if u == w then true
  else match nodes[u]? with
    | some (.orNode kids) => kids.any fun c => if _h : c < u then mvOrChainBool nodes c w else false
    | _ => false
termination_by u

/-- Equivalence of `mvOrChainBool` and `MVOrChain` on well-formed prefixes. -/
theorem mvOrChainBool_eq_true_iff {n : Nat} {nodes : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    (u w : Nat) : mvOrChainBool nodes u w = true ↔ MVOrChain nodes u w := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rw [mvOrChainBool]
    by_cases huw : u = w
    · subst huw; simp [MVOrChain.refl]
    · simp only [beq_false_of_ne huw, Bool.false_eq_true, ↓reduceIte]
      cases hnd : nodes[u]? with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        intro hr; cases hr with | refl => exact huw rfl | step h1 _ _ => rw [hnd] at h1; cases h1
      | some nd =>
        cases nd with
        | orNode kids =>
          have hlt := hwf u _ hnd; simp only [List.any_eq_true]
          constructor
          · rintro ⟨c, hc, hrc⟩; have hcu : c < u := hlt c hc; simp only [hcu, ↓reduceDIte] at hrc
            exact MVOrChain.step hnd hc ((ih c hcu).1 hrc)
          · intro hr; cases hr with
            | refl => exact False.elim (huw rfl)
            | @step _ c _ _ h1 hc hrest =>
              rw [hnd] at h1; cases h1; have hcu : c < u := hlt c hc
              exact ⟨c, hc, by simp only [hcu, ↓reduceDIte]; exact (ih c hcu).2 hrest⟩
        | const _ | lit _ _ | andNode _ =>
          simp only [Bool.false_eq_true, false_iff]
          intro hr; cases hr with | refl => exact huw rfl | step h1 _ _ => rw [hnd] at h1; cases h1

/-- An `∨`-path (`Section 4`) from a binary `∧`-gate `v` to vertex `w`: one step into a child of
`v` followed by zero or more `∨`-gate steps (`MVOrChain`). -/
def MVOrPath {n : Nat} (nodes : List (MVNNFNode n)) (v w : Nat) : Prop :=
  ∃ l r : Nat, nodes[v]? = some (.andNode [l, r]) ∧ (MVOrChain nodes l w ∨ MVOrChain nodes r w)

/-- Computable `∨`-path predicate from binary `∧`-gate `v` to vertex `w`. -/
def mvOrPathBool {n : Nat} (nodes : List (MVNNFNode n)) (v w : Nat) : Bool :=
  match nodes[v]? with
  | some (.andNode [l, r]) => mvOrChainBool nodes l w || mvOrChainBool nodes r w
  | _ => false

/-- Equivalence of `mvOrPathBool` and `MVOrPath` on well-formed prefixes. -/
theorem mvOrPathBool_eq_true_iff {n : Nat} {nodes : List (MVNNFNode n)} (hwf : MVWFPrefix nodes)
    (v w : Nat) : mvOrPathBool nodes v w = true ↔ MVOrPath nodes v w := by
  unfold mvOrPathBool MVOrPath
  cases hnd : nodes[v]? with
  | none => simp
  | some nd =>
    cases nd with
    | andNode ks =>
      rcases ks with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> simp [mvOrChainBool_eq_true_iff hwf]
    | const _ | lit _ _ | orNode _ => simp

/-- **Lemma 17 (`Kučera 2023`):** Along any `MVOrChain` in a smooth SDNNF, all vertices share the
same d-node; along any `MVOrPath` from a reachable `∧`-gate `v` to `w`, `mvDnodeOf T D w` is a
child of `mvDnodeOf T D v`. -/
theorem lemma17_orPath_dnode {n : Nat} {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) :
    (∀ u w : Nat, MVOrChain D.nodes u w → mvDnodeOf T D u = mvDnodeOf T D w) ∧
    (∀ v w : Nat, MVReach D.nodes D.root v → MVOrPath D.nodes v w →
      ∃ tL tR : Vtree n, mvDnodeOf T D v = .node tL tR ∧
        (mvDnodeOf T D w = tL ∨ mvDnodeOf T D w = tR)) := by
  have h16 := lemma16_dnode_vars_eq hT hsm hnc hneo hroot
  have hchain : ∀ u w, MVOrChain D.nodes u w → mvDnodeOf T D u = mvDnodeOf T D w := by
    intro u w h; induction h with
    | refl _ => rfl
    | step hnd hc _ ih => rw [← ih, h16.2.2.1 _ _ hnd _ hc]
  refine ⟨hchain, fun v w hr ⟨l, r, hnd, hlr⟩ => ?_⟩
  rcases h16.2.1 v l r hr hnd with ⟨tL, tR, _, hdV, hdir⟩
  refine ⟨tL, tR, hdV, ?_⟩
  rcases hlr with hL | hR
  · rw [← hchain l w hL]; rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
  · rw [← hchain r w hR]; rcases hdir with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr h2; exact Or.inl h2]

/-- Any reachable vertex `v` whose d-node equals the root v-tree `T` is reached from `D.root` by an
`MVOrChain` (no `∧`-gate can lie on the path since every `∧`-gate strictly shrinks variable support). -/
theorem mvOrChain_of_reach_dnode_root {n : Nat} {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) {v : Nat}
    (hr : MVReach D.nodes D.root v) (hd : mvDnodeOf T D v = T) :
    MVOrChain D.nodes D.root v := by
  have h16 := lemma16_dnode_vars_eq hT hsm hnc hneo hroot
  have hvVars : mvVarsAt D.nodes v = T.vars := by rw [(h16.1 v hr).2, hd]
  have hgen : ∀ {u w : Nat}, MVReach D.nodes D.root u → MVReach D.nodes u w →
      mvVarsAt D.nodes w = T.vars → MVOrChain D.nodes u w := by
    intro u w hru huv; induction huv with
    | refl _ => intro _; exact .refl _
    | @step u₀ c w₀ nd hnd hc hrest ih =>
      intro hwVars
      cases nd with
      | const b => exact False.elim (hnc u₀ b hnd)
      | lit _ _ => simp [MVNNFNode.children] at hc
      | orNode kids =>
        exact .step hnd hc (ih (hru.trans (.step hnd hc (.refl c))) hwVars)
      | andNode kids =>
        exfalso
        rcases hsm.1.2.1 u₀ kids hnd with ⟨l, r, rfl⟩
        rcases h16.2.1 u₀ l r hru hnd with ⟨tL, tR, hsubLR, _, hdir⟩
        have hvalLR := hsubLR.isValid hT.1
        have hsubC : mvVarsAt D.nodes w₀ ⊆ mvVarsAt D.nodes c := mvReach_vars_subset hsm.1.1.2 hrest
        have hcReach : MVReach D.nodes D.root c := hru.trans (.step hnd hc (.refl c))
        have hcv : mvVarsAt D.nodes c = (mvDnodeOf T D c).vars := (h16.1 c hcReach).2
        simp only [MVNNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        have hsubEither : mvDnodeOf T D c = tL ∨ mvDnodeOf T D c = tR := by
          rcases hc with rfl | rfl <;> rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        rcases hsubEither with hcL | hcR
        · rcases tR.vars_nonempty with ⟨x, hxR⟩
          have hxT : x ∈ T.vars := (vtree_subtree_right hsubLR).vars_subset hxR
          have hxC : x ∈ mvVarsAt D.nodes c := hsubC (hwVars.symm ▸ hxT)
          rw [hcv, hcL] at hxC; exact Finset.disjoint_left.1 hvalLR.2.2 hxC hxR
        · rcases tL.vars_nonempty with ⟨x, hxL⟩
          have hxT : x ∈ T.vars := (vtree_subtree_left hsubLR).vars_subset hxL
          have hxC : x ∈ mvVarsAt D.nodes c := hsubC (hwVars.symm ▸ hxT)
          rw [hcv, hcR] at hxC; exact Finset.disjoint_left.1 hvalLR.2.2 hxL hxC
  exact hgen (.refl D.root) hr hvVars

/-! ## Section 2: Derivation-Tree Certificates, `Lemma 18`, & Minimal-Certificate Sets -/

/-- A derivation-tree certificate (`Section 4`) witnessing `mvEvalAt D.nodes τ u = true`. -/
inductive MVTreeCertAt {n : Nat} (D : MVNNF n) (τ : Fin n → Nat) : Nat → Type where
  | lit (u : Nat) (w : Fin n) (a : Nat) (hnd : D.nodes[u]? = some (.lit w a)) (hτ : τ w = a) :
      MVTreeCertAt D τ u
  | andNode (u l r : Nat) (hnd : D.nodes[u]? = some (.andNode [l, r]))
      (cl : MVTreeCertAt D τ l) (cr : MVTreeCertAt D τ r) : MVTreeCertAt D τ u
  | orNode (u c : Nat) (kids : List Nat) (hnd : D.nodes[u]? = some (.orNode kids))
      (hc : c ∈ kids) (cc : MVTreeCertAt D τ c) : MVTreeCertAt D τ u

/-- Rooted derivation-tree certificate of `D` witnessing `τ`. -/
abbrev MVTreeCert {n : Nat} (D : MVNNF n) (τ : Fin n → Nat) : Type := MVTreeCertAt D τ D.root

/-- Vertex occurrence predicate `S.mem v` inside a derivation-tree certificate. -/
def MVTreeCertAt.mem {n : Nat} {D : MVNNF n} {τ : Fin n → Nat} {u : Nat} :
    MVTreeCertAt D τ u → Nat → Prop
  | .lit u₀ _ _ _ _, v => v = u₀
  | .andNode u₀ _ _ _ cl cr, v => v = u₀ ∨ cl.mem v ∨ cr.mem v
  | .orNode u₀ _ _ _ _ cc, v => v = u₀ ∨ cc.mem v

/-- Soundness of derivation-tree certificates (`MVTreeCertAt → mvEvalAt = true`). -/
theorem MVTreeCertAt.sound {n : Nat} {D : MVNNF n} (hwf : MVWFPrefix D.nodes) {τ : Fin n → Nat}
    {u : Nat} (S : MVTreeCertAt D τ u) : mvEvalAt D.nodes τ u = true := by
  induction S with
  | lit u w a hnd hτ => rw [mvEvalAt_lit _ _ hnd]; simp [hτ]
  | andNode u l r hnd _ _ ihl ihr =>
    have hlt := hwf u _ hnd
    exact (mvEvalAt_and2 hnd (hlt l (List.mem_cons_self ..))
      (hlt r (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2 ⟨ihl, ihr⟩
  | orNode u c kids hnd hc _ ihc =>
    rw [mvEvalAt_orNode hnd (hwf u _ hnd), List.any_eq_true]; exact ⟨c, hc, ihc⟩

/-- Completeness (surjection): every satisfying assignment has a derivation-tree certificate. -/
theorem mvTreeCertAt_complete {n : Nat} {D : MVNNF n} (hwf : MVWellFormed D) (hbin : MVBinaryAnd D)
    (hnc : MVNoConst D) {τ : Fin n → Nat} {u : Nat} (he : mvEvalAt D.nodes τ u = true) :
    Nonempty (MVTreeCertAt D τ u) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    cases hnd : D.nodes[u]? with
    | none => rw [mvEvalAt, hnd] at he; cases he
    | some nd =>
      have hlt := hwf.2 u nd hnd
      cases nd with
      | const b => exact False.elim (hnc u b hnd)
      | lit w a =>
        rw [mvEvalAt_lit _ _ hnd, decide_eq_true_eq] at he; exact ⟨.lit u w a hnd he⟩
      | andNode kids =>
        rcases hbin u kids hnd with ⟨l, r, rfl⟩
        have hl : l < u := hlt l (List.mem_cons_self ..)
        have hr : r < u := hlt r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rcases (mvEvalAt_and2 hnd hl hr).1 he with ⟨hel, her⟩
        rcases ih l hl hel with ⟨cl⟩; rcases ih r hr her with ⟨cr⟩
        exact ⟨.andNode u l r hnd cl cr⟩
      | orNode kids =>
        rw [mvEvalAt_orNode hnd hlt, List.any_eq_true] at he
        rcases he with ⟨c, hc, hec⟩; rcases ih c (hlt c hc) hec with ⟨cc⟩
        exact ⟨.orNode u c kids hnd hc cc⟩

/-- Every vertex occurring in `S : MVTreeCertAt D τ u` is reachable from `u`. -/
theorem MVTreeCertAt.reach_of_mem {n : Nat} {D : MVNNF n} {τ : Fin n → Nat} {u v : Nat}
    (S : MVTreeCertAt D τ u) (hv : S.mem v) : MVReach D.nodes u v := by
  induction S with
  | lit _ _ _ _ _ => cases hv; exact .refl _
  | andNode _ _ _ hnd _ _ ihl ihr =>
    rcases hv with rfl | hl | hr
    · exact .refl _
    · exact .step hnd (List.mem_cons_self ..) (ihl hl)
    · exact .step hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (ihr hr)
  | orNode _ _ _ hnd hc _ ihc =>
    rcases hv with rfl | hcm
    · exact .refl _
    · exact .step hnd hc (ihc hcm)

/-- Every vertex occurring in `S : MVTreeCertAt D τ u` has support contained in `mvVarsAt D.nodes u`. -/
theorem MVTreeCertAt.vars_subset_of_mem {n : Nat} {D : MVNNF n} (hwf : MVWFPrefix D.nodes)
    {τ : Fin n → Nat} {u v : Nat} (S : MVTreeCertAt D τ u) (hv : S.mem v) :
    mvVarsAt D.nodes v ⊆ mvVarsAt D.nodes u :=
  mvReach_vars_subset hwf (S.reach_of_mem hv)

/-- Top non-`∨` gate of a derivation-tree certificate `S : MVTreeCertAt D τ u`, connected from `u`
by an `MVOrChain`. -/
def MVTreeCertAt.topGate {n : Nat} {D : MVNNF n} {τ : Fin n → Nat} {u : Nat} :
    MVTreeCertAt D τ u → Nat
  | .lit u₀ _ _ _ _ => u₀
  | .andNode u₀ _ _ _ _ _ => u₀
  | .orNode _ _ _ _ _ cc => cc.topGate

/-- Specification of `topGate`: it occurs in `S`, is reached from `u` by an `MVOrChain`, and is
either a literal matching `τ` or an `∧`-gate. -/
theorem MVTreeCertAt.topGate_spec {n : Nat} {D : MVNNF n} {τ : Fin n → Nat} {u : Nat}
    (S : MVTreeCertAt D τ u) :
    S.mem S.topGate ∧ MVOrChain D.nodes u S.topGate ∧
    ((∃ w a, D.nodes[S.topGate]? = some (.lit w a) ∧ τ w = a) ∨
     (∃ l r, D.nodes[S.topGate]? = some (.andNode [l, r]))) := by
  induction S with
  | lit u₀ w a hnd hτ => exact ⟨rfl, .refl u₀, Or.inl ⟨w, a, hnd, hτ⟩⟩
  | andNode u₀ l r hnd _ _ _ _ => exact ⟨Or.inl rfl, .refl u₀, Or.inr ⟨l, r, hnd⟩⟩
  | orNode u₀ c kids hnd hc _ ih =>
    rcases ih with ⟨hm, hch, hty⟩; exact ⟨Or.inr hm, .step hnd hc hch, hty⟩

/-- **Lemma 18 (`Kučera 2023`, generalized to arbitrary sub-certificates):** For any reachable
certificate `S : MVTreeCertAt D τ u`, every internal subtree `t` of `mvDnodeOf T D u` has a unique
`∧`-gate `v` in `S` with `mvDnodeOf T D v = t` (and every leaf `.leaf w` has a literal `(w, τ w)`
in `S`). -/
theorem lemma18_cert_unique_gate_at {n : Nat} {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) {τ : Fin n → Nat} {u : Nat}
    (S : MVTreeCertAt D τ u) (hru : MVReach D.nodes D.root u) :
    (∀ tL tR : Vtree n, (Vtree.node tL tR).Subtree (mvDnodeOf T D u) →
      ∃! v : Nat, S.mem v ∧ (∃ l r, D.nodes[v]? = some (.andNode [l, r])) ∧
        mvDnodeOf T D v = .node tL tR) ∧
    (∀ w : Fin n, (Vtree.leaf w).Subtree (mvDnodeOf T D u) →
      ∃ v : Nat, S.mem v ∧ D.nodes[v]? = some (.lit w (τ w))) := by
  have h16 := lemma16_dnode_vars_eq hT hsm hnc hneo hroot
  have hwf := hsm.1.1.2
  induction S with
  | lit u₀ w a hnd hτ =>
    have hdu : mvDnodeOf T D u₀ = .leaf w := h16.2.2.2 u₀ w a hnd
    refine ⟨fun tL tR hsub => ?_, fun w' hsub => ?_⟩
    · rw [hdu] at hsub; simp [Vtree.Subtree] at hsub
    · rw [hdu] at hsub; simp [Vtree.Subtree] at hsub; cases hsub; exact ⟨u₀, rfl, hτ ▸ hnd⟩
  | orNode u₀ c kids hnd hc cc ih =>
    have hdu : mvDnodeOf T D c = mvDnodeOf T D u₀ := h16.2.2.1 u₀ kids hnd c hc
    rcases ih (hru.trans (.step hnd hc (.refl c))) with ⟨ihA, ihL⟩
    refine ⟨fun tL tR hsub => ?_, fun w hsub => ?_⟩
    · rcases ihA tL tR (hdu.symm ▸ hsub) with ⟨v, ⟨hvm, hand, hdv⟩, huniq⟩
      refine ⟨v, ⟨Or.inr hvm, hand, hdv⟩, fun v' ⟨hv'm, hand', hdv'⟩ => ?_⟩
      rcases hv'm with rfl | hcm
      · rcases hand' with ⟨_, _, h1⟩; rw [hnd] at h1; cases h1
      · exact huniq v' ⟨hcm, hand', hdv'⟩
    · rcases ihL w (hdu.symm ▸ hsub) with ⟨v, hvm, hlit⟩; exact ⟨v, Or.inr hvm, hlit⟩
  | andNode u₀ l r hnd cl cr ihl ihr =>
    rcases h16.2.1 u₀ l r hru hnd with ⟨uL, uR, hsubLR, hdu, hdir⟩
    have hvalLR := hsubLR.isValid hT.1
    have hrl := hru.trans (.step hnd (List.mem_cons_self ..) (.refl l))
    have hrr := hru.trans (.step hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (.refl r))
    rcases ihl hrl with ⟨ihlA, ihlL⟩; rcases ihr hrr with ⟨ihrA, ihrL⟩
    have hnotIn : ∀ {v : Nat} {a : Vtree n} {c : Nat} (Sc : MVTreeCertAt D τ c),
        MVReach D.nodes D.root c → Sc.mem v → Disjoint a.vars (mvDnodeOf T D c).vars →
        mvDnodeOf T D v ≠ a := by
      intro v a c Sc hrc hvm hdisj hdv
      have hvR := hrc.trans (Sc.reach_of_mem hvm)
      have hvSub : a.vars ⊆ (mvDnodeOf T D c).vars := by
        rw [← hdv, ← (h16.1 v hvR).2, ← (h16.1 c hrc).2]; exact Sc.vars_subset_of_mem hwf hvm
      rcases a.vars_nonempty with ⟨x, hx⟩
      exact Finset.disjoint_left.1 hdisj hx (hvSub hx)
    refine ⟨fun tL tR hsub => ?_, fun w hsub => ?_⟩
    · rw [hdu] at hsub
      rcases hsub with heq | hsubL | hsubR
      · refine ⟨u₀, ⟨Or.inl rfl, ⟨l, r, hnd⟩, hdu.trans heq.symm⟩, fun v' ⟨hv'm, _, hdv'⟩ => ?_⟩
        rcases hv'm with rfl | hlm | hrm
        · rfl
        · exfalso
          have hsubV := cl.vars_subset_of_mem hwf hlm
          have hvR := hrl.trans (cl.reach_of_mem hlm)
          rw [(h16.1 v' hvR).2, hdv', heq, (h16.1 l hrl).2] at hsubV
          rcases hdir with ⟨hlE, _⟩ | ⟨hlE, _⟩
          · rw [hlE] at hsubV; rcases uR.vars_nonempty with ⟨x, hx⟩
            exact Finset.disjoint_left.1 hvalLR.2.2 (hsubV (by simp [Vtree.vars, hx])) hx
          · rw [hlE] at hsubV; rcases uL.vars_nonempty with ⟨x, hx⟩
            exact Finset.disjoint_left.1 hvalLR.2.2 hx (hsubV (by simp [Vtree.vars, hx]))
        · exfalso
          have hsubV := cr.vars_subset_of_mem hwf hrm
          have hvR := hrr.trans (cr.reach_of_mem hrm)
          rw [(h16.1 v' hvR).2, hdv', heq, (h16.1 r hrr).2] at hsubV
          rcases hdir with ⟨_, hrE⟩ | ⟨_, hrE⟩
          · rw [hrE] at hsubV; rcases uL.vars_nonempty with ⟨x, hx⟩
            exact Finset.disjoint_left.1 hvalLR.2.2 hx (hsubV (by simp [Vtree.vars, hx]))
          · rw [hrE] at hsubV; rcases uR.vars_nonempty with ⟨x, hx⟩
            exact Finset.disjoint_left.1 hvalLR.2.2 (hsubV (by simp [Vtree.vars, hx])) hx
      · have hneSelf : (Vtree.node tL tR) ≠ .node uL uR := fun h => by
          have h1 := vtreeSize_le_of_subtree hsubL; rw [h] at h1; simp only [vtreeSize] at h1; omega
        have hdisjR : Disjoint (Vtree.node tL tR).vars uR.vars := hvalLR.2.2.mono_left hsubL.vars_subset
        rcases hdir with ⟨hlE, hrE⟩ | ⟨hlE, hrE⟩
        · rcases ihlA tL tR (hlE.symm ▸ hsubL) with ⟨v, ⟨hvm, hand, hdv⟩, huniq⟩
          refine ⟨v, ⟨Or.inr (Or.inl hvm), hand, hdv⟩, fun v' ⟨hv'm, hand', hdv'⟩ => ?_⟩
          rcases hv'm with rfl | hlm | hrm
          · exact False.elim (hneSelf (hdv'.symm.trans hdu))
          · exact huniq v' ⟨hlm, hand', hdv'⟩
          · exact False.elim (hnotIn cr hrr hrm (hrE.symm ▸ hdisjR) hdv')
        · rcases ihrA tL tR (hrE.symm ▸ hsubL) with ⟨v, ⟨hvm, hand, hdv⟩, huniq⟩
          refine ⟨v, ⟨Or.inr (Or.inr hvm), hand, hdv⟩, fun v' ⟨hv'm, hand', hdv'⟩ => ?_⟩
          rcases hv'm with rfl | hlm | hrm
          · exact False.elim (hneSelf (hdv'.symm.trans hdu))
          · exact False.elim (hnotIn cl hrl hlm (hlE.symm ▸ hdisjR) hdv')
          · exact huniq v' ⟨hrm, hand', hdv'⟩
      · have hneSelf : (Vtree.node tL tR) ≠ .node uL uR := fun h => by
          have h1 := vtreeSize_le_of_subtree hsubR; rw [h] at h1; simp only [vtreeSize] at h1; omega
        have hdisjL : Disjoint (Vtree.node tL tR).vars uL.vars :=
          hvalLR.2.2.symm.mono_left hsubR.vars_subset
        rcases hdir with ⟨hlE, hrE⟩ | ⟨hlE, hrE⟩
        · rcases ihrA tL tR (hrE.symm ▸ hsubR) with ⟨v, ⟨hvm, hand, hdv⟩, huniq⟩
          refine ⟨v, ⟨Or.inr (Or.inr hvm), hand, hdv⟩, fun v' ⟨hv'm, hand', hdv'⟩ => ?_⟩
          rcases hv'm with rfl | hlm | hrm
          · exact False.elim (hneSelf (hdv'.symm.trans hdu))
          · exact False.elim (hnotIn cl hrl hlm (hlE.symm ▸ hdisjL) hdv')
          · exact huniq v' ⟨hrm, hand', hdv'⟩
        · rcases ihlA tL tR (hlE.symm ▸ hsubR) with ⟨v, ⟨hvm, hand, hdv⟩, huniq⟩
          refine ⟨v, ⟨Or.inr (Or.inl hvm), hand, hdv⟩, fun v' ⟨hv'm, hand', hdv'⟩ => ?_⟩
          rcases hv'm with rfl | hlm | hrm
          · exact False.elim (hneSelf (hdv'.symm.trans hdu))
          · exact huniq v' ⟨hlm, hand', hdv'⟩
          · exact False.elim (hnotIn cr hrr hrm (hrE.symm ▸ hdisjL) hdv')
    · rw [hdu] at hsub
      rcases hsub with heq | hsubL | hsubR
      · cases heq
      · rcases hdir with ⟨hlE, hrE⟩ | ⟨hlE, hrE⟩
        · rcases ihlL w (hlE.symm ▸ hsubL) with ⟨v, hvm, hlit⟩; exact ⟨v, Or.inr (Or.inl hvm), hlit⟩
        · rcases ihrL w (hrE.symm ▸ hsubL) with ⟨v, hvm, hlit⟩; exact ⟨v, Or.inr (Or.inr hvm), hlit⟩
      · rcases hdir with ⟨hlE, hrE⟩ | ⟨hlE, hrE⟩
        · rcases ihrL w (hrE.symm ▸ hsubR) with ⟨v, hvm, hlit⟩; exact ⟨v, Or.inr (Or.inr hvm), hlit⟩
        · rcases ihlL w (hlE.symm ▸ hsubR) with ⟨v, hvm, hlit⟩; exact ⟨v, Or.inr (Or.inl hvm), hlit⟩

/-- **Lemma 18 (`Kučera 2023`, root statement):** Every derivation-tree certificate `S` of `D`
contains a unique `∧`-gate in `Λ(t)` for every internal node `t` of `T`. -/
theorem lemma18_cert_unique_and_gate {n : Nat} {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) {τ : Fin n → Nat} (S : MVTreeCert D τ)
    {tL tR : Vtree n} (hsub : (Vtree.node tL tR).Subtree T) :
    ∃! v : Nat, S.mem v ∧ (∃ l r, D.nodes[v]? = some (.andNode [l, r])) ∧
      mvDnodeOf T D v = .node tL tR := by
  have hrootD : mvDnodeOf T D D.root = T := by
    unfold mvDnodeOf; rw [show mvVarsAt D.nodes D.root = T.vars by rw [hT.2]; exact hroot]
    exact lowestCover_of_subtree_vars hT.1 (Vtree.Subtree.refl T)
  exact (lemma18_cert_unique_gate_at hT hsm hnc hneo hroot S (.refl D.root)).1 tL tR (hrootD.symm ▸ hsub)

/-- Downward reachability strictly inside a vertex subset `C : Finset Nat`. -/
inductive MVReachIn {n : Nat} (C : Finset Nat) (nodes : List (MVNNFNode n)) : Nat → Nat → Prop where
  | refl {u : Nat} (hu : u ∈ C) : MVReachIn C nodes u u
  | step {u c w : Nat} {nd : MVNNFNode n} (hu : u ∈ C) (hnd : nodes[u]? = some nd)
      (hc : c ∈ nd.children) (hrest : MVReachIn C nodes c w) : MVReachIn C nodes u w

/-- A minimal satisfying certificate vertex-set (`MVIsMinimalCert D τ C`, extending
`BF21.IsCertificate1` with reachability inside `C`). -/
def MVIsMinimalCert {n : Nat} (D : MVNNF n) (τ : Fin n → Nat) (C : Finset Nat) : Prop :=
  D.root ∈ C ∧
  (∀ i ∈ C, i < D.nodes.length ∧
    match D.nodes[i]? with
    | some (.lit w a) => τ w = a
    | some (.andNode [l, r]) => l ∈ C ∧ r ∈ C
    | some (.orNode kids) => ∃! c, c ∈ kids ∧ c ∈ C
    | _ => False) ∧
  (∀ i ∈ C, MVReachIn C D.nodes D.root i)

/-- No disjunction in `D` has another disjunction as a direct child. -/
def MVNoNestedOr {n : Nat} (D : MVNNF n) : Prop :=
  ∀ (i : Nat) (kids : List Nat), D.nodes[i]? = some (.orNode kids) →
    ∀ c ∈ kids, ¬∃ ks : List Nat, D.nodes[c]? = some (.orNode ks)

/-- Distinct literal vertices in `D` carry distinct `(var, val)` pairs. -/
def MVUniqueLitPerVal {n : Nat} (D : MVNNF n) : Prop :=
  ∀ i j : Nat, ∀ w : Fin n, ∀ a : Nat,
    D.nodes[i]? = some (.lit w a) → D.nodes[j]? = some (.lit w a) → i = j

/-- Every `MVIsMinimalCert D τ C` induces a derivation-tree certificate `MVTreeCert D τ` whose
occurring vertices lie in `C` (and hence certifies `mvEval D τ = true`). -/
theorem mvIsMinimalCert_to_treeCert {n : Nat} {D : MVNNF n} (hwf : MVWFPrefix D.nodes)
    {τ : Fin n → Nat} {C : Finset Nat} (hC : MVIsMinimalCert D τ C) :
    Nonempty { S : MVTreeCert D τ // ∀ v, S.mem v → v ∈ C } := by
  have hsub : ∀ u, u ∈ C → Nonempty { S : MVTreeCertAt D τ u // ∀ v, S.mem v → v ∈ C } := by
    intro u; induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu; rcases hC.2.1 u hu with ⟨_, hndC⟩
      cases hnd : D.nodes[u]? with
      | none => rw [hnd] at hndC; cases hndC
      | some nd =>
        rw [hnd] at hndC; have hlt := hwf u nd hnd
        cases nd with
        | const _ => cases hndC
        | lit w a => exact ⟨⟨.lit u w a hnd hndC, fun v hv => hv ▸ hu⟩⟩
        | andNode ks =>
          rcases ks with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> simp at hndC
          rcases hndC with ⟨hlC, hrC⟩
          rcases ih l (hlt l (List.mem_cons_self ..)) hlC with ⟨⟨cl, hcl⟩⟩
          rcases ih r (hlt r (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hrC with ⟨⟨cr, hcr⟩⟩
          exact ⟨⟨.andNode u l r hnd cl cr, fun v hv => by
            rcases hv with rfl | h1 | h2; exact hu; exact hcl v h1; exact hcr v h2⟩⟩
        | orNode kids =>
          rcases hndC with ⟨c, ⟨hc, hcC⟩, _⟩
          rcases ih c (hlt c hc) hcC with ⟨⟨cc, hcc⟩⟩
          exact ⟨⟨.orNode u c kids hnd hc cc, fun v hv => by
            rcases hv with rfl | h1; exact hu; exact hcc v h1⟩⟩
  exact hsub D.root hC.1

/-! ## Section 3: Preorder V-Tree Indexing & `(C1)`–`(C2)` BCT Construction (`Theorems 14 & 21`) -/

/-- Every `Vtree` has strictly positive node count `vtreeSize T > 0`. -/
theorem vtreeSize_pos {n : Nat} (T : Vtree n) : 0 < vtreeSize T := by
  cases T <;> simp [vtreeSize]

/-- A valid v-tree `T` has `vtreeSize T = 2 * T.vars.card - 1` nodes (`n` leaves + `n - 1` internal). -/
theorem vtreeSize_eq_two_mul_vars_sub_one {n : Nat} {T : Vtree n} (hT : T.IsValid) :
    vtreeSize T = 2 * T.vars.card - 1 := by
  induction T with
  | leaf w => simp [vtreeSize, Vtree.vars]
  | node l r ihl ihr =>
    have hl := ihl hT.1; have hr := ihr hT.2.1
    have hlc : 1 ≤ l.vars.card := Finset.card_pos.2 l.vars_nonempty
    have hrc : 1 ≤ r.vars.card := Finset.card_pos.2 r.vars_nonempty
    have hcard : (Vtree.node l r).vars.card = l.vars.card + r.vars.card :=
      Finset.card_union_of_disjoint hT.2.2
    simp only [vtreeSize, hcard]; omega

/-- Preorder indexing of all `vtreeSize T` subtrees of `T` (`0` = root `T`). -/
def vtreeSubtreeAt {n : Nat} : (T : Vtree n) → Fin (vtreeSize T) → Vtree n
  | .leaf w, _ => .leaf w
  | .node l r, ⟨k, hk⟩ =>
    if h0 : k = 0 then .node l r
    else if hL : k - 1 < vtreeSize l then vtreeSubtreeAt l ⟨k - 1, hL⟩
    else vtreeSubtreeAt r ⟨k - 1 - vtreeSize l, by simp [vtreeSize] at hk; omega⟩

/-- Preorder parent pointer on `Fin (vtreeSize T)` (`none` strictly at root `0`). -/
def vtreeParent {n : Nat} : (T : Vtree n) → Fin (vtreeSize T) → Option (Fin (vtreeSize T))
  | .leaf _, _ => none
  | .node l r, ⟨k, hk⟩ =>
    if h0 : k = 0 then none
    else if hL : k - 1 < vtreeSize l then
      match vtreeParent l ⟨k - 1, hL⟩ with
      | none => some ⟨0, vtreeSize_pos (.node l r)⟩
      | some p => some ⟨p.val + 1, by have := p.isLt; simp [vtreeSize]; omega⟩
    else
      match vtreeParent r ⟨k - 1 - vtreeSize l, by simp [vtreeSize] at hk; omega⟩ with
      | none => some ⟨0, vtreeSize_pos (.node l r)⟩
      | some p => some ⟨p.val + 1 + vtreeSize l, by have := p.isLt; simp [vtreeSize]; omega⟩

/-- Root `0` maps to `T` itself under `vtreeSubtreeAt`. -/
theorem vtreeSubtreeAt_zero {n : Nat} (T : Vtree n) :
    vtreeSubtreeAt T ⟨0, vtreeSize_pos T⟩ = T := by cases T <;> simp [vtreeSubtreeAt]

/-- Root `0` has no parent under `vtreeParent`. -/
theorem vtreeParent_zero {n : Nat} (T : Vtree n) :
    vtreeParent T ⟨0, vtreeSize_pos T⟩ = none := by cases T <;> simp [vtreeParent]

/-- Every non-root index in `Fin (vtreeSize T)` has a parent of strictly smaller index. -/
theorem vtreeParent_nonroot {n : Nat} (T : Vtree n) (k : Fin (vtreeSize T)) (hk : k.val ≠ 0) :
    ∃ p : Fin (vtreeSize T), vtreeParent T k = some p ∧ p.val < k.val := by
  induction T with
  | leaf _ => have := k.isLt; simp [vtreeSize] at this; omega
  | node l r ihl ihr =>
    rcases k with ⟨kv, hkv⟩; simp only at hk
    unfold vtreeParent; simp only [hk, ↓reduceDIte]
    by_cases hL : kv - 1 < vtreeSize l
    · simp only [hL, ↓reduceDIte]
      by_cases h1 : kv - 1 = 0
      · have h0 : (⟨kv - 1, hL⟩ : Fin (vtreeSize l)) = ⟨0, vtreeSize_pos l⟩ := Fin.ext h1
        rw [h0, vtreeParent_zero]; exact ⟨⟨0, vtreeSize_pos _⟩, rfl, by simp; omega⟩
      · rcases ihl ⟨kv - 1, hL⟩ h1 with ⟨p, hp, hlt⟩
        simp only at hlt
        rw [hp]; exact ⟨⟨p.val + 1, by have := p.isLt; simp [vtreeSize]; omega⟩, rfl, by simp; omega⟩
    · simp only [hL, ↓reduceDIte]
      have hR : kv - 1 - vtreeSize l < vtreeSize r := by simp [vtreeSize] at hkv; omega
      by_cases h1 : kv - 1 - vtreeSize l = 0
      · have h0 : (⟨kv - 1 - vtreeSize l, hR⟩ : Fin (vtreeSize r)) = ⟨0, vtreeSize_pos r⟩ := Fin.ext h1
        rw [h0, vtreeParent_zero]; exact ⟨⟨0, vtreeSize_pos _⟩, rfl, by simp; omega⟩
      · rcases ihr ⟨kv - 1 - vtreeSize l, hR⟩ h1 with ⟨p, hp, hlt⟩
        simp only at hlt
        rw [hp]
        exact ⟨⟨p.val + 1 + vtreeSize l, by have := p.isLt; simp [vtreeSize]; omega⟩, rfl, by simp; omega⟩

/-- Preorder `ConstraintTree (vtreeSize T)` on all nodes of v-tree `T`. -/
def vtreeConstraintTree {n : Nat} (T : Vtree n) : ConstraintTree (vtreeSize T) where
  pos := vtreeSize_pos T
  parent := vtreeParent T
  root_none := vtreeParent_zero T
  nonroot_parent := vtreeParent_nonroot T

/-- Every `vtreeSubtreeAt T k` is a subtree of `T`. -/
theorem vtreeSubtreeAt_subtree {n : Nat} (T : Vtree n) (k : Fin (vtreeSize T)) :
    (vtreeSubtreeAt T k).Subtree T := by
  induction T with
  | leaf _ => exact Vtree.Subtree.refl _
  | node l r ihl ihr =>
    rcases k with ⟨kv, hkv⟩; unfold vtreeSubtreeAt
    split
    · exact Vtree.Subtree.refl _
    · split
      · exact Or.inr (Or.inl (ihl _))
      · exact Or.inr (Or.inr (ihr _))

/-- On a valid v-tree `T`, `vtreeSubtreeAt T` is injective (`k₁ ≠ k₂ → distinct subtrees`). -/
theorem vtreeSubtreeAt_injective {n : Nat} {T : Vtree n} (hT : T.IsValid) :
    Function.Injective (vtreeSubtreeAt T) := by
  induction T with
  | leaf _ => intro a b _; exact Fin.ext (by have := a.isLt; have := b.isLt; simp [vtreeSize] at *; omega)
  | node l r ihl ihr =>
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have hneqSubL : ∀ u : Vtree n, u.Subtree l → u ≠ .node l r := fun u hu h => by
      have h1 := vtreeSize_le_of_subtree hu; rw [h] at h1; simp only [vtreeSize] at h1; omega
    have hneqSubR : ∀ u : Vtree n, u.Subtree r → u ≠ .node l r := fun u hu h => by
      have h1 := vtreeSize_le_of_subtree hu; rw [h] at h1; simp only [vtreeSize] at h1; omega
    have hdisjLR : ∀ u v : Vtree n, u.Subtree l → v.Subtree r → u ≠ v := fun u v hu hv h => by
      subst h; rcases u.vars_nonempty with ⟨w, hw⟩
      exact Finset.disjoint_left.1 hT.2.2 (hu.vars_subset hw) (hv.vars_subset hw)
    unfold vtreeSubtreeAt at heq
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · exact Fin.ext (by dsimp; omega)
    · simp only [ha0, hb0, ↓reduceDIte] at heq
      by_cases hbL : b - 1 < vtreeSize l
      · simp only [hbL, ↓reduceDIte] at heq; exact False.elim (hneqSubL _ (vtreeSubtreeAt_subtree l _) heq.symm)
      · simp only [hbL, ↓reduceDIte] at heq; exact False.elim (hneqSubR _ (vtreeSubtreeAt_subtree r _) heq.symm)
    · simp only [ha0, hb0, ↓reduceDIte] at heq
      by_cases haL : a - 1 < vtreeSize l
      · simp only [haL, ↓reduceDIte] at heq; exact False.elim (hneqSubL _ (vtreeSubtreeAt_subtree l _) heq)
      · simp only [haL, ↓reduceDIte] at heq; exact False.elim (hneqSubR _ (vtreeSubtreeAt_subtree r _) heq)
    · simp only [ha0, hb0, ↓reduceDIte] at heq
      by_cases haL : a - 1 < vtreeSize l <;> by_cases hbL : b - 1 < vtreeSize l
      · simp only [haL, hbL, ↓reduceDIte] at heq
        have := congrArg Fin.val (ihl hT.1 heq); exact Fin.ext (by dsimp at this ⊢; omega)
      · simp only [haL, hbL, ↓reduceDIte] at heq
        exact False.elim (hdisjLR _ _ (vtreeSubtreeAt_subtree l _) (vtreeSubtreeAt_subtree r _) heq)
      · simp only [haL, hbL, ↓reduceDIte] at heq
        exact False.elim (hdisjLR _ _ (vtreeSubtreeAt_subtree l _) (vtreeSubtreeAt_subtree r _) heq.symm)
      · simp only [haL, hbL, ↓reduceDIte] at heq
        have := congrArg Fin.val (ihr hT.2.1 heq); exact Fin.ext (by dsimp at this ⊢; omega)

private theorem vtreeSubtreeAt_left {n : Nat} (l r : Vtree n) (k : Fin (vtreeSize l)) :
    vtreeSubtreeAt (.node l r) ⟨k.val + 1, by have := k.isLt; simp [vtreeSize]; omega⟩ =
      vtreeSubtreeAt l k := by
  conv_lhs => unfold vtreeSubtreeAt
  simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, k.isLt, Fin.eta]

private theorem vtreeSubtreeAt_right {n : Nat} (l r : Vtree n) (k : Fin (vtreeSize r)) :
    vtreeSubtreeAt (.node l r) ⟨k.val + 1 + vtreeSize l, by have := k.isLt; simp [vtreeSize]; omega⟩ =
      vtreeSubtreeAt r k := by
  conv_lhs => unfold vtreeSubtreeAt
  have h1 : k.val + 1 + vtreeSize l ≠ 0 := by omega
  have h2 : ¬(k.val + 1 + vtreeSize l - 1 < vtreeSize l) := by omega
  simp only [h1, h2, ↓reduceDIte]
  have heq : (⟨k.val + 1 + vtreeSize l - 1 - vtreeSize l, by have := k.isLt; omega⟩ : Fin (vtreeSize r)) = k :=
    Fin.ext (by simp)
  rw [heq]

private theorem vtreeParent_left {n : Nat} (l r : Vtree n) (k : Fin (vtreeSize l)) :
    vtreeParent (.node l r) ⟨k.val + 1, by have := k.isLt; simp [vtreeSize]; omega⟩ =
      match vtreeParent l k with
      | none => some ⟨0, vtreeSize_pos (.node l r)⟩
      | some p => some ⟨p.val + 1, by have := p.isLt; simp [vtreeSize]; omega⟩ := by
  conv_lhs => unfold vtreeParent
  simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, k.isLt, Fin.eta]

private theorem vtreeParent_right {n : Nat} (l r : Vtree n) (k : Fin (vtreeSize r)) :
    vtreeParent (.node l r) ⟨k.val + 1 + vtreeSize l, by have := k.isLt; simp [vtreeSize]; omega⟩ =
      match vtreeParent r k with
      | none => some ⟨0, vtreeSize_pos (.node l r)⟩
      | some p => some ⟨p.val + 1 + vtreeSize l, by have := p.isLt; simp [vtreeSize]; omega⟩ := by
  conv_lhs => unfold vtreeParent
  have h1 : k.val + 1 + vtreeSize l ≠ 0 := by omega
  have h2 : ¬(k.val + 1 + vtreeSize l - 1 < vtreeSize l) := by omega
  simp only [h1, h2, ↓reduceDIte]
  have heq : (⟨k.val + 1 + vtreeSize l - 1 - vtreeSize l, by have := k.isLt; omega⟩ : Fin (vtreeSize r)) = k :=
    Fin.ext (by simp)
  rw [heq]

/-- Every subtree of `T` occurs as `vtreeSubtreeAt T k` for some index `k`. -/
theorem vtreeSubtreeAt_surjective {n : Nat} {T u : Vtree n} (hu : u.Subtree T) :
    ∃ k : Fin (vtreeSize T), vtreeSubtreeAt T k = u := by
  induction T with
  | leaf w => simp [Vtree.Subtree] at hu; exact ⟨⟨0, by simp [vtreeSize]⟩, by simp [vtreeSubtreeAt, hu]⟩
  | node l r ihl ihr =>
    rcases hu with rfl | hl | hr
    · exact ⟨⟨0, vtreeSize_pos _⟩, vtreeSubtreeAt_zero _⟩
    · rcases ihl hl with ⟨k, rfl⟩
      exact ⟨⟨k.val + 1, by have := k.isLt; simp [vtreeSize]; omega⟩, vtreeSubtreeAt_left l r k⟩
    · rcases ihr hr with ⟨k, rfl⟩
      exact ⟨⟨k.val + 1 + vtreeSize l, by have := k.isLt; simp [vtreeSize]; omega⟩,
        vtreeSubtreeAt_right l r k⟩

/-- Parent-child correspondence for `vtreeParent` and `vtreeSubtreeAt`. -/
theorem vtreeParent_spec {n : Nat} (T : Vtree n) :
    (∀ c p : Fin (vtreeSize T), vtreeParent T c = some p →
      ∃ tL tR : Vtree n, vtreeSubtreeAt T p = .node tL tR ∧
        (vtreeSubtreeAt T c = tL ∨ vtreeSubtreeAt T c = tR)) ∧
    (∀ p : Fin (vtreeSize T), ∀ tL tR : Vtree n, vtreeSubtreeAt T p = .node tL tR →
      ∃ cL cR : Fin (vtreeSize T),
        vtreeParent T cL = some p ∧ vtreeSubtreeAt T cL = tL ∧
        vtreeParent T cR = some p ∧ vtreeSubtreeAt T cR = tR) := by
  induction T with
  | leaf w =>
    exact ⟨fun _ _ hp => by simp [vtreeParent] at hp,
      fun _ _ _ h => by simp [vtreeSubtreeAt] at h⟩
  | node l r ihl ihr =>
    constructor
    · intro ⟨c, hc⟩ p hp; unfold vtreeParent at hp
      by_cases hc0 : c = 0
      · simp [hc0] at hp
      · simp only [hc0, ↓reduceDIte] at hp
        by_cases hcL : c - 1 < vtreeSize l
        · simp only [hcL, ↓reduceDIte] at hp
          cases hpl : vtreeParent l ⟨c - 1, hcL⟩ with
          | none =>
            rw [hpl] at hp; simp only [Option.some.injEq] at hp; subst hp
            have h0 : c - 1 = 0 := by
              by_contra hne; rcases vtreeParent_nonroot l ⟨c - 1, hcL⟩ hne with ⟨_, hp', _⟩
              rw [hpl] at hp'; cases hp'
            refine ⟨l, r, vtreeSubtreeAt_zero _, Or.inl ?_⟩
            unfold vtreeSubtreeAt; simp only [hc0, hcL, ↓reduceDIte]
            have : (⟨c - 1, hcL⟩ : Fin (vtreeSize l)) = ⟨0, vtreeSize_pos l⟩ := Fin.ext h0
            rw [this, vtreeSubtreeAt_zero]
          | some p' =>
            rw [hpl] at hp; simp only [Option.some.injEq] at hp; subst hp
            rcases ihl.1 ⟨c - 1, hcL⟩ p' hpl with ⟨tL, tR, hpEq, hcEq⟩
            refine ⟨tL, tR, (vtreeSubtreeAt_left l r p').trans hpEq, ?_⟩
            unfold vtreeSubtreeAt; simp only [hc0, hcL, ↓reduceDIte]; exact hcEq
        · simp only [hcL, ↓reduceDIte] at hp
          have hcR : c - 1 - vtreeSize l < vtreeSize r := by simp [vtreeSize] at hc; omega
          cases hpr : vtreeParent r ⟨c - 1 - vtreeSize l, hcR⟩ with
          | none =>
            rw [hpr] at hp; simp only [Option.some.injEq] at hp; subst hp
            have h0 : c - 1 - vtreeSize l = 0 := by
              by_contra hne; rcases vtreeParent_nonroot r ⟨c - 1 - vtreeSize l, hcR⟩ hne with ⟨_, hp', _⟩
              rw [hpr] at hp'; cases hp'
            refine ⟨l, r, vtreeSubtreeAt_zero _, Or.inr ?_⟩
            unfold vtreeSubtreeAt; simp only [hc0, hcL, ↓reduceDIte]
            have : (⟨c - 1 - vtreeSize l, hcR⟩ : Fin (vtreeSize r)) = ⟨0, vtreeSize_pos r⟩ := Fin.ext h0
            rw [this, vtreeSubtreeAt_zero]
          | some p' =>
            rw [hpr] at hp; simp only [Option.some.injEq] at hp; subst hp
            rcases ihr.1 ⟨c - 1 - vtreeSize l, hcR⟩ p' hpr with ⟨tL, tR, hpEq, hcEq⟩
            refine ⟨tL, tR, (vtreeSubtreeAt_right l r p').trans hpEq, ?_⟩
            unfold vtreeSubtreeAt; simp only [hc0, hcL, ↓reduceDIte]; exact hcEq
    · intro ⟨p, hp⟩ tL tR hsub; unfold vtreeSubtreeAt at hsub
      by_cases hp0 : p = 0
      · simp only [hp0, ↓reduceDIte, Vtree.node.injEq] at hsub; rcases hsub with ⟨rfl, rfl⟩
        have hposL := vtreeSize_pos l; have hposR := vtreeSize_pos r
        refine ⟨⟨1, by simp [vtreeSize]; omega⟩, ⟨1 + vtreeSize l, by simp [vtreeSize]; omega⟩,
          ?_, ?_, ?_, ?_⟩
        · have := vtreeParent_left l r ⟨0, hposL⟩; rw [vtreeParent_zero] at this
          simpa [hp0] using this
        · have := vtreeSubtreeAt_left l r ⟨0, hposL⟩; rw [vtreeSubtreeAt_zero] at this; exact this
        · have := vtreeParent_right l r ⟨0, hposR⟩; rw [vtreeParent_zero] at this
          simpa [hp0] using this
        · have := vtreeSubtreeAt_right l r ⟨0, hposR⟩; rw [vtreeSubtreeAt_zero] at this; exact this
      · simp only [hp0, ↓reduceDIte] at hsub
        by_cases hpL : p - 1 < vtreeSize l
        · simp only [hpL, ↓reduceDIte] at hsub
          rcases ihl.2 ⟨p - 1, hpL⟩ tL tR hsub with ⟨cL, cR, hpCL, hsCL, hpCR, hsCR⟩
          refine ⟨⟨cL.val + 1, by have := cL.isLt; simp [vtreeSize]; omega⟩,
            ⟨cR.val + 1, by have := cR.isLt; simp [vtreeSize]; omega⟩, ?_, ?_, ?_, ?_⟩
          · rw [vtreeParent_left, hpCL]; exact congrArg some (Fin.ext (by simp; omega))
          · rw [vtreeSubtreeAt_left, hsCL]
          · rw [vtreeParent_left, hpCR]; exact congrArg some (Fin.ext (by simp; omega))
          · rw [vtreeSubtreeAt_left, hsCR]
        · simp only [hpL, ↓reduceDIte] at hsub
          have hpR : p - 1 - vtreeSize l < vtreeSize r := by simp [vtreeSize] at hp; omega
          rcases ihr.2 ⟨p - 1 - vtreeSize l, hpR⟩ tL tR hsub with ⟨cL, cR, hpCL, hsCL, hpCR, hsCR⟩
          refine ⟨⟨cL.val + 1 + vtreeSize l, by have := cL.isLt; simp [vtreeSize]; omega⟩,
            ⟨cR.val + 1 + vtreeSize l, by have := cR.isLt; simp [vtreeSize]; omega⟩, ?_, ?_, ?_, ?_⟩
          · rw [vtreeParent_right, hpCL]; exact congrArg some (Fin.ext (by simp; omega))
          · rw [vtreeSubtreeAt_right, hsCL]
          · rw [vtreeParent_right, hpCR]; exact congrArg some (Fin.ext (by simp; omega))
          · rw [vtreeSubtreeAt_right, hsCR]

/-- Computable index of leaf `w : Fin n` inside `Fin (vtreeSize T)`. -/
def vtreeLeafPos {n : Nat} (T : Vtree n) (w : Fin n) : Fin (vtreeSize T) :=
  ((List.finRange (vtreeSize T)).find? fun k => vtreeSubtreeAt T k == .leaf w).getD
    ⟨0, vtreeSize_pos T⟩

/-- `vtreeLeafPos T w` locates the exact leaf `.leaf w` when `T.IsFull`. -/
theorem vtreeSubtreeAt_leafPos {n : Nat} {T : Vtree n} (hT : T.IsFull) (w : Fin n) :
    vtreeSubtreeAt T (vtreeLeafPos T w) = .leaf w := by
  have hsub : (Vtree.leaf w).Subtree T := vtree_leaf_subtree_of_mem hT.1 (hT.2 ▸ Finset.mem_univ w)
  rcases vtreeSubtreeAt_surjective hsub with ⟨k₀, hk₀⟩
  unfold vtreeLeafPos
  cases hf : (List.finRange (vtreeSize T)).find? (fun k => vtreeSubtreeAt T k == .leaf w) with
  | none =>
    have := List.find?_eq_none.1 hf k₀ (List.mem_finRange k₀); simp [hk₀] at this
  | some k => simpa using List.find?_some hf

/-- Injection embedding original variables `Fin n` into `Fin (vtreeSize T)` as v-tree leaves. -/
def vtreeLeafEmbed {n : Nat} (T : Vtree n) (hT : T.IsFull) : Fin n ↪ Fin (vtreeSize T) where
  toFun := vtreeLeafPos T
  inj' w₁ w₂ h := by
    have h1 := vtreeSubtreeAt_leafPos hT w₁; have h2 := vtreeSubtreeAt_leafPos hT w₂
    rw [h, h2] at h1; cases h1; rfl

/-- Boolean test checking whether vertex `v` is a binary `∧`-gate in `D`. -/
def isAndGateAt {n : Nat} (nodes : List (MVNNFNode n)) (v : Nat) : Bool :=
  match nodes[v]? with | some (.andNode [_, _]) => true | _ => false

/-- Reachable-guarded `(C1)`–`(C2)` BCT encoding `sdnnfToBCT T D` (`Section 4` + `[E1]` guard). -/
def sdnnfToBCT {n : Nat} (T : Vtree n) (D : MVNNF n) : BCT (vtreeSize T) where
  csp :=
    { dom := fun k =>
        match vtreeSubtreeAt T k with
        | .leaf w =>
          ((List.range D.nodes.length).filterMap fun v =>
            if mvReachBool D.nodes D.root v then
              match D.nodes[v]? with
              | some (.lit w' a) => if w' == w then some a else none
              | _ => none
            else none).toFinset
        | .node l r =>
          (Finset.range D.nodes.length).filter fun v =>
            mvReachBool D.nodes D.root v && isAndGateAt D.nodes v && (mvDnodeOf T D v == .node l r)
      adj := fun i j => (vtreeParent T i == some j) || (vtreeParent T j == some i)
      adj_symm := fun i j => Bool.or_comm _ _
      adj_loopless := fun i => by
        cases h : vtreeParent T i with
        | none => simp
        | some p =>
          have hne : p ≠ i := fun heq => by subst heq; have := (vtreeConstraintTree T).parent_lt h; omega
          simp [beq_false_of_ne hne]
      rel := fun i j a b =>
        let stepRel (p c : Fin (vtreeSize T)) (vp vc : Nat) : Bool :=
          match vtreeSubtreeAt T c with
          | .leaf w =>
            (List.range D.nodes.length).any fun u =>
              match D.nodes[u]? with
              | some (.lit w' a') => (w' == w) && (a' == vc) && mvOrPathBool D.nodes vp u
              | _ => false
          | .node _ _ => mvOrPathBool D.nodes vp vc
        if vtreeParent T j == some i then stepRel i j a b
        else if vtreeParent T i == some j then stepRel j i b a
        else false
      rel_symm := fun i j a b hadj => by
        simp only [Bool.or_eq_true, beq_iff_eq] at hadj
        rcases hadj with hij | hji
        · have hnot : vtreeParent T j ≠ some i := fun h => by
            have h1 := (vtreeConstraintTree T).parent_lt hij
            have h2 := (vtreeConstraintTree T).parent_lt h; omega
          simp [hij, hnot]
        · have hnot : vtreeParent T i ≠ some j := fun h => by
            have h1 := (vtreeConstraintTree T).parent_lt hji
            have h2 := (vtreeConstraintTree T).parent_lt h; omega
          simp [hji, hnot] }
  tree := vtreeConstraintTree T
  adj_eq_tree := fun i j => by simp [vtreeConstraintTree]

/-- Domain membership characterization for leaf nodes of `sdnnfToBCT T D`. -/
theorem sdnnfToBCT_mem_dom_leaf {n : Nat} {T : Vtree n} {D : MVNNF n} (hwf : MVWFPrefix D.nodes)
    {k : Fin (vtreeSize T)} {w : Fin n} (hk : vtreeSubtreeAt T k = .leaf w) (a : Nat) :
    a ∈ (sdnnfToBCT T D).csp.dom k ↔
      ∃ v : Nat, v < D.nodes.length ∧ MVReach D.nodes D.root v ∧ D.nodes[v]? = some (.lit w a) := by
  simp only [sdnnfToBCT, hk, List.mem_toFinset, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨v, hv, hfb⟩
    by_cases hr : mvReachBool D.nodes D.root v = true
    · simp only [hr, ↓reduceIte] at hfb
      cases hnd : D.nodes[v]? with
      | none => simp [hnd] at hfb
      | some nd =>
        cases nd with
        | lit w' a' =>
          rw [hnd] at hfb; by_cases hw : w' = w
          · subst hw; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
            exact ⟨v, hv, (mvReachBool_eq_true_iff hwf D.root v).1 hr, hnd⟩
          · simp [beq_false_of_ne hw] at hfb
        | const _ | andNode _ | orNode _ => simp [hnd] at hfb
    · simp [hr] at hfb
  · rintro ⟨v, hv, hr, hnd⟩
    refine ⟨v, hv, ?_⟩; simp [(mvReachBool_eq_true_iff hwf D.root v).2 hr, hnd]

/-- Domain membership characterization for internal nodes of `sdnnfToBCT T D` (`Λ(t)`). -/
theorem sdnnfToBCT_mem_dom_node {n : Nat} {T : Vtree n} {D : MVNNF n} (hwf : MVWFPrefix D.nodes)
    {k : Fin (vtreeSize T)} {tL tR : Vtree n} (hk : vtreeSubtreeAt T k = .node tL tR) (v : Nat) :
    v ∈ (sdnnfToBCT T D).csp.dom k ↔
      v < D.nodes.length ∧ MVReach D.nodes D.root v ∧
      (∃ l r, D.nodes[v]? = some (.andNode [l, r])) ∧ mvDnodeOf T D v = .node tL tR := by
  simp only [sdnnfToBCT, hk, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
    mvReachBool_eq_true_iff hwf, beq_iff_eq]
  have hgate : isAndGateAt D.nodes v = true ↔ ∃ l r, D.nodes[v]? = some (.andNode [l, r]) := by
    unfold isAndGateAt; cases D.nodes[v]? with
    | none => simp
    | some nd =>
      cases nd with
      | andNode ks => rcases ks with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> simp
      | const _ | lit _ _ | orNode _ => simp
  rw [hgate]; tauto

/-- Parent-child constraint relation characterization `(C1)`–`(C2)` for `sdnnfToBCT T D`. -/
theorem sdnnfToBCT_rel_parent_child {n : Nat} {T : Vtree n} {D : MVNNF n} (hwf : MVWFPrefix D.nodes)
    {p c : Fin (vtreeSize T)} (hpc : vtreeParent T c = some p) (vp vc : Nat) :
    ((sdnnfToBCT T D).csp.rel p c vp vc = true ↔
      match vtreeSubtreeAt T c with
      | .leaf w => ∃ u, u < D.nodes.length ∧ D.nodes[u]? = some (.lit w vc) ∧ MVOrPath D.nodes vp u
      | .node _ _ => MVOrPath D.nodes vp vc) := by
  simp only [sdnnfToBCT, hpc, beq_self_eq_true, ↓reduceIte]
  cases vtreeSubtreeAt T c with
  | leaf w =>
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨u, hu, hchk⟩; cases hnd : D.nodes[u]? with
      | none => simp [hnd] at hchk
      | some nd =>
        cases nd with
        | lit w' a' =>
          rw [hnd] at hchk; simp only [Bool.and_eq_true, beq_iff_eq, mvOrPathBool_eq_true_iff hwf] at hchk
          exact ⟨u, hu, hchk.1.1 ▸ hchk.1.2 ▸ hnd, hchk.2⟩
        | const _ | andNode _ | orNode _ => simp [hnd] at hchk
    · rintro ⟨u, hu, hnd, hpath⟩
      exact ⟨u, hu, by simp [hnd, (mvOrPathBool_eq_true_iff hwf vp u).2 hpath]⟩
  | node _ _ => exact mvOrPathBool_eq_true_iff hwf vp vc

/-- Exact polynomial size bound (`Theorem 21`): the sum of all `2n - 1` domain cardinalities in
`sdnnfToBCT T D` is at most `D.size`. -/
theorem sdnnfToBCT_sum_dom_le {n : Nat} {T : Vtree n} (hT : T.IsValid) {D : MVNNF n}
    (hwf : MVWFPrefix D.nodes) :
    ∑ k : Fin (vtreeSize T), ((sdnnfToBCT T D).csp.dom k).card ≤ D.size := by
  let nodeSet (k : Fin (vtreeSize T)) : Finset Nat :=
    match vtreeSubtreeAt T k with
    | .leaf w =>
      (Finset.range D.nodes.length).filter fun v =>
        mvReachBool D.nodes D.root v &&
          match D.nodes[v]? with | some (.lit w' _) => w' == w | _ => false
    | .node l r =>
      (Finset.range D.nodes.length).filter fun v =>
        mvReachBool D.nodes D.root v && isAndGateAt D.nodes v && (mvDnodeOf T D v == .node l r)
  have hcardLe : ∀ k, ((sdnnfToBCT T D).csp.dom k).card ≤ (nodeSet k).card := by
    intro k; cases hk : vtreeSubtreeAt T k with
    | node l r => simp only [sdnnfToBCT, nodeSet, hk]; exact Nat.le_refl _
    | leaf w =>
      let valOf (v : Nat) : Nat := match D.nodes[v]? with | some (.lit _ a) => a | _ => 0
      have hsub : (sdnnfToBCT T D).csp.dom k ⊆ (nodeSet k).image valOf := by
        intro a ha; rcases (sdnnfToBCT_mem_dom_leaf hwf hk a).1 ha with ⟨v, hv, hr, hnd⟩
        refine Finset.mem_image.2 ⟨v, ?_, by simp [valOf, hnd]⟩
        simp only [nodeSet, hk, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, hv, true_and,
          (mvReachBool_eq_true_iff hwf D.root v).2 hr, hnd, beq_self_eq_true]
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin (vtreeSize T))) : Set (Fin (vtreeSize T))) nodeSet := by
    intro k₁ _ k₂ _ hne; change Disjoint (nodeSet k₁) (nodeSet k₂)
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    have hsubNe : vtreeSubtreeAt T k₁ ≠ vtreeSubtreeAt T k₂ :=
      fun h => hne (vtreeSubtreeAt_injective hT h)
    cases h1 : vtreeSubtreeAt T k₁ with
    | leaf w₁ =>
      cases h2 : vtreeSubtreeAt T k₂ with
      | leaf w₂ =>
        simp only [nodeSet, h1, h2, Finset.mem_filter, Bool.and_eq_true] at hv₁ hv₂
        cases hnd : D.nodes[v]? with
        | none => simp [hnd] at hv₁
        | some nd =>
          cases nd with
          | lit w a =>
            rw [hnd] at hv₁ hv₂; simp only [beq_iff_eq] at hv₁ hv₂
            exact hsubNe (by rw [h1, h2, ← hv₁.2.2, ← hv₂.2.2])
          | const _ | andNode _ | orNode _ => simp [hnd] at hv₁
      | node l₂ r₂ =>
        simp only [nodeSet, h1, h2, Finset.mem_filter, Bool.and_eq_true] at hv₁ hv₂
        cases hnd : D.nodes[v]? with
        | none => simp [hnd] at hv₁
        | some nd =>
          cases nd with
          | lit _ _ => simp [isAndGateAt, hnd] at hv₂
          | const _ | andNode _ | orNode _ => simp [hnd] at hv₁
    | node l₁ r₁ =>
      cases h2 : vtreeSubtreeAt T k₂ with
      | leaf w₂ =>
        simp only [nodeSet, h1, h2, Finset.mem_filter, Bool.and_eq_true] at hv₁ hv₂
        cases hnd : D.nodes[v]? with
        | none => simp [hnd] at hv₂
        | some nd =>
          cases nd with
          | lit _ _ => simp [isAndGateAt, hnd] at hv₁
          | const _ | andNode _ | orNode _ => simp [hnd] at hv₂
      | node l₂ r₂ =>
        simp only [nodeSet, h1, h2, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq] at hv₁ hv₂
        exact hsubNe (by rw [h1, h2, ← hv₁.2.2, ← hv₂.2.2])
  have hunionSub : Finset.univ.biUnion nodeSet ⊆ Finset.range D.nodes.length := by
    intro v hv; rcases Finset.mem_biUnion.1 hv with ⟨k, _, hvk⟩
    cases hk : vtreeSubtreeAt T k <;> (simp only [nodeSet, hk, Finset.mem_filter] at hvk; exact hvk.1)
  calc ∑ k : Fin (vtreeSize T), ((sdnnfToBCT T D).csp.dom k).card
      ≤ ∑ k : Fin (vtreeSize T), (nodeSet k).card := finset_sum_le fun k _ => hcardLe k
    _ = (Finset.univ.biUnion nodeSet).card := (Finset.card_biUnion fun i hi j hj hij => hdisj hi hj hij).symm
    _ ≤ (Finset.range D.nodes.length).card := Finset.card_le_card hunionSub
    _ = D.size := by simp [MVNNF.size]

/-- **Lemma 19 (`Kučera 2023`, soundness of `sdnnfToBCT`):** Every solution `σ` of `sdnnfToBCT T D`
projects onto leaf variables `orig` to a model of `D`. -/
theorem lemma19_bct_to_sdnnf {n : Nat} {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) {σ : Fin (vtreeSize T) → Nat}
    (hsol : (sdnnfToBCT T D).csp.IsSolution σ) :
    mvEval D (fun w => σ (vtreeLeafEmbed T hT w)) = true := by
  have hwf := hsm.1.1.2
  have h16 := lemma16_dnode_vars_eq hT hsm hnc hneo hroot
  have h17 := lemma17_orPath_dnode hT hsm hnc hneo hroot
  set τ : Fin n → Nat := fun w => σ (vtreeLeafEmbed T hT w)
  have hsubEval : ∀ s (k : Fin (vtreeSize T)), vtreeSize (vtreeSubtreeAt T k) = s →
      match vtreeSubtreeAt T k with
      | .leaf w => ∃ u, u < D.nodes.length ∧ MVReach D.nodes D.root u ∧
          D.nodes[u]? = some (.lit w (σ k)) ∧ τ w = σ k
      | .node _ _ => mvEvalAt D.nodes τ (σ k) = true := by
    intro s; induction s using Nat.strong_induction_on with
    | h s ih =>
      intro k hkSz; cases hk : vtreeSubtreeAt T k with
      | leaf w =>
        rcases (sdnnfToBCT_mem_dom_leaf hwf hk (σ k)).1 (hsol.1 k) with ⟨u, hu, hr, hnd⟩
        have hkeq : vtreeLeafEmbed T hT w = k :=
          vtreeSubtreeAt_injective hT.1 ((vtreeSubtreeAt_leafPos hT w).trans hk.symm)
        exact ⟨u, hu, hr, hnd, by simp [τ, hkeq]⟩
      | node tL tR =>
        rcases (sdnnfToBCT_mem_dom_node hwf hk (σ k)).1 (hsol.1 k) with ⟨hvLt, hvReach, ⟨l, r, hndV⟩, hdv⟩
        rcases h16.2.1 (σ k) l r hvReach hndV with ⟨tL', tR', _, hdv', hdir⟩
        rw [hdv] at hdv'; cases hdv'
        rcases (vtreeParent_spec T).2 k tL tR hk with ⟨cL, cR, hpL, hsL, hpR, hsR⟩
        have hneLR : tL ≠ tR := fun heq => by
          have hval := ((vtreeSubtreeAt_subtree T k).isValid hT.1)
          rw [hk] at hval; rcases tL.vars_nonempty with ⟨w, hw⟩
          exact Finset.disjoint_left.1 hval.2.2 hw (heq ▸ hw)
        have hstepChild : ∀ (c : Fin (vtreeSize T)) (tc : Vtree n),
            vtreeParent T c = some k → vtreeSubtreeAt T c = tc → vtreeSize tc < s →
            ∃ u, MVOrPath D.nodes (σ k) u ∧ mvDnodeOf T D u = tc ∧ mvEvalAt D.nodes τ u = true := by
          intro c tc hpc hsc hltSz
          have hrel := (sdnnfToBCT_rel_parent_child hwf hpc (σ k) (σ c)).1
            (hsol.2 k c (by simp [sdnnfToBCT, hpc]))
          have hih := ih (vtreeSize tc) hltSz c (by rw [hsc])
          cases htc : tc with
          | leaf w =>
            rw [hsc, htc] at hrel hih
            rcases hrel with ⟨u, hu, hndU, hpathU⟩
            rcases hih with ⟨_, _, _, _, hτw⟩
            exact ⟨u, hpathU, h16.2.2.2 u w (σ c) hndU, by rw [mvEvalAt_lit _ _ hndU]; simp [hτw]⟩
          | node a b =>
            rw [hsc, htc] at hrel hih
            rcases (sdnnfToBCT_mem_dom_node hwf (hsc.trans htc) (σ c)).1 (hsol.1 c) with ⟨_, _, _, hdc⟩
            exact ⟨σ c, hrel, hdc, hih⟩
        have hltL : vtreeSize tL < s := by rw [← hkSz, hk]; simp only [vtreeSize]; omega
        have hltR : vtreeSize tR < s := by rw [← hkSz, hk]; simp only [vtreeSize]; omega
        rcases hstepChild cL tL hpL hsL hltL with ⟨uL, hpathL, hdL, hevL⟩
        rcases hstepChild cR tR hpR hsR hltR with ⟨uR, hpathR, hdR, hevR⟩
        have hchainMatch : ∀ {u : Nat} {tc : Vtree n}, MVOrPath D.nodes (σ k) u →
            mvDnodeOf T D u = tc → mvEvalAt D.nodes τ u = true →
            ((mvDnodeOf T D l = tc ∧ mvDnodeOf T D r ≠ tc) → mvEvalAt D.nodes τ l = true) ∧
            ((mvDnodeOf T D r = tc ∧ mvDnodeOf T D l ≠ tc) → mvEvalAt D.nodes τ r = true) := by
          intro u tc ⟨l', r', hnd', hch⟩ hdu hevU
          rw [hndV] at hnd'; cases hnd'
          exact ⟨fun ⟨_, hne⟩ => by
              rcases hch with h1 | h2
              · exact h1.eval_true hwf hevU
              · exact False.elim (hne ((h17.1 r u h2).trans hdu)),
            fun ⟨_, hne⟩ => by
              rcases hch with h1 | h2
              · exact False.elim (hne ((h17.1 l u h1).trans hdu))
              · exact h2.eval_true hwf hevU⟩
        have hltV := hwf (σ k) _ hndV
        have hEV : mvEvalAt D.nodes τ l = true ∧ mvEvalAt D.nodes τ r = true := by
          rcases hdir with ⟨hlE, hrE⟩ | ⟨hlE, hrE⟩
          · exact ⟨(hchainMatch hpathL hdL hevL).1 ⟨hlE, hrE.symm ▸ hneLR.symm⟩,
              (hchainMatch hpathR hdR hevR).2 ⟨hrE, hlE.symm ▸ hneLR⟩⟩
          · exact ⟨(hchainMatch hpathR hdR hevR).1 ⟨hlE, hrE.symm ▸ hneLR⟩,
              (hchainMatch hpathL hdL hevL).2 ⟨hrE, hlE.symm ▸ hneLR.symm⟩⟩
        exact (mvEvalAt_and2 hndV (hltV l (List.mem_cons_self ..))
          (hltV r (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2 hEV
  have h0 := hsubEval (vtreeSize T) ⟨0, vtreeSize_pos T⟩ (by rw [vtreeSubtreeAt_zero])
  cases h0k : vtreeSubtreeAt T ⟨0, vtreeSize_pos T⟩ with
  | leaf w =>
    rw [h0k] at h0; rcases h0 with ⟨u, _, hr, hndU, hτw⟩
    have hTeq : T = .leaf w := (vtreeSubtreeAt_zero T).symm.trans h0k
    have hdu : mvDnodeOf T D u = T := (h16.2.2.2 u w _ hndU).trans hTeq.symm
    have hch := mvOrChain_of_reach_dnode_root hT hsm hnc hneo hroot hr hdu
    exact hch.eval_true hwf (by rw [mvEvalAt_lit _ _ hndU]; simp [hτw])
  | node tL tR =>
    rw [h0k] at h0
    have hTeq : T = .node tL tR := (vtreeSubtreeAt_zero T).symm.trans h0k
    rcases (sdnnfToBCT_mem_dom_node hwf h0k (σ ⟨0, vtreeSize_pos T⟩)).1
        (hsol.1 ⟨0, vtreeSize_pos T⟩) with ⟨_, hr, _, hdv⟩
    have hch := mvOrChain_of_reach_dnode_root hT hsm hnc hneo hroot hr (hdv.trans hTeq.symm)
    exact hch.eval_true hwf h0

/-- **Lemma 20 (`Kučera 2023`, completeness of `sdnnfToBCT`):** Every derivation-tree certificate
`S : MVTreeCert D τ` determines a BCT solution `σ ∈ sol(sdnnfToBCT T D)` projecting to `τ`. -/
theorem lemma20_cert_to_bct {n : Nat} {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) {τ : Fin n → Nat} (S : MVTreeCert D τ) :
    ∃ σ : Fin (vtreeSize T) → Nat,
      (sdnnfToBCT T D).csp.IsSolution σ ∧
      (∀ w : Fin n, σ (vtreeLeafEmbed T hT w) = τ w) ∧
      (∀ k : Fin (vtreeSize T), ∀ tL tR : Vtree n, vtreeSubtreeAt T k = .node tL tR →
        S.mem (σ k) ∧ (∃ l r, D.nodes[σ k]? = some (.andNode [l, r])) ∧
        mvDnodeOf T D (σ k) = .node tL tR) := by
  classical
  have hwf := hsm.1.1.2
  have h16 := lemma16_dnode_vars_eq hT hsm hnc hneo hroot
  have h17 := lemma17_orPath_dnode hT hsm hnc hneo hroot
  have huniq : ∀ tL tR : Vtree n, (Vtree.node tL tR).Subtree T →
      ∃! v : Nat, S.mem v ∧ (∃ l r, D.nodes[v]? = some (.andNode [l, r])) ∧
        mvDnodeOf T D v = .node tL tR :=
    fun tL tR hsub => lemma18_cert_unique_and_gate hT hsm hnc hneo hroot S hsub
  let gateOf : Vtree n → Nat := fun u =>
    match u with
    | .leaf w => τ w
    | .node tL tR => if h : (Vtree.node tL tR).Subtree T then (huniq tL tR h).choose else 0
  let σ : Fin (vtreeSize T) → Nat := fun k => gateOf (vtreeSubtreeAt T k)
  have hσNodeEq : ∀ k tL tR (hk : vtreeSubtreeAt T k = .node tL tR),
      σ k = (huniq tL tR (hk ▸ vtreeSubtreeAt_subtree T k)).choose := by
    intro k tL tR hk
    have hsub : (Vtree.node tL tR).Subtree T := hk ▸ vtreeSubtreeAt_subtree T k
    simp [σ, gateOf, hk, hsub]
  have hσNode : ∀ k tL tR, vtreeSubtreeAt T k = .node tL tR →
      S.mem (σ k) ∧ (∃ l r, D.nodes[σ k]? = some (.andNode [l, r])) ∧
      mvDnodeOf T D (σ k) = .node tL tR := by
    intro k tL tR hk
    rw [hσNodeEq k tL tR hk]
    exact (huniq tL tR (hk ▸ vtreeSubtreeAt_subtree T k)).choose_spec.1
  have hσLeaf : ∀ k w, vtreeSubtreeAt T k = .leaf w → σ k = τ w := by
    intro k w hk; simp [σ, gateOf, hk]
  -- Helper: from any sub-certificate `S_u` at an `∧`-gate `v` in `S`, extract `MVOrPath` to the
  -- unique gate / literal for each child of `mvDnodeOf T D v`.
  have hsubOrPath : ∀ {u : Nat} (Su : MVTreeCertAt D τ u), MVReach D.nodes D.root u →
      ∀ {v : Nat}, Su.mem v → ∀ l r, D.nodes[v]? = some (.andNode [l, r]) →
      ∀ c, (c = l ∨ c = r) →
        ∃ w, Su.mem w ∧ MVOrPath D.nodes v w ∧ mvDnodeOf T D w = mvDnodeOf T D c ∧
          ((∃ x a, D.nodes[w]? = some (.lit x a) ∧ τ x = a) ∨
           (∃ l' r', D.nodes[w]? = some (.andNode [l', r']))) := by
    intro u Su; induction Su with
    | lit u₀ _ _ hnd _ => intro _ v hv l r h1; change v = u₀ at hv; subst hv; rw [hnd] at h1; cases h1
    | orNode u₀ c₀ kids hnd hc cc ih =>
      intro hru v hv l r h1 c hclr
      rcases hv with rfl | hcm
      · rw [hnd] at h1; cases h1
      · rcases ih (hru.trans (.step hnd hc (.refl c₀))) hcm l r h1 c hclr with ⟨w, hwm, hp, hdw, hty⟩
        exact ⟨w, Or.inr hwm, hp, hdw, hty⟩
    | andNode u₀ l₀ r₀ hnd cl cr ihl ihr =>
      intro hru v hv l r h1 c hclr
      rcases hv with rfl | hlm | hrm
      · rw [hnd] at h1
        have hlr : l₀ = l ∧ r₀ = r := by simpa using h1
        rcases hlr with ⟨rfl, rfl⟩
        rcases hclr with hcEq | hcEq
        · rcases cl.topGate_spec with ⟨hm, hch, hty⟩
          exact ⟨cl.topGate, Or.inr (Or.inl hm), ⟨l₀, r₀, hnd, Or.inl hch⟩,
            (h17.1 l₀ _ hch).symm.trans (hcEq ▸ rfl), hty⟩
        · rcases cr.topGate_spec with ⟨hm, hch, hty⟩
          exact ⟨cr.topGate, Or.inr (Or.inr hm), ⟨l₀, r₀, hnd, Or.inr hch⟩,
            (h17.1 r₀ _ hch).symm.trans (hcEq ▸ rfl), hty⟩
      · rcases ihl (hru.trans (.step hnd (List.mem_cons_self ..) (.refl l₀))) hlm l r h1 c hclr with
          ⟨w, hwm, hp, hdw, hty⟩
        exact ⟨w, Or.inr (Or.inl hwm), hp, hdw, hty⟩
      · rcases ihr (hru.trans (.step hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (.refl r₀)))
          hrm l r h1 c hclr with ⟨w, hwm, hp, hdw, hty⟩
        exact ⟨w, Or.inr (Or.inr hwm), hp, hdw, hty⟩
  have hdom : ∀ k, σ k ∈ (sdnnfToBCT T D).csp.dom k := by
    intro k; cases hk : vtreeSubtreeAt T k with
    | leaf w =>
      rw [sdnnfToBCT_mem_dom_leaf hwf hk, hσLeaf k w hk]
      have hsub := hk ▸ vtreeSubtreeAt_subtree T k
      have hrootD : mvDnodeOf T D D.root = T := by
        unfold mvDnodeOf; rw [show mvVarsAt D.nodes D.root = T.vars by rw [hT.2]; exact hroot]
        exact lowestCover_of_subtree_vars hT.1 (Vtree.Subtree.refl T)
      rcases (lemma18_cert_unique_gate_at hT hsm hnc hneo hroot S (.refl D.root)).2 w (hrootD.symm ▸ hsub) with
        ⟨v, hvm, hlit⟩
      have hvr := S.reach_of_mem hvm
      exact ⟨v, mvReach_lt_length hwf hvr hsm.1.1.1, hvr, hlit⟩
    | node tL tR =>
      rw [sdnnfToBCT_mem_dom_node hwf hk]
      rcases hσNode k tL tR hk with ⟨hvm, hand, hdv⟩
      have hvr := S.reach_of_mem hvm
      exact ⟨mvReach_lt_length hwf hvr hsm.1.1.1, hvr, hand, hdv⟩
  have hrelEdge : ∀ p c : Fin (vtreeSize T), vtreeParent T c = some p →
      (sdnnfToBCT T D).csp.rel p c (σ p) (σ c) = true := by
    intro p c hpc
    rcases (vtreeParent_spec T).1 c p hpc with ⟨tL, tR, hpSub, hcSub⟩
    rcases hσNode p tL tR hpSub with ⟨hvmP, ⟨l, r, hndP⟩, hdvP⟩
    have hrP := S.reach_of_mem hvmP
    rcases h16.2.1 (σ p) l r hrP hndP with ⟨tL', tR', _, hdvP', hdir⟩
    rw [hdvP] at hdvP'; cases hdvP'
    have hexChild : ∃ ch, (ch = l ∨ ch = r) ∧ mvDnodeOf T D ch = vtreeSubtreeAt T c := by
      rcases hcSub with hcL | hcR <;> rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨l, Or.inl rfl, h1.trans hcL.symm⟩
      · exact ⟨r, Or.inr rfl, h2.trans hcL.symm⟩
      · exact ⟨r, Or.inr rfl, h2.trans hcR.symm⟩
      · exact ⟨l, Or.inl rfl, h1.trans hcR.symm⟩
    rcases hexChild with ⟨ch, hchLR, hdCh⟩
    rcases hsubOrPath S (.refl D.root) hvmP l r hndP ch hchLR with ⟨u, huMem, huPath, hdU, htyU⟩
    rw [hdCh] at hdU
    rw [sdnnfToBCT_rel_parent_child hwf hpc]
    cases hsc : vtreeSubtreeAt T c with
    | leaf w =>
      rw [hsc] at hdU; rw [hσLeaf c w hsc]
      rcases htyU with ⟨x, a, hndU, hτx⟩ | ⟨l', r', hndU⟩
      · have hwx : x = w := by have := h16.2.2.2 u x a hndU; rw [hdU] at this; cases this; rfl
        subst hwx; subst hτx
        exact ⟨u, mvReach_lt_length hwf (S.reach_of_mem huMem) hsm.1.1.1, hndU, huPath⟩
      · exfalso
        have huLt := mvReach_lt_length hwf (S.reach_of_mem huMem) hsm.1.1.1
        rcases mvDnodeOf_andNode hsm hnc hneo huLt hndU with ⟨_, _, _, h1, _⟩
        rw [hdU] at h1; cases h1
    | node a b =>
      rw [hsc] at hdU
      rcases htyU with ⟨x, val, hndU, _⟩ | ⟨l', r', hndU⟩
      · exfalso; have := h16.2.2.2 u x val hndU; rw [hdU] at this; cases this
      · have huEq : u = σ c := by
          rw [hσNodeEq c a b hsc]
          exact (huniq a b (hsc ▸ vtreeSubtreeAt_subtree T c)).choose_spec.2 u
            ⟨huMem, ⟨l', r', hndU⟩, hdU⟩
        exact huEq ▸ huPath
  refine ⟨σ, ⟨hdom, fun i j hadj => ?_⟩,
    fun w => hσLeaf _ w (vtreeSubtreeAt_leafPos hT w), hσNode⟩
  rcases ((sdnnfToBCT T D).adj_eq_tree i j).1 hadj with hp | hp
  · rw [(sdnnfToBCT T D).csp.rel_symm i j _ _ hadj]; exact hrelEdge j i hp
  · exact hrelEdge i j hp

/-- Completeness of `sdnnfToBCT` directly from `mvEval D τ = true` (`Lemma 20`). -/
theorem lemma20_sdnnf_to_bct {n : Nat} {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) {τ : Fin n → Nat} (he : mvEval D τ = true) :
    ∃ σ : Fin (vtreeSize T) → Nat,
      (sdnnfToBCT T D).csp.IsSolution σ ∧ ∀ w : Fin n, σ (vtreeLeafEmbed T hT w) = τ w := by
  rcases mvTreeCertAt_complete hsm.1.1 hsm.1.2.1 hnc he with ⟨S⟩
  rcases lemma20_cert_to_bct hT hsm hnc hneo hroot S with ⟨σ, hsol, hproj, _⟩
  exact ⟨σ, hsol, hproj⟩

/-- Certificate skeleton of a smooth SDNNF `D` respecting `T`: assigns each internal node `t` of
`T` a reachable `∧`-gate in `Λ(t)` and each leaf `w` a reachable literal value, connected by
`∨`-paths along all edges of `T`. -/
structure CertSkeleton {n : Nat} (T : Vtree n) (D : MVNNF n) where
  -- Assigned value per v-tree node (`a` for leaves, `v ∈ Λ(t)` for internal nodes).
  assign : Fin (vtreeSize T) → Nat
  -- Leaf values correspond to reachable literals of `D`.
  leaf_mem : ∀ k w, vtreeSubtreeAt T k = .leaf w →
    ∃ v, v < D.nodes.length ∧ MVReach D.nodes D.root v ∧ D.nodes[v]? = some (.lit w (assign k))
  -- Internal nodes map to reachable `∧`-gates in `Λ(t)`.
  node_mem : ∀ k tL tR, vtreeSubtreeAt T k = .node tL tR →
    assign k < D.nodes.length ∧ MVReach D.nodes D.root (assign k) ∧
    (∃ l r, D.nodes[assign k]? = some (.andNode [l, r])) ∧ mvDnodeOf T D (assign k) = .node tL tR
  -- Every parent-child v-tree edge is witnessed by an `∨`-path in `D`.
  edge_path : ∀ p c, vtreeParent T c = some p →
    match vtreeSubtreeAt T c with
    | .leaf w => ∃ u, u < D.nodes.length ∧ D.nodes[u]? = some (.lit w (assign c)) ∧
        MVOrPath D.nodes (assign p) u
    | .node _ _ => MVOrPath D.nodes (assign p) (assign c)

/-- **Exact Bijection (`[P2-3]` Repair):** Solutions of `sdnnfToBCT T D` are in exact 1-to-1
bijection with `CertSkeleton T D` for EVERY smooth SDNNF `D` (whereas certificates only surject
onto models `{τ | mvEval D τ = true}` for non-deterministic SDNNFs). -/
def bctSolEquivCertSkeleton {n : Nat} {T : Vtree n} {D : MVNNF n} (hwf : MVWFPrefix D.nodes) :
    { σ : Fin (vtreeSize T) → Nat // (sdnnfToBCT T D).csp.IsSolution σ } ≃ CertSkeleton T D where
  toFun := fun ⟨σ, hsol⟩ =>
    { assign := σ
      leaf_mem := fun k w hk => (sdnnfToBCT_mem_dom_leaf hwf hk (σ k)).1 (hsol.1 k)
      node_mem := fun k tL tR hk => (sdnnfToBCT_mem_dom_node hwf hk (σ k)).1 (hsol.1 k)
      edge_path := fun p c hpc =>
        (sdnnfToBCT_rel_parent_child hwf hpc (σ p) (σ c)).1
          (hsol.2 p c (by simp [sdnnfToBCT, hpc])) }
  invFun := fun sk =>
    ⟨sk.assign,
      ⟨fun k => by
          cases hk : vtreeSubtreeAt T k with
          | leaf w => exact (sdnnfToBCT_mem_dom_leaf hwf hk _).2 (sk.leaf_mem k w hk)
          | node tL tR => exact (sdnnfToBCT_mem_dom_node hwf hk _).2 (sk.node_mem k tL tR hk),
       fun i j hadj => by
          rcases ((sdnnfToBCT T D).adj_eq_tree i j).1 hadj with hp | hp
          · rw [(sdnnfToBCT T D).csp.rel_symm i j _ _ hadj]
            exact (sdnnfToBCT_rel_parent_child hwf hp _ _).2 (sk.edge_path j i hp)
          · exact (sdnnfToBCT_rel_parent_child hwf hp _ _).2 (sk.edge_path i j hp)⟩⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- **Theorem 21 (`Kučera 2023`, complete formalization):** For any constant-free, non-empty-or
smooth structured DNNF `D` respecting a full valid v-tree `T` with `mvVarsNNF D = Finset.univ`,
`sdnnfToBCT T D` is a tree binary encoding of `D` with `2n - 1` variables (`n` original + `n - 1`
hidden), total domain sum `≤ D.size`, surjection from certificates onto models, and exact
1-to-1 correspondence between BCT solutions and `CertSkeleton T D`. -/
theorem theorem21_sdnnf_to_bct {n : Nat} {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) :
    let P := sdnnfToBCT T D
    let orig := vtreeLeafEmbed T hT
    vtreeSize T = 2 * n - 1 ∧
    BCTConstraintRepresents orig P (fun τ => mvEval D τ = true) ∧
    (∑ k : Fin (vtreeSize T), (P.csp.dom k).card ≤ D.size) ∧
    (∀ k : Fin (vtreeSize T), (P.csp.dom k).card ≤ D.size) ∧
    (∀ τ, mvEval D τ = true ↔ Nonempty (MVTreeCert D τ)) ∧
    Nonempty ({ σ : Fin (vtreeSize T) → Nat // P.csp.IsSolution σ } ≃ CertSkeleton T D) := by
  have hsz : vtreeSize T = 2 * n - 1 := by
    rw [vtreeSize_eq_two_mul_vars_sub_one hT.1, hT.2, Finset.card_univ, Fintype.card_fin]
  have hsum := sdnnfToBCT_sum_dom_le hT.1 hsm.1.1.2 (D := D)
  refine ⟨hsz, fun τ => ⟨lemma20_sdnnf_to_bct hT hsm hnc hneo hroot, fun ⟨σ, hsol, hag⟩ => by
      have he := lemma19_bct_to_sdnnf hT hsm hnc hneo hroot hsol
      exact (show (fun w => σ (vtreeLeafEmbed T hT w)) = τ from funext hag) ▸ he⟩,
    hsum, fun k => le_trans (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; exact Nat.le_add_right _ _) hsum,
    fun τ => ⟨mvTreeCertAt_complete hsm.1.1 hsm.1.2.1 hnc, fun ⟨S⟩ => S.sound hsm.1.1.2⟩,
    ⟨bctSolEquivCertSkeleton hsm.1.1.2⟩⟩

/-- **Theorem 14 (`Kučera 2023`, polynomial equivalence of smooth SDNNFs and BCT constraints):**
Combines `mvCompactReachable`, `Theorem 21` (`SDNNF → BCT` with `2n - 1` variables and domain sum
`≤ D.size`), and `Theorem 9` (`BCT → SDNNF` with `(3m - 2)d + 1` nodes and `(2m - 1)d + (m - 1)d^2`
edges). -/
theorem theorem14_sdnnf_tbe_poly {n : Nat} (hn : 0 < n) {T : Vtree n} (hT : T.IsFull) {D : MVNNF n}
    (hsm : MVIsSmoothSDNNF T D) (hnc : MVNoConst D) (hneo : MVNonEmptyOr D)
    (hroot : mvVarsNNF D = Finset.univ) :
    (∃ (m : Nat) (orig : Fin n ↪ Fin m) (P : BCT m),
      m = 2 * n - 1 ∧
      BCTConstraintRepresents orig P (fun τ => mvEval D τ = true) ∧
      (∑ k : Fin m, (P.csp.dom k).card ≤ D.size)) ∧
    (∀ {m d : Nat} (orig : Fin n ↪ Fin m) (P : BCT m), P.csp.DomBounded d →
      ∃ (T' : Vtree n) (D' : MVNNF n),
        T'.IsFull ∧ MVIsSmoothSDNNF T' D' ∧
        (∀ τ, mvEval D' τ = true ↔
          ∃ σ : Fin m → Nat, P.csp.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j) ∧
        D'.size ≤ (3 * m - 2) * d + 1 ∧
        D'.numEdges ≤ (2 * m - 1) * d + (m - 1) * d ^ 2) := by
  have hc := mvCompactReachable_spec hsm hnc hneo
  have h21 := theorem21_sdnnf_to_bct hT hc.1 hc.2.1 hc.2.2.1 (hc.2.2.2.2.2.1.trans hroot)
  refine ⟨⟨vtreeSize T, vtreeLeafEmbed T hT, sdnnfToBCT T (mvCompactReachable D),
      h21.1, fun τ => by dsimp only; rw [← hc.2.2.2.2.2.2 τ]; exact h21.2.1 τ,
      le_trans h21.2.2.1 hc.2.2.2.2.1⟩,
    fun {m d} orig P hd => ?_⟩
  have h9 := theorem9_bctConstraint_to_sdnnf hn orig P hd
  exact ⟨restrictVtreeToOrig hn orig (bctVtree P.tree), forgetVarsMVNNF (compileBCT P) orig,
    h9.1, h9.2.1, h9.2.2.2.1, h9.2.2.2.2.1, h9.2.2.2.2.2.2.1⟩

end PNP.Kucera23SDNNFToBCTTheorem
