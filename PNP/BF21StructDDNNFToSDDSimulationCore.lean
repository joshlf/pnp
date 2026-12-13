/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.BF21StructuredDDNNFAndSimpleSmoothCore

/-!
# Bollig & Farenholtz (`2021`) Vtree-Complete Smoothing & Quadratic Compilation to `SDD`

This module formalizes **Lemma 2**, **Fact 2**, **Simulation 1**, **Lemma 1**, **Corollary 1**,
and **Theorem 1** of Beate Bollig and Martin Farenholtz, *"On the Relation Between Structured
d-DNNFs and SDDs"* (*Theory Comput. Syst.* 2021, `https://arxiv.org/abs/1912.01430`,
`doi:10.1007/s00224-020-10003-y`), compiling every structured `d-DNNF` respecting a vtree `T`
into an equivalent `SDD` respecting an augmented vtree `T'` with `≤ n - 2` auxiliary variables:

1. **Vtree-Complete Smoothing Compiler (`Lemma 2` / `[BF21-BUG-A]`):**
   - Explicit bottom-up compiler `smoothStructDDNNF` turning any non-constant `IsStructDDNNF T G`
     with `NoNestedOrNNF G` and nonempty supports into `IsVtreeCompleteSmooth T` in `O(|T| · |G|)`
     time and size (`smoothStructDDNNF_spec`), preserving `NoNestedOrNNF` and semantics identically.
2. **Vtree Augmentation & Two-Variable `SDD`s (`Fact 2` / `vtreeAuxCount ≤ n - 2`):**
   - Explicit `augmentVtree` construction (`[BF21-E3](a)`) and `≤ 7`-node 2-variable `SDD`s.
3. **`Simulation 1`, `Lemma 1`, `Corollary 1`, & `Theorem 1` (`[BF21-E3](b, c)`):**
   - Bottom-up topological `SDD` compilation (`sim1Compile`) in lexicographic order
     `(dnode.vars.card, isOrGate)`, quadratic compilation (`Theorem 1A`) for smooth simple
     structured `d-DNNF`s, and general polynomial compilation (`Theorem 1B`) via `simpleStructDDNNF`
     and `smoothStructDDNNF`.
-/

set_option autoImplicit false

namespace PNP.BF21StructDDNNFToSDDSimulationCore

open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.BF21StructuredDDNNFAndSimpleSmoothCore

/-! ## Section 1: Vtree-Complete Smoothing Compiler (`Lemma 2` / `[BF21-BUG-A]`) -/

/-- Appends a smooth, simple tautology sub-DAG computing `true` over `v.vars` onto `acc`,
returning `(acc', rootIdx)`. -/
def buildTaut {n : Nat} (acc : List (NNFNode n)) : Vtree n → List (NNFNode n) × Nat
  | .leaf w =>
      let i0 := acc.length
      (acc ++ [.lit w false, .lit w true, .orNode [i0, i0 + 1]], i0 + 2)
  | .node l r =>
      let (acc1, rl) := buildTaut acc l
      let (acc2, rr) := buildTaut acc1 r
      (acc2 ++ [.andNode [rl, rr]], acc2.length)

/-- Pads vertex `idx` (with exact variable support `curVars ⊆ u.vars`) up to full `u.vars` using
disjoint tautology fillers along `u`. -/
def padToVtree {n : Nat} (acc : List (NNFNode n)) (u : Vtree n)
    (idx : Nat) (curVars : Finset (Fin n)) : List (NNFNode n) × Nat :=
  if u.vars ⊆ curVars then (acc, idx)
  else match u with
  | .leaf _ => (acc, idx)
  | .node vL vR =>
      if curVars ⊆ vL.vars then
        let (acc1, lIdx) := padToVtree acc vL idx curVars
        let (acc2, rTaut) := buildTaut acc1 vR
        (acc2 ++ [.andNode [lIdx, rTaut]], acc2.length)
      else
        let (acc1, rIdx) := padToVtree acc vR idx curVars
        let (acc2, lTaut) := buildTaut acc1 vL
        (acc2 ++ [.andNode [lTaut, rIdx]], acc2.length)

/-- Pads each disjunction child `c ∈ kids` up to `u.vars`. -/
def padChildList {n : Nat} (acc : List (NNFNode n)) (u : Vtree n)
    (mp : List Nat) (nodesG : List (NNFNode n)) : List Nat → List (NNFNode n) × List Nat
  | [] => (acc, [])
  | c :: cs =>
      let cIdx := mp.getD c 0
      let (acc1, cPad) := padToVtree acc u cIdx (varsAt acc cIdx)
      let (acc2, rest) := padChildList acc1 u mp nodesG cs
      (acc2, cPad :: rest)

/-- Bottom-up smoothing pass (`smoothLoop`) over `k` vertices of `G` respecting `T`. -/
def smoothLoop {n : Nat} (T : Vtree n) (G : NNF n) : Nat → List (NNFNode n) × List Nat
  | 0 => ([], [])
  | k + 1 =>
      let (acc0, mp0) := smoothLoop T G k
      match G.nodes[k]? with
      | some (.lit w pos) => (acc0 ++ [.lit w pos], mp0 ++ [acc0.length])
      | some (.andNode [l, r]) =>
          let u := dnodeOf T G k
          let lIdx := mp0.getD l 0
          let rIdx := mp0.getD r 0
          match u with
          | .node vL vR =>
              if varsAt acc0 lIdx ⊆ vL.vars then
                let (acc1, lPad) := padToVtree acc0 vL lIdx (varsAt acc0 lIdx)
                let (acc2, rPad) := padToVtree acc1 vR rIdx (varsAt acc1 rIdx)
                (acc2 ++ [.andNode [lPad, rPad]], mp0 ++ [acc2.length])
              else
                let (acc1, lPad) := padToVtree acc0 vR lIdx (varsAt acc0 lIdx)
                let (acc2, rPad) := padToVtree acc1 vL rIdx (varsAt acc1 rIdx)
                (acc2 ++ [.andNode [lPad, rPad]], mp0 ++ [acc2.length])
          | _ => (acc0 ++ [.lit (vtreeFirstVar T) false], mp0 ++ [acc0.length])
      | some (.orNode kids) =>
          let u := dnodeOf T G k
          let (acc1, kidsPad) := padChildList acc0 u mp0 G.nodes kids
          (acc1 ++ [.orNode kidsPad], mp0 ++ [acc1.length])
      | _ => (acc0, mp0 ++ [0])

/-- **Vtree-Complete Smoothing Compiler (`Lemma 2` / `[BF21-BUG-A]`):** compiles any non-constant
`IsStructDDNNF T G` with nonempty vertex variable sets into an `IsVtreeCompleteSmooth T` DAG
preserving semantics identically (`evalNNF`). -/
def smoothStructDDNNF {n : Nat} (T : Vtree n) (G : NNF n) : NNF n :=
  let (acc, mp) := smoothLoop T G G.nodes.length
  let rIdx := mp.getD G.root 0
  let (acc', rPad) := padToVtree acc T rIdx (varsAt acc rIdx)
  compactReachableNNF ⟨acc', rPad⟩

/-- Table invariant maintained throughout `buildTaut`, `padToVtree`, and `smoothLoop`. -/
private structure SmoothTableInv {n : Nat} (T : Vtree n) (acc : List (NNFNode n)) : Prop where
  dag : ∀ (i : Nat) (nd : NNFNode n), acc[i]? = some nd → ∀ c ∈ nd.children, c < i
  bin : ∀ (i : Nat) (kids : List Nat), acc[i]? = some (NNFNode.andNode kids) → ∃ l r, kids = [l, r]
  litIn : ∀ (i : Nat) (w : Fin n) (pos : Bool), acc[i]? = some (NNFNode.lit w pos) → w ∈ T.vars
  andSub : ∀ (i l r : Nat), acc[i]? = some (NNFNode.andNode [l, r]) →
    ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
      ((varsAt acc l ⊆ vL.vars ∧ varsAt acc r ⊆ vR.vars) ∨
       (varsAt acc l ⊆ vR.vars ∧ varsAt acc r ⊆ vL.vars))
  det : ∀ (i : Nat) (kids : List Nat), acc[i]? = some (NNFNode.orNode kids) →
    ∀ (p q : Fin kids.length), p.val < q.val →
      ∀ x : Fin n → Bool, ¬(evalAt acc x kids[p] = true ∧ evalAt acc x kids[q] = true)
  smooth : ∀ (i : Nat) (kids : List Nat), acc[i]? = some (NNFNode.orNode kids) →
    ∀ c ∈ kids, varsAt acc c = varsAt acc i
  noConst : ∀ (i : Nat) (b : Bool), acc[i]? ≠ some (NNFNode.const b)
  vtreeExact : ∀ i : Nat, i < acc.length → ∃ v : Vtree n, v.Subtree T ∧ varsAt acc i = v.vars

private theorem SmoothTableInv.push {n : Nat} {T : Vtree n} {acc : List (NNFNode n)}
    (h : SmoothTableInv T acc) (nd : NNFNode n)
    (hch : ∀ c ∈ nd.children, c < acc.length)
    (hbin : ∀ ks, nd = .andNode ks → ∃ l r, ks = [l, r])
    (hlit : ∀ w pos, nd = .lit w pos → w ∈ T.vars)
    (hand : ∀ l r, nd = .andNode [l, r] →
      ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
        ((varsAt acc l ⊆ vL.vars ∧ varsAt acc r ⊆ vR.vars) ∨
         (varsAt acc l ⊆ vR.vars ∧ varsAt acc r ⊆ vL.vars)))
    (hdet : ∀ kids, nd = .orNode kids → ∀ (p q : Fin kids.length), p.val < q.val →
      ∀ x : Fin n → Bool, ¬(evalAt acc x kids[p] = true ∧ evalAt acc x kids[q] = true))
    (hsm : ∀ kids, nd = .orNode kids → ∀ c ∈ kids, varsAt acc c = varsAt (acc ++ [nd]) acc.length)
    (hnc : ∀ b : Bool, nd ≠ .const b)
    (hvex : ∃ v : Vtree n, v.Subtree T ∧ varsAt (acc ++ [nd]) acc.length = v.vars) :
    SmoothTableInv T (acc ++ [nd]) := by
  have hge : ∀ i nd', (acc ++ [nd])[i]? = some nd' → i < acc.length ∨ i = acc.length ∧ nd' = nd := by
    intro i nd' hi
    by_cases hlt : i < acc.length
    · exact Or.inl hlt
    · have hieq : i = acc.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
      subst hieq; simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
  refine ⟨fun i nd' hnd' c hc => ?_, fun i ks hnd' => ?_, fun i w pos hnd' => ?_,
    fun i l r hnd' => ?_, fun i ks hnd' p q hpq x => ?_, fun i ks hnd' c hc => ?_,
    fun i b hnd' => ?_, fun i hi => ?_⟩
  · rcases hge i nd' hnd' with hlt | ⟨rfl, rfl⟩
    · rw [List.getElem?_append_left hlt] at hnd'; exact h.dag i nd' hnd' c hc
    · exact hch c hc
  · rcases hge i (.andNode ks) hnd' with hlt | ⟨_, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'; exact h.bin i ks hnd'
    · exact hbin ks heq.symm
  · rcases hge i (.lit w pos) hnd' with hlt | ⟨_, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'; exact h.litIn i w pos hnd'
    · exact hlit w pos heq.symm
  · rcases hge i (.andNode [l, r]) hnd' with hlt | ⟨_, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'
      rcases h.andSub i l r hnd' with ⟨vL, vR, hsub, hdir⟩
      have hch' := h.dag i (.andNode [l, r]) hnd'
      have hlA := Nat.lt_trans (hch' l (List.mem_cons_self ..)) hlt
      have hrA := Nat.lt_trans (hch' r (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hlt
      rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact ⟨vL, vR, hsub, Or.inl ⟨by rw [varsAt_append_prefix acc _ l hlA]; exact hl,
          by rw [varsAt_append_prefix acc _ r hrA]; exact hr⟩⟩
      · exact ⟨vL, vR, hsub, Or.inr ⟨by rw [varsAt_append_prefix acc _ l hlA]; exact hl,
          by rw [varsAt_append_prefix acc _ r hrA]; exact hr⟩⟩
    · rcases hand l r heq.symm with ⟨vL, vR, hsub, hdir⟩
      have hlA : l < acc.length := hch l (by simp [NNFNode.children, ← heq])
      have hrA : r < acc.length := hch r (by simp [NNFNode.children, ← heq])
      rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact ⟨vL, vR, hsub, Or.inl ⟨by rw [varsAt_append_prefix acc _ l hlA]; exact hl,
          by rw [varsAt_append_prefix acc _ r hrA]; exact hr⟩⟩
      · exact ⟨vL, vR, hsub, Or.inr ⟨by rw [varsAt_append_prefix acc _ l hlA]; exact hl,
          by rw [varsAt_append_prefix acc _ r hrA]; exact hr⟩⟩
  · rcases hge i (.orNode ks) hnd' with hlt | ⟨_, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'
      have hch' := h.dag i (.orNode ks) hnd'
      have hpA := Nat.lt_trans (hch' ks[p] (List.getElem_mem p.isLt)) hlt
      have hqA := Nat.lt_trans (hch' ks[q] (List.getElem_mem q.isLt)) hlt
      rw [evalAt_append_prefix acc _ x _ hpA, evalAt_append_prefix acc _ x _ hqA]
      exact h.det i ks hnd' p q hpq x
    · have hpA : ks[p] < acc.length := hch ks[p] (by rw [← heq]; exact List.getElem_mem p.isLt)
      have hqA : ks[q] < acc.length := hch ks[q] (by rw [← heq]; exact List.getElem_mem q.isLt)
      rw [evalAt_append_prefix acc _ x _ hpA, evalAt_append_prefix acc _ x _ hqA]
      exact hdet ks heq.symm p q hpq x
  · rcases hge i (.orNode ks) hnd' with hlt | ⟨rfl, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'
      have hcA := Nat.lt_trans (h.dag i (.orNode ks) hnd' c hc) hlt
      rw [varsAt_append_prefix acc _ c hcA, varsAt_append_prefix acc _ i hlt]
      exact h.smooth i ks hnd' c hc
    · have hcA := hch c (by rw [← heq]; exact hc)
      rw [varsAt_append_prefix acc _ c hcA]
      exact hsm ks heq.symm c hc
  · rcases hge i (.const b) hnd' with hlt | ⟨_, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'; exact h.noConst i b hnd'
    · exact hnc b heq.symm
  · by_cases hlt : i < acc.length
    · rcases h.vtreeExact i hlt with ⟨v, hvT, hvs⟩
      exact ⟨v, hvT, by rw [varsAt_append_prefix acc _ i hlt]; exact hvs⟩
    · have hieq : i = acc.length := by simp at hi; omega
      subst i; exact hvex

private theorem buildTaut_spec {n : Nat} {T : Vtree n} (_hT : T.IsValid)
    (v : Vtree n) (hv : v.Subtree T) (acc : List (NNFNode n)) (hinv : SmoothTableInv T acc)
    (hNoNest : ∀ (i : Nat) (ks : List Nat), acc[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, acc[c]? = some (NNFNode.orNode ks')) :
    let res := buildTaut acc v
    (∃ ext, res.1 = acc ++ ext) ∧
    res.1.length ≤ acc.length + 3 * vtreeSize v ∧
    res.2 < res.1.length ∧
    SmoothTableInv T res.1 ∧
    varsAt res.1 res.2 = v.vars ∧
    (∀ x : Fin n → Bool, evalAt res.1 x res.2 = true) ∧
    (∀ (i : Nat) (ks : List Nat), res.1[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, res.1[c]? = some (NNFNode.orNode ks')) := by
  induction v generalizing acc with
  | leaf w =>
    set i0 := acc.length
    set acc1 := acc ++ [NNFNode.lit w false]
    set acc2 := acc1 ++ [NNFNode.lit w true]
    set acc3 := acc2 ++ [NNFNode.orNode [i0, i0 + 1]]
    have hwT : w ∈ T.vars := hv.vars_subset (by simp [Vtree.vars])
    have hpush1 : SmoothTableInv T acc1 :=
      hinv.push (.lit w false) (fun _ hc => by simp [NNFNode.children] at hc)
        (fun _ hk => by cases hk) (fun _ _ hk => by cases hk; exact hwT)
        (fun _ _ hk => by cases hk) (fun _ hk => by cases hk) (fun _ hk => by cases hk)
        (fun _ hk => by cases hk)
        ⟨.leaf w, hv, by rw [varsAt_lit _ (by simp [acc1, i0] : acc1[i0]? = some (.lit w false))]; rfl⟩
    have hpush2 : SmoothTableInv T acc2 :=
      hpush1.push (.lit w true) (fun _ hc => by simp [NNFNode.children] at hc)
        (fun _ hk => by cases hk) (fun _ _ hk => by cases hk; exact hwT)
        (fun _ _ hk => by cases hk) (fun _ hk => by cases hk) (fun _ hk => by cases hk)
        (fun _ hk => by cases hk)
        ⟨.leaf w, hv, by
          rw [varsAt_lit _ (by simp [acc2] : acc2[acc1.length]? = some (.lit w true))]; rfl⟩
    have hlen1 : acc1.length = i0 + 1 := by simp [acc1]; rfl
    have hlen2 : acc2.length = i0 + 2 := by simp [acc2, hlen1]
    have hg0 : acc2[i0]? = some (.lit w false) := by simp [acc2, acc1, i0]
    have hg1 : acc2[i0 + 1]? = some (.lit w true) := by simp [acc2, acc1, i0]
    have hch3 : ∀ c ∈ ([i0, i0 + 1] : List Nat), c < acc2.length := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> omega
    have hget3 : acc3[acc2.length]? = some (.orNode [i0, i0 + 1]) := by simp [acc3]
    have hvars3 : varsAt acc3 acc2.length = {w} := by
      rw [varsAt_orNode hget3 hch3]
      simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      rw [varsAt_append_prefix acc2 _ i0 (by omega), varsAt_lit _ hg0,
        varsAt_append_prefix acc2 _ (i0 + 1) (by omega), varsAt_lit _ hg1, Finset.union_self]
    have hpush3 : SmoothTableInv T acc3 :=
      hpush2.push (.orNode [i0, i0 + 1]) hch3 (fun _ hk => by cases hk)
        (fun _ _ hk => by cases hk) (fun _ _ hk => by cases hk)
        (fun ks heq p q hpq x => by
          cases heq
          have hp0 : p.val = 0 := by
            have := p.isLt; have := q.isLt
            simp only [List.length_cons, List.length_nil] at *; omega
          have hq1 : q.val = 1 := by
            have := p.isLt; have := q.isLt
            simp only [List.length_cons, List.length_nil] at *; omega
          have hpE : ([i0, i0 + 1] : List Nat)[p] = i0 := by simp [hp0]
          have hqE : ([i0, i0 + 1] : List Nat)[q] = i0 + 1 := by simp [hq1]
          rw [hpE, hqE, evalAt_lit _ x hg0, evalAt_lit _ x hg1]; cases x w <;> simp)
        (fun ks heq c hc => by
          cases heq; rw [hvars3]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · rw [varsAt_lit _ hg0]
          · rw [varsAt_lit _ hg1])
        (fun _ hk => by cases hk) ⟨.leaf w, hv, hvars3⟩
    have hstep : buildTaut acc (.leaf w) = (acc3, i0 + 2) := by
      simp only [buildTaut, i0, acc3, acc2, acc1, List.append_assoc, List.cons_append, List.nil_append]
    dsimp only; rw [hstep]
    refine ⟨⟨[.lit w false, .lit w true, .orNode [i0, i0 + 1]], by
        simp [acc3, acc2, acc1, List.append_assoc]⟩,
      by simp [acc3, acc2, acc1, vtreeSize]; omega,
      by simp [acc3, acc2, acc1, i0], hpush3, by rw [← hlen2]; exact hvars3, fun x => ?_,
      fun (i : Nat) (ks : List Nat) hi c hc ⟨ks', hck⟩ => ?_⟩
    · rw [← hlen2, evalAt_orNode hget3 hch3]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [evalAt_append_prefix acc2 _ x i0 (by omega), evalAt_lit _ x hg0,
        evalAt_append_prefix acc2 _ x (i0 + 1) (by omega), evalAt_lit _ x hg1]
      cases x w <;> simp
    · by_cases hiA : i < acc.length
      · have hcl : c < i := hpush3.dag i (.orNode ks) hi c hc
        have hAcc3 : acc3 = acc ++ [NNFNode.lit w false, .lit w true, .orNode [i0, i0 + 1]] := by
          simp [acc3, acc2, acc1, List.append_assoc]
        rw [hAcc3, List.getElem?_append_left hiA] at hi
        rw [hAcc3, List.getElem?_append_left (Nat.lt_trans hcl hiA)] at hck
        exact hNoNest i ks hi c hc ⟨ks', hck⟩
      · have hieq : i = acc2.length := by
          by_contra hne
          have hni : i < acc3.length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          have : i = i0 ∨ i = i0 + 1 := by simp [acc3, acc2, acc1, i0] at hni hiA ⊢; omega
          rcases this with rfl | rfl <;> [simp [acc3, acc2, acc1, i0] at hi; simp [acc3, acc2, acc1, i0] at hi]
        subst i; rw [hget3, Option.some.injEq, NNFNode.orNode.injEq] at hi; subst hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · have : acc3[i0]? = some (.lit w false) := by simp [acc3, acc2, acc1, i0]
          rw [this] at hck; cases hck
        · have : acc3[i0 + 1]? = some (.lit w true) := by simp [acc3, acc2, acc1, i0]
          rw [this] at hck; cases hck
  | node vL vR ihl ihr =>
    have hvL : vL.Subtree T := vtree_subtree_left hv
    have hvR : vR.Subtree T := vtree_subtree_right hv
    rcases ihl hvL acc hinv hNoNest with ⟨⟨e1, he1⟩, hsz1, hr1, hinv1, hv1, hev1, hnn1⟩
    rcases hbt1 : buildTaut acc vL with ⟨acc1, rL⟩
    rw [hbt1] at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1; dsimp only at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1
    rcases ihr hvR acc1 hinv1 hnn1 with ⟨⟨e2, he2⟩, hsz2, hr2, hinv2, hv2, hev2, hnn2⟩
    rcases hbt2 : buildTaut acc1 vR with ⟨acc2, rR⟩
    rw [hbt2] at he2 hsz2 hr2 hinv2 hv2 hev2 hnn2; dsimp only at he2 hsz2 hr2 hinv2 hv2 hev2 hnn2
    have hr1Lt : rL < acc2.length := by rw [he2, List.length_append]; omega
    have hch : ∀ c ∈ ([rL, rR] : List Nat), c < acc2.length := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> omega
    set acc3 := acc2 ++ [NNFNode.andNode [rL, rR]]
    have hget3 : acc3[acc2.length]? = some (.andNode [rL, rR]) := by simp [acc3]
    have hvL2 : varsAt acc2 rL = vL.vars := by
      rw [he2, varsAt_append_prefix acc1 e2 rL hr1]; exact hv1
    have hvR2 : varsAt acc2 rR = vR.vars := hv2
    have hvars3 : varsAt acc3 acc2.length = (Vtree.node vL vR).vars := by
      rw [varsAt_andNode hget3 hch, Vtree.vars]
      simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      rw [varsAt_append_prefix acc2 _ rL hr1Lt, hvL2,
        varsAt_append_prefix acc2 _ rR hr2, hvR2]
    have hpush3 : SmoothTableInv T acc3 :=
      hinv2.push (.andNode [rL, rR]) hch (fun _ hk => by cases hk; exact ⟨rL, rR, rfl⟩)
        (fun _ _ hk => by cases hk)
        (fun l1 r1 hk => by
          cases hk; exact ⟨vL, vR, hv, Or.inl ⟨hvL2.subset, hvR2.subset⟩⟩)
        (fun _ hk => by cases hk) (fun _ hk => by cases hk) (fun _ hk => by cases hk)
        ⟨.node vL vR, hv, hvars3⟩
    have hstep : buildTaut acc (.node vL vR) = (acc3, acc2.length) := by
      simp only [buildTaut, hbt1, hbt2, acc3]
    dsimp only; rw [hstep]
    refine ⟨⟨e1 ++ e2 ++ [.andNode [rL, rR]], by simp [acc3, he2, he1, List.append_assoc]⟩,
      by simp [acc3, vtreeSize]; omega, by simp [acc3], hpush3, hvars3, fun x => ?_, fun i ks hi c hc hck => ?_⟩
    · rw [evalAt_andNode hget3 hch]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [evalAt_append_prefix acc2 _ x rL hr1Lt, he2, evalAt_append_prefix acc1 _ x rL hr1,
        hev1 x, evalAt_append_prefix acc2 _ x rR hr2, hev2 x]; rfl
    · by_cases hi2 : i < acc2.length
      · have hlt : c < i := hinv2.dag i (.orNode ks) (by rw [List.getElem?_append_left hi2] at hi; exact hi) c hc
        rw [List.getElem?_append_left hi2] at hi
        rw [List.getElem?_append_left (Nat.lt_trans hlt hi2)] at hck
        exact hnn2 i ks hi c hc hck
      · have hieq : i = acc2.length := by
          by_contra hne; rw [List.getElem?_eq_none (by simp [acc3]; omega)] at hi; cases hi
        subst i; rw [hget3] at hi; cases hi

private theorem padToVtree_spec {n : Nat} {T : Vtree n} (hT : T.IsValid)
    (u : Vtree n) (hu : u.Subtree T)
    (acc : List (NNFNode n)) (hinv : SmoothTableInv T acc)
    (hNoNest : ∀ (i : Nat) (ks : List Nat), acc[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, acc[c]? = some (NNFNode.orNode ks'))
    (idx : Nat) (hidx : idx < acc.length)
    (curVars : Finset (Fin n)) (hcur : varsAt acc idx = curVars)
    {d : Vtree n} (hdSub : d.Subtree u) (hdVars : curVars = d.vars) :
    let res := padToVtree acc u idx curVars
    (∃ ext, res.1 = acc ++ ext) ∧
    res.1.length ≤ acc.length + 4 * vtreeSize u ∧
    res.2 < res.1.length ∧
    SmoothTableInv T res.1 ∧
    varsAt res.1 res.2 = u.vars ∧
    (∀ x : Fin n → Bool, evalAt res.1 x res.2 = evalAt acc x idx) ∧
    (∀ (i : Nat) (ks : List Nat), res.1[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, res.1[c]? = some (NNFNode.orNode ks')) ∧
    ((¬∃ ks : List Nat, acc[idx]? = some (NNFNode.orNode ks)) →
      ¬∃ ks : List Nat, res.1[res.2]? = some (NNFNode.orNode ks)) := by
  induction u generalizing acc idx with
  | leaf w =>
    simp only [Vtree.Subtree] at hdSub; subst hdSub
    have hsubV : (Vtree.leaf w).vars ⊆ curVars := by rw [hdVars]
    have hstep : padToVtree acc (.leaf w) idx curVars = (acc, idx) := by
      simp [padToVtree, hsubV]
    dsimp only; rw [hstep]
    exact ⟨⟨[], by simp⟩, by simp, hidx, hinv, hcur.trans hdVars, fun _ => rfl, hNoNest, fun h => h⟩
  | node vL vR ihl ihr =>
    by_cases hfull : (Vtree.node vL vR).vars ⊆ curVars
    · have heq : curVars = (Vtree.node vL vR).vars := Finset.Subset.antisymm (hdVars ▸ hdSub.vars_subset) hfull
      have hstep : padToVtree acc (.node vL vR) idx curVars = (acc, idx) := by
        simp [padToVtree, hfull]
      dsimp only; rw [hstep]
      exact ⟨⟨[], by simp⟩, by simp, hidx, hinv, hcur.trans heq, fun _ => rfl, hNoNest, fun h => h⟩
    · have hvL : vL.Subtree T := vtree_subtree_left hu
      have hvR : vR.Subtree T := vtree_subtree_right hu
      have huVal := hu.isValid hT
      have hnotEq : d ≠ .node vL vR := by intro heq; apply hfull; rw [hdVars, heq]
      have padStep : ∀ (acc2 : List (NNFNode n)) (hinv2 : SmoothTableInv T acc2)
          (hnn2 : ∀ (i : Nat) (ks : List Nat), acc2[i]? = some (NNFNode.orNode ks) →
            ∀ c ∈ ks, ¬∃ ks' : List Nat, acc2[c]? = some (NNFNode.orNode ks'))
          (aIdx bIdx : Nat) (haLt : aIdx < acc2.length) (hbLt : bIdx < acc2.length)
          (hva : varsAt acc2 aIdx = vL.vars) (hvb : varsAt acc2 bIdx = vR.vars),
          let acc3 := acc2 ++ [NNFNode.andNode [aIdx, bIdx]]
          acc3.length = acc2.length + 1 ∧ acc2.length < acc3.length ∧
          SmoothTableInv T acc3 ∧ varsAt acc3 acc2.length = (Vtree.node vL vR).vars ∧
          (∀ (i : Nat) (ks : List Nat), acc3[i]? = some (NNFNode.orNode ks) →
            ∀ c ∈ ks, ¬∃ ks' : List Nat, acc3[c]? = some (NNFNode.orNode ks')) ∧
          (¬∃ ks : List Nat, acc3[acc2.length]? = some (NNFNode.orNode ks)) := by
        intro acc2 hinv2 hnn2 aIdx bIdx haLt hbLt hva hvb
        have hch : ∀ c ∈ ([aIdx, bIdx] : List Nat), c < acc2.length := fun c hc => by
          simp at hc; rcases hc with rfl | rfl <;> omega
        set acc3 := acc2 ++ [NNFNode.andNode [aIdx, bIdx]]
        have hget3 : acc3[acc2.length]? = some (.andNode [aIdx, bIdx]) := by simp [acc3]
        have hvars3 : varsAt acc3 acc2.length = (Vtree.node vL vR).vars := by
          rw [varsAt_andNode hget3 hch, Vtree.vars]
          simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
          rw [varsAt_append_prefix acc2 _ aIdx haLt, hva, varsAt_append_prefix acc2 _ bIdx hbLt, hvb]
        have hpush3 : SmoothTableInv T acc3 :=
          hinv2.push (.andNode [aIdx, bIdx]) hch (fun _ hk => by cases hk; exact ⟨aIdx, bIdx, rfl⟩)
            (fun _ _ hk => by cases hk)
            (fun l1 r1 hk => by cases hk; exact ⟨vL, vR, hu, Or.inl ⟨hva.subset, hvb.subset⟩⟩)
            (fun _ hk => by cases hk) (fun _ hk => by cases hk) (fun _ hk => by cases hk)
            ⟨.node vL vR, hu, hvars3⟩
        refine ⟨by simp [acc3], by simp [acc3], hpush3, hvars3, fun i ks hi c hc hck => ?_, fun ⟨ks, hks⟩ => ?_⟩
        · by_cases hi2 : i < acc2.length
          · have hlt := hinv2.dag i (.orNode ks) (by rw [List.getElem?_append_left hi2] at hi; exact hi) c hc
            rw [List.getElem?_append_left hi2] at hi; rw [List.getElem?_append_left (Nat.lt_trans hlt hi2)] at hck
            exact hnn2 i ks hi c hc hck
          · have hieq : i = acc2.length := by
              by_contra hne; rw [List.getElem?_eq_none (by simp [acc3]; omega)] at hi; cases hi
            subst i; rw [hget3] at hi; cases hi
        · rw [hget3] at hks; cases hks
      rcases hdSub with rfl | hdL | hdR
      · exact absurd rfl hnotEq
      · have hcvL : curVars ⊆ vL.vars := hdVars ▸ hdL.vars_subset
        rcases ihl hvL acc hinv hNoNest idx hidx hcur hdL with ⟨⟨e1, he1⟩, hsz1, hr1, hinv1, hv1, hev1, hnn1, _⟩
        rcases hpad : padToVtree acc vL idx curVars with ⟨acc1, lIdx⟩
        rw [hpad] at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1; dsimp only at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1
        rcases buildTaut_spec hT vR hvR acc1 hinv1 hnn1 with ⟨⟨e2, he2⟩, hsz2, hr2, hinv2, hv2, hev2, hnn2⟩
        rcases hbt : buildTaut acc1 vR with ⟨acc2, rTaut⟩
        rw [hbt] at he2 hsz2 hr2 hinv2 hv2 hev2 hnn2; dsimp only at he2 hsz2 hr2 hinv2 hv2 hev2 hnn2
        have hlLt : lIdx < acc2.length := by rw [he2, List.length_append]; omega
        have hvL2 : varsAt acc2 lIdx = vL.vars := by rw [he2, varsAt_append_prefix acc1 e2 lIdx hr1]; exact hv1
        have hpst := padStep acc2 hinv2 hnn2 lIdx rTaut hlLt hr2 hvL2 hv2
        have hstep : padToVtree acc (.node vL vR) idx curVars = (acc2 ++ [.andNode [lIdx, rTaut]], acc2.length) := by
          simp only [padToVtree, hfull, ↓reduceIte, hcvL, hpad, hbt]
        have hvtPos := vtreeSize_pos vR
        dsimp only; rw [hstep]
        refine ⟨⟨e1 ++ e2 ++ [.andNode [lIdx, rTaut]], by simp [he2, he1, List.append_assoc]⟩,
          by simp only [vtreeSize] at *; omega, hpst.2.1, hpst.2.2.1, hpst.2.2.2.1, fun x => ?_,
          hpst.2.2.2.2.1, fun _ => hpst.2.2.2.2.2⟩
        have hget3 : (acc2 ++ [NNFNode.andNode [lIdx, rTaut]])[acc2.length]? = some (.andNode [lIdx, rTaut]) := by simp
        have hch : ∀ c ∈ ([lIdx, rTaut] : List Nat), c < acc2.length := fun c hc => by
          simp at hc; rcases hc with rfl | rfl <;> omega
        rw [evalAt_andNode hget3 hch]; simp only [List.all_cons, List.all_nil, Bool.and_true]
        rw [evalAt_append_prefix acc2 _ x lIdx hlLt, he2, evalAt_append_prefix acc1 _ x lIdx hr1,
          hev1 x, ← he2, evalAt_append_prefix acc2 _ x rTaut hr2, hev2 x, Bool.and_true]
      · have hnotL : ¬(curVars ⊆ vL.vars) := fun hsubL => by
          rcases d.vars_nonempty with ⟨w, hw⟩
          exact Finset.disjoint_left.1 huVal.2.2 (hsubL (hdVars ▸ hw)) (hdR.vars_subset hw)
        rcases ihr hvR acc hinv hNoNest idx hidx hcur hdR with ⟨⟨e1, he1⟩, hsz1, hr1, hinv1, hv1, hev1, hnn1, _⟩
        rcases hpad : padToVtree acc vR idx curVars with ⟨acc1, rIdx⟩
        rw [hpad] at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1; dsimp only at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1
        rcases buildTaut_spec hT vL hvL acc1 hinv1 hnn1 with ⟨⟨e2, he2⟩, hsz2, hr2, hinv2, hv2, hev2, hnn2⟩
        rcases hbt : buildTaut acc1 vL with ⟨acc2, lTaut⟩
        rw [hbt] at he2 hsz2 hr2 hinv2 hv2 hev2 hnn2; dsimp only at he2 hsz2 hr2 hinv2 hv2 hev2 hnn2
        have hrLt : rIdx < acc2.length := by rw [he2, List.length_append]; omega
        have hvR2 : varsAt acc2 rIdx = vR.vars := by rw [he2, varsAt_append_prefix acc1 e2 rIdx hr1]; exact hv1
        have hpst := padStep acc2 hinv2 hnn2 lTaut rIdx hr2 hrLt hv2 hvR2
        have hstep : padToVtree acc (.node vL vR) idx curVars = (acc2 ++ [.andNode [lTaut, rIdx]], acc2.length) := by
          simp only [padToVtree, hfull, ↓reduceIte, hnotL, hpad, hbt]
        have hvtPos := vtreeSize_pos vL
        dsimp only; rw [hstep]
        refine ⟨⟨e1 ++ e2 ++ [.andNode [lTaut, rIdx]], by simp [he2, he1, List.append_assoc]⟩,
          by simp only [vtreeSize] at *; omega, hpst.2.1, hpst.2.2.1, hpst.2.2.2.1, fun x => ?_,
          hpst.2.2.2.2.1, fun _ => hpst.2.2.2.2.2⟩
        have hget3 : (acc2 ++ [NNFNode.andNode [lTaut, rIdx]])[acc2.length]? = some (.andNode [lTaut, rIdx]) := by simp
        have hch : ∀ c ∈ ([lTaut, rIdx] : List Nat), c < acc2.length := fun c hc => by
          simp at hc; rcases hc with rfl | rfl <;> omega
        rw [evalAt_andNode hget3 hch]; simp only [List.all_cons, List.all_nil, Bool.and_true]
        rw [evalAt_append_prefix acc2 _ x lTaut hr2, hev2 x,
          evalAt_append_prefix acc2 _ x rIdx hrLt, he2, evalAt_append_prefix acc1 _ x rIdx hr1,
          hev1 x, Bool.true_and]

private theorem padChildList_spec {n : Nat} {T : Vtree n} {G : NNF n}
    (h : IsStructDDNNF T G) (u : Vtree n) (hu : u.Subtree T)
    (mp : List Nat) (acc : List (NNFNode n)) (hinv : SmoothTableInv T acc)
    (hNoNest : ∀ (i : Nat) (ks : List Nat), acc[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, acc[c]? = some (NNFNode.orNode ks'))
    (kids : List Nat)
    (hkOk : ∀ c ∈ kids, mp.getD c 0 < acc.length ∧
      (dnodeOf T G c).Subtree u ∧ varsAt acc (mp.getD c 0) = (dnodeOf T G c).vars ∧
      ∀ x : Fin n → Bool, evalAt acc x (mp.getD c 0) = evalAt G.nodes x c) :
    let res := padChildList acc u mp G.nodes kids
    (∃ ext, res.1 = acc ++ ext) ∧
    res.1.length ≤ acc.length + 4 * vtreeSize u * kids.length ∧
    res.2.length = kids.length ∧
    SmoothTableInv T res.1 ∧
    (∀ (i : Nat) (ks : List Nat), res.1[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, res.1[c]? = some (NNFNode.orNode ks')) ∧
    (∀ cPad ∈ res.2, cPad < res.1.length ∧ varsAt res.1 cPad = u.vars) ∧
    (∀ (p : Fin kids.length) (hp : p.val < res.2.length),
      ∀ x : Fin n → Bool, evalAt res.1 x res.2[p.val] = evalAt G.nodes x kids[p]) ∧
    ((∀ c ∈ kids, ¬∃ ks : List Nat, acc[mp.getD c 0]? = some (NNFNode.orNode ks)) →
      ∀ cPad ∈ res.2, ¬∃ ks : List Nat, res.1[cPad]? = some (NNFNode.orNode ks)) := by
  induction kids generalizing acc with
  | nil =>
    dsimp only [padChildList]
    refine ⟨⟨[], by simp⟩, (by simp), rfl, hinv, hNoNest, fun _ h => (by cases h),
      fun p _ _ => (by cases p.isLt), fun _ _ h => (by cases h)⟩
  | cons c cs ih =>
    rcases hkOk c (List.mem_cons_self ..) with ⟨hcLt, hcSub, hcVars, hcEval⟩
    rcases padToVtree_spec h.2.2.1 u hu acc hinv hNoNest (mp.getD c 0) hcLt
        (varsAt acc (mp.getD c 0)) rfl hcSub hcVars with
      ⟨⟨e1, he1⟩, hsz1, hr1, hinv1, hv1, hev1, hnn1, hnoOr1⟩
    rcases hp1 : padToVtree acc u (mp.getD c 0) (varsAt acc (mp.getD c 0)) with ⟨acc1, cPad⟩
    rw [hp1] at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1 hnoOr1
    dsimp only at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1 hnoOr1
    have hcsOk : ∀ c' ∈ cs, mp.getD c' 0 < acc1.length ∧
        (dnodeOf T G c').Subtree u ∧ varsAt acc1 (mp.getD c' 0) = (dnodeOf T G c').vars ∧
        ∀ x, evalAt acc1 x (mp.getD c' 0) = evalAt G.nodes x c' := by
      intro c' hc'
      rcases hkOk c' (List.mem_cons_of_mem _ hc') with ⟨h1, h2, h3, h4⟩
      refine ⟨by rw [he1, List.length_append]; omega, h2, ?_, fun x => ?_⟩
      · rw [he1, varsAt_append_prefix acc e1 _ h1]; exact h3
      · rw [he1, evalAt_append_prefix acc e1 x _ h1]; exact h4 x
    rcases ih acc1 hinv1 hnn1 hcsOk with
      ⟨⟨e2, he2⟩, hsz2, hlen2, hinv2, hnn2, hmem2, hev2, hnoOr2⟩
    rcases hp2 : padChildList acc1 u mp G.nodes cs with ⟨acc2, rest⟩
    rw [hp2] at he2 hsz2 hlen2 hinv2 hnn2 hmem2 hev2 hnoOr2
    dsimp only at he2 hsz2 hlen2 hinv2 hnn2 hmem2 hev2 hnoOr2
    have hstep : padChildList acc u mp G.nodes (c :: cs) = (acc2, cPad :: rest) := by
      simp only [padChildList, hp1, hp2]
    dsimp only; rw [hstep]
    refine ⟨⟨e1 ++ e2, by simp [he2, he1, List.append_assoc]⟩,
      by simp only [List.length_cons, Nat.mul_succ]; omega, by simp [hlen2],
      hinv2, hnn2, fun cp hcp => ?_, fun p hp x => ?_, fun hno csP hcsP => ?_⟩
    · simp only [List.mem_cons] at hcp
      rcases hcp with rfl | hcp'
      · exact ⟨by rw [he2, List.length_append]; omega,
          by rw [he2, varsAt_append_prefix acc1 e2 cp hr1]; exact hv1⟩
      · exact hmem2 cp hcp'
    · rcases p with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        change evalAt acc2 x cPad = evalAt G.nodes x c
        rw [he2, evalAt_append_prefix acc1 e2 x cPad hr1, hev1 x, hcEval x]
      | succ j =>
        exact hev2 ⟨j, Nat.lt_of_succ_lt_succ hidx⟩ (Nat.lt_of_succ_lt_succ hp) x
    · simp only [List.mem_cons] at hcsP
      rcases hcsP with rfl | hcsP'
      · intro ⟨ks, hks⟩
        rw [he2, List.getElem?_append_left hr1] at hks
        exact hnoOr1 (hno c (List.mem_cons_self ..)) ⟨ks, hks⟩
      · refine hnoOr2 (fun c' hc' ⟨ks, hks⟩ => ?_) csP hcsP'
        rw [he1, List.getElem?_append_left (hkOk c' (List.mem_cons_of_mem _ hc')).1] at hks
        exact hno c' (List.mem_cons_of_mem _ hc') ⟨ks, hks⟩

private def aritySum {n : Nat} (l : List (NNFNode n)) : Nat :=
  (l.map NNFNode.arity).sum

private theorem aritySum_append {n : Nat} (a b : List (NNFNode n)) :
    aritySum (a ++ b) = aritySum a + aritySum b := by
  simp [aritySum, List.map_append, List.sum_append]

private theorem buildTaut_aritySum {n : Nat} (acc : List (NNFNode n)) (v : Vtree n) :
    aritySum (buildTaut acc v).1 ≤ aritySum acc + 6 * vtreeSize v := by
  have hArAnd : ∀ a b : Nat, aritySum [(NNFNode.andNode [a, b] : NNFNode n)] = 2 := fun _ _ => by
    simp [aritySum, NNFNode.arity]
  induction v generalizing acc with
  | leaf w => simp [buildTaut, aritySum, List.map_append, List.sum_append, NNFNode.arity, vtreeSize]
  | node l r ihl ihr =>
    dsimp only [buildTaut]
    have hl := ihl acc
    have hr := ihr (buildTaut acc l).1
    rw [aritySum_append, hArAnd]; simp only [vtreeSize]; omega

private theorem padToVtree_aritySum {n : Nat} (u : Vtree n) (acc : List (NNFNode n))
    (idx : Nat) (curVars : Finset (Fin n)) :
    aritySum (padToVtree acc u idx curVars).1 ≤ aritySum acc + 8 * vtreeSize u := by
  have hArAnd : ∀ a b : Nat, aritySum [(NNFNode.andNode [a, b] : NNFNode n)] = 2 := fun _ _ => by
    simp [aritySum, NNFNode.arity]
  induction u generalizing acc idx with
  | leaf w => unfold padToVtree; split <;> exact Nat.le_add_right _ _
  | node vL vR ihl ihr =>
    dsimp only [padToVtree]; split_ifs
    · exact Nat.le_add_right _ _
    · have h1 := ihl acc idx
      have h2 := buildTaut_aritySum (padToVtree acc vL idx curVars).1 vR
      rw [aritySum_append, hArAnd]; simp only [vtreeSize]; omega
    · have h1 := ihr acc idx
      have h2 := buildTaut_aritySum (padToVtree acc vR idx curVars).1 vL
      rw [aritySum_append, hArAnd]; simp only [vtreeSize]; omega

private theorem padChildList_aritySum {n : Nat} (u : Vtree n) (mp : List Nat)
    (nodesG : List (NNFNode n)) (kids : List Nat) (acc : List (NNFNode n)) :
    aritySum (padChildList acc u mp nodesG kids).1 ≤
      aritySum acc + 8 * vtreeSize u * kids.length := by
  induction kids generalizing acc with
  | nil => simp [padChildList]
  | cons c cs ih =>
    dsimp only [padChildList]
    have h1 := padToVtree_aritySum u acc (mp.getD c 0) (varsAt acc (mp.getD c 0))
    have h2 := ih (padToVtree acc u (mp.getD c 0) (varsAt acc (mp.getD c 0))).1
    simp only [List.length_cons, Nat.mul_succ] at h2 ⊢; omega

private def smoothPrefixBound {n : Nat} (T : Vtree n) (nodes : List (NNFNode n)) : Nat → Nat
  | 0 => 0
  | k + 1 => smoothPrefixBound T nodes k +
      4 * vtreeSize T * max 1 (match nodes[k]? with | some nd => nd.arity | none => 0) + 1

private theorem smoothPrefixBound_le {n : Nat} (T : Vtree n) (nodes : List (NNFNode n)) :
    ∀ k ≤ nodes.length,
      smoothPrefixBound T nodes k ≤
        5 * vtreeSize T * ((nodes.take k).length + aritySum (nodes.take k)) := by
  intro k hk
  induction k with
  | zero => simp [smoothPrefixBound, aritySum]
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    have htake : nodes.take (k + 1) = nodes.take k ++ [nodes[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have hgetk : nodes[k]? = some (nodes[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hvt := vtreeSize_pos T
    have hArOne : ∀ nd : NNFNode n, aritySum [nd] = nd.arity := fun _ => by simp [aritySum]
    rw [htake, List.length_append, aritySum_append, hArOne]
    simp only [smoothPrefixBound, hgetk, List.length_cons, List.length_nil]
    have hmax : max 1 (nodes[k]'(by omega)).arity ≤ 1 + (nodes[k]'(by omega)).arity := by omega
    nlinarith

private theorem smoothLoop_spec {n : Nat} {T : Vtree n} {G : NNF n}
    (h : IsStructDDNNF T G) (hNN_G : NoNestedOrNNF G)
    (hnc : ∀ (i : Nat) (b : Bool), G.nodes[i]? ≠ some (NNFNode.const b))
    (hne : ∀ i : Nat, i < G.nodes.length → (varsAt G.nodes i).Nonempty)
    (k : Nat) (hk : k ≤ G.nodes.length) :
    let res := smoothLoop T G k
    res.2.length = k ∧
    res.1.length ≤ smoothPrefixBound T G.nodes k ∧
    aritySum res.1 ≤ 9 * smoothPrefixBound T G.nodes k ∧
    SmoothTableInv T res.1 ∧
    (∀ (i : Nat) (ks : List Nat), res.1[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, res.1[c]? = some (NNFNode.orNode ks')) ∧
    (∀ i : Nat, i < k → ∀ (hi2 : i < res.2.length),
      res.2[i]'hi2 < res.1.length ∧
      varsAt res.1 (res.2[i]'hi2) = (dnodeOf T G i).vars ∧
      (∀ x : Fin n → Bool, evalAt res.1 x (res.2[i]'hi2) = evalAt G.nodes x i) ∧
      ((¬∃ ks : List Nat, G.nodes[i]? = some (NNFNode.orNode ks)) →
        ¬∃ ks : List Nat, res.1[res.2[i]'hi2]? = some (NNFNode.orNode ks))) := by
  have hwf := h.1.1
  induction k with
  | zero =>
    simp only [smoothLoop, smoothPrefixBound, aritySum, List.map_nil, List.sum_nil]
    refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, ?_, fun _ _ hi => (by cases hi), fun _ hi => (by omega)⟩
    refine ⟨fun _ _ hd => (by cases hd), fun _ _ hd => (by cases hd), fun _ _ _ hd => (by cases hd),
      fun _ _ _ hd => (by cases hd), fun _ _ hd => (by cases hd), fun _ _ hd => (by cases hd),
      fun _ _ hd => (by cases hd), fun _ hi => (by simp at hi)⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hLen, hSz, hAr, hInv, hNN, hSpec⟩
    rcases hprev : smoothLoop T G k with ⟨acc0, mp0⟩
    rw [hprev] at hLen hSz hAr hInv hNN hSpec; dsimp only at hLen hSz hAr hInv hNN hSpec
    have hgetk : G.nodes[k]? = some (G.nodes[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hgetD0 : ∀ c (hc : c < k), mp0.getD c 0 = mp0[c]'(by omega) := fun c hc => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < mp0.length)]
    have hmono : ∀ {acc1 ext : List (NNFNode n)} (hExt : acc1 = acc0 ++ ext)
        {idx : Nat} (hLt : idx < acc0.length),
        acc1[idx]? = acc0[idx]? ∧ varsAt acc1 idx = varsAt acc0 idx ∧
        (∀ x, evalAt acc1 x idx = evalAt acc0 x idx) := by
      intro acc1 ext hExt idx hLt; subst hExt
      exact ⟨List.getElem?_append_left hLt, varsAt_append_prefix acc0 _ _ hLt,
        fun x => evalAt_append_prefix acc0 _ x _ hLt⟩
    have liftPrev : ∀ (acc1 ext : List (NNFNode n)) (newIdx : Nat),
        acc1 = acc0 ++ ext → newIdx < acc1.length →
        varsAt acc1 newIdx = (dnodeOf T G k).vars →
        (∀ x, evalAt acc1 x newIdx = evalAt G.nodes x k) →
        ((¬∃ ks : List Nat, G.nodes[k]? = some (NNFNode.orNode ks)) →
          ¬∃ ks : List Nat, acc1[newIdx]? = some (NNFNode.orNode ks)) →
        ∀ i : Nat, i < k + 1 → ∀ (hi2 : i < (mp0 ++ [newIdx]).length),
          (mp0 ++ [newIdx])[i]'hi2 < acc1.length ∧
          varsAt acc1 ((mp0 ++ [newIdx])[i]'hi2) = (dnodeOf T G i).vars ∧
          (∀ x, evalAt acc1 x ((mp0 ++ [newIdx])[i]'hi2) = evalAt G.nodes x i) ∧
          ((¬∃ ks : List Nat, G.nodes[i]? = some (NNFNode.orNode ks)) →
            ¬∃ ks : List Nat, acc1[(mp0 ++ [newIdx])[i]'hi2]? = some (NNFNode.orNode ks)) := by
      intro acc1 ext newIdx hExt hnewLt hnewVars hnewEval hnewNoOr i hi hi2
      by_cases hik : i < k
      · have hgi := hSpec i hik (by omega)
        have hidxEq : (mp0 ++ [newIdx])[i]'hi2 = mp0[i]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hidxEq]
        obtain ⟨hmG, hmV, hmE⟩ := hmono hExt hgi.1
        refine ⟨by rw [hExt, List.length_append]; omega, hmV.trans hgi.2.1,
          fun x => (hmE x).trans (hgi.2.2.1 x), fun hno => ?_⟩
        rw [hmG]; exact hgi.2.2.2 hno
      · have hieq : i = k := by omega
        subst i
        have hidxEq : (mp0 ++ [newIdx])[k]'hi2 = newIdx := by
          simp [List.getElem_append_right (by omega : mp0.length ≤ k), hLen]
        rw [hidxEq]; exact ⟨hnewLt, hnewVars, hnewEval, hnewNoOr⟩
    cases hgk : G.nodes[k]? with
    | none => rw [hgetk] at hgk; cases hgk
    | some nd =>
      have hch := hwf.2 k nd hgk
      cases nd with
      | const b => exact absurd hgk (hnc k b)
      | lit w pos =>
        have hstep : smoothLoop T G (k + 1) = (acc0 ++ [.lit w pos], mp0 ++ [acc0.length]) := by
          simp [smoothLoop, hprev, hgk]
        have hwT : w ∈ T.vars := h.2.2.2.1 k w pos hgk
        have hdSub : (Vtree.leaf w).Subtree T := vtree_leaf_subtree_of_mem h.2.2.1 hwT
        have hdEq : dnodeOf T G k = .leaf w := by
          rw [dnodeOf, varsAt_lit _ hgk]; exact lowestCover_of_subtree_vars h.2.2.1 hdSub
        have hgetNew : (acc0 ++ [NNFNode.lit w pos])[acc0.length]? = some (.lit w pos) := by simp
        have hvarsNew : varsAt (acc0 ++ [NNFNode.lit w pos]) acc0.length = (dnodeOf T G k).vars := by
          rw [varsAt_lit _ hgetNew, hdEq]; rfl
        have hinv1 : SmoothTableInv T (acc0 ++ [.lit w pos]) :=
          hInv.push (.lit w pos) (fun _ hc => by simp [NNFNode.children] at hc)
            (fun _ hk' => by cases hk') (fun _ _ hk' => by cases hk'; exact hwT)
            (fun _ _ hk' => by cases hk') (fun _ hk' => by cases hk')
            (fun _ hk' => by cases hk') (fun _ hk' => by cases hk')
            ⟨.leaf w, hdSub, by rw [hvarsNew, hdEq]⟩
        have hnn1 : ∀ (i : Nat) (ks : List Nat), (acc0 ++ [NNFNode.lit w pos])[i]? = some (.orNode ks) →
            ∀ c ∈ ks, ¬∃ ks' : List Nat, (acc0 ++ [NNFNode.lit w pos])[c]? = some (.orNode ks') := by
          intro i ks hi c hc ⟨ks', hck⟩
          by_cases hlt : i < acc0.length
          · have hcl := hinv1.dag i (.orNode ks) hi c hc
            rw [List.getElem?_append_left hlt] at hi
            rw [List.getElem?_append_left (Nat.lt_trans hcl hlt)] at hck
            exact hNN i ks hi c hc ⟨ks', hck⟩
          · have hieq : i = acc0.length := by
              by_contra hne'; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
            subst i; rw [hgetNew] at hi; cases hi
        have hvt := vtreeSize_pos T
        have hArLit : aritySum [(NNFNode.lit w pos : NNFNode n)] = 0 := by simp [aritySum, NNFNode.arity]
        dsimp only; rw [hstep]
        refine ⟨(by simp [hLen]), (by simp [smoothPrefixBound, hgk, NNFNode.arity]; omega),
          (by rw [aritySum_append, hArLit]; simp only [smoothPrefixBound, hgk, NNFNode.arity]; omega),
          hinv1, hnn1, liftPrev (acc0 ++ [.lit w pos]) [.lit w pos] acc0.length rfl (by simp) hvarsNew
            (fun x => by rw [evalAt_lit _ x hgetNew, evalAt_lit _ x hgk])
            (fun _ ⟨ks, hks⟩ => by rw [hgetNew] at hks; cases hks)⟩
      | andNode kids =>
        rcases h.2.1 k kids hgk with ⟨l, r, rfl⟩
        have hlk : l < k := hch l (List.mem_cons_self ..)
        have hrk : r < k := hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hlSp := hSpec l hlk (by omega)
        have hrSp := hSpec r hrk (by omega)
        have hlD : mp0.getD l 0 = mp0[l]'(by omega) := hgetD0 l hlk
        have hrD : mp0.getD r 0 = mp0[r]'(by omega) := hgetD0 r hrk
        rcases (dnodeOf_props h).2 k l r hgk (hne l (by omega)) (hne r (by omega)) with
          ⟨vL, vR, hsubU, hdEq, hdir⟩
        have huVal := hsubU.isValid h.2.2.1
        have hvLsub : vL.Subtree T := vtree_subtree_left hsubU
        have hvRsub : vR.Subtree T := vtree_subtree_right hsubU
        have hszU : vtreeSize vL + vtreeSize vR + 1 ≤ vtreeSize T := by
          have := vtreeSize_le_of_subtree hsubU; simp only [vtreeSize] at this; omega
        have mkAnd : ∀ {uA uB : Vtree n} (huA : uA.Subtree T) (huB : uB.Subtree T)
            (huv : (Vtree.node uA uB).vars = (dnodeOf T G k).vars)
            (hsplit : ∀ l1 r1 : Nat, ∀ (acc2 : List (NNFNode n)),
              varsAt acc2 l1 = uA.vars → varsAt acc2 r1 = uB.vars →
              ∃ a b : Vtree n, (Vtree.node a b).Subtree T ∧
                ((varsAt acc2 l1 ⊆ a.vars ∧ varsAt acc2 r1 ⊆ b.vars) ∨
                 (varsAt acc2 l1 ⊆ b.vars ∧ varsAt acc2 r1 ⊆ a.vars)))
            (hlSub : (dnodeOf T G l).Subtree uA) (hrSub : (dnodeOf T G r).Subtree uB)
            (extEq : smoothLoop T G (k + 1) =
              let p1 := padToVtree acc0 uA (mp0.getD l 0) (varsAt acc0 (mp0.getD l 0))
              let p2 := padToVtree p1.1 uB (mp0.getD r 0) (varsAt p1.1 (mp0.getD r 0))
              (p2.1 ++ [.andNode [p1.2, p2.2]], mp0 ++ [p2.1.length]))
            (hSzAB : 4 * vtreeSize uA + 4 * vtreeSize uB + 1 ≤
              4 * vtreeSize T * max 1 (NNFNode.andNode [l, r] : NNFNode n).arity + 1)
            (hArAB : 8 * vtreeSize uA + 8 * vtreeSize uB + 2 ≤
              9 * (4 * vtreeSize T * max 1 (NNFNode.andNode [l, r] : NNFNode n).arity + 1)),
            let res := smoothLoop T G (k + 1)
            res.2.length = k + 1 ∧
            res.1.length ≤ smoothPrefixBound T G.nodes (k + 1) ∧
            aritySum res.1 ≤ 9 * smoothPrefixBound T G.nodes (k + 1) ∧
            SmoothTableInv T res.1 ∧
            (∀ (i : Nat) (ks : List Nat), res.1[i]? = some (NNFNode.orNode ks) →
              ∀ c ∈ ks, ¬∃ ks' : List Nat, res.1[c]? = some (NNFNode.orNode ks')) ∧
            (∀ i : Nat, i < k + 1 → ∀ (hi2 : i < res.2.length),
              res.2[i]'hi2 < res.1.length ∧
              varsAt res.1 (res.2[i]'hi2) = (dnodeOf T G i).vars ∧
              (∀ x : Fin n → Bool, evalAt res.1 x (res.2[i]'hi2) = evalAt G.nodes x i) ∧
              ((¬∃ ks : List Nat, G.nodes[i]? = some (NNFNode.orNode ks)) →
                ¬∃ ks : List Nat, res.1[res.2[i]'hi2]? = some (NNFNode.orNode ks))) := by
          intro uA uB huA huB huv hsplit hlSub hrSub extEq hSzAB hArAB
          rcases padToVtree_spec h.2.2.1 uA huA acc0 hInv hNN (mp0.getD l 0) (hlD ▸ hlSp.1)
              (varsAt acc0 (mp0.getD l 0)) rfl hlSub (hlD ▸ hlSp.2.1) with
            ⟨⟨e1, he1⟩, hsz1, hr1, hinv1, hv1, hev1, hnn1, _⟩
          rcases hp1 : padToVtree acc0 uA (mp0.getD l 0) (varsAt acc0 (mp0.getD l 0)) with ⟨acc1, lPad⟩
          rw [hp1] at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1; dsimp only at he1 hsz1 hr1 hinv1 hv1 hev1 hnn1
          have hr1Lt : mp0.getD r 0 < acc1.length := by rw [he1, List.length_append, hrD]; omega
          have hr1V : varsAt acc1 (mp0.getD r 0) = (dnodeOf T G r).vars := by
            rw [he1, varsAt_append_prefix acc0 e1 _ (hrD ▸ hrSp.1), hrD]; exact hrSp.2.1
          rcases padToVtree_spec h.2.2.1 uB huB acc1 hinv1 hnn1 (mp0.getD r 0) hr1Lt
              (varsAt acc1 (mp0.getD r 0)) rfl hrSub hr1V with
            ⟨⟨e2, he2⟩, hsz2, hr2, hinv2, hv2, hev2, hnn2, _⟩
          rcases hp2 : padToVtree acc1 uB (mp0.getD r 0) (varsAt acc1 (mp0.getD r 0)) with ⟨acc2, rPad⟩
          rw [hp2] at he2 hsz2 hr2 hinv2 hv2 hev2 hnn2; dsimp only at he2 hsz2 hr2 hinv2 hv2 hev2 hnn2
          have hl2Lt : lPad < acc2.length := by rw [he2, List.length_append]; omega
          have hl2V : varsAt acc2 lPad = uA.vars := by
            rw [he2, varsAt_append_prefix acc1 e2 lPad hr1]; exact hv1
          have hch3 : ∀ c ∈ ([lPad, rPad] : List Nat), c < acc2.length := fun c hc => by
            simp at hc; rcases hc with rfl | rfl <;> omega
          set acc3 := acc2 ++ [NNFNode.andNode [lPad, rPad]]
          have hget3 : acc3[acc2.length]? = some (.andNode [lPad, rPad]) := by simp [acc3]
          have hvars3 : varsAt acc3 acc2.length = (dnodeOf T G k).vars := by
            rw [varsAt_andNode hget3 hch3, ← huv, Vtree.vars]
            simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
            rw [varsAt_append_prefix acc2 _ lPad hl2Lt, hl2V,
              varsAt_append_prefix acc2 _ rPad hr2, hv2]
          have hinv3 : SmoothTableInv T acc3 :=
            hinv2.push (.andNode [lPad, rPad]) hch3 (fun _ hk' => by cases hk'; exact ⟨lPad, rPad, rfl⟩)
              (fun _ _ hk' => by cases hk')
              (fun l1 r1 hk' => by cases hk'; exact hsplit lPad rPad acc2 hl2V hv2)
              (fun _ hk' => by cases hk') (fun _ hk' => by cases hk') (fun _ hk' => by cases hk')
              ⟨dnodeOf T G k, (dnodeOf_props h).1 k (hne k (by omega)) |>.1, hvars3⟩
          have hnn3 : ∀ (i : Nat) (ks : List Nat), acc3[i]? = some (.orNode ks) →
              ∀ c ∈ ks, ¬∃ ks' : List Nat, acc3[c]? = some (.orNode ks') := by
            intro i ks hi c hc ⟨ks', hck⟩
            by_cases hlt : i < acc2.length
            · have hcl := hinv3.dag i (.orNode ks) hi c hc
              rw [List.getElem?_append_left hlt] at hi
              rw [List.getElem?_append_left (Nat.lt_trans hcl hlt)] at hck
              exact hnn2 i ks hi c hc ⟨ks', hck⟩
            · have hieq : i = acc2.length := by
                by_contra hne'; rw [List.getElem?_eq_none (by simp [acc3]; omega)] at hi; cases hi
              subst i; rw [hget3] at hi; cases hi
          have har1 := padToVtree_aritySum uA acc0 (mp0.getD l 0) (varsAt acc0 (mp0.getD l 0))
          have har2 := padToVtree_aritySum uB acc1 (mp0.getD r 0) (varsAt acc1 (mp0.getD r 0))
          rw [hp1] at har1; rw [hp2] at har2; dsimp only at har1 har2
          have hArAnd3 : aritySum [(NNFNode.andNode [lPad, rPad] : NNFNode n)] = 2 := by
            simp [aritySum, NNFNode.arity]
          have hstep : smoothLoop T G (k + 1) = (acc3, mp0 ++ [acc2.length]) := by
            rw [extEq, hp1]; dsimp only; rw [hp2]
          dsimp only; rw [hstep]
          refine ⟨(by simp [hLen]),
            (by simp only [acc3, List.length_append, List.length_cons, List.length_nil,
              smoothPrefixBound, hgk]; omega),
            (by rw [show acc3 = acc2 ++ [NNFNode.andNode [lPad, rPad]] from rfl,
                aritySum_append, hArAnd3]
                simp only [smoothPrefixBound, hgk]; omega),
            hinv3, hnn3, liftPrev acc3 (e1 ++ e2 ++ [.andNode [lPad, rPad]]) acc2.length
              (by simp [acc3, he2, he1, List.append_assoc]) (by simp [acc3]) hvars3
              (fun x => by
                rw [evalAt_andNode hget3 hch3, evalAt_andNode hgk hch]
                simp only [List.all_cons, List.all_nil, Bool.and_true]
                rw [evalAt_append_prefix acc2 _ x lPad hl2Lt, he2,
                  evalAt_append_prefix acc1 _ x lPad hr1, hev1 x, hlD, hlSp.2.2.1 x,
                  evalAt_append_prefix acc2 _ x rPad hr2, hev2 x, he1,
                  evalAt_append_prefix acc0 _ x (mp0.getD r 0) (hrD ▸ hrSp.1), hrD, hrSp.2.2.1 x])
              (fun _ ⟨ks, hks⟩ => by rw [hget3] at hks; cases hks)⟩
        rcases hdir with ⟨hlV, hrV⟩ | ⟨hlV, hrV⟩
        · have hlSub := ((T.lowestCover_spec h.2.2.1 (varsAt G.nodes l) (hne l (by omega))
            (hlV.trans hvLsub.vars_subset)).2.2.2 vL hvLsub).1 hlV
          have hrSub := ((T.lowestCover_spec h.2.2.1 (varsAt G.nodes r) (hne r (by omega))
            (hrV.trans hvRsub.vars_subset)).2.2.2 vR hvRsub).1 hrV
          have hif : varsAt acc0 (mp0.getD l 0) ⊆ vL.vars := by
            rw [hlD, hlSp.2.1]; exact hlSub.vars_subset
          exact mkAnd hvLsub hvRsub (by rw [hdEq])
            (fun _ _ _ h1 h2 => ⟨vL, vR, hsubU, Or.inl ⟨h1.subset, h2.subset⟩⟩)
            hlSub hrSub
            (by dsimp only [smoothLoop]; rw [hprev, hgk]; dsimp only; rw [hdEq]; dsimp only
                simp only [hif, ↓reduceIte])
            (by simp [NNFNode.arity]; omega) (by simp [NNFNode.arity]; omega)
        · have hlSub := ((T.lowestCover_spec h.2.2.1 (varsAt G.nodes l) (hne l (by omega))
            (hlV.trans hvRsub.vars_subset)).2.2.2 vR hvRsub).1 hlV
          have hrSub := ((T.lowestCover_spec h.2.2.1 (varsAt G.nodes r) (hne r (by omega))
            (hrV.trans hvLsub.vars_subset)).2.2.2 vL hvLsub).1 hrV
          have hif : ¬(varsAt acc0 (mp0.getD l 0) ⊆ vL.vars) := fun hsubL => by
            rcases hne l (by omega) with ⟨w, hw⟩
            have hwl : w ∈ (dnodeOf T G l).vars :=
              (dnodeOf_props h).1 l (hne l (by omega)) |>.2 hw
            exact Finset.disjoint_left.1 huVal.2.2 (hsubL (by rw [hlD, hlSp.2.1]; exact hwl))
              (hlSub.vars_subset hwl)
          exact mkAnd hvRsub hvLsub (by rw [hdEq, Vtree.vars, Vtree.vars, Finset.union_comm])
            (fun _ _ _ h1 h2 => ⟨vL, vR, hsubU, Or.inr ⟨h1.subset, h2.subset⟩⟩)
            hlSub hrSub
            (by dsimp only [smoothLoop]; rw [hprev, hgk]; dsimp only; rw [hdEq]; dsimp only
                simp only [hif, ↓reduceIte])
            (by simp [NNFNode.arity]; omega) (by simp [NNFNode.arity]; omega)
      | orNode kids =>
        set u := dnodeOf T G k
        have huProps := (dnodeOf_props h).1 k (hne k (by omega))
        have hkidsVars := varsAt_orNode hgk hch
        have hkne : kids ≠ [] := fun hkNil => by
          subst hkNil; obtain ⟨w, hw⟩ := hne k (by omega)
          simp [hkidsVars, unionFinsets] at hw
        have hkOk : ∀ c ∈ kids, mp0.getD c 0 < acc0.length ∧
            (dnodeOf T G c).Subtree u ∧ varsAt acc0 (mp0.getD c 0) = (dnodeOf T G c).vars ∧
            ∀ x : Fin n → Bool, evalAt acc0 x (mp0.getD c 0) = evalAt G.nodes x c := by
          intro c hc
          have hck : c < k := hch c hc
          have hsp := hSpec c hck (by omega)
          have hcd := hgetD0 c hck
          have hcSubV : varsAt G.nodes c ⊆ u.vars := fun w hw =>
            huProps.2 (hkidsVars ▸ (mem_unionFinsets kids (varsAt G.nodes) w).2 ⟨c, hc, hw⟩)
          have hcu : (dnodeOf T G c).Subtree u :=
            ((T.lowestCover_spec h.2.2.1 (varsAt G.nodes c) (hne c (by omega))
              (hcSubV.trans huProps.1.vars_subset)).2.2.2 u huProps.1).1 hcSubV
          exact ⟨hcd ▸ hsp.1, hcu, hcd ▸ hsp.2.1, fun x => hcd ▸ hsp.2.2.1 x⟩
        rcases padChildList_spec h u huProps.1 mp0 acc0 hInv hNN kids hkOk with
          ⟨⟨e1, he1⟩, hsz1, hlen1, hinv1, hnn1, hmem1, hev1, hnoOr1⟩
        rcases hp : padChildList acc0 u mp0 G.nodes kids with ⟨acc1, kidsPad⟩
        rw [hp] at he1 hsz1 hlen1 hinv1 hnn1 hmem1 hev1 hnoOr1
        dsimp only at he1 hsz1 hlen1 hinv1 hnn1 hmem1 hev1 hnoOr1
        have hkPne : kidsPad ≠ [] := fun hpNil => by rw [hpNil] at hlen1; cases kids <;> simp at hkne hlen1
        have hch2 : ∀ c ∈ kidsPad, c < acc1.length := fun c hc => (hmem1 c hc).1
        set acc2 := acc1 ++ [NNFNode.orNode kidsPad]
        have hget2 : acc2[acc1.length]? = some (.orNode kidsPad) := by simp [acc2]
        have hvars2 : varsAt acc2 acc1.length = u.vars := by
          rw [varsAt_orNode hget2 hch2]
          apply Finset.Subset.antisymm
          · intro w hw; rcases (mem_unionFinsets kidsPad (varsAt acc2) w).1 hw with ⟨cP, hcP, hwS⟩
            rw [varsAt_append_prefix acc1 _ cP (hmem1 cP hcP).1, (hmem1 cP hcP).2] at hwS; exact hwS
          · intro w hw
            rcases List.exists_mem_of_ne_nil kidsPad hkPne with ⟨c0, hc0⟩
            exact (mem_unionFinsets kidsPad (varsAt acc2) w).2 ⟨c0, hc0, by
              rw [varsAt_append_prefix acc1 _ c0 (hmem1 c0 hc0).1, (hmem1 c0 hc0).2]; exact hw⟩
        have hdet2 : ∀ (p q : Fin kidsPad.length), p.val < q.val →
            ∀ x : Fin n → Bool, ¬(evalAt acc1 x kidsPad[p] = true ∧ evalAt acc1 x kidsPad[q] = true) := by
          intro p q hpq x ⟨hpT, hqT⟩
          have hpK := hev1 ⟨p.val, by omega⟩ p.isLt x
          have hqK := hev1 ⟨q.val, by omega⟩ q.isLt x
          change evalAt acc1 x kidsPad[p.val] = evalAt G.nodes x kids[p.val] at hpK
          change evalAt acc1 x kidsPad[q.val] = evalAt G.nodes x kids[q.val] at hqK
          exact h.1.2.2 k kids hgk ⟨p.val, by omega⟩ ⟨q.val, by omega⟩ hpq x ⟨hpK ▸ hpT, hqK ▸ hqT⟩
        have hinv2 : SmoothTableInv T acc2 :=
          hinv1.push (.orNode kidsPad) hch2 (fun _ hk' => by cases hk')
            (fun _ _ hk' => by cases hk') (fun _ _ hk' => by cases hk')
            (fun ks hk' p q hpq x => by cases hk'; exact hdet2 p q hpq x)
            (fun ks hk' c hc => by cases hk'; rw [hvars2]; exact (hmem1 c hc).2)
            (fun _ hk' => by cases hk') ⟨u, huProps.1, hvars2⟩
        have hnoKids : ∀ cPad ∈ kidsPad, ¬∃ ks' : List Nat, acc1[cPad]? = some (.orNode ks') :=
          hnoOr1 (fun c hc => by
            have hck : c < k := hch c hc
            rw [hgetD0 c hck]
            exact (hSpec c hck (by omega)).2.2.2 (hNN_G k kids hgk c hc))
        have hnn2 : ∀ (i : Nat) (ks : List Nat), acc2[i]? = some (.orNode ks) →
            ∀ c ∈ ks, ¬∃ ks' : List Nat, acc2[c]? = some (.orNode ks') := by
          intro i ks hi c hc ⟨ks', hck⟩
          by_cases hlt : i < acc1.length
          · have hcl := hinv2.dag i (.orNode ks) hi c hc
            rw [List.getElem?_append_left hlt] at hi
            rw [List.getElem?_append_left (Nat.lt_trans hcl hlt)] at hck
            exact hnn1 i ks hi c hc ⟨ks', hck⟩
          · have hieq : i = acc1.length := by
              by_contra hne'; rw [List.getElem?_eq_none (by simp [acc2]; omega)] at hi; cases hi
            subst i; rw [hget2, Option.some.injEq, NNFNode.orNode.injEq] at hi; subst hi
            rw [List.getElem?_append_left (hmem1 c hc).1] at hck
            exact hnoKids c hc ⟨ks', hck⟩
        have har1 := padChildList_aritySum u mp0 G.nodes kids acc0
        rw [hp] at har1; dsimp only at har1
        have hvt := vtreeSize_pos T
        have huLe : vtreeSize u ≤ vtreeSize T := vtreeSize_le_of_subtree huProps.1
        have hm4 : 4 * vtreeSize u * kids.length ≤ 4 * vtreeSize T * max 1 kids.length :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 huLe) (le_max_right 1 kids.length)
        have hm8 : 8 * vtreeSize u * kids.length ≤ 8 * vtreeSize T * max 1 kids.length :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 huLe) (le_max_right 1 kids.length)
        have hArOr : aritySum [(NNFNode.orNode kidsPad : NNFNode n)] = kids.length := by
          simp [aritySum, NNFNode.arity, hlen1]
        have hstep : smoothLoop T G (k + 1) = (acc2, mp0 ++ [acc1.length]) := by
          simp [smoothLoop, hprev, hgk, u, hp, acc2]
        dsimp only; rw [hstep]
        refine ⟨(by simp [hLen]),
          (by simp only [acc2, List.length_append, List.length_cons, List.length_nil,
            smoothPrefixBound, hgk, NNFNode.arity]; omega),
          (by rw [show acc2 = acc1 ++ [NNFNode.orNode kidsPad] from rfl, aritySum_append, hArOr]
              simp only [smoothPrefixBound, hgk, NNFNode.arity]
              have hkMax : kids.length ≤ vtreeSize T * max 1 kids.length :=
                Nat.le_trans (le_max_right 1 kids.length) (Nat.le_mul_of_pos_left _ hvt)
              set q := vtreeSize T * max 1 kids.length
              have hm8q : aritySum acc1 ≤ aritySum acc0 + 8 * q := by
                refine har1.trans (Nat.add_le_add_left ?_ _)
                dsimp [q]; rw [← Nat.mul_assoc]; exact hm8
              rw [Nat.mul_assoc 4 (vtreeSize T)]
              change aritySum acc1 + kids.length ≤
                9 * (smoothPrefixBound T G.nodes k + 4 * q + 1)
              omega),
          hinv2, hnn2, liftPrev acc2 (e1 ++ [.orNode kidsPad]) acc1.length
            (by simp [acc2, he1, List.append_assoc]) (by simp [acc2]) hvars2
            (fun x => by
              rw [evalAt_orNode hget2 hch2, evalAt_orNode hgk hch]
              apply Bool.eq_iff_iff.2; simp only [List.any_eq_true]
              constructor
              · rintro ⟨cP, hcP, hEv⟩
                rcases List.mem_iff_getElem.1 hcP with ⟨j, hj, rfl⟩
                have hej := hev1 ⟨j, by omega⟩ hj x
                rw [evalAt_append_prefix acc1 _ x kidsPad[j] (hmem1 _ hcP).1] at hEv
                exact ⟨kids[j]'(by omega), List.getElem_mem (by omega), hej ▸ hEv⟩
              · rintro ⟨c, hc, hEv⟩
                rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩
                have hej := hev1 ⟨j, hj⟩ (by omega) x
                refine ⟨kidsPad[j]'(by omega), List.getElem_mem (by omega), ?_⟩
                rw [evalAt_append_prefix acc1 _ x _ (hmem1 _ (List.getElem_mem (by omega))).1]
                exact hej.trans hEv)
            (fun hno => absurd ⟨kids, hgk⟩ hno)⟩

private theorem isStructDDNNF_of_smoothTableInv {n : Nat} {T : Vtree n} (hT : T.IsValid)
    {G : NNF n} (hG : G.root < G.nodes.length) (hinv : SmoothTableInv T G.nodes) :
    IsStructDDNNF T G := by
  have hbin : BinaryAndNNF G := hinv.bin
  have hresp : RespectsVtree T G := ⟨hT, hinv.litIn, hinv.andSub⟩
  exact ⟨⟨⟨hG, hinv.dag⟩, isDecomposable_of_respectsVtree hbin hresp, hinv.det⟩, hbin, hresp⟩

/-- **Vtree-Complete Smoothing Theorem (`Lemma 2` / `[BF21-BUG-A]`):** compiles any non-constant
`IsStructDDNNF T G` satisfying `NoNestedOrNNF G` and nonempty vertex supports into an
`IsVtreeCompleteSmooth T` and `NoNestedOrNNF` DAG `G'` preserving semantics identically, with
`G'.size ≤ 9 * vtreeSize T * (G.edgeSize + 1)` and
`G'.edgeSize ≤ 50 * vtreeSize T * (G.edgeSize + 1)`. -/
theorem smoothStructDDNNF_spec {n : Nat} {T : Vtree n} {G : NNF n}
    (h : IsStructDDNNF T G) (hNN : NoNestedOrNNF G)
    (hnc : ∀ (i : Nat) (b : Bool), G.nodes[i]? ≠ some (NNFNode.const b))
    (hne : ∀ i : Nat, i < G.nodes.length → (varsAt G.nodes i).Nonempty) :
    let G' := smoothStructDDNNF T G
    IsVtreeCompleteSmooth T G' ∧ NoNestedOrNNF G' ∧
    G'.size ≤ 9 * vtreeSize T * (G.edgeSize + 1) ∧
    G'.edgeSize ≤ 50 * vtreeSize T * (G.edgeSize + 1) ∧
    (∀ x : Fin n → Bool, evalNNF G' x = evalNNF G x) ∧
    (∀ (i : Nat) (b : Bool), G'.nodes[i]? ≠ some (NNFNode.const b)) := by
  have hloop := smoothLoop_spec h hNN hnc hne G.nodes.length (Nat.le_refl _)
  rcases hresL : smoothLoop T G G.nodes.length with ⟨acc, mp⟩
  rw [hresL] at hloop; dsimp only at hloop
  rcases hloop with ⟨hmpLen, hSz, hAr, hInv, hNN1, hSpec⟩
  have hrootLt : G.root < G.nodes.length := h.1.1.1
  have hrSp := hSpec G.root hrootLt (by omega)
  have hrD : mp.getD G.root 0 = mp[G.root]'(by omega) := by
    simp only [List.getD, List.getElem?_eq_getElem (by omega : G.root < mp.length), Option.getD_some]
  have hrSub : (dnodeOf T G G.root).Subtree T := (dnodeOf_props h).1 G.root (hne G.root hrootLt) |>.1
  have hpad := padToVtree_spec h.2.2.1 T (Vtree.Subtree.refl T) acc hInv hNN1 (mp.getD G.root 0)
    (hrD ▸ hrSp.1) (varsAt acc (mp.getD G.root 0)) rfl hrSub (hrD ▸ hrSp.2.1)
  rcases hresP : padToVtree acc T (mp.getD G.root 0) (varsAt acc (mp.getD G.root 0)) with ⟨acc', rPad⟩
  rw [hresP] at hpad; dsimp only at hpad
  rcases hpad with ⟨⟨_, _⟩, hszP, hrLt, hinvP, hvP, hevP, hnnP, _⟩
  have harP := padToVtree_aritySum T acc (mp.getD G.root 0) (varsAt acc (mp.getD G.root 0))
  rw [hresP] at harP; dsimp only at harP
  have hpreSt : IsStructDDNNF T ⟨acc', rPad⟩ := isStructDDNNF_of_smoothTableInv h.2.2.1 hrLt hinvP
  have hpreSm : IsSmooth ⟨acc', rPad⟩ := fun i kids hi c hc => hinvP.smooth i kids hi c hc
  have hcomp := compactReachableNNF_spec hpreSt
  have hG'eq : smoothStructDDNNF T G = compactReachableNNF ⟨acc', rPad⟩ := by
    unfold smoothStructDDNNF; rw [hresL]; dsimp only; rw [hresP]
  dsimp only; rw [hG'eq]
  rcases hcomp with ⟨hSt', hReach', hSz', hEdge', hSm', hEv', hVars', hOrig, hMp⟩
  have hG'Sm : IsSmooth (compactReachableNNF ⟨acc', rPad⟩) := hSm' hpreSm
  have hVtExact' : ∀ i : Nat, i < (compactReachableNNF ⟨acc', rPad⟩).nodes.length →
      varsAt (compactReachableNNF ⟨acc', rPad⟩).nodes i =
        (dnodeOf T (compactReachableNNF ⟨acc', rPad⟩) i).vars := by
    intro i hi
    rcases hOrig i hi with ⟨orig, horigLt, _, _, hVeq, _⟩
    rcases hinvP.vtreeExact orig horigLt with ⟨v, hvSub, hvEq⟩
    have hvi : varsAt (compactReachableNNF ⟨acc', rPad⟩).nodes i = v.vars := hVeq.trans hvEq
    rw [dnodeOf, hvi, lowestCover_of_subtree_vars h.2.2.1 hvSub]
  have hRootVars : varsAt (compactReachableNNF ⟨acc', rPad⟩).nodes
      (compactReachableNNF ⟨acc', rPad⟩).root = T.vars := by
    change varsNNF (compactReachableNNF ⟨acc', rPad⟩) = T.vars
    rw [hVars']; exact hvP
  have hNN' : NoNestedOrNNF (compactReachableNNF ⟨acc', rPad⟩) := by
    intro i kids hi c hc ⟨ks', hck⟩
    have hiLt : i < (compactReachableNNF ⟨acc', rPad⟩).nodes.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
    rcases hOrig i hiLt with ⟨orig, horigLt, horigR, _, _, hMap⟩
    rw [hMap] at hi
    cases hgo : acc'[orig]? with
    | none => rw [hgo] at hi; cases hi
    | some nd =>
      rw [hgo, Option.map_some, Option.some.injEq] at hi
      cases nd with
      | const _ | lit _ _ | andNode _ => simp [remapNNFNode] at hi
      | orNode ksOrig =>
        simp only [remapNNFNode, NNFNode.orNode.injEq] at hi; subst hi
        rcases List.mem_map.1 hc with ⟨c0, hc0, rfl⟩
        have hc0Lt : c0 < acc'.length :=
          Nat.lt_trans (hinvP.dag orig (.orNode ksOrig) hgo c0 hc0) horigLt
        have hc0R : c0 ∈ nnfReachableFrom acc' rPad :=
          nnfReachableFrom_child acc' rPad orig horigR (.orNode ksOrig) hgo c0 hc0
            (hinvP.dag orig (.orNode ksOrig) hgo c0 hc0)
        have hc0Mp := (hMp c0 hc0Lt hc0R).2
        dsimp only at hc0Mp; rw [hc0Mp] at hck
        cases hgc0 : acc'[c0]? with
        | none => rw [hgc0] at hck; cases hck
        | some nd0 =>
          rw [hgc0, Option.map_some, Option.some.injEq] at hck
          cases nd0 with
          | const _ | lit _ _ | andNode _ => simp [remapNNFNode] at hck
          | orNode ksOrig' => exact hnnP orig ksOrig hgo c0 hc0 ⟨ksOrig', hgc0⟩
  have hnc' : ∀ (i : Nat) (b : Bool),
      (compactReachableNNF ⟨acc', rPad⟩).nodes[i]? ≠ some (NNFNode.const b) := by
    intro i b hi
    have hiLt : i < (compactReachableNNF ⟨acc', rPad⟩).nodes.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
    rcases hOrig i hiLt with ⟨orig, _, _, _, _, hMap⟩
    rw [hMap] at hi
    cases hgo : acc'[orig]? with
    | none => rw [hgo] at hi; cases hi
    | some nd =>
      rw [hgo, Option.map_some, Option.some.injEq] at hi
      cases nd with
      | const b' => exact hinvP.noConst orig b' hgo
      | lit _ _ | andNode _ | orNode _ => simp [remapNNFNode] at hi
  have hb := smoothPrefixBound_le T G.nodes G.nodes.length (Nat.le_refl _)
  rw [List.take_length] at hb
  have hvt := vtreeSize_pos T
  have hEdgePre : (⟨acc', rPad⟩ : NNF n).edgeSize ≤ 50 * vtreeSize T * (G.edgeSize + 1) := by
    change acc'.length + aritySum acc' ≤ 50 * vtreeSize T * (G.edgeSize + 1)
    change smoothPrefixBound T G.nodes G.nodes.length ≤ 5 * vtreeSize T * G.edgeSize at hb
    nlinarith
  refine ⟨⟨hSt', hG'Sm, hReach', hRootVars, hVtExact'⟩, hNN', ?_, ?_, fun x => ?_, hnc'⟩
  · change acc'.length ≤ _ at hszP
    change smoothPrefixBound T G.nodes G.nodes.length ≤ 5 * vtreeSize T * G.edgeSize at hb
    have hmul : 5 * vtreeSize T * G.edgeSize + 4 * vtreeSize T ≤ 9 * vtreeSize T * (G.edgeSize + 1) := by
      nlinarith
    exact hSz'.trans (by change acc'.length ≤ _; omega)
  · exact hEdge'.trans hEdgePre
  · rw [hEv' x]; change evalAt acc' x rPad = evalAt G.nodes x G.root
    rw [hevP x, hrD, hrSp.2.2.1 x]

/-! ## Section 1b: Satisfiability Preservation (`AllSatNNF`) of `smoothStructDDNNF` -/

private def TableAllSat {n : Nat} (acc : List (NNFNode n)) : Prop :=
  ∀ i : Nat, i < acc.length → ∃ x : Fin n → Bool, evalAt acc x i = true

private theorem TableAllSat.push {n : Nat} {acc : List (NNFNode n)} (h : TableAllSat acc)
    (nd : NNFNode n) (hsat : ∃ x : Fin n → Bool, evalAt (acc ++ [nd]) x acc.length = true) :
    TableAllSat (acc ++ [nd]) := by
  intro i hi
  by_cases hlt : i < acc.length
  · rcases h i hlt with ⟨x, hx⟩
    exact ⟨x, by rw [evalAt_append_prefix acc [nd] x i hlt]; exact hx⟩
  · have hieq : i = acc.length := by simp at hi; omega
    subst hieq; exact hsat

private theorem buildTaut_allSat {n : Nat} {T : Vtree n} (hT : T.IsValid)
    (v : Vtree n) (hv : v.Subtree T) (acc : List (NNFNode n)) (hinv : SmoothTableInv T acc)
    (hNoNest : ∀ (i : Nat) (ks : List Nat), acc[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, acc[c]? = some (NNFNode.orNode ks'))
    (hsat : TableAllSat acc) :
    TableAllSat (buildTaut acc v).1 := by
  induction v generalizing acc with
  | leaf w =>
    set i0 := acc.length; set acc1 := acc ++ [NNFNode.lit w false]
    set acc2 := acc1 ++ [NNFNode.lit w true]; set acc3 := acc2 ++ [NNFNode.orNode [i0, i0 + 1]]
    have hs1 : TableAllSat acc1 := hsat.push (.lit w false)
      ⟨fun _ => false, by rw [evalAt_lit _ _ (by simp [acc1, i0] : acc1[i0]? = some (.lit w false))]; rfl⟩
    have hs2 : TableAllSat acc2 := hs1.push (.lit w true)
      ⟨fun _ => true, by rw [evalAt_lit _ _ (by simp [acc2] : acc2[acc1.length]? = some (.lit w true))]; rfl⟩
    have hch3 : ∀ c ∈ ([i0, i0 + 1] : List Nat), c < acc2.length := fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> simp [acc2, acc1, i0]
    have hs3 : TableAllSat acc3 := hs2.push (.orNode [i0, i0 + 1]) ⟨fun _ => false, by
      rw [evalAt_orNode (by simp [acc3] : acc3[acc2.length]? = some (.orNode [i0, i0 + 1])) hch3]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [evalAt_append_prefix acc2 _ _ i0 (by simp [acc2, acc1, i0]),
        evalAt_lit _ _ (by simp [acc2, acc1, i0] : acc2[i0]? = some (.lit w false))]
      rfl⟩
    rw [show (buildTaut acc (.leaf w)).1 = acc3 from by simp [buildTaut, acc3, acc2, acc1, i0, List.append_assoc]]
    exact hs3
  | node l r ihl ihr =>
    have hvL := vtree_subtree_left hv; have hvR := vtree_subtree_right hv
    have hsp1 := buildTaut_spec hT l hvL acc hinv hNoNest
    have hsat1 := ihl hvL acc hinv hNoNest hsat
    rcases hbt1 : buildTaut acc l with ⟨acc1, rL⟩
    rw [hbt1] at hsp1 hsat1; dsimp only at hsp1 hsat1
    rcases hsp1 with ⟨_, _, hr1, hinv1, _, hev1, hnn1⟩
    have hsp2 := buildTaut_spec hT r hvR acc1 hinv1 hnn1
    have hsat2 := ihr hvR acc1 hinv1 hnn1 hsat1
    rcases hbt2 : buildTaut acc1 r with ⟨acc2, rR⟩
    rw [hbt2] at hsp2 hsat2; dsimp only at hsp2 hsat2
    rcases hsp2 with ⟨⟨e2, he2⟩, _, hr2, _, _, hev2, _⟩
    have hr1Lt : rL < acc2.length := by rw [he2, List.length_append]; omega
    have hch : ∀ c ∈ ([rL, rR] : List Nat), c < acc2.length := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> omega
    have hs3 : TableAllSat (acc2 ++ [NNFNode.andNode [rL, rR]]) := hsat2.push (.andNode [rL, rR]) ⟨fun _ => false, by
      rw [evalAt_andNode (by simp : (acc2 ++ [NNFNode.andNode [rL, rR]])[acc2.length]? =
        some (.andNode [rL, rR])) hch]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [evalAt_append_prefix acc2 _ _ rL hr1Lt, evalAt_append_prefix acc2 _ _ rR hr2, hev2 _,
        he2, evalAt_append_prefix acc1 e2 _ rL hr1, hev1 _]
      rfl⟩
    rw [show (buildTaut acc (.node l r)).1 = acc2 ++ [.andNode [rL, rR]] from by simp [buildTaut, hbt1, hbt2]]
    exact hs3

private theorem padToVtree_allSat {n : Nat} {T : Vtree n} (hT : T.IsValid)
    (u : Vtree n) (hu : u.Subtree T) (acc : List (NNFNode n)) (hinv : SmoothTableInv T acc)
    (hNoNest : ∀ (i : Nat) (ks : List Nat), acc[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, acc[c]? = some (NNFNode.orNode ks'))
    (hsat : TableAllSat acc) (idx : Nat) (hidx : idx < acc.length)
    (curVars : Finset (Fin n)) (hcur : varsAt acc idx = curVars)
    {d : Vtree n} (hdSub : d.Subtree u) (hdVars : curVars = d.vars)
    (hxSat : ∃ x : Fin n → Bool, evalAt acc x idx = true) :
    TableAllSat (padToVtree acc u idx curVars).1 := by
  induction u generalizing acc idx with
  | leaf w =>
    simp only [Vtree.Subtree] at hdSub; subst hdSub
    have hsubV : (Vtree.leaf w).vars ⊆ curVars := by rw [hdVars]
    simpa [padToVtree, hsubV] using hsat
  | node vL vR ihl ihr =>
    by_cases hfull : (Vtree.node vL vR).vars ⊆ curVars
    · simpa [padToVtree, hfull] using hsat
    · have hvL := vtree_subtree_left hu
      have hvR := vtree_subtree_right hu
      have huVal := hu.isValid hT
      have hnotEq : d ≠ .node vL vR := fun heq => hfull (by rw [hdVars, heq])
      have hpadBranch : ∀ {uA uB : Vtree n} (huA : uA.Subtree T) (huB : uB.Subtree T)
          (hdA : d.Subtree uA) (ihA : TableAllSat (padToVtree acc uA idx curVars).1)
          (mkAnd : Nat → Nat → NNFNode n)
          (heval : ∀ (a2 : List (NNFNode n)) (l r : Nat) (xw : Fin n → Bool),
            l < a2.length → r < a2.length → evalAt a2 xw l = true → evalAt a2 xw r = true →
            evalAt (a2 ++ [mkAnd l r]) xw a2.length = true)
          (hstep : (padToVtree acc (.node vL vR) idx curVars).1 =
            let p1 := padToVtree acc uA idx curVars
            let p2 := buildTaut p1.1 uB
            p2.1 ++ [mkAnd p1.2 p2.2]),
          TableAllSat (padToVtree acc (.node vL vR) idx curVars).1 := by
        intro uA uB huA huB hdA ihA mkAnd heval hstep
        rcases padToVtree_spec hT uA huA acc hinv hNoNest idx hidx curVars hcur hdA hdVars with
          ⟨_, _, hr1, hinv1, _, hev1, hnn1, _⟩
        rcases hpad : padToVtree acc uA idx curVars with ⟨acc1, aIdx⟩
        rw [hpad] at hr1 hinv1 hev1 hnn1 ihA; dsimp only at hr1 hinv1 hev1 hnn1 ihA
        rcases buildTaut_spec hT uB huB acc1 hinv1 hnn1 with ⟨⟨e2, he2⟩, _, hr2, _, _, hev2, _⟩
        have hsat2 := buildTaut_allSat hT uB huB acc1 hinv1 hnn1 ihA
        rcases hbt : buildTaut acc1 uB with ⟨acc2, bTaut⟩
        rw [hbt] at he2 hr2 hev2 hsat2; dsimp only at he2 hr2 hev2 hsat2
        have haLt : aIdx < acc2.length := by rw [he2, List.length_append]; omega
        rcases hxSat with ⟨xw, hxw⟩
        rw [hstep, hpad]; dsimp only; rw [hbt]
        exact hsat2.push (mkAnd aIdx bTaut) ⟨xw, heval acc2 aIdx bTaut xw haLt hr2
          (by rw [he2, evalAt_append_prefix acc1 e2 xw aIdx hr1, hev1 xw, hxw]) (hev2 xw)⟩
      rcases hdSub with rfl | hdL | hdR
      · exact absurd rfl hnotEq
      · have hcvL : curVars ⊆ vL.vars := hdVars ▸ hdL.vars_subset
        exact hpadBranch hvL hvR hdL (ihl hvL acc hinv hNoNest hsat idx hidx hcur hdL hxSat)
          (fun a b => .andNode [a, b])
          (fun a2 l r xw hl hr ha hb => by
            have hget : (a2 ++ [.andNode [l, r]])[a2.length]? = some (.andNode [l, r]) := by simp
            rw [evalAt_andNode hget (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> assumption)]
            simp [evalAt_append_prefix a2 _ xw l hl, evalAt_append_prefix a2 _ xw r hr, ha, hb])
          (by simp only [padToVtree, hfull, ↓reduceIte, hcvL])
      · have hnotL : ¬(curVars ⊆ vL.vars) := fun hsubL => by
          rcases d.vars_nonempty with ⟨w, hw⟩
          exact Finset.disjoint_left.1 huVal.2.2 (hsubL (hdVars ▸ hw)) (hdR.vars_subset hw)
        exact hpadBranch hvR hvL hdR (ihr hvR acc hinv hNoNest hsat idx hidx hcur hdR hxSat)
          (fun a b => .andNode [b, a])
          (fun a2 l r xw hl hr ha hb => by
            have hget : (a2 ++ [.andNode [r, l]])[a2.length]? = some (.andNode [r, l]) := by simp
            rw [evalAt_andNode hget (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> assumption)]
            simp [evalAt_append_prefix a2 _ xw l hl, evalAt_append_prefix a2 _ xw r hr, ha, hb])
          (by simp only [padToVtree, hfull, ↓reduceIte, hnotL])

private theorem padChildList_allSat {n : Nat} {T : Vtree n} {G : NNF n}
    (h : IsStructDDNNF T G) (u : Vtree n) (hu : u.Subtree T)
    (mp : List Nat) (acc : List (NNFNode n)) (hinv : SmoothTableInv T acc)
    (hNoNest : ∀ (i : Nat) (ks : List Nat), acc[i]? = some (NNFNode.orNode ks) →
      ∀ c ∈ ks, ¬∃ ks' : List Nat, acc[c]? = some (NNFNode.orNode ks'))
    (hsatAcc : TableAllSat acc) (kids : List Nat)
    (hkOk : ∀ c ∈ kids, mp.getD c 0 < acc.length ∧
      (dnodeOf T G c).Subtree u ∧ varsAt acc (mp.getD c 0) = (dnodeOf T G c).vars ∧
      (∀ x : Fin n → Bool, evalAt acc x (mp.getD c 0) = evalAt G.nodes x c) ∧
      (∃ x : Fin n → Bool, evalAt G.nodes x c = true)) :
    TableAllSat (padChildList acc u mp G.nodes kids).1 := by
  induction kids generalizing acc with
  | nil => simpa [padChildList] using hsatAcc
  | cons c cs ih =>
    rcases hkOk c (List.mem_cons_self ..) with ⟨hcLt, hcSub, hcVars, hcEval, xw, hxw⟩
    have hpSp := padToVtree_spec h.2.2.1 u hu acc hinv hNoNest (mp.getD c 0) hcLt
      (varsAt acc (mp.getD c 0)) rfl hcSub hcVars
    have hsat1 := padToVtree_allSat h.2.2.1 u hu acc hinv hNoNest hsatAcc (mp.getD c 0) hcLt
      (varsAt acc (mp.getD c 0)) rfl hcSub hcVars ⟨xw, (hcEval xw).trans hxw⟩
    rcases hpad : padToVtree acc u (mp.getD c 0) (varsAt acc (mp.getD c 0)) with ⟨acc1, cPad⟩
    rw [hpad] at hpSp hsat1; dsimp only at hpSp hsat1
    rcases hpSp with ⟨⟨e1, he1⟩, _, _, hinv1, _, _, hnn1, _⟩
    rw [show (padChildList acc u mp G.nodes (c :: cs)).1 = (padChildList acc1 u mp G.nodes cs).1 from
      by simp only [padChildList, hpad]]
    refine ih acc1 hinv1 hnn1 hsat1 fun d hd => ?_
    rcases hkOk d (List.mem_cons_of_mem _ hd) with ⟨hdLt, hdSub, hdVars, hdEval, hdSat⟩
    exact ⟨by rw [he1, List.length_append]; omega, hdSub,
      by rw [he1, varsAt_append_prefix acc e1 _ hdLt]; exact hdVars,
      fun x => by rw [he1, evalAt_append_prefix acc e1 x _ hdLt]; exact hdEval x, hdSat⟩

private theorem smoothLoop_allSat {n : Nat} {T : Vtree n} {G : NNF n}
    (h : IsStructDDNNF T G) (hNN_G : NoNestedOrNNF G)
    (hnc : ∀ (i : Nat) (b : Bool), G.nodes[i]? ≠ some (NNFNode.const b))
    (hne : ∀ i : Nat, i < G.nodes.length → (varsAt G.nodes i).Nonempty)
    (hsatG : AllSatNNF G) (k : Nat) (hk : k ≤ G.nodes.length) :
    TableAllSat (smoothLoop T G k).1 := by
  have hwf := h.1.1
  induction k with
  | zero => intro i hi; simp [smoothLoop] at hi
  | succ k ih =>
    have hspec := smoothLoop_spec h hNN_G hnc hne k (Nat.le_of_succ_le hk)
    have hspec1 := smoothLoop_spec h hNN_G hnc hne (k + 1) hk
    rcases hprev : smoothLoop T G k with ⟨acc0, mp0⟩
    rw [hprev] at hspec; dsimp only at hspec
    rcases hspec with ⟨hLen, _, _, hInv, hNN, hSpec⟩
    have hsat0 : TableAllSat acc0 := by have := ih (Nat.le_of_succ_le hk); rw [hprev] at this; exact this
    have hgetD0 : ∀ c (hc : c < k), mp0.getD c 0 = mp0[c]'(by omega) := fun c hc => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < mp0.length)]
    have hgetk : G.nodes[k]? = some (G.nodes[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    cases hgk : G.nodes[k]? with
    | none => rw [hgetk] at hgk; cases hgk
    | some nd =>
      have hch := hwf.2 k nd hgk
      cases nd with
      | const b => exact absurd hgk (hnc k b)
      | lit w pos =>
        have hstep : (smoothLoop T G (k + 1)).1 = acc0 ++ [.lit w pos] := by
          simp [smoothLoop, hprev, hgk]
        rw [hstep]
        exact hsat0.push (.lit w pos) ⟨fun _ => pos, by
          rw [evalAt_lit _ _ (by simp : (acc0 ++ [NNFNode.lit w pos])[acc0.length]? =
            some (.lit w pos))]
          cases pos <;> rfl⟩
      | andNode ks =>
        rcases h.2.1 k ks hgk with ⟨l, r, rfl⟩
        have hlk : l < k := hch l (List.mem_cons_self ..)
        have hrk : r < k := hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hlSp := hSpec l hlk (by omega)
        have hrSp := hSpec r hrk (by omega)
        have hlD := hgetD0 l hlk
        have hrD := hgetD0 r hrk
        rcases (dnodeOf_props h).2 k l r hgk (hne l (by omega)) (hne r (by omega)) with
          ⟨vL, vR, hsubU, hdEq, hdir⟩
        have hvLsub := vtree_subtree_left hsubU; have hvRsub := vtree_subtree_right hsubU
        have huVal := hsubU.isValid h.2.2.1
        have mkAndSat : ∀ {uA uB : Vtree n} (huA : uA.Subtree T) (huB : uB.Subtree T)
            (hlSub : (dnodeOf T G l).Subtree uA) (hrSub : (dnodeOf T G r).Subtree uB)
            (extEq : smoothLoop T G (k + 1) =
              let p1 := padToVtree acc0 uA (mp0.getD l 0) (varsAt acc0 (mp0.getD l 0))
              let p2 := padToVtree p1.1 uB (mp0.getD r 0) (varsAt p1.1 (mp0.getD r 0))
              (p2.1 ++ [.andNode [p1.2, p2.2]], mp0 ++ [p2.1.length])),
            TableAllSat (smoothLoop T G (k + 1)).1 := by
          intro uA uB huA huB hlSub hrSub extEq
          rcases hsatG l (by omega) with ⟨xl, hxl⟩; rcases hsatG r (by omega) with ⟨xr, hxr⟩
          rcases hsatG k (by omega) with ⟨xk, hxk⟩
          have hp1Sp := padToVtree_spec h.2.2.1 uA huA acc0 hInv hNN (mp0.getD l 0)
            (hlD ▸ hlSp.1) (varsAt acc0 (mp0.getD l 0)) rfl hlSub (hlD ▸ hlSp.2.1)
          have hsat1 := padToVtree_allSat h.2.2.1 uA huA acc0 hInv hNN hsat0 (mp0.getD l 0)
            (hlD ▸ hlSp.1) (varsAt acc0 (mp0.getD l 0)) rfl hlSub (hlD ▸ hlSp.2.1)
            ⟨xl, by rw [hlD, hlSp.2.2.1 xl]; exact hxl⟩
          rcases hp1 : padToVtree acc0 uA (mp0.getD l 0) (varsAt acc0 (mp0.getD l 0)) with ⟨acc1, lPad⟩
          rw [hp1] at hp1Sp hsat1; dsimp only at hp1Sp hsat1
          rcases hp1Sp with ⟨⟨e1, he1⟩, _, _, hinv1, _, _, hnn1, _⟩
          have hr1Lt : mp0.getD r 0 < acc1.length := by rw [he1, List.length_append, hrD]; omega
          have hsat2 := padToVtree_allSat h.2.2.1 uB huB acc1 hinv1 hnn1 hsat1 (mp0.getD r 0) hr1Lt
            (varsAt acc1 (mp0.getD r 0)) rfl hrSub
            (by rw [he1, varsAt_append_prefix acc0 e1 _ (hrD ▸ hrSp.1), hrD]; exact hrSp.2.1)
            ⟨xr, by rw [he1, evalAt_append_prefix acc0 e1 xr _ (hrD ▸ hrSp.1), hrD, hrSp.2.2.1 xr]; exact hxr⟩
          rcases hp2 : padToVtree acc1 uB (mp0.getD r 0) (varsAt acc1 (mp0.getD r 0)) with ⟨acc2, rPad⟩
          rw [hp2] at hsat2; dsimp only at hsat2
          have hstep : smoothLoop T G (k + 1) = (acc2 ++ [.andNode [lPad, rPad]], mp0 ++ [acc2.length]) := by
            rw [extEq, hp1]; dsimp only; rw [hp2]
          rw [hstep] at hspec1 ⊢; rcases hspec1 with ⟨hLen1, _, _, _, _, hSpec1⟩
          have hkSp := hSpec1 k (Nat.lt_succ_self k) (by rw [hLen1]; exact Nat.lt_succ_self k)
          rw [show (mp0 ++ [acc2.length])[k]'(by rw [hLen1]; exact Nat.lt_succ_self k) = acc2.length from by
            simp [List.getElem_append_right (by omega : mp0.length ≤ k), hLen]] at hkSp
          exact hsat2.push (.andNode [lPad, rPad]) ⟨xk, by rw [hkSp.2.2.1 xk]; exact hxk⟩
        have hlcCov : ∀ {c : Nat} {w : Vtree n}, w.Subtree T → c < k → varsAt G.nodes c ⊆ w.vars →
            (dnodeOf T G c).Subtree w := fun {c w} hw hc hsub =>
          ((T.lowestCover_spec h.2.2.1 (varsAt G.nodes c) (hne c (by omega))
            (hsub.trans hw.vars_subset)).2.2.2 _ hw).1 hsub
        rcases hdir with ⟨hlV, hrV⟩ | ⟨hlV, hrV⟩
        · have hlSub := hlcCov hvLsub hlk hlV; have hrSub := hlcCov hvRsub hrk hrV
          have hif : varsAt acc0 (mp0.getD l 0) ⊆ vL.vars := by rw [hlD, hlSp.2.1]; exact hlSub.vars_subset
          exact mkAndSat hvLsub hvRsub hlSub hrSub (by
            dsimp only [smoothLoop]; rw [hprev, hgk]; dsimp only; rw [hdEq]; dsimp only; simp only [hif, ↓reduceIte])
        · have hlSub := hlcCov hvRsub hlk hlV; have hrSub := hlcCov hvLsub hrk hrV
          have hif : ¬(varsAt acc0 (mp0.getD l 0) ⊆ vL.vars) := fun hsubL => by
            rcases hne l (by omega) with ⟨w, hw⟩
            have hwl : w ∈ (dnodeOf T G l).vars := (dnodeOf_props h).1 l (hne l (by omega)) |>.2 hw
            exact Finset.disjoint_left.1 huVal.2.2 (hsubL (by rw [hlD, hlSp.2.1]; exact hwl)) (hlSub.vars_subset hwl)
          exact mkAndSat hvRsub hvLsub hlSub hrSub (by
            dsimp only [smoothLoop]; rw [hprev, hgk]; dsimp only; rw [hdEq]; dsimp only; simp only [hif, ↓reduceIte])
      | orNode kids =>
        set u := dnodeOf T G k; have huProps := (dnodeOf_props h).1 k (hne k (by omega))
        have hsat1 := padChildList_allSat h u huProps.1 mp0 acc0 hInv hNN hsat0 kids fun c hc => by
          have hck := hch c hc; have hsp := hSpec c hck (by omega); have hcd := hgetD0 c hck
          have hsubC : varsAt G.nodes c ⊆ u.vars := (varsAt_child_subset hwf hgk hc).trans huProps.2
          have hcv := ((T.lowestCover_spec h.2.2.1 (varsAt G.nodes c) (hne c (by omega))
            (hsubC.trans huProps.1.vars_subset)).2.2.2 u huProps.1).1 hsubC
          exact ⟨hcd ▸ hsp.1, hcv, hcd ▸ hsp.2.1, fun x => hcd ▸ hsp.2.2.1 x, hsatG c (by omega)⟩
        rcases hpc : padChildList acc0 u mp0 G.nodes kids with ⟨acc1, kidsPad⟩; rw [hpc] at hsat1
        have hstep : smoothLoop T G (k + 1) = (acc1 ++ [.orNode kidsPad], mp0 ++ [acc1.length]) := by
          simp only [smoothLoop, hprev, hgk]
          change (let (acc1, kidsPad) := padChildList acc0 u mp0 G.nodes kids
            (acc1 ++ [NNFNode.orNode kidsPad], mp0 ++ [acc1.length])) = _; rw [hpc]
        rw [hstep] at hspec1 ⊢; rcases hspec1 with ⟨hLen1, _, _, _, _, hSpec1⟩
        have hkSp := hSpec1 k (Nat.lt_succ_self k) (by rw [hLen1]; exact Nat.lt_succ_self k)
        rw [show (mp0 ++ [acc1.length])[k]'(by rw [hLen1]; exact Nat.lt_succ_self k) = acc1.length from by
          simp [List.getElem_append_right (by omega : mp0.length ≤ k), hLen]] at hkSp
        rcases hsatG k (by omega) with ⟨xk, hxk⟩
        exact hsat1.push (.orNode kidsPad) ⟨xk, by rw [hkSp.2.2.1 xk]; exact hxk⟩

/-- `smoothStructDDNNF T G` preserves `AllSatNNF` whenever `G` satisfies `AllSatNNF` and the
preconditions of `smoothStructDDNNF_spec`. -/
theorem smoothStructDDNNF_allSat {n : Nat} {T : Vtree n} {G : NNF n}
    (h : IsStructDDNNF T G) (hNN : NoNestedOrNNF G)
    (hnc : ∀ (i : Nat) (b : Bool), G.nodes[i]? ≠ some (NNFNode.const b))
    (hne : ∀ i : Nat, i < G.nodes.length → (varsAt G.nodes i).Nonempty)
    (hsat : AllSatNNF G) :
    AllSatNNF (smoothStructDDNNF T G) := by
  have hloop := smoothLoop_spec h hNN hnc hne G.nodes.length (Nat.le_refl _)
  have hsatLoop := smoothLoop_allSat h hNN hnc hne hsat G.nodes.length (Nat.le_refl _)
  rcases hresL : smoothLoop T G G.nodes.length with ⟨acc, mp⟩
  rw [hresL] at hloop hsatLoop; dsimp only at hloop hsatLoop
  rcases hloop with ⟨hmpLen, _, _, hInv, hNN1, hSpec⟩
  have hrootLt : G.root < G.nodes.length := h.1.1.1; have hrSp := hSpec G.root hrootLt (by omega)
  have hrD : mp.getD G.root 0 = mp[G.root]'(by omega) := by
    simp only [List.getD, List.getElem?_eq_getElem (by omega : G.root < mp.length), Option.getD_some]
  have hrSub : (dnodeOf T G G.root).Subtree T := (dnodeOf_props h).1 G.root (hne G.root hrootLt) |>.1
  have hsatPad := padToVtree_allSat h.2.2.1 T (Vtree.Subtree.refl T) acc hInv hNN1 hsatLoop
    (mp.getD G.root 0) (hrD ▸ hrSp.1) (varsAt acc (mp.getD G.root 0)) rfl hrSub (hrD ▸ hrSp.2.1)
    (by rcases hsat G.root hrootLt with ⟨x, hx⟩; exact ⟨x, by rw [hrD, hrSp.2.2.1 x]; exact hx⟩)
  have hpad := padToVtree_spec h.2.2.1 T (Vtree.Subtree.refl T) acc hInv hNN1 (mp.getD G.root 0)
    (hrD ▸ hrSp.1) (varsAt acc (mp.getD G.root 0)) rfl hrSub (hrD ▸ hrSp.2.1)
  rcases hresP : padToVtree acc T (mp.getD G.root 0) (varsAt acc (mp.getD G.root 0)) with ⟨acc', rPad⟩
  rw [hresP] at hsatPad hpad; dsimp only at hsatPad hpad
  let Gpre : NNF n := ⟨acc', rPad⟩
  have hcomp := compactReachableNNF_spec (isStructDDNNF_of_smoothTableInv (G := Gpre) h.2.2.1 hpad.2.2.1 hpad.2.2.2.1)
  rw [show smoothStructDDNNF T G = compactReachableNNF ⟨acc', rPad⟩ from by
    unfold smoothStructDDNNF; rw [hresL]; dsimp only; rw [hresP]]
  intro i hi; rcases hcomp.2.2.2.2.2.2.2.1 i hi with ⟨orig, horigLt, _, hev, _⟩
  rcases hsatPad orig horigLt with ⟨x, hx⟩; exact ⟨x, by rw [hev x]; exact hx⟩

/-! ## Section 2: Vtree Augmentation & Two-Variable `SDD`s (`Fact 2` / `vtreeAuxCount ≤ n - 2`) -/

/-- Lifts a variable index from `Fin n` into `Fin (n + m)`. -/
def liftVar {n : Nat} (m : Nat) (w : Fin n) : Fin (n + m) :=
  ⟨w.val, by omega⟩

/-- `liftVar m` is injective. -/
theorem liftVar_injective {n : Nat} (m : Nat) : Function.Injective (liftVar (n := n) m) :=
  fun _ _ h => Fin.ext (Fin.mk.inj h)

/-- Extends an assignment on `Fin n` by `false` on all `m` auxiliary variables. -/
def liftAssign {n : Nat} (m : Nat) (x : Fin n → Bool) : Fin (n + m) → Bool :=
  fun w => if h : w.val < n then x ⟨w.val, h⟩ else false

/-- Projects an assignment on `Fin (n + m)` onto the original `n` variables. -/
def projAssign {n m : Nat} (x : Fin (n + m) → Bool) : Fin n → Bool :=
  fun w => x ⟨w.val, by omega⟩

/-- Projection cancels `liftAssign`. -/
@[simp] theorem projAssign_liftAssign {n m : Nat} (x : Fin n → Bool) :
    projAssign (liftAssign m x) = x := by
  funext w; simp [projAssign, liftAssign, w.isLt]

/-- Number of auxiliary variables added by `Simulation 1` for a vtree `T`: one per internal
node `v` with `3 ≤ v.vars.card`. -/
def vtreeAuxCount {n : Nat} : Vtree n → Nat
  | .leaf _ => 0
  | .node l r =>
      vtreeAuxCount l + vtreeAuxCount r + if 3 ≤ (Vtree.node l r).vars.card then 1 else 0

/-- For every valid vtree `v`, `vtreeAuxCount v ≤ v.vars.card - 2`. -/
theorem vtreeAuxCount_le {n : Nat} {v : Vtree n} (hv : v.IsValid) :
    vtreeAuxCount v ≤ v.vars.card - 2 := by
  induction v with
  | leaf _ => simp [vtreeAuxCount]
  | node l r ihl ihr =>
    have hcard : (Vtree.node l r).vars.card = l.vars.card + r.vars.card := by
      rw [Vtree.vars, Finset.card_union_of_disjoint hv.2.2]
    have hlPos : 1 ≤ l.vars.card := Finset.card_pos.2 l.vars_nonempty
    have hrPos : 1 ≤ r.vars.card := Finset.card_pos.2 r.vars_nonempty
    have hl := ihl hv.1
    have hr := ihr hv.2.1
    dsimp only [vtreeAuxCount]
    rw [hcard]
    split_ifs <;> omega

/-- Every valid `T : Vtree n` requires at most `n - 2` auxiliary variables (`Simulation 1`). -/
theorem vtreeAuxCount_le_n_sub_two {n : Nat} {T : Vtree n} (hT : T.IsValid) :
    vtreeAuxCount T ≤ n - 2 := by
  have hle : T.vars.card ≤ n := by
    calc T.vars.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have := vtreeAuxCount_le hT
  omega

/-- Auxiliary-variable augmentation of a `Vtree n` inside `Vtree (n + m)` starting at auxiliary
offset `off`. Whenever an internal node `v` has `3 ≤ v.vars.card`, it becomes `.node (inner)
(.leaf aux_v)` where `inner` joins the augmented left and right subtrees. -/
def augmentVtreeAt {n : Nat} (m off : Nat) (hnm : 0 < n + m) : Vtree n → Vtree (n + m)
  | .leaf w => .leaf (liftVar m w)
  | .node l r =>
      let l' := augmentVtreeAt m off hnm l
      let r' := augmentVtreeAt m (off + vtreeAuxCount l) hnm r
      if 3 ≤ (Vtree.node l r).vars.card then
        let idx := n + off + vtreeAuxCount l + vtreeAuxCount r
        .node (.node l' r') (.leaf ⟨min idx (n + m - 1), by omega⟩)
      else
        .node l' r'

/-- Inner augmented subtree corresponding to `v` (without the top auxiliary leaf even when
`3 ≤ v.vars.card`), matching `node(u)` for `∧`-nodes in `Definition 14`. -/
def augNodeInnerOf {n : Nat} (m off : Nat) (hnm : 0 < n + m) : Vtree n → Vtree (n + m)
  | .leaf w => .leaf (liftVar m w)
  | .node l r =>
      .node (augmentVtreeAt m off hnm l) (augmentVtreeAt m (off + vtreeAuxCount l) hnm r)

/-- Canonical `augmentVtree` in `Vtree (n + vtreeAuxCount T)`. -/
def augmentVtree {n : Nat} (T : Vtree n) : Vtree (n + vtreeAuxCount T) :=
  let hpos : 0 < n := by
    rcases T.vars_nonempty with ⟨w, _⟩; exact Fin.pos w
  augmentVtreeAt (vtreeAuxCount T) 0 (by omega) T

/-- Variable range characterization and validity of `augmentVtreeAt`. -/
private theorem augmentVtreeAt_props {n : Nat} (m off : Nat) (hnm : 0 < n + m)
    (v : Vtree n) (hv : v.IsValid) (hoff : off + vtreeAuxCount v ≤ m) :
    (augmentVtreeAt m off hnm v).IsValid ∧
    (∀ z : Fin (n + m), z ∈ (augmentVtreeAt m off hnm v).vars →
      (∃ w ∈ v.vars, z = liftVar m w) ∨ (n + off ≤ z.val ∧ z.val < n + off + vtreeAuxCount v)) := by
  induction v generalizing off with
  | leaf w =>
    refine ⟨trivial, fun z hz => ?_⟩
    simp only [augmentVtreeAt, Vtree.vars, Finset.mem_singleton] at hz ⊢
    exact Or.inl ⟨w, rfl, hz⟩
  | node l r ihl ihr =>
    have hoffL : off + vtreeAuxCount l ≤ m := by simp only [vtreeAuxCount] at hoff; omega
    have hoffR : off + vtreeAuxCount l + vtreeAuxCount r ≤ m := by
      simp only [vtreeAuxCount] at hoff; omega
    rcases ihl off hv.1 hoffL with ⟨hvL, hvarsL⟩
    rcases ihr (off + vtreeAuxCount l) hv.2.1 hoffR with ⟨hvR, hvarsR⟩
    have hdisjLR : Disjoint (augmentVtreeAt m off hnm l).vars
        (augmentVtreeAt m (off + vtreeAuxCount l) hnm r).vars := by
      rw [Finset.disjoint_left]
      intro z hzL hzR
      rcases hvarsL z hzL with ⟨w1, hw1, rfl⟩ | ⟨h1a, h1b⟩
      · rcases hvarsR (liftVar m w1) hzR with ⟨w2, hw2, heq⟩ | ⟨h2a, _⟩
        · have heqW := liftVar_injective m heq
          subst heqW
          exact Finset.disjoint_left.1 hv.2.2 hw1 hw2
        · have := w1.isLt; simp [liftVar] at h2a; omega
      · rcases hvarsR z hzR with ⟨w2, _, rfl⟩ | ⟨h2a, _⟩
        · have := w2.isLt; simp [liftVar] at h1a; omega
        · omega
    have hinnerValid : (Vtree.node (augmentVtreeAt m off hnm l)
        (augmentVtreeAt m (off + vtreeAuxCount l) hnm r)).IsValid :=
      ⟨hvL, hvR, hdisjLR⟩
    dsimp only [augmentVtreeAt]
    split_ifs with hcard
    · have hauxLt : n + off + vtreeAuxCount l + vtreeAuxCount r < n + m := by
        simp only [vtreeAuxCount, hcard, ↓reduceIte] at hoff; omega
      have hmin : min (n + off + vtreeAuxCount l + vtreeAuxCount r) (n + m - 1) =
          n + off + vtreeAuxCount l + vtreeAuxCount r := by omega
      have hdisjAux : Disjoint (Vtree.node (augmentVtreeAt m off hnm l)
          (augmentVtreeAt m (off + vtreeAuxCount l) hnm r)).vars
          (Vtree.leaf ⟨min (n + off + vtreeAuxCount l + vtreeAuxCount r) (n + m - 1),
            by omega⟩).vars := by
        rw [Vtree.vars, Vtree.vars, Finset.disjoint_singleton_right, Finset.mem_union]
        rintro (hzL | hzR)
        · rcases hvarsL _ hzL with ⟨w1, _, heq⟩ | ⟨_, h1b⟩
          · have : (liftVar m w1).val = _ := congrArg Fin.val heq.symm
            simp [liftVar] at this; omega
          · dsimp only at h1b; omega
        · rcases hvarsR _ hzR with ⟨w2, _, heq⟩ | ⟨_, h2b⟩
          · have : (liftVar m w2).val = _ := congrArg Fin.val heq.symm
            simp [liftVar] at this; omega
          · dsimp only at h2b; omega
      refine ⟨⟨hinnerValid, trivial, hdisjAux⟩, fun z hz => ?_⟩
      simp only [Vtree.vars, Finset.mem_union, Finset.mem_singleton] at hz
      have hcnt : vtreeAuxCount (Vtree.node l r) =
          vtreeAuxCount l + vtreeAuxCount r + 1 := by
        simp [vtreeAuxCount, hcard]
      rcases hz with (hzL | hzR) | rfl
      · rcases hvarsL z hzL with ⟨w, hw, rfl⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨w, Finset.mem_union_left _ hw, rfl⟩
        · right; omega
      · rcases hvarsR z hzR with ⟨w, hw, rfl⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨w, Finset.mem_union_right _ hw, rfl⟩
        · right; omega
      · right; simp [hmin]; omega
    · refine ⟨hinnerValid, fun z hz => ?_⟩
      simp only [Vtree.vars, Finset.mem_union] at hz
      have hcnt : vtreeAuxCount (Vtree.node l r) = vtreeAuxCount l + vtreeAuxCount r := by
        simp [vtreeAuxCount, hcard]
      rcases hz with hzL | hzR
      · rcases hvarsL z hzL with ⟨w, hw, rfl⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨w, Finset.mem_union_left _ hw, rfl⟩
        · right; omega
      · rcases hvarsR z hzR with ⟨w, hw, rfl⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨w, Finset.mem_union_right _ hw, rfl⟩
        · right; omega

/-- `augmentVtree T` is a valid vtree over `n + vtreeAuxCount T` variables (`vtreeAuxCount T ≤ n - 2`). -/
theorem augmentVtree_isValid {n : Nat} {T : Vtree n} (hT : T.IsValid) :
    (augmentVtree T).IsValid ∧ vtreeAuxCount T ≤ n - 2 := by
  have hpos : 0 < n := by rcases T.vars_nonempty with ⟨w, _⟩; exact Fin.pos w
  exact ⟨(augmentVtreeAt_props (vtreeAuxCount T) 0 (by omega) T hT (by omega)).1,
    vtreeAuxCount_le_n_sub_two hT⟩

/-- Finds the exact auxiliary-variable offset assigned to subtree `v` inside `T`. -/
def findVtreeOffset {n : Nat} (v : Vtree n) : Vtree n → Nat → Option Nat
  | .leaf w, off => if v = .leaf w then some off else none
  | .node l r, off =>
      if v = .node l r then some off
      else match findVtreeOffset v l off with
        | some res => some res
        | none => findVtreeOffset v r (off + vtreeAuxCount l)

private theorem findVtreeOffset_none_of_not_subtree {n : Nat}
    {v U : Vtree n} (hnot : ¬v.Subtree U) (off : Nat) :
    findVtreeOffset v U off = none := by
  induction U generalizing off with
  | leaf w =>
    simp only [findVtreeOffset]
    have hne : v ≠ .leaf w := fun h => hnot (by simpa [Vtree.Subtree] using h)
    simp [hne]
  | node l r ihl ihr =>
    simp only [findVtreeOffset]
    have hne : v ≠ .node l r := fun h => hnot (Or.inl h)
    have hnl : ¬v.Subtree l := fun h => hnot (Or.inr (Or.inl h))
    have hnr : ¬v.Subtree r := fun h => hnot (Or.inr (Or.inr h))
    simp [hne, ihl hnl off, ihr hnr (off + vtreeAuxCount l)]

private theorem findVtreeOffset_spec {n : Nat}
    {T : Vtree n} (hT : T.IsValid) {v : Vtree n} (hv : v.Subtree T) (off0 : Nat) :
    ∃ off : Nat, findVtreeOffset v T off0 = some off ∧
      off0 ≤ off ∧ off + vtreeAuxCount v ≤ off0 + vtreeAuxCount T ∧
      (∀ (m : Nat) (hnm : 0 < n + m),
        (augmentVtreeAt m off hnm v).Subtree (augmentVtreeAt m off0 hnm T)) := by
  induction T generalizing off0 with
  | leaf w =>
    simp only [Vtree.Subtree] at hv; subst hv
    exact ⟨off0, by simp [findVtreeOffset], le_rfl, le_rfl, fun _ _ => Vtree.Subtree.refl _⟩
  | node l r ihl ihr =>
    rcases hv with rfl | hvl | hvr
    · exact ⟨off0, by simp [findVtreeOffset], le_rfl, le_rfl, fun _ _ => Vtree.Subtree.refl _⟩
    · have hne : v ≠ .node l r := fun heq => by
        have hs1 := vtreeSize_le_of_subtree hvl
        rw [heq] at hs1; simp only [vtreeSize] at hs1; omega
      rcases ihl hT.1 hvl off0 with ⟨off, hfind, hlo, hhi, hsub⟩
      refine ⟨off, by simp [findVtreeOffset, hne, hfind], hlo, ?_, fun m hnm => ?_⟩
      · simp only [vtreeAuxCount]; split_ifs <;> omega
      · dsimp only [augmentVtreeAt]
        split_ifs
        · exact Or.inr (Or.inl (Or.inr (Or.inl (hsub m hnm))))
        · exact Or.inr (Or.inl (hsub m hnm))
    · have hne : v ≠ .node l r := fun heq => by
        have hs1 := vtreeSize_le_of_subtree hvr
        rw [heq] at hs1; simp only [vtreeSize] at hs1; omega
      have hnotL : ¬v.Subtree l := fun hvl => by
        rcases v.vars_nonempty with ⟨w, hw⟩
        exact Finset.disjoint_left.1 hT.2.2 (hvl.vars_subset hw) (hvr.vars_subset hw)
      have hnoneL := findVtreeOffset_none_of_not_subtree hnotL off0
      rcases ihr hT.2.1 hvr (off0 + vtreeAuxCount l) with ⟨off, hfind, hlo, hhi, hsub⟩
      refine ⟨off, by simp [findVtreeOffset, hne, hnoneL, hfind], by omega, ?_, fun m hnm => ?_⟩
      · simp only [vtreeAuxCount]; split_ifs <;> omega
      · dsimp only [augmentVtreeAt]
        split_ifs
        · exact Or.inr (Or.inl (Or.inr (Or.inr (hsub m hnm))))
        · exact Or.inr (Or.inr (hsub m hnm))

private theorem findVtreeOffset_node {n : Nat}
    {T : Vtree n} (hT : T.IsValid) {vL vR : Vtree n} (hv : (Vtree.node vL vR).Subtree T)
    (off0 : Nat) :
    ∃ off : Nat,
      findVtreeOffset (.node vL vR) T off0 = some off ∧
      findVtreeOffset vL T off0 = some off ∧
      findVtreeOffset vR T off0 = some (off + vtreeAuxCount vL) := by
  induction T generalizing off0 with
  | leaf _ => simp [Vtree.Subtree] at hv
  | node l r ihl ihr =>
    have hnot : ∀ {a b : Vtree n}, Disjoint a.vars b.vars → ¬a.Subtree b := fun {a _} hd hs => by
      rcases a.vars_nonempty with ⟨w, hw⟩; exact Finset.disjoint_left.1 hd hw (hs.vars_subset hw)
    have hneOf : ∀ {w p : Vtree n}, w.Subtree p → vtreeSize p < vtreeSize (.node l r) → w ≠ .node l r :=
      fun hs hlt heq => by have hsz := vtreeSize_le_of_subtree hs; rw [heq] at hsz; omega
    rcases hv with heq | hvl | hvr
    · cases heq
      rcases findVtreeOffset_spec hT.1 (Vtree.Subtree.refl vL) off0 with ⟨offL, hL, hLlo, hLhi, _⟩
      rcases findVtreeOffset_spec hT.2.1 (Vtree.Subtree.refl vR) (off0 + vtreeAuxCount vL) with
        ⟨offR, hR, hRlo, hRhi, _⟩
      rw [show offL = off0 from by omega] at hL; rw [show offR = off0 + vtreeAuxCount vL from by omega] at hR
      refine ⟨off0, by simp [findVtreeOffset],
        by simp [findVtreeOffset, hneOf (.refl vL) (by simp only [vtreeSize]; omega), hL],
        by simp [findVtreeOffset, hneOf (.refl vR) (by simp only [vtreeSize]; omega),
          findVtreeOffset_none_of_not_subtree (hnot hT.2.2.symm) off0, hR]⟩
    · rcases ihl hT.1 hvl off0 with ⟨off, hU, hL, hR⟩
      exact ⟨off, by simp [findVtreeOffset, hneOf hvl (by simp only [vtreeSize]; omega), hU],
        by simp [findVtreeOffset, hneOf (vtree_subtree_left hvl) (by simp only [vtreeSize]; omega), hL],
        by simp [findVtreeOffset, hneOf (vtree_subtree_right hvl) (by simp only [vtreeSize]; omega), hR]⟩
    · have hnotR : ∀ {w : Vtree n}, w.Subtree r → ¬w.Subtree l := fun hw =>
        hnot (Finset.disjoint_of_subset_right hw.vars_subset hT.2.2).symm
      rcases ihr hT.2.1 hvr (off0 + vtreeAuxCount l) with ⟨off, hU, hL, hR⟩
      exact ⟨off, by simp [findVtreeOffset, hneOf hvr (by simp only [vtreeSize]; omega),
          findVtreeOffset_none_of_not_subtree (hnotR hvr) off0, hU],
        by simp [findVtreeOffset, hneOf (vtree_subtree_left hvr) (by simp only [vtreeSize]; omega),
          findVtreeOffset_none_of_not_subtree (hnotR (vtree_subtree_left hvr)) off0, hL],
        by simp [findVtreeOffset, hneOf (vtree_subtree_right hvr) (by simp only [vtreeSize]; omega),
          findVtreeOffset_none_of_not_subtree (hnotR (vtree_subtree_right hvr)) off0, hR]⟩

/-- Outer subtree of `augmentVtree T` corresponding to `v`. -/
def augVtreeOuter {n : Nat} (T v : Vtree n) : Vtree (n + vtreeAuxCount T) :=
  let hpos : 0 < n := by rcases T.vars_nonempty with ⟨w, _⟩; exact Fin.pos w
  augmentVtreeAt (vtreeAuxCount T) ((findVtreeOffset v T 0).getD 0) (by omega) v

/-- Inner subtree of `augmentVtree T` corresponding to `v` (without the top auxiliary leaf when
`3 ≤ v.vars.card`). -/
def augVtreeInner {n : Nat} (T v : Vtree n) : Vtree (n + vtreeAuxCount T) :=
  let hpos : 0 < n := by rcases T.vars_nonempty with ⟨w, _⟩; exact Fin.pos w
  augNodeInnerOf (vtreeAuxCount T) ((findVtreeOffset v T 0).getD 0) (by omega) v

/-- `Definition 14` (`node(u)`): maps a vertex with vtree decomposition node `v` and gate kind
`isOr` to its exact target subtree in `augmentVtree T`. -/
def sim1NodeVtree {n : Nat} (T v : Vtree n) (isOr : Bool) : Vtree (n + vtreeAuxCount T) :=
  if isOr && decide (3 ≤ v.vars.card) then augVtreeOuter T v else augVtreeInner T v

private theorem augVtreeOuter_eq_of_vars_le2 {n : Nat} (T v : Vtree n) (hv : ¬3 ≤ v.vars.card) :
    augVtreeOuter T v = augVtreeInner T v := by
  cases v with
  | leaf _ => rfl
  | node l r => simp [augVtreeOuter, augVtreeInner, augmentVtreeAt, augNodeInnerOf, hv]

private theorem augVtreeOuter_eq_of_three {n : Nat} (T : Vtree n) {v : Vtree n}
    (h3 : 3 ≤ v.vars.card) :
    ∃ aux : Fin (n + vtreeAuxCount T),
      augVtreeOuter T v = .node (augVtreeInner T v) (.leaf aux) := by
  cases v with
  | leaf w => simp [Vtree.vars] at h3
  | node l r =>
    simp only [augVtreeOuter, augVtreeInner, augmentVtreeAt, augNodeInnerOf, h3, ↓reduceIte]
    exact ⟨_, rfl⟩

private theorem sim1NodeVtree_subtree_outer {n : Nat} (T v : Vtree n) (isOr : Bool) :
    (sim1NodeVtree T v isOr).Subtree (augVtreeOuter T v) := by
  by_cases h : isOr = true ∧ 3 ≤ v.vars.card
  · simp [sim1NodeVtree, h.1, h.2, Vtree.Subtree.refl]
  · have hb : (isOr && decide (3 ≤ v.vars.card)) = false := by
      cases isOr <;> simp_all
    simp only [sim1NodeVtree, hb, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | leaf w => exact Vtree.Subtree.refl _
    | node l r =>
      by_cases h3 : 3 ≤ (Vtree.node l r).vars.card
      · simp only [augVtreeOuter, augVtreeInner, augmentVtreeAt, augNodeInnerOf, h3, ↓reduceIte]
        exact Or.inr (Or.inl (Vtree.Subtree.refl _))
      · simp only [augVtreeOuter, augVtreeInner, augmentVtreeAt, augNodeInnerOf, h3, ↓reduceIte]
        exact Vtree.Subtree.refl _

private theorem augVtreeOuter_subtree {n : Nat} {T v : Vtree n} (hT : T.IsValid) (hv : v.Subtree T) :
    (augVtreeOuter T v).Subtree (augmentVtree T) := by
  rcases findVtreeOffset_spec hT hv 0 with ⟨off, hfind, _, _, hsub⟩
  have hget : (findVtreeOffset v T 0).getD 0 = off := by rw [hfind]; rfl
  have hT0 : (findVtreeOffset T T 0).getD 0 = 0 := by
    cases T with | leaf _ => simp [findVtreeOffset] | node _ _ => simp [findVtreeOffset]
  have hpos : 0 < n := by rcases T.vars_nonempty with ⟨w, _⟩; exact Fin.pos w
  simpa [augVtreeOuter, augmentVtree, hget] using hsub (vtreeAuxCount T) (by omega)

private theorem augVtreeInner_node_eq {n : Nat} {T vL vR : Vtree n} (hT : T.IsValid)
    (hv : (Vtree.node vL vR).Subtree T) :
    augVtreeInner T (.node vL vR) = .node (augVtreeOuter T vL) (augVtreeOuter T vR) := by
  rcases findVtreeOffset_node hT hv 0 with ⟨off, hU, hL, hR⟩
  have hgetU : (findVtreeOffset (.node vL vR) T 0).getD 0 = off := by rw [hU]; rfl
  have hgetL : (findVtreeOffset vL T 0).getD 0 = off := by rw [hL]; rfl
  have hgetR : (findVtreeOffset vR T 0).getD 0 = off + vtreeAuxCount vL := by rw [hR]; rfl
  simp [augVtreeInner, augVtreeOuter, augNodeInnerOf, hgetU, hgetL, hgetR]

private theorem augVtreeOuter_root {n : Nat} (T : Vtree n) :
    augVtreeOuter T T = augmentVtree T := by
  have h0 : findVtreeOffset T T 0 = some 0 := by
    cases T with | leaf _ => simp [findVtreeOffset] | node _ _ => simp [findVtreeOffset]
  simp [augVtreeOuter, augmentVtree, h0]

/-- Emits a `1`-node `SDD` fragment on `acc` representing a 1-variable Boolean function on `w`. -/
def emit1VarSDD {N : Nat} (acc : List (SDDNode N)) (w : Fin N) (b0 b1 : Bool) :
    List (SDDNode N) × Nat :=
  let nd := if b0 == b1 then SDDNode.const b0 else if b1 then .lit w true else .lit w false
  (acc ++ [nd], acc.length)

/-- Emits a `≤ 5`-node (`SDD.size ≤ 7`) fragment on `acc` representing any 2-variable Boolean
function on `(w1, w2)`. -/
def emit2VarSDD {N : Nat} (acc : List (SDDNode N)) (w1 w2 : Fin N) (b00 b01 b10 b11 : Bool) :
    List (SDDNode N) × Nat :=
  let c0 := if b00 == b01 then SDDNode.const b00 else if b01 then .lit w2 true else .lit w2 false
  let c1 := if b10 == b11 then SDDNode.const b10 else if b11 then .lit w2 true else .lit w2 false
  let i0 := acc.length
  (acc ++ [.lit w1 false, .lit w1 true, c0, c1,
    .decomp (.node (.leaf w1) (.leaf w2)) [(i0, i0 + 2), (i0 + 1, i0 + 3)]], i0 + 4)

private theorem emit1VarSDD_spec {N : Nat} (acc : List (SDDNode N)) (w : Fin N) (b0 b1 : Bool) :
    let res := emit1VarSDD acc w b0 b1
    (∃ ext, res.1 = acc ++ ext ∧ ext.length = 1) ∧
    res.2 = acc.length ∧ res.2 < res.1.length ∧
    (SDD.mk res.1 res.2).decompSize = (SDD.mk acc 0).decompSize ∧
    RespectsSubtree res.1 (.leaf w) res.2 ∧
    (∀ i u elems, acc.length ≤ i → res.1[i]? = some (.decomp u elems) → False) ∧
    (∀ i w' pos, acc.length ≤ i → res.1[i]? = some (.lit w' pos) → w' = w) ∧
    (∀ x : Fin N → Bool, evalSDDAt res.1 x res.2 = if x w then b1 else b0) := by
  set nd := if b0 == b1 then SDDNode.const b0 else if b1 then .lit w true else .lit w false
  have hget : (acc ++ [nd])[acc.length]? = some nd := by simp
  refine ⟨⟨[nd], rfl, rfl⟩, rfl, by simp [emit1VarSDD],
    by simp [emit1VarSDD, SDD.decompSize]; cases b0 <;> cases b1 <;> simp [SDDNode.decompSize], ?_,
    (fun i u elems hge hi => by
      have hieq : i = acc.length := by
        by_contra; rw [List.getElem?_eq_none (by simp [emit1VarSDD]; omega)] at hi; cases hi
      subst hieq; dsimp only [emit1VarSDD] at hi; rw [hget, Option.some.injEq] at hi
      dsimp only [nd] at hi; cases b0 <;> cases b1 <;> cases hi),
    (fun i w' pos hge hi => by
      have hieq : i = acc.length := by
        by_contra; rw [List.getElem?_eq_none (by simp [emit1VarSDD]; omega)] at hi; cases hi
      subst hieq; dsimp only [emit1VarSDD] at hi; rw [hget, Option.some.injEq] at hi
      dsimp only [nd] at hi; cases b0 <;> cases b1 <;> cases hi <;> rfl),
    (fun x => by
      change evalSDDAt (acc ++ [nd]) x acc.length = _
      dsimp only [nd]; cases b0 <;> cases b1 <;> cases hxw : x w <;> simp [evalSDDAt, hxw])⟩
  · change RespectsSubtree (acc ++ [nd]) (.leaf w) acc.length; rw [RespectsSubtree, hget]; dsimp only [nd]
    cases b0 <;> cases b1 <;> simp [Vtree.vars]

private theorem emit2VarSDD_spec {N : Nat} (acc : List (SDDNode N)) (w1 w2 : Fin N)
    (b00 b01 b10 b11 : Bool) :
    let res := emit2VarSDD acc w1 w2 b00 b01 b10 b11
    (∃ ext, res.1 = acc ++ ext ∧ ext.length = 5) ∧
    res.2 = acc.length + 4 ∧ res.2 < res.1.length ∧
    (SDD.mk res.1 res.2).decompSize = (SDD.mk acc 0).decompSize + 2 ∧
    RespectsSubtree res.1 (.node (.leaf w1) (.leaf w2)) res.2 ∧
    (∀ i u elems, acc.length ≤ i → res.1[i]? = some (.decomp u elems) →
      ∀ e ∈ elems, e.1 < i ∧ e.2 < i) ∧
    (∀ i w' pos, acc.length ≤ i → res.1[i]? = some (.lit w' pos) → w' = w1 ∨ w' = w2) ∧
    (∀ x : Fin N → Bool, evalSDDAt res.1 x res.2 =
      if x w1 then (if x w2 then b11 else b10) else (if x w2 then b01 else b00)) := by
  set c0 := if b00 == b01 then SDDNode.const b00 else if b01 then .lit w2 true else .lit w2 false
  set c1 := if b10 == b11 then SDDNode.const b10 else if b11 then .lit w2 true else .lit w2 false
  set i0 := acc.length
  set ext : List (SDDNode N) :=
    [.lit w1 false, .lit w1 true, c0, c1,
      .decomp (.node (.leaf w1) (.leaf w2)) [(i0, i0 + 2), (i0 + 1, i0 + 3)]]
  set acc1 := acc ++ ext
  have hg0 : acc1[i0]? = some (.lit w1 false) := by simp [acc1, ext, i0]
  have hg1 : acc1[i0 + 1]? = some (.lit w1 true) := by simp [acc1, ext, i0]
  have hg2 : acc1[i0 + 2]? = some c0 := by simp [acc1, ext, i0]
  have hg3 : acc1[i0 + 3]? = some c1 := by simp [acc1, ext, i0]
  have hg4 : acc1[i0 + 4]? = some (.decomp (.node (.leaf w1) (.leaf w2)) [(i0, i0 + 2), (i0 + 1, i0 + 3)]) := by
    simp [acc1, ext, i0]
  have hpart : IsPartition acc1 [(i0, i0 + 2), (i0 + 1, i0 + 3)] := by
    refine ⟨fun e he => ?_, fun a b hab x => ?_, fun x => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨fun _ => false, by rw [evalSDDAt_lit _ _ hg0]; rfl⟩
      · exact ⟨fun _ => true, by rw [evalSDDAt_lit _ _ hg1]; rfl⟩
    · have ha : a.val = 0 := by have := a.isLt; have := b.isLt; simp at *; omega
      have hb : b.val = 1 := by have := a.isLt; have := b.isLt; simp at *; omega
      have hea : ([(i0, i0 + 2), (i0 + 1, i0 + 3)] : List (Nat × Nat))[a].1 = i0 := by simp [ha]
      have heb : ([(i0, i0 + 2), (i0 + 1, i0 + 3)] : List (Nat × Nat))[b].1 = i0 + 1 := by simp [hb]
      rw [hea, heb, evalSDDAt_lit _ _ hg0, evalSDDAt_lit _ _ hg1]; cases x w1 <;> simp
    · by_cases hx : x w1 = true
      · exact ⟨(i0 + 1, i0 + 3), List.mem_cons_of_mem _ (List.mem_cons_self ..),
          by rw [evalSDDAt_lit _ _ hg1]; simp [hx]⟩
      · exact ⟨(i0, i0 + 2), List.mem_cons_self .., by rw [evalSDDAt_lit _ _ hg0]; simp [hx]⟩
  have hr4 : RespectsSubtree acc1 (.node (.leaf w1) (.leaf w2)) (i0 + 4) := by
    rw [RespectsSubtree, hg4]
    refine ⟨Vtree.Subtree.refl _, .leaf w1, .leaf w2, rfl, fun e he => ?_, hpart⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨by omega, by omega, by rw [RespectsSubtree, hg0]; simp [Vtree.vars],
        by rw [RespectsSubtree, hg2]; dsimp only [c0]; cases b00 <;> cases b01 <;> simp [Vtree.vars]⟩
    · refine ⟨by omega, by omega, by rw [RespectsSubtree, hg1]; simp [Vtree.vars],
        by rw [RespectsSubtree, hg3]; dsimp only [c1]; cases b10 <;> cases b11 <;> simp [Vtree.vars]⟩
  have hevC0 : ∀ x, evalSDDAt acc1 x (i0 + 2) = if x w2 then b01 else b00 := fun x => by
    rw [evalSDDAt, hg2]; dsimp only [c0]; cases b00 <;> cases b01 <;> simp
  have hevC1 : ∀ x, evalSDDAt acc1 x (i0 + 3) = if x w2 then b11 else b10 := fun x => by
    rw [evalSDDAt, hg3]; dsimp only [c1]; cases b10 <;> cases b11 <;> simp
  refine ⟨⟨ext, rfl, rfl⟩, rfl, by simp [emit2VarSDD], ?_, hr4, fun i u elems hge hi e he => ?_,
    fun i w' pos hge hi => ?_, fun x => ?_⟩
  · simp [SDD.decompSize, emit2VarSDD, SDDNode.decompSize, List.sum_append]
    cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> simp
  · have hgEq : (emit2VarSDD acc w1 w2 b00 b01 b10 b11).1 = acc1 := rfl
    have hiLt : i < i0 + 5 := by
      by_contra hle; rw [List.getElem?_eq_none (by simp [emit2VarSDD]; omega)] at hi; cases hi
    dsimp only [i0] at hge
    have h4 : i = i0 + 4 := by
      by_contra hne
      rcases (by omega : i = i0 ∨ i = i0 + 1 ∨ i = i0 + 2 ∨ i = i0 + 3) with rfl | rfl | rfl | rfl
      · rw [hgEq, hg0] at hi; cases hi
      · rw [hgEq, hg1] at hi; cases hi
      · rw [hgEq, hg2] at hi; dsimp only [c0] at hi; cases b00 <;> cases b01 <;> cases hi
      · rw [hgEq, hg3] at hi; dsimp only [c1] at hi; cases b10 <;> cases b11 <;> cases hi
    subst h4; rw [hgEq, hg4, Option.some.injEq, SDDNode.decomp.injEq] at hi
    rcases hi with ⟨_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> omega
  · have hgEq : (emit2VarSDD acc w1 w2 b00 b01 b10 b11).1 = acc1 := rfl
    have hiLt : i < i0 + 5 := by
      by_contra hle; rw [List.getElem?_eq_none (by simp [emit2VarSDD]; omega)] at hi; cases hi
    dsimp only [i0] at hge
    rcases (by omega : i = i0 ∨ i = i0 + 1 ∨ i = i0 + 2 ∨ i = i0 + 3 ∨ i = i0 + 4) with rfl | rfl | rfl | rfl | rfl
    · rw [hgEq, hg0, Option.some.injEq, SDDNode.lit.injEq] at hi; exact Or.inl hi.1.symm
    · rw [hgEq, hg1, Option.some.injEq, SDDNode.lit.injEq] at hi; exact Or.inl hi.1.symm
    · rw [hgEq, hg2] at hi; dsimp only [c0] at hi; cases b00 <;> cases b01 <;> cases hi <;> exact Or.inr rfl
    · rw [hgEq, hg3] at hi; dsimp only [c1] at hi; cases b10 <;> cases b11 <;> cases hi <;> exact Or.inr rfl
    · rw [hgEq, hg4] at hi; cases hi
  · change evalSDDAt acc1 x (i0 + 4) = _
    rw [evalSDDAt_decomp hg4 (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> omega)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [evalSDDAt_lit _ _ hg0, evalSDDAt_lit _ _ hg1, hevC0 x, hevC1 x]
    cases x w1 <;> simp

/-- **Fact 2 (`Bollig–Farenholtz §4.2`):** every 2-variable Boolean function `f : (Fin 2 → Bool) →
Bool` admits an `SDD` respecting `.node (.leaf 0) (.leaf 1)` with `≤ 5` nodes and total `SDD.size
≤ 7`. -/
theorem bf21_fact2_two_var_sdd (f : (Fin 2 → Bool) → Bool) :
    ∃ S : SDD 2, IsSDDRespecting (.node (.leaf 0) (.leaf 1)) S ∧
      S.nodeCount ≤ 5 ∧ S.size ≤ 7 ∧ ∀ x : Fin 2 → Bool, evalSDD S x = f x := by
  let a00 : Fin 2 → Bool := fun _ => false; let a01 : Fin 2 → Bool := fun i => decide (i = 1)
  let a10 : Fin 2 → Bool := fun i => decide (i = 0); let a11 : Fin 2 → Bool := fun _ => true
  let res := emit2VarSDD [] (0 : Fin 2) (1 : Fin 2) (f a00) (f a01) (f a10) (f a11)
  rcases emit2VarSDD_spec [] (0 : Fin 2) (1 : Fin 2) (f a00) (f a01) (f a10) (f a11) with
    ⟨⟨ext, hext, hlen⟩, _, hrLt, hdec, hresp, hwf, _, hev⟩
  let S : SDD 2 := ⟨res.1, res.2⟩
  have hlen5 : res.1.length = 5 := by rw [hext, List.nil_append, hlen]
  refine ⟨S, ⟨⟨trivial, trivial, by decide⟩, ⟨hrLt, fun i u elems hi e he => hwf i u elems
    (Nat.zero_le _) hi e he⟩, hresp⟩, by change res.1.length ≤ 5; omega, ?_, fun x => ?_⟩
  · change res.1.length + S.decompSize ≤ 7
    have h2 : S.decompSize = 2 := by simpa [S, SDD.decompSize] using hdec
    omega
  · change evalSDDAt res.1 x res.2 = f x; rw [hev x]
    have hx : x = if x 0 then (if x 1 then a11 else a10) else (if x 1 then a01 else a00) := by
      funext i; rcases i with ⟨_ | _ | i, hi⟩
      · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl]; cases x 0 <;> cases x 1 <;> simp [a00, a01, a10, a11]
      · rw [show (⟨0 + 1, hi⟩ : Fin 2) = 1 from rfl]; cases x 0 <;> cases x 1 <;> simp [a00, a01, a10, a11]
      · omega
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      [rw [show x = a00 from by rw [hx, hx0, hx1]; rfl];
       rw [show x = a01 from by rw [hx, hx0, hx1]; rfl];
       rw [show x = a10 from by rw [hx, hx0, hx1]; rfl];
       rw [show x = a11 from by rw [hx, hx0, hx1]; rfl]] <;> rfl

/-! ## Section 3: `Simulation 1`, `Lemma 1`, `Lemma 2`, `Corollary 1`, & `Theorem 1` -/

/-- Bundled hypotheses for `Simulation 1` over a shared valid vtree `T`. -/
private structure Sim1Hyp {n : Nat} (T : Vtree n) (D Dbar : NNF n) : Prop where
  smD : IsVtreeCompleteSmooth T D
  smDb : IsVtreeCompleteSmooth T Dbar
  nnD : NoNestedOrNNF D
  nnDb : NoNestedOrNNF Dbar
  satD : AllSatNNF D
  satDb : AllSatNNF Dbar
  comp : ∀ x : Fin n → Bool, evalNNF Dbar x = !evalNNF D x

private theorem Sim1Hyp.swap {n : Nat} {T : Vtree n} {D Dbar : NNF n} (H : Sim1Hyp T D Dbar) :
    Sim1Hyp T Dbar D :=
  ⟨H.smDb, H.smD, H.nnDb, H.nnD, H.satDb, H.satD, fun x => by
    rw [H.comp x, Bool.not_not]⟩

/-- Expands an `orNode` in `R(G_p, v)` into its non-`orNode` children (for `R^+(G_p, v)`). -/
def expandOrChildren {n : Nat} (G : NNF n) (f : Nat) : List Nat :=
  match G.nodes[f]? with
  | some (.orNode kids) => kids
  | _ => [f]

/-- `R^+(G_p, v)`: all frontier nodes at `v` under shell assignment `p`, with any `orNode`
expanded to its non-`orNode` children. -/
def rPlusNodes {n : Nat} (T : Vtree n) (G : NNF n) (v : Vtree n) (p : Fin n → Bool) : List Nat :=
  (frontierNodes T G v p).flatMap (expandOrChildren G)

/-- `R^{++}(G_p, v)`: `R^+(G_p, v)` excluding `uL` and its children (for `∧`-gate simulation). -/
def rPlusPlusNodes {n : Nat} (T : Vtree n) (G : NNF n) (v : Vtree n) (p : Fin n → Bool)
    (uL : Nat) : List Nat :=
  ((frontierNodes T G v p).filter (fun f => f != uL)).flatMap (expandOrChildren G)

private theorem exists_shell_witness_or {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) (hnn : NoNestedOrNNF G) (hsat : AllSatNNF G)
    {u : Nat} (hu : u < G.nodes.length) {kids : List Nat}
    (hgu : G.nodes[u]? = some (.orNode kids)) :
    ∃ p : Fin n → Bool, u ∈ frontierNodes T G (dnodeOf T G u) p := by
  have hvSub := (isVtreeCompleteSmooth_props hcs).1 u hu
  have huR := hcs.2.2.1 u hu
  rcases exists_shell_witness_for_node hcs hnn hsat hvSub hu huR rfl with
    ⟨p, hp⟩ | ⟨w, wks, _, hgw, huW, _, _, _⟩
  · exact ⟨p, hp⟩
  · exact absurd ⟨kids, hgu⟩ (hnn w wks hgw u huW)

private theorem frontierNodesAux_descend_of_mem {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) {v vL : Vtree n} (hv : v.Subtree T)
    (hvL : vL.Subtree v) (hvNe : vL ≠ v) (p p₀ : Fin n → Bool)
    (hpAg : ∀ w : Fin n, w ∉ v.vars → p w = p₀ w) :
    ∀ (i : Nat), i < G.nodes.length → v.vars ⊆ (dnodeOf T G i).vars →
      ∀ s : Nat, s ∈ frontierNodesAux T G v p₀ (i + 1) i →
        s < G.nodes.length ∧ dnodeOf T G s = v ∧
        ∀ t : Nat, t ∈ frontierNodesAux T G vL p (s + 1) s →
          t ∈ frontierNodesAux T G vL p (i + 1) i := by
  have props := isVtreeCompleteSmooth_props hcs
  have hwf := hcs.1.1.1
  have hT := hcs.1.2.2.1
  have hvVal := hv.isValid hT
  have hcardLt : vL.vars.card < v.vars.card := by
    cases v with
    | leaf w => simp [Vtree.Subtree] at hvL; exact absurd hvL hvNe
    | node a b =>
      have hU : (Vtree.node a b).vars.card = a.vars.card + b.vars.card := by
        rw [Vtree.vars, Finset.card_union_of_disjoint hvVal.2.2]
      have haP : 1 ≤ a.vars.card := Finset.card_pos.2 a.vars_nonempty
      have hbP : 1 ≤ b.vars.card := Finset.card_pos.2 b.vars_nonempty
      rcases hvL with rfl | hl | hr
      · exact absurd rfl hvNe
      · have := Finset.card_le_card hl.vars_subset; omega
      · have := Finset.card_le_card hr.vars_subset; omega
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hsubV s hs
    by_cases heq : dnodeOf T G i = v
    · simp only [frontierNodesAux, heq, ↓reduceIte, List.mem_singleton] at hs
      subst hs; exact ⟨hi, heq, fun _ ht => ht⟩
    · have heqL : dnodeOf T G i ≠ vL := fun h => by
        have h1 : v.vars.card ≤ (dnodeOf T G i).vars.card := Finset.card_le_card hsubV
        rw [h] at h1; omega
      have hsubL : vL.vars ⊆ (dnodeOf T G i).vars := hvL.vars_subset.trans hsubV
      simp only [frontierNodesAux, heq, ↓reduceIte, hsubV] at hs
      cases hgi : G.nodes[i]? with
      | none => rw [hgi] at hs; simp at hs
      | some nd =>
        rw [hgi] at hs
        cases nd with
        | const _ | lit _ _ => simp at hs
        | orNode kids =>
          rcases List.mem_flatMap.1 hs with ⟨c, hc, hsc⟩
          rcases props.2.1 i kids hgi hi c hc with ⟨hci, hcd⟩
          rw [frontierNodesAux_eq_of_le hwf v p₀ c i (c + 1) (by omega) (by omega)] at hsc
          rcases ih c hci (by omega) (hcd ▸ hsubV) s hsc with ⟨hsLt, hsd, hdesc⟩
          refine ⟨hsLt, hsd, fun t ht => ?_⟩
          dsimp only [frontierNodesAux]
          simp only [heqL, ↓reduceIte, hsubL, hgi]
          refine List.mem_flatMap.2 ⟨c, hc, ?_⟩
          rw [frontierNodesAux_eq_of_le hwf vL p c i (c + 1) (by omega) (by omega)]
          exact hdesc t ht
        | andNode ks =>
          rcases hcs.1.2.1 i ks hgi with ⟨l, r, rfl⟩
          have hdisj := hcs.1.1.2.1 i [l, r] hgi ⟨0, by simp⟩ ⟨1, by simp⟩ Nat.zero_lt_one
          have hch := hwf.2 i (.andNode [l, r]) hgi
          have hlk := hch l (List.mem_cons_self ..)
          have hrk := hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          dsimp only at hs
          by_cases hsubVl : v.vars ⊆ varsAt G.nodes l
          · simp only [hsubVl, ↓reduceIte] at hs
            split_ifs at hs with hevr
            swap; · simp at hs
            have hevrP : evalAt G.nodes p r = true := (evalAt_eq_of_agree_on_varsAt G.nodes r p p₀ fun w hw =>
              hpAg w fun hwv => Finset.disjoint_left.1 hdisj (hsubVl hwv) hw).trans hevr
            rw [frontierNodesAux_eq_of_le hwf v p₀ l i (l + 1) (by omega) (by omega)] at hs
            rcases ih l hlk (by omega) ((hcs.2.2.2.2 l (by omega)).symm ▸ hsubVl) s hs with ⟨hsLt, hsd, hdesc⟩
            refine ⟨hsLt, hsd, fun t ht => ?_⟩
            dsimp only [frontierNodesAux]
            simp only [heqL, ↓reduceIte, hsubL, hgi, hvL.vars_subset.trans hsubVl, hevrP, ↓reduceIte]
            rw [frontierNodesAux_eq_of_le hwf vL p l i (l + 1) (by omega) (by omega)]; exact hdesc t ht
          · simp only [hsubVl, ↓reduceIte] at hs
            by_cases hsubVr : v.vars ⊆ varsAt G.nodes r
            · simp only [hsubVr, ↓reduceIte] at hs
              split_ifs at hs with hevl
              swap; · simp at hs
              have hvLsubR : vL.vars ⊆ varsAt G.nodes r := hvL.vars_subset.trans hsubVr
              have hnotL : ¬(vL.vars ⊆ varsAt G.nodes l) := fun h1 => by
                rcases vL.vars_nonempty with ⟨w, hw⟩; exact Finset.disjoint_left.1 hdisj (h1 hw) (hvLsubR hw)
              have hevlP : evalAt G.nodes p l = true := (evalAt_eq_of_agree_on_varsAt G.nodes l p p₀ fun w hw =>
                hpAg w fun hwv => Finset.disjoint_left.1 hdisj hw (hsubVr hwv)).trans hevl
              rw [frontierNodesAux_eq_of_le hwf v p₀ r i (r + 1) (by omega) (by omega)] at hs
              rcases ih r hrk (by omega) ((hcs.2.2.2.2 r (by omega)).symm ▸ hsubVr) s hs with ⟨hsLt, hsd, hdesc⟩
              refine ⟨hsLt, hsd, fun t ht => ?_⟩
              dsimp only [frontierNodesAux]
              simp only [heqL, ↓reduceIte, hsubL, hgi, hnotL, ↓reduceIte, hvLsubR, hevlP, ↓reduceIte]
              rw [frontierNodesAux_eq_of_le hwf vL p r i (r + 1) (by omega) (by omega)]; exact hdesc t ht
            · simp only [hsubVr, ↓reduceIte] at hs; simp at hs

private theorem exists_shell_witness_and_left {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) (hnn : NoNestedOrNNF G) (hsat : AllSatNNF G)
    {u l0 r0 uL uR : Nat} {vL vR : Vtree n}
    (hu : u < G.nodes.length) (hgu : G.nodes[u]? = some (.andNode [l0, r0]))
    (hdU : dnodeOf T G u = .node vL vR)
    (hpair : (uL = l0 ∧ uR = r0) ∨ (uL = r0 ∧ uR = l0))
    (hdL : dnodeOf T G uL = vL) (hdR : dnodeOf T G uR = vR) :
    ∃ p : Fin n → Bool, uL ∈ frontierNodes T G vL p := by
  have props := isVtreeCompleteSmooth_props hcs
  have hwf := hcs.1.1.1
  have hT := hcs.1.2.2.1
  have hch := hwf.2 u (.andNode [l0, r0]) hgu
  have huLLt : uL < u := by
    rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact hch l0 (List.mem_cons_self ..)
    · rw [h1]; exact hch r0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have huRLt : uR < u := by
    rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2]; exact hch r0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rw [h2]; exact hch l0 (List.mem_cons_self ..)
  have hvSub : (Vtree.node vL vR).Subtree T := hdU ▸ props.1 u hu
  have hvVal := hvSub.isValid hT
  have hvLsub : vL.Subtree (.node vL vR) := Or.inr (Or.inl (Vtree.Subtree.refl _))
  have hvLne : vL ≠ .node vL vR := fun h => by
    have := congrArg vtreeSize h; simp only [vtreeSize] at this; have := vtreeSize_pos vR; omega
  have huRsat : ∃ q : Fin n → Bool, evalAt G.nodes q uR = true := hsat uR (by omega)
  rcases huRsat with ⟨q, hq⟩
  have huReach := hcs.2.2.1 u hu
  have hrootLt : G.root < G.nodes.length := hwf.1
  have hrootV : (Vtree.node vL vR).vars ⊆ (dnodeOf T G G.root).vars := by
    rw [← hcs.2.2.2.2 G.root hrootLt, hcs.2.2.2.1]; exact hvSub.vars_subset
  have hstepR : ∀ p : Fin n → Bool, evalAt G.nodes p uR = true →
      uL ∈ frontierNodesAux T G vL p (u + 1) u := by
    intro p hpuR
    have hLvars : vL.vars ⊆ varsAt G.nodes uL := by rw [hcs.2.2.2.2 uL (by omega), hdL]
    have hRnot : ¬(vL.vars ⊆ varsAt G.nodes uR) := fun h1 => by
      rcases vL.vars_nonempty with ⟨w, hw⟩
      exact Finset.disjoint_left.1 hvVal.2.2 hw
        (by rw [hcs.2.2.2.2 uR (by omega), hdR] at h1; exact h1 hw)
    have hLmem : uL ∈ frontierNodesAux T G vL p u uL := by
      rw [frontierNodesAux_eq_of_le hwf vL p uL u (uL + 1) (by omega) (by omega)]
      simp [frontierNodesAux, hdL]
    have hvLsubU : vL.vars ⊆ (dnodeOf T G u).vars := by rw [hdU]; exact hvLsub.vars_subset
    have hduNe : dnodeOf T G u ≠ vL := by rw [hdU]; exact hvLne.symm
    dsimp only [frontierNodesAux]
    simp only [hduNe, ↓reduceIte, hvLsubU, hgu]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hLvars, ↓reduceIte, hpuR]; exact hLmem
    · simp only [hRnot, ↓reduceIte, hLvars, hpuR]; exact hLmem
  rcases exists_shell_witness_for_node hcs hnn hsat hvSub hu huReach hdU with
    ⟨p₀, hp₀⟩ | ⟨w, wks, hwLt, hgw, huW, hdw, p₀, hp₀⟩
  · let p := BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign vR.vars q p₀
    have hpAg : ∀ z : Fin n, z ∉ (Vtree.node vL vR).vars → p z = p₀ z := fun z hz => by
      simp [p, BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign,
        show z ∉ vR.vars from fun h => hz (by simp [Vtree.vars, h])]
    have hpuR : evalAt G.nodes p uR = true := by
      have hsubR : varsAt G.nodes uR ⊆ vR.vars := by rw [hcs.2.2.2.2 uR (by omega), hdR]
      rw [evalAt_eq_of_agree_on_varsAt G.nodes uR p q fun z hz => by
        simp [p, BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign, hsubR hz]]; exact hq
    have hp₀' : u ∈ frontierNodesAux T G (.node vL vR) p₀ (G.root + 1) G.root := by
      rw [frontierNodesAux_eq_of_le hwf (.node vL vR) p₀ G.root (G.root + 1) (G.nodes.length + 1)
        (by omega) (by omega)]; exact List.mem_dedup.1 hp₀
    have hdesc := (frontierNodesAux_descend_of_mem hcs hvSub hvLsub hvLne p p₀ hpAg G.root
      hrootLt hrootV u hp₀').2.2 uL (hstepR p hpuR)
    refine ⟨p, List.mem_dedup.2 ?_⟩
    rw [frontierNodesAux_eq_of_le hwf vL p G.root (G.nodes.length + 1) (G.root + 1)
      (by omega) (by omega)]; exact hdesc
  · let p := BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign vR.vars q p₀
    have hpAg : ∀ z : Fin n, z ∉ (Vtree.node vL vR).vars → p z = p₀ z := fun z hz => by
      simp [p, BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign,
        show z ∉ vR.vars from fun h => hz (by simp [Vtree.vars, h])]
    have hpuR : evalAt G.nodes p uR = true := by
      have hsubR : varsAt G.nodes uR ⊆ vR.vars := by rw [hcs.2.2.2.2 uR (by omega), hdR]
      rw [evalAt_eq_of_agree_on_varsAt G.nodes uR p q fun z hz => by
        simp [p, BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign, hsubR hz]]; exact hq
    have hp₀' : w ∈ frontierNodesAux T G (.node vL vR) p₀ (G.root + 1) G.root := by
      rw [frontierNodesAux_eq_of_le hwf (.node vL vR) p₀ G.root (G.root + 1) (G.nodes.length + 1)
        (by omega) (by omega)]; exact List.mem_dedup.1 hp₀
    have huLtW : u < w := hwf.2 w (.orNode wks) hgw u huW
    have hstepW : uL ∈ frontierNodesAux T G vL p (w + 1) w := by
      dsimp only [frontierNodesAux]
      have hdwNe : dnodeOf T G w ≠ vL := by rw [hdw]; exact hvLne.symm
      have hdwSub : vL.vars ⊆ (dnodeOf T G w).vars := by rw [hdw]; exact hvLsub.vars_subset
      simp only [hdwNe, ↓reduceIte, hdwSub, hgw]
      refine List.mem_flatMap.2 ⟨u, huW, ?_⟩
      rw [frontierNodesAux_eq_of_le hwf vL p u w (u + 1) (by omega) (by omega)]; exact hstepR p hpuR
    have hdesc := (frontierNodesAux_descend_of_mem hcs hvSub hvLsub hvLne p p₀ hpAg G.root
      hrootLt hrootV w hp₀').2.2 uL hstepW
    refine ⟨p, List.mem_dedup.2 ?_⟩
    rw [frontierNodesAux_eq_of_le hwf vL p G.root (G.nodes.length + 1) (G.root + 1)
      (by omega) (by omega)]; exact hdesc

private theorem nodup_flatMap_disjoint {α β : Type} {f : α → List β} :
    ∀ l : List α, l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) →
      (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: t, hnd, hfa, hdisj => by
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    refine (List.nodup_append).2 ⟨hfa a (List.mem_cons_self ..),
      nodup_flatMap_disjoint t hnd.2 (fun b hb => hfa b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem _ hb) c
          (List.mem_cons_of_mem _ hc) hbc),
      fun x hxa y hyb heq => by
        subst heq
        rcases List.mem_flatMap.1 hyb with ⟨b, hb, hxb⟩
        have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
        exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hne x hxa hxb⟩

private theorem expandOrChildren_props {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) (hnn : NoNestedOrNNF G) (hsat : AllSatNNF G)
    {f : Nat} (hf : f < G.nodes.length) :
    (expandOrChildren G f).Nodup ∧
    (∀ c ∈ expandOrChildren G f,
      c < G.nodes.length ∧ dnodeOf T G c = dnodeOf T G f ∧
      (¬∃ ks : List Nat, G.nodes[c]? = some (.orNode ks))) ∧
    (∀ y : Fin n → Bool,
      evalAt G.nodes y f = true ↔ ∃ c ∈ expandOrChildren G f, evalAt G.nodes y c = true) ∧
    (∀ a b : Fin (expandOrChildren G f).length, a.val < b.val →
      ∀ y : Fin n → Bool, ¬(evalAt G.nodes y (expandOrChildren G f)[a] = true ∧
        evalAt G.nodes y (expandOrChildren G f)[b] = true)) := by
  have props := isVtreeCompleteSmooth_props hcs
  have hwf := hcs.1.1.1
  cases hgf : G.nodes[f]? with
  | none =>
    exfalso; rw [List.getElem?_eq_getElem hf] at hgf; cases hgf
  | some nd =>
    cases nd with
    | const _ =>
      exfalso; have := hcs.2.2.2.2 f hf; rw [varsAt_const _ hgf] at this
      exact absurd this.symm (Vtree.vars_nonempty _).ne_empty
    | lit _ _ | andNode _ =>
      have hchEq : expandOrChildren G f = [f] := by simp [expandOrChildren, hgf]
      refine ⟨by rw [hchEq]; exact List.nodup_singleton f,
        fun c hc => ?_, fun y => ?_, fun a b hab y => ?_⟩
      · rw [hchEq, List.mem_singleton] at hc; subst hc
        refine ⟨hf, rfl, fun ⟨ks, hks⟩ => by rw [hgf] at hks; cases hks⟩
      · simp [hchEq]
      · have : (expandOrChildren G f).length = 1 := by rw [hchEq]; rfl
        have := a.isLt; have := b.isLt; omega
    | orNode kids =>
      have hchEq : expandOrChildren G f = kids := by simp [expandOrChildren, hgf]
      have hch := hwf.2 f (.orNode kids) hgf
      have hnodup : kids.Nodup := by
        apply List.nodup_iff_injective_getElem.2
        intro a b heq
        by_contra hne
        have hlt : a.val < b.val ∨ b.val < a.val := by
          rcases Nat.lt_trichotomy a.val b.val with h1 | h2 | h3
          · exact Or.inl h1
          · exact absurd (Fin.ext h2) hne
          · exact Or.inr h3
        dsimp only at heq
        rcases hlt with hab | hab
        · have haLt : kids[a] < G.nodes.length := Nat.lt_trans (hch kids[a] (List.getElem_mem a.isLt)) hf
          rcases hsat kids[a] haLt with ⟨y, hy⟩
          exact hcs.1.1.2.2 f kids hgf a b hab y ⟨hy, heq ▸ hy⟩
        · have hbLt : kids[b] < G.nodes.length := Nat.lt_trans (hch kids[b] (List.getElem_mem b.isLt)) hf
          rcases hsat kids[b] hbLt with ⟨y, hy⟩
          exact hcs.1.1.2.2 f kids hgf b a hab y ⟨hy, heq.symm ▸ hy⟩
      refine ⟨by rw [hchEq]; exact hnodup, fun c hc => ?_, fun y => ?_, fun a b hab y => ?_⟩
      · rw [hchEq] at hc
        have hlt := hch c hc
        exact ⟨Nat.lt_trans hlt hf, (props.2.1 f kids hgf hf c hc).2, hnn f kids hgf c hc⟩
      · rw [hchEq, evalAt_orNode hgf hch, List.any_eq_true]
      · have hlen : (expandOrChildren G f).length = kids.length := by rw [hchEq]
        have haK : a.val < kids.length := hlen ▸ a.isLt
        have hbK : b.val < kids.length := hlen ▸ b.isLt
        have hgetA : (expandOrChildren G f)[a] = kids[a.val]'haK := by simp [hchEq]
        have hgetB : (expandOrChildren G f)[b] = kids[b.val]'hbK := by simp [hchEq]
        rw [hgetA, hgetB]
        exact hcs.1.1.2.2 f kids hgf ⟨a.val, haK⟩ ⟨b.val, hbK⟩ hab y

private theorem rPlusNodes_props {n : Nat} {T : Vtree n} {D Dbar : NNF n}
    (H : Sim1Hyp T D Dbar) {v : Vtree n} (hv : v.Subtree T) (p : Fin n → Bool) :
    let rpD := rPlusNodes T D v p
    let rpDb := rPlusNodes T Dbar v p
    rpD.Nodup ∧ rpDb.Nodup ∧
    (∀ c ∈ rpD, c < D.nodes.length ∧ dnodeOf T D c = v ∧
      (¬∃ ks : List Nat, D.nodes[c]? = some (.orNode ks)) ∧
      ∃ y : Fin n → Bool, evalAt D.nodes y c = true) ∧
    (∀ c ∈ rpDb, c < Dbar.nodes.length ∧ dnodeOf T Dbar c = v ∧
      (¬∃ ks : List Nat, Dbar.nodes[c]? = some (.orNode ks)) ∧
      ∃ y : Fin n → Bool, evalAt Dbar.nodes y c = true) ∧
    (∀ a b : Fin rpD.length, a.val < b.val →
      ∀ y : Fin n → Bool, ¬(evalAt D.nodes y rpD[a] = true ∧ evalAt D.nodes y rpD[b] = true)) ∧
    (∀ a b : Fin rpDb.length, a.val < b.val →
      ∀ y : Fin n → Bool, ¬(evalAt Dbar.nodes y rpDb[a] = true ∧
        evalAt Dbar.nodes y rpDb[b] = true)) ∧
    (∀ c ∈ rpD, ∀ w ∈ rpDb, ∀ y : Fin n → Bool,
      ¬(evalAt D.nodes y c = true ∧ evalAt Dbar.nodes y w = true)) ∧
    (∀ y : Fin n → Bool,
      (∃ c ∈ rpD, evalAt D.nodes y c = true) ∨
      (∃ w ∈ rpDb, evalAt Dbar.nodes y w = true)) := by
  have mkSingle : ∀ {G : NNF n} (hcs : IsVtreeCompleteSmooth T G) (hnn : NoNestedOrNNF G)
      (hsat : AllSatNNF G),
      (rPlusNodes T G v p).Nodup ∧
      (∀ c ∈ rPlusNodes T G v p, c < G.nodes.length ∧ dnodeOf T G c = v ∧
        (¬∃ ks : List Nat, G.nodes[c]? = some (.orNode ks)) ∧
        ∃ y : Fin n → Bool, evalAt G.nodes y c = true) ∧
      (∀ a b : Fin (rPlusNodes T G v p).length, a.val < b.val →
        ∀ y : Fin n → Bool, ¬(evalAt G.nodes y (rPlusNodes T G v p)[a] = true ∧
          evalAt G.nodes y (rPlusNodes T G v p)[b] = true)) ∧
      (∀ y : Fin n → Bool,
        evalNNF G (BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign v.vars y p) = true ↔
          ∃ c ∈ rPlusNodes T G v p, evalAt G.nodes y c = true) := by
    intro G hcs hnn hsat
    have hfr := bf21_prop2_frontier_disjoint hcs hv p
    have hnodup : (rPlusNodes T G v p).Nodup := by
      apply nodup_flatMap_disjoint _ hfr.1
      · intro f hf
        exact (expandOrChildren_props hcs hnn hsat (hfr.2.1 f hf).1).1
      · intro f1 hf1 f2 hf2 hne c hc1 hc2
        have hcLt := (expandOrChildren_props hcs hnn hsat (hfr.2.1 f1 hf1).1).2.1 c hc1 |>.1
        rcases hsat c hcLt with ⟨y, hy⟩
        have hy1 := (expandOrChildren_props hcs hnn hsat (hfr.2.1 f1 hf1).1).2.2.1 y |>.2 ⟨c, hc1, hy⟩
        have hy2 := (expandOrChildren_props hcs hnn hsat (hfr.2.1 f2 hf2).1).2.2.1 y |>.2 ⟨c, hc2, hy⟩
        exact hfr.2.2 f1 hf1 f2 hf2 hne y ⟨hy1, hy2⟩
    refine ⟨hnodup, fun c hc => ?_, fun a b hab y => ?_, fun y => ?_⟩
    · rcases List.mem_flatMap.1 hc with ⟨f, hf, hcf⟩
      have hfPr := hfr.2.1 f hf
      have hcPr := (expandOrChildren_props hcs hnn hsat hfPr.1).2.1 c hcf
      exact ⟨hcPr.1, hcPr.2.1.trans hfPr.2.1, hcPr.2.2, hsat c hcPr.1⟩
    · have haMem : (rPlusNodes T G v p)[a] ∈ rPlusNodes T G v p := List.getElem_mem a.isLt
      have hbMem : (rPlusNodes T G v p)[b] ∈ rPlusNodes T G v p := List.getElem_mem b.isLt
      have hneIdx : (rPlusNodes T G v p)[a] ≠ (rPlusNodes T G v p)[b] := by
        intro heq
        have := (List.nodup_iff_injective_getElem.1 hnodup) heq
        have : a.val = b.val := congrArg Fin.val this; omega
      rcases List.mem_flatMap.1 haMem with ⟨f1, hf1, hca⟩
      rcases List.mem_flatMap.1 hbMem with ⟨f2, hf2, hcb⟩
      rintro ⟨hya, hyb⟩
      by_cases hfEq : f1 = f2
      · subst hfEq
        have hex := expandOrChildren_props hcs hnn hsat (hfr.2.1 f1 hf1).1
        rcases List.getElem_of_mem hca with ⟨pa, hpa, haE⟩
        rcases List.getElem_of_mem hcb with ⟨pb, hpb, hbE⟩
        have hpne : pa ≠ pb := fun h => by
          subst h; apply hneIdx; rw [← haE, ← hbE]
        rcases Nat.lt_trichotomy pa pb with hlt | heq' | hgt
        · exact hex.2.2.2 ⟨pa, hpa⟩ ⟨pb, hpb⟩ hlt y ⟨haE ▸ hya, hbE ▸ hyb⟩
        · exact hpne heq'
        · exact hex.2.2.2 ⟨pb, hpb⟩ ⟨pa, hpa⟩ hgt y ⟨hbE ▸ hyb, haE ▸ hya⟩
      · have hy1 := (expandOrChildren_props hcs hnn hsat (hfr.2.1 f1 hf1).1).2.2.1 y |>.2
          ⟨_, hca, hya⟩
        have hy2 := (expandOrChildren_props hcs hnn hsat (hfr.2.1 f2 hf2).1).2.2.1 y |>.2
          ⟨_, hcb, hyb⟩
        exact hfr.2.2 f1 hf1 f2 hf2 hfEq y ⟨hy1, hy2⟩
    · rw [bf21_prop3_frontier_partition hcs hv p y]
      constructor
      · rintro ⟨f, ⟨hf, hyf⟩, _⟩
        have hyEx := (expandOrChildren_props hcs hnn hsat (hfr.2.1 f hf).1).2.2.1 y |>.1 hyf
        rcases hyEx with ⟨c, hc, hyc⟩
        exact ⟨c, List.mem_flatMap.2 ⟨f, hf, hc⟩, hyc⟩
      · rintro ⟨c, hc, hyc⟩
        rcases List.mem_flatMap.1 hc with ⟨f, hf, hcf⟩
        have hyf := (expandOrChildren_props hcs hnn hsat (hfr.2.1 f hf).1).2.2.1 y |>.2 ⟨c, hcf, hyc⟩
        refine ⟨f, ⟨hf, hyf⟩, fun f' ⟨hf', hyf'⟩ => ?_⟩
        by_contra hne
        exact hfr.2.2 f' hf' f hf hne y ⟨hyf', hyf⟩
  have sD := mkSingle H.smD H.nnD H.satD
  have sDb := mkSingle H.smDb H.nnDb H.satDb
  refine ⟨sD.1, sDb.1, sD.2.1, sDb.2.1, sD.2.2.1, sDb.2.2.1,
    fun c hc w hw y ⟨hyc, hyw⟩ => ?_, fun y => ?_⟩
  · have h1 := (sD.2.2.2 y).2 ⟨c, hc, hyc⟩
    have h2 := (sDb.2.2.2 y).2 ⟨w, hw, hyw⟩
    rw [H.comp, h1] at h2; cases h2
  · cases hev : evalNNF D (BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign v.vars y p)
    · right; apply (sDb.2.2.2 y).1; rw [H.comp, hev]; rfl
    · left; exact (sD.2.2.2 y).1 hev

private theorem rPlusPlusNodes_props {n : Nat} {T : Vtree n} {D Dbar : NNF n}
    (H : Sim1Hyp T D Dbar) {v : Vtree n} (hv : v.Subtree T) (p : Fin n → Bool)
    {uL : Nat} (huL : uL ∈ frontierNodes T D v p) :
    let rpp := rPlusPlusNodes T D v p uL
    let rpDb := rPlusNodes T Dbar v p
    rpp.Nodup ∧ uL ∉ rpp ∧ 1 + rpp.length ≤ D.nodes.length ∧
    (∀ c ∈ rpp, c < D.nodes.length ∧ dnodeOf T D c = v ∧
      ∃ y : Fin n → Bool, evalAt D.nodes y c = true) ∧
    (∀ c ∈ rpp, ∀ y : Fin n → Bool, ¬(evalAt D.nodes y uL = true ∧ evalAt D.nodes y c = true)) ∧
    (∀ a b : Fin rpp.length, a.val < b.val →
      ∀ y : Fin n → Bool, ¬(evalAt D.nodes y rpp[a] = true ∧ evalAt D.nodes y rpp[b] = true)) ∧
    (∀ w ∈ rpDb, ∀ y : Fin n → Bool, ¬(evalAt D.nodes y uL = true ∧ evalAt Dbar.nodes y w = true)) ∧
    (∀ c ∈ rpp, ∀ w ∈ rpDb, ∀ y : Fin n → Bool,
      ¬(evalAt D.nodes y c = true ∧ evalAt Dbar.nodes y w = true)) ∧
    (∀ y : Fin n → Bool,
      evalAt D.nodes y uL = true ∨
      (∃ c ∈ rpp, evalAt D.nodes y c = true) ∨
      (∃ w ∈ rpDb, evalAt Dbar.nodes y w = true)) := by
  have hfr := bf21_prop2_frontier_disjoint H.smD hv p
  have hrp := rPlusNodes_props H hv p
  have hnodup : (rPlusPlusNodes T D v p uL).Nodup := by
    apply nodup_flatMap_disjoint _ (hfr.1.filter _)
    · intro f hf; exact (expandOrChildren_props H.smD H.nnD H.satD (hfr.2.1 f (List.mem_filter.1 hf).1).1).1
    · intro f1 hf1 f2 hf2 hne c hc1 hc2
      have h1M := (List.mem_filter.1 hf1).1; have h2M := (List.mem_filter.1 hf2).1
      rcases H.satD c ((expandOrChildren_props H.smD H.nnD H.satD (hfr.2.1 f1 h1M).1).2.1 c hc1).1 with ⟨y, hy⟩
      exact hfr.2.2 f1 h1M f2 h2M hne y
        ⟨((expandOrChildren_props H.smD H.nnD H.satD (hfr.2.1 f1 h1M).1).2.2.1 y).2 ⟨c, hc1, hy⟩,
         ((expandOrChildren_props H.smD H.nnD H.satD (hfr.2.1 f2 h2M).1).2.2.1 y).2 ⟨c, hc2, hy⟩⟩
  have huLLt : uL < D.nodes.length := (hfr.2.1 uL huL).1
  have huLNotIn : uL ∉ rPlusPlusNodes T D v p uL := fun hc => by
    rcases List.mem_flatMap.1 hc with ⟨f, hf, hcf⟩; rw [List.mem_filter] at hf
    rcases H.satD uL huLLt with ⟨y, hy⟩
    exact hfr.2.2 uL huL f hf.1 (by simpa using hf.2 : f ≠ uL).symm y
      ⟨hy, ((expandOrChildren_props H.smD H.nnD H.satD (hfr.2.1 f hf.1).1).2.2.1 y).2 ⟨uL, hcf, hy⟩⟩
  have hlen : 1 + (rPlusPlusNodes T D v p uL).length ≤ D.nodes.length := by
    have hsub : insert uL (rPlusPlusNodes T D v p uL).toFinset ⊆ Finset.range D.nodes.length := fun c hc => by
      rcases Finset.mem_insert.1 hc with rfl | hc'
      · exact Finset.mem_range.2 huLLt
      · rcases List.mem_flatMap.1 (List.mem_toFinset.1 hc') with ⟨f, hf, hcf⟩
        exact Finset.mem_range.2
          ((expandOrChildren_props H.smD H.nnD H.satD (hfr.2.1 f (List.mem_filter.1 hf).1).1).2.1 c hcf).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [huLNotIn]),
      List.toFinset_card_of_nodup hnodup, Finset.card_range] at hcard; omega
  have hmemRp : ∀ c ∈ rPlusPlusNodes T D v p uL, c ∈ rPlusNodes T D v p := fun c hc => by
    rcases List.mem_flatMap.1 hc with ⟨f, hf, hcf⟩; exact List.mem_flatMap.2 ⟨f, (List.mem_filter.1 hf).1, hcf⟩
  refine ⟨hnodup, huLNotIn, hlen,
    (fun c hc => let h := hrp.2.2.1 c (hmemRp c hc); ⟨h.1, h.2.1, h.2.2.2⟩),
    (fun c hc y ⟨hyu, hyc⟩ => by
      rcases List.mem_flatMap.1 hc with ⟨f, hf, hcf⟩; rw [List.mem_filter] at hf
      exact hfr.2.2 uL huL f hf.1 (by simpa using hf.2 : f ≠ uL).symm y
        ⟨hyu, ((expandOrChildren_props H.smD H.nnD H.satD (hfr.2.1 f hf.1).1).2.2.1 y).2 ⟨c, hcf, hyc⟩⟩),
    (fun a b hab y ⟨hya, hyb⟩ => by
      rcases List.getElem_of_mem (hmemRp _ (List.getElem_mem a.isLt)) with ⟨ia, hia, haE⟩
      rcases List.getElem_of_mem (hmemRp _ (List.getElem_mem b.isLt)) with ⟨ib, hib, hbE⟩
      have hne : (rPlusPlusNodes T D v p uL)[a] ≠ (rPlusPlusNodes T D v p uL)[b] := fun heq => by
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnodup) heq); omega
      rcases Nat.lt_trichotomy ia ib with hlt | heq | hgt
      · exact hrp.2.2.2.2.1 ⟨ia, hia⟩ ⟨ib, hib⟩ hlt y ⟨haE ▸ hya, hbE ▸ hyb⟩
      · subst heq
        exact absurd (by
          change (rPlusPlusNodes T D v p uL)[a.val] = (rPlusPlusNodes T D v p uL)[b.val]
          rw [← haE, ← hbE]) hne
      · exact hrp.2.2.2.2.1 ⟨ib, hib⟩ ⟨ia, hia⟩ hgt y ⟨hbE ▸ hyb, haE ▸ hya⟩),
    (fun w hw y ⟨hyu, hyw⟩ => by
      have h1 := (bf21_prop3_frontier_partition H.smD hv p y).2 ⟨uL, ⟨huL, hyu⟩, fun f' ⟨hf', hyf'⟩ => by
        by_contra hne; exact hfr.2.2 f' hf' uL huL hne y ⟨hyf', hyu⟩⟩
      rcases List.mem_flatMap.1 hw with ⟨g, hg, hwg⟩; have hfrDb := bf21_prop2_frontier_disjoint H.smDb hv p
      have hyg := ((expandOrChildren_props H.smDb H.nnDb H.satDb (hfrDb.2.1 g hg).1).2.2.1 y).2 ⟨w, hwg, hyw⟩
      have h2 := (bf21_prop3_frontier_partition H.smDb hv p y).2 ⟨g, ⟨hg, hyg⟩, fun g' ⟨hg', hyg'⟩ => by
        by_contra hne; exact hfrDb.2.2 g' hg' g hg hne y ⟨hyg', hyg⟩⟩
      rw [H.comp, h1] at h2; cases h2),
    (fun c hc w hw y => hrp.2.2.2.2.2.2.1 c (hmemRp c hc) w hw y),
    (fun y => by
      cases hev : evalNNF D (BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign v.vars y p)
      · right; right
        have hevDb : evalNNF Dbar (BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign v.vars y p) = true := by
          rw [H.comp, hev]; rfl
        rcases (bf21_prop3_frontier_partition H.smDb hv p y).1 hevDb with ⟨g, ⟨hg, hyg⟩, _⟩
        have hfrDb := bf21_prop2_frontier_disjoint H.smDb hv p
        rcases (expandOrChildren_props H.smDb H.nnDb H.satDb (hfrDb.2.1 g hg).1).2.2.1 y |>.1 hyg with
          ⟨w, hwg, hyw⟩
        exact ⟨w, List.mem_flatMap.2 ⟨g, hg, hwg⟩, hyw⟩
      · rcases (bf21_prop3_frontier_partition H.smD hv p y).1 hev with ⟨f, ⟨hf, hyf⟩, _⟩
        by_cases hfu : f = uL
        · subst hfu; exact Or.inl hyf
        · right; left
          rcases (expandOrChildren_props H.smD H.nnD H.satD (hfr.2.1 f hf).1).2.2.1 y |>.1
            hyf with ⟨c, hcf, hyc⟩
          exact ⟨c, List.mem_flatMap.2 ⟨f, List.mem_filter.2 ⟨hf, by simp [hfu]⟩, hcf⟩, hyc⟩)⟩

/-- Topological rank for `Simulation 1`: `2 * vtreeSize (dnodeOf T G u) + (1 if orNode else 0)`. -/
def nnfNodeRank {n : Nat} (T : Vtree n) (G : NNF n) (u : Nat) : Nat :=
  2 * vtreeSize (dnodeOf T G u) +
    match G.nodes[u]? with
    | some (.orNode _) => 1
    | _ => 0

/-- Compiles a vertex `u` with `|(dnodeOf T G u).vars| ≤ 2` directly via `Fact 2` (`≤ 5` nodes). -/
noncomputable def compileSmallNode {n : Nat} (T : Vtree n) (G : NNF n) (u : Nat)
    (acc : List (SDDNode (n + vtreeAuxCount T))) :
    List (SDDNode (n + vtreeAuxCount T)) × Nat :=
  let m := vtreeAuxCount T
  match dnodeOf T G u with
  | .leaf w =>
      let b0 := evalAt G.nodes (fun _ => false) u
      let b1 := evalAt G.nodes (fun z => decide (z = w)) u
      emit1VarSDD acc (liftVar m w) b0 b1
  | .node (.leaf w1) (.leaf w2) =>
      let a00 : Fin n → Bool := fun _ => false
      let a01 : Fin n → Bool := fun z => decide (z = w2)
      let a10 : Fin n → Bool := fun z => decide (z = w1)
      let a11 : Fin n → Bool := fun z => decide (z = w1 || z = w2)
      emit2VarSDD acc (liftVar m w1) (liftVar m w2)
        (evalAt G.nodes a00 u) (evalAt G.nodes a01 u)
        (evalAt G.nodes a10 u) (evalAt G.nodes a11 u)
  | _ => (acc ++ [.const false], acc.length)

/-- Compiles a vertex `u` with `3 ≤ |(dnodeOf T G u).vars|` via `Simulation 1` Items 2–3. -/
noncomputable def compileLargeNode {n : Nat} (T : Vtree n) (G Gbar : NNF n) (u : Nat)
    (mpG mpGb : List Nat) (acc : List (SDDNode (n + vtreeAuxCount T))) :
    List (SDDNode (n + vtreeAuxCount T)) × Nat :=
  let v := dnodeOf T G u
  match G.nodes[u]? with
  | some (.orNode kids) =>
      let p : Fin n → Bool :=
        open Classical in
        if h : ∃ p : Fin n → Bool, u ∈ frontierNodes T G v p then Classical.choose h
        else fun _ => false
      let elems :=
        (rPlusNodes T G v p).map (fun u' => (mpG.getD u' 0, if u' ∈ kids then 0 else 1)) ++
        (rPlusNodes T Gbar v p).map (fun w => (mpGb.getD w 0, 1))
      (acc ++ [.decomp (sim1NodeVtree T v true) elems], acc.length)
  | some (.andNode [l0, r0]) =>
      match v with
      | .node vL _ =>
          let uL := if dnodeOf T G l0 = vL then l0 else r0
          let uR := if dnodeOf T G l0 = vL then r0 else l0
          let p : Fin n → Bool :=
            open Classical in
            if h : ∃ p : Fin n → Bool, uL ∈ frontierNodes T G vL p then Classical.choose h
            else fun _ => false
          let elems :=
            (mpG.getD uL 0, mpG.getD uR 0) ::
            ((rPlusPlusNodes T G vL p uL).map (fun u' => (mpG.getD u' 0, 1)) ++
             (rPlusNodes T Gbar vL p).map (fun w => (mpGb.getD w 0, 1)))
          (acc ++ [.decomp (sim1NodeVtree T v false) elems], acc.length)
      | _ => (acc ++ [.const false], acc.length)
  | _ => (acc ++ [.const false], acc.length)

/-- Compiles vertex `u` on `side` (`false` for `D`, `true` for `Dbar`) if its rank equals `r`. -/
noncomputable def compileVertexOfSide {n : Nat} (T : Vtree n) (D Dbar : NNF n)
    (side : Bool) (r u : Nat)
    (st : List (SDDNode (n + vtreeAuxCount T)) × List Nat × List Nat) :
    List (SDDNode (n + vtreeAuxCount T)) × List Nat × List Nat :=
  if side then
    if nnfNodeRank T Dbar u == r then
      let res :=
        if (dnodeOf T Dbar u).vars.card ≤ 2 then compileSmallNode T Dbar u st.1
        else compileLargeNode T Dbar D u st.2.2 st.2.1 st.1
      (res.1, st.2.1, st.2.2.set u res.2)
    else st
  else
    if nnfNodeRank T D u == r then
      let res :=
        if (dnodeOf T D u).vars.card ≤ 2 then compileSmallNode T D u st.1
        else compileLargeNode T D Dbar u st.2.1 st.2.2 st.1
      (res.1, st.2.1.set u res.2, st.2.2)
    else st

/-- Compiles vertices `0 .. k - 1` of `side` at rank `r`. -/
noncomputable def compileSidePrefix {n : Nat} (T : Vtree n) (D Dbar : NNF n)
    (side : Bool) (r : Nat) :
    Nat → List (SDDNode (n + vtreeAuxCount T)) × List Nat × List Nat →
      List (SDDNode (n + vtreeAuxCount T)) × List Nat × List Nat
  | 0, st => st
  | k + 1, st =>
      let st0 := compileSidePrefix T D Dbar side r k st
      compileVertexOfSide T D Dbar side r k st0

/-- Runs `compileSidePrefix` for `D` and `Dbar` over all ranks `< R`. -/
noncomputable def compileRanksLoop {n : Nat} (T : Vtree n) (D Dbar : NNF n) :
    Nat → List (SDDNode (n + vtreeAuxCount T)) × List Nat × List Nat →
      List (SDDNode (n + vtreeAuxCount T)) × List Nat × List Nat
  | 0, st => st
  | r + 1, st =>
      let st0 := compileRanksLoop T D Dbar r st
      let st1 := compileSidePrefix T D Dbar false r D.nodes.length st0
      compileSidePrefix T D Dbar true r Dbar.nodes.length st1

/-- **`Simulation 1` (`Bollig–Farenholtz §4.2`):** compiles a pair of complementary vtree-complete
smooth, simple structured `d-DNNF`s `(D, Dbar)` wrt `T` into an equivalent `SDD` respecting
`augmentVtree T` of quadratic size `O((|D| + |Dbar|)^2)`. -/
noncomputable def sim1Compile {n : Nat} (T : Vtree n) (D Dbar : NNF n) :
    SDD (n + vtreeAuxCount T) :=
  let init := ([SDDNode.const true, SDDNode.const false],
    List.replicate D.nodes.length 0, List.replicate Dbar.nodes.length 0)
  let fin := compileRanksLoop T D Dbar (2 * vtreeSize T + 2) init
  ⟨fin.1, fin.2.1.getD D.root 0⟩

private structure Sim1BaseInv {n : Nat} (T : Vtree n)
    (acc : List (SDDNode (n + vtreeAuxCount T))) : Prop where
  cTrue : acc[0]? = some (.const true)
  cFalse : acc[1]? = some (.const false)
  lenGe2 : 2 ≤ acc.length
  wf : ∀ (i : Nat) u elems, acc[i]? = some (SDDNode.decomp u elems) → ∀ e ∈ elems, e.1 < i ∧ e.2 < i
  litOrig : ∀ (i : Nat) w pos, acc[i]? = some (SDDNode.lit w pos) → w.val < n

private def Sim1AllLt {n : Nat} (T : Vtree n) (G : NNF n) (r : Nat)
    (acc : List (SDDNode (n + vtreeAuxCount T))) (mp : List Nat) : Prop :=
  mp.length = G.nodes.length ∧
  ∀ u : Nat, u < G.nodes.length → nnfNodeRank T G u < r →
    let idx := mp.getD u 0
    idx < acc.length ∧
    RespectsSubtree acc (sim1NodeVtree T (dnodeOf T G u)
      (match G.nodes[u]? with | some (.orNode _) => true | _ => false)) idx ∧
    ∀ x : Fin (n + vtreeAuxCount T) → Bool, evalSDDAt acc x idx = evalAt G.nodes (projAssign x) u

private theorem Sim1AllLt.append {n : Nat} {T : Vtree n} {G : NNF n} {r : Nat}
    {acc ext : List (SDDNode (n + vtreeAuxCount T))} {mp : List Nat}
    (h : Sim1AllLt T G r acc mp) : Sim1AllLt T G r (acc ++ ext) mp := by
  refine ⟨h.1, fun u hu hr => ?_⟩
  rcases h.2 u hu hr with ⟨hLt, hResp, hEv⟩
  exact ⟨by rw [List.length_append]; omega, RespectsSubtree.append_prefix hLt hResp,
    fun x => by rw [evalSDDAt_append_prefix acc ext x _ hLt]; exact hEv x⟩

private theorem Sim1AllLt.weaken {n : Nat} {T : Vtree n} {G : NNF n} {r1 r2 : Nat}
    {acc : List (SDDNode (n + vtreeAuxCount T))} {mp : List Nat}
    (h : Sim1AllLt T G r2 acc mp) (hle : r1 ≤ r2) : Sim1AllLt T G r1 acc mp :=
  ⟨h.1, fun u hu hr => h.2 u hu (Nat.lt_of_lt_of_le hr hle)⟩

private theorem Sim1BaseInv.pushDecomp {n : Nat} {T : Vtree n}
    {acc : List (SDDNode (n + vtreeAuxCount T))} (h : Sim1BaseInv T acc)
    (u : Vtree (n + vtreeAuxCount T)) (elems : List (Nat × Nat))
    (hch : ∀ e ∈ elems, e.1 < acc.length ∧ e.2 < acc.length) :
    Sim1BaseInv T (acc ++ [.decomp u elems]) := by
  have hlen := h.lenGe2
  refine ⟨by rw [List.getElem?_append_left (by omega)]; exact h.cTrue,
    by rw [List.getElem?_append_left (by omega)]; exact h.cFalse,
    by simp; omega, fun i u0 elems0 hi e he => ?_, fun i w pos hi => ?_⟩
  · by_cases hlt : i < acc.length
    · rw [List.getElem?_append_left hlt] at hi; exact h.wf i u0 elems0 hi e he
    · have hieq : i = acc.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
      subst hieq; simp only [List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, SDDNode.decomp.injEq] at hi
      rcases hi with ⟨_, rfl⟩; exact hch e he
  · by_cases hlt : i < acc.length
    · rw [List.getElem?_append_left hlt] at hi; exact h.litOrig i w pos hi
    · have hieq : i = acc.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
      subst hieq; simp at hi

private theorem Sim1BaseInv.append_ext {n : Nat} {T : Vtree n}
    {acc ext : List (SDDNode (n + vtreeAuxCount T))} (h : Sim1BaseInv T acc)
    (hwfE : ∀ i u0 elems0, acc.length ≤ i → (acc ++ ext)[i]? = some (.decomp u0 elems0) →
      ∀ e ∈ elems0, e.1 < i ∧ e.2 < i)
    (hlitE : ∀ i w' pos, acc.length ≤ i → (acc ++ ext)[i]? = some (.lit w' pos) → w'.val < n) :
    Sim1BaseInv T (acc ++ ext) :=
  have hlen := h.lenGe2
  ⟨by rw [List.getElem?_append_left (by omega)]; exact h.cTrue,
   by rw [List.getElem?_append_left (by omega)]; exact h.cFalse,
   by simp; omega,
   fun i u0 elems0 hi e he => if hlt : i < acc.length then
     h.wf i u0 elems0 (by rwa [List.getElem?_append_left hlt] at hi) e he
     else hwfE i u0 elems0 (Nat.le_of_not_lt hlt) hi e he,
   fun i w' pos hi => if hlt : i < acc.length then
     h.litOrig i w' pos (by rwa [List.getElem?_append_left hlt] at hi)
     else hlitE i w' pos (Nat.le_of_not_lt hlt) hi⟩

private theorem nodup_len_le {l : List Nat} {m : Nat} (hn : l.Nodup) (hm : ∀ c ∈ l, c < m) :
    l.length ≤ m := by
  have hsub : l.toFinset ⊆ Finset.range m := fun c hc => Finset.mem_range.2 (hm c (List.mem_toFinset.1 hc))
  have := Finset.card_le_card hsub; rwa [List.toFinset_card_of_nodup hn, Finset.card_range] at this

private theorem vtree_eq_leaf_of_card_eq_one {n : Nat} {v : Vtree n} (hv : v.IsValid)
    (hc : v.vars.card = 1) : ∃ w : Fin n, v = .leaf w := by
  cases v with
  | leaf w => exact ⟨w, rfl⟩
  | node l r =>
    exfalso
    have hcard : (Vtree.node l r).vars.card = l.vars.card + r.vars.card := by
      rw [Vtree.vars, Finset.card_union_of_disjoint hv.2.2]
    have h1 := Finset.card_pos.2 l.vars_nonempty
    have h2 := Finset.card_pos.2 r.vars_nonempty
    omega

private theorem compileSmallNode_spec {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) {u : Nat} (hu : u < G.nodes.length)
    (hcard : (dnodeOf T G u).vars.card ≤ 2)
    (acc : List (SDDNode (n + vtreeAuxCount T))) (hb : Sim1BaseInv T acc) :
    let res := compileSmallNode T G u acc
    (∃ ext, res.1 = acc ++ ext ∧ ext.length ≤ 5) ∧
    (SDD.mk res.1 0).decompSize ≤ (SDD.mk acc 0).decompSize + 2 ∧
    Sim1BaseInv T res.1 ∧
    res.2 < res.1.length ∧
    RespectsSubtree res.1 (sim1NodeVtree T (dnodeOf T G u)
      (match G.nodes[u]? with | some (.orNode _) => true | _ => false)) res.2 ∧
    ∀ x : Fin (n + vtreeAuxCount T) → Bool,
      evalSDDAt res.1 x res.2 = evalAt G.nodes (projAssign x) u := by
  have props := isVtreeCompleteSmooth_props hcs
  have hT := hcs.1.2.2.1
  have hvSub := props.1 u hu
  have hvVal := hvSub.isValid hT
  have hm := vtreeAuxCount T
  have hnot3 : ¬3 ≤ (dnodeOf T G u).vars.card := by omega
  have hsimEq : sim1NodeVtree T (dnodeOf T G u)
      (match G.nodes[u]? with | some (.orNode _) => true | _ => false) =
      augVtreeOuter T (dnodeOf T G u) := by
    rw [augVtreeOuter_eq_of_vars_le2 T _ hnot3]
    simp [sim1NodeVtree, hnot3]
  have hlenB := hb.lenGe2
  cases hv : dnodeOf T G u with
  | leaf w =>
    have hsimL : sim1NodeVtree T (.leaf w)
        (match G.nodes[u]? with | some (.orNode _) => true | _ => false) =
        .leaf (liftVar (vtreeAuxCount T) w) := by
      simp [sim1NodeVtree, augVtreeInner, augNodeInnerOf, Vtree.vars]
    set b0 := evalAt G.nodes (fun _ => false) u
    set b1 := evalAt G.nodes (fun z => decide (z = w)) u
    have hsp := emit1VarSDD_spec acc (liftVar (vtreeAuxCount T) w) b0 b1
    have hcomp : compileSmallNode T G u acc =
        emit1VarSDD acc (liftVar (vtreeAuxCount T) w) b0 b1 := by
      simp [compileSmallNode, hv, b0, b1]
    rw [hcomp]
    rcases hsp with ⟨⟨ext, hext, hlen⟩, _, hrLt, hdec, hresp, hnowf, hlit, hev⟩
    have hdec' : (SDD.mk (emit1VarSDD acc (liftVar (vtreeAuxCount T) w) b0 b1).1 0).decompSize =
        (SDD.mk acc 0).decompSize := hdec
    refine ⟨⟨ext, hext, by omega⟩, by omega,
      hext ▸ hb.append_ext
        (fun i u0 elems0 hge hi _ _ => absurd (hext ▸ hi) (fun hi' => hnowf i u0 elems0 hge hi'))
        (fun i w' pos hge hi => by rw [hlit i w' pos hge (hext ▸ hi), liftVar]; exact w.isLt),
      hrLt, ?_, fun x => ?_⟩
    · rw [hsimL]; exact hresp
    · rw [hev x]
      have hvarsU : varsAt G.nodes u = {w} := by rw [hcs.2.2.2.2 u hu, hv]; rfl
      have hxwEq : x (liftVar (vtreeAuxCount T) w) = projAssign x w := rfl
      rw [hxwEq]
      cases hxw : projAssign x w
      · simpa [hxw] using evalAt_eq_of_agree_on_varsAt G.nodes u (fun _ => false) (projAssign x)
          (fun z hz => by rw [hvarsU, Finset.mem_singleton] at hz; subst hz; simp [hxw])
      · simpa [hxw] using evalAt_eq_of_agree_on_varsAt G.nodes u (fun z => decide (z = w))
          (projAssign x) (fun z hz => by
            rw [hvarsU, Finset.mem_singleton] at hz; subst hz; simp [hxw])
  | node l r =>
    rw [hv] at hvVal hcard
    have hcardS : l.vars.card + r.vars.card ≤ 2 := by
      rw [Vtree.vars, Finset.card_union_of_disjoint hvVal.2.2] at hcard; exact hcard
    have hl1 : l.vars.card = 1 := by
      have := Finset.card_pos.2 l.vars_nonempty
      have := Finset.card_pos.2 r.vars_nonempty; omega
    have hr1 : r.vars.card = 1 := by
      have := Finset.card_pos.2 l.vars_nonempty
      have := Finset.card_pos.2 r.vars_nonempty; omega
    rcases vtree_eq_leaf_of_card_eq_one hvVal.1 hl1 with ⟨w1, rfl⟩
    rcases vtree_eq_leaf_of_card_eq_one hvVal.2.1 hr1 with ⟨w2, rfl⟩
    have hcard12 : ¬3 ≤ (Vtree.node (.leaf w1) (.leaf w2)).vars.card := by
      simp only [Vtree.vars]
      have hle : ({w1} ∪ {w2} : Finset (Fin n)).card ≤ 2 := by
        rw [← Finset.insert_eq]; exact Finset.card_le_two
      omega
    have hsimN : sim1NodeVtree T (.node (.leaf w1) (.leaf w2))
        (match G.nodes[u]? with | some (.orNode _) => true | _ => false) =
        .node (.leaf (liftVar (vtreeAuxCount T) w1)) (.leaf (liftVar (vtreeAuxCount T) w2)) := by
      simp [sim1NodeVtree, hcard12, augVtreeInner, augNodeInnerOf, augmentVtreeAt]
    set a00 : Fin n → Bool := fun _ => false
    set a01 : Fin n → Bool := fun z => decide (z = w2)
    set a10 : Fin n → Bool := fun z => decide (z = w1)
    set a11 : Fin n → Bool := fun z => decide (z = w1 || z = w2)
    have hsp := emit2VarSDD_spec acc (liftVar (vtreeAuxCount T) w1) (liftVar (vtreeAuxCount T) w2)
      (evalAt G.nodes a00 u) (evalAt G.nodes a01 u) (evalAt G.nodes a10 u) (evalAt G.nodes a11 u)
    have hcomp : compileSmallNode T G u acc = emit2VarSDD acc (liftVar (vtreeAuxCount T) w1)
        (liftVar (vtreeAuxCount T) w2) (evalAt G.nodes a00 u) (evalAt G.nodes a01 u)
        (evalAt G.nodes a10 u) (evalAt G.nodes a11 u) := by
      simp [compileSmallNode, hv, a00, a01, a10, a11]
    rw [hcomp]
    rcases hsp with ⟨⟨ext, hext, hlen⟩, _, hrLt, hdec, hresp, hwf2, hlit, hev⟩
    have hdec' : (SDD.mk (emit2VarSDD acc (liftVar (vtreeAuxCount T) w1)
        (liftVar (vtreeAuxCount T) w2) (evalAt G.nodes a00 u) (evalAt G.nodes a01 u)
        (evalAt G.nodes a10 u) (evalAt G.nodes a11 u)).1 0).decompSize =
        (SDD.mk acc 0).decompSize + 2 := hdec
    refine ⟨⟨ext, hext, by omega⟩, by omega,
      hext ▸ hb.append_ext (fun i u0 elems0 hge hi e he => hwf2 i u0 elems0 hge (hext ▸ hi) e he)
        (fun i w' pos hge hi => by rcases hlit i w' pos hge (hext ▸ hi) with rfl | rfl <;> simp [liftVar]),
      hrLt, ?_, fun x => ?_⟩
    · rw [hsimN]; exact hresp
    · rw [hev x]
      have hw12 : w1 ≠ w2 := by
        intro heq
        have hdis := hvVal.2.2
        rw [heq, Finset.disjoint_left] at hdis
        exact hdis (Finset.mem_singleton_self w2) (Finset.mem_singleton_self w2)
      have hvarsU : varsAt G.nodes u = {w1, w2} := by
        rw [hcs.2.2.2.2 u hu, hv]; simp [Vtree.vars]
      have hag : ∀ (z : Fin n), z ∈ varsAt G.nodes u →
          (if projAssign x w1 then (if projAssign x w2 then a11 z else a10 z)
           else (if projAssign x w2 then a01 z else a00 z)) = projAssign x z := by
        intro z hz
        rw [hvarsU, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · cases h1 : projAssign x z <;> cases h2 : projAssign x w2 <;>
            simp [a00, a01, a10, a11, hw12]
        · cases h1 : projAssign x w1 <;> cases h2 : projAssign x z <;>
            simp [a00, a01, a10, a11, hw12.symm]
      cases h1 : projAssign x w1 <;> cases h2 : projAssign x w2 <;>
        (have h1' : x (liftVar (vtreeAuxCount T) w1) = _ := h1
         have h2' : x (liftVar (vtreeAuxCount T) w2) = _ := h2
         simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
         exact evalAt_eq_of_agree_on_varsAt G.nodes u _ (projAssign x) fun z hz => by
           have := hag z hz; simp [h1, h2] at this; exact this)

private theorem isPartition_of_split_lists {N : Nat} (acc : List (SDDNode N))
    (elems : List (Nat × Nat)) (l1 l2 : List Nat) (f1 f2 : Nat → Nat)
    (hfst : elems.map Prod.fst = l1.map f1 ++ l2.map f2)
    (P1 P2 : Nat → (Fin N → Bool) → Prop)
    (heval1 : ∀ u ∈ l1, ∀ x, evalSDDAt acc x (f1 u) = true ↔ P1 u x)
    (heval2 : ∀ w ∈ l2, ∀ x, evalSDDAt acc x (f2 w) = true ↔ P2 w x)
    (hsat1 : ∀ u ∈ l1, ∃ x, P1 u x)
    (hsat2 : ∀ w ∈ l2, ∃ x, P2 w x)
    (hdisj1 : ∀ a b : Fin l1.length, a.val < b.val → ∀ x, ¬(P1 l1[a] x ∧ P1 l1[b] x))
    (hdisj2 : ∀ a b : Fin l2.length, a.val < b.val → ∀ x, ¬(P2 l2[a] x ∧ P2 l2[b] x))
    (hdisj12 : ∀ u ∈ l1, ∀ w ∈ l2, ∀ x, ¬(P1 u x ∧ P2 w x))
    (hexh : ∀ x, (∃ u ∈ l1, P1 u x) ∨ (∃ w ∈ l2, P2 w x)) :
    IsPartition acc elems := by
  have hlen : elems.length = l1.length + l2.length := by have := congrArg List.length hfst; simpa using this
  have hget : ∀ (k : Nat) (hk : k < elems.length),
      (∃ (ia : Fin l1.length), ia.val = k ∧ elems[k].1 = f1 l1[ia.val]) ∨
      (∃ (ib : Fin l2.length), k = l1.length + ib.val ∧ elems[k].1 = f2 l2[ib.val]) := by
    intro k hk; have h1 := congrArg (fun l => l[k]?) hfst
    have hkM : k < (elems.map Prod.fst).length := by simpa using hk
    rw [List.getElem?_eq_getElem hkM, List.getElem_map] at h1
    by_cases hkL : k < l1.length
    · simp only [List.getElem?_append_left (by simp [hkL] : k < (l1.map f1).length),
        List.getElem?_eq_getElem (by simp [hkL] : k < (l1.map f1).length),
        List.getElem_map, Option.some.injEq] at h1
      exact Or.inl ⟨⟨k, hkL⟩, rfl, h1⟩
    · have hkR : k - l1.length < l2.length := by omega
      simp only [List.getElem?_append_right (by simp; omega : (l1.map f1).length ≤ k), List.length_map,
        List.getElem?_eq_getElem (by simp [hkR] : k - l1.length < (l2.map f2).length),
        List.getElem_map, Option.some.injEq] at h1
      exact Or.inr ⟨⟨k - l1.length, hkR⟩, by dsimp only; omega, h1⟩
  refine ⟨fun e he => ?_, fun a b hab x => ?_, fun x => ?_⟩
  · rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩
    rcases hget k hk with ⟨ia, _, hE⟩ | ⟨ib, _, hE⟩
    · rcases hsat1 l1[ia.val] (List.getElem_mem ia.isLt) with ⟨x, hx⟩
      exact ⟨x, by rw [hE, heval1 _ (List.getElem_mem ia.isLt)]; exact hx⟩
    · rcases hsat2 l2[ib.val] (List.getElem_mem ib.isLt) with ⟨x, hx⟩
      exact ⟨x, by rw [hE, heval2 _ (List.getElem_mem ib.isLt)]; exact hx⟩
  · change ¬(evalSDDAt acc x elems[a.val].1 = true ∧ evalSDDAt acc x elems[b.val].1 = true)
    rcases hget a.val a.isLt with ⟨ia, haK, haE⟩ | ⟨ia, haK, haE⟩ <;>
      rcases hget b.val b.isLt with ⟨ib, hbK, hbE⟩ | ⟨ib, hbK, hbE⟩
    · rw [haE, hbE, heval1 _ (List.getElem_mem ia.isLt), heval1 _ (List.getElem_mem ib.isLt)]
      exact hdisj1 ia ib (by change a.val < b.val at hab; omega) x
    · rw [haE, hbE, heval1 _ (List.getElem_mem ia.isLt), heval2 _ (List.getElem_mem ib.isLt)]
      exact hdisj12 _ (List.getElem_mem ia.isLt) _ (List.getElem_mem ib.isLt) x
    · exfalso; change a.val < b.val at hab; omega
    · rw [haE, hbE, heval2 _ (List.getElem_mem ia.isLt), heval2 _ (List.getElem_mem ib.isLt)]
      exact hdisj2 ia ib (by change a.val < b.val at hab; omega) x
  · have hmemF : ∀ y, y ∈ l1.map f1 ++ l2.map f2 → ∃ e ∈ elems, e.1 = y := fun y hy => by
      rw [← hfst, List.mem_map] at hy; exact hy
    rcases hexh x with ⟨u, hu, hxu⟩ | ⟨w, hw, hxw⟩
    · rcases hmemF (f1 u) (List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩)) with ⟨e, he, hfe⟩
      exact ⟨e, he, by rw [hfe, heval1 u hu]; exact hxu⟩
    · rcases hmemF (f2 w) (List.mem_append_right _ (List.mem_map.2 ⟨w, hw, rfl⟩)) with ⟨e, he, hfe⟩
      exact ⟨e, he, by rw [hfe, heval2 w hw]; exact hxw⟩

private theorem nnfRank_lt_of_notOr {n : Nat} {T : Vtree n} {G : NNF n} {u : Nat} {v : Vtree n} {r : Nat}
    (hv : dnodeOf T G u = v) (hno : ¬∃ ks : List Nat, G.nodes[u]? = some (.orNode ks))
    (hr : 2 * vtreeSize v < r) : nnfNodeRank T G u < r := by
  simp only [nnfNodeRank, hv]
  cases hgu : G.nodes[u]? with
  | none => dsimp only; omega
  | some nd => cases nd with
    | orNode ks => exact absurd ⟨ks, hgu⟩ hno
    | const _ | lit _ _ | andNode _ => dsimp only; omega

private theorem sim1_notOr_respects {n : Nat} {T : Vtree n} {G : NNF n} {v : Vtree n}
    {acc ext : List (SDDNode (n + vtreeAuxCount T))} {mp : List Nat} {r x : Nat}
    (hG : Sim1AllLt T G r acc mp) (hx : x < G.nodes.length) (hr : nnfNodeRank T G x < r)
    (hv : dnodeOf T G x = v) (hno : ¬∃ ks : List Nat, G.nodes[x]? = some (.orNode ks)) :
    RespectsSubtree (acc ++ ext) (augVtreeInner T v) (mp.getD x 0) := by
  have hok := hG.2 x hx hr
  have hnotOr : (match G.nodes[x]? with | some (.orNode _) => true | _ => false) = false := by
    cases hgx : G.nodes[x]? with | none => rfl | some nd => cases nd with
      | orNode ks => exact absurd ⟨ks, hgx⟩ hno | const _ | lit _ _ | andNode _ => rfl
  rw [show sim1NodeVtree T (dnodeOf T G x) _ = augVtreeInner T v from by
    rw [hv, hnotOr]; simp [sim1NodeVtree]] at hok
  exact RespectsSubtree.append_prefix hok.1 hok.2.1

private theorem sim1_large_push_ok {n : Nat} {T : Vtree n} {G Gbar : NNF n}
    (acc : List (SDDNode (n + vtreeAuxCount T))) (hb : Sim1BaseInv T acc)
    (v : Vtree n) (isOr : Bool) (elems : List (Nat × Nat))
    (hch : ∀ e ∈ elems, e.1 < acc.length ∧ e.2 < acc.length)
    (hdec : elems.length ≤ G.nodes.length + Gbar.nodes.length)
    (hresp : RespectsSubtree (acc ++ [.decomp (sim1NodeVtree T v isOr) elems])
      (sim1NodeVtree T v isOr) acc.length) :
    let res := (acc ++ [SDDNode.decomp (sim1NodeVtree T v isOr) elems], acc.length)
    (∃ ext, res.1 = acc ++ ext ∧ ext.length ≤ 1) ∧
    (SDD.mk res.1 0).decompSize ≤ (SDD.mk acc 0).decompSize + (G.nodes.length + Gbar.nodes.length) ∧
    Sim1BaseInv T res.1 ∧ res.2 < res.1.length ∧
    RespectsSubtree res.1 (sim1NodeVtree T v isOr) res.2 := by
  refine ⟨⟨[.decomp (sim1NodeVtree T v isOr) elems], rfl, by simp⟩, ?_,
    hb.pushDecomp _ elems hch, by simp, hresp⟩
  simp only [SDD.decompSize, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, SDDNode.decompSize]; omega

private theorem compileLargeNode_spec {n : Nat} {T : Vtree n} {G Gbar : NNF n}
    (H : Sim1Hyp T G Gbar) {r u : Nat} (hu : u < G.nodes.length)
    (hrEq : nnfNodeRank T G u = r) (h3 : 3 ≤ (dnodeOf T G u).vars.card)
    (acc : List (SDDNode (n + vtreeAuxCount T))) (hb : Sim1BaseInv T acc)
    (mpG mpGb : List Nat) (hG : Sim1AllLt T G r acc mpG) (hGb : Sim1AllLt T Gbar r acc mpGb) :
    let res := compileLargeNode T G Gbar u mpG mpGb acc
    (∃ ext, res.1 = acc ++ ext ∧ ext.length ≤ 1) ∧
    (SDD.mk res.1 0).decompSize ≤ (SDD.mk acc 0).decompSize + (G.nodes.length + Gbar.nodes.length) ∧
    Sim1BaseInv T res.1 ∧ res.2 < res.1.length ∧
    RespectsSubtree res.1 (sim1NodeVtree T (dnodeOf T G u)
      (match G.nodes[u]? with | some (.orNode _) => true | _ => false)) res.2 ∧
    ∀ x : Fin (n + vtreeAuxCount T) → Bool, evalSDDAt res.1 x res.2 = evalAt G.nodes (projAssign x) u := by
  have props := isVtreeCompleteSmooth_props H.smD; have hwf := H.smD.1.1.1; have hT := H.smD.1.2.2.1
  have hvSub := props.1 u hu; have hlenB := hb.lenGe2
  have hget : G.nodes[u]? = some (G.nodes[u]'hu) := List.getElem?_eq_getElem hu
  cases hgu : G.nodes[u]? with
  | none => rw [hget] at hgu; cases hgu
  | some nd =>
    cases nd with
    | const _ =>
      have := H.smD.2.2.2.2 u hu; rw [varsAt_const _ hgu] at this
      exact absurd this.symm (Vtree.vars_nonempty _).ne_empty
    | lit w pos =>
      have := H.smD.2.2.2.2 u hu; rw [varsAt_lit _ hgu] at this
      have : (dnodeOf T G u).vars.card = 1 := by rw [← this, Finset.card_singleton]
      omega
    | orNode kids =>
      set v := dnodeOf T G u
      have hexP := exists_shell_witness_or H.smD H.nnD H.satD hu hgu
      let p : Fin n → Bool :=
        open Classical in
        if h : ∃ p : Fin n → Bool, u ∈ frontierNodes T G v p then Classical.choose h else fun _ => false
      have hpMem : u ∈ frontierNodes T G v p := by
        dsimp only [p]; split_ifs with h; exact Classical.choose_spec h; exact absurd hexP h
      have hrp := rPlusNodes_props H hvSub p
      set rpG := rPlusNodes T G v p; set rpGb := rPlusNodes T Gbar v p
      set elems := rpG.map (fun u' => (mpG.getD u' 0, if u' ∈ kids then 0 else 1)) ++
        rpGb.map (fun w => (mpGb.getD w 0, 1))
      have hrU : r = 2 * vtreeSize v + 1 := by rw [← hrEq]; simp [nnfNodeRank, hgu, v]
      have hsubG : ∀ u' ∈ rpG, u' < G.nodes.length ∧ nnfNodeRank T G u' < r := fun u' hu' =>
        let hpr := hrp.2.2.1 u' hu'; ⟨hpr.1, nnfRank_lt_of_notOr hpr.2.1 hpr.2.2.1 (by omega)⟩
      have hsubGb : ∀ w ∈ rpGb, w < Gbar.nodes.length ∧ nnfNodeRank T Gbar w < r := fun w hw =>
        let hpr := hrp.2.2.2.1 w hw; ⟨hpr.1, nnfRank_lt_of_notOr hpr.2.1 hpr.2.2.1 (by omega)⟩
      have hch : ∀ e ∈ elems, e.1 < acc.length ∧ e.2 < acc.length := fun e he => by
        rcases List.mem_append.1 he with he1 | he2
        · rcases List.mem_map.1 he1 with ⟨u', hu', rfl⟩
          exact ⟨(hG.2 u' (hsubG u' hu').1 (hsubG u' hu').2).1, by split_ifs <;> omega⟩
        · rcases List.mem_map.1 he2 with ⟨w, hw, rfl⟩
          exact ⟨(hGb.2 w (hsubGb w hw).1 (hsubGb w hw).2).1, by omega⟩
      rcases augVtreeOuter_eq_of_three T h3 with ⟨aux, haugEq⟩
      have hsimOr : sim1NodeVtree T v true = .node (augVtreeInner T v) (.leaf aux) := by
        simp [sim1NodeVtree, h3, haugEq]
      have hlenG : rpG.length ≤ G.nodes.length := nodup_len_le hrp.1 fun c hc => (hrp.2.2.1 c hc).1
      have hlenGb : rpGb.length ≤ Gbar.nodes.length := nodup_len_le hrp.2.1 fun c hc => (hrp.2.2.2.1 c hc).1
      set acc1 := acc ++ [SDDNode.decomp (sim1NodeVtree T v true) elems]
      have hget1 : acc1[acc.length]? = some (.decomp (sim1NodeVtree T v true) elems) := by simp [acc1]
      have hc0 : acc1[0]? = some (.const true) := by rw [List.getElem?_append_left (by omega)]; exact hb.cTrue
      have hc1 : acc1[1]? = some (.const false) := by rw [List.getElem?_append_left (by omega)]; exact hb.cFalse
      have hpart : IsPartition acc1 elems := isPartition_of_split_lists acc1 elems rpG rpGb
        (fun u' => mpG.getD u' 0) (fun w => mpGb.getD w 0) (by simp [elems, Function.comp_def])
        (fun u' x => evalAt G.nodes (projAssign x) u' = true)
        (fun w x => evalAt Gbar.nodes (projAssign x) w = true)
        (fun u' hu' x => by have hok := hG.2 u' (hsubG u' hu').1 (hsubG u' hu').2
                            rw [evalSDDAt_append_prefix acc _ x _ hok.1, hok.2.2 x])
        (fun w hw x => by have hok := hGb.2 w (hsubGb w hw).1 (hsubGb w hw).2
                          rw [evalSDDAt_append_prefix acc _ x _ hok.1, hok.2.2 x])
        (fun u' hu' => by rcases (hrp.2.2.1 u' hu').2.2.2 with ⟨y, hy⟩
                          exact ⟨liftAssign (vtreeAuxCount T) y, by simpa using hy⟩)
        (fun w hw => by rcases (hrp.2.2.2.1 w hw).2.2.2 with ⟨y, hy⟩
                        exact ⟨liftAssign (vtreeAuxCount T) y, by simpa using hy⟩)
        (fun a b hab x => hrp.2.2.2.2.1 a b hab (projAssign x))
        (fun a b hab x => hrp.2.2.2.2.2.1 a b hab (projAssign x))
        (fun u' hu' w hw x => hrp.2.2.2.2.2.2.1 u' hu' w hw (projAssign x))
        (fun x => hrp.2.2.2.2.2.2.2 (projAssign x))
      have hresp : RespectsSubtree acc1 (sim1NodeVtree T v true) acc.length := by
        rw [RespectsSubtree, hget1]
        refine ⟨Vtree.Subtree.refl _, augVtreeInner T v, .leaf aux, hsimOr, fun e he => ?_, hpart⟩
        rcases hch e he with ⟨he1, he2⟩; refine ⟨he1, he2, ?_, ?_⟩
        · rcases List.mem_append.1 he with heL | heR
          · rcases List.mem_map.1 heL with ⟨u', hu', rfl⟩
            exact sim1_notOr_respects hG (hsubG u' hu').1 (hsubG u' hu').2
              (hrp.2.2.1 u' hu').2.1 (hrp.2.2.1 u' hu').2.2.1
          · rcases List.mem_map.1 heR with ⟨w, hw, rfl⟩
            exact sim1_notOr_respects hGb (hsubGb w hw).1 (hsubGb w hw).2
              (hrp.2.2.2.1 w hw).2.1 (hrp.2.2.2.1 w hw).2.2.1
        · by_cases h0 : e.2 = 0
          · rw [h0, RespectsSubtree, hc0]; trivial
          · have h1 : e.2 = 1 := by
              rcases List.mem_append.1 he with heL | heR
              · rcases List.mem_map.1 heL with ⟨u', _, rfl⟩; dsimp only at h0 ⊢; split_ifs at h0 ⊢ <;> omega
              · rcases List.mem_map.1 heR with ⟨w, _, rfl⟩; exact rfl
            rw [h1, RespectsSubtree, hc1]; trivial
      rw [show compileLargeNode T G Gbar u mpG mpGb acc = (acc1, acc.length) from by
        simp [compileLargeNode, hgu, v, p, rpG, rpGb, elems, acc1]]
      rcases sim1_large_push_ok (G := G) (Gbar := Gbar) acc hb v true elems hch
        (by simp [elems]; omega) hresp with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, by simpa [v, hgu] using h5, fun x => ?_⟩
      change evalSDDAt acc1 x acc.length = evalAt G.nodes (projAssign x) u
      rw [evalSDDAt_decomp hget1 hch, Bool.eq_iff_iff]
      have he0 : ∀ x, evalSDDAt acc1 x 0 = true := fun x => evalSDDAt_const _ _ hc0
      have he1 : ∀ x, evalSDDAt acc1 x 1 = false := fun x => evalSDDAt_const _ _ hc1
      rw [List.any_eq_true, evalAt_orNode hgu (hwf.2 u (.orNode kids) hgu), List.any_eq_true]
      constructor
      · rintro ⟨e, he, hval⟩
        rcases List.mem_append.1 he with heL | heR
        · rcases List.mem_map.1 heL with ⟨u', hu', rfl⟩; dsimp only at hval
          by_cases huk : u' ∈ kids
          · simp only [huk, ↓reduceIte, he0, Bool.and_true] at hval
            have hok := hG.2 u' (hsubG u' hu').1 (hsubG u' hu').2
            rw [evalSDDAt_append_prefix acc _ x _ hok.1, hok.2.2 x] at hval; exact ⟨u', huk, hval⟩
          · simp [huk, he1] at hval
        · rcases List.mem_map.1 heR with ⟨w, hw, rfl⟩; simp [he1] at hval
      · rintro ⟨c, hc, hyc⟩
        have hcRp : c ∈ rpG := List.mem_flatMap.2 ⟨u, hpMem, by simp [expandOrChildren, hgu, hc]⟩
        have hok := hG.2 c (hsubG c hcRp).1 (hsubG c hcRp).2
        refine ⟨(mpG.getD c 0, if c ∈ kids then 0 else 1),
          List.mem_append_left _ (List.mem_map.2 ⟨c, hcRp, rfl⟩), ?_⟩
        simp only [hc, ↓reduceIte, he0, Bool.and_true]
        rw [evalSDDAt_append_prefix acc _ x _ hok.1, hok.2.2 x]; exact hyc
    | andNode ks =>
      rcases H.smD.1.2.1 u ks hgu with ⟨l0, r0, rfl⟩
      have hch := hwf.2 u (.andNode [l0, r0]) hgu
      have hlk := hch l0 (List.mem_cons_self ..)
      have hrk := hch r0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hneL : (varsAt G.nodes l0).Nonempty := by rw [H.smD.2.2.2.2 l0 (by omega)]; exact Vtree.vars_nonempty _
      have hneR : (varsAt G.nodes r0).Nonempty := by rw [H.smD.2.2.2.2 r0 (by omega)]; exact Vtree.vars_nonempty _
      rcases props.2.2.1 u l0 r0 hgu hu with ⟨_, _, vL, vR, hsubU, hdU, hdir⟩
      set v := dnodeOf T G u
      let uL := if dnodeOf T G l0 = vL then l0 else r0; let uR := if dnodeOf T G l0 = vL then r0 else l0
      have huLProps : (uL = l0 ∧ uR = r0) ∨ (uL = r0 ∧ uR = l0) := by
        by_cases h : dnodeOf T G l0 = vL <;> simp [uL, uR, h]
      have hdLR : dnodeOf T G uL = vL ∧ dnodeOf T G uR = vR := by
        rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · have hif : dnodeOf T G l0 = vL := hl; simp only [uL, uR, hif, hr, ↓reduceIte, and_self]
        · have hvNe : vR ≠ vL := fun heq => by
            rcases vL.vars_nonempty with ⟨w, hw⟩
            exact Finset.disjoint_left.1 (hsubU.isValid hT).2.2 hw (heq ▸ hw)
          simp only [uL, uR, hl, hr, hvNe, ↓reduceIte, and_self]
      have huLLt : uL < u := by rcases huLProps with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
      have huRLt : uR < u := by rcases huLProps with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
      have hexP := exists_shell_witness_and_left H.smD H.nnD H.satD hu hgu hdU huLProps hdLR.1 hdLR.2
      let p : Fin n → Bool :=
        open Classical in
        if h : ∃ p : Fin n → Bool, uL ∈ frontierNodes T G vL p then Classical.choose h else fun _ => false
      have hpMem : uL ∈ frontierNodes T G vL p := by
        dsimp only [p]; simp only [hexP, ↓reduceDIte]; exact Classical.choose_spec hexP
      have hvLsub : vL.Subtree T := vtree_subtree_left (hdU ▸ hvSub)
      have hvRsub : vR.Subtree T := vtree_subtree_right (hdU ▸ hvSub)
      have hrpp := rPlusPlusNodes_props H hvLsub p hpMem
      have hrpL := rPlusNodes_props H hvLsub p
      set rpp := rPlusPlusNodes T G vL p uL; set rpGb := rPlusNodes T Gbar vL p
      set elems := (mpG.getD uL 0, mpG.getD uR 0) ::
        (rpp.map (fun u' => (mpG.getD u' 0, 1)) ++ rpGb.map (fun w => (mpGb.getD w 0, 1)))
      have hvSzL : vtreeSize vL < vtreeSize v := by rw [show v = .node vL vR from hdU]; simp only [vtreeSize]; omega
      have hvSzR : vtreeSize vR < vtreeSize v := by rw [show v = .node vL vR from hdU]; simp only [vtreeSize]; omega
      have hrU : r = 2 * vtreeSize v := by rw [← hrEq]; simp [nnfNodeRank, hgu, v]
      have hrankLtOfSub : ∀ {G0 : NNF n} {x : Nat},
          (dnodeOf T G0 x = vL ∨ dnodeOf T G0 x = vR) → nnfNodeRank T G0 x < r := by
        intro G0 x hx; simp only [nnfNodeRank]
        rcases hx with h | h <;> rw [h] <;> (cases G0.nodes[x]? with
          | none => dsimp only; omega | some nd0 => cases nd0 <;> dsimp only <;> omega)
      have hokL := hG.2 uL (by omega) (hrankLtOfSub (Or.inl hdLR.1))
      have hokR := hG.2 uR (by omega) (hrankLtOfSub (Or.inr hdLR.2))
      have hchE : ∀ e ∈ elems, e.1 < acc.length ∧ e.2 < acc.length := fun e he => by
        rcases List.mem_cons.1 he with rfl | heRest
        · exact ⟨hokL.1, hokR.1⟩
        · rcases List.mem_append.1 heRest with heL | heR
          · rcases List.mem_map.1 heL with ⟨u', hu', rfl⟩
            have hpr := hrpp.2.2.2.1 u' hu'; exact ⟨(hG.2 u' hpr.1 (hrankLtOfSub (Or.inl hpr.2.1))).1, by omega⟩
          · rcases List.mem_map.1 heR with ⟨w, hw, rfl⟩
            have hpr := hrpL.2.2.2.1 w hw; exact ⟨(hGb.2 w hpr.1 (hrankLtOfSub (Or.inl hpr.2.1))).1, by omega⟩
      have hlenGb : rpGb.length ≤ Gbar.nodes.length := nodup_len_le hrpL.2.1 fun c hc => (hrpL.2.2.2.1 c hc).1
      have hsimAnd : sim1NodeVtree T v false = .node (augVtreeOuter T vL) (augVtreeOuter T vR) := by
        simp only [sim1NodeVtree, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [show v = .node vL vR from hdU]; exact augVtreeInner_node_eq hT (hdU ▸ hvSub)
      set acc1 := acc ++ [SDDNode.decomp (sim1NodeVtree T v false) elems]
      have hget1 : acc1[acc.length]? = some (.decomp (sim1NodeVtree T v false) elems) := by simp [acc1]
      have hc1 : acc1[1]? = some (.const false) := by rw [List.getElem?_append_left (by omega)]; exact hb.cFalse
      have hpart : IsPartition acc1 elems := by
        refine isPartition_of_split_lists acc1 elems (uL :: rpp) rpGb
          (fun u' => mpG.getD u' 0) (fun w => mpGb.getD w 0) (by simp [elems, Function.comp_def])
          (fun u' x => evalAt G.nodes (projAssign x) u' = true)
          (fun w x => evalAt Gbar.nodes (projAssign x) w = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro u' hu' x
          rcases List.mem_cons.1 hu' with rfl | huR
          · rw [evalSDDAt_append_prefix acc _ x _ hokL.1, hokL.2.2 x]
          · have hpr := hrpp.2.2.2.1 u' huR; have hok := hG.2 u' hpr.1 (hrankLtOfSub (Or.inl hpr.2.1))
            rw [evalSDDAt_append_prefix acc _ x _ hok.1, hok.2.2 x]
        · intro w hw x; have hpr := hrpL.2.2.2.1 w hw; have hok := hGb.2 w hpr.1 (hrankLtOfSub (Or.inl hpr.2.1))
          rw [evalSDDAt_append_prefix acc _ x _ hok.1, hok.2.2 x]
        · intro u' hu'; rcases List.mem_cons.1 hu' with rfl | huR
          · rcases H.satD uL (by omega) with ⟨y, hy⟩; exact ⟨liftAssign (vtreeAuxCount T) y, by simpa using hy⟩
          · rcases (hrpp.2.2.2.1 u' huR).2.2 with ⟨y, hy⟩; exact ⟨liftAssign (vtreeAuxCount T) y, by simpa using hy⟩
        · intro w hw; rcases (hrpL.2.2.2.1 w hw).2.2.2 with ⟨y, hy⟩
          exact ⟨liftAssign (vtreeAuxCount T) y, by simpa using hy⟩
        · intro a b hab x
          rcases a with ⟨av, haLt⟩; rcases b with ⟨bv, hbLt⟩
          cases av with
          | zero =>
            cases bv with
            | zero => have : (⟨0, haLt⟩ : Fin _).val < (⟨0, hbLt⟩ : Fin _).val := hab; omega
            | succ b' =>
              have hb' : b' < rpp.length := Nat.lt_of_succ_lt_succ hbLt
              dsimp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ]
              exact hrpp.2.2.2.2.1 rpp[b'] (List.getElem_mem hb') (projAssign x)
          | succ a' =>
            cases bv with
            | zero => have hlt : a' + 1 < 0 := hab; omega
            | succ b' =>
              dsimp only [Fin.getElem_fin, List.getElem_cons_succ]
              exact hrpp.2.2.2.2.2.1 ⟨a', Nat.lt_of_succ_lt_succ haLt⟩ ⟨b', Nat.lt_of_succ_lt_succ hbLt⟩
                (Nat.lt_of_succ_lt_succ hab) (projAssign x)
        · exact fun a b hab x => hrpL.2.2.2.2.2.1 a b hab (projAssign x)
        · intro u' hu' w hw x; rcases List.mem_cons.1 hu' with rfl | huR
          · exact hrpp.2.2.2.2.2.2.1 w hw (projAssign x)
          · exact hrpp.2.2.2.2.2.2.2.1 u' huR w hw (projAssign x)
        · intro x; rcases hrpp.2.2.2.2.2.2.2.2 (projAssign x) with h1 | ⟨u', hu', h2⟩ | ⟨w, hw, h3'⟩
          · exact Or.inl ⟨uL, List.mem_cons_self .., h1⟩
          · exact Or.inl ⟨u', List.mem_cons_of_mem _ hu', h2⟩
          · exact Or.inr ⟨w, hw, h3'⟩
      have hresp : RespectsSubtree acc1 (sim1NodeVtree T v false) acc.length := by
        rw [RespectsSubtree, hget1]
        refine ⟨Vtree.Subtree.refl _, augVtreeOuter T vL, augVtreeOuter T vR, hsimAnd, fun e he => ?_, hpart⟩
        rcases hchE e he with ⟨he1, he2⟩; refine ⟨he1, he2, ?_, ?_⟩
        · rcases List.mem_cons.1 he with rfl | heRest
          · exact RespectsSubtree.append_prefix hokL.1 ((hdLR.1 ▸ hokL.2.1).mono (sim1NodeVtree_subtree_outer T _ _))
          · rcases List.mem_append.1 heRest with heL | heR
            · rcases List.mem_map.1 heL with ⟨u', hu', rfl⟩; have hpr := hrpp.2.2.2.1 u' hu'
              have hok := hG.2 u' hpr.1 (hrankLtOfSub (Or.inl hpr.2.1))
              exact RespectsSubtree.append_prefix hok.1 ((hpr.2.1 ▸ hok.2.1).mono (sim1NodeVtree_subtree_outer T _ _))
            · rcases List.mem_map.1 heR with ⟨w, hw, rfl⟩; have hpr := hrpL.2.2.2.1 w hw
              have hok := hGb.2 w hpr.1 (hrankLtOfSub (Or.inl hpr.2.1))
              exact RespectsSubtree.append_prefix hok.1 ((hpr.2.1 ▸ hok.2.1).mono (sim1NodeVtree_subtree_outer T _ _))
        · rcases List.mem_cons.1 he with rfl | heRest
          · exact RespectsSubtree.append_prefix hokR.1 ((hdLR.2 ▸ hokR.2.1).mono (sim1NodeVtree_subtree_outer T _ _))
          · have he2Eq : e.2 = 1 := by
              rcases List.mem_append.1 heRest with heL | heR <;>
                rcases List.mem_map.1 ‹_› with ⟨_, _, rfl⟩ <;> rfl
            rw [he2Eq, RespectsSubtree, hc1]; trivial
      have hcomp : compileLargeNode T G Gbar u mpG mpGb acc = (acc1, acc.length) := by
        change compileLargeNode T G Gbar u mpG mpGb acc =
          (acc ++ [.decomp (sim1NodeVtree T (dnodeOf T G u) false) elems], acc.length)
        simp only [compileLargeNode, hgu]; rw [show dnodeOf T G u = .node vL vR from hdU]
      rw [hcomp]
      have hlenSumE : elems.length ≤ G.nodes.length + Gbar.nodes.length := by
        change ((mpG.getD uL 0, mpG.getD uR 0) :: _).length ≤ _
        have h1' : 1 + rpp.length ≤ G.nodes.length := hrpp.2.2.1
        simp only [List.length_cons, List.length_append, List.length_map]; omega
      rcases sim1_large_push_ok (G := G) (Gbar := Gbar) acc hb v false elems hchE hlenSumE hresp with
        ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, by simpa [v, hgu] using h5, fun x => ?_⟩
      change evalSDDAt acc1 x acc.length = evalAt G.nodes (projAssign x) u
      have he1 : ∀ x, evalSDDAt acc1 x 1 = false := fun x => evalSDDAt_const _ _ hc1
      have hfalse : ∀ {α} (l : List α) (f : α → Nat),
          l.any (fun a => evalSDDAt acc1 x (f a) && evalSDDAt acc1 x 1) = false := fun l f => by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]; rintro ⟨a, _, ha⟩; simp [he1] at ha
      rw [evalSDDAt_decomp hget1 hchE]
      simp only [elems, List.any_cons, List.any_append, List.any_map, Function.comp_def]
      rw [hfalse rpp _, hfalse rpGb _, Bool.or_false, Bool.or_false, evalSDDAt_append_prefix acc _ x _ hokL.1,
        hokL.2.2 x, evalSDDAt_append_prefix acc _ x _ hokR.1, hokR.2.2 x, evalAt_andNode hgu hch]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rcases huLProps with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, Bool.and_comm]]

private theorem list_set_getD (l : List Nat) (k idx u d : Nat) (hk : k < l.length) :
    (l.set k idx).getD u d = if u = k then idx else l.getD u d := by
  induction l generalizing k u with
  | nil => cases hk
  | cons a as ih =>
    cases k with
    | zero => cases u with | zero => simp [List.set] | succ u => simp [List.set, List.getD]
    | succ k => cases u with
      | zero => simp [List.set, List.getD]
      | succ u => simpa [List.set, List.getD, Nat.succ_eq_add_one] using ih k u (by simpa using hk)

private def rankCountUpto {n : Nat} (T : Vtree n) (G : NNF n) (r : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rankCountUpto T G r k + if nnfNodeRank T G k == r then 1 else 0

private def sumRanks {n : Nat} (T : Vtree n) (G : NNF n) (R k : Nat) : Nat :=
  ((List.range R).map fun r => rankCountUpto T G r k).sum

private theorem sumRanks_succ {n : Nat} (T : Vtree n) (G : NNF n) (R k : Nat) :
    sumRanks T G (R + 1) k = sumRanks T G R k + rankCountUpto T G R k := by
  simp [sumRanks, List.range_succ, List.map_append, List.sum_append]

private theorem range_indicator_sum (c x : Nat) :
    ((List.range x).map fun r => if c == r then 1 else 0).sum = if c < x then 1 else 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
    by_cases hlt : c < x
    · have hne : (c == x) = false := beq_false_of_ne (by omega)
      simp [hlt, hne, show c < x + 1 by omega]
    · by_cases heq : c = x
      · subst heq; simp
      · have hne : (c == x) = false := beq_false_of_ne heq
        simp [hlt, hne, show ¬(c < x + 1) by omega]

private theorem sumRanks_le {n : Nat} (T : Vtree n) (G : NNF n) (R k : Nat) :
    sumRanks T G R k ≤ k := by
  induction k with
  | zero => simp [sumRanks, rankCountUpto]
  | succ k ih =>
    have hsp : sumRanks T G R (k + 1) = sumRanks T G R k +
        ((List.range R).map (fun r => if nnfNodeRank T G k == r then 1 else 0)).sum := by
      simp only [sumRanks, rankCountUpto]
      induction List.range R with
      | nil => simp
      | cons r rs ihr => simp only [List.map_cons, List.sum_cons] at ihr ⊢; omega
    rw [hsp, range_indicator_sum]; split_ifs <;> omega

private def Sim1Le {n : Nat} (T : Vtree n) (G : NNF n) (r k : Nat)
    (acc : List (SDDNode (n + vtreeAuxCount T))) (mp : List Nat) : Prop :=
  mp.length = G.nodes.length ∧
  ∀ u < G.nodes.length, nnfNodeRank T G u < r ∨ (u < k ∧ nnfNodeRank T G u = r) →
    let idx := mp.getD u 0
    idx < acc.length ∧
    RespectsSubtree acc (sim1NodeVtree T (dnodeOf T G u)
      (match G.nodes[u]? with | some (.orNode _) => true | _ => false)) idx ∧
    ∀ x : Fin (n + vtreeAuxCount T) → Bool, evalSDDAt acc x idx = evalAt G.nodes (projAssign x) u

private theorem Sim1Le.append {n : Nat} {T : Vtree n} {G : NNF n} {r k : Nat}
    {acc ext : List (SDDNode (n + vtreeAuxCount T))} {mp : List Nat}
    (h : Sim1Le T G r k acc mp) : Sim1Le T G r k (acc ++ ext) mp :=
  ⟨h.1, fun u hu hr => by
    rcases h.2 u hu hr with ⟨h1, h2, h3⟩
    exact ⟨by rw [List.length_append]; omega, RespectsSubtree.append_prefix h1 h2,
      fun x => by rw [evalSDDAt_append_prefix acc ext x _ h1]; exact h3 x⟩⟩

private theorem Sim1Le.to_allLt {n : Nat} {T : Vtree n} {G : NNF n} {r k : Nat}
    {acc : List (SDDNode (n + vtreeAuxCount T))} {mp : List Nat}
    (h : Sim1Le T G r k acc mp) : Sim1AllLt T G r acc mp :=
  ⟨h.1, fun u hu hr => h.2 u hu (Or.inl hr)⟩

private theorem Sim1Le.set_step {n : Nat} {T : Vtree n} {G : NNF n} {r k idx : Nat}
    {acc : List (SDDNode (n + vtreeAuxCount T))} {mp : List Nat}
    (hk : k < G.nodes.length) (hr : nnfNodeRank T G k = r) (h : Sim1Le T G r k acc mp)
    (hidx : idx < acc.length)
    (hresp : RespectsSubtree acc (sim1NodeVtree T (dnodeOf T G k)
      (match G.nodes[k]? with | some (.orNode _) => true | _ => false)) idx)
    (hev : ∀ x, evalSDDAt acc x idx = evalAt G.nodes (projAssign x) k) :
    Sim1Le T G r (k + 1) acc (mp.set k idx) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun u hu hur => ?_⟩
  rw [list_set_getD mp k idx u 0 (h.1 ▸ hk)]
  by_cases huk : u = k
  · subst huk; simp only [↓reduceIte]; exact ⟨hidx, hresp, hev⟩
  · simp only [huk, ↓reduceIte]
    exact h.2 u hu (hur.imp_right fun ⟨h1, h2⟩ => ⟨by omega, h2⟩)

private theorem Sim1Le.step_ne {n : Nat} {T : Vtree n} {G : NNF n} {r k : Nat}
    {acc : List (SDDNode (n + vtreeAuxCount T))} {mp : List Nat}
    (hrk : nnfNodeRank T G k ≠ r) (h : Sim1Le T G r k acc mp) :
    Sim1Le T G r (k + 1) acc mp :=
  ⟨h.1, fun u hu hur => h.2 u hu (hur.imp_right fun ⟨h1, h2⟩ =>
    ⟨by by_contra hge; have hku : u = k := (by omega); rw [hku] at h2; exact hrk h2, h2⟩)⟩

private theorem compileNode_step {n : Nat} {T : Vtree n} {G Gbar : NNF n}
    (H : Sim1Hyp T G Gbar) {r u : Nat} (hu : u < G.nodes.length) (hrEq : nnfNodeRank T G u = r)
    (acc : List (SDDNode (n + vtreeAuxCount T))) (hb : Sim1BaseInv T acc)
    (mpG mpGb : List Nat) (hG : Sim1AllLt T G r acc mpG) (hGb : Sim1AllLt T Gbar r acc mpGb) :
    let res := if (dnodeOf T G u).vars.card ≤ 2 then compileSmallNode T G u acc
               else compileLargeNode T G Gbar u mpG mpGb acc
    (∃ ext, res.1 = acc ++ ext ∧ ext.length ≤ 5) ∧
    (SDD.mk res.1 0).decompSize ≤ (SDD.mk acc 0).decompSize + (G.nodes.length + Gbar.nodes.length) ∧
    Sim1BaseInv T res.1 ∧ res.2 < res.1.length ∧
    RespectsSubtree res.1 (sim1NodeVtree T (dnodeOf T G u)
      (match G.nodes[u]? with | some (.orNode _) => true | _ => false)) res.2 ∧
    ∀ x, evalSDDAt res.1 x res.2 = evalAt G.nodes (projAssign x) u := by
  have hlenSum : 2 ≤ G.nodes.length + Gbar.nodes.length := by
    have := H.smD.1.1.1.1; have := H.smDb.1.1.1.1; omega
  by_cases hc : (dnodeOf T G u).vars.card ≤ 2
  · rcases compileSmallNode_spec H.smD hu hc acc hb with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [hc, ↓reduceIte]; exact ⟨h1, by omega, h3, h4, h5, h6⟩
  · rcases compileLargeNode_spec H hu hrEq (by omega) acc hb mpG mpGb hG hGb with
      ⟨⟨ext, hext, hle⟩, h2, h3, h4, h5, h6⟩
    simp only [hc, ↓reduceIte]; exact ⟨⟨ext, hext, by omega⟩, h2, h3, h4, h5, h6⟩

private theorem compileSidePrefix_false_spec {n : Nat} {T : Vtree n} {D Dbar : NNF n}
    (H : Sim1Hyp T D Dbar) (r k : Nat) (hk : k ≤ D.nodes.length)
    (st : List (SDDNode (n + vtreeAuxCount T)) × List Nat × List Nat)
    (hb : Sim1BaseInv T st.1) (hD : Sim1AllLt T D r st.1 st.2.1) (hDb : Sim1AllLt T Dbar r st.1 st.2.2) :
    let st' := compileSidePrefix T D Dbar false r k st
    (∃ ext, st'.1 = st.1 ++ ext) ∧ st'.1.length ≤ st.1.length + 5 * rankCountUpto T D r k ∧
    (SDD.mk st'.1 0).decompSize ≤
      (SDD.mk st.1 0).decompSize + (D.nodes.length + Dbar.nodes.length) * rankCountUpto T D r k ∧
    Sim1BaseInv T st'.1 ∧ Sim1Le T D r k st'.1 st'.2.1 ∧ st'.2.2 = st.2.2 := by
  induction k with
  | zero => exact ⟨⟨[], by simp [compileSidePrefix]⟩, by simp [compileSidePrefix, rankCountUpto],
      by simp [compileSidePrefix, rankCountUpto], hb, ⟨hD.1, fun u hu hr =>
        by rcases hr with hr | ⟨h1, _⟩ <;> [exact hD.2 u hu hr; omega]⟩, rfl⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨⟨ext0, hext0⟩, hlen0, hdec0, hb0, hDle0, hDbEq0⟩
    set st0 := compileSidePrefix T D Dbar false r k st
    by_cases hrk : nnfNodeRank T D k = r
    · rcases compileNode_step H (by omega : k < D.nodes.length) hrk st0.1 hb0
        st0.2.1 st0.2.2 hDle0.to_allLt (by rw [hDbEq0, hext0]; exact hDb.append) with
        ⟨⟨ext1, hext1, he1Le⟩, hdec1, hb1, hidxLt1, hresp1, hev1⟩
      have hbeq : (nnfNodeRank T D k == r) = true := beq_iff_eq.2 hrk
      rw [show compileSidePrefix T D Dbar false r (k + 1) st =
        (let res := if (dnodeOf T D k).vars.card ≤ 2 then compileSmallNode T D k st0.1
                    else compileLargeNode T D Dbar k st0.2.1 st0.2.2 st0.1
         (res.1, st0.2.1.set k res.2, st0.2.2)) from by
        simp only [compileSidePrefix, compileVertexOfSide, Bool.false_eq_true, ↓reduceIte, hbeq]; rfl]; dsimp only
      refine ⟨⟨ext0 ++ ext1, by rw [← List.append_assoc, ← hext0, ← hext1]⟩,
        by simp [hext1, List.length_append, rankCountUpto, hbeq, Nat.mul_add]; omega,
        by simp only [rankCountUpto, hbeq, ↓reduceIte, Nat.mul_add, Nat.mul_one]; omega, hb1,
        (hext1 ▸ hDle0.append).set_step (by omega) hrk hidxLt1 hresp1 hev1, hDbEq0⟩
    · have hbeq : (nnfNodeRank T D k == r) = false := beq_false_of_ne hrk
      rw [show compileSidePrefix T D Dbar false r (k + 1) st = st0 from by
        simp only [compileSidePrefix, compileVertexOfSide, Bool.false_eq_true, ↓reduceIte, hbeq]; rfl]
      exact ⟨⟨ext0, hext0⟩, by simp [rankCountUpto, hbeq]; exact hlen0,
        by simp [rankCountUpto, hbeq]; exact hdec0, hb0, hDle0.step_ne hrk, hDbEq0⟩

private theorem compileSidePrefix_true_spec {n : Nat} {T : Vtree n} {D Dbar : NNF n}
    (H : Sim1Hyp T D Dbar) (r k : Nat) (hk : k ≤ Dbar.nodes.length)
    (st : List (SDDNode (n + vtreeAuxCount T)) × List Nat × List Nat)
    (hb : Sim1BaseInv T st.1) (hD : Sim1AllLt T D (r + 1) st.1 st.2.1) (hDb : Sim1AllLt T Dbar r st.1 st.2.2) :
    let st' := compileSidePrefix T D Dbar true r k st
    (∃ ext, st'.1 = st.1 ++ ext) ∧ st'.1.length ≤ st.1.length + 5 * rankCountUpto T Dbar r k ∧
    (SDD.mk st'.1 0).decompSize ≤
      (SDD.mk st.1 0).decompSize + (D.nodes.length + Dbar.nodes.length) * rankCountUpto T Dbar r k ∧
    Sim1BaseInv T st'.1 ∧ st'.2.1 = st.2.1 ∧ Sim1Le T Dbar r k st'.1 st'.2.2 := by
  induction k with
  | zero => exact ⟨⟨[], by simp [compileSidePrefix]⟩, by simp [compileSidePrefix, rankCountUpto],
      by simp [compileSidePrefix, rankCountUpto], hb, rfl, ⟨hDb.1, fun u hu hr =>
        by rcases hr with hr | ⟨h1, _⟩ <;> [exact hDb.2 u hu hr; omega]⟩⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨⟨ext0, hext0⟩, hlen0, hdec0, hb0, hDEq0, hDble0⟩
    set st0 := compileSidePrefix T D Dbar true r k st
    have hD0 : Sim1AllLt T D r st0.1 st0.2.1 := by rw [hDEq0, hext0]; exact hD.append.weaken (Nat.le_succ r)
    by_cases hrk : nnfNodeRank T Dbar k = r
    · rcases compileNode_step H.swap (by omega : k < Dbar.nodes.length) hrk st0.1 hb0
        st0.2.2 st0.2.1 hDble0.to_allLt hD0 with ⟨⟨ext1, hext1, he1Le⟩, hdec1, hb1, hidxLt1, hresp1, hev1⟩
      have hbeq : (nnfNodeRank T Dbar k == r) = true := beq_iff_eq.2 hrk
      rw [show compileSidePrefix T D Dbar true r (k + 1) st =
        (let res := if (dnodeOf T Dbar k).vars.card ≤ 2 then compileSmallNode T Dbar k st0.1
                    else compileLargeNode T Dbar D k st0.2.2 st0.2.1 st0.1
         (res.1, st0.2.1, st0.2.2.set k res.2)) from by
        simp only [compileSidePrefix, compileVertexOfSide, ↓reduceIte, hbeq]; rfl]; dsimp only
      refine ⟨⟨ext0 ++ ext1, by rw [← List.append_assoc, ← hext0, ← hext1]⟩,
        by simp [hext1, List.length_append, rankCountUpto, hbeq, Nat.mul_add]; omega,
        by simp only [rankCountUpto, hbeq, ↓reduceIte, Nat.mul_add, Nat.mul_one]; omega, hb1, hDEq0,
        (hext1 ▸ hDble0.append).set_step (by omega) hrk hidxLt1 hresp1 hev1⟩
    · have hbeq : (nnfNodeRank T Dbar k == r) = false := beq_false_of_ne hrk
      rw [show compileSidePrefix T D Dbar true r (k + 1) st = st0 from by
        simp only [compileSidePrefix, compileVertexOfSide, ↓reduceIte, hbeq]; rfl]
      exact ⟨⟨ext0, hext0⟩, by simp [rankCountUpto, hbeq]; exact hlen0,
        by simp [rankCountUpto, hbeq]; exact hdec0, hb0, hDEq0, hDble0.step_ne hrk⟩

private theorem compileRanksLoop_spec {n : Nat} {T : Vtree n} {D Dbar : NNF n}
    (H : Sim1Hyp T D Dbar) (R : Nat) :
    let init := ([SDDNode.const true, SDDNode.const false],
      List.replicate D.nodes.length 0, List.replicate Dbar.nodes.length 0)
    let st := compileRanksLoop T D Dbar R init
    st.1.length ≤ 2 + 5 * (sumRanks T D R D.nodes.length + sumRanks T Dbar R Dbar.nodes.length) ∧
    (SDD.mk st.1 0).decompSize ≤
      (D.nodes.length + Dbar.nodes.length) * (sumRanks T D R D.nodes.length + sumRanks T Dbar R Dbar.nodes.length) ∧
    Sim1BaseInv T st.1 ∧ Sim1AllLt T D R st.1 st.2.1 ∧ Sim1AllLt T Dbar R st.1 st.2.2 := by
  induction R with
  | zero =>
    refine ⟨by simp [compileRanksLoop, sumRanks], by simp [compileRanksLoop, SDD.decompSize, SDDNode.decompSize],
      ⟨rfl, rfl, le_rfl,
       (fun i _ _ hi _ _ => by rcases i with _ | _ | i <;> simp [compileRanksLoop] at hi),
       (fun i _ _ hi => by rcases i with _ | _ | i <;> simp [compileRanksLoop] at hi)⟩,
      ⟨List.length_replicate, fun _ _ hr => by omega⟩, ⟨List.length_replicate, fun _ _ hr => by omega⟩⟩
  | succ R ih =>
    rcases ih with ⟨hlen0, hdec0, hb0, hD0, hDb0⟩
    set st0 := compileRanksLoop T D Dbar R
      ([SDDNode.const true, SDDNode.const false], List.replicate D.nodes.length 0, List.replicate Dbar.nodes.length 0)
    rcases compileSidePrefix_false_spec H R D.nodes.length (Nat.le_refl _) st0 hb0 hD0 hDb0 with
      ⟨⟨ext1, hext1⟩, hlen1, hdec1, hb1, hDle1, hDbEq1⟩
    set st1 := compileSidePrefix T D Dbar false R D.nodes.length st0
    have hD1 : Sim1AllLt T D (R + 1) st1.1 st1.2.1 := ⟨hDle1.1, fun u hu hr =>
      hDle1.2 u hu (by by_cases hlt : nnfNodeRank T D u < R <;> [exact Or.inl hlt; exact Or.inr ⟨hu, by omega⟩])⟩
    have hDb1 : Sim1AllLt T Dbar R st1.1 st1.2.2 := by rw [hDbEq1, hext1]; exact hDb0.append
    rcases compileSidePrefix_true_spec H R Dbar.nodes.length (Nat.le_refl _) st1 hb1 hD1 hDb1 with
      ⟨⟨ext2, hext2⟩, hlen2, hdec2, hb2, hDEq2, hDble2⟩
    set st2 := compileSidePrefix T D Dbar true R Dbar.nodes.length st1
    have hD2 : Sim1AllLt T D (R + 1) st2.1 st2.2.1 := by rw [hDEq2, hext2]; exact hD1.append
    have hDb2 : Sim1AllLt T Dbar (R + 1) st2.1 st2.2.2 := ⟨hDble2.1, fun u hu hr =>
      hDble2.2 u hu (by by_cases hlt : nnfNodeRank T Dbar u < R <;> [exact Or.inl hlt; exact Or.inr ⟨hu, by omega⟩])⟩
    rw [sumRanks_succ, sumRanks_succ]
    have hmul : (D.nodes.length + Dbar.nodes.length) * (sumRanks T D R D.nodes.length +
        rankCountUpto T D R D.nodes.length + (sumRanks T Dbar R Dbar.nodes.length +
        rankCountUpto T Dbar R Dbar.nodes.length)) = (D.nodes.length + Dbar.nodes.length) *
        (sumRanks T D R D.nodes.length + sumRanks T Dbar R Dbar.nodes.length) +
        (D.nodes.length + Dbar.nodes.length) * rankCountUpto T D R D.nodes.length +
        (D.nodes.length + Dbar.nodes.length) * rankCountUpto T Dbar R Dbar.nodes.length := by ring
    exact ⟨by change st2.1.length ≤ _; omega, by change (SDD.mk st2.1 0).decompSize ≤ _; omega, hb2, hD2, hDb2⟩

private theorem dnodeOf_root_eq {n : Nat} {T : Vtree n} {G : NNF n}
    (hT : T.IsValid) (hroot : varsAt G.nodes G.root = T.vars) : dnodeOf T G G.root = T := by
  simp only [dnodeOf, hroot]
  cases T with
  | leaf _ => simpa [Vtree.Subtree] using (Vtree.lowestCover_spec _ hT _ (Vtree.vars_nonempty _) Finset.Subset.rfl).1
  | node tL tR =>
    have hlc := Vtree.lowestCover_spec (Vtree.node tL tR) hT (Vtree.node tL tR).vars
      (Vtree.vars_nonempty _) Finset.Subset.rfl
    rcases hlc.1 with heq | hl | hr
    · exact heq
    · exfalso; rcases tR.vars_nonempty with ⟨w, hw⟩
      exact Finset.disjoint_left.1 hT.2.2
        (hl.vars_subset (hlc.2.1 (by rw [Vtree.vars]; exact Finset.mem_union_right _ hw))) hw
    · exfalso; rcases tL.vars_nonempty with ⟨w, hw⟩
      exact Finset.disjoint_left.1 hT.2.2 hw
        (hr.vars_subset (hlc.2.1 (by rw [Vtree.vars]; exact Finset.mem_union_left _ hw)))

/-- **Lemma 1 (`Bollig–Farenholtz §4.2`):** syntactic shell lists `R^+` satisfy
`|R^+| ≤ |G|`, and `sim1Compile T D Dbar` achieves quadratic size `≤ 4 * (D.size + Dbar.size) ^ 2`. -/
theorem bf21_lemma1_size_bound {n : Nat} {T : Vtree n} {D Dbar : NNF n}
    (H : Sim1Hyp T D Dbar) :
    (∀ (G : NNF n) (v : Vtree n) (p : Fin n → Bool),
      (G = D ∨ G = Dbar) → v.Subtree T → (rPlusNodes T G v p).length ≤ G.nodes.length) ∧
    (sim1Compile T D Dbar).size ≤ 4 * (D.size + Dbar.size) ^ 2 := by
  constructor
  · intro G v p hG hv
    rcases hG with rfl | rfl
    · exact nodup_len_le (rPlusNodes_props H hv p).1 fun c hc => ((rPlusNodes_props H hv p).2.2.1 c hc).1
    · exact nodup_len_le (rPlusNodes_props H.swap hv p).1 fun c hc => ((rPlusNodes_props H.swap hv p).2.2.1 c hc).1
  · rcases compileRanksLoop_spec H (2 * vtreeSize T + 2) with ⟨hlen, hdec, _, _, _⟩
    have hs1 := sumRanks_le T D (2 * vtreeSize T + 2) D.nodes.length
    have hs2 := sumRanks_le T Dbar (2 * vtreeSize T + 2) Dbar.nodes.length
    have hm2 : 2 ≤ D.nodes.length + Dbar.nodes.length := by
      have := H.smD.1.1.1.1; have := H.smDb.1.1.1.1; omega
    dsimp only [sim1Compile, SDD.size, SDD.nodeCount, SDD.decompSize, NNF.size] at hlen hdec ⊢
    nlinarith

/-- **Lemma 2 & Corollary 1 (`Bollig–Farenholtz §4.2`):** for vtree-complete smooth simple
complementary structured `d-DNNF`s `(D, Dbar)` respecting `T`, `sim1Compile T D Dbar` is a valid
`SDD` respecting `augmentVtree T` (`vtreeAuxCount T ≤ n - 2`) computing `D` identically on
original variables in size `≤ 4 * (D.size + Dbar.size) ^ 2`. -/
theorem bf21_lemma2_and_cor1_sim1 {n : Nat} {T : Vtree n} {D Dbar : NNF n}
    (hD : IsVtreeCompleteSmooth T D) (hDb : IsVtreeCompleteSmooth T Dbar)
    (hNND : NoNestedOrNNF D) (hNNDb : NoNestedOrNNF Dbar)
    (hSatD : AllSatNNF D) (hSatDb : AllSatNNF Dbar)
    (hcomp : ∀ x : Fin n → Bool, evalNNF Dbar x = !evalNNF D x) :
    let S := sim1Compile T D Dbar
    IsSDDRespecting (augmentVtree T) S ∧
    vtreeAuxCount T ≤ n - 2 ∧
    (∀ x : Fin (n + vtreeAuxCount T) → Bool, evalSDD S x = evalNNF D (projAssign x)) ∧
    S.size ≤ 4 * (D.size + Dbar.size) ^ 2 := by
  let H : Sim1Hyp T D Dbar := ⟨hD, hDb, hNND, hNNDb, hSatD, hSatDb, hcomp⟩
  rcases compileRanksLoop_spec H (2 * vtreeSize T + 2) with ⟨_, _, hb, hDlt, _⟩
  have hT := hD.1.2.2.1
  have hrootLt : D.root < D.nodes.length := hD.1.1.1.1
  have hsubR : (dnodeOf T D D.root).Subtree T := (isVtreeCompleteSmooth_props hD).1 D.root hrootLt
  have hrkLt : nnfNodeRank T D D.root < 2 * vtreeSize T + 2 := by
    have hle := vtreeSize_le_of_subtree hsubR
    simp only [nnfNodeRank]
    cases D.nodes[D.root]? with
    | none => dsimp only; omega
    | some nd => cases nd <;> dsimp only <;> omega
  rcases hDlt.2 D.root hrootLt hrkLt with ⟨hidxLt, hresp, hev⟩
  have hrootEq : dnodeOf T D D.root = T := dnodeOf_root_eq hT hD.2.2.2.1
  rw [hrootEq] at hresp
  refine ⟨⟨(augmentVtree_isValid hT).1, ⟨hidxLt, hb.wf⟩, ?_⟩, vtreeAuxCount_le_n_sub_two hT, hev,
    (bf21_lemma1_size_bound H).2⟩
  exact hresp.mono ((sim1NodeVtree_subtree_outer T T _).trans (by rw [augVtreeOuter_root]; exact Vtree.Subtree.refl _))

/-- **Theorem 1 (Vtree-Complete Smooth Quadratic Version, `Bollig–Farenholtz §4.1–4.2`):**
every pair of complementary vtree-complete smooth simple structured `d-DNNF`s `(D, Dbar)` admits
an equivalent `SDD` respecting `augmentVtree T` (`≤ n - 2` aux vars) of quadratic size
`≤ 4 * (D.size + Dbar.size) ^ 2`. -/
theorem bf21_theorem1_vtreeCompleteSmooth_quadratic {n : Nat} {T : Vtree n} {D Dbar : NNF n}
    (hD : IsVtreeCompleteSmooth T D) (hDb : IsVtreeCompleteSmooth T Dbar)
    (hNND : NoNestedOrNNF D) (hNNDb : NoNestedOrNNF Dbar)
    (hSatD : AllSatNNF D) (hSatDb : AllSatNNF Dbar)
    (hcomp : ∀ x : Fin n → Bool, evalNNF Dbar x = !evalNNF D x) :
    ∃ S : SDD (n + vtreeAuxCount T),
      IsSDDRespecting (augmentVtree T) S ∧
      vtreeAuxCount T ≤ n - 2 ∧
      (∀ x : Fin (n + vtreeAuxCount T) → Bool, evalSDD S x = evalNNF D (projAssign x)) ∧
      S.size ≤ 4 * (D.size + Dbar.size) ^ 2 :=
  ⟨sim1Compile T D Dbar, bf21_lemma2_and_cor1_sim1 hD hDb hNND hNNDb hSatD hSatDb hcomp⟩

/-- **Theorem 1 (General Polynomial Simulation, `Bollig–Farenholtz §4.1`):** any pair `(D, Dbar)`
of complementary `IsStructDDNNF T` DAGs (`T` arbitrary valid vtree) compiles to an `SDD` over
`augmentVtree T` (`vtreeAuxCount T ≤ n - 2`) of size `≤ 5184 * n ^ 2 * (D.size + Dbar.size + 1) ^ 4`
(and `≤ 5184 * (D.size + Dbar.size + n + 1) ^ 6`). -/
theorem bf21_theorem1_general_poly {n : Nat} {T : Vtree n} {D Dbar : NNF n}
    (hD : IsStructDDNNF T D) (hDb : IsStructDDNNF T Dbar)
    (hcomp : ∀ x : Fin n → Bool, evalNNF Dbar x = !evalNNF D x) :
    ∃ S : SDD (n + vtreeAuxCount T),
      IsSDDRespecting (augmentVtree T) S ∧
      vtreeAuxCount T ≤ n - 2 ∧
      (∀ x : Fin (n + vtreeAuxCount T) → Bool, evalSDD S x = evalNNF D (projAssign x)) ∧
      S.size ≤ 5184 * n ^ 2 * (D.size + Dbar.size + 1) ^ 4 ∧
      S.size ≤ 5184 * (D.size + Dbar.size + n + 1) ^ 6 := by
  have hT := hD.2.2.1
  have hnPos : 1 ≤ n := by rcases T.vars_nonempty with ⟨w, _⟩; exact Nat.lt_of_le_of_lt (Nat.zero_le w.val) w.isLt
  have hbnd1 : 1 ≤ 5184 * n ^ 2 * (D.size + Dbar.size + 1) ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hbnd2 : 1 ≤ 5184 * (D.size + Dbar.size + n + 1) ^ 6 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  let D1 := simpleStructDDNNF D; let Db1 := simpleStructDDNNF Dbar
  rcases simpleStructDDNNF_spec hD with ⟨hSt1, hSi1, _, hE1, hEv1, _⟩
  rcases simpleStructDDNNF_spec hDb with ⟨hSt2, hSi2, _, hE2, hEv2, _⟩
  have hconstSDD : ∀ b : Bool, IsSDDRespecting (augmentVtree T) (⟨[.const b], 0⟩ : SDD (n + vtreeAuxCount T)) ∧
      (⟨[.const b], 0⟩ : SDD (n + vtreeAuxCount T)).size ≤ 5184 * n ^ 2 * (D.size + Dbar.size + 1) ^ 4 ∧
      (⟨[.const b], 0⟩ : SDD (n + vtreeAuxCount T)).size ≤ 5184 * (D.size + Dbar.size + n + 1) ^ 6 := fun b =>
    ⟨⟨(augmentVtree_isValid hT).1, ⟨Nat.zero_lt_one, fun i _ _ hi => by cases i <;> simp at hi⟩,
      by rw [RespectsSubtree]; simp⟩,
     by rw [show (⟨[.const b], 0⟩ : SDD (n + vtreeAuxCount T)).size = 1 from rfl]; exact hbnd1,
     by rw [show (⟨[.const b], 0⟩ : SDD (n + vtreeAuxCount T)).size = 1 from rfl]; exact hbnd2⟩
  by_cases hC1 : ∃ b : Bool, D1 = ⟨[.const b], 0⟩
  · rcases hC1 with ⟨b, hb⟩; rcases hconstSDD b with ⟨hR, hB1, hB2⟩
    refine ⟨⟨[.const b], 0⟩, hR, vtreeAuxCount_le_n_sub_two hT, fun x => ?_, hB1, hB2⟩
    rw [show evalSDD (⟨[.const b], 0⟩ : SDD (n + vtreeAuxCount T)) x = b from evalSDDAt_const _ _ rfl,
      ← hEv1 (projAssign x), show simpleStructDDNNF D = ⟨[.const b], 0⟩ from hb, evalNNF, evalAt_const _ _ rfl]
  · by_cases hC2 : ∃ b : Bool, Db1 = ⟨[.const b], 0⟩
    · rcases hC2 with ⟨b, hb⟩; rcases hconstSDD (!b) with ⟨hR, hB1, hB2⟩
      refine ⟨⟨[.const (!b)], 0⟩, hR, vtreeAuxCount_le_n_sub_two hT, fun x => ?_, hB1, hB2⟩
      rw [show evalSDD (⟨[.const (!b)], 0⟩ : SDD (n + vtreeAuxCount T)) x = !b from evalSDDAt_const _ _ rfl,
        ← Bool.not_not (evalNNF D (projAssign x)), ← hcomp (projAssign x), ← hEv2 (projAssign x),
        show simpleStructDDNNF Dbar = ⟨[.const b], 0⟩ from hb, evalNNF, evalAt_const _ _ rfl]
    · rcases isSimpleNNF_props hSi1 hC1 with ⟨hNN1, _, hne1, hnc1⟩
      rcases isSimpleNNF_props hSi2 hC2 with ⟨hNN2, _, hne2, hnc2⟩
      rcases smoothStructDDNNF_spec hSt1 hNN1 hnc1 hne1 with ⟨hSm1, hNNs1, hSz1, _, hEvs1, _⟩
      rcases smoothStructDDNNF_spec hSt2 hNN2 hnc2 hne2 with ⟨hSm2, hNNs2, hSz2, _, hEvs2, _⟩
      rcases bf21_theorem1_vtreeCompleteSmooth_quadratic hSm1 hSm2 hNNs1 hNNs2
        (smoothStructDDNNF_allSat hSt1 hNN1 hnc1 hne1 (allSatNNF_of_isSimpleNNF hSi1 hC1))
        (smoothStructDDNNF_allSat hSt2 hNN2 hnc2 hne2 (allSatNNF_of_isSimpleNNF hSi2 hC2))
        (fun x => by rw [hEvs2 x, hEv2 x, hcomp x, hEvs1 x, hEv1 x]) with ⟨S, hSresp, hAux, hSev, hSsz⟩
      have hSmBd : ∀ {G G1 : NNF n}, G1.edgeSize ≤ G.size * (G.size + 1) →
          (smoothStructDDNNF T G1).size ≤ 9 * vtreeSize T * (G1.edgeSize + 1) →
          (smoothStructDDNNF T G1).size ≤ 18 * n * (G.size + 1) ^ 2 := fun {G G1} hE hSz =>
        calc (smoothStructDDNNF T G1).size ≤ 9 * vtreeSize T * (G1.edgeSize + 1) := hSz
          _ ≤ 9 * (2 * n) * (G.size + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 (vtreeSize_le_two_mul_n hT))
              (by nlinarith)
          _ = 18 * n * (G.size + 1) ^ 2 := by ring
      have hsum : (smoothStructDDNNF T D1).size + (smoothStructDDNNF T Db1).size ≤
          36 * n * (D.size + Dbar.size + 1) ^ 2 := by
        have hsq : (D.size + 1) ^ 2 + (Dbar.size + 1) ^ 2 ≤ 2 * (D.size + Dbar.size + 1) ^ 2 := by
          have := Nat.pow_le_pow_left (by omega : D.size + 1 ≤ D.size + Dbar.size + 1) 2
          have := Nat.pow_le_pow_left (by omega : Dbar.size + 1 ≤ D.size + Dbar.size + 1) 2; omega
        calc _ ≤ 18 * n * (D.size + 1) ^ 2 + 18 * n * (Dbar.size + 1) ^ 2 :=
              Nat.add_le_add (hSmBd hE1 hSz1) (hSmBd hE2 hSz2)
          _ = 18 * n * ((D.size + 1) ^ 2 + (Dbar.size + 1) ^ 2) := by rw [← Nat.mul_add]
          _ ≤ 18 * n * (2 * (D.size + Dbar.size + 1) ^ 2) := Nat.mul_le_mul_left _ hsq
          _ = 36 * n * (D.size + Dbar.size + 1) ^ 2 := by ring
      have hSsz1 : S.size ≤ 5184 * n ^ 2 * (D.size + Dbar.size + 1) ^ 4 := calc S.size
        _ ≤ 4 * ((smoothStructDDNNF T D1).size + (smoothStructDDNNF T Db1).size) ^ 2 := hSsz
        _ ≤ 4 * (36 * n * (D.size + Dbar.size + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsum 2)
        _ = 5184 * n ^ 2 * (D.size + Dbar.size + 1) ^ 4 := by ring
      have hSsz2 : S.size ≤ 5184 * (D.size + Dbar.size + n + 1) ^ 6 := calc S.size
        _ ≤ 5184 * n ^ 2 * (D.size + Dbar.size + 1) ^ 4 := hSsz1
        _ ≤ 5184 * (D.size + Dbar.size + n + 1) ^ 2 * (D.size + Dbar.size + n + 1) ^ 4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 5184 (Nat.pow_le_pow_left (by omega) 2))
              (Nat.pow_le_pow_left (by omega) 4)
        _ = 5184 * (D.size + Dbar.size + n + 1) ^ 6 := by ring
      exact ⟨S, hSresp, hAux, fun x => (hSev x).trans ((hEvs1 (projAssign x)).trans (hEv1 (projAssign x))),
        hSsz1, hSsz2⟩

end PNP.BF21StructDDNNFToSDDSimulationCore
