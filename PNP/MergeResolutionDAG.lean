/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore

/-!
# Exact Merge Resolution DAG Compilation, Syntactic Restriction, & Pruning (`[VLFK23]`)

This module provides the shared DAG-level proof-transformation machinery for the
Vinyals-Li-Fleming-Kolokolova-Ganesh (*SAT 2023*,
`https://doi.org/10.4230/LIPIcs.SAT.2023.27`; preprint `arXiv:2304.09422v1`,
`https://doi.org/10.48550/arXiv.2304.09422`) separation arguments:

1. **Exact DAG Compilation (`rmaRefutation_to_exactGeneralRMADAG`):**
   Compiles step-based `RMARefutation` proofs into explicit `ExactGeneralRMADAG`s preserving
   node-indexed resolution steps, X-dependency (`exactNodeDependsX`), and ancestor reachability.
2. **Syntactic Restriction `s(pi|_rho)` & `NoWReuse` (`SubstState`, `Lemma 5.3`):**
   Implements literal restriction `clauseRestrictBool`, non-merge pivot survival when
   restricting X-variables while leaving W-variables free (`subst_wOnly_outdegree_le`), and the
   tree-like W-subDAG property (`lemma_5_3_wOnly_nonMerge`).
3. **Ancestor Pruning (`exactDAGPruneToAncestors`):**
   Prunes dead nodes not reaching a target node while preserving validity, ancestor
   relations, `W`-only outdegree bounds, and non-increasing resolution count.
-/

set_option autoImplicit false

namespace PNP.MergeResolutionDAG

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.MergeResolutionCore

/-! ## Section 1: `ExactGeneralRMADAG` Compilation (`rmaRefutation_to_exactGeneralRMADAG`) -/

/-- Boolean check whether `nd` is a resolution node (`resolveNode`). -/
def exactDAGNodeIsResolve {n : Nat} : ExactDAGNode n → Bool
  | .axiomNode _ => false
  | .resolveNode _ _ _ _ => true

/-- Number of resolution steps (`resolveNode`s) in an `ExactGeneralRMADAG`. -/
def exactDAGResolveCount {n : Nat} {cnf : CNF n} (π : ExactGeneralRMADAG cnf) : Nat :=
  π.nodes.countP exactDAGNodeIsResolve

/-- Resolution-node count never exceeds total node list length. -/
theorem exactDAGResolveCount_le_length {n : Nat} {cnf : CNF n}
    (π : ExactGeneralRMADAG cnf) : exactDAGResolveCount π ≤ π.nodes.length :=
  List.countP_le_length

/-- Boolean check whether clause `c` is supported solely on `isW`-marked variables. -/
def isWClauseBool {n : Nat} (isW : Fin n → Bool) (c : Clause n) : Bool :=
  c.all (fun lt => isW lt.var)

/-- Decidable check whether node `j` depends on at least one non-`W` (`X`) axiom in `nodes`. -/
def exactNodeDependsX {n : Nat} (isW : Fin n → Bool) (nodes : List (ExactDAGNode n)) :
    Nat → Bool
  | j =>
      match nodes[j]? with
      | some (.axiomNode c) => !(isWClauseBool isW c)
      | some (.resolveNode iL iR _ _) =>
          (if _ : iL < j then exactNodeDependsX isW nodes iL else false) ||
          (if _ : iR < j then exactNodeDependsX isW nodes iR else false)
      | none => false
termination_by j => j

/-- Axiom nodes depend on `X` iff their clause is not purely `W`-supported. -/
theorem exactNodeDependsX_axiom {n : Nat} (isW : Fin n → Bool) (nodes : List (ExactDAGNode n))
    {j : Nat} {c : Clause n} (hj : nodes[j]? = some (.axiomNode c)) :
    exactNodeDependsX isW nodes j = !(isWClauseBool isW c) := by
  rw [exactNodeDependsX, hj]

/-- Resolution nodes depend on `X` iff either premise depends on `X`. -/
theorem exactNodeDependsX_resolve {n : Nat} (isW : Fin n → Bool) (nodes : List (ExactDAGNode n))
    {j iL iR : Nat} {v : Fin n} {c : Clause n}
    (hj : nodes[j]? = some (.resolveNode iL iR v c)) (hL : iL < j) (hR : iR < j) :
    exactNodeDependsX isW nodes j =
      (exactNodeDependsX isW nodes iL || exactNodeDependsX isW nodes iR) := by
  rw [exactNodeDependsX, hj]
  simp only [hL, hR, ↓reduceDIte]

/-- Truncating a DAG prefix preserves `exactNodeDependsX` for earlier indices. -/
theorem exactNodeDependsX_take {n : Nat} (isW : Fin n → Bool) (nodes : List (ExactDAGNode n))
    {k j : Nat} (hj : j < k) :
    exactNodeDependsX isW (nodes.take k) j = exactNodeDependsX isW nodes j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
      let ns' := nodes.take k
      have hget : ns'[j]? = nodes[j]? := List.getElem?_take_of_lt hj
      dsimp only [ns'] at hget
      rw [exactNodeDependsX, exactNodeDependsX, hget]
      cases nodes[j]? with
      | none => rfl
      | some nd =>
          cases nd with
          | axiomNode c => rfl
          | resolveNode iL iR v c =>
              by_cases hL : iL < j <;> by_cases hR : iR < j
              · simp only [hL, hR, ↓reduceDIte]
                rw [ih iL hL (Nat.lt_trans hL hj), ih iR hR (Nat.lt_trans hR hj)]
              · simp only [hL, hR, ↓reduceDIte]
                rw [ih iL hL (Nat.lt_trans hL hj)]
              · simp only [hL, hR, ↓reduceDIte]
                rw [ih iR hR (Nat.lt_trans hR hj)]
              · simp only [hL, hR, ↓reduceDIte]

/-- Check whether `u` is an ancestor of `j` in `nodes` (`ExactDAGAncestor nodes u j`). -/
def exactNodeIsAncestor {n : Nat} (nodes : List (ExactDAGNode n)) (u : Nat) : Nat → Bool
  | j =>
      if u == j then
        j < nodes.length
      else if u < j then
        match nodes[j]? with
        | some (.resolveNode iL iR _ _) =>
            (if _ : iL < j then exactNodeIsAncestor nodes u iL else false) ||
            (if _ : iR < j then exactNodeIsAncestor nodes u iR else false)
        | _ => false
      else false
termination_by j => j

/-- Any ancestor index in a well-ordered `ExactDAGNode` list precedes its descendant. -/
theorem exactDAGAncestor_le {n : Nat} {nodes : List (ExactDAGNode n)}
    (hv : ∀ j, (hj : j < nodes.length) →
      match nodes[j] with
      | .axiomNode _ => True
      | .resolveNode iL iR _ _ => iL < j ∧ iR < j)
    {u j : Nat} (ha : ExactDAGAncestor nodes u j) : u ≤ j ∧ j < nodes.length := by
  induction ha with
  | refl hj => exact ⟨Nat.le_refl u, hj⟩
  | @stepL iL iR j' v c hj' hnd _ ih =>
      have hlt := hv j' hj'
      have hnd' : nodes[j'] = .resolveNode iL iR v c :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hj', hnd])
      rw [hnd'] at hlt
      exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt hlt.1), hj'⟩
  | @stepR iL iR j' v c hj' hnd _ ih =>
      have hlt := hv j' hj'
      have hnd' : nodes[j'] = .resolveNode iL iR v c :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hj', hnd])
      rw [hnd'] at hlt
      exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt hlt.2), hj'⟩

/-- Boolean `exactNodeIsAncestor` agrees with the inductive `ExactDAGAncestor` relation. -/
theorem exactNodeIsAncestor_iff {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) (u j : Nat) :
    exactNodeIsAncestor nodes u j = true ↔ ExactDAGAncestor nodes u j := by
  have hv_lt : ∀ m, (hm : m < nodes.length) →
      match nodes[m] with
      | .axiomNode _ => True
      | .resolveNode iL iR _ _ => iL < m ∧ iR < m := by
    intro m hm; have hs := hv m hm
    cases hnd : nodes[m] with
    | axiomNode _ => trivial
    | resolveNode _ _ _ _ => rw [hnd] at hs; exact ⟨hs.1, hs.2.1⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
      rw [exactNodeIsAncestor]
      by_cases heq : u = j
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
        constructor
        · intro hj; exact .refl u hj
        · intro ha; exact (exactDAGAncestor_le hv_lt ha).2
      · simp only [beq_iff_eq, heq, ↓reduceIte]
        by_cases hlt : u < j
        · simp only [hlt, ↓reduceIte]
          cases hnd : nodes[j]? with
          | none =>
              simp only [Bool.false_eq_true, false_iff]
              intro ha
              have hlen := (exactDAGAncestor_le hv_lt ha).2
              rw [List.getElem?_eq_getElem hlen] at hnd; cases hnd
          | some nd =>
              cases nd with
              | axiomNode c =>
                  simp only [Bool.false_eq_true, false_iff]
                  intro ha; cases ha with
                  | refl => exact heq rfl
                  | stepL _ hs _ => rw [hnd] at hs; cases hs
                  | stepR _ hs _ => rw [hnd] at hs; cases hs
              | resolveNode iL iR v c =>
                  have hj_len : j < nodes.length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hnd; cases hnd
                  have hs := hv j hj_len
                  rw [List.getElem?_eq_getElem hj_len] at hnd
                  simp only [Option.some.injEq] at hnd
                  rw [hnd] at hs
                  have hLi := hs.1; have hRi := hs.2.1
                  simp only [hLi, hRi, ↓reduceDIte, Bool.or_eq_true, ih iL hLi, ih iR hRi]
                  constructor
                  · rintro (h | h)
                    · exact .stepL hj_len (by rw [List.getElem?_eq_getElem hj_len, hnd]) h
                    · exact .stepR hj_len (by rw [List.getElem?_eq_getElem hj_len, hnd]) h
                  · intro ha; cases ha with
                    | refl => exact absurd rfl heq
                    | stepL _ hsm haL =>
                        rw [List.getElem?_eq_getElem hj_len, hnd] at hsm
                        cases hsm; exact Or.inl haL
                    | stepR _ hsm haR =>
                        rw [List.getElem?_eq_getElem hj_len, hnd] at hsm
                        cases hsm; exact Or.inr haR
        · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro ha
          have hle := (exactDAGAncestor_le hv_lt ha).1
          omega

/-- Node `j` satisfies `exactNodeDependsX` iff it has a non-`W` axiom ancestor. -/
theorem exactNodeDependsX_iff_ancestor {n : Nat} (isW : Fin n → Bool) {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes) :
    ∀ j, j < nodes.length →
      (exactNodeDependsX isW nodes j = true ↔
        ∃ a c, ExactDAGAncestor nodes a j ∧
          nodes[a]? = some (.axiomNode c) ∧ isWClauseBool isW c = false) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      have hs := hv j hj
      cases hnd : nodes[j] with
      | axiomNode c =>
          have hj_eq : nodes[j]? = some (.axiomNode c) := by
            rw [List.getElem?_eq_getElem hj, hnd]
          rw [exactNodeDependsX_axiom isW nodes hj_eq]
          constructor
          · intro hd
            refine ⟨j, c, .refl j hj, hj_eq, ?_⟩
            cases hb : isWClauseBool isW c <;> simp_all
          · rintro ⟨a, c', ha, hax, hnw⟩
            cases ha with
            | refl =>
                rw [hj_eq] at hax; cases hax; simp [hnw]
            | stepL _ hst _ => rw [hj_eq] at hst; cases hst
            | stepR _ hst _ => rw [hj_eq] at hst; cases hst
      | resolveNode iL iR v c =>
          rw [hnd] at hs
          have hj_eq : nodes[j]? = some (.resolveNode iL iR v c) := by
            rw [List.getElem?_eq_getElem hj, hnd]
          rw [exactNodeDependsX_resolve isW nodes hj_eq hs.1 hs.2.1]
          have ihL := ih iL hs.1 (Nat.lt_trans hs.1 hj)
          have ihR := ih iR hs.2.1 (Nat.lt_trans hs.2.1 hj)
          rw [Bool.or_eq_true, ihL, ihR]
          constructor
          · rintro (⟨a, c', ha, hax, hnw⟩ | ⟨a, c', ha, hax, hnw⟩)
            · exact ⟨a, c', .stepL hj hj_eq ha, hax, hnw⟩
            · exact ⟨a, c', .stepR hj hj_eq ha, hax, hnw⟩
          · rintro ⟨a, c', ha, hax, hnw⟩
            cases ha with
            | refl => rw [hj_eq] at hax; cases hax
            | stepL _ hst haL =>
                rw [hj_eq] at hst; cases hst
                exact Or.inl ⟨a, c', haL, hax, hnw⟩
            | stepR _ hst haR =>
                rw [hj_eq] at hst; cases hst
                exact Or.inr ⟨a, c', haR, hax, hnw⟩

/-- Any prefix of a valid `ExactDAGNode` list remains valid. -/
theorem exactDAGNodesValid_take {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) (k : Nat) :
    exactDAGNodesValid cnf (nodes.take k) := by
  intro j hj
  have hlen : (nodes.take k).length = min k nodes.length := List.length_take
  have hjk : j < k := by rw [hlen] at hj; exact Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
  have hjn : j < nodes.length := by rw [hlen] at hj; exact Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
  let tk := nodes.take k
  have hnd : tk[j] = nodes[j] := List.getElem_take
  have hs := hv j hjn
  change match tk[j] with
    | .axiomNode c => c ∈ cnf ∧ IsNonTaut c
    | .resolveNode iL iR v c =>
        iL < j ∧ iR < j ∧
          ∃ nL nR, tk[iL]? = some nL ∧ tk[iR]? = some nR ∧
            IsExactResolve nL.clause nR.clause v c ∧ IsNonTaut c
  rw [hnd]
  cases hnd_eq : nodes[j] with
  | axiomNode c => rw [hnd_eq] at hs; exact hs
  | resolveNode iL iR v c =>
      rw [hnd_eq] at hs
      obtain ⟨hL, hR, nL, nR, hnL, hnR, hres, hnt⟩ := hs
      refine ⟨hL, hR, nL, nR, ?_, ?_, hres, hnt⟩
      · dsimp only [tk]; rw [List.getElem?_take_of_lt (Nat.lt_trans hL hjk)]; exact hnL
      · dsimp only [tk]; rw [List.getElem?_take_of_lt (Nat.lt_trans hR hjk)]; exact hnR

/-- List `take` does not increase `countP` for any predicate. -/
theorem dagCountP_mono_list {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (k : Nat), (xs.take k).countP p ≤ xs.countP p
  | [], _ => by simp
  | _ :: _, 0 => Nat.zero_le _
  | x :: xs, k + 1 => by
      simp only [List.take_succ_cons, List.countP_cons]
      split_ifs <;> exact Nat.add_le_add_right (dagCountP_mono_list p xs k) _

/-- Truncating a DAG prefix does not increase any node's outdegree. -/
theorem exactDAGOutdegree_take_le {n : Nat} (nodes : List (ExactDAGNode n)) (k u : Nat) :
    exactDAGOutdegree (nodes.take k) u ≤ exactDAGOutdegree nodes u :=
  dagCountP_mono_list _ nodes k

/-- Appending a resolution node adds `1` to the outdegree of its premises. -/
theorem exactDAGOutdegree_push_resolve {n : Nat} (nodes : List (ExactDAGNode n))
    (iL iR : Nat) (v : Fin n) (c : Clause n) (u : Nat) :
    exactDAGOutdegree (nodes ++ [.resolveNode iL iR v c]) u =
      exactDAGOutdegree nodes u +
        (if decide (iL = u) || decide (iR = u) then 1 else 0) := by
  unfold exactDAGOutdegree
  rw [List.countP_append, List.countP_singleton]

/-- Appending an axiom node leaves all node outdegrees unchanged. -/
theorem exactDAGOutdegree_push_axiom {n : Nat} (nodes : List (ExactDAGNode n))
    (c : Clause n) (u : Nat) :
    exactDAGOutdegree (nodes ++ [.axiomNode c]) u = exactDAGOutdegree nodes u := by
  unfold exactDAGOutdegree
  rw [List.countP_append, List.countP_singleton]; simp

/-- Out-of-bounds indices in a valid `ExactDAGNode` list have outdegree `0`. -/
theorem exactDAGOutdegree_zero_of_ge {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) {u : Nat} (hu : nodes.length ≤ u) :
    exactDAGOutdegree nodes u = 0 := by
  unfold exactDAGOutdegree
  rw [List.countP_eq_zero]
  intro nd hnd
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hnd
  have hs := hv j hj
  rw [hjeq] at hs
  cases nd with
  | axiomNode _ => simp
  | resolveNode iL iR _ _ =>
      have h1 : iL < nodes.length := Nat.lt_trans hs.1 hj
      have h2 : iR < nodes.length := Nat.lt_trans hs.2.1 hj
      have hne1 : iL ≠ u := Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 hu)
      have hne2 : iR ≠ u := Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hu)
      simp [hne1, hne2]

private theorem exactDAGNodesValid_push_axiom {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes)
    {c : Clause n} (hc : c ∈ cnf) (hnt : IsNonTaut c) :
    exactDAGNodesValid cnf (nodes ++ [.axiomNode c]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  let ns1 := nodes ++ [.axiomNode c]
  change match ns1[j] with
    | .axiomNode a => a ∈ cnf ∧ IsNonTaut a
    | .resolveNode iL iR v r =>
        iL < j ∧ iR < j ∧
          ∃ nL nR, ns1[iL]? = some nL ∧ ns1[iR]? = some nR ∧
            IsExactResolve nL.clause nR.clause v r ∧ IsNonTaut r
  by_cases hlt : j < nodes.length
  · have heq : ns1[j] = nodes[j] := by dsimp only [ns1]; exact List.getElem_append_left hlt
    have hs := hv j hlt
    rw [heq]
    cases hnd : nodes[j] with
    | axiomNode a => rw [hnd] at hs; exact hs
    | resolveNode iL iR v r =>
        rw [hnd] at hs
        obtain ⟨hL, hR, nL, nR, hnL, hnR, hres, hntr⟩ := hs
        refine ⟨hL, hR, nL, nR, ?_, ?_, hres, hntr⟩
        · dsimp only [ns1]; rw [List.getElem?_append_left (Nat.lt_trans hL hlt)]; exact hnL
        · dsimp only [ns1]; rw [List.getElem?_append_left (Nat.lt_trans hR hlt)]; exact hnR
  · have hj_eq : j = nodes.length := by omega
    subst hj_eq
    have heq : ns1[nodes.length] = .axiomNode c := by simp [ns1]
    rw [heq]; exact ⟨hc, hnt⟩

private theorem exactDAGNodesValid_push_resolve {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes)
    {iL iR : Nat} (hL : iL < nodes.length) (hR : iR < nodes.length)
    {nL nR : ExactDAGNode n} (hnL : nodes[iL]? = some nL) (hnR : nodes[iR]? = some nR)
    {v : Fin n} {c : Clause n} (hres : IsExactResolve nL.clause nR.clause v c)
    (hnt : IsNonTaut c) :
    exactDAGNodesValid cnf (nodes ++ [.resolveNode iL iR v c]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  let ns1 := nodes ++ [.resolveNode iL iR v c]
  change match ns1[j] with
    | .axiomNode a => a ∈ cnf ∧ IsNonTaut a
    | .resolveNode aL aR av ar =>
        aL < j ∧ aR < j ∧
          ∃ pL pR, ns1[aL]? = some pL ∧ ns1[aR]? = some pR ∧
            IsExactResolve pL.clause pR.clause av ar ∧ IsNonTaut ar
  by_cases hlt : j < nodes.length
  · have heq : ns1[j] = nodes[j] := by dsimp only [ns1]; exact List.getElem_append_left hlt
    have hs := hv j hlt
    rw [heq]
    cases hnd : nodes[j] with
    | axiomNode a => rw [hnd] at hs; exact hs
    | resolveNode aL aR av ar =>
        rw [hnd] at hs
        obtain ⟨haL, haR, pL, pR, hpL, hpR, hpres, hpnt⟩ := hs
        refine ⟨haL, haR, pL, pR, ?_, ?_, hpres, hpnt⟩
        · dsimp only [ns1]; rw [List.getElem?_append_left (Nat.lt_trans haL hlt)]; exact hpL
        · dsimp only [ns1]; rw [List.getElem?_append_left (Nat.lt_trans haR hlt)]; exact hpR
  · have hj_eq : j = nodes.length := by omega
    subst hj_eq
    have heq : ns1[nodes.length] = .resolveNode iL iR v c := by simp [ns1]
    rw [heq]
    refine ⟨hL, hR, nL, nR, ?_, ?_, hres, hnt⟩
    · dsimp only [ns1]; rw [List.getElem?_append_left hL]; exact hnL
    · dsimp only [ns1]; rw [List.getElem?_append_left hR]; exact hnR

/-- Prefix extension relation on `ExactDAGNode` lists. -/
def ExactDAGExt {n : Nat} (ns₁ ns₂ : List (ExactDAGNode n)) : Prop :=
  ns₁.length ≤ ns₂.length ∧ ∀ j < ns₁.length, ns₂[j]? = ns₁[j]?

/-- Reflexivity of `ExactDAGExt`. -/
theorem exactDAGExt_refl {n : Nat} (ns : List (ExactDAGNode n)) : ExactDAGExt ns ns :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-- Transitivity of `ExactDAGExt`. -/
theorem exactDAGExt_trans {n : Nat} {a b c : List (ExactDAGNode n)}
    (h1 : ExactDAGExt a b) (h2 : ExactDAGExt b c) : ExactDAGExt a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun j hj => by rw [h2.2 j (Nat.lt_of_lt_of_le hj h1.1), h1.2 j hj]⟩

/-- Appending one node extends an `ExactDAGNode` list. -/
theorem exactDAGExt_push {n : Nat} (ns : List (ExactDAGNode n)) (nd : ExactDAGNode n) :
    ExactDAGExt ns (ns ++ [nd]) :=
  ⟨by simp, fun j hj => List.getElem?_append_left hj⟩

/-- Transitivity of `ExactDAGAncestor`. -/
theorem exactDAGAncestor_trans {n : Nat} {nodes : List (ExactDAGNode n)} {a b c : Nat}
    (hab : ExactDAGAncestor nodes a b) (hbc : ExactDAGAncestor nodes b c) :
    ExactDAGAncestor nodes a c := by
  induction hbc with
  | refl => exact hab
  | stepL hj hget _ ih => exact .stepL hj hget ih
  | stepR hj hget _ ih => exact .stepR hj hget ih

/-- Ancestor reachability is preserved under `ExactDAGExt`. -/
theorem exactDAGAncestor_of_ext {n : Nat} {ns₁ ns₂ : List (ExactDAGNode n)}
    (hex : ExactDAGExt ns₁ ns₂) {a j : Nat} (ha : ExactDAGAncestor ns₁ a j) :
    ExactDAGAncestor ns₂ a j := by
  induction ha with
  | refl hi => exact .refl a (Nat.lt_of_lt_of_le hi hex.1)
  | @stepL iL iR j' v c hj' hget _ ih =>
      exact .stepL (Nat.lt_of_lt_of_le hj' hex.1) (by rw [hex.2 j' hj']; exact hget) ih
  | @stepR iL iR j' v c hj' hget _ ih =>
      exact .stepR (Nat.lt_of_lt_of_le hj' hex.1) (by rw [hex.2 j' hj']; exact hget) ih

/-- Merge status is preserved under `ExactDAGExt`. -/
theorem exactNodeIsMerge_of_ext {n : Nat} {ns₁ ns₂ : List (ExactDAGNode n)}
    (hex : ExactDAGExt ns₁ ns₂) {m : ExactDAGNode n} (hm : exactNodeIsMerge ns₁ m) :
    exactNodeIsMerge ns₂ m := by
  cases m with
  | axiomNode _ => cases hm
  | resolveNode iL iR v c =>
      obtain ⟨nL, nR, hnL, hnR, hmg⟩ := hm
      have hLi : iL < ns₁.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hnL; cases hnL
      have hRi : iR < ns₁.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hnR; cases hnR
      exact ⟨nL, nR, by rw [hex.2 iL hLi]; exact hnL, by rw [hex.2 iR hRi]; exact hnR, hmg⟩

private structure CompileRMABuild {n : Nat} (cnf : CNF n) where
  nodes : List (ExactDAGNode n)
  valid : exactDAGNodesValid cnf nodes
  dbMap : List (Clause n × Nat)
  dbOk : ∀ c idx, (c, idx) ∈ dbMap →
    ∃ nd, idx < nodes.length ∧ nodes[idx]? = some nd ∧ nd.clause = c ∧
      ((∃ iL iR v cl, nd = .resolveNode iL iR v cl) →
        ∃ m ndm, ExactDAGAncestor nodes m idx ∧ nodes[m]? = some ndm ∧
          exactNodeIsMerge nodes ndm)
  reusedOk : ∀ i, (hi : i < nodes.length) →
    (∃ iL iR v c, nodes[i] = .resolveNode iL iR v c) →
    2 ≤ exactDAGOutdegree nodes i →
    ∃ m ndm, ExactDAGAncestor nodes m i ∧ nodes[m]? = some ndm ∧
      exactNodeIsMerge nodes ndm

private def compileInitAxioms {n : Nat} (cnf : CNF n) :
    ∀ (xs : List (Clause n)),
      (∀ c ∈ xs, c ∈ cnf ∧ IsNonTaut c) →
      { b : CompileRMABuild cnf // b.nodes.countP exactDAGNodeIsResolve = 0 ∧
        ∀ c ∈ xs, ∃ idx, (c, idx) ∈ b.dbMap }
  | [], _ =>
      ⟨⟨[], (fun _ hj => by cases hj), [], (fun _ _ h => by cases h),
        (fun _ hi => by cases hi)⟩, rfl, (fun _ h => by cases h)⟩
  | c :: cs, hxs =>
      let prev := compileInitAxioms cnf cs (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      let b0 := prev.1
      let hc := hxs c List.mem_cons_self
      let nodes1 := b0.nodes ++ [.axiomNode c]
      let valid1 := exactDAGNodesValid_push_axiom b0.valid hc.1 hc.2
      let newIdx := b0.nodes.length
      let dbMap1 := (c, newIdx) :: b0.dbMap
      have hex1 : ExactDAGExt b0.nodes nodes1 := exactDAGExt_push b0.nodes (.axiomNode c)
      have dbOk1 : ∀ c' idx', (c', idx') ∈ dbMap1 →
          ∃ nd, idx' < nodes1.length ∧ nodes1[idx']? = some nd ∧ nd.clause = c' ∧
            ((∃ iL iR v cl, nd = .resolveNode iL iR v cl) →
              ∃ m ndm, ExactDAGAncestor nodes1 m idx' ∧ nodes1[m]? = some ndm ∧
                exactNodeIsMerge nodes1 ndm) := by
        intro c' idx' hm
        rcases List.mem_cons.mp hm with heq | hm0
        · cases heq
          refine ⟨.axiomNode c, by simp [nodes1, newIdx], by simp [nodes1, newIdx], rfl, ?_⟩
          rintro ⟨_, _, _, _, h⟩; cases h
        · obtain ⟨nd, hlt, hget, hcl, hmg⟩ := b0.dbOk c' idx' hm0
          refine ⟨nd, Nat.lt_of_lt_of_le hlt hex1.1, by rw [hex1.2 idx' hlt]; exact hget,
            hcl, fun hrs => ?_⟩
          obtain ⟨m, ndm, ha, hgm, hmgm⟩ := hmg hrs
          have hm_lt : m < b0.nodes.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
          exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
            by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
      have reusedOk1 : ∀ i, (hi : i < nodes1.length) →
          (∃ iL iR v cl, nodes1[i] = .resolveNode iL iR v cl) →
          2 ≤ exactDAGOutdegree nodes1 i →
          ∃ m ndm, ExactDAGAncestor nodes1 m i ∧ nodes1[m]? = some ndm ∧
            exactNodeIsMerge nodes1 ndm := by
        intro i hi hrs hout
        by_cases hlt : i < b0.nodes.length
        · have heq : nodes1[i] = b0.nodes[i] := List.getElem_append_left hlt
          rw [heq] at hrs
          rw [exactDAGOutdegree_push_axiom] at hout
          obtain ⟨m, ndm, ha, hgm, hmgm⟩ := b0.reusedOk i hlt hrs hout
          have hm_lt : m < b0.nodes.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
          exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
            by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
        · have hi_eq : i = b0.nodes.length := by
            simp only [nodes1, List.length_append, List.length_singleton] at hi; omega
          subst hi_eq
          have heq : nodes1[b0.nodes.length] = .axiomNode c := by simp [nodes1]
          rw [heq] at hrs
          obtain ⟨_, _, _, _, h⟩ := hrs; cases h
      have hcnt1 : nodes1.countP exactDAGNodeIsResolve = 0 := by
        rw [List.countP_append, List.countP_singleton, prev.2.1]; rfl
      ⟨⟨nodes1, valid1, dbMap1, dbOk1, reusedOk1⟩, hcnt1, fun c' hc' => by
        rcases List.mem_cons.mp hc' with rfl | hcs
        · exact ⟨newIdx, List.mem_cons_self⟩
        · obtain ⟨idx, hidx⟩ := prev.2.2 c' hcs
          exact ⟨idx, List.mem_cons_of_mem _ hidx⟩⟩

private def lookupDBIdx {n : Nat} :
    ∀ (dbMap : List (Clause n × Nat)) {db : List (Clause n)},
      (∀ c ∈ db, ∃ idx, (c, idx) ∈ dbMap) →
      ∀ (c : Clause n), c ∈ db → { idx : Nat // (c, idx) ∈ dbMap }
  | [], _, hcov, c, hc => absurd (hcov c hc) (by simp)
  | (c', idx') :: rest, db, hcov, c, hc =>
      if h : c' = c then
        ⟨idx', by rw [h]; exact List.mem_cons_self⟩
      else
        let sub := lookupDBIdx rest (db := db.filter (fun x => decide (x ≠ c')))
          (fun x hx => by
            simp only [List.mem_filter, decide_eq_true_eq] at hx
            obtain ⟨idx, hmem⟩ := hcov x hx.1
            rcases List.mem_cons.mp hmem with heq | hr
            · have hxc : x = c' := congrArg Prod.fst heq
              exact absurd hxc hx.2
            · exact ⟨idx, hr⟩)
          c (List.mem_filter.mpr ⟨hc, decide_eq_true (fun heq => h heq.symm)⟩)
        ⟨sub.1, List.mem_cons_of_mem _ sub.2⟩

private noncomputable def compileStepsExec {n : Nat} (cnf : CNF n) (db : List (Clause n)) :
    ∀ (cur : Clause n) (ss : List (InputStep n)) (b : CompileRMABuild cnf),
      (∀ c ∈ db, ∃ idx, (c, idx) ∈ b.dbMap) →
      inputStepsValid db cur ss →
      ∀ (curIdx : Nat) (hcurLt : curIdx < b.nodes.length),
      b.nodes[curIdx].clause = cur →
      (curIdx ∈ b.dbMap.map Prod.snd ∨ exactDAGOutdegree b.nodes curIdx = 0) →
      PSigma fun b' : CompileRMABuild cnf =>
        PSigma fun finIdx : Nat =>
          ExactDAGExt b.nodes b'.nodes ∧
          b'.nodes.countP exactDAGNodeIsResolve ≤ b.nodes.countP exactDAGNodeIsResolve + ss.length ∧
          finIdx < b'.nodes.length ∧
          b'.nodes[finIdx]?.map ExactDAGNode.clause =
            some ((ss.getLast?.map InputStep.conclusion).getD cur) ∧
          ExactDAGAncestor b'.nodes curIdx finIdx ∧
          b'.dbMap = b.dbMap ∧
          (inputStepsHasMerge cur ss →
            ∃ m ndm, ExactDAGAncestor b'.nodes m finIdx ∧ b'.nodes[m]? = some ndm ∧
              exactNodeIsMerge b'.nodes ndm) ∧
          (finIdx ∈ b'.dbMap.map Prod.snd ∨ exactDAGOutdegree b'.nodes finIdx = 0) :=
  fun cur ss => by
    induction ss generalizing cur with
    | nil =>
        intro b _ _ curIdx hcurLt hcl htip
        refine ⟨b, curIdx, exactDAGExt_refl _, by simp, hcurLt,
          by rw [List.getElem?_eq_getElem hcurLt]; simp [hcl],
          .refl curIdx hcurLt, rfl, fun hm => absurd hm (by simp [inputStepsHasMerge]),
          htip⟩
    | cons s ss' ih =>
        intro b hcov hv curIdx hcurLt hcl htip
        obtain ⟨hs_db, _, hexact, hnt_concl, hv'⟩ := hv
        let sideIdxSub := lookupDBIdx b.dbMap hcov s.side hs_db
        let sideIdx := sideIdxSub.1
        have hside_mem := sideIdxSub.2
        have hside_spec := b.dbOk s.side sideIdx hside_mem
        classical
        let nd : ExactDAGNode n :=
          if IsExactResolve cur s.side s.pivot s.conclusion then
            .resolveNode curIdx sideIdx s.pivot s.conclusion
          else
            .resolveNode sideIdx curIdx s.pivot s.conclusion
        let b1_nodes := b.nodes ++ [nd]
        let newIdx := b.nodes.length
        have hside_lt : sideIdx < b.nodes.length := hside_spec.choose_spec.1
        have hside_get : b.nodes[sideIdx]? = some hside_spec.choose := hside_spec.choose_spec.2.1
        have hside_cl : hside_spec.choose.clause = s.side := hside_spec.choose_spec.2.2.1
        have hcur_get : b.nodes[curIdx]? = some (b.nodes[curIdx]) := List.getElem?_eq_getElem hcurLt
        have hex1 : ExactDAGExt b.nodes b1_nodes := exactDAGExt_push b.nodes nd
        have hv1 : exactDAGNodesValid cnf b1_nodes := by
          dsimp only [b1_nodes, nd]
          split_ifs with hL
          · refine exactDAGNodesValid_push_resolve b.valid hcurLt hside_lt hcur_get hside_get ?_ hnt_concl
            rw [hcl, hside_cl]; exact hL
          · have hR : IsExactResolve s.side cur s.pivot s.conclusion :=
              hexact.elim (fun h => absurd h hL) (fun h => h)
            refine exactDAGNodesValid_push_resolve b.valid hside_lt hcurLt hside_get hcur_get ?_ hnt_concl
            rw [hside_cl, hcl]; exact hR
        have hdbOk1 : ∀ c' idx', (c', idx') ∈ b.dbMap →
            ∃ nd', idx' < b1_nodes.length ∧ b1_nodes[idx']? = some nd' ∧ nd'.clause = c' ∧
              ((∃ iL iR v cl, nd' = .resolveNode iL iR v cl) →
                ∃ m ndm, ExactDAGAncestor b1_nodes m idx' ∧ b1_nodes[m]? = some ndm ∧
                  exactNodeIsMerge b1_nodes ndm) := by
          intro c' idx' hm
          obtain ⟨nd', hlt, hget, hcl', hmg⟩ := b.dbOk c' idx' hm
          refine ⟨nd', Nat.lt_of_lt_of_le hlt hex1.1, by rw [hex1.2 idx' hlt]; exact hget,
            hcl', fun hrs => ?_⟩
          obtain ⟨m, ndm, ha, hgm, hmgm⟩ := hmg hrs
          have hm_lt : m < b.nodes.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
          exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
            by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
        have hreused1 : ∀ i, (hi : i < b1_nodes.length) →
            (∃ iL iR v cl, b1_nodes[i] = .resolveNode iL iR v cl) →
            2 ≤ exactDAGOutdegree b1_nodes i →
            ∃ m ndm, ExactDAGAncestor b1_nodes m i ∧ b1_nodes[m]? = some ndm ∧
              exactNodeIsMerge b1_nodes ndm := by
          intro i hi hrs hout
          have hlen_b1 : b1_nodes.length = b.nodes.length + 1 := by simp [b1_nodes]
          by_cases hlt : i < b.nodes.length
          · have hnd_eq : b1_nodes[i] = b.nodes[i] := List.getElem_append_left hlt
            rw [hnd_eq] at hrs
            have hadd : exactDAGOutdegree b1_nodes i = exactDAGOutdegree b.nodes i +
                (if decide (i = curIdx) || decide (i = sideIdx) then 1 else 0) := by
              dsimp only [b1_nodes, nd]
              by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
                  eq_comm (a := i)]
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve, Bool.or_comm,
                  eq_comm (a := i)]
            by_cases hout2 : 2 ≤ exactDAGOutdegree b.nodes i
            · obtain ⟨m, ndm, ha, hgm, hmgm⟩ := b.reusedOk i hlt hrs hout2
              have hm_lt : m < b.nodes.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
              exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
                by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
            · have hin : (if decide (i = curIdx) || decide (i = sideIdx) then 1 else 0) = 1 := by
                by_contra hne
                have hz : (if decide (i = curIdx) || decide (i = sideIdx) then 1 else 0) = 0 := by
                  split_ifs at * <;> omega
                omega
              have hor : i = curIdx ∨ i = sideIdx := by
                by_cases h : (decide (i = curIdx) || decide (i = sideIdx)) = true
                · simpa [Bool.or_eq_true, decide_eq_true_eq] using h
                · simp only [h] at hin; cases hin
              have him_db : i ∈ b.dbMap.map Prod.snd := by
                rcases hor with rfl | rfl
                · rcases htip with hmem | hz
                  · exact hmem
                  · exfalso; omega
                · exact List.mem_map.mpr ⟨(s.side, sideIdx), hside_mem, rfl⟩
              obtain ⟨⟨c', idx'⟩, hm_db, heq_i⟩ := List.mem_map.mp him_db
              dsimp only at heq_i
              rw [heq_i] at hm_db
              obtain ⟨nd', _, hget_nd, _, hmg_nd⟩ := b.dbOk c' i hm_db
              rw [List.getElem?_eq_getElem hlt] at hget_nd; cases hget_nd
              obtain ⟨m, ndm, ha, hgm, hmgm⟩ := hmg_nd hrs
              have hm_lt : m < b.nodes.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
              exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
                by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
          · have hi_eq : i = b.nodes.length := by omega
            subst hi_eq
            have hz : exactDAGOutdegree b1_nodes b.nodes.length = 0 := by
              dsimp only [b1_nodes, nd]
              by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
                  exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
                  Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self]
                rfl
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
                  exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
                  Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self]
                rfl
            omega
        let b1 : CompileRMABuild cnf := ⟨b1_nodes, hv1, b.dbMap, hdbOk1, hreused1⟩
        have hlen1 : b1.nodes.length = b.nodes.length + 1 := by simp [b1, b1_nodes]
        have hnew_lt : newIdx < b1.nodes.length := by simp [b1, b1_nodes, newIdx]
        have hnew_cl : b1.nodes[newIdx].clause = s.conclusion := by
          dsimp only [b1, b1_nodes, nd, newIdx]
          by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion <;>
            simp [hL, ExactDAGNode.clause]
        have hz_new : exactDAGOutdegree b1.nodes newIdx = 0 := by
          dsimp only [b1, b1_nodes, newIdx, nd]
          by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
          · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
              exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
              Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self]
            rfl
          · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
              exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
              Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self]
            rfl
        have hcnt1 : b1.nodes.countP exactDAGNodeIsResolve =
            b.nodes.countP exactDAGNodeIsResolve + 1 := by
          dsimp only [b1, b1_nodes, nd]
          split_ifs <;> rw [List.countP_append, List.countP_singleton] <;> rfl
        have hanc_cur_new : ExactDAGAncestor b1.nodes curIdx newIdx := by
          by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
          · have hget : b1.nodes[newIdx]? = some (.resolveNode curIdx sideIdx s.pivot s.conclusion) := by
              simp [b1, b1_nodes, newIdx, nd, hL]
            exact .stepL hnew_lt hget (.refl curIdx (Nat.lt_of_lt_of_le hcurLt (by simp [b1, b1_nodes])))
          · have hget : b1.nodes[newIdx]? = some (.resolveNode sideIdx curIdx s.pivot s.conclusion) := by
              simp [b1, b1_nodes, newIdx, nd, hL]
            exact .stepR hnew_lt hget (.refl curIdx (Nat.lt_of_lt_of_le hcurLt (by simp [b1, b1_nodes])))
        have hnew_merge_here : IsMergePremises cur s.side s.pivot →
            exactNodeIsMerge b1.nodes nd := by
          intro hmg
          dsimp only [b1, b1_nodes, nd]
          split_ifs
          · refine ⟨b.nodes[curIdx], hside_spec.choose, ?_, ?_, ?_⟩
            · rw [List.getElem?_append_left hcurLt]; exact hcur_get
            · rw [List.getElem?_append_left hside_lt]; exact hside_get
            · rw [hcl, hside_cl]; exact hmg
          · refine ⟨hside_spec.choose, b.nodes[curIdx], ?_, ?_, ?_⟩
            · rw [List.getElem?_append_left hside_lt]; exact hside_get
            · rw [List.getElem?_append_left hcurLt]; exact hcur_get
            · rw [hside_cl, hcl]; exact isMergePremises_symm hmg
        have ih_res := ih s.conclusion b1 (fun c hc => hcov c hc) hv' newIdx hnew_lt hnew_cl
          (Or.inr hz_new)
        obtain ⟨b', finIdx, hex1', hcnt_le, hfinLt, hfinCl, hanc_new_fin, hdb_eq,
          hmg_tail, hfin_tip⟩ := ih_res
        have hex_all := exactDAGExt_trans hex1 hex1'
        refine ⟨b', finIdx, hex_all, by rw [List.length_cons]; omega, hfinLt, ?_,
          exactDAGAncestor_trans (exactDAGAncestor_of_ext hex1' hanc_cur_new) hanc_new_fin,
          hdb_eq, ?_, hfin_tip⟩
        · cases ss' with
          | nil => simpa using hfinCl
          | cons s' ss'' =>
              have hne_t : s' :: ss'' ≠ [] := List.cons_ne_nil _ _
              have hlast1 : (s :: s' :: ss'').getLast? = some ((s' :: ss'').getLast hne_t) := by
                rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne_t]
              have hlast2 : (s' :: ss'').getLast? = some ((s' :: ss'').getLast hne_t) :=
                List.getLast?_eq_some_getLast hne_t
              have heq_l : ((s :: s' :: ss'').getLast?.map InputStep.conclusion).getD cur =
                  ((s' :: ss'').getLast?.map InputStep.conclusion).getD s.conclusion := by
                rw [hlast1, hlast2]; rfl
              rw [heq_l]; exact hfinCl
        · intro hmg_cur
          rcases hmg_cur with hstep_mg | htail_mg
          · refine ⟨newIdx, nd, hanc_new_fin, ?_, ?_⟩
            · rw [hex1'.2 newIdx hnew_lt]; simp [b1, b1_nodes, newIdx]
            · exact exactNodeIsMerge_of_ext hex1' (hnew_merge_here hstep_mg)
          · exact hmg_tail htail_mg

private theorem exactDAGAncestor_take {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) (k : Nat) :
    ∀ {a j : Nat}, j < k → ExactDAGAncestor nodes a j → ExactDAGAncestor (nodes.take k) a j := by
  intro a j hjk ha
  revert hjk
  induction ha with
  | refl hj =>
      intro hjk
      exact .refl a (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hjk, hj⟩)
  | @stepL iL iR j' v c hj hnd _ ih =>
      intro hjk
      have hs := hv j' hj
      have hnd' : nodes[j'] = .resolveNode iL iR v c :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hnd])
      rw [hnd'] at hs
      exact .stepL (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hjk, hj⟩)
        (by rw [List.getElem?_take_of_lt hjk]; exact hnd) (ih (Nat.lt_trans hs.1 hjk))
  | @stepR iL iR j' v c hj hnd _ ih =>
      intro hjk
      have hs := hv j' hj
      have hnd' : nodes[j'] = .resolveNode iL iR v c :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hnd])
      rw [hnd'] at hs
      exact .stepR (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hjk, hj⟩)
        (by rw [List.getElem?_take_of_lt hjk]; exact hnd) (ih (Nat.lt_trans hs.2.1 hjk))

private theorem exactNodeIsMerge_take {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) {k m : Nat} (hmk : m < k) (hm : m < nodes.length)
    (hmg : exactNodeIsMerge nodes nodes[m]) :
    exactNodeIsMerge (nodes.take k) nodes[m] := by
  have hs := hv m hm
  cases hnd : nodes[m] with
  | axiomNode _ => rw [hnd] at hmg; cases hmg
  | resolveNode iL iR v c =>
      rw [hnd] at hs hmg
      obtain ⟨nL, nR, hnL, hnR, hmp⟩ := hmg
      exact ⟨nL, nR, by rw [List.getElem?_take_of_lt (Nat.lt_trans hs.1 hmk)]; exact hnL,
        by rw [List.getElem?_take_of_lt (Nat.lt_trans hs.2.1 hmk)]; exact hnR, hmp⟩

private theorem inputStepsValid_filter_nonTaut {n : Nat} {db : List (Clause n)} :
    ∀ {cur : Clause n} {ss : List (InputStep n)},
      inputStepsValid db cur ss → inputStepsValid (db.filter isNonTautBool) cur ss
  | _, [], _ => trivial
  | _, _ :: _, ⟨hs, hnt, hex, hntc, hrest⟩ =>
      ⟨List.mem_filter.mpr ⟨hs, isNonTautBool_iff.mpr hnt⟩, hnt, hex, hntc,
        inputStepsValid_filter_nonTaut hrest⟩

private noncomputable def compileBlocksExec {n : Nat} (cnf : CNF n) :
    ∀ (db : List (Clause n)) (bs : List (InputDeriv n)) (hne : bs ≠ []) (b : CompileRMABuild cnf),
      (∀ c ∈ db, IsNonTaut c → ∃ idx, (c, idx) ∈ b.dbMap) →
      inputStructBlocksValid RMAAdmissible db bs →
      (bs.getLast hne).final = [] →
      { π : ExactGeneralRMADAG cnf //
        π.nodes.countP exactDAGNodeIsResolve ≤
          b.nodes.countP exactDAGNodeIsResolve + (bs.map InputDeriv.len).sum }
  | _, [], hne, _, _, _, _ => absurd rfl hne
  | db, [ι], _, b, hcov, hv, hnil => by
      dsimp only [inputStructBlocksValid] at hv
      have htop_f : ι.top ∈ db.filter isNonTautBool :=
        List.mem_filter.mpr ⟨hv.1, isNonTautBool_iff.mpr hv.2.1⟩
      have hcov_f : ∀ c ∈ db.filter isNonTautBool, ∃ idx, (c, idx) ∈ b.dbMap := by
        intro c hc
        rw [List.mem_filter] at hc
        exact hcov c hc.1 (isNonTautBool_iff.mp hc.2)
      let topSub := lookupDBIdx b.dbMap hcov_f ι.top htop_f
      let topIdx := topSub.1
      have htop_mem := topSub.2
      have htop_spec := b.dbOk ι.top topIdx htop_mem
      have htop_cl : b.nodes[topIdx].clause = ι.top := by
        obtain ⟨nd, hlt, hget, hcl, _⟩ := htop_spec
        rw [List.getElem?_eq_getElem hlt] at hget
        cases hget; exact hcl
      have hst_f : inputStepsValid (db.filter isNonTautBool) ι.top ι.steps :=
        inputStepsValid_filter_nonTaut hv.2.2
      have htip : topIdx ∈ b.dbMap.map Prod.snd ∨ exactDAGOutdegree b.nodes topIdx = 0 :=
        Or.inl (List.mem_map.mpr ⟨(ι.top, topIdx), htop_mem, rfl⟩)
      obtain ⟨b', finIdx, _, hcnt_le, hfinLt, hfinCl, _, _, _⟩ :=
        compileStepsExec cnf (db.filter isNonTautBool) ι.top ι.steps b hcov_f hst_f
          topIdx htop_spec.choose_spec.1 htop_cl htip
      let nodesFin := b'.nodes.take (finIdx + 1)
      have hlen_fin : nodesFin.length = finIdx + 1 := by
        dsimp only [nodesFin]; rw [List.length_take]; omega
      have hne_fin : nodesFin ≠ [] := fun h => by
        have := congrArg List.length h; rw [hlen_fin] at this; cases this
      have hlast_fin : (nodesFin.getLast hne_fin).clause = [] := by
        rw [List.getLast_eq_getElem]
        have hlt_eq : nodesFin.length - 1 = finIdx := by omega
        have hget1 : nodesFin[nodesFin.length - 1] = b'.nodes[finIdx] := by
          have hopt : some (nodesFin[nodesFin.length - 1]) = some (b'.nodes[finIdx]) := by
            rw [← List.getElem?_eq_getElem, hlt_eq]
            dsimp only [nodesFin]
            rw [List.getElem?_take_of_lt (Nat.lt_succ_self finIdx), List.getElem?_eq_getElem hfinLt]
          exact Option.some.inj hopt
        have hnil' : ι.final = [] := by simpa using hnil
        have hcl_eq : b'.nodes[finIdx].clause = ι.final := by
          have h1 := hfinCl
          have hfin_def : (ι.steps.getLast?.map InputStep.conclusion).getD ι.top = ι.final := by
            dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
          rw [List.getElem?_eq_getElem hfinLt, Option.map_some, hfin_def] at h1
          exact Option.some.inj h1
        rw [hget1, hcl_eq, hnil']
      have hreused_fin : ∀ i, (hi : i < nodesFin.length) →
          (∃ iL iR v cl, nodesFin[i] = .resolveNode iL iR v cl) →
          2 ≤ exactDAGOutdegree nodesFin i →
          ∃ m, ExactDAGAncestor nodesFin m i ∧
            ∃ ndm, nodesFin[m]? = some ndm ∧ exactNodeIsMerge nodesFin ndm := by
        intro i hi hrs hout
        have hi_lt : i < finIdx + 1 := by omega
        have hi_b' : i < b'.nodes.length := Nat.lt_of_lt_of_le hi_lt hfinLt
        have hout' : 2 ≤ exactDAGOutdegree b'.nodes i :=
          Nat.le_trans hout (exactDAGOutdegree_take_le b'.nodes (finIdx + 1) i)
        have hnd_eq : nodesFin[i] = b'.nodes[i] := by
          dsimp only [nodesFin]; exact List.getElem_take
        rw [hnd_eq] at hrs
        obtain ⟨m, ndm, ha, hgetm, hmgm⟩ := b'.reusedOk i hi_b' hrs hout'
        have hm_le : m ≤ i := (exactDAGAncestor_le (fun j hj => by
          have hs := b'.valid j hj
          cases hnj : b'.nodes[j] with
          | axiomNode _ => trivial
          | resolveNode iL iR _ _ => rw [hnj] at hs; exact ⟨hs.1, hs.2.1⟩) ha).1
        have hm_lt_fin : m < finIdx + 1 := Nat.lt_of_le_of_lt hm_le hi_lt
        have hm_lt_b' : m < b'.nodes.length := Nat.lt_of_lt_of_le hm_lt_fin hfinLt
        have hndm_eq : b'.nodes[m] = ndm := by
          have hgm := hgetm; rw [List.getElem?_eq_getElem hm_lt_b'] at hgm; exact Option.some.inj hgm
        refine ⟨m, exactDAGAncestor_take b'.valid (finIdx + 1) hi_lt ha, ndm,
          by dsimp only [nodesFin]; rw [List.getElem?_take_of_lt hm_lt_fin]; exact hgetm, ?_⟩
        rw [← hndm_eq]
        exact exactNodeIsMerge_take b'.valid hm_lt_fin hm_lt_b' (by rw [hndm_eq]; exact hmgm)
      refine ⟨⟨nodesFin, exactDAGNodesValid_take b'.valid (finIdx + 1), hne_fin, hlast_fin,
        hreused_fin⟩, ?_⟩
      have htake_cnt := dagCountP_mono_list (exactDAGNodeIsResolve (n := n)) b'.nodes (finIdx + 1)
      have hlen_map : ([ι].map InputDeriv.len).sum = ι.steps.length := by simp [InputDeriv.len]
      rw [hlen_map]
      exact Nat.le_trans htake_cnt hcnt_le
  | db, ι :: ι' :: rest, hne, b, hcov, hv, hnil => by
      dsimp only [inputStructBlocksValid] at hv
      obtain ⟨hval, hadm, hv_rest⟩ := hv
      have htop_f : ι.top ∈ db.filter isNonTautBool :=
        List.mem_filter.mpr ⟨hval.1, isNonTautBool_iff.mpr hval.2.1⟩
      have hcov_f : ∀ c ∈ db.filter isNonTautBool, ∃ idx, (c, idx) ∈ b.dbMap := by
        intro c hc
        rw [List.mem_filter] at hc
        exact hcov c hc.1 (isNonTautBool_iff.mp hc.2)
      let topSub := lookupDBIdx b.dbMap hcov_f ι.top htop_f
      let topIdx := topSub.1
      have htop_mem := topSub.2
      have htop_spec := b.dbOk ι.top topIdx htop_mem
      have htop_cl : b.nodes[topIdx].clause = ι.top := by
        obtain ⟨nd, hlt, hget, hcl, _⟩ := htop_spec
        rw [List.getElem?_eq_getElem hlt] at hget
        cases hget; exact hcl
      have hst_f : inputStepsValid (db.filter isNonTautBool) ι.top ι.steps :=
        inputStepsValid_filter_nonTaut hval.2.2
      have htip : topIdx ∈ b.dbMap.map Prod.snd ∨ exactDAGOutdegree b.nodes topIdx = 0 :=
        Or.inl (List.mem_map.mpr ⟨(ι.top, topIdx), htop_mem, rfl⟩)
      obtain ⟨b1, finIdx, _, hcnt1, hfinLt, hfinCl, _, hdb1_eq, hmg1, _⟩ :=
        compileStepsExec cnf (db.filter isNonTautBool) ι.top ι.steps b hcov_f hst_f
          topIdx htop_spec.choose_spec.1 htop_cl htip
      have hfin_cl : b1.nodes[finIdx].clause = ι.final := by
        have h1 := hfinCl
        have hfin_def : (ι.steps.getLast?.map InputStep.conclusion).getD ι.top = ι.final := by
          dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
        rw [List.getElem?_eq_getElem hfinLt, Option.map_some, hfin_def] at h1
        exact Option.some.inj h1
      let b2 : CompileRMABuild cnf := {
        nodes := b1.nodes
        valid := b1.valid
        dbMap := (ι.final, finIdx) :: b1.dbMap
        dbOk := fun c' idx' hm => by
          rcases List.mem_cons.mp hm with heq | hm1
          · cases heq
            refine ⟨b1.nodes[finIdx], hfinLt, List.getElem?_eq_getElem hfinLt, hfin_cl, fun _ => ?_⟩
            exact hmg1 hadm
          · exact b1.dbOk c' idx' hm1
        reusedOk := b1.reusedOk }
      have hcov2 : ∀ c ∈ db ++ [ι.final], IsNonTaut c → ∃ idx, (c, idx) ∈ b2.dbMap := by
        intro c hc hnt
        rcases List.mem_append.mp hc with hdb | hfin_mem
        · obtain ⟨idx, hidx⟩ := hcov c hdb hnt
          have h1 : (c, idx) ∈ b1.dbMap := by rw [hdb1_eq]; exact hidx
          exact ⟨idx, List.mem_cons_of_mem _ h1⟩
        · obtain rfl := List.mem_singleton.mp hfin_mem
          exact ⟨finIdx, List.mem_cons_self⟩
      have hnil_rest : ((ι' :: rest).getLast (List.cons_ne_nil _ _)).final = [] := by
        simpa [List.getLast_cons] using hnil
      obtain ⟨π, hπ⟩ := compileBlocksExec cnf (db ++ [ι.final]) (ι' :: rest)
        (List.cons_ne_nil _ _) b2 hcov2 hv_rest hnil_rest
      refine ⟨π, ?_⟩
      have hsum : ((ι :: ι' :: rest).map InputDeriv.len).sum =
          ι.steps.length + ((ι' :: rest).map InputDeriv.len).sum := by
        simp [InputDeriv.len]
      rw [hsum, ← Nat.add_assoc]
      exact Nat.le_trans hπ (Nat.add_le_add_right hcnt1 _)

/-- Any `RMARefutation cnf` compiles to an `ExactGeneralRMADAG cnf` with `resolveCount ≤ π.deriv.size`. -/
theorem rmaRefutation_to_exactGeneralRMADAG {n : Nat} {cnf : CNF n} (π : RMARefutation cnf) :
    ∃ π' : ExactGeneralRMADAG cnf, exactDAGResolveCount π' ≤ π.deriv.size := by
  let init := compileInitAxioms cnf (cnf.filter isNonTautBool) (fun c hc => by
    rw [List.mem_filter] at hc
    exact ⟨hc.1, isNonTautBool_iff.mp hc.2⟩)
  have hcov : ∀ c ∈ cnf, IsNonTaut c → ∃ idx, (c, idx) ∈ init.1.dbMap := by
    intro c hc hnt
    exact init.2.2 c (List.mem_filter.mpr ⟨hc, isNonTautBool_iff.mpr hnt⟩)
  obtain ⟨π', hcnt⟩ := compileBlocksExec cnf cnf π.deriv.blocks π.nonempty init.1 hcov
    π.valid π.refuted
  refine ⟨π', ?_⟩
  dsimp only [exactDAGResolveCount, InputStructDeriv.size]
  rw [init.2.1, Nat.zero_add] at hcnt
  exact hcnt

/-- Result of substituting literal `lt` under partial variable map `ρ : Fin n → Fin n' ⊕ Bool`. -/
def substLit {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool) (lt : Lit n) :
    Sum (Lit n') Bool :=
  match ρ lt.var with
  | .inl v' => .inl ⟨v', lt.sign⟩
  | .inr b => .inr (b == lt.sign)

/-- Literal substitution commutes with literal negation. -/
theorem substLit_neg {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool) (lt : Lit n) :
    substLit ρ (litNeg lt) =
      match substLit ρ lt with
      | .inl lt' => .inl (litNeg lt')
      | .inr b => .inr (!b) := by
  rcases lt with ⟨v, s⟩
  dsimp only [substLit, litNeg]
  cases h : ρ v with
  | inl v' => rfl
  | inr b => cases b <;> cases s <;> rfl

/-- Syntactic clause restriction under `ρ`: `none` if satisfied or tautological, else `some c'`. -/
def clauseRestrictBool {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool) (c : Clause n) :
    Option (Clause n') :=
  let evals := c.map (substLit ρ)
  if evals.any (fun r => match r with | .inr true => true | _ => false) then
    none
  else
    let lits := dedupLits (evals.filterMap fun r => match r with | .inl lt => some lt | _ => none)
    if isNonTautBool lits then some lits else none

/-- Restricting the empty clause yields the empty clause. -/
theorem clauseRestrict_nil {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool) :
    clauseRestrictBool ρ [] = some [] := by
  rfl

/-- Output clauses of `clauseRestrictBool` are non-tautological. -/
theorem clauseRestrict_isNonTaut {n n' : Nat} {ρ : Fin n → Sum (Fin n') Bool}
    {c : Clause n} {c' : Clause n'} (h : clauseRestrictBool ρ c = some c') :
    IsNonTaut c' := by
  dsimp only [clauseRestrictBool] at h
  split_ifs at h with hsat hnt
  cases h
  exact isNonTautBool_iff.mp hnt

/-- Membership characterization for `clauseRestrictBool ρ c = some c'`. -/
theorem mem_clauseRestrict_iff {n n' : Nat} {ρ : Fin n → Sum (Fin n') Bool}
    {c : Clause n} {c' : Clause n'} (h : clauseRestrictBool ρ c = some c') (lt' : Lit n') :
    lt' ∈ c' ↔ ∃ lt ∈ c, substLit ρ lt = .inl lt' := by
  dsimp only [clauseRestrictBool] at h
  split_ifs at h with hsat hnt
  cases h
  rw [mem_dedupLits, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hrs⟩
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hr
    cases hs : substLit ρ lt with
    | inr _ => rw [hs] at hrs; cases hrs
    | inl y => rw [hs] at hrs; cases hrs; exact ⟨lt, hlt, hs⟩
  · rintro ⟨lt, hlt, heq⟩
    exact ⟨.inl lt', List.mem_map.mpr ⟨lt, hlt, heq⟩, rfl⟩

/-- Characterization of `clauseRestrictBool ρ c = none` (satisfied or tautological). -/
theorem clauseRestrict_none_iff {n n' : Nat} {ρ : Fin n → Sum (Fin n') Bool} {c : Clause n} :
    clauseRestrictBool ρ c = none ↔
      (∃ lt ∈ c, substLit ρ lt = .inr true) ∨
      (∃ lt₁ ∈ c, ∃ lt₂ ∈ c, ∃ lt',
        substLit ρ lt₁ = .inl lt' ∧ substLit ρ lt₂ = .inl (litNeg lt')) := by
  dsimp only [clauseRestrictBool]
  split_ifs with hsat hnt
  · simp only [true_iff]
    left
    rw [List.any_eq_true] at hsat
    obtain ⟨r, hr, hrs⟩ := hsat
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hr
    cases h : substLit ρ lt with
    | inl _ => rw [h] at hrs; cases hrs
    | inr b => cases b <;> [rw [h] at hrs; exact ⟨lt, hlt, h⟩]; cases hrs
  · simp only [false_iff, not_or]
    have hns : ∀ lt ∈ c, substLit ρ lt ≠ .inr true := by
      intro lt hlt heq
      have ha : (c.map (substLit ρ)).any
          (fun r => match r with | .inr true => true | _ => false) = true :=
        List.any_eq_true.mpr ⟨.inr true, List.mem_map.mpr ⟨lt, hlt, heq⟩, rfl⟩
      exact absurd ha hsat
    have hnt' := isNonTautBool_iff.mp hnt
    refine ⟨fun ⟨lt, hlt, heq⟩ => hns lt hlt heq, fun ⟨lt₁, h1, lt₂, h2, lt', h1e, h2e⟩ => ?_⟩
    refine hnt' ⟨lt', mem_dedupLits.mpr ?_, mem_dedupLits.mpr ?_⟩
    · exact List.mem_filterMap.mpr ⟨.inl lt', List.mem_map.mpr ⟨lt₁, h1, h1e⟩, rfl⟩
    · exact List.mem_filterMap.mpr ⟨.inl (litNeg lt'), List.mem_map.mpr ⟨lt₂, h2, h2e⟩, rfl⟩
  · simp only [true_iff]
    right
    have hntf : ¬ IsNonTaut (dedupLits ((c.map (substLit ρ)).filterMap fun r =>
        match r with | .inl lt => some lt | _ => none)) :=
      fun h => hnt (isNonTautBool_iff.mpr h)
    unfold IsNonTaut at hntf
    have hex : ∃ lt', lt' ∈ dedupLits ((c.map (substLit ρ)).filterMap fun r =>
        match r with | .inl lt => some lt | _ => none) ∧
        litNeg lt' ∈ dedupLits ((c.map (substLit ρ)).filterMap fun r =>
        match r with | .inl lt => some lt | _ => none) := by
      by_contra hno; exact hntf hno
    obtain ⟨lt', hm1, hm2⟩ := hex
    rw [mem_dedupLits, List.mem_filterMap] at hm1 hm2
    obtain ⟨r₁, hr1, hrs1⟩ := hm1
    obtain ⟨r₂, hr2, hrs2⟩ := hm2
    obtain ⟨lt₁, h1, rfl⟩ := List.mem_map.mp hr1
    obtain ⟨lt₂, h2, rfl⟩ := List.mem_map.mp hr2
    cases hs1 : substLit ρ lt₁ <;> rw [hs1] at hrs1 <;> cases hrs1
    cases hs2 : substLit ρ lt₂ <;> rw [hs2] at hrs2 <;> cases hrs2
    exact ⟨lt₁, h1, lt₂, h2, lt', hs1, hs2⟩

private theorem litNeg_ne_self {n : Nat} (lt : Lit n) : litNeg lt ≠ lt := fun h => by
  have hs := congrArg Lit.sign h
  dsimp only [litNeg] at hs
  cases hsg : lt.sign <;> simp [hsg] at hs

private theorem clauseRestrict_resolve_none_aux {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool)
    {c₁ c₂ c : Clause n} {pivL : Lit n}
    (hc1_mem : ∀ lt ∈ c₁, lt ≠ pivL → lt ∈ c)
    (hc2_mem : ∀ lt ∈ c₂, lt ≠ litNeg pivL → lt ∈ c)
    {c' : Clause n'} (hc : clauseRestrictBool ρ c = some c')
    (h1_none : clauseRestrictBool ρ c₁ = none) :
    ∃ c₂', clauseRestrictBool ρ c₂ = some c₂' ∧ ClauseSubset c₂' c' := by
  have hc_no : clauseRestrictBool ρ c ≠ none := by rw [hc]; simp
  have hnc := (not_congr clauseRestrict_none_iff).mp hc_no
  rw [not_or] at hnc
  have hc_nsat : ∀ lt ∈ c, substLit ρ lt ≠ .inr true := by
    intro lt hlt heq; exact hnc.1 ⟨lt, hlt, heq⟩
  have hc_nt : ¬ ∃ lt₁ ∈ c, ∃ lt₂ ∈ c, ∃ lt',
      substLit ρ lt₁ = .inl lt' ∧ substLit ρ lt₂ = .inl (litNeg lt') := hnc.2
  rcases clauseRestrict_none_iff.mp h1_none with ⟨lt, hlt, hsat⟩ | ⟨lt₁, h1, lt₂, h2, lt', hs1, hs2⟩
  · have hlt_eq : lt = pivL := by
      by_contra hne; exact hc_nsat lt (hc1_mem lt hlt hne) hsat
    rw [hlt_eq] at hsat
    have hp_neg_f : substLit ρ (litNeg pivL) = .inr false := by
      rw [substLit_neg, hsat]; rfl
    have h2_not_none : clauseRestrictBool ρ c₂ ≠ none := by
      intro h2n
      rcases clauseRestrict_none_iff.mp h2n with ⟨m, hm, hms⟩ | ⟨m₁, hm1, m₂, hm2, m', hm1s, hm2s⟩
      · have hm_ne : m ≠ litNeg pivL := fun heq => by rw [heq, hp_neg_f] at hms; cases hms
        exact hc_nsat m (hc2_mem m hm hm_ne) hms
      · have hm1_ne : m₁ ≠ litNeg pivL := fun heq => by rw [heq, hp_neg_f] at hm1s; cases hm1s
        have hm2_ne : m₂ ≠ litNeg pivL := fun heq => by rw [heq, hp_neg_f] at hm2s; cases hm2s
        exact hc_nt ⟨m₁, hc2_mem m₁ hm1 hm1_ne, m₂, hc2_mem m₂ hm2 hm2_ne, m', hm1s, hm2s⟩
    cases h2r : clauseRestrictBool ρ c₂ with
    | none => exact absurd h2r h2_not_none
    | some c₂' =>
        refine ⟨c₂', rfl, fun out hlt' => ?_⟩
        obtain ⟨m, hm, hms⟩ := (mem_clauseRestrict_iff h2r out).mp hlt'
        have hm_ne : m ≠ litNeg pivL := fun heq => by rw [heq, hp_neg_f] at hms; cases hms
        exact (mem_clauseRestrict_iff hc out).mpr ⟨m, hc2_mem m hm hm_ne, hms⟩
  · have hor : lt₁ = pivL ∨ lt₂ = pivL := by
      by_contra hneither
      rw [not_or] at hneither
      exact hc_nt ⟨lt₁, hc1_mem lt₁ h1 hneither.1, lt₂, hc1_mem lt₂ h2 hneither.2, lt', hs1, hs2⟩
    have hex_wit : ∃ lb ∈ c, substLit ρ lb = substLit ρ (litNeg pivL) := by
      rcases hor with heq1 | heq2
      · have h2_ne : lt₂ ≠ pivL := fun heq => by
          rw [heq, ← heq1, hs1] at hs2
          exact litNeg_ne_self lt' (Sum.inl.inj hs2).symm
        refine ⟨lt₂, hc1_mem lt₂ h2 h2_ne, ?_⟩
        rw [substLit_neg, ← heq1, hs1]; exact hs2
      · have h1_ne : lt₁ ≠ pivL := fun heq => by
          rw [heq, ← heq2, hs2] at hs1
          exact litNeg_ne_self lt' (Sum.inl.inj hs1)
        refine ⟨lt₁, hc1_mem lt₁ h1 h1_ne, ?_⟩
        rw [substLit_neg, ← heq2, hs2, hs1]; simp [litNeg]
    obtain ⟨lb, hlb_c, hlb_eq⟩ := hex_wit
    have hpiv_in : ∃ lt'', substLit ρ (litNeg pivL) = .inl lt'' := by
      rcases hor with heq1 | heq2
      · exact ⟨litNeg lt', by rw [substLit_neg, ← heq1, hs1]⟩
      · exact ⟨lt', by rw [substLit_neg, ← heq2, hs2]; simp [litNeg]⟩
    obtain ⟨piv', hpiv'⟩ := hpiv_in
    have h2_not_none : clauseRestrictBool ρ c₂ ≠ none := by
      intro h2n
      rcases clauseRestrict_none_iff.mp h2n with ⟨m, hm, hms⟩ | ⟨m₁, hm1, m₂, hm2, m', hm1s, hm2s⟩
      · have hm_ne : m ≠ litNeg pivL := fun heq => by rw [heq, hpiv'] at hms; cases hms
        exact hc_nsat m (hc2_mem m hm hm_ne) hms
      · by_cases hm1e : m₁ = litNeg pivL
        · have hm2_ne : m₂ ≠ litNeg pivL := fun heq => by
            rw [heq] at hm2s; rw [hm1e] at hm1s
            exact litNeg_ne_self m' (Sum.inl.inj (hm1s.symm.trans hm2s)).symm
          exact hc_nt ⟨lb, hlb_c, m₂, hc2_mem m₂ hm2 hm2_ne, m',
            by rw [hlb_eq, ← hm1e]; exact hm1s, hm2s⟩
        · by_cases hm2e : m₂ = litNeg pivL
          · exact hc_nt ⟨m₁, hc2_mem m₁ hm1 hm1e, lb, hlb_c, m',
              hm1s, by rw [hlb_eq, ← hm2e]; exact hm2s⟩
          · exact hc_nt ⟨m₁, hc2_mem m₁ hm1 hm1e, m₂, hc2_mem m₂ hm2 hm2e, m', hm1s, hm2s⟩
    cases h2r : clauseRestrictBool ρ c₂ with
    | none => exact absurd h2r h2_not_none
    | some c₂' =>
        refine ⟨c₂', rfl, fun out hlt' => ?_⟩
        obtain ⟨m, hm, hms⟩ := (mem_clauseRestrict_iff h2r out).mp hlt'
        by_cases hme : m = litNeg pivL
        · exact (mem_clauseRestrict_iff hc out).mpr ⟨lb, hlb_c, by rw [hlb_eq, ← hme]; exact hms⟩
        · exact (mem_clauseRestrict_iff hc out).mpr ⟨m, hc2_mem m hm hme, hms⟩

/-- General exact resolution restriction lemma for arbitrary partial variable maps `ρ`. -/
theorem clauseRestrict_resolve {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool)
    {c₁ c₂ c : Clause n} {p : Fin n}
    (hres : IsExactResolve c₁ c₂ p c) (_hnt1 : IsNonTaut c₁) (_hnt2 : IsNonTaut c₂)
    {c' : Clause n'} (hc : clauseRestrictBool ρ c = some c') :
    (clauseRestrictBool ρ c₁ = none →
      ∃ c₂', clauseRestrictBool ρ c₂ = some c₂' ∧ ClauseSubset c₂' c') ∧
    (clauseRestrictBool ρ c₂ = none →
      ∃ c₁', clauseRestrictBool ρ c₁ = some c₁' ∧ ClauseSubset c₁' c') ∧
    (∀ c₁' c₂', clauseRestrictBool ρ c₁ = some c₁' → clauseRestrictBool ρ c₂ = some c₂' →
      ∃ p' : Fin n', ρ p = .inl p' ∧ ⟨p', true⟩ ∈ c₁' ∧ ⟨p', false⟩ ∈ c₂' ∧
        ClauseSubset (exactResolve c₁' c₂' p') c') := by
  refine ⟨?_, ?_, ?_⟩
  · exact clauseRestrict_resolve_none_aux ρ (pivL := ⟨p, true⟩)
      (fun lt h1 hne => (hres.2.2 lt).mpr (Or.inl ⟨h1, hne⟩))
      (fun lt h2 hne => (hres.2.2 lt).mpr (Or.inr ⟨h2, hne⟩)) hc
  · exact clauseRestrict_resolve_none_aux ρ (pivL := ⟨p, false⟩)
      (fun lt h2 hne => (hres.2.2 lt).mpr (Or.inr ⟨h2, hne⟩))
      (fun lt h1 hne => (hres.2.2 lt).mpr (Or.inl ⟨h1, hne⟩)) hc
  · intro c₁' c₂' h1 h2
    cases hp : ρ p with
    | inr b =>
        exfalso
        cases b
        · have h2sat : substLit ρ ⟨p, false⟩ = .inr true := by simp [substLit, hp]
          have h2n : clauseRestrictBool ρ c₂ = none :=
            clauseRestrict_none_iff.mpr (Or.inl ⟨⟨p, false⟩, hres.2.1, h2sat⟩)
          rw [h2n] at h2; cases h2
        · have h1sat : substLit ρ ⟨p, true⟩ = .inr true := by simp [substLit, hp]
          have h1n : clauseRestrictBool ρ c₁ = none :=
            clauseRestrict_none_iff.mpr (Or.inl ⟨⟨p, true⟩, hres.1, h1sat⟩)
          rw [h1n] at h1; cases h1
    | inl p' =>
        refine ⟨p', rfl,
          (mem_clauseRestrict_iff h1 ⟨p', true⟩).mpr ⟨⟨p, true⟩, hres.1, by simp [substLit, hp]⟩,
          (mem_clauseRestrict_iff h2 ⟨p', false⟩).mpr ⟨⟨p, false⟩, hres.2.1, by simp [substLit, hp]⟩,
          fun out hout => ?_⟩
        rw [mem_exactResolve] at hout
        rcases hout with ⟨ho1, hne1⟩ | ⟨ho2, hne2⟩
        · obtain ⟨m, hm1, hms⟩ := (mem_clauseRestrict_iff h1 out).mp ho1
          have hm_ne : m ≠ ⟨p, true⟩ := fun heq => by
            rw [heq] at hms; simp [substLit, hp] at hms; exact hne1 hms.symm
          exact (mem_clauseRestrict_iff hc out).mpr ⟨m, (hres.2.2 m).mpr (Or.inl ⟨hm1, hm_ne⟩), hms⟩
        · obtain ⟨m, hm2, hms⟩ := (mem_clauseRestrict_iff h2 out).mp ho2
          have hm_ne : m ≠ ⟨p, false⟩ := fun heq => by
            rw [heq] at hms; simp [substLit, hp] at hms; exact hne2 hms.symm
          exact (mem_clauseRestrict_iff hc out).mpr ⟨m, (hres.2.2 m).mpr (Or.inr ⟨hm2, hm_ne⟩), hms⟩

private theorem clauseSubset_isNonTaut {n : Nat} {c₁ c₂ : Clause n}
    (hsub : ClauseSubset c₁ c₂) (hnt : IsNonTaut c₂) : IsNonTaut c₁ :=
  fun ⟨lt, h1, h2⟩ => hnt ⟨lt, hsub lt h1, hsub (litNeg lt) h2⟩

/-- A premise killed to `⊤` forces the resolvent to be killed when the pivot maps injectively. -/
theorem subst_survive_no_cancel_when_piv_inj {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool)
    {c₁ c : Clause n} {p : Fin n} (pivS : Bool)
    (hc_mem : ∀ lt ∈ c₁, lt ≠ ⟨p, pivS⟩ → lt ∈ c)
    (hpiv_in : ⟨p, pivS⟩ ∈ c₁) (hnt1 : IsNonTaut c₁)
    {p' : Fin n'} (hp_inl : ρ p = .inl p')
    (hp_inj : ∀ v, ρ v = .inl p' → v = p)
    (h1_none : clauseRestrictBool ρ c₁ = none) :
    clauseRestrictBool ρ c = none := by
  rw [clauseRestrict_none_iff]
  rcases clauseRestrict_none_iff.mp h1_none with ⟨lt, hlt, hsat⟩ | ⟨lt₁, h1, lt₂, h2, lt', hs1, hs2⟩
  · have hlt_ne : lt ≠ ⟨p, pivS⟩ := fun heq => by
      rw [heq] at hsat; simp [substLit, hp_inl] at hsat
    exact Or.inl ⟨lt, hc_mem lt hlt hlt_ne, hsat⟩
  · have h1_ne : lt₁ ≠ ⟨p, pivS⟩ := by
      intro heq1
      rw [heq1] at hs1
      simp only [substLit, hp_inl] at hs1
      have hlt'_eq : lt' = ⟨p', pivS⟩ := (Sum.inl.inj hs1).symm
      rw [hlt'_eq] at hs2
      dsimp only [substLit, litNeg] at hs2
      cases hv2 : ρ lt₂.var with
      | inr _ => rw [hv2] at hs2; cases hs2
      | inl w2 =>
          rw [hv2] at hs2
          have h_inj := Sum.inl.inj hs2
          have hw2 : w2 = p' := congrArg Lit.var h_inj
          have hv2_eq : lt₂.var = p := hp_inj lt₂.var (hw2 ▸ hv2)
          have hs2_eq : lt₂.sign = !pivS := congrArg Lit.sign h_inj
          have hlit2 : lt₂ = ⟨p, !pivS⟩ := by
            rcases lt₂ with ⟨v₂, s₂⟩; dsimp only at hv2_eq hs2_eq; subst hv2_eq hs2_eq; rfl
          rw [hlit2] at h2
          cases pivS with
          | true => exact hnt1 ⟨⟨p, true⟩, hpiv_in, h2⟩
          | false => exact hnt1 ⟨⟨p, false⟩, hpiv_in, h2⟩
    have h2_ne : lt₂ ≠ ⟨p, pivS⟩ := by
      intro heq2
      rw [heq2] at hs2
      simp only [substLit, hp_inl] at hs2
      have h_lt'_neg := Sum.inl.inj hs2
      dsimp only [substLit] at hs1
      cases hv1 : ρ lt₁.var with
      | inr _ => rw [hv1] at hs1; cases hs1
      | inl w1 =>
          rw [hv1] at hs1
          have h1_eq : (⟨w1, lt₁.sign⟩ : Lit n') = lt' := Sum.inl.inj hs1
          have h2_eq : (⟨p', pivS⟩ : Lit n') = litNeg lt' := Sum.inl.inj hs2
          have h2_var : (litNeg lt').var = p' := congrArg Lit.var h2_eq.symm
          dsimp only [litNeg] at h2_var
          have h_var1 : w1 = p' := (congrArg Lit.var h1_eq).trans h2_var
          have hv1_eq : lt₁.var = p := hp_inj lt₁.var (h_var1 ▸ hv1)
          have hs1_eq : lt₁.sign = !pivS := by
            have hsg1 := congrArg Lit.sign h1_eq
            have hsg2 := congrArg Lit.sign h2_eq
            dsimp only [litNeg] at hsg2
            cases hs_lt' : lt'.sign <;> simp [hs_lt'] at hsg1 hsg2 <;> simp [hsg1, hsg2]
          have hlit1 : lt₁ = ⟨p, !pivS⟩ := by
            rcases lt₁ with ⟨v₁, s₁⟩; dsimp only at hv1_eq hs1_eq; subst hv1_eq hs1_eq; rfl
          rw [hlit1] at h1
          cases pivS with
          | true => exact hnt1 ⟨⟨p, true⟩, hpiv_in, h1⟩
          | false => exact hnt1 ⟨⟨p, false⟩, hpiv_in, h1⟩
    exact Or.inr ⟨lt₁, hc_mem lt₁ h1 h1_ne, lt₂, hc_mem lt₂ h2 h2_ne, lt', hs1, hs2⟩

private theorem countP_mono_take_succ {α : Type} (p : α → Bool) {xs : List α} {k : Nat}
    (hk : k < xs.length) :
    (xs.take k).countP p ≤ (xs.take (k + 1)).countP p := by
  have heq : xs.take (k + 1) = xs.take k ++ [xs[k]] := by
    induction xs generalizing k with
    | nil => cases hk
    | cons x xs ih =>
        cases k with
        | zero => rfl
        | succ k' =>
            simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
            congr 1; exact ih (Nat.lt_of_succ_lt_succ hk)
  rw [heq, List.countP_append]; exact Nat.le_add_right _ _

/-- Appending an `ExactDAGNode` preserves `exactNodeDependsX` on earlier nodes. -/
theorem exactNodeDependsX_push {n : Nat} (isW : Fin n → Bool)
    (nodes : List (ExactDAGNode n)) (nd : ExactDAGNode n) {j : Nat} (hj : j < nodes.length) :
    exactNodeDependsX isW (nodes ++ [nd]) j = exactNodeDependsX isW nodes j := by
  have heq := exactNodeDependsX_take isW (nodes ++ [nd]) hj
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at heq
  exact heq.symm

/-- Clause literal-set equivalence (`c₁` and `c₂` contain the exact same literals). -/
def ClauseEquiv {n : Nat} (c₁ c₂ : Clause n) : Prop :=
  ∀ lt : Lit n, lt ∈ c₁ ↔ lt ∈ c₂

/-- Hypotheses on restriction `ρ` ensuring `W`-only derivations remain exact and non-merged. -/
structure SubstWPres {n n' : Nat} (cnf' : CNF n') (nodes : List (ExactDAGNode n))
    (ρ : Fin n → Sum (Fin n') Bool) (isW : Fin n → Bool) (isW' : Fin n' → Bool) : Prop where
  wClause : ∀ j, (hj : j < nodes.length) → exactNodeDependsX isW nodes j = false →
    ∀ c', clauseRestrictBool ρ (nodes[j]'hj).clause = some c' →
      isWClauseBool isW' c' = true ∧
      ∀ lt ∈ (nodes[j]'hj).clause,
        ∃ v', ρ lt.var = .inl v' ∧ isW' v' = true ∧ (∀ u, ρ u = .inl v' → u = lt.var) ∧
          ⟨v', lt.sign⟩ ∈ c'
  axX : ∀ j, (hj : j < nodes.length) → ∀ c, nodes[j]? = some (.axiomNode c) →
    isWClauseBool isW c = false → ∀ c', clauseRestrictBool ρ c = some c' →
      isWClauseBool isW' c' = false
  axValid : ∀ j, (hj : j < nodes.length) → ∀ c, nodes[j]? = some (.axiomNode c) →
    ∀ c', clauseRestrictBool ρ c = some c' → c' ∈ cnf'

/-- State carried across syntactic restriction compilation `substRun`. -/
structure SubstState (n' : Nat) where
  sNodes : List (ExactDAGNode n')
  idxMap : List (Option Nat)
  emitOrig : List Nat

/-- Single step of syntactic restriction compilation `s(·|_ρ)` over an `ExactDAGNode`. -/
def substStep {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool) (k : Nat)
    (nd : ExactDAGNode n) (st : SubstState n') : SubstState n' :=
  match clauseRestrictBool ρ nd.clause with
  | none => { st with idxMap := st.idxMap ++ [none] }
  | some c' =>
      match nd with
      | .axiomNode _ =>
          { sNodes := st.sNodes ++ [.axiomNode c']
            idxMap := st.idxMap ++ [some st.sNodes.length]
            emitOrig := st.emitOrig ++ [k] }
      | .resolveNode iL iR p _ =>
          match st.idxMap[iL]?.join, st.idxMap[iR]?.join with
          | none, r => { st with idxMap := st.idxMap ++ [r] }
          | r, none => { st with idxMap := st.idxMap ++ [r] }
          | some uL, some uR =>
              match ρ p, st.sNodes[uL]?, st.sNodes[uR]? with
              | .inl p', some nL, some nR =>
                  if !memBool ⟨p', true⟩ nL.clause then
                    { st with idxMap := st.idxMap ++ [some uL] }
                  else if !memBool ⟨p', false⟩ nR.clause then
                    { st with idxMap := st.idxMap ++ [some uR] }
                  else
                    let resC := exactResolve nL.clause nR.clause p'
                    { sNodes := st.sNodes ++ [.resolveNode uL uR p' resC]
                      idxMap := st.idxMap ++ [some st.sNodes.length]
                      emitOrig := st.emitOrig ++ [k] }
              | _, _, _ => { st with idxMap := st.idxMap ++ [none] }

/-- Prefix run of `substStep` on the first `k` nodes of `nodes`. -/
def substRun {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool)
    (nodes : List (ExactDAGNode n)) : Nat → SubstState n'
  | 0 => ⟨[], [], []⟩
  | k + 1 =>
      match nodes[k]? with
      | none => substRun ρ nodes k
      | some nd => substStep ρ k nd (substRun ρ nodes k)

/-- Inductive invariant relating restricted prefix `st = substRun ρ nodes k` to `nodes`. -/
structure SubstInv {n n' : Nat} (cnf' : CNF n') (nodes : List (ExactDAGNode n))
    (ρ : Fin n → Sum (Fin n') Bool) (isW : Fin n → Bool) (isW' : Fin n' → Bool)
    (k : Nat) (st : SubstState n') : Prop where
  lenMap : st.idxMap.length = k
  lenEmit : st.emitOrig.length = st.sNodes.length
  valid : exactDAGNodesValid cnf' st.sNodes
  resLe : st.sNodes.countP exactDAGNodeIsResolve ≤ (nodes.take k).countP exactDAGNodeIsResolve
  idxLt : ∀ j < k, ∀ u, st.idxMap[j]? = some (some u) → u < st.sNodes.length
  emitOk : st.emitOrig.Nodup ∧
    (∀ u, (hu : u < st.sNodes.length) →
      (st.emitOrig[u]'(lenEmit ▸ hu)) < k ∧
      st.idxMap[st.emitOrig[u]'(lenEmit ▸ hu)]? = some (some u)) ∧
    (∀ u iL' iR' v' c', (hu : u < st.sNodes.length) →
      st.sNodes[u] = .resolveNode iL' iR' v' c' →
      ∃ iL iR v cl,
        nodes[st.emitOrig[u]'(lenEmit ▸ hu)]? = some (.resolveNode iL iR v cl) ∧
        iL < st.emitOrig[u]'(lenEmit ▸ hu) ∧ iR < st.emitOrig[u]'(lenEmit ▸ hu) ∧
        st.idxMap[iL]? = some (some iL') ∧ st.idxMap[iR]? = some (some iR'))
  spec : ∀ j, j < k →
    match nodes[j]? with
    | none => True
    | some nd =>
        (clauseRestrictBool ρ nd.clause = none → st.idxMap[j]? = some none) ∧
        (∀ c', clauseRestrictBool ρ nd.clause = some c' →
          ∃ u, ∃ hu : u < st.sNodes.length,
            st.idxMap[j]? = some (some u) ∧ ClauseSubset (st.sNodes[u]'hu).clause c')
  depX : ∀ j, j < k → exactNodeDependsX isW nodes j = true →
    ∀ u, st.idxMap[j]? = some (some u) → exactNodeDependsX isW' st.sNodes u = true
  wExact : ∀ j, j < k → exactNodeDependsX isW nodes j = false →
    match nodes[j]?, st.idxMap[j]? with
    | some nd, some (some u) =>
        ∃ hu : u < st.sNodes.length,
        exactNodeDependsX isW' st.sNodes u = false ∧
        (∃ c', clauseRestrictBool ρ nd.clause = some c' ∧
          ClauseEquiv (st.sNodes[u]'hu).clause c') ∧
        st.emitOrig[u]? = some j ∧
        (∀ j' < k, st.idxMap[j']? = some (some u) →
          j' = j ∨ exactNodeDependsX isW nodes j' = true)
    | _, _ => True

private theorem substInv_append_same {n n' : Nat} {cnf' : CNF n'} {nodes : List (ExactDAGNode n)}
    {ρ : Fin n → Sum (Fin n') Bool} {isW : Fin n → Bool} {isW' : Fin n' → Bool} {k : Nat}
    (hk : k < nodes.length) {st : SubstState n'} (inv : SubstInv cnf' nodes ρ isW isW' k st)
    (entry : Option Nat)
    (hEntryLt : ∀ u, entry = some u → u < st.sNodes.length)
    (hSpecK : (clauseRestrictBool ρ nodes[k].clause = none → entry = none) ∧
      (∀ c', clauseRestrictBool ρ nodes[k].clause = some c' →
        ∃ u, ∃ hu : u < st.sNodes.length, entry = some u ∧ ClauseSubset (st.sNodes[u]'hu).clause c'))
    (hDepK : exactNodeDependsX isW nodes k = true →
      ∀ u, entry = some u → exactNodeDependsX isW' st.sNodes u = true)
    (hNotW : exactNodeDependsX isW nodes k = false → entry = none) :
    SubstInv cnf' nodes ρ isW isW' (k + 1) { st with idxMap := st.idxMap ++ [entry] } where
  lenMap := by simp [inv.lenMap]
  lenEmit := inv.lenEmit
  valid := inv.valid
  resLe := Nat.le_trans inv.resLe (countP_mono_take_succ _ hk)
  idxLt := by
    intro j hj u hget
    by_cases hlt : j < k
    · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)] at hget
      exact inv.idxLt j hlt u hget
    · have heq : j = k := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [inv.lenMap]), inv.lenMap, Nat.sub_self] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      exact hEntryLt u hget
  emitOk := by
    refine ⟨inv.emitOk.1, fun u hu => ?_, fun u iL' iR' v' c' hu hget => ?_⟩
    · have ho := inv.emitOk.2.1 u hu
      exact ⟨Nat.lt_succ_of_lt ho.1,
        by rw [List.getElem?_append_left (by rw [inv.lenMap]; exact ho.1)]; exact ho.2⟩
    · obtain ⟨iL, iR, v, cl, hnd, hLi, hRi, hL, hR⟩ := inv.emitOk.2.2 u iL' iR' v' c' hu hget
      have hk_u := (inv.emitOk.2.1 u hu).1
      exact ⟨iL, iR, v, cl, hnd, hLi, hRi,
        by rw [List.getElem?_append_left (by rw [inv.lenMap]; omega)]; exact hL,
        by rw [List.getElem?_append_left (by rw [inv.lenMap]; omega)]; exact hR⟩
  spec := by
    intro j hj
    by_cases hlt : j < k
    · have hs := inv.spec j hlt
      cases hnd : nodes[j]? with
      | none => trivial
      | some nd =>
          rw [hnd] at hs
          refine ⟨fun hnone => ?_, fun c' hsome => ?_⟩
          · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)]; exact hs.1 hnone
          · obtain ⟨u, hu, hget, hsub⟩ := hs.2 c' hsome
            exact ⟨u, hu, by rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)]; exact hget, hsub⟩
    · have heq : j = k := by omega
      subst heq
      rw [List.getElem?_eq_getElem hk]
      simp only
      refine ⟨fun hnone => ?_, fun c' hsome => ?_⟩
      · rw [List.getElem?_append_right (by rw [inv.lenMap]), inv.lenMap, Nat.sub_self]
        simp [hSpecK.1 hnone]
      · obtain ⟨u, hu, hentry, hsub⟩ := hSpecK.2 c' hsome
        refine ⟨u, hu, ?_, hsub⟩
        rw [List.getElem?_append_right (by rw [inv.lenMap]), inv.lenMap, Nat.sub_self]
        simp [hentry]
  depX := by
    intro j hj hd u hget
    by_cases hlt : j < k
    · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)] at hget
      exact inv.depX j hlt hd u hget
    · have heq : j = k := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [inv.lenMap]), inv.lenMap, Nat.sub_self] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      exact hDepK hd u hget
  wExact := by
    intro j hj hnw
    by_cases hlt : j < k
    · have hw := inv.wExact j hlt hnw
      cases hnd : nodes[j]? with
      | none => trivial
      | some nd =>
          dsimp only at *
          rw [hnd] at hw
          rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)]
          cases hidx : st.idxMap[j]? with
          | none => trivial
          | some opt =>
              cases opt with
              | none => trivial
              | some u =>
                  rw [hidx] at hw
                  obtain ⟨hu, hdw, hcl, hem, huniq⟩ := hw
                  refine ⟨hu, hdw, hcl, hem, fun j' hj' hget' => ?_⟩
                  by_cases hj'lt : j' < k
                  · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hj'lt)] at hget'
                    exact huniq j' hj'lt hget'
                  · have hj'eq : j' = k := by omega
                    subst hj'eq
                    rw [List.getElem?_append_right (by rw [inv.lenMap]), inv.lenMap, Nat.sub_self] at hget'
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget'
                    cases hdk : exactNodeDependsX isW nodes j' with
                    | false => rw [hNotW hdk] at hget'; cases hget'
                    | true => exact Or.inr rfl
    · have heq : j = k := by omega
      subst heq
      rw [List.getElem?_eq_getElem hk, List.getElem?_append_right (by rw [inv.lenMap]),
        inv.lenMap, Nat.sub_self]
      simp [hNotW hnw]

private theorem substInv_append_new {n n' : Nat} {cnf' : CNF n'} {nodes : List (ExactDAGNode n)}
    {ρ : Fin n → Sum (Fin n') Bool} {isW : Fin n → Bool} {isW' : Fin n' → Bool} {k : Nat}
    (hk : k < nodes.length) {st : SubstState n'} (inv : SubstInv cnf' nodes ρ isW isW' k st)
    (newNd : ExactDAGNode n')
    (hValid1 : exactDAGNodesValid cnf' (st.sNodes ++ [newNd]))
    (hRes1 : (st.sNodes ++ [newNd]).countP exactDAGNodeIsResolve ≤
      (nodes.take (k + 1)).countP exactDAGNodeIsResolve)
    (hEmitNew : ∀ iL' iR' v' c', newNd = .resolveNode iL' iR' v' c' →
      ∃ iL iR v cl, nodes[k]? = some (.resolveNode iL iR v cl) ∧
        iL < k ∧ iR < k ∧ st.idxMap[iL]? = some (some iL') ∧ st.idxMap[iR]? = some (some iR'))
    {c' : Clause n'} (hRestrict : clauseRestrictBool ρ nodes[k].clause = some c')
    (hSub : ClauseSubset newNd.clause c')
    (hDepK : exactNodeDependsX isW nodes k = true →
      exactNodeDependsX isW' (st.sNodes ++ [newNd]) st.sNodes.length = true)
    (hWK : exactNodeDependsX isW nodes k = false →
      exactNodeDependsX isW' (st.sNodes ++ [newNd]) st.sNodes.length = false ∧
      ClauseEquiv newNd.clause c') :
    SubstInv cnf' nodes ρ isW isW' (k + 1)
      { sNodes := st.sNodes ++ [newNd]
        idxMap := st.idxMap ++ [some st.sNodes.length]
        emitOrig := st.emitOrig ++ [k] } where
  lenMap := by simp [inv.lenMap]
  lenEmit := by simp [inv.lenEmit]
  valid := hValid1
  resLe := hRes1
  idxLt := by
    intro j hj u hget
    dsimp only at hget
    by_cases hlt : j < k
    · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)] at hget
      simp only [List.length_append, List.length_singleton]
      exact Nat.lt_succ_of_lt (inv.idxLt j hlt u hget)
    · have heq : j = k := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [inv.lenMap]), inv.lenMap, Nat.sub_self] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      cases hget; simp
  emitOk := by
    let eo1 := st.emitOrig ++ [k]
    let sn1 := st.sNodes ++ [newNd]
    let im1 := st.idxMap ++ [some st.sNodes.length]
    refine ⟨?_, fun u hu => ?_, fun u iL' iR' v' c' hu hget => ?_⟩
    · rw [List.nodup_append]
      refine ⟨inv.emitOk.1, List.nodup_singleton k, fun a ha b hb => ?_⟩
      obtain rfl := List.mem_singleton.mp hb
      obtain ⟨u, hu, hequ⟩ := List.mem_iff_getElem.mp ha
      rw [inv.lenEmit] at hu
      have hlt := (inv.emitOk.2.1 u hu).1
      rw [← hequ]; exact Nat.ne_of_lt hlt
    · simp only [List.length_append, List.length_singleton] at hu
      by_cases hult : u < st.sNodes.length
      · have ho := inv.emitOk.2.1 u hult
        have he1 : eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega) =
            st.emitOrig[u]'(inv.lenEmit ▸ hult) := by
          dsimp only [eo1]; exact List.getElem_append_left (by rw [inv.lenEmit]; exact hult)
        refine ⟨Nat.lt_succ_of_lt (by rw [he1]; exact ho.1), ?_⟩
        change im1[eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega)]? = some (some u)
        rw [he1]
        dsimp only [im1]; rw [List.getElem?_append_left (by rw [inv.lenMap]; exact ho.1)]; exact ho.2
      · have hueq : u = st.sNodes.length := by omega
        have he1 : eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega) = k := by
          dsimp only [eo1]
          rw [List.getElem_append_right (by rw [inv.lenEmit]; omega)]
          have hz : u - st.emitOrig.length = 0 := by rw [inv.lenEmit]; omega
          simp [hz]
        refine ⟨by rw [he1]; omega, ?_⟩
        change im1[eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega)]? = some (some u)
        rw [he1]
        dsimp only [im1]; rw [List.getElem?_append_right (by rw [inv.lenMap]), inv.lenMap, Nat.sub_self]
        simp [hueq]
    · simp only [List.length_append, List.length_singleton] at hu
      by_cases hult : u < st.sNodes.length
      · change sn1[u]'_ = .resolveNode iL' iR' v' c' at hget
        have hsn_l : sn1[u]'(by dsimp only [sn1]; simp; omega) = st.sNodes[u] := by
          dsimp only [sn1]; exact List.getElem_append_left hult
        rw [hsn_l] at hget
        obtain ⟨iL, iR, v, cl, hnd, hLi, hRi, hL, hR⟩ := inv.emitOk.2.2 u iL' iR' v' c' hult hget
        have hlt_k := (inv.emitOk.2.1 u hult).1
        have he1 : eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega) =
            st.emitOrig[u]'(inv.lenEmit ▸ hult) := by
          dsimp only [eo1]; exact List.getElem_append_left (by rw [inv.lenEmit]; exact hult)
        change ∃ iL0 iR0 v0 cl0,
          nodes[eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega)]? = some (.resolveNode iL0 iR0 v0 cl0) ∧
          iL0 < eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega) ∧
          iR0 < eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega) ∧
          im1[iL0]? = some (some iL') ∧ im1[iR0]? = some (some iR')
        rw [he1]
        refine ⟨iL, iR, v, cl, hnd, hLi, hRi, ?_, ?_⟩
        · dsimp only [im1]; rw [List.getElem?_append_left (by rw [inv.lenMap]; omega)]; exact hL
        · dsimp only [im1]; rw [List.getElem?_append_left (by rw [inv.lenMap]; omega)]; exact hR
      · have hueq : u = st.sNodes.length := by omega
        have he1 : eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega) = k := by
          dsimp only [eo1]
          rw [List.getElem_append_right (by rw [inv.lenEmit]; omega)]
          have hz : u - st.emitOrig.length = 0 := by rw [inv.lenEmit]; omega
          simp [hz]
        change sn1[u]'_ = .resolveNode iL' iR' v' c' at hget
        have hsn_r : sn1[u]'(by dsimp only [sn1]; simp; omega) = newNd := by
          dsimp only [sn1]
          rw [List.getElem_append_right (by omega)]
          have hz : u - st.sNodes.length = 0 := by omega
          simp [hz]
        rw [hsn_r] at hget
        obtain ⟨iL, iR, v, cl, hnd, hLi, hRi, hL, hR⟩ := hEmitNew iL' iR' v' c' hget
        change ∃ iL0 iR0 v0 cl0,
          nodes[eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega)]? = some (.resolveNode iL0 iR0 v0 cl0) ∧
          iL0 < eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega) ∧
          iR0 < eo1[u]'(by dsimp only [eo1]; simp [inv.lenEmit]; omega) ∧
          im1[iL0]? = some (some iL') ∧ im1[iR0]? = some (some iR')
        rw [he1]
        refine ⟨iL, iR, v, cl, hnd, hLi, hRi, ?_, ?_⟩
        · dsimp only [im1]; rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hLi)]; exact hL
        · dsimp only [im1]; rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hRi)]; exact hR
  spec := by
    intro j hj
    dsimp only
    by_cases hlt : j < k
    · have hs := inv.spec j hlt
      cases hnd : nodes[j]? with
      | none => trivial
      | some nd =>
          rw [hnd] at hs
          refine ⟨fun hnone => ?_, fun c'' hsome => ?_⟩
          · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)]; exact hs.1 hnone
          · obtain ⟨u, hu, hget, hsub⟩ := hs.2 c'' hsome
            refine ⟨u, ?_, ?_, ?_⟩
            · simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hu
            · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)]; exact hget
            · rw [List.getElem_append_left hu]; exact hsub
    · have heq : j = k := by omega
      subst heq
      rw [List.getElem?_eq_getElem hk]
      simp only
      refine ⟨(fun hnone => by rw [hnone] at hRestrict; cases hRestrict), fun c'' hsome => ?_⟩
      rw [hRestrict] at hsome; cases hsome
      refine ⟨st.sNodes.length, by simp, ?_, ?_⟩
      · rw [List.getElem?_append_right (by rw [inv.lenMap]), inv.lenMap, Nat.sub_self]; rfl
      · simpa using hSub
  depX := by
    intro j hj hd u hget
    dsimp only at hget ⊢
    by_cases hlt : j < k
    · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)] at hget
      have hu_lt := inv.idxLt j hlt u hget
      rw [exactNodeDependsX_push isW' st.sNodes newNd hu_lt]
      exact inv.depX j hlt hd u hget
    · have heq : j = k := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [inv.lenMap]), inv.lenMap, Nat.sub_self] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; exact hDepK hd
  wExact := by
    intro j hj hnw
    dsimp only
    by_cases hlt : j < k
    · have hw := inv.wExact j hlt hnw
      cases hnd : nodes[j]? with
      | none => trivial
      | some nd =>
          rw [hnd] at hw
          rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hlt)]
          cases hidx : st.idxMap[j]? with
          | none => trivial
          | some opt =>
              cases opt with
              | none => trivial
              | some u =>
                  rw [hidx] at hw
                  obtain ⟨hu, hdw, ⟨c'', hc'', heqv⟩, hem, huniq⟩ := hw
                  refine ⟨?_, ?_, ⟨c'', hc'', ?_⟩, ?_, fun j' hj' hget' => ?_⟩
                  · simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hu
                  · rw [exactNodeDependsX_push isW' st.sNodes newNd hu]; exact hdw
                  · intro lt; rw [List.getElem_append_left hu]; exact heqv lt
                  · rw [List.getElem?_append_left (by rw [inv.lenEmit]; exact hu)]; exact hem
                  · by_cases hj'lt : j' < k
                    · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hj'lt)] at hget'
                      exact huniq j' hj'lt hget'
                    · have hj'eq : j' = k := by omega
                      subst hj'eq
                      rw [List.getElem?_append_right (by rw [inv.lenMap]),
                        inv.lenMap, Nat.sub_self] at hget'
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget'
                      exfalso; omega
    · have heq : j = k := by omega
      subst heq
      rw [List.getElem?_eq_getElem hk, List.getElem?_append_right (by rw [inv.lenMap]),
        inv.lenMap, Nat.sub_self]
      obtain ⟨hdw, heqv⟩ := hWK hnw
      refine ⟨by simp, hdw, ⟨c', hRestrict, ?_⟩, ?_, fun j' hj' hget' => ?_⟩
      · simpa using heqv
      · rw [List.getElem?_append_right (by rw [inv.lenEmit]), inv.lenEmit, Nat.sub_self]; rfl
      · exact Or.inl (by
          by_cases hj'lt : j' < j
          · rw [List.getElem?_append_left (by rw [inv.lenMap]; exact hj'lt)] at hget'
            have := inv.idxLt j' hj'lt st.sNodes.length hget'
            omega
          · omega)

/-- Boolean membership test `memBool x xs` agrees with list membership `x ∈ xs`. -/
theorem dagMemBool_eq_true {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBool x xs = true ↔ x ∈ xs := by
  simp only [memBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem clauseRestrict_nonTaut {n n' : Nat} {ρ : Fin n → Sum (Fin n') Bool}
    {c : Clause n} {c' : Clause n'} (hc : clauseRestrictBool ρ c = some c') :
    IsNonTaut c' := by
  intro ⟨lt', h1, h2⟩
  obtain ⟨m1, hm1, hs1⟩ := (mem_clauseRestrict_iff hc lt').mp h1
  obtain ⟨m2, hm2, hs2⟩ := (mem_clauseRestrict_iff hc (litNeg lt')).mp h2
  have hne : clauseRestrictBool ρ c ≠ none := by rw [hc]; simp
  exact (not_congr clauseRestrict_none_iff).mp hne (Or.inr ⟨m1, hm1, m2, hm2, lt', hs1, hs2⟩)

/-- Every clause in a valid `ExactDAGNode` list is non-tautological (`IsNonTaut`). -/
theorem exactDAGNodesValid_isNonTaut {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes) {j : Nat}
    (hj : j < nodes.length) : IsNonTaut (nodes[j]'hj).clause := by
  have hs := hv j hj
  cases hnd : nodes[j] with
  | axiomNode c => rw [hnd] at hs; exact hs.2
  | resolveNode iL iR v c => rw [hnd] at hs; obtain ⟨_, _, _, _, _, _, _, hnt⟩ := hs; exact hnt

private theorem countP_take_resolve_succ {n : Nat} {nodes : List (ExactDAGNode n)} {k : Nat}
    (hk : k < nodes.length) {iL iR : Nat} {v : Fin n} {c : Clause n}
    (hnd : nodes[k]? = some (.resolveNode iL iR v c)) :
    (nodes.take (k + 1)).countP exactDAGNodeIsResolve =
      (nodes.take k).countP exactDAGNodeIsResolve + 1 := by
  have hq : nodes[k]? = some nodes[k] := List.getElem?_eq_getElem hk
  have heq : nodes.take (k + 1) = nodes.take k ++ [nodes[k]] := by
    rw [List.take_add_one, hq]; rfl
  have hnk : nodes[k] = .resolveNode iL iR v c := Option.some.inj (by rw [← hq, hnd])
  rw [heq, List.countP_append, List.countP_singleton, hnk]; rfl

private theorem exactNodeDependsX_push_resolve {n : Nat} (isW : Fin n → Bool)
    (nodes : List (ExactDAGNode n)) (iL iR : Nat) (v : Fin n) (_c : Clause n)
    (hL : iL < nodes.length) (hR : iR < nodes.length) :
    exactNodeDependsX isW (nodes ++ [.resolveNode iL iR v _c]) nodes.length =
      (exactNodeDependsX isW nodes iL || exactNodeDependsX isW nodes iR) := by
  let ns1 := nodes ++ [.resolveNode iL iR v _c]
  have hget : ns1[nodes.length]? = some (.resolveNode iL iR v _c) := by
    dsimp only [ns1]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  rw [exactNodeDependsX_resolve isW ns1 hget hL hR,
    exactNodeDependsX_push isW nodes _ hL, exactNodeDependsX_push isW nodes _ hR]

private theorem exactNodeDependsX_push_axiom {n : Nat} (isW : Fin n → Bool)
    (nodes : List (ExactDAGNode n)) (cl : Clause n) :
    exactNodeDependsX isW (nodes ++ [.axiomNode cl]) nodes.length = !(isWClauseBool isW cl) := by
  let ns1 := nodes ++ [.axiomNode cl]
  have hget : ns1[nodes.length]? = some (.axiomNode cl) := by
    dsimp only [ns1]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  exact exactNodeDependsX_axiom isW ns1 hget

private theorem clauseEquiv_resolve {n : Nat} {a a' b b' c' : Clause n} {p : Fin n}
    (h1 : ClauseEquiv a a') (h2 : ClauseEquiv b b')
    (hc : ClauseSubset (exactResolve a b p) c')
    (hc_rev : ∀ lt ∈ c', (lt ∈ a' ∧ lt ≠ ⟨p, true⟩) ∨ (lt ∈ b' ∧ lt ≠ ⟨p, false⟩)) :
    ClauseEquiv (exactResolve a b p) c' := by
  intro lt
  refine ⟨hc lt, fun hlt => ?_⟩
  rw [mem_exactResolve]
  rcases hc_rev lt hlt with ⟨h, hne⟩ | ⟨h, hne⟩
  · exact Or.inl ⟨(h1 lt).mpr h, hne⟩
  · exact Or.inr ⟨(h2 lt).mpr h, hne⟩

private theorem substStep_inv {n n' : Nat} {cnf : CNF n} {cnf' : CNF n'}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes)
    {ρ : Fin n → Sum (Fin n') Bool} {isW : Fin n → Bool} {isW' : Fin n' → Bool}
    (hwpres : SubstWPres cnf' nodes ρ isW isW') {k : Nat} (hk : k < nodes.length)
    {st : SubstState n'} (inv : SubstInv cnf' nodes ρ isW isW' k st) :
    SubstInv cnf' nodes ρ isW isW' (k + 1) (substStep ρ k nodes[k] st) := by
  unfold substStep
  cases hRestr : clauseRestrictBool ρ nodes[k].clause with
  | none =>
      refine substInv_append_same hk inv none (fun _ h => by cases h)
        ⟨fun _ => rfl, fun _ hs => by rw [hRestr] at hs; cases hs⟩
        (fun _ _ h => by cases h) (fun _ => rfl)
  | some c' =>
      cases hnd : nodes[k] with
      | axiomNode cl =>
          have hnd_q : nodes[k]? = some (.axiomNode cl) := by
            rw [List.getElem?_eq_getElem hk, hnd]
          have hcl_eq : nodes[k].clause = cl := by rw [hnd]; rfl
          have hRestr_cl : clauseRestrictBool ρ cl = some c' := hcl_eq ▸ hRestr
          have hc_in := hwpres.axValid k hk cl hnd_q c' hRestr_cl
          have hnt' := clauseRestrict_nonTaut hRestr_cl
          refine substInv_append_new hk inv (.axiomNode c')
            (exactDAGNodesValid_push_axiom inv.valid hc_in hnt') ?_
            (fun _ _ _ _ h => by cases h) hRestr (fun _ h => h) ?_ ?_
          · rw [List.countP_append, List.countP_singleton]
            change st.sNodes.countP exactDAGNodeIsResolve + 0 ≤
              (nodes.take (k + 1)).countP exactDAGNodeIsResolve
            rw [Nat.add_zero]
            exact Nat.le_trans inv.resLe (countP_mono_take_succ _ hk)
          · intro hdep
            rw [exactNodeDependsX_axiom isW nodes hnd_q] at hdep
            have hnw_cl : isWClauseBool isW cl = false := by
              cases hb : isWClauseBool isW cl <;> simp_all
            have hnw' := hwpres.axX k hk cl hnd_q hnw_cl c' hRestr_cl
            rw [exactNodeDependsX_push_axiom, hnw']; rfl
          · intro hnw
            have hw := (hwpres.wClause k hk hnw c' hRestr).1
            rw [exactNodeDependsX_push_axiom, hw]
            exact ⟨rfl, fun _ => Iff.rfl⟩
      | resolveNode iL iR p cl =>
          have hnd_q : nodes[k]? = some (.resolveNode iL iR p cl) := by
            rw [List.getElem?_eq_getElem hk, hnd]
          have hs := hv k hk; rw [hnd] at hs
          obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, hnt_cl⟩ := hs
          have hiLk : iL < nodes.length := Nat.lt_trans hiL hk
          have hiRk : iR < nodes.length := Nat.lt_trans hiR hk
          have hnL_eq : nodes[iL]'hiLk = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiLk, hnL])
          have hnR_eq : nodes[iR]'hiRk = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiRk, hnR])
          have hntL : IsNonTaut nL.clause := hnL_eq ▸ exactDAGNodesValid_isNonTaut hv hiLk
          have hntR : IsNonTaut nR.clause := hnR_eq ▸ exactDAGNodesValid_isNonTaut hv hiRk
          have hcl_eq : nodes[k].clause = cl := by rw [hnd]; rfl
          have hRestr_cl : clauseRestrictBool ρ cl = some c' := hcl_eq ▸ hRestr
          have hcr := clauseRestrict_resolve ρ hres hntL hntR hRestr_cl
          have hspL := inv.spec iL hiL; rw [hnL] at hspL
          have hspR := inv.spec iR hiR; rw [hnR] at hspR
          have hR_depX_of_Lnone :
              clauseRestrictBool ρ nL.clause = none → exactNodeDependsX isW nodes iR = true := by
            intro hLnone
            cases hdxR : exactNodeDependsX isW nodes iR with
            | true => rfl
            | false =>
                obtain ⟨cR', hR_some, _⟩ := hcr.1 hLnone
                have hwR := (hwpres.wClause iR hiRk hdxR cR' (hnR_eq ▸ hR_some)).2
                obtain ⟨p', hp_inl, _, hp_inj, _⟩ := hwR ⟨p, false⟩ (hnR_eq ▸ hres.2.1)
                have hbad := subst_survive_no_cancel_when_piv_inj ρ true
                  (fun lt h1 hne => (hres.2.2 lt).mpr (Or.inl ⟨h1, hne⟩))
                  hres.1 hntL hp_inl hp_inj hLnone
                rw [hbad] at hRestr_cl; cases hRestr_cl
          have hL_depX_of_Rnone :
              clauseRestrictBool ρ nR.clause = none → exactNodeDependsX isW nodes iL = true := by
            intro hRnone
            cases hdxL : exactNodeDependsX isW nodes iL with
            | true => rfl
            | false =>
                obtain ⟨cL', hL_some, _⟩ := hcr.2.1 hRnone
                have hwL := (hwpres.wClause iL hiLk hdxL cL' (hnL_eq ▸ hL_some)).2
                obtain ⟨p', hp_inl, _, hp_inj, _⟩ := hwL ⟨p, true⟩ (hnL_eq ▸ hres.1)
                have hbad := subst_survive_no_cancel_when_piv_inj ρ false
                  (fun lt h2 hne => (hres.2.2 lt).mpr (Or.inr ⟨h2, hne⟩))
                  hres.2.1 hntR hp_inl hp_inj hRnone
                rw [hbad] at hRestr_cl; cases hRestr_cl
          have hdep_k_val :
              exactNodeDependsX isW nodes k =
                (exactNodeDependsX isW nodes iL || exactNodeDependsX isW nodes iR) :=
            exactNodeDependsX_resolve isW nodes hnd_q hiL hiR
          dsimp only
          cases hLR : clauseRestrictBool ρ nL.clause with
          | none =>
              have hjL : st.idxMap[iL]?.join = none := by rw [hspL.1 hLR]; rfl
              obtain ⟨cR', hRsome, hRsub⟩ := hcr.1 hLR
              obtain ⟨uR, huR, hgetR, hsubR⟩ := hspR.2 cR' hRsome
              have hjR : st.idxMap[iR]?.join = some uR := by rw [hgetR]; rfl
              rw [hjL, hjR]
              have hdxR := hR_depX_of_Lnone hLR
              refine substInv_append_same hk inv (some uR)
                (fun u h => by cases h; exact huR)
                ⟨(fun hn => by rw [hn] at hRestr; cases hRestr),
                  (fun c'' hs'' => by
                    rw [hRestr] at hs''; cases hs''
                    exact ⟨uR, huR, rfl, fun lt hlt => hRsub lt (hsubR lt hlt)⟩)⟩
                (fun _ u h => by cases h; exact inv.depX iR hiR hdxR uR hgetR)
                (fun hnw => by rw [hdep_k_val, hdxR, Bool.or_true] at hnw; cases hnw)
          | some cL' =>
              obtain ⟨uL, huL, hgetL, hsubL⟩ := hspL.2 cL' hLR
              have hjL : st.idxMap[iL]?.join = some uL := by rw [hgetL]; rfl
              cases hRR : clauseRestrictBool ρ nR.clause with
              | none =>
                  have hjR : st.idxMap[iR]?.join = none := by rw [hspR.1 hRR]; rfl
                  rw [hjL, hjR]
                  have hdxL := hL_depX_of_Rnone hRR
                  refine substInv_append_same hk inv (some uL)
                    (fun u h => by cases h; exact huL)
                    ⟨(fun hn => by rw [hn] at hRestr; cases hRestr),
                      (fun c'' hs'' => by
                        rw [hRestr] at hs''; cases hs''
                        obtain ⟨cL'', hL_some', hLsub'⟩ := hcr.2.1 hRR
                        have hc_eq : cL'' = cL' := Option.some.inj (hL_some'.symm.trans hLR)
                        exact ⟨uL, huL, rfl, fun lt hlt => hLsub' lt (hc_eq ▸ hsubL lt hlt)⟩)⟩
                    (fun _ u h => by cases h; exact inv.depX iL hiL hdxL uL hgetL)
                    (fun hnw => by rw [hdep_k_val, hdxL, Bool.true_or] at hnw; cases hnw)
              | some cR' =>
                  obtain ⟨uR, huR, hgetR, hsubR⟩ := hspR.2 cR' hRR
                  have hjR : st.idxMap[iR]?.join = some uR := by rw [hgetR]; rfl
                  obtain ⟨p', hp', hpL', hpR', hres_sub⟩ := hcr.2.2 cL' cR' hLR hRR
                  have hsL_q : st.sNodes[uL]? = some (st.sNodes[uL]'huL) :=
                    List.getElem?_eq_getElem huL
                  have hsR_q : st.sNodes[uR]? = some (st.sNodes[uR]'huR) :=
                    List.getElem?_eq_getElem huR
                  rw [hjL, hjR]
                  dsimp only
                  rw [hp', hsL_q, hsR_q]
                  dsimp only
                  by_cases hmL : memBool ⟨p', true⟩ (st.sNodes[uL]'huL).clause = false
                  · rw [hmL]; simp only [Bool.not_false, ↓reduceIte]
                    have hdxL : exactNodeDependsX isW nodes iL = true := by
                      cases hdx : exactNodeDependsX isW nodes iL with
                      | true => rfl
                      | false =>
                          have hwL := inv.wExact iL hiL hdx
                          rw [hnL, hgetL] at hwL
                          obtain ⟨_, _, ⟨cL'', hLR'', heqv⟩, _, _⟩ := hwL
                          have hceq : cL'' = cL' := Option.some.inj (hLR''.symm.trans hLR)
                          have hmem : ⟨p', true⟩ ∈ (st.sNodes[uL]'huL).clause :=
                            (heqv ⟨p', true⟩).mpr (hceq ▸ hpL')
                          rw [← dagMemBool_eq_true] at hmem
                          rw [hmem] at hmL; cases hmL
                    refine substInv_append_same hk inv (some uL)
                      (fun u h => by cases h; exact huL)
                      ⟨(fun hn => by rw [hn] at hRestr; cases hRestr),
                        (fun c'' hs'' => by
                          rw [hRestr] at hs''; cases hs''
                          refine ⟨uL, huL, rfl, fun lt hlt => hres_sub lt ?_⟩
                          rw [mem_exactResolve]
                          refine Or.inl ⟨hsubL lt hlt, fun heq => ?_⟩
                          rw [heq, ← dagMemBool_eq_true] at hlt; rw [hlt] at hmL; cases hmL)⟩
                      (fun _ u h => by cases h; exact inv.depX iL hiL hdxL uL hgetL)
                      (fun hnw => by rw [hdep_k_val, hdxL, Bool.true_or] at hnw; cases hnw)
                  · have hmL_t : memBool ⟨p', true⟩ (st.sNodes[uL]'huL).clause = true := by
                      cases hb : memBool ⟨p', true⟩ (st.sNodes[uL]'huL).clause <;> simp_all
                    rw [hmL_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    by_cases hmR : memBool ⟨p', false⟩ (st.sNodes[uR]'huR).clause = false
                    · rw [hmR]; simp only [Bool.not_false, ↓reduceIte]
                      have hdxR : exactNodeDependsX isW nodes iR = true := by
                        cases hdx : exactNodeDependsX isW nodes iR with
                        | true => rfl
                        | false =>
                            have hwR := inv.wExact iR hiR hdx
                            rw [hnR, hgetR] at hwR
                            obtain ⟨_, _, ⟨cR'', hRR'', heqv⟩, _, _⟩ := hwR
                            have hceq : cR'' = cR' := Option.some.inj (hRR''.symm.trans hRR)
                            have hmem : ⟨p', false⟩ ∈ (st.sNodes[uR]'huR).clause :=
                              (heqv ⟨p', false⟩).mpr (hceq ▸ hpR')
                            rw [← dagMemBool_eq_true] at hmem
                            rw [hmem] at hmR; cases hmR
                      refine substInv_append_same hk inv (some uR)
                        (fun u h => by cases h; exact huR)
                        ⟨(fun hn => by rw [hn] at hRestr; cases hRestr),
                          (fun c'' hs'' => by
                            rw [hRestr] at hs''; cases hs''
                            refine ⟨uR, huR, rfl, fun lt hlt => hres_sub lt ?_⟩
                            rw [mem_exactResolve]
                            refine Or.inr ⟨hsubR lt hlt, fun heq => ?_⟩
                            rw [heq, ← dagMemBool_eq_true] at hlt; rw [hlt] at hmR; cases hmR)⟩
                        (fun _ u h => by cases h; exact inv.depX iR hiR hdxR uR hgetR)
                        (fun hnw => by rw [hdep_k_val, hdxR, Bool.or_true] at hnw; cases hnw)
                    · have hmR_t : memBool ⟨p', false⟩ (st.sNodes[uR]'huR).clause = true := by
                        cases hb : memBool ⟨p', false⟩ (st.sNodes[uR]'huR).clause <;> simp_all
                      rw [hmR_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      let resC := exactResolve
                        (st.sNodes[uL]'huL).clause (st.sNodes[uR]'huR).clause p'
                      have hmemL : ⟨p', true⟩ ∈ (st.sNodes[uL]'huL).clause :=
                        (dagMemBool_eq_true _ _).mp hmL_t
                      have hmemR : ⟨p', false⟩ ∈ (st.sNodes[uR]'huR).clause :=
                        (dagMemBool_eq_true _ _).mp hmR_t
                      have hres_new : IsExactResolve
                          (st.sNodes[uL]'huL).clause (st.sNodes[uR]'huR).clause p' resC :=
                        ⟨hmemL, hmemR, fun _ => mem_exactResolve⟩
                      have hsub_new : ClauseSubset resC c' := by
                        intro lt hlt
                        apply hres_sub lt
                        rw [mem_exactResolve] at hlt ⊢
                        rcases hlt with ⟨h, hne⟩ | ⟨h, hne⟩
                        · exact Or.inl ⟨hsubL lt h, hne⟩
                        · exact Or.inr ⟨hsubR lt h, hne⟩
                      have hnt_new : IsNonTaut resC :=
                        clauseSubset_isNonTaut hsub_new (clauseRestrict_nonTaut hRestr_cl)
                      have hvalid_new := exactDAGNodesValid_push_resolve inv.valid huL huR
                        hsL_q hsR_q hres_new hnt_new
                      refine substInv_append_new hk inv (.resolveNode uL uR p' resC) hvalid_new
                        ?_ ?_ hRestr hsub_new ?_ ?_
                      · rw [List.countP_append, List.countP_singleton]
                        simp only [exactDAGNodeIsResolve, ↓reduceIte]
                        rw [countP_take_resolve_succ hk hnd_q]
                        exact Nat.add_le_add_right inv.resLe 1
                      · intro iL' iR' v' c'' heq
                        cases heq
                        exact ⟨iL, iR, p, cl, hnd_q, hiL, hiR, hgetL, hgetR⟩
                      · intro hdep
                        rw [exactNodeDependsX_push_resolve _ _ _ _ _ _ huL huR]
                        rw [hdep_k_val, Bool.or_eq_true] at hdep
                        rcases hdep with hdL | hdR
                        · rw [inv.depX iL hiL hdL uL hgetL, Bool.true_or]
                        · rw [inv.depX iR hiR hdR uR hgetR, Bool.or_true]
                      · intro hnw
                        rw [hdep_k_val, Bool.or_eq_false_iff] at hnw
                        obtain ⟨hnwL, hnwR⟩ := hnw
                        have hwL := inv.wExact iL hiL hnwL; rw [hnL, hgetL] at hwL
                        have hwR := inv.wExact iR hiR hnwR; rw [hnR, hgetR] at hwR
                        obtain ⟨_, hdwL, ⟨cL'', hLR'', heqvL⟩, _, _⟩ := hwL
                        obtain ⟨_, hdwR, ⟨cR'', hRR'', heqvR⟩, _, _⟩ := hwR
                        have hcLeq : cL'' = cL' := Option.some.inj (hLR''.symm.trans hLR)
                        have hcReq : cR'' = cR' := Option.some.inj (hRR''.symm.trans hRR)
                        refine ⟨?_, ?_⟩
                        · rw [exactNodeDependsX_push_resolve _ _ _ _ _ _ huL huR, hdwL, hdwR]; rfl
                        · have hw_inj_p := (hwpres.wClause iL hiLk hnwL cL'
                            (hnL_eq ▸ hLR)).2 ⟨p, true⟩ (hnL_eq ▸ hres.1)
                          obtain ⟨p1', hp1_inl, _, hp1_inj, _⟩ := hw_inj_p
                          have hp1_eq : p1' = p' := Sum.inl.inj (hp1_inl.symm.trans hp')
                          have hp_inj : ∀ u, ρ u = .inl p' → u = p := hp1_eq ▸ hp1_inj
                          refine clauseEquiv_resolve (hcLeq ▸ heqvL) (hcReq ▸ heqvR)
                            hsub_new (fun lt hlt => ?_)
                          obtain ⟨m, hm, hms⟩ := (mem_clauseRestrict_iff hRestr_cl lt).mp hlt
                          rcases (hres.2.2 m).mp hm with ⟨hmL_m, hneL⟩ | ⟨hmR_m, hneR⟩
                          · refine Or.inl ⟨(mem_clauseRestrict_iff hLR lt).mpr ⟨m, hmL_m, hms⟩, fun heq => ?_⟩
                            have hm_var : m.var = p := by
                              apply hp_inj
                              dsimp only [substLit] at hms
                              cases hrv : ρ m.var <;> rw [hrv] at hms
                              · have hv' := congrArg Lit.var (Sum.inl.inj hms)
                                dsimp only at hv'
                                have hpe := congrArg Lit.var heq
                                exact congrArg Sum.inl (hv'.trans hpe)
                              · cases hms
                            have hm_sign : m.sign = true := by
                              dsimp only [substLit] at hms
                              cases hrv : ρ m.var <;> rw [hrv] at hms
                              · have := congrArg Lit.sign (Sum.inl.inj hms)
                                rw [this, heq]
                              · cases hms
                            exact hneL (by
                              rcases m with ⟨mv, ms⟩
                              dsimp only at hm_var hm_sign; subst hm_var hm_sign; rfl)
                          · refine Or.inr ⟨(mem_clauseRestrict_iff hRR lt).mpr ⟨m, hmR_m, hms⟩, fun heq => ?_⟩
                            have hm_var : m.var = p := by
                              apply hp_inj
                              dsimp only [substLit] at hms
                              cases hrv : ρ m.var <;> rw [hrv] at hms
                              · have hv' := congrArg Lit.var (Sum.inl.inj hms)
                                dsimp only at hv'
                                have hpe := congrArg Lit.var heq
                                exact congrArg Sum.inl (hv'.trans hpe)
                              · cases hms
                            have hm_sign : m.sign = false := by
                              dsimp only [substLit] at hms
                              cases hrv : ρ m.var <;> rw [hrv] at hms
                              · have := congrArg Lit.sign (Sum.inl.inj hms)
                                rw [this, heq]
                              · cases hms
                            exact hneR (by
                              rcases m with ⟨mv, ms⟩
                              dsimp only at hm_var hm_sign; subst hm_var hm_sign; rfl)

/-- Inductive invariant on `substRun ρ nodes k` for any prefix `k ≤ nodes.length`. -/
theorem substRun_inv {n n' : Nat} {cnf : CNF n} {cnf' : CNF n'}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes)
    (ρ : Fin n → Sum (Fin n') Bool) (isW : Fin n → Bool) (isW' : Fin n' → Bool)
    (hwpres : SubstWPres cnf' nodes ρ isW isW') :
    ∀ k, k ≤ nodes.length → SubstInv cnf' nodes ρ isW isW' k (substRun ρ nodes k) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨rfl, rfl, (fun j hj => by cases hj), (Nat.zero_le _), (fun j hj _ _ => by cases hj),
        ⟨List.nodup_nil, (fun u hu => by cases hu), (fun u _ _ _ _ hu => by cases hu)⟩,
        (fun j hj => by cases hj), (fun j hj => by cases hj), (fun j hj => by cases hj)⟩
  | succ k ih =>
      intro hk
      have hk_lt : k < nodes.length := hk
      have inv := ih (Nat.le_of_lt hk_lt)
      dsimp only [substRun]
      rw [List.getElem?_eq_getElem hk_lt]
      exact substStep_inv hv hwpres hk_lt inv

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have hx_ys : x ∈ ys := hsub x List.mem_cons_self
      have hsub' : ∀ y ∈ xs, y ∈ ys.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun heq => by rw [← heq] at hnd; exact hnd.1 hy)).mpr
          (hsub y (List.mem_cons_of_mem _ hy))
      have hlen := nodup_length_le_of_subset hnd.2 hsub'
      have h_er := List.length_erase_of_mem hx_ys
      have hy_pos : 0 < ys.length := List.length_pos_of_mem hx_ys
      simp only [List.length_cons]
      omega

private theorem range_succ_map_eq :
    ∀ k, List.range (k + 1) = 0 :: (List.range k).map Nat.succ
  | 0 => rfl
  | k + 1 => by
      have ih := range_succ_map_eq k
      rw [List.range_succ (n := k + 1)]
      nth_rw 1 [ih]
      rw [List.range_succ (n := k)]
      simp

private theorem countP_eq_filter_range_cons {α : Type} (p : α → Bool) (x : α) (xs ls : List α)
    (hls : ls = x :: xs) :
    ((List.range ls.length).filter
        (fun i => match ls[i]? with | some y => p y | none => false)).length =
      ((List.range xs.length).filter
        (fun i => match xs[i]? with | some y => p y | none => false)).length +
        (if p x then 1 else 0) := by
  have hlen : ls.length = xs.length + 1 := by rw [hls, List.length_cons]
  have h0 : ls[0]? = some x := by rw [hls]; rfl
  have htail_fn : ∀ i, ls[i + 1]? = xs[i]? := fun i => by rw [hls]; rfl
  rw [hlen, range_succ_map_eq xs.length, List.filter_cons]
  rw [h0]
  have htail : ((List.range xs.length).map Nat.succ).filter
      (fun i => match ls[i]? with | some y => p y | none => false) =
      ((List.range xs.length).filter
        (fun i => match xs[i]? with | some y => p y | none => false)).map Nat.succ := by
    have hfn : (fun i => match ls[i]? with | some y => p y | none => false) ∘ Nat.succ =
        (fun i => match xs[i]? with | some y => p y | none => false) :=
      funext fun i => by simp only [Function.comp_apply, htail_fn i]
    rw [List.filter_map, hfn]
  cases hpx : p x with
  | false =>
      simp only [hpx, Bool.false_eq_true, ↓reduceIte, htail, List.length_map, Nat.add_zero]
  | true =>
      simp only [hpx, ↓reduceIte, List.length_cons, htail, List.length_map]

private theorem countP_eq_filter_range_length {α : Type} (p : α → Bool) :
    ∀ (xs : List α),
      xs.countP p = ((List.range xs.length).filter
        (fun i => match xs[i]? with | some x => p x | none => false)).length
  | [] => rfl
  | x :: xs => by
      rw [List.countP_cons, countP_eq_filter_range_cons p x xs (x :: xs) rfl,
        countP_eq_filter_range_length p xs]

/-- Injective map from `p`-filtered indices of `xs` into `q`-filtered indices of `ys` bounds `countP`. -/
theorem dagCountP_le_of_fin_inj {α β : Type} (p : α → Bool) (q : β → Bool)
    (xs : List α) (ys : List β) (f : Nat → Nat)
    (hf_lt : ∀ u, (hu : u < xs.length) → p (xs[u]'hu) = true → f u < ys.length)
    (hf_q : ∀ u, (hu : u < xs.length) → (hp : p (xs[u]'hu) = true) →
      q (ys[f u]'(hf_lt u hu hp)) = true)
    (hf_inj : ∀ u₁ u₂, (hu₁ : u₁ < xs.length) → (hu₂ : u₂ < xs.length) →
      p (xs[u₁]'hu₁) = true → p (xs[u₂]'hu₂) = true → f u₁ = f u₂ → u₁ = u₂) :
    xs.countP p ≤ ys.countP q := by
  rw [countP_eq_filter_range_length p xs, countP_eq_filter_range_length q ys]
  let lx := (List.range xs.length).filter
    (fun i => match xs[i]? with | some x => p x | none => false)
  let ly := (List.range ys.length).filter
    (fun j => match ys[j]? with | some y => q y | none => false)
  have hlx_nd : lx.Nodup := List.nodup_range.filter _
  let imgs : List Nat := lx.map f
  have himgs_nd : imgs.Nodup := by
    dsimp only [imgs]
    rw [List.nodup_map_iff_inj_on hlx_nd]
    intro a ha b hb heq
    rw [List.mem_filter, List.mem_range] at ha hb
    have ha_p : p (xs[a]'ha.1) = true := by
      have hm := ha.2; rw [List.getElem?_eq_getElem ha.1] at hm
      exact of_decide_eq_true (by simpa using hm)
    have hb_p : p (xs[b]'hb.1) = true := by
      have hm := hb.2; rw [List.getElem?_eq_getElem hb.1] at hm
      exact of_decide_eq_true (by simpa using hm)
    exact hf_inj a b ha.1 hb.1 ha_p hb_p heq
  have hsub : ∀ z ∈ imgs, z ∈ ly := by
    intro z hz
    dsimp only [imgs] at hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    rw [List.mem_filter, List.mem_range] at ha
    have ha_p : p (xs[a]'ha.1) = true := by
      have hm := ha.2; rw [List.getElem?_eq_getElem ha.1] at hm
      exact of_decide_eq_true (by simpa using hm)
    have hlt := hf_lt a ha.1 ha_p
    have hq := hf_q a ha.1 ha_p
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩
    rw [List.getElem?_eq_getElem hlt]; exact hq
  have hle := nodup_length_le_of_subset himgs_nd hsub
  simp only [imgs, List.length_map] at hle
  exact hle

/-- Clause contains strictly one positive literal and one negative literal over distinct vars. -/
def IsOnePosOneNeg {n : Nat} (c : Clause n) : Prop :=
  ∃ p q : Fin n, p ≠ q ∧ ∀ lt : Lit n, lt ∈ c ↔ (lt = ⟨p, true⟩ ∨ lt = ⟨q, false⟩)

private theorem exactResolve_onePosOneNeg {n : Nat} {c₁ c₂ c : Clause n} {v : Fin n}
    (h1 : IsOnePosOneNeg c₁) (h2 : IsOnePosOneNeg c₂)
    (hres : IsExactResolve c₁ c₂ v c) (hnt : IsNonTaut c) :
    IsOnePosOneNeg c ∧ ¬ IsMergePremises c₁ c₂ v := by
  obtain ⟨p₁, q₁, hne1, hiff1⟩ := h1
  obtain ⟨p₂, q₂, hne2, hiff2⟩ := h2
  have hp1_eq : p₁ = v := by
    rcases (hiff1 ⟨v, true⟩).mp hres.1 with h | h
    · exact (congrArg Lit.var h).symm
    · have := congrArg Lit.sign h; cases this
  have hq2_eq : q₂ = v := by
    rcases (hiff2 ⟨v, false⟩).mp hres.2.1 with h | h
    · have := congrArg Lit.sign h; cases this
    · exact (congrArg Lit.var h).symm
  rw [hp1_eq] at hne1 hiff1
  rw [hq2_eq] at hne2 hiff2
  have hno_merge : ¬ IsMergePremises c₁ c₂ v := by
    rintro ⟨lt, hl1, hl2, hneT, hneF⟩
    rcases (hiff1 lt).mp hl1 with heq1 | heq1
    · exact hneT heq1
    · rcases (hiff2 lt).mp hl2 with heq2 | heq2
      · rw [heq1] at heq2; cases heq2
      · exact hneF heq2
  have hc_pos : ⟨p₂, true⟩ ∈ c := by
    refine (hres.2.2 ⟨p₂, true⟩).mpr (Or.inr ⟨(hiff2 ⟨p₂, true⟩).mpr (Or.inl rfl), fun h => ?_⟩)
    cases h
  have hc_neg : ⟨q₁, false⟩ ∈ c := by
    refine (hres.2.2 ⟨q₁, false⟩).mpr (Or.inl ⟨(hiff1 ⟨q₁, false⟩).mpr (Or.inr rfl), fun h => ?_⟩)
    cases h
  have hp2_ne_q1 : p₂ ≠ q₁ := fun heq => hnt ⟨⟨p₂, true⟩, hc_pos, by rw [heq]; exact hc_neg⟩
  refine ⟨⟨p₂, q₁, hp2_ne_q1, fun lt => ⟨fun hlt => ?_, fun h => ?_⟩⟩, hno_merge⟩
  · rcases (hres.2.2 lt).mp hlt with ⟨hl1, hneT⟩ | ⟨hl2, hneF⟩
    · rcases (hiff1 lt).mp hl1 with heq | heq
      · exact absurd heq hneT
      · exact Or.inr heq
    · rcases (hiff2 lt).mp hl2 with heq | heq
      · exact Or.inl heq
      · exact absurd heq hneF
  · rcases h with rfl | rfl
    · exact hc_pos
    · exact hc_neg

/-- **`[VLFK23, Lemma 5.3]`:** If every `W`-axiom in a valid `ExactDAGNode` list satisfies
`IsOnePosOneNeg`, then every node `j` that depends only on `W`-axioms satisfies `IsOnePosOneNeg`
and is neither a merge nor has any merge ancestor. -/
theorem lemma_5_3_wOnly_nonMerge {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) (isW : Fin n → Bool)
    (hw_ax : ∀ j, (hj : j < nodes.length) → ∀ c, nodes[j]? = some (.axiomNode c) →
      isWClauseBool isW c = true → IsOnePosOneNeg c) :
    (∀ j, (hj : j < nodes.length) → exactNodeDependsX isW nodes j = false →
      IsOnePosOneNeg (nodes[j]'hj).clause ∧ ¬ exactNodeIsMerge nodes (nodes[j]'hj)) ∧
    (∀ a j, ExactDAGAncestor nodes a j → exactNodeDependsX isW nodes j = false →
      exactNodeDependsX isW nodes a = false) := by
  have hanc : ∀ a j, ExactDAGAncestor nodes a j → exactNodeDependsX isW nodes j = false →
      exactNodeDependsX isW nodes a = false := by
    intro a j ha
    induction ha with
    | refl _ => exact fun h => h
    | @stepL iL iR j' v c hj' hnd _ ih =>
        intro hnw
        have hs := hv j' hj'
        have hj'_eq : nodes[j'] = .resolveNode iL iR v c :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hj', hnd])
        rw [hj'_eq] at hs
        rw [exactNodeDependsX_resolve isW nodes hnd hs.1 hs.2.1, Bool.or_eq_false_iff] at hnw
        exact ih hnw.1
    | @stepR iL iR j' v c hj' hnd _ ih =>
        intro hnw
        have hs := hv j' hj'
        have hj'_eq : nodes[j'] = .resolveNode iL iR v c :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hj', hnd])
        rw [hj'_eq] at hs
        rw [exactNodeDependsX_resolve isW nodes hnd hs.1 hs.2.1, Bool.or_eq_false_iff] at hnw
        exact ih hnw.2
  refine ⟨?_, hanc⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj hnw
      have hs := hv j hj
      cases hnd : nodes[j] with
      | axiomNode c =>
          have hj_q : nodes[j]? = some (.axiomNode c) := by
            rw [List.getElem?_eq_getElem hj, hnd]
          rw [exactNodeDependsX_axiom isW nodes hj_q] at hnw
          have hw : isWClauseBool isW c = true := by
            cases hb : isWClauseBool isW c <;> simp_all
          exact ⟨hw_ax j hj c hj_q hw, fun hm => hm⟩
      | resolveNode iL iR v c =>
          have hj_q : nodes[j]? = some (.resolveNode iL iR v c) := by
            rw [List.getElem?_eq_getElem hj, hnd]
          rw [hnd] at hs
          obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, hnt⟩ := hs
          rw [exactNodeDependsX_resolve isW nodes hj_q hiL hiR, Bool.or_eq_false_iff] at hnw
          have hiLj : iL < nodes.length := Nat.lt_trans hiL hj
          have hiRj : iR < nodes.length := Nat.lt_trans hiR hj
          have hnL_eq : nodes[iL]'hiLj = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiLj, hnL])
          have hnR_eq : nodes[iR]'hiRj = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiRj, hnR])
          have h1 := (ih iL hiL hiLj hnw.1).1
          have h2 := (ih iR hiR hiRj hnw.2).1
          rw [hnL_eq] at h1; rw [hnR_eq] at h2
          obtain ⟨hres1, hnm⟩ := exactResolve_onePosOneNeg h1 h2 hres hnt
          refine ⟨hres1, fun ⟨nL', nR', hnL', hnR', hmp⟩ => ?_⟩
          rw [hnL] at hnL'; rw [hnR] at hnR'
          cases hnL'; cases hnR'
          exact hnm hmp

/-- Derived nodes (`resolveNode`) depending solely on `W`-axioms (`IsOnePosOneNeg`) cannot be
reused in any `ExactGeneralRMADAG` (`exactDAGOutdegree ≤ 1`). -/
theorem lemma_5_3_wOnly_outdegree_le_one {n : Nat} {cnf : CNF n}
    (π : ExactGeneralRMADAG cnf) (isW : Fin n → Bool)
    (hw_ax : ∀ j, (hj : j < π.nodes.length) → ∀ c, π.nodes[j]? = some (.axiomNode c) →
      isWClauseBool isW c = true → IsOnePosOneNeg c) :
    ∀ j, (hj : j < π.nodes.length) → exactNodeDependsX isW π.nodes j = false →
      (∃ iL iR v c, π.nodes[j] = .resolveNode iL iR v c) →
      exactDAGOutdegree π.nodes j ≤ 1 := by
  obtain ⟨hnonm, hanc⟩ := lemma_5_3_wOnly_nonMerge π.valid isW hw_ax
  intro j hj hnw hres
  by_contra hgt
  have hge : 2 ≤ exactDAGOutdegree π.nodes j := by omega
  obtain ⟨m, ha, nd, hm_q, hm_merge⟩ := π.reused_has_merge_ancestor j hj hres hge
  have hm_nw : exactNodeDependsX isW π.nodes m = false := hanc m j ha hnw
  have hm_lt : m < π.nodes.length := by
    have hm_le := (exactDAGAncestor_le (fun u hu => by
      have hsu := π.valid u hu
      cases hnd : π.nodes[u] with
      | axiomNode _ => trivial
      | resolveNode _ _ _ _ => rw [hnd] at hsu; exact ⟨hsu.1, hsu.2.1⟩) ha).1
    exact Nat.lt_of_le_of_lt hm_le hj
  have hnd_eq : π.nodes[m]'hm_lt = nd :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem hm_lt, hm_q])
  exact (hnonm m hm_lt hm_nw).2 (hnd_eq ▸ hm_merge)

/-- Counts ancestors of `target` in `nodes` strictly below index `u`. -/
def pruneRemap {n : Nat} (nodes : List (ExactDAGNode n)) (target u : Nat) : Nat :=
  ((List.range u).filter (fun z => exactNodeIsAncestor nodes z target)).length

/-- Step recurrence for `pruneRemap` on `u + 1`. -/
theorem pruneRemap_succ {n : Nat} (nodes : List (ExactDAGNode n)) (target u : Nat) :
    pruneRemap nodes target (u + 1) =
      pruneRemap nodes target u + if exactNodeIsAncestor nodes u target then 1 else 0 := by
  unfold pruneRemap
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : exactNodeIsAncestor nodes u target <;> simp [h]

/-- Monotonicity of `pruneRemap` with respect to index ordering. -/
theorem pruneRemap_mono {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat)
    {u₁ u₂ : Nat} (hle : u₁ ≤ u₂) :
    pruneRemap nodes target u₁ ≤ pruneRemap nodes target u₂ := by
  induction u₂ with
  | zero =>
      have heq : u₁ = 0 := by omega
      rw [heq]
  | succ u₂ ih =>
      by_cases hlt : u₁ ≤ u₂
      · exact Nat.le_trans (ih hlt) (by rw [pruneRemap_succ]; omega)
      · have heq : u₁ = u₂ + 1 := by omega
        rw [heq]

/-- Strict monotonicity of `pruneRemap` at ancestor indices `u₁ < u₂`. -/
theorem pruneRemap_lt_of_ancestor {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat)
    {u₁ u₂ : Nat} (hlt : u₁ < u₂) (ha : exactNodeIsAncestor nodes u₁ target = true) :
    pruneRemap nodes target u₁ < pruneRemap nodes target u₂ := by
  have h1 : pruneRemap nodes target (u₁ + 1) = pruneRemap nodes target u₁ + 1 := by
    rw [pruneRemap_succ, ha]; rfl
  have hle := pruneRemap_mono nodes target (Nat.succ_le_of_lt hlt)
  rw [Nat.succ_eq_add_one] at hle
  omega

/-- Injectivity of `pruneRemap` on ancestors of `target`. -/
theorem pruneRemap_inj {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat)
    {u₁ u₂ : Nat} (ha₁ : exactNodeIsAncestor nodes u₁ target = true)
    (ha₂ : exactNodeIsAncestor nodes u₂ target = true)
    (heq : pruneRemap nodes target u₁ = pruneRemap nodes target u₂) : u₁ = u₂ := by
  by_cases hlt1 : u₁ < u₂
  · exact absurd heq (Nat.ne_of_lt (pruneRemap_lt_of_ancestor nodes target hlt1 ha₁))
  · by_cases hlt2 : u₂ < u₁
    · exact absurd heq.symm (Nat.ne_of_lt (pruneRemap_lt_of_ancestor nodes target hlt2 ha₂))
    · omega

/-- Remap premise indices of a single `ExactDAGNode` using `pruneRemap`. -/
def pruneNode {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat) :
    ExactDAGNode n → ExactDAGNode n
  | .axiomNode c => .axiomNode c
  | .resolveNode iL iR v c =>
      .resolveNode (pruneRemap nodes target iL) (pruneRemap nodes target iR) v c

/-- Prefix construction for `exactDAGPruneToAncestors` over the first `k` nodes. -/
def prunePrefix {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat) :
    Nat → List (ExactDAGNode n)
  | 0 => []
  | k + 1 =>
      if exactNodeIsAncestor nodes k target then
        prunePrefix nodes target k ++
          [match nodes[k]? with | some nd => pruneNode nodes target nd | none => .axiomNode []]
      else prunePrefix nodes target k

/-- Prune an `ExactDAGNode` list down to the ancestors of `target`, remapping indices tightly. -/
def exactDAGPruneToAncestors {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat) :
    List (ExactDAGNode n) :=
  prunePrefix nodes target (target + 1)

/-- Length of `prunePrefix nodes target k` equals `pruneRemap nodes target k`. -/
theorem prunePrefix_length {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat) :
    ∀ k, (prunePrefix nodes target k).length = pruneRemap nodes target k
  | 0 => rfl
  | k + 1 => by
      dsimp only [prunePrefix]
      rw [pruneRemap_succ]
      cases h : exactNodeIsAncestor nodes k target <;>
        simp [prunePrefix_length nodes target k]

/-- Index lookup inside `prunePrefix` at remapped ancestor positions. -/
theorem prunePrefix_getElem? {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat) :
    ∀ k u, k ≤ nodes.length → u < k → exactNodeIsAncestor nodes u target = true →
      let pk := prunePrefix nodes target k
      pk[pruneRemap nodes target u]? = nodes[u]?.map (pruneNode nodes target)
  | 0, _, _, hu, _ => by cases hu
  | k + 1, u, hk, hu, ha => by
      dsimp only [prunePrefix]
      by_cases hlt : u < k
      · have ih := prunePrefix_getElem? nodes target k u (Nat.le_of_lt hk) hlt ha
        have hlen_lt : pruneRemap nodes target u < (prunePrefix nodes target k).length := by
          rw [prunePrefix_length]; exact pruneRemap_lt_of_ancestor nodes target hlt ha
        cases hk_a : exactNodeIsAncestor nodes k target with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        | true =>
            simp only [↓reduceIte]
            rw [List.getElem?_append_left hlen_lt]; exact ih
      · have hueq : u = k := by omega
        subst hueq
        simp only [ha, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [prunePrefix_length]), prunePrefix_length, Nat.sub_self]
        rw [List.getElem?_eq_getElem hk]; simp

/-- Validity, resolution-count, length, and X-dependency specification for `prunePrefix`. -/
theorem prunePrefix_spec {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) (isW : Fin n → Bool) (target : Nat) :
    ∀ k, k ≤ nodes.length →
      exactDAGNodesValid cnf (prunePrefix nodes target k) ∧
      (prunePrefix nodes target k).countP exactDAGNodeIsResolve ≤
        (nodes.take k).countP exactDAGNodeIsResolve ∧
      (prunePrefix nodes target k).length ≤ k ∧
      (∀ u, (hu : u < k) → exactNodeIsAncestor nodes u target = true →
        exactNodeDependsX isW (prunePrefix nodes target k) (pruneRemap nodes target u) =
          exactNodeDependsX isW nodes u) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨(fun j hj => by cases hj), Nat.zero_le _, Nat.zero_le _, fun u hu => by cases hu⟩
  | succ k ih =>
      intro hk
      have hk_lt : k < nodes.length := hk
      obtain ⟨hval, hres, hlen, hdep⟩ := ih (Nat.le_of_lt hk_lt)
      dsimp only [prunePrefix]
      cases ha : exactNodeIsAncestor nodes k target with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hval, Nat.le_trans hres (countP_mono_take_succ _ hk_lt), Nat.le_succ_of_le hlen,
            fun u hu hua => ?_⟩
          have hne : u ≠ k := fun heq => by rw [heq, ha] at hua; cases hua
          exact hdep u (by omega) hua
      | true =>
          simp only [↓reduceIte]
          rw [List.getElem?_eq_getElem hk_lt]
          dsimp only
          let pnd := pruneNode nodes target (nodes[k]'hk_lt)
          let pk := prunePrefix nodes target k
          have hpnd_spec :
              exactDAGNodesValid cnf (pk ++ [pnd]) ∧
              (pk ++ [pnd]).countP exactDAGNodeIsResolve ≤
                (nodes.take (k + 1)).countP exactDAGNodeIsResolve ∧
              exactNodeDependsX isW (pk ++ [pnd]) (pruneRemap nodes target k) =
                exactNodeDependsX isW nodes k := by
            have hsk := hv k hk_lt
            cases hnd : nodes[k] with
            | axiomNode c =>
                have hnd_q : nodes[k]? = some (.axiomNode c) := by
                  rw [List.getElem?_eq_getElem hk_lt, hnd]
                rw [hnd] at hsk
                have hpnd_eq : pnd = .axiomNode c := by dsimp only [pnd]; rw [hnd]; rfl
                rw [hpnd_eq]
                refine ⟨exactDAGNodesValid_push_axiom hval hsk.1 hsk.2, ?_, ?_⟩
                · rw [List.countP_append, List.countP_singleton]
                  change pk.countP exactDAGNodeIsResolve + 0 ≤ _
                  rw [Nat.add_zero]
                  exact Nat.le_trans hres (countP_mono_take_succ _ hk_lt)
                · rw [← prunePrefix_length nodes target k, exactNodeDependsX_push_axiom,
                    exactNodeDependsX_axiom isW nodes hnd_q]
            | resolveNode iL iR v c =>
                have hnd_q : nodes[k]? = some (.resolveNode iL iR v c) := by
                  rw [List.getElem?_eq_getElem hk_lt, hnd]
                rw [hnd] at hsk
                obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres_r, hnt⟩ := hsk
                have htarget_anc : ExactDAGAncestor nodes k target :=
                  (exactNodeIsAncestor_iff hv k target).mp ha
                have haL : exactNodeIsAncestor nodes iL target = true :=
                  (exactNodeIsAncestor_iff hv iL target).mpr
                    (exactDAGAncestor_trans (.stepL hk_lt hnd_q (.refl iL (Nat.lt_trans hiL hk_lt)))
                      htarget_anc)
                have haR : exactNodeIsAncestor nodes iR target = true :=
                  (exactNodeIsAncestor_iff hv iR target).mpr
                    (exactDAGAncestor_trans (.stepR hk_lt hnd_q (.refl iR (Nat.lt_trans hiR hk_lt)))
                      htarget_anc)
                have hL_lt : pruneRemap nodes target iL < pk.length := by
                  dsimp only [pk]; rw [prunePrefix_length]
                  exact pruneRemap_lt_of_ancestor nodes target hiL haL
                have hR_lt : pruneRemap nodes target iR < pk.length := by
                  dsimp only [pk]; rw [prunePrefix_length]
                  exact pruneRemap_lt_of_ancestor nodes target hiR haR
                have hpkL : pk[pruneRemap nodes target iL]? = some (pruneNode nodes target nL) := by
                  rw [prunePrefix_getElem? nodes target k iL (Nat.le_of_lt hk_lt) hiL haL, hnL]; rfl
                have hpkR : pk[pruneRemap nodes target iR]? = some (pruneNode nodes target nR) := by
                  rw [prunePrefix_getElem? nodes target k iR (Nat.le_of_lt hk_lt) hiR haR, hnR]; rfl
                have hclL : (pruneNode nodes target nL).clause = nL.clause := by
                  cases nL <;> rfl
                have hclR : (pruneNode nodes target nR).clause = nR.clause := by
                  cases nR <;> rfl
                have hres_p : IsExactResolve (pruneNode nodes target nL).clause
                    (pruneNode nodes target nR).clause v c := by
                  rw [hclL, hclR]; exact hres_r
                have hpnd_eq : pnd = .resolveNode (pruneRemap nodes target iL)
                    (pruneRemap nodes target iR) v c := by dsimp only [pnd]; rw [hnd]; rfl
                rw [hpnd_eq]
                refine ⟨exactDAGNodesValid_push_resolve hval hL_lt hR_lt hpkL hpkR hres_p hnt, ?_, ?_⟩
                · rw [List.countP_append, List.countP_singleton]
                  simp only [exactDAGNodeIsResolve, ↓reduceIte]
                  rw [countP_take_resolve_succ hk_lt hnd_q]
                  exact Nat.add_le_add_right hres 1
                · rw [← prunePrefix_length nodes target k,
                    exactNodeDependsX_push_resolve isW pk _ _ v c hL_lt hR_lt,
                    hdep iL hiL haL, hdep iR hiR haR,
                    exactNodeDependsX_resolve isW nodes hnd_q hiL hiR]
          refine ⟨hpnd_spec.1, hpnd_spec.2.1, ?_, fun u hu hua => ?_⟩
          · rw [List.length_append, List.length_singleton]; exact Nat.add_le_add_right hlen 1
          · by_cases hlt : u < k
            · have hrem_lt : pruneRemap nodes target u < pk.length := by
                dsimp only [pk]; rw [prunePrefix_length]
                exact pruneRemap_lt_of_ancestor nodes target hlt hua
              rw [exactNodeDependsX_push isW pk pnd hrem_lt]
              exact hdep u hlt hua
            · have hueq : u = k := by omega
              subst hueq; exact hpnd_spec.2.2

/-- Every valid index in `prunePrefix` arises as `pruneRemap` of some ancestor `< k`. -/
theorem prunePrefix_mem_exists {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat) :
    ∀ k u', u' < (prunePrefix nodes target k).length →
      ∃ u < k, exactNodeIsAncestor nodes u target = true ∧ u' = pruneRemap nodes target u
  | 0, u', hu' => by cases hu'
  | k + 1, u', hu' => by
      dsimp only [prunePrefix] at hu'
      cases ha : exactNodeIsAncestor nodes k target with
      | false =>
          rw [ha] at hu'; simp only [Bool.false_eq_true, ↓reduceIte] at hu'
          obtain ⟨u, hu, hua, rfl⟩ := prunePrefix_mem_exists nodes target k u' hu'
          exact ⟨u, Nat.lt_succ_of_lt hu, hua, rfl⟩
      | true =>
          rw [ha] at hu'; simp only [↓reduceIte, List.length_append, List.length_singleton] at hu'
          by_cases hlt : u' < (prunePrefix nodes target k).length
          · obtain ⟨u, hu, hua, rfl⟩ := prunePrefix_mem_exists nodes target k u' hlt
            exact ⟨u, Nat.lt_succ_of_lt hu, hua, rfl⟩
          · have hueq : u' = pruneRemap nodes target k := by
              rw [prunePrefix_length] at hlt hu'; omega
            exact ⟨k, Nat.lt_succ_self k, ha, hueq⟩

/-- Ancestor relations in `nodes` below `target` push forward into `exactDAGPruneToAncestors`. -/
theorem exactDAGPrune_ancestor_forward {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes) (target : Nat)
    (ht : target < nodes.length) {a j : Nat} (ha : ExactDAGAncestor nodes a j)
    (hj_t : exactNodeIsAncestor nodes j target = true) :
    ExactDAGAncestor (exactDAGPruneToAncestors nodes target)
      (pruneRemap nodes target a) (pruneRemap nodes target j) := by
  have hj_le : j ≤ target := (exactDAGAncestor_le (fun u hu => by
    have hsu := hv u hu
    cases hnd : nodes[u] with
    | axiomNode _ => trivial
    | resolveNode _ _ _ _ => rw [hnd] at hsu; exact ⟨hsu.1, hsu.2.1⟩)
      ((exactNodeIsAncestor_iff hv j target).mp hj_t)).1
  revert hj_t hj_le
  induction ha with
  | refl _ =>
      intro hj_t hj_le
      have hlen_lt : pruneRemap nodes target a < (exactDAGPruneToAncestors nodes target).length := by
        unfold exactDAGPruneToAncestors
        rw [prunePrefix_length]
        exact pruneRemap_lt_of_ancestor nodes target (Nat.lt_succ_of_le hj_le) hj_t
      exact .refl _ hlen_lt
  | @stepL iL iR j' v c hj' hnd haL ih =>
      intro hj'_t hj'_le
      have hj'_anc : ExactDAGAncestor nodes j' target :=
        (exactNodeIsAncestor_iff hv j' target).mp hj'_t
      have hiL_t : exactNodeIsAncestor nodes iL target = true :=
        (exactNodeIsAncestor_iff hv iL target).mpr
          (exactDAGAncestor_trans (.stepL hj' hnd (.refl iL (by
            have hs := hv j' hj'
            have hnd_e : nodes[j'] = .resolveNode iL iR v c :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hj', hnd])
            rw [hnd_e] at hs; exact Nat.lt_trans hs.1 hj'))) hj'_anc)
      have hs := hv j' hj'
      have hnd_e : nodes[j'] = .resolveNode iL iR v c :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hj', hnd])
      rw [hnd_e] at hs
      have hiL_le : iL ≤ target := Nat.le_trans (Nat.le_of_lt hs.1) hj'_le
      let pd := exactDAGPruneToAncestors nodes target
      have hrem_lt : pruneRemap nodes target j' < pd.length := by
        dsimp only [pd, exactDAGPruneToAncestors]; rw [prunePrefix_length]
        exact pruneRemap_lt_of_ancestor nodes target (Nat.lt_succ_of_le hj'_le) hj'_t
      have hget : pd[pruneRemap nodes target j']? =
          some (.resolveNode (pruneRemap nodes target iL) (pruneRemap nodes target iR) v c) := by
        dsimp only [pd, exactDAGPruneToAncestors]
        rw [prunePrefix_getElem? nodes target (target + 1) j' ht (Nat.lt_succ_of_le hj'_le) hj'_t,
          hnd]; rfl
      exact .stepL hrem_lt hget (ih hiL_t hiL_le)
  | @stepR iL iR j' v c hj' hnd haR ih =>
      intro hj'_t hj'_le
      have hj'_anc : ExactDAGAncestor nodes j' target :=
        (exactNodeIsAncestor_iff hv j' target).mp hj'_t
      have hs := hv j' hj'
      have hnd_e : nodes[j'] = .resolveNode iL iR v c :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hj', hnd])
      rw [hnd_e] at hs
      have hiR_t : exactNodeIsAncestor nodes iR target = true :=
        (exactNodeIsAncestor_iff hv iR target).mpr
          (exactDAGAncestor_trans (.stepR hj' hnd (.refl iR (Nat.lt_trans hs.2.1 hj'))) hj'_anc)
      have hiR_le : iR ≤ target := Nat.le_trans (Nat.le_of_lt hs.2.1) hj'_le
      let pd := exactDAGPruneToAncestors nodes target
      have hrem_lt : pruneRemap nodes target j' < pd.length := by
        dsimp only [pd, exactDAGPruneToAncestors]; rw [prunePrefix_length]
        exact pruneRemap_lt_of_ancestor nodes target (Nat.lt_succ_of_le hj'_le) hj'_t
      have hget : pd[pruneRemap nodes target j']? =
          some (.resolveNode (pruneRemap nodes target iL) (pruneRemap nodes target iR) v c) := by
        dsimp only [pd, exactDAGPruneToAncestors]
        rw [prunePrefix_getElem? nodes target (target + 1) j' ht (Nat.lt_succ_of_le hj'_le) hj'_t,
          hnd]; rfl
      exact .stepR hrem_lt hget (ih hiR_t hiR_le)

/-- Outdegrees in `prunePrefix` are bounded by outdegrees in the corresponding prefix of `nodes`. -/
theorem prunePrefix_outdegree {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes) (isW : Fin n → Bool)
    (target : Nat) :
    ∀ k, k ≤ nodes.length → ∀ u, u < k → exactNodeIsAncestor nodes u target = true →
      exactDAGOutdegree (prunePrefix nodes target k) (pruneRemap nodes target u) ≤
        exactDAGOutdegree (nodes.take k) u
  | 0, _, _, hu, _ => by cases hu
  | k + 1, hk, u, hu, hua => by
      have hk_lt : k < nodes.length := hk
      dsimp only [prunePrefix]
      cases hka : exactNodeIsAncestor nodes k target with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : u ≠ k := fun heq => by rw [heq, hka] at hua; cases hua
          exact Nat.le_trans (prunePrefix_outdegree hv isW target k (Nat.le_of_lt hk_lt) u (by omega) hua)
            (countP_mono_take_succ _ hk_lt)
      | true =>
          simp only [↓reduceIte]
          by_cases hlt : u < k
          · have ih := prunePrefix_outdegree hv isW target k (Nat.le_of_lt hk_lt) u hlt hua
            have heq_tk : nodes.take (k + 1) = nodes.take k ++ [nodes[k]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; rfl
            rw [List.getElem?_eq_getElem hk_lt, heq_tk]
            dsimp only
            cases hnd : nodes[k] with
            | axiomNode c =>
                dsimp only [pruneNode]
                rw [exactDAGOutdegree_push_axiom, exactDAGOutdegree_push_axiom]; exact ih
            | resolveNode iL iR v c =>
                have hnd_q : nodes[k]? = some (.resolveNode iL iR v c) := by
                  rw [List.getElem?_eq_getElem hk_lt, hnd]
                have hsk := hv k hk_lt; rw [hnd] at hsk
                have hkt := (exactNodeIsAncestor_iff hv k target).mp hka
                have haL : exactNodeIsAncestor nodes iL target = true :=
                  (exactNodeIsAncestor_iff hv iL target).mpr
                    (exactDAGAncestor_trans (.stepL hk_lt hnd_q (.refl iL (Nat.lt_trans hsk.1 hk_lt))) hkt)
                have haR : exactNodeIsAncestor nodes iR target = true :=
                  (exactNodeIsAncestor_iff hv iR target).mpr
                    (exactDAGAncestor_trans (.stepR hk_lt hnd_q (.refl iR (Nat.lt_trans hsk.2.1 hk_lt))) hkt)
                dsimp only [pruneNode]
                rw [exactDAGOutdegree_push_resolve, exactDAGOutdegree_push_resolve]
                have hL_iff : (pruneRemap nodes target iL = pruneRemap nodes target u) ↔ (iL = u) :=
                  ⟨fun heq => pruneRemap_inj nodes target haL hua heq, fun heq => heq ▸ rfl⟩
                have hR_iff : (pruneRemap nodes target iR = pruneRemap nodes target u) ↔ (iR = u) :=
                  ⟨fun heq => pruneRemap_inj nodes target haR hua heq, fun heq => heq ▸ rfl⟩
                have hdecL : decide (pruneRemap nodes target iL = pruneRemap nodes target u) =
                    decide (iL = u) := decide_eq_decide.mpr hL_iff
                have hdecR : decide (pruneRemap nodes target iR = pruneRemap nodes target u) =
                    decide (iR = u) := decide_eq_decide.mpr hR_iff
                rw [hdecL, hdecR]
                exact Nat.add_le_add_right ih _
          · have hueq : u = k := by omega
            subst hueq
            have hval := (prunePrefix_spec hv isW target (u + 1) hk).1
            have hzero : exactDAGOutdegree (prunePrefix nodes target (u + 1))
                (pruneRemap nodes target u) = 0 := by
              unfold exactDAGOutdegree
              rw [List.countP_eq_zero]
              intro nd hnd
              obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hnd
              have hsj := hval j hj
              rw [hjeq] at hsj
              cases nd with
              | axiomNode _ => simp
              | resolveNode iL' iR' _ _ =>
                  have hlt_j : j ≤ pruneRemap nodes target u := by
                    simp only [prunePrefix_length, pruneRemap_succ, hka, ↓reduceIte] at hj; omega
                  have h1 : iL' < pruneRemap nodes target u := Nat.lt_of_lt_of_le hsj.1 hlt_j
                  have h2 : iR' < pruneRemap nodes target u := Nat.lt_of_lt_of_le hsj.2.1 hlt_j
                  simp [Nat.ne_of_lt h1, Nat.ne_of_lt h2]
            rw [List.getElem?_eq_getElem hk_lt]
            change exactDAGOutdegree
                (prunePrefix nodes target u ++ [pruneNode nodes target (nodes[u]'hk_lt)])
                (pruneRemap nodes target u) ≤
              exactDAGOutdegree (nodes.take (u + 1)) u
            have heq_p : prunePrefix nodes target u ++
                [pruneNode nodes target (nodes[u]'hk_lt)] = prunePrefix nodes target (u + 1) := by
              dsimp only [prunePrefix]; rw [hka]; simp only [↓reduceIte, List.getElem?_eq_getElem hk_lt]
            rw [heq_p, hzero]
            exact Nat.zero_le _

private theorem substStep_prefix_keep {n' : Nat} (st : SubstState n') (e : Option Nat) :
    let st' : SubstState n' := { st with idxMap := st.idxMap ++ [e] }
    st.sNodes.length ≤ st'.sNodes.length ∧ st.emitOrig.length ≤ st'.emitOrig.length ∧
    st.idxMap.length ≤ st'.idxMap.length ∧
    (∀ u < st.sNodes.length, st'.sNodes[u]? = st.sNodes[u]?) ∧
    (∀ u < st.emitOrig.length, st'.emitOrig[u]? = st.emitOrig[u]?) ∧
    (∀ j < st.idxMap.length, st'.idxMap[j]? = st.idxMap[j]?) :=
  ⟨Nat.le_refl _, Nat.le_refl _, by simp, fun _ _ => rfl, fun _ _ => rfl,
    fun _ hj => List.getElem?_append_left hj⟩

private theorem substStep_prefix_push {n' : Nat} (st : SubstState n') (nd' : ExactDAGNode n')
    (k : Nat) :
    let st' : SubstState n' :=
      { sNodes := st.sNodes ++ [nd']
        idxMap := st.idxMap ++ [some st.sNodes.length]
        emitOrig := st.emitOrig ++ [k] }
    st.sNodes.length ≤ st'.sNodes.length ∧ st.emitOrig.length ≤ st'.emitOrig.length ∧
    st.idxMap.length ≤ st'.idxMap.length ∧
    (∀ u < st.sNodes.length, st'.sNodes[u]? = st.sNodes[u]?) ∧
    (∀ u < st.emitOrig.length, st'.emitOrig[u]? = st.emitOrig[u]?) ∧
    (∀ j < st.idxMap.length, st'.idxMap[j]? = st.idxMap[j]?) :=
  ⟨by simp, by simp, by simp, fun _ hu => List.getElem?_append_left hu,
    fun _ hu => List.getElem?_append_left hu, fun _ hj => List.getElem?_append_left hj⟩

private theorem substStep_prefix {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool) (k : Nat)
    (nd : ExactDAGNode n) (st : SubstState n') :
    st.sNodes.length ≤ (substStep ρ k nd st).sNodes.length ∧
    st.emitOrig.length ≤ (substStep ρ k nd st).emitOrig.length ∧
    st.idxMap.length ≤ (substStep ρ k nd st).idxMap.length ∧
    (∀ u < st.sNodes.length, (substStep ρ k nd st).sNodes[u]? = st.sNodes[u]?) ∧
    (∀ u < st.emitOrig.length, (substStep ρ k nd st).emitOrig[u]? = st.emitOrig[u]?) ∧
    (∀ j < st.idxMap.length, (substStep ρ k nd st).idxMap[j]? = st.idxMap[j]?) := by
  unfold substStep
  cases clauseRestrictBool ρ nd.clause with
  | none => exact substStep_prefix_keep st none
  | some _ =>
      cases nd with
      | axiomNode _ => exact substStep_prefix_push st _ k
      | resolveNode iL iR p _ =>
          dsimp only
          cases st.idxMap[iL]?.join with
          | none => exact substStep_prefix_keep st _
          | some uL =>
              cases st.idxMap[iR]?.join with
              | none => exact substStep_prefix_keep st _
              | some uR =>
                  dsimp only
                  cases ρ p with
                  | inr _ => exact substStep_prefix_keep st none
                  | inl p' =>
                      cases st.sNodes[uL]? with
                      | none => exact substStep_prefix_keep st none
                      | some nL =>
                          cases st.sNodes[uR]? with
                          | none => exact substStep_prefix_keep st none
                          | some nR =>
                              dsimp only
                              split_ifs
                              · exact substStep_prefix_keep st (some uL)
                              · exact substStep_prefix_keep st (some uR)
                              · exact substStep_prefix_push st _ k

/-- Prefix monotonicity and index stability of `substRun` for `k₁ ≤ k₂`. -/
theorem substRun_prefix_eq {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool)
    (nodes : List (ExactDAGNode n)) :
    ∀ k₁ k₂, k₁ ≤ k₂ →
      (substRun ρ nodes k₁).sNodes.length ≤ (substRun ρ nodes k₂).sNodes.length ∧
      (substRun ρ nodes k₁).emitOrig.length ≤ (substRun ρ nodes k₂).emitOrig.length ∧
      (substRun ρ nodes k₁).idxMap.length ≤ (substRun ρ nodes k₂).idxMap.length ∧
      (∀ u < (substRun ρ nodes k₁).sNodes.length,
        (substRun ρ nodes k₂).sNodes[u]? = (substRun ρ nodes k₁).sNodes[u]?) ∧
      (∀ u < (substRun ρ nodes k₁).emitOrig.length,
        (substRun ρ nodes k₂).emitOrig[u]? = (substRun ρ nodes k₁).emitOrig[u]?) ∧
      (∀ j < (substRun ρ nodes k₁).idxMap.length,
        (substRun ρ nodes k₂).idxMap[j]? = (substRun ρ nodes k₁).idxMap[j]?)
  | k₁, 0, h => by
      have heq : k₁ = 0 := by omega
      rw [heq]
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | k₁, k₂ + 1, h => by
      by_cases heq : k₁ = k₂ + 1
      · rw [heq]
        exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      · have ih := substRun_prefix_eq ρ nodes k₁ k₂ (by omega)
        dsimp only [substRun]
        cases hnd : nodes[k₂]? with
        | none => exact ih
        | some nd =>
            have hst := substStep_prefix ρ k₂ nd (substRun ρ nodes k₂)
            refine ⟨Nat.le_trans ih.1 hst.1, Nat.le_trans ih.2.1 hst.2.1,
              Nat.le_trans ih.2.2.1 hst.2.2.1, fun u hu => ?_, fun u hu => ?_, fun j hj => ?_⟩
            · rw [hst.2.2.2.1 u (Nat.lt_of_lt_of_le hu ih.1)]; exact ih.2.2.2.1 u hu
            · rw [hst.2.2.2.2.1 u (Nat.lt_of_lt_of_le hu ih.2.1)]; exact ih.2.2.2.2.1 u hu
            · rw [hst.2.2.2.2.2 j (Nat.lt_of_lt_of_le hj ih.2.2.1)]; exact ih.2.2.2.2.2 j hj

/-- Bounds the outdegree of a non-reused `W`-only node `u` in `substRun ρ nodes t1` by the
outdegree of its unique preimage `orig = emitOrig[u]` in `nodes`. -/
theorem subst_wOnly_outdegree_le {n n' : Nat} {cnf' : CNF n'} {nodes : List (ExactDAGNode n)}
    {ρ : Fin n → Sum (Fin n') Bool} {isW : Fin n → Bool} {isW' : Fin n' → Bool} {t1 : Nat}
    (ht1 : t1 ≤ nodes.length) {st : SubstState n'} (inv : SubstInv cnf' nodes ρ isW isW' t1 st)
    {u : Nat} (hu : u < st.sNodes.length)
    (hNoLateX : ∀ j < t1, st.idxMap[j]? = some (some u) → exactNodeDependsX isW nodes j = false) :
    exactDAGOutdegree st.sNodes u ≤
      exactDAGOutdegree nodes (st.emitOrig[u]'(inv.lenEmit ▸ hu)) := by
  let orig := st.emitOrig[u]'(inv.lenEmit ▸ hu)
  have horig_ok := inv.emitOk.2.1 u hu
  have horig_lt : orig < t1 := horig_ok.1
  have horig_map : st.idxMap[orig]? = some (some u) := horig_ok.2
  have horig_nw : exactNodeDependsX isW nodes orig = false := hNoLateX orig horig_lt horig_map
  have hw := inv.wExact orig horig_lt horig_nw
  have horig_q : nodes[orig]? = some (nodes[orig]'(Nat.lt_of_lt_of_le horig_lt ht1)) :=
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le horig_lt ht1)
  rw [horig_q, horig_map] at hw
  obtain ⟨_, _, _, _, huniq⟩ := hw
  let isChildOfU : ExactDAGNode n' → Bool := fun nd => match nd with
    | .axiomNode _ => false
    | .resolveNode iL iR _ _ => decide (iL = u) || decide (iR = u)
  let isChildOfOrig : ExactDAGNode n → Bool := fun nd => match nd with
    | .axiomNode _ => false
    | .resolveNode iL iR _ _ => decide (iL = orig) || decide (iR = orig)
  change st.sNodes.countP isChildOfU ≤ nodes.countP isChildOfOrig
  let f : Nat → Nat := fun v => st.emitOrig[v]?.getD 0
  have hfv_eq : ∀ v, (hv : v < st.sNodes.length) →
      f v = st.emitOrig[v]'(inv.lenEmit ▸ hv) := by
    intro v hv
    dsimp only [f]
    rw [List.getElem?_eq_getElem (inv.lenEmit ▸ hv)]; rfl
  refine dagCountP_le_of_fin_inj isChildOfU isChildOfOrig st.sNodes nodes f ?_ ?_ ?_
  · intro v hv _
    rw [hfv_eq v hv]
    exact Nat.lt_of_lt_of_le (inv.emitOk.2.1 v hv).1 ht1
  · intro v hv hp
    have hfv := hfv_eq v hv
    have hfv_lt : f v < nodes.length := hfv ▸ Nat.lt_of_lt_of_le (inv.emitOk.2.1 v hv).1 ht1
    cases hnd : st.sNodes[v] with
    | axiomNode _ => rw [hnd] at hp; cases hp
    | resolveNode iL' iR' v' c' =>
        rw [hnd] at hp
        obtain ⟨iL, iR, p, cl, hnd_n, hiL, hiR, hL, hR⟩ := inv.emitOk.2.2 v iL' iR' v' c' hv hnd
        have hiL_lt : iL < t1 := Nat.lt_trans hiL (inv.emitOk.2.1 v hv).1
        have hiR_lt : iR < t1 := Nat.lt_trans hiR (inv.emitOk.2.1 v hv).1
        have hnd_eq : nodes[f v]'hfv_lt = .resolveNode iL iR p cl := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hfv_lt, hfv, hnd_n]
        change isChildOfOrig (nodes[f v]'hfv_lt) = true
        rw [hnd_eq]
        dsimp only [isChildOfU] at hp
        dsimp only [isChildOfOrig]
        rw [Bool.or_eq_true] at hp ⊢
        rcases hp with hL_u | hR_u
        · have heqL : iL' = u := of_decide_eq_true hL_u
          subst heqL
          rcases huniq iL hiL_lt hL with rfl | hdx
          · exact Or.inl (decide_eq_true rfl)
          · exact absurd hdx (by rw [hNoLateX iL hiL_lt hL]; simp)
        · have heqR : iR' = u := of_decide_eq_true hR_u
          subst heqR
          rcases huniq iR hiR_lt hR with rfl | hdx
          · exact Or.inr (decide_eq_true rfl)
          · exact absurd hdx (by rw [hNoLateX iR hiR_lt hR]; simp)
  · intro v₁ v₂ hv₁ hv₂ _ _ heq
    rw [hfv_eq v₁ hv₁, hfv_eq v₂ hv₂] at heq
    exact List.Nodup.getElem_inj_iff inv.emitOk.1 |>.mp heq

private theorem substStep_sNodes_length_le {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool)
    (k : Nat) (nd : ExactDAGNode n) (st : SubstState n') :
    (substStep ρ k nd st).sNodes.length ≤ st.sNodes.length + 1 := by
  unfold substStep
  split <;> try exact Nat.le_succ _
  split <;> try simp
  split <;> try exact Nat.le_succ _
  split <;> try exact Nat.le_succ _
  split_ifs <;> simp

/-- Recovers the unique original preimage index in `nodes` of a pruned index `u'`. -/
def pruneOrig {n : Nat} (nodes : List (ExactDAGNode n)) (target u' : Nat) : Nat :=
  ((List.range (target + 1)).find? (fun z =>
    exactNodeIsAncestor nodes z target && decide (pruneRemap nodes target z = u'))).getD 0

/-- Right-inverse property `pruneOrig nodes target (pruneRemap nodes target u) = u` on ancestors. -/
theorem pruneOrig_eq {n : Nat} (nodes : List (ExactDAGNode n)) (target : Nat)
    {u : Nat} (hu : u < target + 1) (hua : exactNodeIsAncestor nodes u target = true) :
    pruneOrig nodes target (pruneRemap nodes target u) = u := by
  unfold pruneOrig
  cases hf : (List.range (target + 1)).find? (fun z =>
      exactNodeIsAncestor nodes z target && decide (pruneRemap nodes target z = pruneRemap nodes target u)) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf u (List.mem_range.mpr hu)
      simp [hua] at hnone
  | some z =>
      have hsome := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsome
      exact pruneRemap_inj nodes target hsome.1 hua hsome.2

/-- Total nodes emitted in `substRun ρ nodes k` never exceed `k`. -/
theorem substRun_sNodes_length_le {n n' : Nat} (ρ : Fin n → Sum (Fin n') Bool)
    (nodes : List (ExactDAGNode n)) : ∀ k, (substRun ρ nodes k).sNodes.length ≤ k
  | 0 => Nat.zero_le _
  | k + 1 => by
      dsimp only [substRun]
      have ih := substRun_sNodes_length_le ρ nodes k
      cases nodes[k]? with
      | none => exact Nat.le_succ_of_le ih
      | some nd =>
          exact Nat.le_trans (substStep_sNodes_length_le ρ k nd _) (Nat.add_le_add_right ih 1)

/-- Sum of node outdegrees over `0 .. N - 1` never exceeds `2` times resolution node count. -/
theorem exactDAG_sum_outdegree_le_two_mul_resolve {n : Nat} :
    ∀ (xs : List (ExactDAGNode n)) (N : Nat),
      ((List.range N).map (exactDAGOutdegree xs)).sum ≤ 2 * xs.countP exactDAGNodeIsResolve := by
  have hind : ∀ (v N : Nat), ((List.range N).map (fun i => if i = v then 1 else 0)).sum ≤ 1 := by
    intro v N
    induction N with
    | zero => exact Nat.zero_le _
    | succ N ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases hlt : v < N
        · have hne : N ≠ v := Nat.ne_of_gt hlt
          simp only [hne, ↓reduceIte, Nat.add_zero]; exact ih
        · have hz : ∀ ms : List Nat, (∀ x ∈ ms, x ≠ v) →
              (ms.map (fun i => if i = v then 1 else 0)).sum = 0 := fun ms hms => by
            induction ms with
            | nil => rfl
            | cons a as iha =>
                simp only [List.map_cons, List.sum_cons, hms a List.mem_cons_self, ↓reduceIte,
                  Nat.zero_add]
                exact iha fun y hy => hms y (List.mem_cons_of_mem _ hy)
          rw [hz _ (fun x hx => Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.mem_range.mp hx)
            (Nat.not_lt.mp hlt)))]
          split_ifs <;> omega
  have hmapAdd : ∀ (ls : List Nat) (f g : Nat → Nat),
      (ls.map (fun i => f i + g i)).sum = (ls.map f).sum + (ls.map g).sum := fun ls f g => by
    induction ls with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hmapLe : ∀ (ls : List Nat) (f g : Nat → Nat),
      (∀ i ∈ ls, f i ≤ g i) → (ls.map f).sum ≤ (ls.map g).sum := fun ls f g h => by
    induction ls with
    | nil => exact Nat.le_refl _
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  intro xs N
  induction xs with
  | nil =>
      have hz : ((List.range N).map (exactDAGOutdegree ([] : List (ExactDAGNode n)))).sum = 0 := by
        induction N with
        | zero => rfl
        | succ N ih =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ih]; rfl
      rw [hz]; exact Nat.zero_le _
  | cons x xs ih =>
      let p : Nat → ExactDAGNode n → Bool := fun i nd => match nd with
        | .axiomNode _ => false
        | .resolveNode iL iR _ _ => decide (iL = i) || decide (iR = i)
      have hfn : exactDAGOutdegree (x :: xs) = fun i =>
          (if p i x = true then 1 else 0) + exactDAGOutdegree xs i := by
        funext i
        change (x :: xs).countP (p i) = (if p i x = true then 1 else 0) + xs.countP (p i)
        rw [List.countP_cons]; cases hpx : p i x <;> simp [Nat.add_comm]
      rw [hfn, hmapAdd, List.countP_cons]
      cases hx : x with
      | axiomNode c =>
          have hpz : (fun i => if p i (.axiomNode c) = true then 1 else 0) = fun _ => 0 := rfl
          have hz : ∀ K : Nat, ((List.range K).map (fun _ => 0)).sum = 0 := fun K => by
            induction K with
            | zero => rfl
            | succ K ih0 =>
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, ih0]
          simp only [hpz, hz N, Nat.zero_add, exactDAGNodeIsResolve, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero]
          exact ih
      | resolveNode iL iR v c =>
          have h1 : ((List.range N).map (fun i =>
              if p i (.resolveNode iL iR v c) = true then 1 else 0)).sum ≤ 2 := by
            have hle := hmapLe (List.range N)
              (fun i => if p i (.resolveNode iL iR v c) = true then 1 else 0)
              (fun i => (if i = iL then 1 else 0) + (if i = iR then 1 else 0)) (fun i _ => by
                dsimp only [p]
                by_cases hL : iL = i <;> by_cases hR : iR = i <;> simp [hL, hR, eq_comm])
            rw [hmapAdd] at hle
            exact Nat.le_trans hle (Nat.add_le_add (hind iL N) (hind iR N))
          simp only [exactDAGNodeIsResolve, ↓reduceIte]
          omega

/-- Any proper ancestor of a node in a valid `ExactDAGNode` list has outdegree at least `1`. -/
theorem exactDAG_outdegree_pos_of_lt_ancestor {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes) :
    ∀ {u target : Nat}, ExactDAGAncestor nodes u target → u < target →
      1 ≤ exactDAGOutdegree nodes u := by
  have hv_lt : ∀ m, (hm : m < nodes.length) →
      match nodes[m] with
      | .axiomNode _ => True
      | .resolveNode iL iR _ _ => iL < m ∧ iR < m := fun m hm => by
    have hs := hv m hm
    cases hnd : nodes[m] with
    | axiomNode _ => trivial
    | resolveNode _ _ _ _ => rw [hnd] at hs; exact ⟨hs.1, hs.2.1⟩
  intro u target ha hlt
  induction ha with
  | refl _ => exact absurd hlt (Nat.lt_irrefl _)
  | @stepL iL iR j v c hj hnd haL ih =>
      have hle := (exactDAGAncestor_le hv_lt haL).1
      by_cases heq : u = iL
      · subst heq
        refine List.countP_pos_iff.mpr ⟨nodes[j]'hj, List.getElem_mem hj, ?_⟩
        have hje : nodes[j]'hj = .resolveNode u iR v c :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hnd])
        rw [hje]; simp
      · exact ih (by omega)
  | @stepR iL iR j v c hj hnd haR ih =>
      have hle := (exactDAGAncestor_le hv_lt haR).1
      by_cases heq : u = iR
      · subst heq
        refine List.countP_pos_iff.mpr ⟨nodes[j]'hj, List.getElem_mem hj, ?_⟩
        have hje : nodes[j]'hj = .resolveNode iL u v c :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hnd])
        rw [hje]; simp
      · exact ih (by omega)

/-- A pruned valid `ExactDAGNode` list has length at most `2 * resolveCount + 1`. -/
theorem exactDAG_pruned_length_le {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hne : nodes ≠ []) (hv : exactDAGNodesValid cnf nodes)
    (hanc : ∀ u < nodes.length, ExactDAGAncestor nodes u (nodes.length - 1)) :
    nodes.length ≤ 2 * nodes.countP exactDAGNodeIsResolve + 1 := by
  have hlen_pos : 0 < nodes.length := List.length_pos_of_ne_nil hne
  have hsum1 : nodes.length - 1 = ((List.range (nodes.length - 1)).map (fun _ => 1)).sum := by
    induction (nodes.length - 1) with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ← ih]
  have hsum_pos : ((List.range (nodes.length - 1)).map (fun _ => 1)).sum ≤
      ((List.range (nodes.length - 1)).map (exactDAGOutdegree nodes)).sum := by
    have hmapLe : ∀ (ls : List Nat) (f g : Nat → Nat),
        (∀ i ∈ ls, f i ≤ g i) → (ls.map f).sum ≤ (ls.map g).sum := fun ls f g h => by
      induction ls with
      | nil => exact Nat.le_refl _
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact hmapLe _ _ _ fun u hu =>
      exactDAG_outdegree_pos_of_lt_ancestor hv (hanc u (by
        have := List.mem_range.mp hu; omega)) (List.mem_range.mp hu)
  have hsum_all : ((List.range (nodes.length - 1)).map (exactDAGOutdegree nodes)).sum ≤
      ((List.range nodes.length).map (exactDAGOutdegree nodes)).sum := by
    have heq : nodes.length = (nodes.length - 1) + 1 := by omega
    rw [heq, List.range_succ, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have hbound := exactDAG_sum_outdegree_le_two_mul_resolve nodes nodes.length
  omega

/-- Prunes any `ExactGeneralRMADAG` to ancestors of its empty-clause root, preserving validity,
`reused_has_merge_ancestor`, non-increasing resolution count, and `length ≤ 2 * resolveCount + 1`. -/
theorem exactGeneralRMADAG_prune {n : Nat} {cnf : CNF n} (π : ExactGeneralRMADAG cnf) :
    ∃ π' : ExactGeneralRMADAG cnf,
      exactDAGResolveCount π' ≤ exactDAGResolveCount π ∧
      π'.nodes.length ≤ 2 * exactDAGResolveCount π' + 1 ∧
      ∀ u < π'.nodes.length, ExactDAGAncestor π'.nodes u (π'.nodes.length - 1) := by
  let target := π.nodes.length - 1
  have hlen_pos : 0 < π.nodes.length := List.length_pos_of_ne_nil π.nonempty
  have ht_lt : target < π.nodes.length := by dsimp [target]; omega
  let pNodes := exactDAGPruneToAncestors π.nodes target
  let isW0 : Fin n → Bool := fun _ => false
  have hspec := prunePrefix_spec π.valid isW0 target (target + 1) (by dsimp [target]; omega)
  have ht_anc : exactNodeIsAncestor π.nodes target target = true :=
    (exactNodeIsAncestor_iff π.valid target target).mpr (.refl target ht_lt)
  have hp_len : pNodes.length = pruneRemap π.nodes target target + 1 := by
    dsimp only [pNodes, exactDAGPruneToAncestors]
    rw [prunePrefix_length, pruneRemap_succ, ht_anc]; rfl
  have hp_ne : pNodes ≠ [] := by intro h; rw [h] at hp_len; cases hp_len
  have hlast_p : pNodes.length - 1 = pruneRemap π.nodes target target := by omega
  have hp_last : (pNodes.getLast hp_ne).clause = [] := by
    have hp_lt : pNodes.length - 1 < pNodes.length := by omega
    have hq := List.getLast_eq_getElem hp_ne
    have hget : pNodes[pNodes.length - 1]? =
        some (pruneNode π.nodes target (π.nodes[target]'ht_lt)) := by
      rw [hlast_p]
      dsimp only [pNodes, exactDAGPruneToAncestors]
      rw [prunePrefix_getElem? π.nodes target (target + 1) target (by omega)
        (Nat.lt_succ_self target) ht_anc, List.getElem?_eq_getElem ht_lt]; rfl
    have hnd : pNodes[pNodes.length - 1]'hp_lt =
        pruneNode π.nodes target (π.nodes[target]'ht_lt) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hp_lt, hget])
    have hcl_pr : (pruneNode π.nodes target (π.nodes[target]'ht_lt)).clause =
        (π.nodes[target]'ht_lt).clause := by cases π.nodes[target]'ht_lt <;> rfl
    have hcl_last : (π.nodes[target]'ht_lt).clause = [] := by
      simpa [target, List.getLast_eq_getElem] using π.last_nil
    rw [hq, hnd, hcl_pr, hcl_last]
  have hp_anc : ∀ u' < pNodes.length, ExactDAGAncestor pNodes u' (pNodes.length - 1) := by
    intro u' hu'
    obtain ⟨u, _, hua, rfl⟩ := prunePrefix_mem_exists π.nodes target (target + 1) u' hu'
    rw [hlast_p]
    exact exactDAGPrune_ancestor_forward π.valid target ht_lt
      ((exactNodeIsAncestor_iff π.valid u target).mp hua) ht_anc
  have hp_reused : ∀ u', (hu' : u' < pNodes.length) →
      (∃ iL' iR' v' c', pNodes[u'] = .resolveNode iL' iR' v' c') →
      2 ≤ exactDAGOutdegree pNodes u' →
      ∃ m', ExactDAGAncestor pNodes m' u' ∧
        ∃ nd', pNodes[m']? = some nd' ∧ exactNodeIsMerge pNodes nd' := by
    intro u' hu' hres' hdeg'
    obtain ⟨u, hu_u1, hua, hu'_eq⟩ := prunePrefix_mem_exists π.nodes target (target + 1) u' hu'
    subst hu'_eq
    have hu_lt : u < π.nodes.length := by omega
    have hp_u : pNodes[pruneRemap π.nodes target u]? =
        some (pruneNode π.nodes target (π.nodes[u]'hu_lt)) := by
      dsimp only [pNodes, exactDAGPruneToAncestors]
      rw [prunePrefix_getElem? π.nodes target (target + 1) u (by omega) hu_u1 hua,
        List.getElem?_eq_getElem hu_lt]; rfl
    have hp_eq : pNodes[pruneRemap π.nodes target u]'hu' =
        pruneNode π.nodes target (π.nodes[u]'hu_lt) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hp_u])
    have hres_u : ∃ iL iR v c, π.nodes[u] = .resolveNode iL iR v c := by
      obtain ⟨iL', iR', v', c', hpe⟩ := hres'
      rw [hp_eq] at hpe
      cases hnu : π.nodes[u] with
      | axiomNode _ => rw [hnu] at hpe; cases hpe
      | resolveNode a b v c => exact ⟨a, b, v, c, rfl⟩
    have hdeg_u : 2 ≤ exactDAGOutdegree π.nodes u := by
      have ho := prunePrefix_outdegree π.valid isW0 target (target + 1) (by omega) u hu_u1 hua
      have ho2 := exactDAGOutdegree_take_le π.nodes (target + 1) u
      exact Nat.le_trans hdeg' (Nat.le_trans ho ho2)
    obtain ⟨m, hm_anc, nd, hm_q, hm_merge⟩ := π.reused_has_merge_ancestor u hu_lt hres_u hdeg_u
    have hm_t : exactNodeIsAncestor π.nodes m target = true :=
      (exactNodeIsAncestor_iff π.valid m target).mpr
        (exactDAGAncestor_trans hm_anc ((exactNodeIsAncestor_iff π.valid u target).mp hua))
    have hm_le : m ≤ target := (exactDAGAncestor_le (fun j hj => by
      have hsj := π.valid j hj
      cases hnd : π.nodes[j] with
      | axiomNode _ => trivial
      | resolveNode _ _ _ _ => rw [hnd] at hsj; exact ⟨hsj.1, hsj.2.1⟩)
        ((exactNodeIsAncestor_iff π.valid m target).mp hm_t)).1
    have hm_lt : m < π.nodes.length := Nat.lt_of_le_of_lt hm_le ht_lt
    refine ⟨pruneRemap π.nodes target m,
      exactDAGPrune_ancestor_forward π.valid target ht_lt hm_anc hua,
      pruneNode π.nodes target nd, ?_, ?_⟩
    · dsimp only [pNodes, exactDAGPruneToAncestors]
      rw [prunePrefix_getElem? π.nodes target (target + 1) m (by omega) (by omega) hm_t, hm_q]; rfl
    · cases hnd_m : nd with
      | axiomNode _ => rw [hnd_m] at hm_merge; cases hm_merge
      | resolveNode iL iR v c =>
          rw [hnd_m] at hm_merge
          obtain ⟨nL, nR, hnL, hnR, hmp⟩ := hm_merge
          have hsm := π.valid m hm_lt
          have hme : π.nodes[m] = .resolveNode iL iR v c :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hm_lt, hm_q, hnd_m])
          rw [hme] at hsm
          have hmt_anc := (exactNodeIsAncestor_iff π.valid m target).mp hm_t
          have hm_qr : π.nodes[m]? = some (.resolveNode iL iR v c) := by rw [hm_q, hnd_m]
          have haL : exactNodeIsAncestor π.nodes iL target = true :=
            (exactNodeIsAncestor_iff π.valid iL target).mpr
              (exactDAGAncestor_trans (.stepL hm_lt hm_qr (.refl iL (Nat.lt_trans hsm.1 hm_lt)))
                hmt_anc)
          have haR : exactNodeIsAncestor π.nodes iR target = true :=
            (exactNodeIsAncestor_iff π.valid iR target).mpr
              (exactDAGAncestor_trans (.stepR hm_lt hm_qr (.refl iR (Nat.lt_trans hsm.2.1 hm_lt)))
                hmt_anc)
          have hgetL : pNodes[pruneRemap π.nodes target iL]? = some (pruneNode π.nodes target nL) := by
            dsimp only [pNodes, exactDAGPruneToAncestors]
            rw [prunePrefix_getElem? π.nodes target (target + 1) iL (by omega)
              (by omega) haL, hnL]; rfl
          have hgetR : pNodes[pruneRemap π.nodes target iR]? = some (pruneNode π.nodes target nR) := by
            dsimp only [pNodes, exactDAGPruneToAncestors]
            rw [prunePrefix_getElem? π.nodes target (target + 1) iR (by omega)
              (by omega) haR, hnR]; rfl
          have hclL : (pruneNode π.nodes target nL).clause = nL.clause := by cases nL <;> rfl
          have hclR : (pruneNode π.nodes target nR).clause = nR.clause := by cases nR <;> rfl
          dsimp only [pruneNode, exactNodeIsMerge]
          refine ⟨pruneNode π.nodes target nL, pruneNode π.nodes target nR, hgetL, hgetR, ?_⟩
          rw [hclL, hclR]; exact hmp
  let π' : ExactGeneralRMADAG cnf := ⟨pNodes, hspec.1, hp_ne, hp_last, hp_reused⟩
  refine ⟨π', ?_, exactDAG_pruned_length_le hp_ne hspec.1 hp_anc, hp_anc⟩
  dsimp only [exactDAGResolveCount, π']
  exact Nat.le_trans hspec.2.1 (dagCountP_mono_list _ π.nodes (target + 1))

end PNP.MergeResolutionDAG
