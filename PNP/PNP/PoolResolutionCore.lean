/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BoundedDepthFregeAndInterpolation
import PNP.BussFregePHPPolyProof
import PNP.TC0FregeParitySim
import PNP.RegularResAndROBP

/-!
# Pool Resolution: Core Calculus, Soundness, and Embeddings

This module formalizes Allen Van Gelder's **Pool Resolution** proof system (`PoolResProof`) over
clausal CNFs, proves choice-free soundness (`poolRes_sound`), establishes a polynomial
embedding of regular resolution, search ROBPs, and tree resolution into pool resolution
(`regularRes_to_poolRes`, `poolRes_p_simulates_regularRes`, `poolRes_p_simulates_treeRes`),
and establishes a linear embedding of pool resolution into general DAG resolution
(`poolRes_to_dagRes`, `dagRes_p_simulates_poolRes`).

## Mathematical Model

Following Van Gelder (2005) and Bonet–Buss–Johannsen (2014), a pool resolution proof is a
topologically ordered resolution DAG whose nodes are either:
* `leaf c`: an input clause `c ∈ cnf`, or
* `resolve v left right leftFirst c`: an inference on pivot `v` from predecessors `left` and
  `right` (both strictly earlier in topological order) producing clause `c` via either standard
  resolution (`⟨v, true⟩ ∈ cL`, `⟨v, false⟩ ∈ cR`, `cL \ {⟨v, true⟩} ⊆ c`,
  `cR \ {⟨v, false⟩} ⊆ c`) or Van Gelder's **degenerate resolution** (`⟨v, true⟩ ∉ cL` with
  `cL ⊆ c`, or `⟨v, false⟩ ∉ cR` with `cR ⊆ c`), together with a DFS child-ordering bit
  `leftFirst : Bool`.

In addition to local inference validity (`poolStepsValid`), the DAG must admit a valid
**depth-first regular traversal** (`poolDFSCheck`): starting from the root (`nodes.length - 1`)
with an empty active stack `pathVars` and empty finished-lemma `pool`, each visit to `idx`
immediately succeeds without re-entering its sub-DAG whenever `idx ∈ pool`, and otherwise
verifies `v ∉ pathVars`, recurses first on `left` (or `right` if `leftFirst = false`) and then on
the sibling under `v :: pathVars` while threading the accumulated `pool`, and finally inserts `idx`
into `pool` in postorder.

## Scope & Implementation Notes

All definitions are computable (`100%`) and core calculus, soundness (`poolRes_sound`,
`poolRes_sound_unSatWord`), and `poolRes_to_dagRes` are strictly choice-free (`[propext, Quot.sound]`)
on top of the existing `PNP` `CNFProofSystem`, `DAGResProof`, `SearchROBP`, and `RegularResProof`
interfaces.
-/

namespace PNP.PoolResolution

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems
open PNP.RegularResAndROBP hiding treeResSystem
open PNP.BussFregePHP (PSimulates cnfSize treeResSystem)

/-- A node in a topologically ordered pool resolution DAG. -/
inductive PoolResNode (n : Nat) where
  -- Input axiom clause from the target CNF.
  | leaf (c : Clause n) : PoolResNode n
  -- Standard or degenerate resolution on pivot `v` with DFS child order `leftFirst`.
  | resolve (v : Fin n) (left right : Nat) (leftFirst : Bool) (c : Clause n) : PoolResNode n
  deriving DecidableEq, Repr

/-- The clause derived at a pool resolution DAG node. -/
def PoolResNode.clause {n : Nat} : PoolResNode n → Clause n
  | .leaf c => c
  | .resolve _ _ _ _ c => c

/-- Local validity of a single `PoolResNode` against `cnf` and previously derived clauses `prev`.
Allows axiom lookup, standard resolution with weakening, and Van Gelder degenerate resolution. -/
def poolStepValid {n : Nat} (cnf : CNF n) (prev : List (Clause n)) : PoolResNode n → Bool
  | .leaf c => memBool c cnf
  | .resolve v iL iR _ c =>
    decide (iL < prev.length) && decide (iR < prev.length) &&
      let cL := prev.getD iL []
      let cR := prev.getD iR []
      let stdOk :=
        memBool ⟨v, true⟩ cL && memBool ⟨v, false⟩ cR &&
        cL.all (fun l => decide (l = ⟨v, true⟩) || memBool l c) &&
        cR.all (fun l => decide (l = ⟨v, false⟩) || memBool l c)
      let degLeftOk :=
        !(memBool ⟨v, true⟩ cL) && cL.all (fun l => memBool l c)
      let degRightOk :=
        !(memBool ⟨v, false⟩ cR) && cR.all (fun l => memBool l c)
      stdOk || degLeftOk || degRightOk

/-- Sequential validity checker for a list of `PoolResNode`s relative to prefix clauses `prev`. -/
def poolStepsValid {n : Nat} (cnf : CNF n) :
    List (Clause n) → List (PoolResNode n) → Bool
  | _, [] => true
  | prev, s :: rest =>
    poolStepValid cnf prev s && poolStepsValid cnf (prev ++ [s.clause]) rest

/-- Depth-first regular traversal checker for pool resolution.
Returns `some pool'` on success, recording every completely traversed node in postorder `pool'`. -/
def poolDFSCheck {n : Nat} (nodes : List (PoolResNode n)) :
    Nat → List (Fin n) → List Nat → Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, pathVars, pool, idx =>
    if idx ∈ pool then some pool
    else
      match nodes[idx]? with
      | none => none
      | some (.leaf _) => some (idx :: pool)
      | some (.resolve v iL iR leftFirst _) =>
        if decide (iL < idx) && decide (iR < idx) && !(memBool v pathVars) then
          let p1 := v :: pathVars
          let first := if leftFirst then iL else iR
          let second := if leftFirst then iR else iL
          match poolDFSCheck nodes fuel p1 pool first with
          | none => none
          | some pool1 =>
            match poolDFSCheck nodes fuel p1 pool1 second with
            | none => none
            | some pool2 => some (idx :: pool2)
        else none

/-- Downward closure of a pool under resolved children inside `nodes`. -/
def PoolClosed {n : Nat} (nodes : List (PoolResNode n)) (pool : List Nat) : Prop :=
  ∀ idx, idx ∈ pool →
    match nodes[idx]? with
    | some (.resolve _ iL iR _ _) => iL ∈ pool ∧ iR ∈ pool
    | _ => True

private theorem memBool_iff_mem {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memBool]
  | cons y ys ih =>
    change ((y :: ys).any (fun z => decide (x = z))) = true ↔ x ∈ y :: ys
    simp [List.any_cons, decide_eq_true_eq, List.mem_cons]

private theorem clause_eval_of_mem_true {n : Nat} {a : Assignment n} {c : Clause n} {l : Lit n}
    (hl : l ∈ c) (heval : l.eval a = true) : c.eval a = true :=
  (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, heval⟩

private theorem exists_true_lit_of_clause_eval {n : Nat} {a : Assignment n} {c : Clause n}
    (hc : c.eval a = true) : ∃ l ∈ c, l.eval a = true :=
  (Clause.eval_eq_true_iff c a).mp hc

/-- Decomposition of `poolStepsValid` across list concatenation. -/
theorem poolStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (ns₁ ns₂ : List (PoolResNode n)) :
    poolStepsValid cnf prev (ns₁ ++ ns₂) =
      (poolStepsValid cnf prev ns₁ &&
        poolStepsValid cnf (prev ++ ns₁.map PoolResNode.clause) ns₂) := by
  induction ns₁ generalizing prev with
  | nil => simp [poolStepsValid]
  | cons s ss ih =>
    simp only [List.cons_append, poolStepsValid, List.map_cons, ih, List.append_assoc,
      List.nil_append, Bool.and_assoc]

/-- Prefix characterization of `poolStepsValid`: every node is locally valid against its prefix. -/
theorem poolStepsValid_iff_forall {n : Nat} (cnf : CNF n) (nodes : List (PoolResNode n)) :
    poolStepsValid cnf [] nodes = true ↔
      ∀ i (hi : i < nodes.length),
        poolStepValid cnf ((nodes.take i).map PoolResNode.clause) nodes[i] = true := by
  constructor
  · intro hv i hi
    have hsplit : nodes = nodes.take i ++ [nodes[i]] ++ nodes.drop (i + 1) := by
      have hdrop : nodes.drop i = nodes[i] :: nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
      calc
        nodes = nodes.take i ++ nodes.drop i := (List.take_append_drop i nodes).symm
        _ = nodes.take i ++ ([nodes[i]] ++ nodes.drop (i + 1)) := by rw [hdrop, List.singleton_append]
        _ = nodes.take i ++ [nodes[i]] ++ nodes.drop (i + 1) := by rw [List.append_assoc]
    rw [hsplit, poolStepsValid_append, Bool.and_eq_true] at hv
    have hv1 := hv.1
    rw [poolStepsValid_append, Bool.and_eq_true] at hv1
    have hv_node := hv1.2
    simp only [List.nil_append, poolStepsValid, Bool.and_true] at hv_node
    exact hv_node
  · intro hall
    suffices h : ∀ k, k ≤ nodes.length →
        poolStepsValid cnf [] (nodes.take k) = true by
      have := h nodes.length (Nat.le_refl _)
      simpa using this
    intro k hk
    induction k with
    | zero => simp [poolStepsValid]
    | succ j ih =>
      have hj : j < nodes.length := hk
      have htake : nodes.take (j + 1) = nodes.take j ++ [nodes[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
      rw [htake, poolStepsValid_append, Bool.and_eq_true]
      refine ⟨ih (Nat.le_of_lt hj), ?_⟩
      simp only [List.nil_append, poolStepsValid, Bool.and_true]
      exact hall j hj

/-- Soundness of `poolStepsValid`: every derived clause evaluates to `true` under any model of `cnf`. -/
theorem poolStepsValid_sound_eval {n : Nat} {cnf : CNF n} {nodes : List (PoolResNode n)}
    (a : Assignment n) (ha : cnf.eval a = true) :
    ∀ {prev : List (Clause n)},
      (∀ c ∈ prev, c.eval a = true) →
      poolStepsValid cnf prev nodes = true →
      ∀ s ∈ nodes, s.clause.eval a = true := by
  induction nodes with
  | nil =>
    intro prev _ _ s hs
    cases hs
  | cons s rest ih =>
    intro prev hprev hvalid x hx
    simp only [poolStepsValid, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hsval, hrest⟩
    have hs_eval : s.clause.eval a = true := by
      cases s with
      | leaf c =>
        simp only [poolStepValid, memBool_iff_mem] at hsval
        simp only [PoolResNode.clause]
        exact (CNF.eval_eq_true_iff cnf a).mp ha c hsval
      | resolve v iL iR leftFirst c =>
        simp only [PoolResNode.clause]
        simp only [poolStepValid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hsval
        rcases hsval with ⟨⟨hiL, hiR⟩, hcases⟩
        have hcL_mem : prev.getD iL [] ∈ prev := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
          exact List.getElem_mem hiL
        have hcR_mem : prev.getD iR [] ∈ prev := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiR]
          exact List.getElem_mem hiR
        have hcL : (prev.getD iL []).eval a = true := hprev _ hcL_mem
        have hcR : (prev.getD iR []).eval a = true := hprev _ hcR_mem
        rcases hcases with (⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ | ⟨_, hsubL⟩) | ⟨_, hsubR⟩
        · simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, memBool_iff_mem] at hsubL hsubR
          by_cases hav : a v = true
          · rcases exists_true_lit_of_clause_eval hcR with ⟨l, hlR, hleval⟩
            rcases hsubR l hlR with rfl | hlc
            · simp [Lit.eval, hav] at hleval
            · exact clause_eval_of_mem_true hlc hleval
          · rcases exists_true_lit_of_clause_eval hcL with ⟨l, hlL, hleval⟩
            rcases hsubL l hlL with rfl | hlc
            · have havf : a v = false := Bool.eq_false_iff.mpr hav
              simp [Lit.eval, havf] at hleval
            · exact clause_eval_of_mem_true hlc hleval
        · simp only [List.all_eq_true, memBool_iff_mem] at hsubL
          rcases exists_true_lit_of_clause_eval hcL with ⟨l, hlL, hleval⟩
          exact clause_eval_of_mem_true (hsubL l hlL) hleval
        · simp only [List.all_eq_true, memBool_iff_mem] at hsubR
          rcases exists_true_lit_of_clause_eval hcR with ⟨l, hlR, hleval⟩
          exact clause_eval_of_mem_true (hsubR l hlR) hleval
    have hprev' : ∀ c ∈ prev ++ [s.clause], c.eval a = true := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hprev c h1
      · simp only [List.mem_singleton] at h2
        rw [h2]
        exact hs_eval
    rcases List.mem_cons.mp hx with rfl | hrestMem
    · exact hs_eval
    · exact ih hprev' hrest x hrestMem

/-- Pool closure holds trivially for the empty pool. -/
theorem poolClosed_nil {n : Nat} (nodes : List (PoolResNode n)) : PoolClosed nodes [] := by
  intro _ h
  cases h

/-- If `poolDFSCheck` returns `some pool'`, the input pool is a subset of `pool'` and `idx ∈ pool'`. -/
theorem poolDFSCheck_pool_subset {n : Nat} (nodes : List (PoolResNode n)) :
    ∀ {fuel : Nat} {pathVars : List (Fin n)} {pool pool' : List Nat} {idx : Nat},
      poolDFSCheck nodes fuel pathVars pool idx = some pool' →
      pool ⊆ pool' ∧ idx ∈ pool' := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ h
    simp [poolDFSCheck] at h
  | succ f ih =>
    intro pathVars pool pool' idx h
    simp only [poolDFSCheck] at h
    split at h
    · rename_i hmem
      cases h
      exact ⟨fun _ hx => hx, hmem⟩
    · cases hnd : nodes[idx]? with
      | none => simp [hnd] at h
      | some nd =>
        simp only [hnd] at h
        cases nd with
        | leaf c =>
          cases h
          exact ⟨fun _ hx => List.mem_cons_of_mem _ hx, List.mem_cons_self⟩
        | resolve v iL iR leftFirst c =>
          simp only at h
          split at h
          · cases hf : poolDFSCheck nodes f (v :: pathVars) pool (if leftFirst then iL else iR) with
            | none => simp [hf] at h
            | some pool1 =>
              simp only [hf] at h
              cases hs : poolDFSCheck nodes f (v :: pathVars) pool1 (if leftFirst then iR else iL) with
              | none => simp [hs] at h
              | some pool2 =>
                simp only [hs] at h
                cases h
                have h1 := (ih hf).1
                have h2 := (ih hs).1
                refine ⟨fun x hx => List.mem_cons_of_mem _ (h2 (h1 hx)), List.mem_cons_self⟩
          · simp at h

private theorem poolClosed_cons_mem {n : Nat} {nodes : List (PoolResNode n)}
    {pool : List Nat} (hclosed : PoolClosed nodes pool) (x u : Nat) (hu : u ∈ pool) :
    match nodes[u]? with
    | some (.resolve _ iL iR _ _) => iL ∈ x :: pool ∧ iR ∈ x :: pool
    | _ => True := by
  have h := hclosed u hu
  cases hu_nd : nodes[u]? with
  | none => simp
  | some nd_u =>
    cases nd_u with
    | leaf _ => simp
    | resolve _ a b _ _ =>
      simp only [hu_nd] at h
      exact ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩

/-- `poolDFSCheck` preserves `PoolClosed` from input pool to output pool. -/
theorem poolDFSCheck_poolClosed {n : Nat} (nodes : List (PoolResNode n)) :
    ∀ {fuel : Nat} {pathVars : List (Fin n)} {pool pool' : List Nat} {idx : Nat},
      PoolClosed nodes pool →
      poolDFSCheck nodes fuel pathVars pool idx = some pool' →
      PoolClosed nodes pool' := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ h
    simp [poolDFSCheck] at h
  | succ f ih =>
    intro pathVars pool pool' idx hclosed h
    simp only [poolDFSCheck] at h
    split at h
    · cases h
      exact hclosed
    · cases hnd : nodes[idx]? with
      | none => simp [hnd] at h
      | some nd =>
        simp only [hnd] at h
        cases nd with
        | leaf c =>
          cases h
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · simp [hnd]
          · exact poolClosed_cons_mem hclosed idx u hu'
        | resolve v iL iR leftFirst c =>
          simp only at h
          split at h
          · cases hf : poolDFSCheck nodes f (v :: pathVars) pool (if leftFirst then iL else iR) with
            | none => simp [hf] at h
            | some pool1 =>
              simp only [hf] at h
              cases hs : poolDFSCheck nodes f (v :: pathVars) pool1 (if leftFirst then iR else iL) with
              | none => simp [hs] at h
              | some pool2 =>
                simp only [hs] at h
                cases h
                have hcl1 := ih hclosed hf
                have hcl2 := ih hcl1 hs
                have h1mem := (poolDFSCheck_pool_subset nodes hf).2
                have h1in2 := (poolDFSCheck_pool_subset nodes hs).1 h1mem
                have h2mem := (poolDFSCheck_pool_subset nodes hs).2
                intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · simp only [hnd]
                  cases leftFirst
                  · exact ⟨List.mem_cons_of_mem _ h2mem, List.mem_cons_of_mem _ h1in2⟩
                  · exact ⟨List.mem_cons_of_mem _ h1in2, List.mem_cons_of_mem _ h2mem⟩
                · exact poolClosed_cons_mem hcl2 idx u hu'
          · simp at h

private theorem poolDFSCheck_sub_of_closed {n : Nat} (nodes : List (PoolResNode n)) :
    ∀ {fuel : Nat} {pathVars : List (Fin n)} {poolA poolB poolA' : List Nat} {idx : Nat},
      PoolClosed nodes poolB →
      poolA ⊆ poolB →
      idx ∈ poolB →
      poolDFSCheck nodes fuel pathVars poolA idx = some poolA' →
      poolA' ⊆ poolB := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ h
    simp [poolDFSCheck] at h
  | succ f ih =>
    intro pathVars poolA poolB poolA' idx hclosed hsub hidx h
    simp only [poolDFSCheck] at h
    split at h
    · cases h
      exact hsub
    · cases hnd : nodes[idx]? with
      | none => simp [hnd] at h
      | some nd =>
        simp only [hnd] at h
        cases nd with
        | leaf c =>
          cases h
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hidx
          · exact hsub hu'
        | resolve v iL iR leftFirst c =>
          simp only at h
          split at h
          · have hchildren := hclosed idx hidx
            simp only [hnd] at hchildren
            have hfirst_mem : (if leftFirst then iL else iR) ∈ poolB := by
              cases leftFirst <;> [exact hchildren.2; exact hchildren.1]
            have hsecond_mem : (if leftFirst then iR else iL) ∈ poolB := by
              cases leftFirst <;> [exact hchildren.1; exact hchildren.2]
            cases hf : poolDFSCheck nodes f (v :: pathVars) poolA (if leftFirst then iL else iR) with
            | none => simp [hf] at h
            | some pool1 =>
              simp only [hf] at h
              cases hs : poolDFSCheck nodes f (v :: pathVars) pool1 (if leftFirst then iR else iL) with
              | none => simp [hs] at h
              | some pool2 =>
                simp only [hs] at h
                cases h
                have h1sub : pool1 ⊆ poolB := ih hclosed hsub hfirst_mem hf
                have h2sub : pool2 ⊆ poolB := ih hclosed h1sub hsecond_mem hs
                intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact hidx
                · exact h2sub hu'
          · simp at h

/-- Adding already-closed nodes to the pool preserves `poolDFSCheck` success and output closure. -/
theorem poolDFSCheck_mono_pool {n : Nat} (nodes : List (PoolResNode n)) :
    ∀ {fuel : Nat} {pathVars : List (Fin n)} {poolA poolB poolA' : List Nat} {idx : Nat},
      PoolClosed nodes poolB →
      poolA ⊆ poolB →
      poolDFSCheck nodes fuel pathVars poolA idx = some poolA' →
      ∃ poolB',
        poolDFSCheck nodes fuel pathVars poolB idx = some poolB' ∧
        PoolClosed nodes poolB' ∧
        poolA' ⊆ poolB' := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ h
    simp [poolDFSCheck] at h
  | succ f ih =>
    intro pathVars poolA poolB poolA' idx hclosed hsub h
    by_cases hidxB : idx ∈ poolB
    · refine ⟨poolB, ?_, hclosed, poolDFSCheck_sub_of_closed nodes hclosed hsub hidxB h⟩
      simp [poolDFSCheck, hidxB]
    · have hidxA : idx ∉ poolA := fun ha => hidxB (hsub ha)
      simp only [poolDFSCheck, hidxA, ite_false] at h
      cases hnd : nodes[idx]? with
      | none => simp [hnd] at h
      | some nd =>
        simp only [hnd] at h
        cases nd with
        | leaf c =>
          cases h
          refine ⟨idx :: poolB, ?_, ?_, ?_⟩
          · simp [poolDFSCheck, hidxB, hnd]
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · simp [hnd]
            · exact poolClosed_cons_mem hclosed idx u hu'
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub hu')
        | resolve v iL iR leftFirst c =>
          simp only at h
          split at h
          · rename_i hcond
            cases hf : poolDFSCheck nodes f (v :: pathVars) poolA (if leftFirst then iL else iR) with
            | none => simp [hf] at h
            | some pool1A =>
              simp only [hf] at h
              cases hs : poolDFSCheck nodes f (v :: pathVars) pool1A (if leftFirst then iR else iL) with
              | none => simp [hs] at h
              | some pool2A =>
                simp only [hs] at h
                cases h
                rcases ih hclosed hsub hf with ⟨pool1B, hfB, hcl1B, hsub1⟩
                rcases ih hcl1B hsub1 hs with ⟨pool2B, hsB, hcl2B, hsub2⟩
                have h1mem : (if leftFirst then iL else iR) ∈ pool1B :=
                  (poolDFSCheck_pool_subset nodes hfB).2
                have h1in2 : (if leftFirst then iL else iR) ∈ pool2B :=
                  (poolDFSCheck_pool_subset nodes hsB).1 h1mem
                have h2mem : (if leftFirst then iR else iL) ∈ pool2B :=
                  (poolDFSCheck_pool_subset nodes hsB).2
                refine ⟨idx :: pool2B, ?_, ?_, ?_⟩
                · simp [poolDFSCheck, hidxB, hnd, hcond, hfB, hsB]
                · intro u hu
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · simp only [hnd]
                    cases leftFirst
                    · exact ⟨List.mem_cons_of_mem _ h2mem, List.mem_cons_of_mem _ h1in2⟩
                    · exact ⟨List.mem_cons_of_mem _ h1in2, List.mem_cons_of_mem _ h2mem⟩
                  · exact poolClosed_cons_mem hcl2B idx u hu'
                · intro u hu
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (hsub2 hu')
          · simp at h

/-- Increasing the fuel budget preserves a succeeding `poolDFSCheck` return value verbatim. -/
theorem poolDFSCheck_fuel_mono {n : Nat} (nodes : List (PoolResNode n)) :
    ∀ {fuel1 fuel2 : Nat} {pathVars : List (Fin n)} {pool pool' : List Nat} {idx : Nat},
      fuel1 ≤ fuel2 →
      poolDFSCheck nodes fuel1 pathVars pool idx = some pool' →
      poolDFSCheck nodes fuel2 pathVars pool idx = some pool' := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro _ _ _ _ _ _ h
    simp [poolDFSCheck] at h
  | succ f1 ih =>
    intro fuel2 pathVars pool pool' idx hle h
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      have hf12 : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
      simp only [poolDFSCheck] at h ⊢
      split at h
      · rename_i hmem
        simp only [hmem, ite_true]
        exact h
      · rename_i hnmem
        simp only [hnmem, ite_false]
        cases hnd : nodes[idx]? with
        | none => simp [hnd] at h
        | some nd =>
          simp only [hnd] at h ⊢
          cases nd with
          | leaf c => exact h
          | resolve v iL iR leftFirst c =>
            simp only at h ⊢
            split at h
            · rename_i hcond
              simp only [hcond]
              cases hf : poolDFSCheck nodes f1 (v :: pathVars) pool (if leftFirst then iL else iR) with
              | none => simp [hf] at h
              | some pool1 =>
                simp only [hf] at h
                cases hs : poolDFSCheck nodes f1 (v :: pathVars) pool1 (if leftFirst then iR else iL) with
                | none => simp [hs] at h
                | some pool2 =>
                  simp only [hs] at h
                  have hf' := ih hf12 hf
                  have hs' := ih hf12 hs
                  simp only [hf', hs']
                  exact h
            · simp at h

/-- `poolDFSCheck` depends only on nodes at indices `≤ idx` when starting from `idx`. -/
theorem poolDFSCheck_agree_le {n : Nat} (nodes1 nodes2 : List (PoolResNode n)) :
    ∀ {fuel : Nat} {pathVars : List (Fin n)} {pool : List Nat} {idx : Nat},
      (∀ i ≤ idx, nodes1[i]? = nodes2[i]?) →
      poolDFSCheck nodes1 fuel pathVars pool idx = poolDFSCheck nodes2 fuel pathVars pool idx := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _
    rfl
  | succ f ih =>
    intro pathVars pool idx hagree
    simp only [poolDFSCheck]
    split
    · rfl
    · rw [← hagree idx (Nat.le_refl idx)]
      cases hnd : nodes1[idx]? with
      | none => rfl
      | some nd =>
        cases nd with
        | leaf c => rfl
        | resolve v iL iR leftFirst c =>
          simp only
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hLlt : iL < idx := hcond.1.1
            have hRlt : iR < idx := hcond.1.2
            cases leftFirst
            · simp only [Bool.false_eq_true, ite_false]
              have h1 := ih (pathVars := v :: pathVars) (pool := pool) (idx := iR)
                (fun i hi => hagree i (Nat.le_of_lt (Nat.lt_of_le_of_lt hi hRlt)))
              rw [h1]
              cases poolDFSCheck nodes2 f (v :: pathVars) pool iR with
              | none => rfl
              | some pool1 =>
                simp only
                rw [ih (pathVars := v :: pathVars) (pool := pool1) (idx := iL)
                  (fun i hi => hagree i (Nat.le_of_lt (Nat.lt_of_le_of_lt hi hLlt)))]
            · simp only [ite_true]
              have h1 := ih (pathVars := v :: pathVars) (pool := pool) (idx := iL)
                (fun i hi => hagree i (Nat.le_of_lt (Nat.lt_of_le_of_lt hi hLlt)))
              rw [h1]
              cases poolDFSCheck nodes2 f (v :: pathVars) pool iL with
              | none => rfl
              | some pool1 =>
                simp only
                rw [ih (pathVars := v :: pathVars) (pool := pool1) (idx := iR)
                  (fun i hi => hagree i (Nat.le_of_lt (Nat.lt_of_le_of_lt hi hRlt)))]
          · rfl

/-- Shifting child node indices in a single `PoolResNode`. -/
def shiftPoolNode {n : Nat} (off : Nat) : PoolResNode n → PoolResNode n
  | .leaf c => .leaf c
  | .resolve v iL iR leftFirst c => .resolve v (iL + off) (iR + off) leftFirst c

/-- Clause invariance of `shiftPoolNode`. -/
theorem shiftPoolNode_clause {n : Nat} (off : Nat) (nd : PoolResNode n) :
    (shiftPoolNode off nd).clause = nd.clause := by
  cases nd <;> rfl

/-- Complete Van Gelder pool resolution refutation of a CNF. -/
structure PoolResProof {n : Nat} (cnf : CNF n) where
  -- Topologically ordered DAG nodes.
  nodes : List (PoolResNode n)
  -- Every node is locally valid (axiom, standard resolution, or degenerate resolution).
  valid : poolStepsValid cnf [] nodes = true
  -- Depth-first regular traversal succeeds from the root node.
  dfsOk : (poolDFSCheck nodes nodes.length [] [] (nodes.length - 1)).isSome = true
  -- The DAG is nonempty.
  nonempty : nodes ≠ []
  -- The root (last) node derives the empty clause.
  last_nil : (nodes.getLast nonempty).clause = []

/-- Proof size (number of nodes in the pool resolution DAG). -/
def PoolResProof.size {n : Nat} {cnf : CNF n} (π : PoolResProof cnf) : Nat :=
  π.nodes.length

/-- Every pool resolution proof has size at least `1`. -/
theorem PoolResProof.one_le_size {n : Nat} {cnf : CNF n} (π : PoolResProof cnf) :
    1 ≤ π.size :=
  Nat.pos_of_ne_zero (fun h => π.nonempty (List.eq_nil_of_length_eq_zero h))

/-- Choice-free soundness of `PoolResProof`. -/
theorem poolRes_sound {n : Nat} {cnf : CNF n} (π : PoolResProof cnf) : cnf.Unsatisfiable := by
  intro a
  by_cases ha : cnf.eval a = true
  · have hlast_mem : π.nodes.getLast π.nonempty ∈ π.nodes := List.getLast_mem π.nonempty
    have hlast_eval := poolStepsValid_sound_eval a ha (fun _ h => by cases h) π.valid _ hlast_mem
    rw [π.last_nil] at hlast_eval
    simp [Clause.eval] at hlast_eval
  · cases he : cnf.eval a with
    | false => rfl
    | true => exact False.elim (ha he)

/-- Soundness of `PoolResProof` against the `unSatWord` binary refutation language. -/
theorem poolRes_sound_unSatWord {n : Nat} {cnf : CNF n} (π : PoolResProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (poolRes_sound π)

/-- Pool resolution as a `CNFProofSystem`. -/
def poolResSystem : CNFProofSystem where
  Proof cnf := PoolResProof cnf
  size π := π.size
  sound π := poolRes_sound π

private def poolNodeToDAGStep {n : Nat} (prevC : List (Clause n)) : PoolResNode n → DAGResStep n
  | .leaf c => .axiomClause c
  | .resolve v iL iR _ c =>
    let cL := prevC.getD iL []
    let cR := prevC.getD iR []
    if memBool ⟨v, true⟩ cL && memBool ⟨v, false⟩ cR &&
       cL.all (fun l => decide (l = ⟨v, true⟩) || memBool l c) &&
       cR.all (fun l => decide (l = ⟨v, false⟩) || memBool l c)
    then .resolve v iL iR c
    else if !(memBool ⟨v, true⟩ cL) && cL.all (fun l => memBool l c)
    then .weaken iL c
    else .weaken iR c

private def poolToDAGStepsAux {n : Nat} :
    List (Clause n) → List (PoolResNode n) → List (DAGResStep n)
  | _, [] => []
  | prevC, nd :: rest =>
    let s := poolNodeToDAGStep prevC nd
    s :: poolToDAGStepsAux (prevC ++ [nd.clause]) rest

private theorem poolNodeToDAGStep_clause {n : Nat} (prevC : List (Clause n)) (nd : PoolResNode n) :
    (poolNodeToDAGStep prevC nd).clause = nd.clause := by
  cases nd with
  | leaf c => rfl
  | resolve v iL iR _ c =>
    simp only [poolNodeToDAGStep]
    split <;> [rfl; split <;> rfl]

private theorem poolToDAGStepsAux_length {n : Nat} (prevC : List (Clause n))
    (nds : List (PoolResNode n)) :
    (poolToDAGStepsAux prevC nds).length = nds.length := by
  induction nds generalizing prevC with
  | nil => rfl
  | cons nd rest ih => simp [poolToDAGStepsAux, ih]

private theorem poolToDAGStepsAux_getLast {n : Nat} (prevC : List (Clause n))
    (nds : List (PoolResNode n)) (hne : nds ≠ []) :
    let hne' : poolToDAGStepsAux prevC nds ≠ [] :=
      fun h => hne (List.eq_nil_of_length_eq_zero (by rw [← poolToDAGStepsAux_length prevC nds, h]; rfl))
    ((poolToDAGStepsAux prevC nds).getLast hne').clause = (nds.getLast hne).clause := by
  induction nds generalizing prevC with
  | nil => contradiction
  | cons nd rest ih =>
    cases rest with
    | nil =>
      simp [poolToDAGStepsAux, poolNodeToDAGStep_clause]
    | cons r rs =>
      have hrec := ih (prevC ++ [nd.clause]) (List.cons_ne_nil r rs)
      simpa [poolToDAGStepsAux, List.getLast_cons (List.cons_ne_nil _ _)] using hrec

private theorem memBool_eq_decide {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBool x xs = decide (x ∈ xs) := by
  cases h : memBool x xs
  · symm
    exact decide_eq_false (fun hx => by rw [← memBool_iff_mem] at hx; rw [hx] at h; cases h)
  · symm
    exact decide_eq_true (memBool_iff_mem.mp h)

private theorem poolToDAGStepsAux_valid {n : Nat} {cnf : CNF n} :
    ∀ (prevC : List (Clause n)) (nds : List (PoolResNode n)),
      poolStepsValid cnf prevC nds = true →
      dagStepsValid cnf prevC (poolToDAGStepsAux prevC nds) = true := by
  intro prevC nds
  induction nds generalizing prevC with
  | nil =>
    intro _
    rfl
  | cons nd rest ih =>
    intro hvalid
    simp only [poolStepsValid, Bool.and_eq_true] at hvalid
    simp only [poolToDAGStepsAux, dagStepsValid, Bool.and_eq_true]
    have hstep_valid : (poolNodeToDAGStep prevC nd).isValid cnf prevC = true := by
      have h1 := hvalid.1
      cases nd with
      | leaf c =>
        simp only [poolNodeToDAGStep, DAGResStep.isValid]
        simp only [poolStepValid] at h1
        exact decide_eq_true (memBool_iff_mem.mp h1)
      | resolve v iL iR _ c =>
        simp only [poolStepValid, Bool.and_eq_true, decide_eq_true_eq] at h1
        rcases h1 with ⟨⟨hiL, hiR⟩, hcases⟩
        simp only [Bool.or_eq_true] at hcases
        have hcL_eq : prevC[iL] = prevC.getD iL [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]; rfl
        have hcR_eq : prevC[iR] = prevC.getD iR [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiR]; rfl
        simp only [poolNodeToDAGStep]
        split
        · rename_i hstd
          simp only [Bool.and_eq_true] at hstd
          simp only [DAGResStep.isValid, List.getElem?_eq_getElem hiL,
            List.getElem?_eq_getElem hiR, Bool.and_eq_true]
          rw [hcL_eq, hcR_eq]
          refine ⟨⟨⟨decide_eq_true (memBool_iff_mem.mp hstd.1.1.1),
              decide_eq_true (memBool_iff_mem.mp hstd.1.1.2)⟩, ?_⟩, ?_⟩
          · exact List.all_eq_true.mpr (fun lt hlt => by
              have hmem := List.all_eq_true.mp hstd.1.2 lt hlt
              simp only [Bool.or_eq_true, decide_eq_true_eq, memBool_iff_mem] at hmem
              rcases hmem with rfl | hmemc
              · simp
              · simp [decide_eq_true hmemc])
          · exact List.all_eq_true.mpr (fun lt hlt => by
              have hmem := List.all_eq_true.mp hstd.2 lt hlt
              simp only [Bool.or_eq_true, decide_eq_true_eq, memBool_iff_mem] at hmem
              rcases hmem with rfl | hmemc
              · simp
              · simp [decide_eq_true hmemc])
        · split
          · rename_i hdegL
            simp only [Bool.and_eq_true] at hdegL
            simp only [DAGResStep.isValid, List.getElem?_eq_getElem hiL]
            rw [hcL_eq]
            exact List.all_eq_true.mpr (fun lt hlt =>
              decide_eq_true (memBool_iff_mem.mp (List.all_eq_true.mp hdegL.2 lt hlt)))
          · rename_i hnstd hndegL
            have hdegR_sub : (prevC.getD iR []).all (fun l => memBool l c) = true := by
              rcases hcases with (hstd | hL) | hR
              · exact False.elim (hnstd hstd)
              · exact False.elim (hndegL hL)
              · exact (Bool.and_eq_true_iff.mp hR).2
            simp only [DAGResStep.isValid, List.getElem?_eq_getElem hiR]
            rw [hcR_eq]
            exact List.all_eq_true.mpr (fun lt hlt =>
              decide_eq_true (memBool_iff_mem.mp (List.all_eq_true.mp hdegR_sub lt hlt)))
    refine ⟨hstep_valid, ?_⟩
    rw [poolNodeToDAGStep_clause]
    exact ih (prevC ++ [nd.clause]) hvalid.2

/-- Linear-size compilation of any `PoolResProof` into a `DAGResProof`. -/
def poolResToDAGRes {n : Nat} {cnf : CNF n} (π : PoolResProof cnf) : DAGResProof cnf where
  steps := poolToDAGStepsAux [] π.nodes
  valid := poolToDAGStepsAux_valid [] π.nodes π.valid
  nonempty := fun h => π.nonempty (List.eq_nil_of_length_eq_zero (by
    rw [← poolToDAGStepsAux_length [] π.nodes, h]; rfl))
  last_nil := by
    rw [poolToDAGStepsAux_getLast [] π.nodes π.nonempty]
    exact π.last_nil

/-- Size preservation for `poolResToDAGRes`: `(poolResToDAGRes π).size = π.size`. -/
theorem poolResToDAGRes_size {n : Nat} {cnf : CNF n} (π : PoolResProof cnf) :
    (poolResToDAGRes π).size = π.size :=
  poolToDAGStepsAux_length [] π.nodes

/-- Linear translation from `PoolResProof` to `DAGResProof`. -/
theorem poolRes_to_dagRes {n : Nat} {cnf : CNF n} (π : PoolResProof cnf) :
    ∃ δ : DAGResProof cnf, δ.size ≤ π.size :=
  ⟨poolResToDAGRes π, Nat.le_of_eq (poolResToDAGRes_size π)⟩

/-- `DAGRes` p-simulates `PoolRes`. -/
theorem dagRes_p_simulates_poolRes : PSimulates dagResSystem poolResSystem := by
  refine ⟨1, 1, ?_⟩
  dsimp only [dagResSystem, poolResSystem]
  intro n cnf π
  refine ⟨poolResToDAGRes π, ?_⟩
  have hsz : (poolResToDAGRes π).size = π.size := poolResToDAGRes_size π
  dsimp only [DAGResProof.size, PoolResProof.size] at hsz ⊢
  rw [Nat.pow_one, Nat.one_mul, hsz]
  omega

private def robpNodeToPoolNode {n : Nat} (prevC : List (Clause n)) : ROBPNode n → PoolResNode n
  | .sink c => .leaf c
  | .branch v onF onT =>
    .resolve v onF onT true (robpNodeToDAGStep prevC (.branch v onF onT)).clause

private def robpToPoolNodesAux {n : Nat} :
    List (Clause n) → List (ROBPNode n) → List (PoolResNode n)
  | _, [] => []
  | prevC, nd :: rest =>
    let pnd := robpNodeToPoolNode prevC nd
    pnd :: robpToPoolNodesAux (prevC ++ [pnd.clause]) rest

private theorem robpNodeToPoolNode_clause {n : Nat} (prevC : List (Clause n)) (nd : ROBPNode n) :
    (robpNodeToPoolNode prevC nd).clause = (robpNodeToDAGStep prevC nd).clause := by
  cases nd <;> rfl

private theorem robpToPoolNodesAux_length {n : Nat} (prevC : List (Clause n))
    (nds : List (ROBPNode n)) :
    (robpToPoolNodesAux prevC nds).length = nds.length := by
  induction nds generalizing prevC with
  | nil => rfl
  | cons nd rest ih => simp [robpToPoolNodesAux, ih]

private theorem robpToPoolNodesAux_eq_robpToDAGStepsAux_clauses {n : Nat} :
    ∀ (prevC : List (Clause n)) (nds : List (ROBPNode n)),
      (robpToPoolNodesAux prevC nds).map PoolResNode.clause =
        (robpToDAGStepsAux prevC nds).map DAGResStep.clause := by
  intro prevC nds
  induction nds generalizing prevC with
  | nil => rfl
  | cons nd rest ih =>
    simp only [robpToPoolNodesAux, robpToDAGStepsAux, List.map_cons, robpNodeToPoolNode_clause]
    rw [ih]

private theorem robpToPoolNodesAux_take {n : Nat} :
    ∀ (prevC : List (Clause n)) (nds : List (ROBPNode n)) (k : Nat),
      (robpToPoolNodesAux prevC nds).take k = robpToPoolNodesAux prevC (nds.take k) := by
  intro prevC nds k
  induction nds generalizing prevC k with
  | nil => simp [robpToPoolNodesAux]
  | cons nd rest ih =>
    cases k with
    | zero => simp [robpToPoolNodesAux]
    | succ k' => simp [robpToPoolNodesAux, ih]

private theorem robpToDAGStepsAux_take {n : Nat} :
    ∀ (prevC : List (Clause n)) (nds : List (ROBPNode n)) (k : Nat),
      (robpToDAGStepsAux prevC nds).take k = robpToDAGStepsAux prevC (nds.take k) := by
  intro prevC nds k
  induction nds generalizing prevC k with
  | nil => simp [robpToDAGStepsAux]
  | cons nd rest ih =>
    cases k with
    | zero => simp [robpToDAGStepsAux]
    | succ k' => simp [robpToDAGStepsAux, ih]

private theorem robpToPoolNodesAux_getElem? {n : Nat} :
    ∀ (prevC : List (Clause n)) (nds : List (ROBPNode n)) (i : Nat),
      let pnds := robpToPoolNodesAux prevC nds
      pnds[i]? =
        match nds[i]? with
        | none => (none : Option (PoolResNode n))
        | some (.sink c) => some (.leaf c)
        | some (.branch v onF onT) =>
          let prev' := prevC ++ ((robpToDAGStepsAux prevC (nds.take i)).map DAGResStep.clause)
          some (.resolve v onF onT true (robpNodeToDAGStep prev' (.branch v onF onT)).clause) := by
  intro prevC nds
  induction nds generalizing prevC with
  | nil =>
    intro i
    simp [robpToPoolNodesAux]
  | cons nd rest ih =>
    intro i
    cases i with
    | zero =>
      cases nd with
      | sink c => simp [robpToPoolNodesAux, robpNodeToPoolNode]
      | branch v onF onT => simp [robpToPoolNodesAux, robpNodeToPoolNode, robpToDAGStepsAux]
    | succ j =>
      simp only [robpToPoolNodesAux, List.getElem?_cons_succ, List.take_succ_cons]
      have hrec := ih (prevC ++ [(robpNodeToPoolNode prevC nd).clause]) j
      dsimp only at hrec
      rw [hrec]
      cases nds_j : rest[j]? with
      | none => rfl
      | some ndj =>
        cases ndj with
        | sink c => rfl
        | branch v onF onT =>
          simp only [robpNodeToPoolNode_clause, robpToDAGStepsAux, List.map_cons, List.append_assoc,
            List.cons_append, List.nil_append]

private theorem robpToPoolNodesAux_getLast {n : Nat} (prevC : List (Clause n))
    (nds : List (ROBPNode n)) (hne : nds ≠ []) :
    let hne' : robpToPoolNodesAux prevC nds ≠ [] :=
      fun h => hne (List.eq_nil_of_length_eq_zero (by rw [← robpToPoolNodesAux_length prevC nds, h]; rfl))
    let hneD : robpToDAGStepsAux prevC nds ≠ [] :=
      fun h => hne (List.eq_nil_of_length_eq_zero (by rw [← robpToDAGStepsAux_length prevC nds, h]; rfl))
    ((robpToPoolNodesAux prevC nds).getLast hne').clause =
      ((robpToDAGStepsAux prevC nds).getLast hneD).clause := by
  induction nds generalizing prevC with
  | nil => contradiction
  | cons nd rest ih =>
    cases rest with
    | nil => simp [robpToPoolNodesAux, robpToDAGStepsAux, robpNodeToPoolNode_clause]
    | cons r rs =>
      have hrec := ih (prevC ++ [(robpNodeToDAGStep prevC nd).clause]) (List.cons_ne_nil r rs)
      simpa [robpToDAGStepsAux, robpToPoolNodesAux, robpNodeToPoolNode_clause,
        List.getLast_cons (List.cons_ne_nil _ _)] using hrec

private theorem robpToDAGStepsAux_valid_at {n : Nat} {cnf : CNF n} :
    ∀ (prevC : List (Clause n)) (nds : List (ROBPNode n)) (i : Nat) {nd : ROBPNode n},
      dagStepsValid cnf prevC (robpToDAGStepsAux prevC nds) = true →
      nds[i]? = some nd →
      let prev' := prevC ++ (robpToDAGStepsAux prevC (nds.take i)).map DAGResStep.clause
      (robpNodeToDAGStep prev' nd).isValid cnf prev' = true := by
  intro prevC nds
  induction nds generalizing prevC with
  | nil =>
    intro i _ _ hget
    simp at hget
  | cons x xs ih =>
    intro i nd hv hget
    simp only [robpToDAGStepsAux, dagStepsValid, Bool.and_eq_true] at hv
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simpa [robpToDAGStepsAux] using hv.1
    | succ j =>
      simp only [List.getElem?_cons_succ] at hget
      have hrec := ih (prevC ++ [(robpNodeToDAGStep prevC x).clause]) j hv.2 hget
      simpa [robpToDAGStepsAux, List.append_assoc] using hrec

private theorem searchROBP_poolStepsValid {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) :
    poolStepsValid cnf [] (robpToPoolNodesAux [] B.nodes) = true := by
  let πReg := searchROBPToRegularRes B
  have hdag : dagStepsValid cnf [] (robpToDAGStepsAux [] B.nodes) = true := πReg.valid
  rw [poolStepsValid_iff_forall]
  intro i hi
  have hiB : i < B.nodes.length := by
    simpa [robpToPoolNodesAux_length] using hi
  obtain ⟨nd, hget⟩ : ∃ nd, B.nodes[i]? = some nd := ⟨B.nodes[i], List.getElem?_eq_getElem hiB⟩
  let pnds := robpToPoolNodesAux [] B.nodes
  have hpnd : pnds[i] = robpNodeToPoolNode
      ((robpToDAGStepsAux [] (B.nodes.take i)).map DAGResStep.clause) nd := by
    have hg := robpToPoolNodesAux_getElem? [] B.nodes i
    dsimp only at hg
    rw [hget] at hg
    have hidx : pnds[i]? = some pnds[i] := List.getElem?_eq_getElem hi
    rw [hidx] at hg
    cases nd with
    | sink c =>
      simp only [Option.some.injEq] at hg
      rw [hg]; rfl
    | branch v onF onT =>
      simp only [List.nil_append, Option.some.injEq] at hg
      rw [hg]; rfl
  have hprevC : (pnds.take i).map PoolResNode.clause =
      (robpToDAGStepsAux [] (B.nodes.take i)).map DAGResStep.clause := by
    dsimp only [pnds]
    rw [robpToPoolNodesAux_take, robpToPoolNodesAux_eq_robpToDAGStepsAux_clauses]
  change poolStepValid cnf ((pnds.take i).map PoolResNode.clause) pnds[i] = true
  rw [hpnd, hprevC]
  have hstep_dag := robpToDAGStepsAux_valid_at [] B.nodes i hdag hget
  simp only [List.nil_append] at hstep_dag
  have hprev_len : ((robpToDAGStepsAux [] (B.nodes.take i)).map DAGResStep.clause).length = i := by
    rw [List.length_map, robpToDAGStepsAux_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hiB)]
  have hrobp := robpNodesValid_at B.valid hget
  cases nd with
  | sink c =>
    simp only [robpNodeToPoolNode, poolStepValid]
    simp only [robpNodeToDAGStep, DAGResStep.isValid] at hstep_dag
    exact memBool_iff_mem.mpr (of_decide_eq_true hstep_dag)
  | branch v onF onT =>
    rcases hrobp with ⟨honF, honT, _⟩
    set prevC := (robpToDAGStepsAux [] (B.nodes.take i)).map DAGResStep.clause
    have honF_len : onF < prevC.length := by omega
    have honT_len : onT < prevC.length := by omega
    let cF := prevC.getD onF []
    let cT := prevC.getD onT []
    have hcF_eq : prevC[onF]? = some cF := by
      dsimp only [cF]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem honF_len]
      rfl
    have hcT_eq : prevC[onT]? = some cT := by
      dsimp only [cT]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem honT_len]
      rfl
    change poolStepValid cnf prevC
      (.resolve v onF onT true (robpNodeToDAGStep prevC (.branch v onF onT)).clause) = true
    cases hbL : memBool ⟨v, true⟩ cF with
    | false =>
      have hbL' : memBool ⟨v, true⟩ (prevC.getD onF []) = false := hbL
      simp only [robpNodeToDAGStep, hbL', Bool.false_and, Bool.false_eq_true, ite_false,
        Bool.not_false, ite_true, DAGResStep.clause]
      simp only [poolStepValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨honF_len, honT_len⟩, Or.inl (Or.inr ⟨?_, ?_⟩)⟩
      · rw [hbL']; rfl
      · exact List.all_eq_true.mpr (fun l hl => memBool_iff_mem.mpr hl)
    | true =>
      have hbL' : memBool ⟨v, true⟩ (prevC.getD onF []) = true := hbL
      cases hbR : memBool ⟨v, false⟩ cT with
      | false =>
        have hbR' : memBool ⟨v, false⟩ (prevC.getD onT []) = false := hbR
        simp only [robpNodeToDAGStep, hbL', hbR', Bool.and_false, Bool.false_eq_true, ite_false,
          Bool.not_true, DAGResStep.clause]
        simp only [poolStepValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨⟨honF_len, honT_len⟩, Or.inr ⟨?_, ?_⟩⟩
        · rw [hbR']; rfl
        · exact List.all_eq_true.mpr (fun l hl => memBool_iff_mem.mpr hl)
      | true =>
        have hbR' : memBool ⟨v, false⟩ (prevC.getD onT []) = true := hbR
        simp only [robpNodeToDAGStep, hbL', hbR', Bool.and_self, ite_true] at hstep_dag ⊢
        simp only [DAGResStep.isValid, hcF_eq, hcT_eq, Bool.and_eq_true] at hstep_dag
        simp only [DAGResStep.clause, poolStepValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨⟨honF_len, honT_len⟩, Or.inl (Or.inl ⟨⟨⟨hbL', hbR'⟩, ?_⟩, ?_⟩)⟩
        · exact List.all_eq_true.mpr (fun lt hlt => by
            have hmem := List.all_eq_true.mp hstep_dag.1.2 lt hlt
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem ⊢
            rcases hmem with rfl | hmemc
            · exact Or.inl rfl
            · exact Or.inr (memBool_iff_mem.mpr hmemc))
        · exact List.all_eq_true.mpr (fun lt hlt => by
            have hmem := List.all_eq_true.mp hstep_dag.2 lt hlt
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem ⊢
            rcases hmem with rfl | hmemc
            · exact Or.inl rfl
            · exact Or.inr (memBool_iff_mem.mpr hmemc))

private theorem searchROBP_dfsOk_aux {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) :
    ∀ idx, idx < B.nodes.length →
      ∀ fuel pathVars pool, idx + 1 ≤ fuel →
        (∀ x ∈ pathVars, x ∉ robpQueriedAt B.nodes idx) →
        (poolDFSCheck (robpToPoolNodesAux [] B.nodes) fuel pathVars pool idx).isSome = true := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx fuel pathVars pool hfuel hdisj
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [poolDFSCheck]
      by_cases hmem : idx ∈ pool
      · simp [hmem]
      · simp only [hmem, ite_false]
        obtain ⟨nd, hget⟩ : ∃ nd, B.nodes[idx]? = some nd :=
          ⟨B.nodes[idx], List.getElem?_eq_getElem hidx⟩
        have hpnd := robpToPoolNodesAux_getElem? [] B.nodes idx
        rw [hget] at hpnd
        have hrobp := robpNodesValid_at B.valid hget
        cases nd with
        | sink c =>
          simp only at hpnd
          rw [hpnd]
          simp
        | branch v onF onT =>
          simp only at hpnd
          rw [hpnd]
          rcases hrobp with ⟨honF, honT, hvF, hvT, hq⟩
          have hv_mem_q : v ∈ robpQueriedAt B.nodes idx := by
            rw [hq]
            exact List.mem_cons_self
          have hv_nmem : v ∉ pathVars := fun hv_in => hdisj v hv_in hv_mem_q
          have hv_mbf : memBool v pathVars = false := by
            cases hm : memBool v pathVars with
            | false => rfl
            | true => exact False.elim (hv_nmem (memBool_iff_mem.mp hm))
          have hcond : (decide (onF < idx) && decide (onT < idx) && !(memBool v pathVars)) = true := by
            simp [honF, honT, hv_mbf]
          have hdisjF : ∀ x ∈ v :: pathVars, x ∉ robpQueriedAt B.nodes onF := by
            intro x hx hxq
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hvF hxq
            · apply hdisj x hx'
              rw [hq]
              exact List.mem_cons_of_mem _ (List.mem_append_left _ hxq)
          have hdisjT : ∀ x ∈ v :: pathVars, x ∉ robpQueriedAt B.nodes onT := by
            intro x hx hxq
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hvT hxq
            · apply hdisj x hx'
              rw [hq]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ hxq)
          have ihF := ih onF honF (by omega) f (v :: pathVars) pool (by omega) hdisjF
          simp only [hcond, ite_true]
          cases hf : poolDFSCheck (robpToPoolNodesAux [] B.nodes) f (v :: pathVars) pool onF with
          | none => simp [hf] at ihF
          | some pool1 =>
            have ihT := ih onT honT (by omega) f (v :: pathVars) pool1 (by omega) hdisjT
            simp only
            cases hs : poolDFSCheck (robpToPoolNodesAux [] B.nodes) f (v :: pathVars) pool1 onT with
            | none => simp [hs] at ihT
            | some pool2 => simp

/-- Linear-size compilation of any `SearchROBP` into a `PoolResProof`. -/
def searchROBPToPoolRes {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) : PoolResProof cnf where
  nodes := robpToPoolNodesAux [] B.nodes
  valid := searchROBP_poolStepsValid B
  dfsOk := by
    have hpos : 0 < B.nodes.length := Nat.pos_of_ne_zero (fun h => B.nonempty (List.eq_nil_of_length_eq_zero h))
    rw [robpToPoolNodesAux_length]
    apply searchROBP_dfsOk_aux B (B.nodes.length - 1) (by omega)
    · omega
    · intro x hx
      cases hx
  nonempty := fun h => B.nonempty (List.eq_nil_of_length_eq_zero (by
    rw [← robpToPoolNodesAux_length [] B.nodes, h]; rfl))
  last_nil := by
    rw [robpToPoolNodesAux_getLast [] B.nodes B.nonempty]
    exact (searchROBPToRegularRes B).last_nil

/-- Size preservation for `searchROBPToPoolRes`. -/
theorem searchROBPToPoolRes_size {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) :
    (searchROBPToPoolRes B).size = B.size :=
  robpToPoolNodesAux_length [] B.nodes

/-- Linear embedding of `SearchROBP` into `PoolResProof`. -/
theorem searchROBP_to_poolRes {n : Nat} {cnf : CNF n} (B : SearchROBP cnf) :
    ∃ π : PoolResProof cnf, π.size ≤ B.size :=
  ⟨searchROBPToPoolRes B, Nat.le_of_eq (searchROBPToPoolRes_size B)⟩

/-- Embedding of `RegularResProof` into `PoolResProof` with `size ≤ π.size`. -/
theorem regularRes_to_poolRes {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) :
    ∃ π' : PoolResProof cnf, π'.size ≤ π.size := by
  obtain ⟨B, hB⟩ := regularRes_to_searchROBP π
  exact ⟨searchROBPToPoolRes B, Nat.le_trans (Nat.le_of_eq (searchROBPToPoolRes_size B)) hB⟩

/-- `PoolRes` p-simulates `RegularRes`. -/
theorem poolRes_p_simulates_regularRes : PSimulates poolResSystem regularResSystem := by
  refine ⟨1, 1, ?_⟩
  intro n cnf π
  obtain ⟨π', hsz⟩ := regularRes_to_poolRes π
  refine ⟨π', ?_⟩
  simp only [poolResSystem, regularResSystem, Nat.pow_one, Nat.one_mul]
  omega

/-- Linear embedding of `TreeResProof` into `PoolResProof`. -/
theorem treeRes_to_poolRes {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    ∃ π : PoolResProof cnf, π.size ≤ 2 * t.tree.leaves ∧ π.size ≤ 2 * t.tree.size := by
  obtain ⟨πr, h1, h2⟩ := treeRes_to_regularRes t
  obtain ⟨πp, hp⟩ := regularRes_to_poolRes πr
  exact ⟨πp, Nat.le_trans hp h1, Nat.le_trans hp h2⟩

/-- `PoolRes` p-simulates `TreeRes`. -/
theorem poolRes_p_simulates_treeRes : PSimulates poolResSystem treeResSystem := by
  refine ⟨2, 1, ?_⟩
  intro n cnf t
  obtain ⟨πp, _, hsz⟩ := treeRes_to_poolRes t
  refine ⟨πp, ?_⟩
  dsimp only [poolResSystem, treeResSystem]
  rw [Nat.pow_one]
  omega

/-- Incremental bottom-up builder for `PoolResProof` DAGs. -/
structure PoolBuilder {n : Nat} (cnf : CNF n) where
  -- Accumulated nodes in topological order.
  nodes : List (PoolResNode n)
  -- Derived clauses corresponding to `nodes`.
  clauses : List (Clause n)
  -- Node list and clause list always have equal length.
  len_eq : nodes.length = clauses.length
  -- Cached clause list equals `nodes.map PoolResNode.clause`.
  clauses_eq : clauses = nodes.map PoolResNode.clause
  -- All accumulated nodes satisfy local pool-resolution step validity.
  valid : poolStepsValid cnf [] nodes = true

/-- Extension preorder on `PoolBuilder`: `b₂` appends zero or more nodes onto `b₁`. -/
def PoolBuilder.Extends {n : Nat} {cnf : CNF n} (b₁ b₂ : PoolBuilder cnf) : Prop :=
  ∃ tail : List (PoolResNode n), b₂.nodes = b₁.nodes ++ tail

/-- Reflexivity of `PoolBuilder.Extends`. -/
theorem PoolBuilder.extends_refl {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf) :
    b.Extends b :=
  ⟨[], (List.append_nil _).symm⟩

/-- Transitivity of `PoolBuilder.Extends`. -/
theorem PoolBuilder.extends_trans {n : Nat} {cnf : CNF n} {b₁ b₂ b₃ : PoolBuilder cnf}
    (h12 : b₁.Extends b₂) (h23 : b₂.Extends b₃) : b₁.Extends b₃ := by
  rcases h12 with ⟨t12, h12⟩
  rcases h23 with ⟨t23, h23⟩
  exact ⟨t12 ++ t23, by rw [h23, h12, List.append_assoc]⟩

/-- Extending a `PoolBuilder` preserves all previously added nodes. -/
theorem PoolBuilder.getElem?_eq_of_extends {n : Nat} {cnf : CNF n}
    {b₁ b₂ : PoolBuilder cnf} (hext : b₁.Extends b₂) {i : Nat} (hi : i < b₁.nodes.length) :
    b₂.nodes[i]? = b₁.nodes[i]? := by
  rcases hext with ⟨tail, h⟩
  rw [h, List.getElem?_append_left hi]

/-- Extending a `PoolBuilder` preserves all previously derived clauses (`getD`). -/
theorem PoolBuilder.clause_getD_eq_of_extends {n : Nat} {cnf : CNF n}
    {b₁ b₂ : PoolBuilder cnf} (hext : b₁.Extends b₂) {i : Nat} (hi : i < b₁.nodes.length) :
    b₂.clauses.getD i [] = b₁.clauses.getD i [] := by
  rcases hext with ⟨tail, h⟩
  rw [b₂.clauses_eq, b₁.clauses_eq, h, List.map_append]
  have hi' : i < (b₁.nodes.map PoolResNode.clause).length := by
    simpa [List.length_map] using hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi']

/-- Extending a `PoolBuilder` preserves `poolDFSCheck` evaluations rooted strictly inside `b₁`. -/
theorem PoolBuilder.dfs_eq_of_extends {n : Nat} {cnf : CNF n}
    {b₁ b₂ : PoolBuilder cnf} (hext : b₁.Extends b₂)
    {fuel : Nat} {pathVars : List (Fin n)} {pool : List Nat} {idx : Nat}
    (hidx : idx < b₁.nodes.length) :
    poolDFSCheck b₂.nodes fuel pathVars pool idx =
      poolDFSCheck b₁.nodes fuel pathVars pool idx := by
  apply poolDFSCheck_agree_le
  intro i hi
  exact PoolBuilder.getElem?_eq_of_extends hext (Nat.lt_of_le_of_lt hi hidx)

/-- The empty `PoolBuilder`. -/
def PoolBuilder.empty {n : Nat} (cnf : CNF n) : PoolBuilder cnf where
  nodes := []
  clauses := []
  len_eq := rfl
  clauses_eq := rfl
  valid := rfl

/-- Append an input axiom clause leaf to a `PoolBuilder`. -/
def PoolBuilder.pushLeaf {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (c : Clause n) (hc : c ∈ cnf) : PoolBuilder cnf where
  nodes := b.nodes ++ [.leaf c]
  clauses := b.clauses ++ [c]
  len_eq := by simp [b.len_eq]
  clauses_eq := by simp [b.clauses_eq, PoolResNode.clause]
  valid := by
    rw [poolStepsValid_append, b.valid, Bool.true_and]
    simp [poolStepsValid, poolStepValid, memBool_iff_mem, hc]

/-- Extension theorem for `PoolBuilder.pushLeaf`. -/
theorem PoolBuilder.pushLeaf_extends {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (c : Clause n) (hc : c ∈ cnf) : b.Extends (b.pushLeaf c hc) :=
  ⟨[.leaf c], rfl⟩

/-- Clause recorded at the index pushed by `pushLeaf`. -/
theorem PoolBuilder.pushLeaf_clause {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (c : Clause n) (hc : c ∈ cnf) :
    (b.pushLeaf c hc).clauses.getD b.nodes.length [] = c := by
  have hle : b.clauses.length ≤ b.nodes.length := Nat.le_of_eq b.len_eq.symm
  simp only [PoolBuilder.pushLeaf]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, b.len_eq]
  simp

/-- Append a valid resolution node (standard or degenerate) to a `PoolBuilder`. -/
def PoolBuilder.pushResolve {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool) (c : Clause n)
    (hstep : poolStepValid cnf b.clauses (.resolve v iL iR leftFirst c) = true) :
    PoolBuilder cnf where
  nodes := b.nodes ++ [.resolve v iL iR leftFirst c]
  clauses := b.clauses ++ [c]
  len_eq := by simp [b.len_eq]
  clauses_eq := by simp [b.clauses_eq, PoolResNode.clause]
  valid := by
    rw [poolStepsValid_append, b.valid, Bool.true_and]
    simp only [List.nil_append, poolStepsValid, Bool.and_true, ← b.clauses_eq]
    exact hstep

/-- Extension theorem for `PoolBuilder.pushResolve`. -/
theorem PoolBuilder.pushResolve_extends {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool) (c : Clause n)
    (hstep : poolStepValid cnf b.clauses (.resolve v iL iR leftFirst c) = true) :
    b.Extends (b.pushResolve v iL iR leftFirst c hstep) :=
  ⟨[.resolve v iL iR leftFirst c], rfl⟩

/-- Clause recorded at the index pushed by `pushResolve`. -/
theorem PoolBuilder.pushResolve_clause {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool) (c : Clause n)
    (hstep : poolStepValid cnf b.clauses (.resolve v iL iR leftFirst c) = true) :
    (b.pushResolve v iL iR leftFirst c hstep).clauses.getD b.nodes.length [] = c := by
  have hle : b.clauses.length ≤ b.nodes.length := Nat.le_of_eq b.len_eq.symm
  simp only [PoolBuilder.pushResolve]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, b.len_eq]
  simp

/-- Helper constructing `poolStepValid = true` for standard resolution on `b.clauses`. -/
theorem poolStepValid_std_of_mem {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool) (c : Clause n)
    (hL : iL < prev.length) (hR : iR < prev.length)
    (hpL : ⟨v, true⟩ ∈ prev.getD iL [])
    (hpR : ⟨v, false⟩ ∈ prev.getD iR [])
    (hsubL : ∀ l ∈ prev.getD iL [], l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ prev.getD iR [], l = ⟨v, false⟩ ∨ l ∈ c) :
    poolStepValid cnf prev (.resolve v iL iR leftFirst c) = true := by
  simp only [poolStepValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨hL, hR⟩, Or.inl (Or.inl ⟨⟨⟨memBool_iff_mem.mpr hpL, memBool_iff_mem.mpr hpR⟩, ?_⟩, ?_⟩)⟩
  · exact List.all_eq_true.mpr (fun l hl => by
      rcases hsubL l hl with rfl | hlc
      · simp
      · simp [memBool_iff_mem.mpr hlc])
  · exact List.all_eq_true.mpr (fun l hl => by
      rcases hsubR l hl with rfl | hlc
      · simp
      · simp [memBool_iff_mem.mpr hlc])

/-- Helper constructing `poolStepValid = true` for left-degenerate resolution on `b.clauses`. -/
theorem poolStepValid_degL_of_mem {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool) (c : Clause n)
    (hL : iL < prev.length) (hR : iR < prev.length)
    (hnpL : ⟨v, true⟩ ∉ prev.getD iL [])
    (hsubL : ∀ l ∈ prev.getD iL [], l ∈ c) :
    poolStepValid cnf prev (.resolve v iL iR leftFirst c) = true := by
  simp only [poolStepValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨hL, hR⟩, Or.inl (Or.inr ⟨?_, ?_⟩)⟩
  · have hmem : memBool ⟨v, true⟩ (prev.getD iL []) = false := by
      cases hm : memBool ⟨v, true⟩ (prev.getD iL [])
      · rfl
      · exact False.elim (hnpL (memBool_iff_mem.mp hm))
    rw [hmem]
    rfl
  · exact List.all_eq_true.mpr (fun l hl => memBool_iff_mem.mpr (hsubL l hl))

/-- Helper constructing `poolStepValid = true` for right-degenerate resolution on `b.clauses`. -/
theorem poolStepValid_degR_of_mem {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool) (c : Clause n)
    (hL : iL < prev.length) (hR : iR < prev.length)
    (hnpR : ⟨v, false⟩ ∉ prev.getD iR [])
    (hsubR : ∀ l ∈ prev.getD iR [], l ∈ c) :
    poolStepValid cnf prev (.resolve v iL iR leftFirst c) = true := by
  simp only [poolStepValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨hL, hR⟩, Or.inr ⟨?_, ?_⟩⟩
  · have hmem : memBool ⟨v, false⟩ (prev.getD iR []) = false := by
      cases hm : memBool ⟨v, false⟩ (prev.getD iR [])
      · rfl
      · exact False.elim (hnpR (memBool_iff_mem.mp hm))
    rw [hmem]
    rfl
  · exact List.all_eq_true.mpr (fun l hl => memBool_iff_mem.mpr (hsubR l hl))

/-- Finalize a `PoolBuilder` whose last clause is `[]` and passes `poolDFSCheck` into a `PoolResProof`. -/
def PoolBuilder.toProof {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (hne : b.nodes ≠ [])
    (hlast : (b.nodes.getLast hne).clause = [])
    (hdfs : (poolDFSCheck b.nodes b.nodes.length [] [] (b.nodes.length - 1)).isSome = true) :
    PoolResProof cnf where
  nodes := b.nodes
  valid := b.valid
  dfsOk := hdfs
  nonempty := hne
  last_nil := hlast

end PNP.PoolResolution
