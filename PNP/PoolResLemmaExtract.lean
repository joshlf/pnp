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
import PNP.OrderingPrincipleSeparation
import PNP.RegularVsDAGResolution
import PNP.PoolResolutionCore
import PNP.PoolResStageElim

/-!
# Pool Resolution Lemma Extraction and Outside-Vertex Lifting

This module implements the pool-memoized 3-cycle extraction and outside-vertex repair layer for
the polynomial-size `PoolResProof (ajpuGtCNF k)` construction on top of `PNP.PoolResStageElim`:

* `remPool` and `poolStateExtendBuilder`: remaining unresolved canonical 3-cycle count and
  builder extension on `PoolState`.
* `duplicateAtEnd`: single-node normalization ensuring the derived empty clause resides at the
  terminal node index required by `PoolBuilder.toProof`.
* `deriveCycLemma` and `processWList`: caching guarded 3-cycle lemmas in `≤ 3` nodes and
  recursively lifting witness edges `w → mid → tgt` in `≤ 6` nodes per outside vertex.

All definitions and theorems are constructive up to standard Lean axioms (`0` `sorry`).
-/

namespace PNP.PoolResLemmaExtract

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RegularResAndROBP hiding treeResSystem
open PNP.OrderingPrincipleSeparation
open PNP.RegularVsDAGResolution
open PNP.PoolResolution
open PNP.PoolResStageElim

/-! ## Section 1: Pool-State Updates, `remPool`, and Final-Node Normalization -/

/-- Number of canonical 3-cycle clauses `(a, b, c)` not yet cached in `st.cycMap`. -/
def remPool {k : Nat} (st : PoolState k) : Nat :=
  (canonTriples k).countP (fun t => (st.cycMap t.1 t.2.1 t.2.2).isNone)

/-- Upper bound `remPool st ≤ (canonTriples k).length`. -/
theorem remPool_le_canon {k : Nat} (st : PoolState k) :
    remPool st ≤ (canonTriples k).length :=
  List.countP_le_length

private theorem countP_le_of_imp {α : Type} {p q : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, q x = true → p x = true) → xs.countP q ≤ xs.countP p
  | [], _ => Nat.le_refl 0
  | y :: ys, hmono => by
    have ih := countP_le_of_imp ys (fun z hz => hmono z (List.mem_cons_of_mem _ hz))
    have hy := hmono y List.mem_cons_self
    simp only [List.countP_cons]
    by_cases hqy : q y = true
    · have hpy := hy hqy
      simp only [hqy, hpy, ite_true]
      omega
    · have hqf : q y = false := Bool.eq_false_iff.mpr hqy
      have hqt : (if q y = true then 1 else 0) = 0 := by simp [hqf]
      have hpt : (if p y = true then 1 else 0) ≤ 1 := by split <;> omega
      omega

private theorem countP_lt_of_flip {α : Type} {xs : List α} {p q : α → Bool} {x0 : α}
    (hx : x0 ∈ xs) (hp : p x0 = true) (hq : q x0 = false)
    (hmono : ∀ x ∈ xs, q x = true → p x = true) :
    xs.countP q < xs.countP p := by
  induction xs with
  | nil => cases hx
  | cons x xs' ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hxs
    · rw [hp, hq]
      have hle := countP_le_of_imp xs' (fun z hz => hmono z (List.mem_cons_of_mem _ hz))
      simp only [ite_true, Bool.false_eq_true, ite_false]
      omega
    · have ih' := ih hxs (fun z hz => hmono z (List.mem_cons_of_mem _ hz))
      have hx' := hmono x List.mem_cons_self
      by_cases hqx : q x = true
      · have hpx := hx' hqx
        simp only [hqx, hpx, ite_true]
        omega
      · have hqf : q x = false := Bool.eq_false_iff.mpr hqx
        have hqt : (if q x = true then 1 else 0) = 0 := by simp [hqf]
        have hpt : (if p x = true then 1 else 0) ≤ 1 := by split <;> omega
        omega

/-- Extend the underlying `PoolBuilder` of a `PoolState` while preserving cached pools and maps. -/
def poolStateExtendBuilder {k : Nat} (st : PoolState k)
    (b' : PoolBuilder (ajpuGtCNF k)) (hext : st.builder.Extends b') : PoolState k :=
  have h := poolState_extend_builder st b' hext
  { builder := b'
    pool := st.pool
    cycMap := st.cycMap
    transMap := st.transMap
    pool_lt := h.1
    pool_closed := h.2.1
    cyc_ok := h.2.2.1
    trans_ok := h.2.2.2 }

/-- Extending only the builder leaves `remPool` unchanged. -/
theorem remPool_extendBuilder {k : Nat} (st : PoolState k)
    (b' : PoolBuilder (ajpuGtCNF k)) (hext : st.builder.Extends b') :
    remPool (poolStateExtendBuilder st b' hext) = remPool st := rfl

private def poolStateWithCyc {k : Nat} (st : PoolState k)
    (b' : PoolBuilder (ajpuGtCNF k)) (hext : st.builder.Extends b')
    (pool' : List Nat) (hsub : st.pool ⊆ pool')
    (hlt' : ∀ u ∈ pool', u < b'.nodes.length) (hcl' : PoolClosed b'.nodes pool')
    (ca cb cc : Fin (ajpuN k)) (idx : Nat)
    (hidx_lt : idx < b'.nodes.length) (hidx_mem : idx ∈ pool')
    (hidx_cl : ∀ lt ∈ b'.clauses.getD idx [], lt ∈ cycClause (ajpuN k) ca cb cc) :
    PoolState k :=
  have h := poolState_extend_builder st b' hext
  { builder := b'
    pool := pool'
    cycMap := fun a b0 c => if a = ca ∧ b0 = cb ∧ c = cc then some idx else st.cycMap a b0 c
    transMap := st.transMap
    pool_lt := hlt'
    pool_closed := hcl'
    cyc_ok := fun a b0 c u hu => by
      split at hu
      · rename_i heq
        cases hu
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨hidx_lt, hidx_mem, hidx_cl⟩
      · obtain ⟨ha, hb, hc⟩ := h.2.2.1 a b0 c u hu
        exact ⟨ha, hsub hb, hc⟩
    trans_ok := fun a b0 c u hu => by
      obtain ⟨ha, hb, hc⟩ := h.2.2.2 a b0 c u hu
      exact ⟨ha, hsub hb, hc⟩ }

private theorem remPool_withCyc_lt {k : Nat} (st : PoolState k)
    (b' : PoolBuilder (ajpuGtCNF k)) (hext : st.builder.Extends b')
    (pool' : List Nat) (hsub : st.pool ⊆ pool')
    (hlt' : ∀ u ∈ pool', u < b'.nodes.length) (hcl' : PoolClosed b'.nodes pool')
    (ca cb cc : Fin (ajpuN k)) (hab : ca.val < cb.val) (hac : ca.val < cc.val) (hbc : cb ≠ cc)
    (hnone : st.cycMap ca cb cc = none) (idx : Nat)
    (hidx_lt : idx < b'.nodes.length) (hidx_mem : idx ∈ pool')
    (hidx_cl : ∀ lt ∈ b'.clauses.getD idx [], lt ∈ cycClause (ajpuN k) ca cb cc) :
    remPool (poolStateWithCyc st b' hext pool' hsub hlt' hcl' ca cb cc idx
      hidx_lt hidx_mem hidx_cl) < remPool st := by
  apply countP_lt_of_flip (x0 := (ca, cb, cc))
  · exact mem_canonTriples_iff.mpr ⟨hab, hac, hbc⟩
  · simp [hnone]
  · dsimp only [poolStateWithCyc]
    simp
  · intro t _ hq
    dsimp only [poolStateWithCyc] at hq
    split at hq
    · cases hq
    · exact hq

private theorem remPool_withCyc_le {k : Nat} (st st' : PoolState k)
    (ca cb cc : Fin (ajpuN k)) (hab : ca.val < cb.val) (hac : ca.val < cc.val) (hbc : cb ≠ cc)
    (hnone : st.cycMap ca cb cc = none) (hsome : (st'.cycMap ca cb cc).isSome = true)
    (hmono : ∀ a b0 c, (st'.cycMap a b0 c).isNone = true → (st.cycMap a b0 c).isNone = true) :
    remPool st' ≤ remPool st - 1 := by
  apply Nat.le_sub_one_of_lt
  apply countP_lt_of_flip (x0 := (ca, cb, cc))
  · exact mem_canonTriples_iff.mpr ⟨hab, hac, hbc⟩
  · simp [hnone]
  · cases heq : st'.cycMap ca cb cc with
    | none => simp [heq] at hsome
    | some _ => rfl
  · intro t _ hq
    exact hmono t.1 t.2.1 t.2.2 hq

private theorem poolDFSCheck_fuel_mono {n : Nat} (nodes : List (PoolResNode n)) :
    ∀ {f₁ f₂ : Nat} {pv : List (Fin n)} {pool pool' : List Nat} {idx : Nat},
      f₁ ≤ f₂ → poolDFSCheck nodes f₁ pv pool idx = some pool' →
      poolDFSCheck nodes f₂ pv pool idx = some pool' := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ _ _ _ h; simp [poolDFSCheck] at h
  | succ f₁' ih =>
    intro f₂ pv pool pool' idx hle h
    cases f₂ with
    | zero => omega
    | succ f₂' =>
      simp only [poolDFSCheck] at h ⊢
      split at h
      · rename_i hmem; simp only [hmem, ite_true]; exact h
      · rename_i hmem; simp only [hmem, ite_false]
        cases hnd : nodes[idx]? with
        | none => simp only [hnd] at h; cases h
        | some nd =>
          simp only [hnd] at h ⊢
          cases nd with
          | leaf c => exact h
          | resolve v iL iR lf c =>
            dsimp only at h ⊢
            split at h
            · rename_i hok
              simp only [hok]
              split at h
              · cases h
              · rename_i pool1 hf
                split at h
                · cases h
                · rename_i pool2 hs
                  have hf2 := ih (f₂ := f₂') (by omega) hf
                  have hs2 := ih (f₂ := f₂') (by omega) hs
                  rw [hf2]
                  dsimp only
                  rw [hs2]
                  exact h
            · simp at h

private theorem poolStepValid_take_to_full {n : Nat} (cnf : CNF n) (clauses : List (Clause n))
    (idx : Nat) (hidx : idx ≤ clauses.length) (nd : PoolResNode n)
    (hv : poolStepValid cnf (clauses.take idx) nd = true) :
    poolStepValid cnf clauses nd = true := by
  cases nd with
  | leaf c => exact hv
  | resolve v iL iR lf c =>
    simp only [poolStepValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    rcases hv with ⟨⟨hiL, hiR⟩, hrest⟩
    rw [List.length_take, Nat.min_eq_left hidx] at hiL hiR
    have hiL_f : iL < clauses.length := Nat.lt_of_lt_of_le hiL hidx
    have hiR_f : iR < clauses.length := Nat.lt_of_lt_of_le hiR hidx
    have hgetL : (clauses.take idx).getD iL [] = clauses.getD iL [] := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiL]
    have hgetR : (clauses.take idx).getD iR [] = clauses.getD iR [] := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiR]
    rw [hgetL, hgetR] at hrest
    exact ⟨⟨hiL_f, hiR_f⟩, hrest⟩

/-- Copy empty-clause node `idx` to the end of `b` (`+ ≤ 1` node) when not already last,
preserving validity and `poolDFSCheck` closure for `PoolBuilder.toProof`. -/
def duplicateAtEnd {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (idx : Nat) (hidx : idx < b.nodes.length)
    (hcl : b.clauses.getD idx [] = [])
    (hdfs : ∃ pool', poolDFSCheck b.nodes b.nodes.length [] [] idx = some pool') :
    { b' : PoolBuilder cnf //
      ∃ hne : b'.nodes ≠ [],
        b'.nodes.length ≤ b.nodes.length + 1 ∧
        (b'.nodes.getLast hne).clause = [] ∧
        (poolDFSCheck b'.nodes b'.nodes.length [] [] (b'.nodes.length - 1)).isSome = true } :=
  if hlast : idx = b.nodes.length - 1 then
    ⟨b, by
      have hne : b.nodes ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨hne, by omega, ?_, ?_⟩
      · rw [List.getLast_eq_getElem]
        have hget_last : b.nodes[b.nodes.length - 1]? = b.nodes[idx]? := by rw [← hlast]
        have hc1 : (b.nodes[b.nodes.length - 1]'(by omega)).clause = b.clauses.getD idx [] := by
          rw [b.clauses_eq, List.getD_eq_getElem?_getD, List.getElem?_map, ← hget_last,
            List.getElem?_eq_getElem (by omega)]
          rfl
        rw [hc1, hcl]
      · rcases hdfs with ⟨pool', hp⟩
        rw [← hlast, hp]
        rfl⟩
  else
    match hnd : b.nodes[idx]? with
    | none => absurd (List.getElem?_eq_none_iff.mp hnd) (by omega)
    | some (.leaf c) =>
      have hc_nil : c = [] := by
        have h1 : b.clauses.getD idx [] = c := by
          rw [b.clauses_eq, List.getD_eq_getElem?_getD, List.getElem?_map, hnd]
          rfl
        exact h1.symm.trans hcl
      have hv_idx := (poolStepsValid_iff_forall cnf b.nodes).mp b.valid idx hidx
      have hget : b.nodes[idx] = .leaf c := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem hidx, hnd]
      have hmem_cnf : [] ∈ cnf := by
        rw [hget, hc_nil] at hv_idx
        simpa [poolStepValid, pool_memBool_iff] using hv_idx
      let b' := b.pushLeaf [] hmem_cnf
      ⟨b', by
        have hne : b'.nodes ≠ [] := by simp [b', PoolBuilder.pushLeaf]
        refine ⟨hne, by simp [b', PoolBuilder.pushLeaf], ?_, ?_⟩
        · simp [b', PoolBuilder.pushLeaf, PoolResNode.clause]
        · have hlen : b'.nodes.length = b.nodes.length + 1 := by simp [b', PoolBuilder.pushLeaf]
          have hget' : b'.nodes[b.nodes.length]? = some (.leaf []) := by
            simp [b', PoolBuilder.pushLeaf]
          have hsub : b'.nodes.length - 1 = b.nodes.length := by omega
          rw [hsub]
          cases hf : b'.nodes.length with
          | zero => omega
          | succ f =>
            simp [poolDFSCheck, hget']⟩
    | some (.resolve v iL iR lf c) =>
      have hc_nil : c = [] := by
        have h1 : b.clauses.getD idx [] = c := by
          rw [b.clauses_eq, List.getD_eq_getElem?_getD, List.getElem?_map, hnd]
          rfl
        exact h1.symm.trans hcl
      have hv_idx := (poolStepsValid_iff_forall cnf b.nodes).mp b.valid idx hidx
      have hget : b.nodes[idx] = .resolve v iL iR lf c := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem hidx, hnd]
      have hv' : poolStepValid cnf ((b.nodes.take idx).map PoolResNode.clause)
          (.resolve v iL iR lf []) = true := by
        rw [hget, hc_nil] at hv_idx
        exact hv_idx
      have hstep : poolStepValid cnf b.clauses (.resolve v iL iR lf []) = true := by
        have hv_take : poolStepValid cnf (b.clauses.take idx) (.resolve v iL iR lf []) = true := by
          rwa [b.clauses_eq, ← List.map_take]
        exact poolStepValid_take_to_full cnf b.clauses idx (by rw [← b.len_eq]; omega) _ hv_take
      let b' := b.pushResolve v iL iR lf [] hstep
      ⟨b', by
        have hne : b'.nodes ≠ [] := by simp [b', PoolBuilder.pushResolve]
        refine ⟨hne, by simp [b', PoolBuilder.pushResolve], ?_, ?_⟩
        · simp [b', PoolBuilder.pushResolve, PoolResNode.clause]
        · rcases hdfs with ⟨pool', hp⟩
          have hlen_pos : 0 < b.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx
          cases hf0 : b.nodes.length with
          | zero => omega
          | succ f0 =>
            rw [hf0] at hp
            simp only [poolDFSCheck, List.not_mem_nil, ↓reduceIte, hnd] at hp
            split at hp
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              rcases hcond with ⟨⟨hiL, hiR⟩, _⟩
              have hiL' : iL < b.nodes.length := Nat.lt_trans hiL hidx
              have hiR' : iR < b.nodes.length := Nat.lt_trans hiR hidx
              split at hp
              · cases hp
              · rename_i pool1 hf
                split at hp
                · cases hp
                · rename_i pool2 hs
                  have hext : b.Extends b' := b.pushResolve_extends v iL iR lf [] hstep
                  have hfirst_lt : (if lf then iL else iR) < b.nodes.length := by
                    cases lf <;> simpa using ‹_›
                  have hsecond_lt : (if lf then iR else iL) < b.nodes.length := by
                    cases lf <;> simpa using ‹_›
                  have hf_ext : poolDFSCheck b'.nodes (f0 + 1) [v] [] (if lf then iL else iR) =
                      some pool1 := by
                    rw [PoolBuilder.dfs_eq_of_extends hext hfirst_lt]
                    exact poolDFSCheck_fuel_mono b.nodes (Nat.le_succ f0) hf
                  have hs_ext : poolDFSCheck b'.nodes (f0 + 1) [v] pool1 (if lf then iR else iL) =
                      some pool2 := by
                    rw [PoolBuilder.dfs_eq_of_extends hext hsecond_lt]
                    exact poolDFSCheck_fuel_mono b.nodes (Nat.le_succ f0) hs
                  have hlen' : b'.nodes.length = b.nodes.length + 1 := by
                    simp [b', PoolBuilder.pushResolve]
                  have hget' : b'.nodes[b.nodes.length]? = some (.resolve v iL iR lf []) := by
                    simp [b', PoolBuilder.pushResolve]
                  have hcond' : (decide (iL < b.nodes.length) && decide (iR < b.nodes.length) &&
                      !(memBool v ([] : List (Fin n)))) = true := by
                    simp [hiL', hiR', memBool]
                  have hdfs' : poolDFSCheck b'.nodes b'.nodes.length [] [] (b'.nodes.length - 1) =
                      some (b.nodes.length :: pool2) := by
                    rw [hlen', hf0, Nat.add_sub_cancel]
                    have hmem_nil : f0 + 1 ∉ ([] : List Nat) := List.not_mem_nil
                    have hget'' : b'.nodes[f0 + 1]? = some (.resolve v iL iR lf []) := by
                      simpa [hf0] using hget'
                    have hcond'' : (decide (iL < f0 + 1) && decide (iR < f0 + 1) &&
                        !(memBool v ([] : List (Fin n)))) = true := by
                      simpa [hf0] using hcond'
                    conv_lhs => unfold poolDFSCheck
                    rw [ite_eq_right_of_eq_false _ _ (eq_false hmem_nil), hget'']
                    dsimp only
                    rw [ite_eq_left_iff.mpr (fun h => absurd hcond'' h), hf_ext]
                    dsimp only
                    rw [hs_ext]
                  rw [hdfs']
                  rfl
            · simp at hp⟩

/-! ## Section 2: Pool 3-Cycle Lemma Derivation, Transitivity Refutation, and Vertex Lifting -/

/-- Derive canonical 3-cycle clause `cycClause (ajpuN k) a b0 c` into `st.pool` in `≤ 3` nodes
and cache its node index in `st.cycMap`. -/
def deriveCycLemma {k : Nat} (st : PoolState k)
    (a b0 c : Fin (ajpuN k))
    (hab : a ≠ b0) (hbc : b0 ≠ c) (hac : a ≠ c)
    (_hmap : st.cycMap (canonCyclicTriple a b0 c).1 (canonCyclicTriple a b0 c).2.1
      (canonCyclicTriple a b0 c).2.2 = none) :
    PoolState k × Nat :=
  let props := canonCyclicTriple_props hab hbc hac
  let abc := canonCyclicTriple a b0 c
  let ca := abc.1
  let cb := abc.2.1
  let cc := abc.2.2
  let r := ajpuRho k ca cb cc
  let edges := [gtVar (ajpuN k) ca cb, gtVar (ajpuN k) cb cc, gtVar (ajpuN k) cc ca]
  if hin : r ∈ edges then
    let b1 := st.builder.pushLeaf (ajpuCycleNeg k ca cb cc)
      (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
    let idx := st.builder.nodes.length
    let pool' := idx :: st.pool
    have hlt' : ∀ u ∈ pool', u < b1.nodes.length := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp [idx, b1, PoolBuilder.pushLeaf]
      · have := st.pool_lt u hu'; simp [b1, PoolBuilder.pushLeaf]; omega
    have hcl' : PoolClosed b1.nodes pool' := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp [idx, b1, PoolBuilder.pushLeaf]
      · have hcl_u := (poolState_extend_builder st b1 (st.builder.pushLeaf_extends _ _)).2.1 u hu'
        cases hnd : b1.nodes[u]? with
        | none => trivial
        | some nd =>
          cases nd with
          | leaf _ => trivial
          | resolve _ iL iR _ _ =>
            simp only [hnd] at hcl_u
            exact ⟨List.mem_cons_of_mem _ hcl_u.1, List.mem_cons_of_mem _ hcl_u.2⟩
    have hidx_cl : ∀ lt ∈ b1.clauses.getD idx [], lt ∈ cycClause (ajpuN k) ca cb cc := by
      intro lt hlt
      rw [st.builder.pushLeaf_clause] at hlt
      simp only [ajpuCycleNeg, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · simp only [edges, List.mem_cons, List.mem_nil_iff, or_false] at hin
        rcases hin with heq | heq | heq <;> dsimp only [r] at heq <;> rw [heq]
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    (poolStateWithCyc st b1 (st.builder.pushLeaf_extends _ _) pool'
      (fun _ hx => List.mem_cons_of_mem _ hx)
      hlt' hcl' ca cb cc idx (by simp [idx, b1, PoolBuilder.pushLeaf]) List.mem_cons_self hidx_cl, idx)
  else
    let b1 := st.builder.pushLeaf (ajpuCyclePos k ca cb cc)
      (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
    let b2 := b1.pushLeaf (ajpuCycleNeg k ca cb cc)
      (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
    let iL := st.builder.nodes.length
    let iR := b1.nodes.length
    have hL : iL < b2.nodes.length := by simp [iL, b1, b2, PoolBuilder.pushLeaf]
    have hR : iR < b2.nodes.length := by simp [iR, b1, b2, PoolBuilder.pushLeaf]
    let b3 := resolveOnPivot b2 r iL iR true hL hR
    let idx := b2.nodes.length
    let hext03 : st.builder.Extends b3 :=
      PoolBuilder.extends_trans (st.builder.pushLeaf_extends _ _)
        (PoolBuilder.extends_trans (b1.pushLeaf_extends _ _) (resolveOnPivot_extends b2 r iL iR true hL hR))
    let pool' := idx :: iR :: iL :: st.pool
    have hlt' : ∀ u ∈ pool', u < b3.nodes.length := fun u hu => by
      have hlen2 : b2.nodes.length = st.builder.nodes.length + 2 := by simp [b1, b2, PoolBuilder.pushLeaf]
      have hlen3 : b3.nodes.length = b2.nodes.length + 1 := resolveOnPivot_length _ _ _ _ _ _ _
      rcases List.mem_cons.mp hu with rfl | hu1
      · omega
      · rcases List.mem_cons.mp hu1 with rfl | hu2
        · simp [iR, b1, PoolBuilder.pushLeaf]; omega
        · rcases List.mem_cons.mp hu2 with rfl | hu3
          · omega
          · have := st.pool_lt u hu3; omega
    have hcl' : PoolClosed b3.nodes pool' := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu1
      · obtain ⟨c, hc⟩ := resolveOnPivot_node_at b2 r iL iR true hL hR
        rw [hc]
        refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          List.mem_cons_of_mem _ List.mem_cons_self⟩
      · rcases List.mem_cons.mp hu1 with rfl | hu2
        · have hext23 := resolveOnPivot_extends b2 r iL iR true hL hR
          rw [PoolBuilder.getElem?_eq_of_extends hext23 hR]
          simp [iR, b1, b2, PoolBuilder.pushLeaf]
        · rcases List.mem_cons.mp hu2 with rfl | hu3
          · have hext13 := PoolBuilder.extends_trans (b1.pushLeaf_extends _ _)
              (resolveOnPivot_extends b2 r iL iR true hL hR)
            have hiL_lt : iL < b1.nodes.length := by simp [iL, b1, PoolBuilder.pushLeaf]
            rw [PoolBuilder.getElem?_eq_of_extends hext13 hiL_lt]
            simp [iL, b1, PoolBuilder.pushLeaf]
          · have hcl_u := (poolState_extend_builder st b3 hext03).2.1 u hu3
            cases hnd : b3.nodes[u]? with
            | none => trivial
            | some nd =>
              cases nd with
              | leaf _ => trivial
              | resolve _ aL aR _ _ =>
                simp only [hnd] at hcl_u
                exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hcl_u.1)),
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hcl_u.2))⟩
    have hidx_cl : ∀ lt ∈ b3.clauses.getD idx [], lt ∈ cycClause (ajpuN k) ca cb cc := by
      intro lt hlt
      rcases resolveOnPivot_clause_sub b2 r iL iR true hL hR lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
      · have hext12 : b1.Extends b2 := b1.pushLeaf_extends _ _
        have hiL1 : iL < b1.nodes.length := by simp [iL, b1, PoolBuilder.pushLeaf]
        rw [PoolBuilder.clause_getD_eq_of_extends hext12 hiL1, st.builder.pushLeaf_clause] at hlL
        simp only [ajpuCyclePos, List.mem_cons, List.mem_nil_iff, or_false] at hlL
        rcases hlL with rfl | rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact absurd rfl hneL
      · rw [b1.pushLeaf_clause] at hlR
        simp only [ajpuCycleNeg, List.mem_cons, List.mem_nil_iff, or_false] at hlR
        rcases hlR with rfl | rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact absurd rfl hneR
    (poolStateWithCyc st b3 hext03 pool'
      (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      hlt' hcl' ca cb cc idx (by rw [resolveOnPivot_length]; omega) List.mem_cons_self hidx_cl, idx)

/-- Specification of `deriveCycLemma`: `≤ 3` nodes added, `remPool` strictly decreases by `≥ 1`,
and DFS regularity holds under any path extending `ρ` plus the cycle edges. -/
theorem deriveCycLemma_spec {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (a b0 c : Fin (ajpuN k)) (hab : a ≠ b0) (hbc : b0 ≠ c) (hac : a ≠ c)
    (hmap : st.cycMap (canonCyclicTriple a b0 c).1 (canonCyclicTriple a b0 c).2.1
      (canonCyclicTriple a b0 c).2.2 = none)
    (hr_none : ρ (ajpuRho k (canonCyclicTriple a b0 c).1 (canonCyclicTriple a b0 c).2.1
      (canonCyclicTriple a b0 c).2.2) = none) :
    let res := deriveCycLemma st a b0 c hab hbc hac hmap
    st.builder.Extends res.1.builder ∧
    res.1.builder.nodes.length ≤ st.builder.nodes.length + 3 ∧
    remPool res.1 ≤ remPool st - 1 ∧
    res.2 < res.1.builder.nodes.length ∧
    res.2 ∈ res.1.pool ∧
    (∀ lt ∈ res.1.builder.clauses.getD res.2 [], lt ∈ cycClause (ajpuN k) a b0 c) ∧
    (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.builder.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        res.1.builder.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
        (∀ v ∈ pv, v = gtVar (ajpuN k) a b0 ∨ v = gtVar (ajpuN k) b0 c ∨
          v = gtVar (ajpuN k) c a ∨ ρ v ≠ none) →
        ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' ∧ res.1.pool ⊆ pool') := by
  have props := canonCyclicTriple_props hab hbc hac
  let abc := canonCyclicTriple a b0 c
  let ca := abc.1
  let cb := abc.2.1
  let cc := abc.2.2
  let r := ajpuRho k ca cb cc
  let edges := [gtVar (ajpuN k) ca cb, gtVar (ajpuN k) cb cc, gtVar (ajpuN k) cc ca]
  by_cases hin : r ∈ edges
  · dsimp only [deriveCycLemma]
    split
    · set b1 := st.builder.pushLeaf (ajpuCycleNeg k ca cb cc)
        (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      set idx := st.builder.nodes.length
      have hext01 := st.builder.pushLeaf_extends (ajpuCycleNeg k ca cb cc)
        (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      refine ⟨by dsimp only [poolStateWithCyc]; exact hext01,
        by dsimp only [poolStateWithCyc]; simp [PoolBuilder.pushLeaf], ?_,
        by dsimp only [poolStateWithCyc]; simp [PoolBuilder.pushLeaf],
        by dsimp only [poolStateWithCyc]; exact List.mem_cons_self, ?_, ?_⟩
      · exact remPool_withCyc_le st _ ca cb cc props.1 props.2.1 props.2.2.1 hmap
          (by dsimp only [poolStateWithCyc, ca, cb, cc, abc]; simp)
          (fun a b0 c h => by
            dsimp only [poolStateWithCyc] at h
            split at h
            · cases h
            · exact h)
      · intro lt hlt
        dsimp only [poolStateWithCyc] at hlt
        apply (props.2.2.2 lt).mp
        rw [PoolBuilder.pushLeaf_clause] at hlt
        simp only [ajpuCycleNeg, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · simp only [edges, List.mem_cons, List.mem_nil_iff, or_false] at hin
          rcases hin with heq | heq | heq <;> (dsimp only [r] at heq; rw [heq])
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · intro bExt hextExt fuel pv poolIn hfuel hclN hsub _
        dsimp only [poolStateWithCyc] at hextExt hfuel ⊢
        cases fuel with
        | zero => simp [PoolBuilder.pushLeaf] at hfuel
        | succ f =>
          by_cases hmem : st.builder.nodes.length ∈ poolIn
          · exact ⟨poolIn, by simp [poolDFSCheck, hmem], hclN, fun _ hx => hx, fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hmem
              · exact hsub hu'⟩
          · have hget : bExt.nodes[st.builder.nodes.length]? = some (.leaf (ajpuCycleNeg k ca cb cc)) := by
              rw [PoolBuilder.getElem?_eq_of_extends hextExt (by simp [PoolBuilder.pushLeaf])]
              dsimp only [ca, cb, cc, abc]
              simp [PoolBuilder.pushLeaf]
            have hdfs : poolDFSCheck bExt.nodes (f + 1) pv poolIn st.builder.nodes.length =
                some (st.builder.nodes.length :: poolIn) := by
              simp [poolDFSCheck, hmem, hget]
            exact ⟨st.builder.nodes.length :: poolIn, hdfs, poolDFSCheck_poolClosed bExt.nodes hclN hdfs,
              fun _ hx => List.mem_cons_of_mem _ hx, fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hsub hu')⟩
    · contradiction
  · dsimp only [deriveCycLemma]
    split
    · contradiction
    · set b1 := st.builder.pushLeaf (ajpuCyclePos k ca cb cc)
          (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      set b2 := b1.pushLeaf (ajpuCycleNeg k ca cb cc)
          (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      set iL := st.builder.nodes.length
      set iR := b1.nodes.length
      have hL : iL < b2.nodes.length := by simp [iL, b1, b2, PoolBuilder.pushLeaf]
      have hR : iR < b2.nodes.length := by simp [iR, b1, b2, PoolBuilder.pushLeaf]
      set b3 := resolveOnPivot b2 r iL iR true hL hR
      set idx := b2.nodes.length
      have hext01 : st.builder.Extends b1 := st.builder.pushLeaf_extends _ _
      have hext12 : b1.Extends b2 := b1.pushLeaf_extends _ _
      have hext23 : b2.Extends b3 := resolveOnPivot_extends b2 r iL iR true hL hR
      have hext03 : st.builder.Extends b3 :=
        PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext12 hext23)
      have hlen1 : b1.nodes.length = st.builder.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
      have hlen2 : b2.nodes.length = st.builder.nodes.length + 2 := by simp [b1, b2, PoolBuilder.pushLeaf]
      have hlen3 : b3.nodes.length = st.builder.nodes.length + 3 := by
        rw [resolveOnPivot_length, hlen2]
      refine ⟨by dsimp only [poolStateWithCyc]; exact hext03,
        by dsimp only [poolStateWithCyc]; rw [hlen3], ?_, ?_,
        by dsimp only [poolStateWithCyc]; exact List.mem_cons_self, ?_, ?_⟩
      · exact remPool_withCyc_le st _ ca cb cc props.1 props.2.1 props.2.2.1 hmap
          (by dsimp only [poolStateWithCyc, ca, cb, cc, abc]; simp)
          (fun a b0 c h => by
            dsimp only [poolStateWithCyc] at h
            split at h
            · cases h
            · exact h)
      · dsimp only [poolStateWithCyc]
        rw [hlen3]
        change b2.nodes.length < st.builder.nodes.length + 3
        rw [hlen2]
        omega
      · intro lt hlt
        dsimp only [poolStateWithCyc] at hlt
        apply (props.2.2.2 lt).mp
        rcases resolveOnPivot_clause_sub b2 r iL iR true hL hR lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
        · rw [PoolBuilder.clause_getD_eq_of_extends hext12 (by simp [iL, b1, PoolBuilder.pushLeaf]),
            st.builder.pushLeaf_clause] at hlL
          simp only [ajpuCyclePos, List.mem_cons, List.mem_nil_iff, or_false] at hlL
          rcases hlL with rfl | rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact absurd rfl hneL
        · rw [b1.pushLeaf_clause] at hlR
          simp only [ajpuCycleNeg, List.mem_cons, List.mem_nil_iff, or_false] at hlR
          rcases hlR with rfl | rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact absurd rfl hneR
      · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
        dsimp only [poolStateWithCyc] at hextExt hfuel ⊢
        change ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn idx = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' ∧ (idx :: iR :: iL :: st.pool) ⊆ pool'
        have hnin : r ∉ pv := fun hr_pv => by
          rcases hpv r hr_pv with heq | heq | heq | hne
          · have hm := (props.2.2.2 ⟨gtVar (ajpuN k) a b0, false⟩).mpr List.mem_cons_self
            simp only [cycClause, List.mem_cons, List.mem_nil_iff, or_false] at hm
            rcases hm with h | h | h
            · have hvar : r = gtVar (ajpuN k) ca cb := heq.trans (Lit.mk.inj h).1
              exact hin (hvar ▸ List.mem_cons_self)
            · have hvar : r = gtVar (ajpuN k) cb cc := heq.trans (Lit.mk.inj h).1
              exact hin (hvar ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            · have hvar : r = gtVar (ajpuN k) cc ca := heq.trans (Lit.mk.inj h).1
              exact hin (hvar ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · have hm := (props.2.2.2 ⟨gtVar (ajpuN k) b0 c, false⟩).mpr
              (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [cycClause, List.mem_cons, List.mem_nil_iff, or_false] at hm
            rcases hm with h | h | h
            · have hvar : r = gtVar (ajpuN k) ca cb := heq.trans (Lit.mk.inj h).1
              exact hin (hvar ▸ List.mem_cons_self)
            · have hvar : r = gtVar (ajpuN k) cb cc := heq.trans (Lit.mk.inj h).1
              exact hin (hvar ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            · have hvar : r = gtVar (ajpuN k) cc ca := heq.trans (Lit.mk.inj h).1
              exact hin (hvar ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · have hm := (props.2.2.2 ⟨gtVar (ajpuN k) c a, false⟩).mpr
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            simp only [cycClause, List.mem_cons, List.mem_nil_iff, or_false] at hm
            rcases hm with h | h | h
            · have hvar : r = gtVar (ajpuN k) ca cb := heq.trans (Lit.mk.inj h).1
              exact hin (hvar ▸ List.mem_cons_self)
            · have hvar : r = gtVar (ajpuN k) cb cc := heq.trans (Lit.mk.inj h).1
              exact hin (hvar ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            · have hvar : r = gtVar (ajpuN k) cc ca := heq.trans (Lit.mk.inj h).1
              exact hin (hvar ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact hne hr_none
        have hidx_lt : idx < b3.nodes.length := by
          rw [hlen3]
          dsimp only [idx]
          rw [hlen2]
          omega
        have hfuel' : b2.nodes.length + 1 ≤ fuel := by
          rw [← resolveOnPivot_length b2 r iL iR true hL hR]; exact hfuel
        cases fuel with
        | zero =>
          exfalso
          have : b2.nodes.length + 1 ≤ 0 := hfuel'
          omega
        | succ f =>
          by_cases hmem : idx ∈ poolIn
          · have hcl_idx := hclN idx hmem
            obtain ⟨c0, hc0⟩ := resolveOnPivot_node_at b2 r iL iR true hL hR
            have hget : bExt.nodes[idx]? = some (.resolve r iL iR true c0) := by
              rw [PoolBuilder.getElem?_eq_of_extends hextExt hidx_lt]; exact hc0
            simp only [hget] at hcl_idx
            exact ⟨poolIn, by simp [poolDFSCheck, hmem], hclN, fun _ hx => hx, fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu1
              · exact hmem
              · rcases List.mem_cons.mp hu1 with rfl | hu2
                · exact hcl_idx.2
                · rcases List.mem_cons.mp hu2 with rfl | hu3
                  · exact hcl_idx.1
                  · exact hsub hu3⟩
          · obtain ⟨pool', hdfs', hcl', hsub', hmem_res⟩ :=
              resolveOnPivot_dfs b2 r iL iR true hL hR bExt hextExt hfuel' hnin hclN
                (fun pool0 hcl0 _ => by
                  cases hf : (f + 1) - 1 with
                  | zero =>
                    exfalso
                    have : iL < b2.nodes.length := hL
                    omega
                  | succ f2 =>
                    by_cases hmiL : iL ∈ pool0
                    · exact ⟨pool0, by simp [poolDFSCheck, hmiL], hcl0, fun _ hx => hx⟩
                    · have hext1E := PoolBuilder.extends_trans hext12
                        (PoolBuilder.extends_trans hext23 hextExt)
                      have hgetL : bExt.nodes[iL]? = some (.leaf (ajpuCyclePos k ca cb cc)) := by
                        rw [PoolBuilder.getElem?_eq_of_extends hext1E
                          (by simp [iL, b1, PoolBuilder.pushLeaf])]
                        simp [iL, b1, PoolBuilder.pushLeaf]
                      have hdfsL : poolDFSCheck bExt.nodes (f2 + 1) (r :: pv) pool0 iL =
                          some (iL :: pool0) := by
                        simp [poolDFSCheck, hmiL, hgetL]
                      exact ⟨iL :: pool0, by simpa [hf] using hdfsL,
                        poolDFSCheck_poolClosed bExt.nodes hcl0 (by simpa [hf] using hdfsL),
                        fun _ hx => List.mem_cons_of_mem _ hx⟩)
                (fun pool1 hcl1 _ => by
                  cases hf : (f + 1) - 1 with
                  | zero =>
                    exfalso
                    have : iR < b2.nodes.length := hR
                    omega
                  | succ f2 =>
                    by_cases hmiR : iR ∈ pool1
                    · exact ⟨pool1, by simp [poolDFSCheck, hmiR], hcl1, fun _ hx => hx⟩
                    · have hext2E := PoolBuilder.extends_trans hext23 hextExt
                      have hgetR : bExt.nodes[iR]? = some (.leaf (ajpuCycleNeg k ca cb cc)) := by
                        rw [PoolBuilder.getElem?_eq_of_extends hext2E hR]
                        simp [iR, b1, b2, PoolBuilder.pushLeaf]
                      have hdfsR : poolDFSCheck bExt.nodes (f2 + 1) (r :: pv) pool1 iR =
                          some (iR :: pool1) := by
                        simp [poolDFSCheck, hmiR, hgetR]
                      exact ⟨iR :: pool1, by simpa [hf] using hdfsR,
                        poolDFSCheck_poolClosed bExt.nodes hcl1 (by simpa [hf] using hdfsR),
                        fun _ hx => List.mem_cons_of_mem _ hx⟩)
            have hcl_idx := hcl' idx hmem_res
            obtain ⟨c0, hc0⟩ := resolveOnPivot_node_at b2 r iL iR true hL hR
            have hget : bExt.nodes[idx]? = some (.resolve r iL iR true c0) := by
              rw [PoolBuilder.getElem?_eq_of_extends hextExt hidx_lt]; exact hc0
            simp only [hget] at hcl_idx
            exact ⟨pool', hdfs', hcl', hsub', fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu1
              · exact hmem_res
              · rcases List.mem_cons.mp hu1 with rfl | hu2
                · exact hcl_idx.2
                · rcases List.mem_cons.mp hu2 with rfl | hu3
                  · exact hcl_idx.1
                  · exact hsub' (hsub hu3)⟩

/-- Helper lemma proving `poolDFSCheck` closure for a freshly appended `pushLeaf` node. -/
theorem leafPair_dfs {k : Nat} (b0 b1 bExt : PoolBuilder (ajpuGtCNF k))
    (c1 : Clause (ajpuN k * ajpuN k)) (hc1 : c1 ∈ ajpuGtCNF k)
    (hb1 : b1 = b0.pushLeaf c1 hc1) (hext : b1.Extends bExt)
    (i : Nat) (hi : i = b0.nodes.length)
    {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat}
    (hfuel : b0.nodes.length + 1 ≤ fuel) (hcl : PoolClosed bExt.nodes poolIn) :
    ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn i = some pool' ∧
      PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' := by
  cases fuel with
  | zero => omega
  | succ f =>
    subst hi hb1
    by_cases hmem : b0.nodes.length ∈ poolIn
    · exact ⟨poolIn, by simp [poolDFSCheck, hmem], hcl, fun _ hx => hx⟩
    · have hget : bExt.nodes[b0.nodes.length]? = some (.leaf c1) := by
        rw [PoolBuilder.getElem?_eq_of_extends hext (by simp [PoolBuilder.pushLeaf])]
        simp [PoolBuilder.pushLeaf]
      have hdfs : poolDFSCheck bExt.nodes (f + 1) pv poolIn b0.nodes.length =
          some (b0.nodes.length :: poolIn) := by
        simp [poolDFSCheck, hmem, hget]
      exact ⟨b0.nodes.length :: poolIn, hdfs, poolDFSCheck_poolClosed bExt.nodes hcl hdfs,
        fun _ hx => List.mem_cons_of_mem _ hx⟩

private def buildCycContra {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w mid tgt : Fin (ajpuN k)) (hwm : w ≠ mid) (hmt : mid ≠ tgt) (hwt : w ≠ tgt) :
    PoolState k × Nat :=
  let abc := canonCyclicTriple w mid tgt
  let ca := abc.1
  let cb := abc.2.1
  let cc := abc.2.2
  match st.cycMap ca cb cc with
  | some idx => (st, idx)
  | none =>
    let props := canonCyclicTriple_props hwm hmt hwt
    let r := ajpuRho k ca cb cc
    match ρ r with
    | some true =>
      let b1 := st.builder.pushLeaf (ajpuCycleNeg k ca cb cc)
        (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      (poolStateExtendBuilder st b1 (st.builder.pushLeaf_extends _ _), st.builder.nodes.length)
    | some false =>
      let b1 := st.builder.pushLeaf (ajpuCyclePos k ca cb cc)
        (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      (poolStateExtendBuilder st b1 (st.builder.pushLeaf_extends _ _), st.builder.nodes.length)
    | none =>
      let b1 := st.builder.pushLeaf (ajpuCyclePos k ca cb cc)
        (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      let b2 := b1.pushLeaf (ajpuCycleNeg k ca cb cc)
        (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      let iL := st.builder.nodes.length
      let iR := b1.nodes.length
      have hL : iL < b2.nodes.length := by simp [iL, b1, b2, PoolBuilder.pushLeaf]
      have hR : iR < b2.nodes.length := by simp [iR, b1, b2, PoolBuilder.pushLeaf]
      let b3 := resolveOnPivot b2 r iL iR true hL hR
      let hext03 : st.builder.Extends b3 :=
        PoolBuilder.extends_trans (st.builder.pushLeaf_extends _ _)
          (PoolBuilder.extends_trans (b1.pushLeaf_extends _ _) (resolveOnPivot_extends b2 r iL iR true hL hR))
      (poolStateExtendBuilder st b3 hext03, b2.nodes.length)

private theorem buildCycContra_pool {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w mid tgt : Fin (ajpuN k)) (hwm : w ≠ mid) (hmt : mid ≠ tgt) (hwt : w ≠ tgt) :
    (buildCycContra st ρ w mid tgt hwm hmt hwt).1.pool = st.pool := by
  dsimp only [buildCycContra]
  split
  · rfl
  · split <;> rfl

private theorem buildCycContra_spec {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w mid tgt : Fin (ajpuN k)) (hwm : w ≠ mid) (hmt : mid ≠ tgt) (hwt : w ≠ tgt)
    (h1 : ρ (gtVar (ajpuN k) w mid) = some true)
    (h2 : ρ (gtVar (ajpuN k) mid tgt) = some true)
    (h3 : ρ (gtVar (ajpuN k) tgt w) = some true) :
    let res := buildCycContra st ρ w mid tgt hwm hmt hwt
    st.builder.Extends res.1.builder ∧
    res.1.builder.nodes.length ≤ st.builder.nodes.length + 3 ∧
    remPool res.1 = remPool st ∧
    res.2 < res.1.builder.nodes.length ∧
    (∀ lt ∈ res.1.builder.clauses.getD res.2 [], litFalsified ρ lt) ∧
    (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.builder.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        res.1.builder.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
        (∀ v ∈ pv, ρ v ≠ none) →
        ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' ∧ res.1.pool ⊆ pool') := by
  have props := canonCyclicTriple_props hwm hmt hwt
  let abc := canonCyclicTriple w mid tgt
  let ca := abc.1
  let cb := abc.2.1
  let cc := abc.2.2
  have hcyc_fal : ∀ lt ∈ cycClause (ajpuN k) w mid tgt, litFalsified ρ lt := fun lt hlt => by
    simp only [cycClause, List.mem_cons, List.mem_nil_iff, or_false] at hlt
    rcases hlt with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  cases hmap : st.cycMap ca cb cc with
  | some idx =>
    obtain ⟨hlt, hmem, hcl⟩ := st.cyc_ok ca cb cc idx hmap
    dsimp only [buildCycContra]
    split
    · rename_i idx' h; rw [hmap] at h; cases h
      dsimp only
      refine ⟨st.builder.extends_refl, by omega, rfl, hlt, ?_, ?_⟩
      · intro lt hlt'
        exact hcyc_fal lt ((props.2.2.2 lt).mp (hcl lt hlt'))
      · intro bExt _ fuel pv poolIn hfuel hclN hsub _
        cases fuel with
        | zero =>
          exfalso
          have hpos : 0 < st.builder.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le idx) hlt
          omega
        | succ f =>
          exact ⟨poolIn, by simp [poolDFSCheck, hsub hmem], hclN, fun _ hx => hx, hsub⟩
    · rename_i h; rw [hmap] at h; cases h
  | none =>
    cases hr : ρ (ajpuRho k ca cb cc) with
    | some bVal =>
      cases bVal with
      | true =>
        dsimp only [buildCycContra]
        split <;> try solve | (rename_i h; rw [hmap] at h; cases h)
        split <;> try solve | (rename_i h; rw [hr] at h; cases h)
        set b1 := st.builder.pushLeaf (ajpuCycleNeg k ca cb cc)
          (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
        have hext01 := st.builder.pushLeaf_extends (ajpuCycleNeg k ca cb cc)
          (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
        refine ⟨by dsimp only [poolStateExtendBuilder]; exact hext01,
          by dsimp only [poolStateExtendBuilder]; simp [PoolBuilder.pushLeaf], rfl,
          by dsimp only [poolStateExtendBuilder]; simp [PoolBuilder.pushLeaf], ?_, ?_⟩
        · intro lt hlt'
          dsimp only [poolStateExtendBuilder] at hlt'
          rw [st.builder.pushLeaf_clause] at hlt'
          simp only [ajpuCycleNeg, List.mem_cons, List.mem_nil_iff, or_false] at hlt'
          rcases hlt' with rfl | rfl | rfl | rfl
          · exact hcyc_fal _ ((props.2.2.2 _).mp List.mem_cons_self)
          · exact hcyc_fal _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact hcyc_fal _ ((props.2.2.2 _).mp
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact hr
        · intro bExt hextExt fuel pv poolIn hfuel hclN hsub _
          obtain ⟨pool', hdfs', hcl', hsub'⟩ :=
            leafPair_dfs st.builder b1 bExt _ _ rfl hextExt st.builder.nodes.length rfl
              (fuel := fuel) (pv := pv)
              (by
                have hf := hfuel
                dsimp only [poolStateExtendBuilder] at hf
                simp [PoolBuilder.pushLeaf] at hf
                omega) hclN
          exact ⟨pool', hdfs', hcl', hsub', fun x hx => hsub' (hsub hx)⟩
      | false =>
        dsimp only [buildCycContra]
        split <;> try solve | (rename_i h; rw [hmap] at h; cases h)
        split <;> try solve | (rename_i h; rw [hr] at h; cases h)
        set b1 := st.builder.pushLeaf (ajpuCyclePos k ca cb cc)
          (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
        have hext01 := st.builder.pushLeaf_extends (ajpuCyclePos k ca cb cc)
          (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
        refine ⟨by dsimp only [poolStateExtendBuilder]; exact hext01,
          by dsimp only [poolStateExtendBuilder]; simp [PoolBuilder.pushLeaf], rfl,
          by dsimp only [poolStateExtendBuilder]; simp [PoolBuilder.pushLeaf], ?_, ?_⟩
        · intro lt hlt'
          dsimp only [poolStateExtendBuilder] at hlt'
          rw [st.builder.pushLeaf_clause] at hlt'
          simp only [ajpuCyclePos, List.mem_cons, List.mem_nil_iff, or_false] at hlt'
          rcases hlt' with rfl | rfl | rfl | rfl
          · exact hcyc_fal _ ((props.2.2.2 _).mp List.mem_cons_self)
          · exact hcyc_fal _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact hcyc_fal _ ((props.2.2.2 _).mp
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact hr
        · intro bExt hextExt fuel pv poolIn hfuel hclN hsub _
          obtain ⟨pool', hdfs', hcl', hsub'⟩ :=
            leafPair_dfs st.builder b1 bExt _ _ rfl hextExt st.builder.nodes.length rfl
              (fuel := fuel) (pv := pv)
              (by
                have hf := hfuel
                dsimp only [poolStateExtendBuilder] at hf
                simp [PoolBuilder.pushLeaf] at hf
                omega) hclN
          exact ⟨pool', hdfs', hcl', hsub', fun x hx => hsub' (hsub hx)⟩
    | none =>
      dsimp only [buildCycContra]
      split <;> try solve | (rename_i h; rw [hmap] at h; cases h)
      split <;> try solve | (rename_i h; rw [hr] at h; cases h)
      set b1 := st.builder.pushLeaf (ajpuCyclePos k ca cb cc)
        (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      set b2 := b1.pushLeaf (ajpuCycleNeg k ca cb cc)
        (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      set iL := st.builder.nodes.length
      set iR := b1.nodes.length
      have hL : iL < b2.nodes.length := by simp [iL, b1, b2, PoolBuilder.pushLeaf]
      have hR : iR < b2.nodes.length := by simp [iR, b1, b2, PoolBuilder.pushLeaf]
      set b3 := resolveOnPivot b2 (ajpuRho k ca cb cc) iL iR true hL hR
      have hext01 : st.builder.Extends b1 := st.builder.pushLeaf_extends _ _
      have hext12 : b1.Extends b2 := b1.pushLeaf_extends _ _
      have hext23 : b2.Extends b3 := resolveOnPivot_extends b2 _ iL iR true hL hR
      have hext03 : st.builder.Extends b3 :=
        PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext12 hext23)
      have hlen1 : b1.nodes.length = st.builder.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
      have hlen2 : b2.nodes.length = st.builder.nodes.length + 2 := by simp [b1, b2, PoolBuilder.pushLeaf]
      have hlen3 : b3.nodes.length = st.builder.nodes.length + 3 := by
        rw [resolveOnPivot_length, hlen2]
      refine ⟨hext03, by dsimp only [poolStateExtendBuilder]; rw [hlen3], rfl, ?_, ?_, ?_⟩
      · dsimp only [poolStateExtendBuilder]
        rw [hlen3]
        change b2.nodes.length < st.builder.nodes.length + 3
        rw [hlen2]
        omega
      · intro lt hlt'
        dsimp only [poolStateExtendBuilder] at hlt'
        rcases resolveOnPivot_clause_sub b2 (ajpuRho k ca cb cc) iL iR true hL hR lt hlt' with
            ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
        · rw [PoolBuilder.clause_getD_eq_of_extends hext12 (by simp [iL, b1, PoolBuilder.pushLeaf]),
            st.builder.pushLeaf_clause] at hlL
          simp only [ajpuCyclePos, List.mem_cons, List.mem_nil_iff, or_false] at hlL
          rcases hlL with rfl | rfl | rfl | rfl
          · exact hcyc_fal _ ((props.2.2.2 _).mp List.mem_cons_self)
          · exact hcyc_fal _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact hcyc_fal _ ((props.2.2.2 _).mp
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact absurd rfl hneL
        · rw [b1.pushLeaf_clause] at hlR
          simp only [ajpuCycleNeg, List.mem_cons, List.mem_nil_iff, or_false] at hlR
          rcases hlR with rfl | rfl | rfl | rfl
          · exact hcyc_fal _ ((props.2.2.2 _).mp List.mem_cons_self)
          · exact hcyc_fal _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact hcyc_fal _ ((props.2.2.2 _).mp
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact absurd rfl hneR
      · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
        have hnin : ajpuRho k ca cb cc ∉ pv := fun h => hpv _ h hr
        have hfuel' : b2.nodes.length + 1 ≤ fuel := by
          rw [← resolveOnPivot_length b2 (ajpuRho k ca cb cc) iL iR true hL hR]; exact hfuel
        obtain ⟨pool', hdfs', hcl', hsub', _⟩ :=
          resolveOnPivot_dfs b2 (ajpuRho k ca cb cc) iL iR true hL hR bExt hextExt hfuel' hnin hclN
            (fun pool0 hcl0 _ => leafPair_dfs st.builder b1 bExt _ _ rfl
              (PoolBuilder.extends_trans hext12 (PoolBuilder.extends_trans hext23 hextExt))
              iL rfl (by omega) hcl0)
            (fun pool1 hcl1 _ => leafPair_dfs b1 b2 bExt _ _ rfl
              (PoolBuilder.extends_trans hext23 hextExt) iR rfl (by omega) hcl1)
        exact ⟨pool', hdfs', hcl', hsub', fun x hx => hsub' (hsub hx)⟩

private def resolveTotWithCyc {k : Nat} (st : PoolState k)
    (w tgt : Fin (ajpuN k)) (hwt : w ≠ tgt)
    (cCyc : Clause (ajpuN k * ajpuN k)) (hcCyc_mem : cCyc ∈ ajpuGtCNF k) :
    PoolState k × Nat :=
  let b1 := st.builder.pushLeaf (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
  let b2 := b1.pushLeaf cCyc hcCyc_mem
  let iTot := st.builder.nodes.length
  let iCyc := b1.nodes.length
  have hT : iTot < b2.nodes.length := by simp [iTot, b1, b2, PoolBuilder.pushLeaf]
  have hC : iCyc < b2.nodes.length := by simp [iCyc, b1, b2, PoolBuilder.pushLeaf]
  let b3 := resolveOnPivot b2 (gtVar (ajpuN k) tgt w) iTot iCyc true hT hC
  let hext03 := PoolBuilder.extends_trans (st.builder.pushLeaf_extends _ _)
    (PoolBuilder.extends_trans (b1.pushLeaf_extends _ _)
      (resolveOnPivot_extends b2 (gtVar (ajpuN k) tgt w) iTot iCyc true hT hC))
  (poolStateExtendBuilder st b3 hext03, b2.nodes.length)

private theorem resolveTotWithCyc_spec {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w tgt : Fin (ajpuN k)) (hwt : w ≠ tgt)
    (htw_none : ρ (gtVar (ajpuN k) tgt w) = none)
    (cCyc : Clause (ajpuN k * ajpuN k)) (hcCyc_mem : cCyc ∈ ajpuGtCNF k)
    (hcCyc_sub : ∀ lt ∈ cCyc, litFalsified ρ lt ∨
      lt = ⟨gtVar (ajpuN k) tgt w, false⟩ ∨ lt = ⟨gtVar (ajpuN k) w tgt, true⟩) :
    let res := resolveTotWithCyc st w tgt hwt cCyc hcCyc_mem
    st.builder.Extends res.1.builder ∧
    res.1.builder.nodes.length ≤ st.builder.nodes.length + 3 ∧
    remPool res.1 = remPool st ∧
    res.2 < res.1.builder.nodes.length ∧
    (∀ lt ∈ res.1.builder.clauses.getD res.2 [],
      litFalsified ρ lt ∨ lt = ⟨gtVar (ajpuN k) w tgt, true⟩) ∧
    (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.builder.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        res.1.builder.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
        (∀ v ∈ pv, v = gtVar (ajpuN k) w tgt ∨ ρ v ≠ none) →
        ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' ∧ res.1.pool ⊆ pool') := by
  let xtw := gtVar (ajpuN k) tgt w
  let xwt := gtVar (ajpuN k) w tgt
  dsimp only [resolveTotWithCyc]
  set b1 := st.builder.pushLeaf (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
  set b2 := b1.pushLeaf cCyc hcCyc_mem
  set iTot := st.builder.nodes.length
  set iCyc := b1.nodes.length
  have hT : iTot < b2.nodes.length := by simp [iTot, b1, b2, PoolBuilder.pushLeaf]
  have hC : iCyc < b2.nodes.length := by simp [iCyc, b1, b2, PoolBuilder.pushLeaf]
  set b3 := resolveOnPivot b2 xtw iTot iCyc true hT hC
  have hext01 := st.builder.pushLeaf_extends _ (gtTotClause_mem_ajpuGtCNF hwt)
  have hext12 := b1.pushLeaf_extends _ hcCyc_mem
  have hext23 := resolveOnPivot_extends b2 xtw iTot iCyc true hT hC
  have hext03 := PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext12 hext23)
  have hlen1 : b1.nodes.length = st.builder.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
  have hlen2 : b2.nodes.length = st.builder.nodes.length + 2 := by simp [b1, b2, PoolBuilder.pushLeaf]
  have hlen3 : b3.nodes.length = st.builder.nodes.length + 3 := by rw [resolveOnPivot_length, hlen2]
  refine ⟨hext03, by dsimp only [poolStateExtendBuilder]; rw [hlen3], rfl, ?_, ?_, ?_⟩
  · dsimp only [poolStateExtendBuilder]
    rw [hlen3]
    change b2.nodes.length < st.builder.nodes.length + 3
    rw [hlen2]
    omega
  · intro lt hlt
    dsimp only [poolStateExtendBuilder] at hlt
    rcases resolveOnPivot_clause_sub b2 xtw iTot iCyc true hT hC lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rw [PoolBuilder.clause_getD_eq_of_extends hext12 (by simp [iTot, b1, PoolBuilder.pushLeaf]),
        st.builder.pushLeaf_clause] at hlL
      simp only [gtTotClause, List.mem_cons, List.mem_nil_iff, or_false] at hlL
      rcases hlL with rfl | rfl
      · exact Or.inr rfl
      · exact absurd rfl hneL
    · rw [b1.pushLeaf_clause] at hlR
      rcases hcCyc_sub lt hlR with hf | rfl | rfl
      · exact Or.inl hf
      · exact absurd rfl hneR
      · exact Or.inr rfl
  · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
    have htw_nin : xtw ∉ pv := fun h => by
      rcases hpv xtw h with heq | hne
      · exact hwt (gtVar_injective heq).1.symm
      · exact hne htw_none
    have hfuel' : b2.nodes.length + 1 ≤ fuel := by
      rw [← resolveOnPivot_length b2 xtw iTot iCyc true hT hC]; exact hfuel
    obtain ⟨pool', hdfs', hcl', hsub', _⟩ :=
      resolveOnPivot_dfs b2 xtw iTot iCyc true hT hC bExt hextExt hfuel' htw_nin hclN
        (fun pool0 hcl0 _ => leafPair_dfs st.builder b1 bExt _ _ rfl
          (PoolBuilder.extends_trans hext12 (PoolBuilder.extends_trans hext23 hextExt))
          iTot rfl (by omega) hcl0)
        (fun pool1 hcl1 _ => leafPair_dfs b1 b2 bExt _ _ rfl
          (PoolBuilder.extends_trans hext23 hextExt) iCyc rfl (by omega) hcl1)
    exact ⟨pool', hdfs', hcl', hsub', fun x hx => hsub' (hsub hx)⟩

private def buildTransLeaf {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w mid tgt : Fin (ajpuN k)) (hwm : w ≠ mid) (hmt : mid ≠ tgt) (hwt : w ≠ tgt) :
    PoolState k × Nat :=
  let props := canonCyclicTriple_props hwm hmt hwt
  let abc := canonCyclicTriple w mid tgt
  let ca := abc.1
  let cb := abc.2.1
  let cc := abc.2.2
  let xtw := gtVar (ajpuN k) tgt w
  let xwt := gtVar (ajpuN k) w tgt
  match hmap : st.cycMap ca cb cc with
  | some cIdx =>
    let b1 := st.builder.pushLeaf (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
    let iTot := st.builder.nodes.length
    have hiTot : iTot < b1.nodes.length := by simp [iTot, b1, PoolBuilder.pushLeaf]
    have hcIdx : cIdx < b1.nodes.length := by
      have := (st.cyc_ok ca cb cc cIdx hmap).1
      simp [b1, PoolBuilder.pushLeaf]; omega
    let b2 := resolveOnPivot b1 xtw iTot cIdx true hiTot hcIdx
    let hext02 := PoolBuilder.extends_trans (st.builder.pushLeaf_extends _ _)
      (resolveOnPivot_extends b1 xtw iTot cIdx true hiTot hcIdx)
    (poolStateExtendBuilder st b2 hext02, b1.nodes.length)
  | none =>
    let r := ajpuRho k ca cb cc
    match ρ r with
    | some true =>
      resolveTotWithCyc st w tgt hwt (ajpuCycleNeg k ca cb cc)
        (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
    | some false =>
      resolveTotWithCyc st w tgt hwt (ajpuCyclePos k ca cb cc)
        (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
    | none =>
      if r = xwt then
        resolveTotWithCyc st w tgt hwt (ajpuCyclePos k ca cb cc)
          (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      else if r = xtw then
        resolveTotWithCyc st w tgt hwt (ajpuCycleNeg k ca cb cc)
          (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      else
        let b1 := st.builder.pushLeaf (ajpuCyclePos k ca cb cc)
          (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
        let b2 := b1.pushLeaf (ajpuCycleNeg k ca cb cc)
          (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
        let iPos := st.builder.nodes.length
        let iNeg := b1.nodes.length
        have hP : iPos < b2.nodes.length := by simp [iPos, b1, b2, PoolBuilder.pushLeaf]
        have hN : iNeg < b2.nodes.length := by simp [iNeg, b1, b2, PoolBuilder.pushLeaf]
        let b3 := resolveOnPivot b2 r iPos iNeg true hP hN
        let iCyc := b2.nodes.length
        let b4 := b3.pushLeaf (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
        let iTot := b3.nodes.length
        have hT : iTot < b4.nodes.length := by simp [iTot, b4, PoolBuilder.pushLeaf]
        have hC : iCyc < b4.nodes.length := by
          simp [iCyc, b4, PoolBuilder.pushLeaf]; rw [resolveOnPivot_length]; omega
        let b5 := resolveOnPivot b4 xtw iTot iCyc true hT hC
        let hext03 := PoolBuilder.extends_trans (st.builder.pushLeaf_extends _ _)
          (PoolBuilder.extends_trans (b1.pushLeaf_extends _ _)
            (resolveOnPivot_extends b2 r iPos iNeg true hP hN))
        let hext35 := PoolBuilder.extends_trans (b3.pushLeaf_extends _ _)
          (resolveOnPivot_extends b4 xtw iTot iCyc true hT hC)
        (poolStateExtendBuilder st b5 (PoolBuilder.extends_trans hext03 hext35), b4.nodes.length)

private theorem buildTransLeaf_pool {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w mid tgt : Fin (ajpuN k)) (hwm : w ≠ mid) (hmt : mid ≠ tgt) (hwt : w ≠ tgt) :
    (buildTransLeaf st ρ w mid tgt hwm hmt hwt).1.pool = st.pool := by
  dsimp only [buildTransLeaf]
  split
  · rfl
  · split
    · rfl
    · rfl
    · split
      · rfl
      · split <;> rfl

private theorem buildTransLeaf_spec {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w mid tgt : Fin (ajpuN k)) (hwm : w ≠ mid) (hmt : mid ≠ tgt) (hwt : w ≠ tgt)
    (h1 : ρ (gtVar (ajpuN k) w mid) = some true)
    (h2 : ρ (gtVar (ajpuN k) mid tgt) = some true)
    (htw_none : ρ (gtVar (ajpuN k) tgt w) = none) :
    let res := buildTransLeaf st ρ w mid tgt hwm hmt hwt
    st.builder.Extends res.1.builder ∧
    res.1.builder.nodes.length ≤ st.builder.nodes.length + 5 ∧
    remPool res.1 = remPool st ∧
    res.2 < res.1.builder.nodes.length ∧
    (∀ lt ∈ res.1.builder.clauses.getD res.2 [],
      litFalsified ρ lt ∨ lt = ⟨gtVar (ajpuN k) w tgt, true⟩) ∧
    (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.builder.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        res.1.builder.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
        (∀ v ∈ pv, v = gtVar (ajpuN k) w tgt ∨ ρ v ≠ none) →
        ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' ∧ res.1.pool ⊆ pool') := by
  have props := canonCyclicTriple_props hwm hmt hwt
  let abc := canonCyclicTriple w mid tgt
  let ca := abc.1
  let cb := abc.2.1
  let cc := abc.2.2
  let xtw := gtVar (ajpuN k) tgt w
  let xwt := gtVar (ajpuN k) w tgt
  have hcyc_sub : ∀ lt ∈ cycClause (ajpuN k) w mid tgt,
      litFalsified ρ lt ∨ lt = ⟨xtw, false⟩ := fun lt hlt => by
    simp only [cycClause, List.mem_cons, List.mem_nil_iff, or_false] at hlt
    rcases hlt with rfl | rfl | rfl
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr rfl
  have htw_nin : ∀ {pv : List (Fin (ajpuN k * ajpuN k))},
      (∀ v ∈ pv, v = xwt ∨ ρ v ≠ none) → xtw ∉ pv := fun hpv h => by
    rcases hpv xtw h with heq | hne
    · exact hwt (gtVar_injective heq).1.symm
    · exact hne htw_none
  cases hmap : st.cycMap ca cb cc with
  | some cIdx =>
    obtain ⟨hc_lt, hc_mem, hc_cl⟩ := st.cyc_ok ca cb cc cIdx hmap
    dsimp only [buildTransLeaf]
    split
    · rename_i cIdx' h; rw [hmap] at h; cases h
      set b1 := st.builder.pushLeaf (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
      set iTot := st.builder.nodes.length
      have hiTot : iTot < b1.nodes.length := by simp [iTot, b1, PoolBuilder.pushLeaf]
      have hcIdx : cIdx < b1.nodes.length := by simp [b1, PoolBuilder.pushLeaf]; omega
      set b2 := resolveOnPivot b1 xtw iTot cIdx true hiTot hcIdx
      have hext01 := st.builder.pushLeaf_extends (gtTotClause (ajpuN k) w tgt)
        (gtTotClause_mem_ajpuGtCNF hwt)
      have hext12 := resolveOnPivot_extends b1 xtw iTot cIdx true hiTot hcIdx
      have hlen1 : b1.nodes.length = st.builder.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
      have hlen2 : b2.nodes.length = st.builder.nodes.length + 2 := by rw [resolveOnPivot_length, hlen1]
      refine ⟨PoolBuilder.extends_trans hext01 hext12,
        by dsimp only [poolStateExtendBuilder]; rw [hlen2]; omega, rfl, ?_, ?_, ?_⟩
      · dsimp only [poolStateExtendBuilder]
        rw [hlen2]
        change b1.nodes.length < st.builder.nodes.length + 2
        rw [hlen1]
        omega
      · intro lt hlt
        dsimp only [poolStateExtendBuilder] at hlt
        rcases resolveOnPivot_clause_sub b1 xtw iTot cIdx true hiTot hcIdx lt hlt with
            ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
        · rw [st.builder.pushLeaf_clause] at hlL
          simp only [gtTotClause, List.mem_cons, List.mem_nil_iff, or_false] at hlL
          rcases hlL with rfl | rfl
          · exact Or.inr rfl
          · exact absurd rfl hneL
        · rw [PoolBuilder.clause_getD_eq_of_extends hext01 hc_lt] at hlR
          rcases hcyc_sub lt ((props.2.2.2 lt).mp (hc_cl lt hlR)) with hf | rfl
          · exact Or.inl hf
          · exact absurd rfl hneR
      · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
        have hfuel' : b1.nodes.length + 1 ≤ fuel := by
          rw [← resolveOnPivot_length b1 xtw iTot cIdx true hiTot hcIdx]; exact hfuel
        obtain ⟨pool', hdfs', hcl', hsub', _⟩ :=
          resolveOnPivot_dfs b1 xtw iTot cIdx true hiTot hcIdx bExt hextExt hfuel' (htw_nin hpv) hclN
            (fun pool0 hcl0 _ => leafPair_dfs st.builder b1 bExt _ _ rfl
              (PoolBuilder.extends_trans hext12 hextExt) iTot rfl (by omega) hcl0)
            (fun pool1 hcl1 hsub1 => by
              cases hf : fuel - 1 with
              | zero => omega
              | succ f2 => exact ⟨pool1, by simp [poolDFSCheck, hsub1 (hsub hc_mem)], hcl1, fun _ hx => hx⟩)
        exact ⟨pool', hdfs', hcl', hsub', fun x hx => hsub' (hsub hx)⟩
    · rename_i h; rw [hmap] at h; cases h
  | none =>
    cases hr : ρ (ajpuRho k ca cb cc) with
    | some bVal =>
      cases bVal with
      | true =>
        dsimp only [buildTransLeaf]
        split <;> try solve | (rename_i _ h; rw [hmap] at h; cases h)
        split <;> try solve | (rename_i h; rw [hr] at h; cases h)
        have hs := resolveTotWithCyc_spec st ρ w tgt hwt htw_none (ajpuCycleNeg k ca cb cc)
          (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1) (fun lt hlt => by
            simp only [ajpuCycleNeg, List.mem_cons, List.mem_nil_iff, or_false] at hlt
            rcases hlt with rfl | rfl | rfl | rfl
            · rcases hcyc_sub _ ((props.2.2.2 _).mp List.mem_cons_self) with hf | heq
              · exact Or.inl hf
              · exact Or.inr (Or.inl heq)
            · rcases hcyc_sub _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self)) with
                  hf | heq
              · exact Or.inl hf
              · exact Or.inr (Or.inl heq)
            · rcases hcyc_sub _ ((props.2.2.2 _).mp
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) with hf | heq
              · exact Or.inl hf
              · exact Or.inr (Or.inl heq)
            · exact Or.inl hr)
        exact ⟨hs.1, Nat.le_trans hs.2.1 (by omega), hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
      | false =>
        dsimp only [buildTransLeaf]
        split <;> try solve | (rename_i _ h; rw [hmap] at h; cases h)
        split <;> try solve | (rename_i h; rw [hr] at h; cases h)
        have hs := resolveTotWithCyc_spec st ρ w tgt hwt htw_none (ajpuCyclePos k ca cb cc)
          (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1) (fun lt hlt => by
            simp only [ajpuCyclePos, List.mem_cons, List.mem_nil_iff, or_false] at hlt
            rcases hlt with rfl | rfl | rfl | rfl
            · rcases hcyc_sub _ ((props.2.2.2 _).mp List.mem_cons_self) with hf | heq
              · exact Or.inl hf
              · exact Or.inr (Or.inl heq)
            · rcases hcyc_sub _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self)) with
                  hf | heq
              · exact Or.inl hf
              · exact Or.inr (Or.inl heq)
            · rcases hcyc_sub _ ((props.2.2.2 _).mp
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) with hf | heq
              · exact Or.inl hf
              · exact Or.inr (Or.inl heq)
            · exact Or.inl hr)
        exact ⟨hs.1, Nat.le_trans hs.2.1 (by omega), hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
    | none =>
      by_cases hr1 : ajpuRho k ca cb cc = xwt
      · dsimp only [buildTransLeaf]
        split <;> try solve | (rename_i _ h; rw [hmap] at h; cases h)
        split <;> try solve | (rename_i h; rw [hr] at h; cases h)
        split <;> try solve | (rename_i h; exact absurd hr1 h)
        have hs := resolveTotWithCyc_spec st ρ w tgt hwt htw_none (ajpuCyclePos k ca cb cc)
          (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1) (fun lt hlt => by
            simp only [ajpuCyclePos, List.mem_cons, List.mem_nil_iff, or_false] at hlt
            rcases hlt with rfl | rfl | rfl | rfl
            · rcases hcyc_sub _ ((props.2.2.2 _).mp List.mem_cons_self) with hf | heq
              · exact Or.inl hf
              · exact Or.inr (Or.inl heq)
            · rcases hcyc_sub _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self)) with
                  hf | heq
              · exact Or.inl hf
              · exact Or.inr (Or.inl heq)
            · rcases hcyc_sub _ ((props.2.2.2 _).mp
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) with hf | heq
              · exact Or.inl hf
              · exact Or.inr (Or.inl heq)
            · rw [hr1]; exact Or.inr (Or.inr rfl))
        exact ⟨hs.1, Nat.le_trans hs.2.1 (by omega), hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
      · by_cases hr2 : ajpuRho k ca cb cc = xtw
        · dsimp only [buildTransLeaf]
          split <;> try solve | (rename_i _ h; rw [hmap] at h; cases h)
          split <;> try solve | (rename_i h; rw [hr] at h; cases h)
          split <;> try solve | (rename_i h; exact absurd h hr1)
          have hs := resolveTotWithCyc_spec st ρ w tgt hwt htw_none (ajpuCycleNeg k ca cb cc)
            (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1) (fun lt hlt => by
              simp only [ajpuCycleNeg, List.mem_cons, List.mem_nil_iff, or_false] at hlt
              rcases hlt with rfl | rfl | rfl | rfl
              · rcases hcyc_sub _ ((props.2.2.2 _).mp List.mem_cons_self) with hf | heq
                · exact Or.inl hf
                · exact Or.inr (Or.inl heq)
              · rcases hcyc_sub _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self)) with
                    hf | heq
                · exact Or.inl hf
                · exact Or.inr (Or.inl heq)
              · rcases hcyc_sub _ ((props.2.2.2 _).mp
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) with hf | heq
                · exact Or.inl hf
                · exact Or.inr (Or.inl heq)
              · rw [hr2]; exact Or.inr (Or.inl rfl))
          exact ⟨hs.1, Nat.le_trans hs.2.1 (by omega), hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
        · dsimp only [buildTransLeaf]
          split <;> try solve | (rename_i _ h; rw [hmap] at h; cases h)
          split <;> try solve | (rename_i h; rw [hr] at h; cases h)
          split <;> try solve | (rename_i h; exact absurd h hr1)
          set b1 := st.builder.pushLeaf (ajpuCyclePos k ca cb cc)
            (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
          set b2 := b1.pushLeaf (ajpuCycleNeg k ca cb cc)
            (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
          set iPos := st.builder.nodes.length
          set iNeg := b1.nodes.length
          have hP : iPos < b2.nodes.length := by simp [iPos, b1, b2, PoolBuilder.pushLeaf]
          have hN : iNeg < b2.nodes.length := by simp [iNeg, b1, b2, PoolBuilder.pushLeaf]
          set b3 := resolveOnPivot b2 (ajpuRho k ca cb cc) iPos iNeg true hP hN
          set iCyc := b2.nodes.length
          set b4 := b3.pushLeaf (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
          set iTot := b3.nodes.length
          have hT : iTot < b4.nodes.length := by simp [iTot, b4, PoolBuilder.pushLeaf]
          have hC : iCyc < b4.nodes.length := by
            simp [iCyc, b4, PoolBuilder.pushLeaf]; rw [resolveOnPivot_length]; omega
          set b5 := resolveOnPivot b4 xtw iTot iCyc true hT hC
          have hext01 := st.builder.pushLeaf_extends _
            (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
          have hext12 := b1.pushLeaf_extends _
            (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
          have hext23 := resolveOnPivot_extends b2 (ajpuRho k ca cb cc) iPos iNeg true hP hN
          have hext34 := b3.pushLeaf_extends _ (gtTotClause_mem_ajpuGtCNF hwt)
          have hext45 := resolveOnPivot_extends b4 xtw iTot iCyc true hT hC
          have hext03 := PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext12 hext23)
          have hext35 := PoolBuilder.extends_trans hext34 hext45
          have hlen1 : b1.nodes.length = st.builder.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
          have hlen2 : b2.nodes.length = st.builder.nodes.length + 2 := by
            simp [b1, b2, PoolBuilder.pushLeaf]
          have hlen3 : b3.nodes.length = st.builder.nodes.length + 3 := by
            rw [resolveOnPivot_length, hlen2]
          have hlen4 : b4.nodes.length = st.builder.nodes.length + 4 := by
            simp [b4, PoolBuilder.pushLeaf, hlen3]
          have hlen5 : b5.nodes.length = st.builder.nodes.length + 5 := by
            rw [resolveOnPivot_length, hlen4]
          have hcyc_cl : ∀ lt ∈ b3.clauses.getD iCyc [], litFalsified ρ lt ∨ lt = ⟨xtw, false⟩ := by
            intro lt hlt
            rcases resolveOnPivot_clause_sub b2 (ajpuRho k ca cb cc) iPos iNeg true hP hN lt hlt with
                ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
            · rw [PoolBuilder.clause_getD_eq_of_extends hext12 (by simp [iPos, b1, PoolBuilder.pushLeaf]),
                st.builder.pushLeaf_clause] at hlL
              simp only [ajpuCyclePos, List.mem_cons, List.mem_nil_iff, or_false] at hlL
              rcases hlL with rfl | rfl | rfl | rfl
              · exact hcyc_sub _ ((props.2.2.2 _).mp List.mem_cons_self)
              · exact hcyc_sub _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
              · exact hcyc_sub _ ((props.2.2.2 _).mp
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              · exact absurd rfl hneL
            · rw [b1.pushLeaf_clause] at hlR
              simp only [ajpuCycleNeg, List.mem_cons, List.mem_nil_iff, or_false] at hlR
              rcases hlR with rfl | rfl | rfl | rfl
              · exact hcyc_sub _ ((props.2.2.2 _).mp List.mem_cons_self)
              · exact hcyc_sub _ ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
              · exact hcyc_sub _ ((props.2.2.2 _).mp
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              · exact absurd rfl hneR
          refine ⟨PoolBuilder.extends_trans hext03 hext35,
            by dsimp only [poolStateExtendBuilder]; rw [hlen5], rfl, ?_, ?_, ?_⟩
          · dsimp only [poolStateExtendBuilder]
            rw [hlen5]
            change b4.nodes.length < st.builder.nodes.length + 5
            rw [hlen4]
            omega
          · intro lt hlt
            dsimp only [poolStateExtendBuilder] at hlt
            rcases resolveOnPivot_clause_sub b4 xtw iTot iCyc true hT hC lt hlt with
                ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
            · rw [b3.pushLeaf_clause] at hlL
              simp only [gtTotClause, List.mem_cons, List.mem_nil_iff, or_false] at hlL
              rcases hlL with rfl | rfl
              · exact Or.inr rfl
              · exact absurd rfl hneL
            · rw [PoolBuilder.clause_getD_eq_of_extends hext34 (by simp [iCyc, hlen2, hlen3])] at hlR
              rcases hcyc_cl lt hlR with hf | rfl
              · exact Or.inl hf
              · exact absurd rfl hneR
          · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
            have hr_nin : ajpuRho k ca cb cc ∉ xtw :: pv := fun h => by
              rcases List.mem_cons.mp h with heq | hpv_mem
              · exact hr2 heq
              · rcases hpv (ajpuRho k ca cb cc) hpv_mem with heq | hne
                · exact hr1 heq
                · exact hne hr
            have hfuel4 : b4.nodes.length + 1 ≤ fuel := by
              rw [← resolveOnPivot_length b4 xtw iTot iCyc true hT hC]; exact hfuel
            obtain ⟨pool', hdfs', hcl', hsub', _⟩ :=
              resolveOnPivot_dfs b4 xtw iTot iCyc true hT hC bExt hextExt hfuel4 (htw_nin hpv) hclN
                (fun pool0 hcl0 _ => leafPair_dfs b3 b4 bExt _ _ rfl
                  (PoolBuilder.extends_trans hext45 hextExt) iTot rfl (by omega) hcl0)
                (fun pool1 hcl1 _ => by
                  have hfuel2 : b2.nodes.length + 1 ≤ fuel - 1 := by omega
                  obtain ⟨poolC, hdfsC, hclC, hsubC, _⟩ :=
                    resolveOnPivot_dfs b2 (ajpuRho k ca cb cc) iPos iNeg true hP hN bExt
                      (PoolBuilder.extends_trans hext35 hextExt) hfuel2 hr_nin hcl1
                      (fun poolP hclP _ => leafPair_dfs st.builder b1 bExt _ _ rfl
                        (PoolBuilder.extends_trans hext12 (PoolBuilder.extends_trans hext23
                          (PoolBuilder.extends_trans hext35 hextExt))) iPos rfl (by omega) hclP)
                      (fun poolN hclN2 _ => leafPair_dfs b1 b2 bExt _ _ rfl
                        (PoolBuilder.extends_trans hext23 (PoolBuilder.extends_trans hext35 hextExt))
                        iNeg rfl (by omega) hclN2)
                  exact ⟨poolC, hdfsC, hclC, hsubC⟩)
            exact ⟨pool', hdfs', hcl', hsub', fun x hx => hsub' (hsub hx)⟩

/-- Extended partial-order invariant allowing `pairs` of outside vertices awaiting repair to `tgt`. -/
structure OrdPoolInvExcept (k : Nat) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k))
    (tgt : Fin (ajpuN k)) (pairs : List (Fin (ajpuN k) × Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) : Prop where
  -- Active minimal vertex list is nonempty and duplicate-free.
  M_ne : M ≠ []
  M_nodup : M.Nodup
  -- Target vertex stays active in `M`.
  tgt_mem : tgt ∈ M
  -- Every vertex waiting in `pairs` appears at most once.
  pairs_nodup : (pairs.map Prod.fst).Nodup
  -- Each `(w, mid) ∈ pairs` satisfies `J w = tgt` and witness edges `w → mid → tgt`.
  pairs_spec : ∀ w mid, (w, mid) ∈ pairs →
    w ∉ M ∧ J w = tgt ∧ w ≠ mid ∧ mid ≠ tgt ∧ w ≠ tgt ∧
    ρ (gtVar (ajpuN k) w mid) = some true ∧ ρ (gtVar (ajpuN k) mid tgt) = some true
  -- Every vertex outside `M` is either awaiting repair in `pairs` or already witnesses `J u ∈ M`.
  J_witness : ∀ u : Fin (ajpuN k), u ∉ M →
    u ∈ pairs.map Prod.fst ∨ (J u ∈ M ∧ ρ (gtVar (ajpuN k) u (J u)) = some true)
  -- Distinct vertices inside `M` remain mutually unconstrained.
  M_free : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ρ (gtVar (ajpuN k) a b) = none
  -- Active vertices in `M` have no outgoing `true` edge.
  M_no_true : ∀ a ∈ M, ∀ v : Fin (ajpuN k), ρ (gtVar (ajpuN k) a v) ≠ some true

private theorem ordPoolInvExcept_toOrdPoolInv {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {tgt : Fin (ajpuN k)}
    {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInvExcept k M J tgt [] ρ) :
    OrdPoolInv k M J ρ where
  M_ne := hinv.M_ne
  M_nodup := hinv.M_nodup
  J_witness := fun u hu => by
    rcases hinv.J_witness u hu with hmem | hok
    · cases hmem
    · exact hok
  M_free := hinv.M_free
  M_no_true := hinv.M_no_true

private theorem ordPoolInvExcept_step_true {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {tgt w mid : Fin (ajpuN k)}
    {rest : List (Fin (ajpuN k) × Fin (ajpuN k))} {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInvExcept k M J tgt ((w, mid) :: rest) ρ)
    (hwt_true : ρ (gtVar (ajpuN k) w tgt) = some true) :
    OrdPoolInvExcept k M J tgt rest ρ where
  M_ne := hinv.M_ne
  M_nodup := hinv.M_nodup
  tgt_mem := hinv.tgt_mem
  pairs_nodup := (List.nodup_cons.mp hinv.pairs_nodup).2
  pairs_spec := fun w' m' hw' => hinv.pairs_spec w' m' (List.mem_cons_of_mem _ hw')
  J_witness := fun u hu => by
    rcases hinv.J_witness u hu with hu_mem | hok
    · rcases List.mem_cons.mp hu_mem with rfl | hu_rest
      · have hps := hinv.pairs_spec u mid List.mem_cons_self
        exact Or.inr ⟨by rw [hps.2.1]; exact hinv.tgt_mem, by rw [hps.2.1]; exact hwt_true⟩
      · exact Or.inl hu_rest
    · exact Or.inr hok
  M_free := hinv.M_free
  M_no_true := hinv.M_no_true

private theorem ordPoolInvExcept_assign_true {k : Nat} {M : List (Fin (ajpuN k))}
    {J : Fin (ajpuN k) → Fin (ajpuN k)} {tgt w mid : Fin (ajpuN k)}
    {rest : List (Fin (ajpuN k) × Fin (ajpuN k))} {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hinv : OrdPoolInvExcept k M J tgt ((w, mid) :: rest) ρ)
    (hwt_none : ρ (gtVar (ajpuN k) w tgt) = none) :
    OrdPoolInvExcept k M J tgt rest (assignSet ρ (gtVar (ajpuN k) w tgt) true) := by
  have hps0 := hinv.pairs_spec w mid List.mem_cons_self
  have hw_nm : w ∉ M := hps0.1
  have hw_nin : w ∉ rest.map Prod.fst := (List.nodup_cons.mp hinv.pairs_nodup).1
  have hne_of_true : ∀ v, ρ v = some true → v ≠ gtVar (ajpuN k) w tgt := fun v hv heq => by
    rw [heq, hwt_none] at hv; cases hv
  refine
    { M_ne := hinv.M_ne
      M_nodup := hinv.M_nodup
      tgt_mem := hinv.tgt_mem
      pairs_nodup := (List.nodup_cons.mp hinv.pairs_nodup).2
      pairs_spec := fun w' m' hw' => by
        have hw'_mem : (w', m') ∈ (w, mid) :: rest := List.mem_cons_of_mem _ hw'
        have hps' := hinv.pairs_spec w' m' hw'_mem
        have hw'_ne : w' ≠ w := fun heq =>
          hw_nin (heq ▸ List.mem_map.mpr ⟨(w', m'), hw', rfl⟩)
        have hne1 : gtVar (ajpuN k) w' m' ≠ gtVar (ajpuN k) w tgt := fun h =>
          hw'_ne (gtVar_injective h).1
        have hne2 : gtVar (ajpuN k) m' tgt ≠ gtVar (ajpuN k) w tgt :=
          hne_of_true _ hps'.2.2.2.2.2.2
        refine ⟨hps'.1, hps'.2.1, hps'.2.2.1, hps'.2.2.2.1, hps'.2.2.2.2.1, ?_, ?_⟩
        · rw [assignSet_ne ρ hne1]; exact hps'.2.2.2.2.2.1
        · rw [assignSet_ne ρ hne2]; exact hps'.2.2.2.2.2.2
      J_witness := fun u hu => by
        rcases hinv.J_witness u hu with hu_mem | hok
        · rcases List.mem_cons.mp hu_mem with rfl | hu_rest
          · refine Or.inr ⟨by rw [hps0.2.1]; exact hinv.tgt_mem, ?_⟩
            rw [hps0.2.1, assignSet_self]
          · exact Or.inl hu_rest
        · refine Or.inr ⟨hok.1, ?_⟩
          rw [assignSet_ne ρ (hne_of_true _ hok.2)]
          exact hok.2
      M_free := fun a ha b hb hab => by
        have hne : gtVar (ajpuN k) a b ≠ gtVar (ajpuN k) w tgt := fun h =>
          hw_nm ((gtVar_injective h).1 ▸ ha)
        rw [assignSet_ne ρ hne]
        exact hinv.M_free a ha b hb hab
      M_no_true := fun a ha v => by
        have hne : gtVar (ajpuN k) a v ≠ gtVar (ajpuN k) w tgt := fun h =>
          hw_nm ((gtVar_injective h).1 ▸ ha)
        rw [assignSet_ne ρ hne]
        exact hinv.M_no_true a ha v }

/-- Output state, derived node index, extension proof, and index bound returned by pool solver steps. -/
structure PoolResult (k : Nat) (stIn : PoolState k) where
  -- Updated pool memoization state and builder.
  stOut : PoolState k
  -- Derived node index inside `stOut.builder`.
  idx : Nat
  -- Builder monotonicity witness.
  ext : stIn.builder.Extends stOut.builder
  -- Index bounds check in `stOut.builder`.
  idx_lt : idx < stOut.builder.nodes.length

/-- Type of recursive pool-resolution solver continuations. -/
abbrev SolverFn (k : Nat) :=
  (st : PoolState k) → (M : List (Fin (ajpuN k))) →
  (J : Fin (ajpuN k) → Fin (ajpuN k)) →
  (ρ : PartialAssign (ajpuN k * ajpuN k)) → OrdPoolInv k M J ρ → PoolResult k st

/-- Correctness, size bound, falsification invariant, and DFS closure for a `PoolResult`. -/
def SolverValid (k : Nat) (stIn : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (res : PoolResult k stIn) : Prop :=
  remPool res.stOut ≤ remPool stIn ∧
  res.stOut.builder.nodes.length ≤
    stIn.builder.nodes.length + 8 * (ajpuN k) ^ 3 * (4 * (remPool stIn - remPool res.stOut) + 1) ∧
  (∀ lt ∈ res.stOut.builder.clauses.getD res.idx [], litFalsified ρ lt) ∧
  (∀ (bExt : PoolBuilder (ajpuGtCNF k)) {poolIn : List Nat},
    res.stOut.builder.Extends bExt → PoolClosed bExt.nodes poolIn → stIn.pool ⊆ poolIn →
    res.idx ∈ poolIn → res.stOut.pool ⊆ poolIn) ∧
  (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.stOut.builder.Extends bExt →
    ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
      res.stOut.builder.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → stIn.pool ⊆ poolIn →
      (∀ v ∈ pv, ρ v ≠ none) →
      ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.idx = some pool' ∧
        PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' ∧ res.stOut.pool ⊆ pool')

/-- Generalized DFS regularity wrapper threading an intermediate pool predicate `P` from first child
to second child and target predicate `Q` to the result. -/
theorem resolveOnPivot_dfs_with {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool)
    (hL : iL < b.nodes.length) (hR : iR < b.nodes.length)
    (bExt : PoolBuilder cnf) (hext : (resolveOnPivot b v iL iR leftFirst hL hR).Extends bExt)
    {fuel : Nat} {pathVars : List (Fin n)} {pool : List Nat}
    {P Q : List Nat → Prop}
    (hfuel : b.nodes.length + 1 ≤ fuel)
    (hnin : v ∉ pathVars)
    (hclosed : PoolClosed bExt.nodes pool)
    (hq_already : b.nodes.length ∈ pool → Q pool)
    (hfirst : b.nodes.length ∉ pool → ∃ pool1,
      poolDFSCheck bExt.nodes (fuel - 1) (v :: pathVars) pool (if leftFirst then iL else iR) =
        some pool1 ∧
      PoolClosed bExt.nodes pool1 ∧ pool ⊆ pool1 ∧ P pool1)
    (hsecond : ∀ pool1, PoolClosed bExt.nodes pool1 → pool ⊆ pool1 → P pool1 →
      ∃ pool2,
        poolDFSCheck bExt.nodes (fuel - 1) (v :: pathVars) pool1 (if leftFirst then iR else iL) =
          some pool2 ∧
        PoolClosed bExt.nodes pool2 ∧ pool1 ⊆ pool2 ∧ Q pool2)
    (hq_cons : ∀ pool2, Q pool2 → Q (b.nodes.length :: pool2)) :
    ∃ pool',
      poolDFSCheck bExt.nodes fuel pathVars pool b.nodes.length = some pool' ∧
      PoolClosed bExt.nodes pool' ∧ pool ⊆ pool' ∧ Q pool' := by
  cases fuel with
  | zero => omega
  | succ f =>
    by_cases hmem : b.nodes.length ∈ pool
    · refine ⟨pool, ?_, hclosed, fun _ hx => hx, hq_already hmem⟩
      simp [poolDFSCheck, hmem]
    · obtain ⟨c, hc⟩ := resolveOnPivot_node_at b v iL iR leftFirst hL hR
      have hlt : b.nodes.length < (resolveOnPivot b v iL iR leftFirst hL hR).nodes.length := by
        rw [resolveOnPivot_length]; omega
      have hget : bExt.nodes[b.nodes.length]? = some (.resolve v iL iR leftFirst c) := by
        rw [PoolBuilder.getElem?_eq_of_extends hext hlt]
        exact hc
      have hnin_b : memBool v pathVars = false := by
        cases hm : memBool v pathVars with
        | false => rfl
        | true => exact False.elim (hnin (pool_memBool_iff.mp hm))
      have hcond : (decide (iL < b.nodes.length) && decide (iR < b.nodes.length) &&
          !(memBool v pathVars)) = true := by
        simp [hL, hR, hnin_b]
      rcases hfirst hmem with ⟨pool1, hf, hcl1, hsub1, hp1⟩
      rcases hsecond pool1 hcl1 hsub1 hp1 with ⟨pool2, hs, hcl2, hsub2, hq2⟩
      have hf' : poolDFSCheck bExt.nodes f (v :: pathVars) pool (if leftFirst then iL else iR) =
          some pool1 := by simpa using hf
      have hs' : poolDFSCheck bExt.nodes f (v :: pathVars) pool1 (if leftFirst then iR else iL) =
          some pool2 := by simpa using hs
      have hdfs : poolDFSCheck bExt.nodes (f + 1) pathVars pool b.nodes.length =
          some (b.nodes.length :: pool2) := by
        simp only [poolDFSCheck, hmem, ite_false, hget]
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hf']
        dsimp only
        rw [hs']
      exact ⟨b.nodes.length :: pool2, hdfs, poolDFSCheck_poolClosed bExt.nodes hclosed hdfs,
        fun _ hx => List.mem_cons_of_mem _ (hsub2 (hsub1 hx)), hq_cons pool2 hq2⟩

/-- Extract child node memberships from `PoolClosed` on a `resolveOnPivot` node. -/
theorem resolveOnPivot_pool_child {n : Nat} {cnf : CNF n} (b bExt : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool)
    (hL : iL < b.nodes.length) (hR : iR < b.nodes.length)
    (hext : (resolveOnPivot b v iL iR leftFirst hL hR).Extends bExt)
    {poolIn : List Nat} (hcl : PoolClosed bExt.nodes poolIn)
    (hmem : b.nodes.length ∈ poolIn) :
    iL ∈ poolIn ∧ iR ∈ poolIn := by
  have hcl_u := hcl b.nodes.length hmem
  obtain ⟨c, hc⟩ := resolveOnPivot_node_at b v iL iR leftFirst hL hR
  have hlt : b.nodes.length < (resolveOnPivot b v iL iR leftFirst hL hR).nodes.length := by
    rw [resolveOnPivot_length]; omega
  rw [PoolBuilder.getElem?_eq_of_extends hext hlt, hc] at hcl_u
  exact hcl_u

private def processStepCycContra {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w mid tgt : Fin (ajpuN k)) (hwm : w ≠ mid) (hmt : mid ≠ tgt) (hwt : w ≠ tgt)
    (h1 : ρ (gtVar (ajpuN k) w mid) = some true)
    (h2 : ρ (gtVar (ajpuN k) mid tgt) = some true)
    (h3 : ρ (gtVar (ajpuN k) tgt w) = some true) : PoolResult k st :=
  let rCyc := buildCycContra st ρ w mid tgt hwm hmt hwt
  have hspec := buildCycContra_spec st ρ w mid tgt hwm hmt hwt h1 h2 h3
  ⟨rCyc.1, rCyc.2, hspec.1, hspec.2.2.2.1⟩

private def processStepTotLeaf {k : Nat} (st : PoolState k)
    (w tgt : Fin (ajpuN k)) (hwt : w ≠ tgt) : PoolResult k st :=
  let b1 := st.builder.pushLeaf (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
  let hext01 := st.builder.pushLeaf_extends (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
  ⟨poolStateExtendBuilder st b1 hext01, st.builder.nodes.length,
    hext01, by dsimp only [poolStateExtendBuilder]; simp [b1, PoolBuilder.pushLeaf]⟩

private def processStepTransLeaf {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w mid tgt : Fin (ajpuN k)) (hwm : w ≠ mid) (hmt : mid ≠ tgt) (hwt : w ≠ tgt)
    (h1 : ρ (gtVar (ajpuN k) w mid) = some true)
    (h2 : ρ (gtVar (ajpuN k) mid tgt) = some true)
    (htw_none : ρ (gtVar (ajpuN k) tgt w) = none) : PoolResult k st :=
  let rTr := buildTransLeaf st ρ w mid tgt hwm hmt hwt
  have hspec := buildTransLeaf_spec st ρ w mid tgt hwm hmt hwt h1 h2 htw_none
  ⟨rTr.1, rTr.2, hspec.1, hspec.2.2.2.1⟩

private def processStepNoneFalse {k : Nat} (st : PoolState k)
    (w tgt : Fin (ajpuN k)) (hwt : w ≠ tgt) (rSub : PoolResult k st) : PoolResult k st :=
  let xwt := gtVar (ajpuN k) w tgt
  let b1 := rSub.stOut.builder.pushLeaf (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
  let iTot := rSub.stOut.builder.nodes.length
  have hT : iTot < b1.nodes.length := by simp [iTot, b1, PoolBuilder.pushLeaf]
  have hS : rSub.idx < b1.nodes.length := by
    have := rSub.idx_lt; simp [b1, PoolBuilder.pushLeaf]; omega
  let b2 := resolveOnPivot b1 xwt iTot rSub.idx true hT hS
  have hext_sub := PoolBuilder.extends_trans (rSub.stOut.builder.pushLeaf_extends _ _)
    (resolveOnPivot_extends b1 xwt iTot rSub.idx true hT hS)
  ⟨poolStateExtendBuilder rSub.stOut b2 hext_sub, b1.nodes.length,
    PoolBuilder.extends_trans rSub.ext hext_sub,
    by dsimp only [poolStateExtendBuilder]; rw [resolveOnPivot_length]; omega⟩

private def processStepNoneNone {k : Nat} (st : PoolState k)
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (w mid tgt : Fin (ajpuN k)) (hwm : w ≠ mid) (hmt : mid ≠ tgt) (hwt : w ≠ tgt)
    (h1 : ρ (gtVar (ajpuN k) w mid) = some true)
    (h2 : ρ (gtVar (ajpuN k) mid tgt) = some true)
    (htw_none : ρ (gtVar (ajpuN k) tgt w) = none)
    (rSub : PoolResult k st) : PoolResult k st :=
  let xwt := gtVar (ajpuN k) w tgt
  let rTr := buildTransLeaf rSub.stOut ρ w mid tgt hwm hmt hwt
  have htr := buildTransLeaf_spec rSub.stOut ρ w mid tgt hwm hmt hwt h1 h2 htw_none
  have hTr : rTr.2 < rTr.1.builder.nodes.length := htr.2.2.2.1
  have hSub : rSub.idx < rTr.1.builder.nodes.length :=
    Nat.lt_of_lt_of_le rSub.idx_lt (extends_len_le htr.1)
  let bFin := resolveOnPivot rTr.1.builder xwt rTr.2 rSub.idx false hTr hSub
  have hext_tr := resolveOnPivot_extends rTr.1.builder xwt rTr.2 rSub.idx false hTr hSub
  ⟨poolStateExtendBuilder rTr.1 bFin hext_tr, rTr.1.builder.nodes.length,
    PoolBuilder.extends_trans rSub.ext (PoolBuilder.extends_trans htr.1 hext_tr),
    by dsimp only [poolStateExtendBuilder]; rw [resolveOnPivot_length]; omega⟩

/-- Repair outside vertices in `pairs` (`w → mid → tgt`) before calling recursive pool solver `go`. -/
def processWList {k : Nat} (go : SolverFn k) (st : PoolState k)
    (M : List (Fin (ajpuN k))) (J : Fin (ajpuN k) → Fin (ajpuN k))
    (tgt : Fin (ajpuN k)) (pairs : List (Fin (ajpuN k) × Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInvExcept k M J tgt pairs ρ) : PoolResult k st :=
  match pairs with
  | [] => go st M J ρ (ordPoolInvExcept_toOrdPoolInv hinv)
  | (w, mid) :: rest =>
    have hps := hinv.pairs_spec w mid List.mem_cons_self
    have hwm : w ≠ mid := hps.2.2.1
    have hmt : mid ≠ tgt := hps.2.2.2.1
    have hwt : w ≠ tgt := hps.2.2.2.2.1
    let xwt := gtVar (ajpuN k) w tgt
    let xtw := gtVar (ajpuN k) tgt w
    match hwt_v : ρ xwt with
    | some true =>
      processWList go st M J tgt rest ρ (ordPoolInvExcept_step_true hinv hwt_v)
    | some false =>
      match htw_v : ρ xtw with
      | some true =>
        processStepCycContra st ρ w mid tgt hwm hmt hwt hps.2.2.2.2.2.1 hps.2.2.2.2.2.2 htw_v
      | some false =>
        processStepTotLeaf st w tgt hwt
      | none =>
        processStepTransLeaf st ρ w mid tgt hwm hmt hwt hps.2.2.2.2.2.1 hps.2.2.2.2.2.2 htw_v
    | none =>
      match htw_v : ρ xtw with
      | some true =>
        processStepCycContra st ρ w mid tgt hwm hmt hwt hps.2.2.2.2.2.1 hps.2.2.2.2.2.2 htw_v
      | some false =>
        let ρ' := assignSet ρ xwt true
        let rSub := processWList go st M J tgt rest ρ' (ordPoolInvExcept_assign_true hinv hwt_v)
        processStepNoneFalse st w tgt hwt rSub
      | none =>
        let ρ' := assignSet ρ xwt true
        let rSub := processWList go st M J tgt rest ρ' (ordPoolInvExcept_assign_true hinv hwt_v)
        processStepNoneNone st ρ w mid tgt hwm hmt hwt hps.2.2.2.2.2.1 hps.2.2.2.2.2.2 htw_v rSub

/-- Correctness, linear `≤ 6 * pairs.length` step overhead, and DFS closure for `processWList`. -/
theorem processWList_spec {k : Nat} (go : SolverFn k) (st : PoolState k)
    (hgo : ∀ (st' : PoolState k) (M' : List (Fin (ajpuN k))) (J' : Fin (ajpuN k) → Fin (ajpuN k))
      (ρ' : PartialAssign (ajpuN k * ajpuN k)) (hinv' : OrdPoolInv k M' J' ρ'),
      remPool st' ≤ remPool st → SolverValid k st' ρ' (go st' M' J' ρ' hinv')) :
    ∀ (pairs : List (Fin (ajpuN k) × Fin (ajpuN k))) (M : List (Fin (ajpuN k)))
      (J : Fin (ajpuN k) → Fin (ajpuN k)) (tgt : Fin (ajpuN k))
      (ρ : PartialAssign (ajpuN k * ajpuN k))
      (hinv : OrdPoolInvExcept k M J tgt pairs ρ),
      let res := processWList go st M J tgt pairs ρ hinv
      remPool res.stOut ≤ remPool st ∧
      res.stOut.builder.nodes.length ≤
        st.builder.nodes.length + 6 * pairs.length +
          8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool res.stOut) + 1) ∧
      (∀ lt ∈ res.stOut.builder.clauses.getD res.idx [], litFalsified ρ lt) ∧
      (∀ (bExt : PoolBuilder (ajpuGtCNF k)) {poolIn : List Nat},
        res.stOut.builder.Extends bExt → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
        res.idx ∈ poolIn → res.stOut.pool ⊆ poolIn) ∧
      (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.stOut.builder.Extends bExt →
        ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
          res.stOut.builder.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
          (∀ v ∈ pv, ρ v ≠ none) →
          ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.idx = some pool' ∧
            PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' ∧ res.stOut.pool ⊆ pool') := by
  intro pairs
  induction pairs with
  | nil =>
    intro M J tgt ρ hinv
    have h := hgo st M J ρ (ordPoolInvExcept_toOrdPoolInv hinv) (Nat.le_refl _)
    dsimp only [processWList]
    refine ⟨h.1, by simp [h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | cons p rest ih =>
    rcases p with ⟨w, mid⟩
    intro M J tgt ρ hinv
    have hps := hinv.pairs_spec w mid List.mem_cons_self
    have hwm : w ≠ mid := hps.2.2.1
    have hmt : mid ≠ tgt := hps.2.2.2.1
    have hwt : w ≠ tgt := hps.2.2.2.2.1
    let xwt := gtVar (ajpuN k) w tgt
    let xtw := gtVar (ajpuN k) tgt w
    cases hwt_v : ρ xwt with
    | some bWt =>
      cases bWt with
      | true =>
        dsimp only [processWList]
        split <;> try solve | (rename_i h; rw [hwt_v] at h; cases h)
        have hih := ih M J tgt ρ (ordPoolInvExcept_step_true hinv hwt_v)
        refine ⟨hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
        simp only [List.length_cons]
        omega
      | false =>
        cases htw_v : ρ xtw with
        | some bTw =>
          cases bTw with
          | true =>
            dsimp only [processWList]
            split <;> try solve | (rename_i h; rw [hwt_v] at h; cases h)
            split <;> try solve | (rename_i h; rw [htw_v] at h; cases h)
            dsimp only [processStepCycContra]
            have hc := buildCycContra_spec st ρ w mid tgt hwm hmt hwt
              hps.2.2.2.2.2.1 hps.2.2.2.2.2.2 htw_v
            refine ⟨by rw [hc.2.2.1], ?_, hc.2.2.2.2.1,
              fun _ _ _ _ hsub _ => by rw [buildCycContra_pool]; exact hsub, hc.2.2.2.2.2⟩
            have h1 : (buildCycContra st ρ w mid tgt hwm hmt hwt).1.builder.nodes.length ≤
                st.builder.nodes.length + 3 := hc.2.1
            have h0 : 0 ≤ 8 * (ajpuN k) ^ 3 *
                (4 * (remPool st - remPool (buildCycContra st ρ w mid tgt hwm hmt hwt).1) + 1) :=
              Nat.zero_le _
            simp only [List.length_cons]
            omega
          | false =>
            dsimp only [processWList]
            split <;> try solve | (rename_i h; rw [hwt_v] at h; cases h)
            split <;> try solve | (rename_i h; rw [htw_v] at h; cases h)
            dsimp only [processStepTotLeaf]
            set b1 := st.builder.pushLeaf (gtTotClause (ajpuN k) w tgt) (gtTotClause_mem_ajpuGtCNF hwt)
            have hlen1 : b1.nodes.length = st.builder.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
            refine ⟨Nat.le_refl _, ?_, ?_, fun _ _ _ _ hsub _ => hsub, ?_⟩
            · rw [remPool_extendBuilder]
              change b1.nodes.length ≤ st.builder.nodes.length + 6 * ((w, mid) :: rest).length +
                8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool st) + 1)
              rw [hlen1]
              have h0 : 0 ≤ 8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool st) + 1) := Nat.zero_le _
              simp only [List.length_cons]
              omega
            · intro lt hlt
              dsimp only [poolStateExtendBuilder] at hlt
              rw [st.builder.pushLeaf_clause] at hlt
              simp only [gtTotClause, List.mem_cons, List.mem_nil_iff, or_false] at hlt
              rcases hlt with rfl | rfl
              · exact hwt_v
              · exact htw_v
            · intro bExt hextExt fuel pv poolIn hfuel hclN hsub _
              obtain ⟨pool', hdfs', hcl', hsub'⟩ :=
                leafPair_dfs st.builder b1 bExt (gtTotClause (ajpuN k) w tgt)
                  (gtTotClause_mem_ajpuGtCNF hwt) rfl hextExt st.builder.nodes.length rfl
                  (fuel := fuel) (pv := pv)
                  (by dsimp only [poolStateExtendBuilder] at hfuel; rw [← hlen1]; exact hfuel) hclN
              exact ⟨pool', hdfs', hcl', hsub', fun x hx => hsub' (hsub hx)⟩
        | none =>
          dsimp only [processWList]
          split <;> try solve | (rename_i h; rw [hwt_v] at h; cases h)
          split <;> try solve | (rename_i h; rw [htw_v] at h; cases h)
          dsimp only [processStepTransLeaf]
          have htr := buildTransLeaf_spec st ρ w mid tgt hwm hmt hwt
            hps.2.2.2.2.2.1 hps.2.2.2.2.2.2 htw_v
          refine ⟨by rw [htr.2.2.1], ?_, ?_,
            fun _ _ _ _ hsub _ => by rw [buildTransLeaf_pool]; exact hsub, ?_⟩
          · have h1 := htr.2.1
            have h0 : 0 ≤ 8 * (ajpuN k) ^ 3 *
                (4 * (remPool st - remPool (buildTransLeaf st ρ w mid tgt hwm hmt hwt).1) + 1) :=
              Nat.zero_le _
            simp only [List.length_cons]
            omega
          · intro lt hlt
            rcases htr.2.2.2.2.1 lt hlt with hf | rfl
            · exact hf
            · exact hwt_v
          · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
            exact htr.2.2.2.2.2 bExt hextExt hfuel hclN hsub (fun v hv => Or.inr (hpv v hv))
    | none =>
      let ρ' := assignSet ρ xwt true
      have hih := ih M J tgt ρ' (ordPoolInvExcept_assign_true hinv hwt_v)
      cases htw_v : ρ xtw with
      | some bTw =>
        cases bTw with
        | true =>
          dsimp only [processWList]
          split <;> try solve | (rename_i h; rw [hwt_v] at h; cases h)
          split <;> try solve | (rename_i h; rw [htw_v] at h; cases h)
          dsimp only [processStepCycContra]
          have hc := buildCycContra_spec st ρ w mid tgt hwm hmt hwt
            hps.2.2.2.2.2.1 hps.2.2.2.2.2.2 htw_v
          refine ⟨by rw [hc.2.2.1], ?_, hc.2.2.2.2.1,
            fun _ _ _ _ hsub _ => by rw [buildCycContra_pool]; exact hsub, hc.2.2.2.2.2⟩
          have h1 := hc.2.1
          have h0 : 0 ≤ 8 * (ajpuN k) ^ 3 *
              (4 * (remPool st - remPool (buildCycContra st ρ w mid tgt hwm hmt hwt).1) + 1) :=
            Nat.zero_le _
          simp only [List.length_cons]
          omega
        | false =>
          dsimp only [processWList]
          split <;> try solve | (rename_i h; rw [hwt_v] at h; cases h)
          split <;> try solve | (rename_i h; rw [htw_v] at h; cases h)
          dsimp only [processStepNoneFalse]
          let rSub := processWList go st M J tgt rest ρ' (ordPoolInvExcept_assign_true hinv hwt_v)
          let b1 := rSub.stOut.builder.pushLeaf (gtTotClause (ajpuN k) w tgt)
            (gtTotClause_mem_ajpuGtCNF hwt)
          let iTot := rSub.stOut.builder.nodes.length
          have hT : iTot < b1.nodes.length := by simp [iTot, b1, PoolBuilder.pushLeaf]
          have hS : rSub.idx < b1.nodes.length := by
            have := rSub.idx_lt; simp [b1, PoolBuilder.pushLeaf]; omega
          let b2 := resolveOnPivot b1 xwt iTot rSub.idx true hT hS
          have hext01 : rSub.stOut.builder.Extends b1 := rSub.stOut.builder.pushLeaf_extends _ _
          have hext12 : b1.Extends b2 := resolveOnPivot_extends b1 xwt iTot rSub.idx true hT hS
          have hlen1 : b1.nodes.length = rSub.stOut.builder.nodes.length + 1 := by
            simp [b1, PoolBuilder.pushLeaf]
          have hlen2 : b2.nodes.length = rSub.stOut.builder.nodes.length + 2 := by
            rw [resolveOnPivot_length, hlen1]
          have hsub_mem : ∀ (bExt : PoolBuilder (ajpuGtCNF k)) {poolIn : List Nat},
              b2.Extends bExt → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
              b1.nodes.length ∈ poolIn → rSub.stOut.pool ⊆ poolIn := by
            intro bExt poolIn hext hcl hsub hmem
            have hch := resolveOnPivot_pool_child b1 bExt xwt iTot rSub.idx true hT hS hext hcl hmem
            exact hih.2.2.2.1 bExt (PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext12 hext))
              hcl hsub hch.2
          refine ⟨hih.1, ?_, ?_, fun bExt poolIn hext hcl hsub hmem => hsub_mem bExt hext hcl hsub hmem, ?_⟩
          · have hsub_len : rSub.stOut.builder.nodes.length ≤ st.builder.nodes.length + 6 * rest.length +
                8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool rSub.stOut) + 1) := hih.2.1
            rw [remPool_extendBuilder]
            change b2.nodes.length ≤ st.builder.nodes.length + 6 * ((w, mid) :: rest).length +
              8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool rSub.stOut) + 1)
            rw [hlen2]
            simp only [List.length_cons]
            omega
          · intro lt hlt
            dsimp only [poolStateExtendBuilder] at hlt
            rcases resolveOnPivot_clause_sub b1 xwt iTot rSub.idx true hT hS lt hlt with
                ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
            · rw [rSub.stOut.builder.pushLeaf_clause] at hlL
              simp only [gtTotClause, List.mem_cons, List.mem_nil_iff, or_false] at hlL
              rcases hlL with rfl | rfl
              · exact absurd rfl hneL
              · exact htw_v
            · rw [PoolBuilder.clause_getD_eq_of_extends hext01 rSub.idx_lt] at hlR
              have hf' := hih.2.2.1 lt hlR
              have hne_v : lt.var ≠ xwt := fun heq => by
                dsimp only [litFalsified, ρ'] at hf'
                rw [heq, assignSet_self] at hf'
                rcases lt with ⟨lv, ls⟩
                dsimp only at heq hf'
                subst heq
                cases ls
                · exact absurd rfl hneR
                · exact absurd hf' (by decide)
              dsimp only [litFalsified, ρ'] at hf' ⊢
              rwa [assignSet_ne ρ hne_v] at hf'
          · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
            have hnin : xwt ∉ pv := fun h => hpv xwt h hwt_v
            have hfuel1 : b1.nodes.length + 1 ≤ fuel := by
              rw [← resolveOnPivot_length b1 xwt iTot rSub.idx true hT hS]; exact hfuel
            exact resolveOnPivot_dfs_with b1 xwt iTot rSub.idx true hT hS bExt hextExt hfuel1 hnin hclN
              (P := fun p => st.pool ⊆ p) (Q := fun p => rSub.stOut.pool ⊆ p)
              (fun hmem => hsub_mem bExt hextExt hclN hsub hmem)
              (fun _ => by
                obtain ⟨pool0, hdfs0, hcl0, hsub0⟩ :=
                  leafPair_dfs rSub.stOut.builder b1 bExt _ _ rfl
                    (PoolBuilder.extends_trans hext12 hextExt) iTot rfl
                    (fuel := fuel - 1) (by have := hlen1; omega) hclN
                exact ⟨pool0, hdfs0, hcl0, hsub0, fun x hx => hsub0 (hsub hx)⟩)
              (fun pool1 hcl1 _ hp1 => by
                have hle_sub : rSub.stOut.builder.nodes.length ≤ fuel - 1 := by
                  have hsub_len : rSub.stOut.builder.nodes.length ≤ b1.nodes.length :=
                    extends_len_le hext01
                  omega
                exact hih.2.2.2.2 bExt
                  (PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext12 hextExt))
                  hle_sub hcl1 hp1 (fun v hv => by
                    rcases List.mem_cons.mp hv with rfl | hv_pv
                    · simp [ρ', assignSet_self]
                    · have hne_v : v ≠ xwt := fun heq => hpv v hv_pv (heq ▸ hwt_v)
                      dsimp only [ρ']
                      rw [assignSet_ne ρ hne_v]
                      exact hpv v hv_pv))
              (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx))
      | none =>
        dsimp only [processWList]
        split <;> try solve | (rename_i h; rw [hwt_v] at h; cases h)
        split <;> try solve | (rename_i h; rw [htw_v] at h; cases h)
        dsimp only [processStepNoneNone]
        let rSub := processWList go st M J tgt rest ρ' (ordPoolInvExcept_assign_true hinv hwt_v)
        let rTr := buildTransLeaf rSub.stOut ρ w mid tgt hwm hmt hwt
        have htr := buildTransLeaf_spec rSub.stOut ρ w mid tgt hwm hmt hwt
          hps.2.2.2.2.2.1 hps.2.2.2.2.2.2 htw_v
        have hTr : rTr.2 < rTr.1.builder.nodes.length := htr.2.2.2.1
        have hSub : rSub.idx < rTr.1.builder.nodes.length :=
          Nat.lt_of_lt_of_le rSub.idx_lt (extends_len_le htr.1)
        let bFin := resolveOnPivot rTr.1.builder xwt rTr.2 rSub.idx false hTr hSub
        have hextFin := resolveOnPivot_extends rTr.1.builder xwt rTr.2 rSub.idx false hTr hSub
        have hlenFin : bFin.nodes.length = rTr.1.builder.nodes.length + 1 :=
          resolveOnPivot_length _ _ _ _ _ _ _
        have htr_pool : rTr.1.pool = rSub.stOut.pool :=
          buildTransLeaf_pool rSub.stOut ρ w mid tgt hwm hmt hwt
        have hsub_mem : ∀ (bExt : PoolBuilder (ajpuGtCNF k)) {poolIn : List Nat},
            bFin.Extends bExt → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
            rTr.1.builder.nodes.length ∈ poolIn → rTr.1.pool ⊆ poolIn := by
          intro bExt poolIn hext hcl hsub hmem
          have hch := resolveOnPivot_pool_child rTr.1.builder bExt xwt rTr.2 rSub.idx false
            hTr hSub hext hcl hmem
          rw [htr_pool]
          exact hih.2.2.2.1 bExt (PoolBuilder.extends_trans htr.1 (PoolBuilder.extends_trans hextFin hext))
            hcl hsub hch.2
        refine ⟨?_, ?_, ?_, fun bExt poolIn hext hcl hsub hmem => hsub_mem bExt hext hcl hsub hmem, ?_⟩
        · rw [remPool_extendBuilder, htr.2.2.1]
          exact hih.1
        · rw [remPool_extendBuilder, htr.2.2.1]
          dsimp only [poolStateExtendBuilder]
          rw [hlenFin]
          have h1 : rTr.1.builder.nodes.length ≤ rSub.stOut.builder.nodes.length + 5 := htr.2.1
          have h2 : rSub.stOut.builder.nodes.length ≤ st.builder.nodes.length + 6 * rest.length +
              8 * (ajpuN k) ^ 3 * (4 * (remPool st - remPool rSub.stOut) + 1) := hih.2.1
          simp only [List.length_cons]
          omega
        · intro lt hlt
          dsimp only [poolStateExtendBuilder] at hlt
          rcases resolveOnPivot_clause_sub rTr.1.builder xwt rTr.2 rSub.idx false hTr hSub lt hlt with
              ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
          · rcases htr.2.2.2.2.1 lt hlL with hf | rfl
            · exact hf
            · exact absurd rfl hneL
          · rw [PoolBuilder.clause_getD_eq_of_extends htr.1 rSub.idx_lt] at hlR
            have hf' := hih.2.2.1 lt hlR
            have hne_v : lt.var ≠ xwt := fun heq => by
              dsimp only [litFalsified, ρ'] at hf'
              rw [heq, assignSet_self] at hf'
              rcases lt with ⟨lv, ls⟩
              dsimp only at heq hf'
              subst heq
              cases ls
              · exact absurd rfl hneR
              · exact absurd hf' (by decide)
            dsimp only [litFalsified, ρ'] at hf' ⊢
            rwa [assignSet_ne ρ hne_v] at hf'
        · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
          have hnin : xwt ∉ pv := fun h => hpv xwt h hwt_v
          have hfuel1 : rTr.1.builder.nodes.length + 1 ≤ fuel := by
            rw [← hlenFin]; exact hfuel
          exact resolveOnPivot_dfs_with rTr.1.builder xwt rTr.2 rSub.idx false hTr hSub bExt hextExt
            hfuel1 hnin hclN
            (P := fun p => rSub.stOut.pool ⊆ p) (Q := fun p => rTr.1.pool ⊆ p)
            (fun hmem => hsub_mem bExt hextExt hclN hsub hmem)
            (fun _ => by
              have hle_sub : rSub.stOut.builder.nodes.length ≤ fuel - 1 := by
                have htr_len : rSub.stOut.builder.nodes.length ≤ rTr.1.builder.nodes.length :=
                  extends_len_le htr.1
                omega
              exact hih.2.2.2.2 bExt (PoolBuilder.extends_trans htr.1 (PoolBuilder.extends_trans hextFin hextExt))
                hle_sub hclN hsub (fun v hv => by
                  rcases List.mem_cons.mp hv with rfl | hv_pv
                  · simp [ρ', assignSet_self]
                  · have hne_v : v ≠ xwt := fun heq => hpv v hv_pv (heq ▸ hwt_v)
                    dsimp only [ρ']
                    rw [assignSet_ne ρ hne_v]
                    exact hpv v hv_pv))
            (fun pool1 hcl1 _ hp1 => by
              have hle_tr : rTr.1.builder.nodes.length ≤ fuel - 1 := by omega
              exact htr.2.2.2.2.2 bExt (PoolBuilder.extends_trans hextFin hextExt) hle_tr hcl1 hp1
                (fun v hv => by
                  rcases List.mem_cons.mp hv with rfl | hv_pv
                  · exact Or.inl rfl
                  · exact Or.inr (hpv v hv_pv)))
            (fun _ hq x hx => List.mem_cons_of_mem _ (hq hx))

end PNP.PoolResLemmaExtract
