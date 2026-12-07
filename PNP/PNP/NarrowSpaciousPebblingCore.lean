/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PebblingDAGAndBWCore
import PNP.ResolutionBlackboardSpaceCore

/-!
# Narrow Proofs May Be Spacious: `OR₂`-Substituted Pebbling Core & Subconfiguration Game

This module establishes the combinatorial and propositional foundations for Nordström's
(*SIAM J. Comput.* 39(1):59–121, 2009; *STOC 2006*) and Ben-Sasson–Nordström's (*FOCS 2008* /
*J. ACM*) separation of Resolution clause space from width and proof length:

1. **`OR₂`-Substituted Pebbling Contradiction (`pebOR2CNF G`):**
   Given any fan-in-2 pebbling DAG `G : PebDAG` (`PebblingDAGAndBWCore`), each vertex `v` is
   represented by two Boolean variables `xorVarX v` (`2 * v`) and `xorVarY v` (`2 * v + 1`) with
   semantic value `or2Val α v := α (xorVarX v) || α (xorVarY v)`. The CNF `pebOR2CNF G` consists of:
   - Source clauses `x_{s,0} ∨ x_{s,1}` (width `2`) for every source `s` (`G.parents s = none`);
   - Propagation clauses `¬x_{u,a} ∨ ¬x_{w,b} ∨ x_{v,0} ∨ x_{v,1}` (width `4`, 4 clauses per
     internal vertex `v` with parents `(u, w)`, ranging over `(a, b) ∈ Bool × Bool`);
   - Sink unit clauses `¬x_{t,0}` and `¬x_{t,1}` (width `1`) at `t = G.sink`.
   We prove exact `4`-CNF width (`cnfWidth (pebOR2CNF G) ≤ 4`), linear clause count
   (`(pebOR2CNF G).length ≤ 4 * G.numVerts + 2`), and unsatisfiability (`pebOR2CNF_unsat`).
2. **Constant-Width (`≤ 4`), Linear-Length Resolution Refutations of `pebOR2CNF G`:**
   By topological bottom-up induction on `G`, we construct an explicit weakening-free
   `ResConfigProof (pebOR2CNF G)` of step length `≤ 12 * G.numVerts + 4` and clause width `≤ 4`
   (`pebOR2CNF_linear_length_const_width`), together with its `DAGResProof` and `ResSpaceProof`
   corollaries (`pebOR2CNF_dagRes_linear_const_width`, `pebOR2CNF_resSpace_linear_const_width`).
3. **Pebble-Subconfiguration Derivation Game (`SubcfgEvent`, `SubcfgDeriv`) & Black–White
   Pebbling Projection (`subcfgDeriv_to_bwPebTrace`):**
   Formalizes the Nordström / Ben-Sasson–Nordström pebble-subconfiguration derivation game with
   vertex introduction `v⟨parents(v)⟩`, sink introduction `⊥⟨{sink}⟩`, cut/merge
   `(h⟨W₁ ∪ {u}⟩, u⟨W₂⟩) ↦ h⟨(W₁ \ {u}) ∪ W₂⟩`, and arbitrary erasure. By pruning to ancestors of
   the final contradiction `⊥⟨∅⟩` and simulating each surviving event by valid `BWPebStep` moves
   on `G`, we prove that every `SubcfgDeriv G` of peak pebble count `s` projects to a complete
   `BWPebTrace G` of peak `≤ s` (`subcfgDeriv_to_bwPebTrace`, hence `bwPebCost G ≤ D.peak`).

## References

- Jakob Nordström (2009), *Narrow Proofs May Be Spacious: Separating Space and Width in
  Resolution*, SIAM J. Comput. 39(1):59–121 (`doi:10.1137/060668250`; STOC 2006).
- Eli Ben-Sasson and Jakob Nordström (2008), *Short Proofs May Be Spacious: An Optimal Separation
  of Space and Length in Resolution*, FOCS 2008, 709–718 (J. ACM 58(6), 2011).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NarrowSpaciousPebblingCore

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore

/-! ## Section 1: `OR₂`-Substituted Pebbling Contradiction (`pebOR2CNF G`) -/

/-- Semantic `OR₂` value of DAG vertex `v` under an assignment `α : Assignment (2 * G.numVerts)`:
true iff at least one of the two copy variables `xorVarX v` (`2*v`) or `xorVarY v` (`2*v + 1`)
is true. -/
def or2Val {G : PebDAG} (α : Assignment (2 * G.numVerts)) (v : Fin G.numVerts) : Bool :=
  α (xorVarX v) || α (xorVarY v)

/-- Copy variable `a ∈ Bool` (`false ↦ xorVarX v`, `true ↦ xorVarY v`) for DAG vertex `v`. -/
def copyVar {G : PebDAG} (v : Fin G.numVerts) (a : Bool) : Fin (2 * G.numVerts) :=
  if a then xorVarY v else xorVarX v

/-- `copyVar v a` is `xorVarX v` when `a = false` and `xorVarY v` when `a = true`. -/
@[simp] theorem copyVar_false {G : PebDAG} (v : Fin G.numVerts) :
    copyVar v false = xorVarX v := rfl

/-- `copyVar v true` equals `xorVarY v`. -/
@[simp] theorem copyVar_true {G : PebDAG} (v : Fin G.numVerts) :
    copyVar v true = xorVarY v := rfl

/-- Vertex-index recovery: `copyVar v a` belongs to vertex `v`, so two `copyVar`s for distinct
vertices are always distinct. -/
theorem copyVar_ne_of_vert_ne {G : PebDAG} {u v : Fin G.numVerts} (huv : u ≠ v) (a b : Bool) :
    copyVar u a ≠ copyVar v b := by
  cases a <;> cases b <;> simp only [copyVar_false, copyVar_true]
  · intro h; exact huv (xorVarX_inj h)
  · exact xorVarX_ne_xorVarY u v
  · exact xorVarY_ne_xorVarX u v
  · intro h; exact huv (xorVarY_inj h)

/-- If `α (copyVar v a) = true` for either `a : Bool`, then `or2Val α v = true`. -/
theorem or2Val_eq_true_of_copyVar {G : PebDAG} {α : Assignment (2 * G.numVerts)}
    {v : Fin G.numVerts} {a : Bool} (h : α (copyVar v a) = true) :
    or2Val α v = true := by
  cases a <;> simp_all [or2Val]

/-- Target positive `OR₂` clause `x_{v,0} ∨ x_{v,1}` asserting `or2Val α v = true`. -/
def pebOR2TrueClause (G : PebDAG) (v : Fin G.numVerts) : Clause (2 * G.numVerts) :=
  [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]

/-- Single propagation clause `¬x_{u,a} ∨ ¬x_{w,b} ∨ x_{v,0} ∨ x_{v,1}` for an internal vertex `v`
with parents `(u, w)` and copy choices `(a, b) : Bool × Bool`. -/
def pebOR2PropClause (G : PebDAG) (u w v : Fin G.numVerts) (a b : Bool) :
    Clause (2 * G.numVerts) :=
  [⟨copyVar u a, false⟩, ⟨copyVar w b, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]

/-- All four propagation clauses for an internal vertex `v` with parents `(u, w)`. -/
def pebOR2InternalClauses (G : PebDAG) (u w v : Fin G.numVerts) : CNF (2 * G.numVerts) :=
  [ pebOR2PropClause G u w v false false,
    pebOR2PropClause G u w v false true,
    pebOR2PropClause G u w v true false,
    pebOR2PropClause G u w v true true ]

/-- Clauses emitted by `pebOR2CNF G` for a single vertex `v`: one source clause `[x_{v,0}, x_{v,1}]`
if `v` is a source, or four `4`-literal propagation clauses if `v` has parents `(u, w)`. -/
def pebOR2VertexClauses (G : PebDAG) (v : Fin G.numVerts) : CNF (2 * G.numVerts) :=
  match G.parents v with
  | none => [pebOR2TrueClause G v]
  | some (u, w) => pebOR2InternalClauses G u w v

/-- The two sink unit clauses `[¬x_{t,0}]` and `[¬x_{t,1}]` asserting `or2Val α G.sink = false`. -/
def pebOR2SinkClauses (G : PebDAG) : CNF (2 * G.numVerts) :=
  [[⟨xorVarX G.sink, false⟩], [⟨xorVarY G.sink, false⟩]]

/-- **Nordström's `OR₂`-Substituted Pebbling Contradiction `pebOR2CNF G`:**
an unsatisfiable `4`-CNF over `2 * G.numVerts` variables asserting `or2Val` propagates from
sources to `G.sink`, while `G.sink` is forced false. -/
def pebOR2CNF (G : PebDAG) : CNF (2 * G.numVerts) :=
  (List.finRange G.numVerts).flatMap (pebOR2VertexClauses G) ++ pebOR2SinkClauses G

/-- Every clause of `pebOR2CNF G` has list length at most `4`. -/
theorem pebOR2CNF_clause_length_le_4 {G : PebDAG} {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebOR2CNF G) : c.length ≤ 4 := by
  simp only [pebOR2CNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨v, _, hvc⟩ | hs
  · unfold pebOR2VertexClauses at hvc
    cases hpar : G.parents v with
    | none =>
      rw [hpar] at hvc
      simp only [List.mem_singleton] at hvc
      subst hvc; simp [pebOR2TrueClause]
    | some uw =>
      rw [hpar] at hvc
      rcases uw with ⟨u, w⟩
      simp only [pebOR2InternalClauses, List.mem_cons, List.not_mem_nil, or_false] at hvc
      rcases hvc with rfl | rfl | rfl | rfl <;> simp [pebOR2PropClause]
  · simp only [pebOR2SinkClauses, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp

/-- **`pebOR2CNF G` is a `4`-CNF:** every clause has width at most `4`. -/
theorem cnfWidth_pebOR2CNF_le_4 (G : PebDAG) : cnfWidth (pebOR2CNF G) ≤ 4 := by
  apply cnfWidth_le_of_all
  intro c hc
  exact le_trans (clauseWidth_le_length c) (pebOR2CNF_clause_length_le_4 hc)

/-- Clause-count upper bound: `(pebOR2CNF G).length ≤ 4 * G.numVerts + 2`. -/
theorem pebOR2CNF_length_le (G : PebDAG) : (pebOR2CNF G).length ≤ 4 * G.numVerts + 2 := by
  have hflat : ∀ (l : List (Fin G.numVerts)),
      (l.flatMap (pebOR2VertexClauses G)).length ≤ 4 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hv : (pebOR2VertexClauses G v).length ≤ 4 := by
        unfold pebOR2VertexClauses
        cases G.parents v <;> simp [pebOR2InternalClauses]
      omega
  have h1 := hflat (List.finRange G.numVerts)
  simp only [List.length_finRange] at h1
  simp only [pebOR2CNF, List.length_append, pebOR2SinkClauses, List.length_cons, List.length_nil]
  omega

/-- Semantic characterization of the positive `OR₂` clause `pebOR2TrueClause G v`. -/
theorem pebOR2TrueClause_eval_iff {G : PebDAG} (α : Assignment (2 * G.numVerts))
    (v : Fin G.numVerts) :
    (pebOR2TrueClause G v).eval α = true ↔ or2Val α v = true := by
  simp [pebOR2TrueClause, Clause.eval, Lit.eval, or2Val]

/-- Semantic characterization of the four internal propagation clauses at `(u, w) → v`. -/
theorem pebOR2InternalClauses_eval_iff {G : PebDAG} (α : Assignment (2 * G.numVerts))
    (u w v : Fin G.numVerts) :
    (∀ c ∈ pebOR2InternalClauses G u w v, c.eval α = true) ↔
      ((or2Val α u && or2Val α w) = true → or2Val α v = true) := by
  constructor
  · intro hall huv
    simp only [Bool.and_eq_true, or2Val, Bool.or_eq_true] at huv
    rcases huv with ⟨hu | hu, hw | hw⟩
    · have h := hall (pebOR2PropClause G u w v false false) (by simp [pebOR2InternalClauses])
      simp [pebOR2PropClause, Clause.eval, Lit.eval, hu, hw, or2Val] at h ⊢; exact h
    · have h := hall (pebOR2PropClause G u w v false true) (by simp [pebOR2InternalClauses])
      simp [pebOR2PropClause, Clause.eval, Lit.eval, hu, hw, or2Val] at h ⊢; exact h
    · have h := hall (pebOR2PropClause G u w v true false) (by simp [pebOR2InternalClauses])
      simp [pebOR2PropClause, Clause.eval, Lit.eval, hu, hw, or2Val] at h ⊢; exact h
    · have h := hall (pebOR2PropClause G u w v true true) (by simp [pebOR2InternalClauses])
      simp [pebOR2PropClause, Clause.eval, Lit.eval, hu, hw, or2Val] at h ⊢; exact h
  · intro himp c hc
    simp only [pebOR2InternalClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
    · simp only [pebOR2PropClause, Clause.eval, Lit.eval, copyVar_false, copyVar_true,
        List.any_cons, List.any_nil, Bool.or_false]
      cases hxu : α (xorVarX u) <;> cases hyu : α (xorVarY u) <;>
        cases hxw : α (xorVarX w) <;> cases hyw : α (xorVarY w) <;>
        simp_all [or2Val]

/-- Semantic characterization of the two sink unit clauses `pebOR2SinkClauses G`. -/
theorem pebOR2SinkClauses_eval_iff {G : PebDAG} (α : Assignment (2 * G.numVerts)) :
    (∀ c ∈ pebOR2SinkClauses G, c.eval α = true) ↔ or2Val α G.sink = false := by
  constructor
  · intro hall
    have h0 := hall [⟨xorVarX G.sink, false⟩] (by simp [pebOR2SinkClauses])
    have h1 := hall [⟨xorVarY G.sink, false⟩] (by simp [pebOR2SinkClauses])
    simp [Clause.eval, Lit.eval, or2Val] at h0 h1 ⊢
    exact ⟨h0, h1⟩
  · intro hfalse c hc
    simp only [or2Val, Bool.or_eq_false_iff] at hfalse
    simp only [pebOR2SinkClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [Clause.eval, Lit.eval, hfalse.1, hfalse.2]

/-- **Unsatisfiability of `pebOR2CNF G`:** any assignment satisfying `pebOR2CNF G` forces
`or2Val α v = true` on every vertex `v` by strong induction along topological order, contradicting
the sink unit clauses. -/
theorem pebOR2CNF_unsat (G : PebDAG) : CNF.Unsatisfiable (pebOR2CNF G) := by
  intro α
  by_contra hne
  have hall : (pebOR2CNF G).eval α = true := by
    cases h : (pebOR2CNF G).eval α <;> simp_all
  rw [CNF.eval_eq_true_iff] at hall
  have hvert : ∀ k (hk : k < G.numVerts), or2Val α ⟨k, hk⟩ = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let v : Fin G.numVerts := ⟨k, hk⟩
      have hvc : ∀ c ∈ pebOR2VertexClauses G v, c.eval α = true := by
        intro c hc
        apply hall
        simp only [pebOR2CNF, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨v, List.mem_finRange v, hc⟩
      unfold pebOR2VertexClauses at hvc
      cases hpar : G.parents v with
      | none =>
        rw [hpar] at hvc
        exact (pebOR2TrueClause_eval_iff α v).mp (hvc _ (List.mem_singleton.mpr rfl))
      | some uw =>
        rw [hpar] at hvc
        rcases uw with ⟨u, w⟩
        have hac := G.acyclic v u w hpar
        have hu : or2Val α u = true := ih u.val hac.1 u.isLt
        have hw : or2Val α w = true := ih w.val hac.2 w.isLt
        exact ((pebOR2InternalClauses_eval_iff α u w v).mp hvc) (by simp [hu, hw])
  have hsink_true : or2Val α G.sink = true := hvert G.sink.val G.sink.isLt
  have hsink_false : or2Val α G.sink = false := by
    apply (pebOR2SinkClauses_eval_iff α).mp
    intro c hc
    apply hall
    simp only [pebOR2CNF, List.mem_append]
    exact Or.inr hc
  rw [hsink_true] at hsink_false
  cases hsink_false

/-! ## Section 2: Constant-Width (`≤ 4`), Linear-Length Resolution Refutations of `pebOR2CNF G` -/

private structure OR2DerState (G : PebDAG) where
  cfg : List (Clause (2 * G.numVerts))
  steps : List (ResConfigStep (2 * G.numVerts))
  hrun : resConfigRun [] steps = cfg
  hvalid : resConfigValid (pebOR2CNF G) [] steps = true
  hwidth : ∀ m ∈ resConfigTrace [] steps, ∀ c ∈ m, clauseWidth c ≤ 4

private def OR2DerState.init (G : PebDAG) : OR2DerState G where
  cfg := []
  steps := []
  hrun := rfl
  hvalid := rfl
  hwidth := by
    intro m hm c hc
    simp only [resConfigTrace, List.mem_singleton] at hm
    subst hm
    cases hc

private def OR2DerState.pushDownload {G : PebDAG} (st : OR2DerState G)
    (c : Clause (2 * G.numVerts)) (hc : c ∈ pebOR2CNF G) : OR2DerState G where
  cfg := st.cfg ++ [c]
  steps := st.steps ++ [.download c]
  hrun := by rw [resConfigRun_append, st.hrun]; rfl
  hvalid := by
    rw [resConfigValid_append, st.hvalid, st.hrun]
    simp [resConfigValid, ResConfigStep.isValid, hc]
  hwidth := by
    intro m hm c' hc'
    rcases mem_resConfigTrace_append [] st.steps [.download c] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil,
        or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · rcases List.mem_append.mp hc' with hmem | hmem
        · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hmem
        · simp only [List.mem_singleton] at hmem
          subst hmem
          exact le_trans (clauseWidth_le_length _) (pebOR2CNF_clause_length_le_4 hc)

private def OR2DerState.pushResolve {G : PebDAG} (st : OR2DerState G)
    (v : Fin (2 * G.numVerts)) (iL iR : Nat) {cL cR : Clause (2 * G.numVerts)}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 4) : OR2DerState G where
  cfg := st.cfg ++ [exactResolvent cL cR v]
  steps := st.steps ++ [.resolve v iL iR]
  hrun := by
    rw [resConfigRun_append, st.hrun]
    have hDL : st.cfg.getD iL [] = cL := by rw [List.getD_eq_getElem?_getD, hL]; rfl
    have hDR : st.cfg.getD iR [] = cR := by rw [List.getD_eq_getElem?_getD, hR]; rfl
    simp [resConfigRun, ResConfigStep.next, hDL, hDR, hL, hR]
  hvalid := by
    rw [resConfigValid_append, st.hvalid, st.hrun]
    simp [resConfigValid, ResConfigStep.isValid, hL, hR, hvL, hvR]
  hwidth := by
    intro m hm c' hc'
    have hDL : st.cfg.getD iL [] = cL := by rw [List.getD_eq_getElem?_getD, hL]; rfl
    have hDR : st.cfg.getD iR [] = cR := by rw [List.getD_eq_getElem?_getD, hR]; rfl
    rcases mem_resConfigTrace_append [] st.steps [.resolve v iL iR] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next, hDL, hDR, List.mem_cons, List.not_mem_nil,
        or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · rcases List.mem_append.mp hc' with hmem | hmem
        · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hmem
        · simp only [List.mem_singleton] at hmem
          subst hmem
          exact hw

private theorem mem_pebOR2CNF_source {G : PebDAG} {v : Fin G.numVerts}
    (hp : G.parents v = none) : pebOR2TrueClause G v ∈ pebOR2CNF G := by
  simp only [pebOR2CNF, List.mem_append, List.mem_flatMap]
  left
  refine ⟨v, List.mem_finRange v, ?_⟩
  simp [pebOR2VertexClauses, hp]

private theorem mem_pebOR2CNF_prop {G : PebDAG} {u w v : Fin G.numVerts}
    (hp : G.parents v = some (u, w)) (a b : Bool) :
    pebOR2PropClause G u w v a b ∈ pebOR2CNF G := by
  simp only [pebOR2CNF, List.mem_append, List.mem_flatMap]
  left
  refine ⟨v, List.mem_finRange v, ?_⟩
  cases a <;> cases b <;> simp [pebOR2VertexClauses, hp, pebOR2InternalClauses]

private theorem mem_pebOR2CNF_sinkX (G : PebDAG) :
    [⟨xorVarX G.sink, false⟩] ∈ pebOR2CNF G := by
  simp [pebOR2CNF, pebOR2SinkClauses]

private theorem mem_pebOR2CNF_sinkY (G : PebDAG) :
    [⟨xorVarY G.sink, false⟩] ∈ pebOR2CNF G := by
  simp [pebOR2CNF, pebOR2SinkClauses]

private theorem lit_ne_of_var_ne {n : Nat} {a b : Fin n} (hab : a ≠ b) (sa sb : Bool) :
    (⟨a, sa⟩ : Lit n) ≠ ⟨b, sb⟩ := fun h => hab (congrArg Lit.var h)

/-- Derive a clause whose literal set equals `{x_{v,0}, x_{v,1}}` (and actually contains ONLY those
two positive literals, repeated at most 4 times) from indices holding `x_{u,0} ∨ x_{u,1}` and
`x_{w,0} ∨ x_{w,1}` (represented as lists all of whose elements are `⟨xorVarX ·, true⟩` or
`⟨xorVarY ·, true⟩`, with both present). To keep `exactResolvent` completely syntactic, we carry
the exact 2-element clause `[⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]`? Even simpler: any clause
`c` satisfying `∀ l ∈ c, l = ⟨xorVarX v, true⟩ ∨ l = ⟨xorVarY v, true⟩` and both present! -/
private def IsOR2TrueRep {G : PebDAG} (v : Fin G.numVerts) (c : Clause (2 * G.numVerts)) : Prop :=
  ⟨xorVarX v, true⟩ ∈ c ∧ ⟨xorVarY v, true⟩ ∈ c ∧
    ∀ l ∈ c, l = ⟨xorVarX v, true⟩ ∨ l = ⟨xorVarY v, true⟩

private theorem clauseWidth_le_of_subset_finset {n : Nat} {c : Clause n} {S : Finset (Lit n)}
    (h : ∀ l ∈ c, l ∈ S) : clauseWidth c ≤ S.card := by
  have hsub : clauseSet c ⊆ S := fun l hl => h l (List.mem_toFinset.mp hl)
  rw [← card_clauseSet_eq_clauseWidth c]
  exact Finset.card_le_card hsub

private theorem exactResolvent_mem_iff {n : Nat} {cL cR : Clause n} {v : Fin n} {l : Lit n} :
    l ∈ exactResolvent cL cR v ↔
      (l ∈ cL ∧ l ≠ ⟨v, true⟩) ∨ (l ∈ cR ∧ l ≠ ⟨v, false⟩) :=
  mem_exactResolvent cL cR v l

private theorem finset_card_le_4 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset α)
  have h2 := Finset.card_insert_le b ({c, d} : Finset α)
  have h3 := Finset.card_insert_le c ({d} : Finset α)
  have h4 : ({d} : Finset α).card = 1 := Finset.card_singleton d
  omega

private theorem finset_card_le_3 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 := by
  have h1 := Finset.card_insert_le a ({b, c} : Finset α)
  have h2 := Finset.card_insert_le b ({c} : Finset α)
  have h3 : ({c} : Finset α).card = 1 := Finset.card_singleton c
  omega

private theorem finset_card_le_2 {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 := by
  have h1 := Finset.card_insert_le a ({b} : Finset α)
  have h2 : ({b} : Finset α).card = 1 := Finset.card_singleton b
  omega

/-- Given `st` with `IsOR2TrueRep u` at `iu` and `IsOR2TrueRep w` at `iw` where
`G.parents v = some (u, w)`, append at most `10` steps (4 downloads + 6 resolutions) to derive
a clause satisfying `IsOR2TrueRep v` at the new final index, preserving width `≤ 4` throughout. -/
private theorem derive_internal_or2 {G : PebDAG} (st : OR2DerState G)
    {u w v : Fin G.numVerts} (hp : G.parents v = some (u, w))
    {iu iw : Nat} {cu cw : Clause (2 * G.numVerts)}
    (hiu : st.cfg[iu]? = some cu) (hiw : st.cfg[iw]? = some cw)
    (hrepU : IsOR2TrueRep u cu) (hrepW : IsOR2TrueRep w cw) :
    ∃ st' : OR2DerState G, ∃ iv : Nat, ∃ cv : Clause (2 * G.numVerts),
      st'.steps.length ≤ st.steps.length + 10 ∧
      (∀ i < st.cfg.length, st'.cfg[i]? = st.cfg[i]?) ∧
      st'.cfg[iv]? = some cv ∧
      IsOR2TrueRep v cv := by
  have hac := G.acyclic v u w hp
  have huw : u ≠ w := G.distinct_parents v u w hp
  have huv : u ≠ v := fun h => by subst h; omega
  have hwv : w ≠ v := fun h => by subst h; omega
  have hiu_lt : iu < st.cfg.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hiu; cases hiu
  have hiw_lt : iw < st.cfg.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hiw; cases hiw
  -- Helper: eliminate `w` from `pebOR2PropClause G u w v a false` and `... a true` in 4 steps
  have elimW : ∀ (s0 : OR2DerState G) (a : Bool),
      s0.cfg[iw]? = some cw →
      ∃ s1 : OR2DerState G, ∃ idx : Nat, ∃ c1 : Clause (2 * G.numVerts),
        s1.steps.length = s0.steps.length + 4 ∧
        (∀ i < s0.cfg.length, s1.cfg[i]? = s0.cfg[i]?) ∧
        s1.cfg[idx]? = some c1 ∧
        ⟨copyVar u a, false⟩ ∈ c1 ∧
        (∀ l ∈ c1, l = ⟨copyVar u a, false⟩ ∨ l = ⟨xorVarX v, true⟩ ∨ l = ⟨xorVarY v, true⟩) ∧
        ⟨xorVarX v, true⟩ ∈ c1 ∧ ⟨xorVarY v, true⟩ ∈ c1 := by
    intro s0 a h0w
    have h0w_lt : iw < s0.cfg.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at h0w; cases h0w
    -- Step 1: download `pebOR2PropClause G u w v a false`
    let s1 := s0.pushDownload (pebOR2PropClause G u w v a false) (mem_pebOR2CNF_prop hp a false)
    let i1 := s0.cfg.length
    have h1_w : s1.cfg[iw]? = some cw := by
      simp [s1, OR2DerState.pushDownload, List.getElem?_append_left h0w_lt, h0w]
    have h1_i1 : s1.cfg[i1]? = some (pebOR2PropClause G u w v a false) := by
      simp [s1, i1, OR2DerState.pushDownload]
    -- Step 2: resolve `cw` and `prop(a, false)` on `xorVarX w`
    let r1 := exactResolvent cw (pebOR2PropClause G u w v a false) (xorVarX w)
    have hr1_mem : ∀ l ∈ r1, l = ⟨xorVarY w, true⟩ ∨ l = ⟨copyVar u a, false⟩ ∨
        l = ⟨xorVarX v, true⟩ ∨ l = ⟨xorVarY v, true⟩ := by
      intro l hl
      rw [exactResolvent_mem_iff] at hl
      rcases hl with ⟨hlw, hne⟩ | ⟨hlp, hne⟩
      · rcases hrepW.2.2 l hlw with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
      · simp only [pebOR2PropClause, copyVar_false, List.mem_cons, List.not_mem_nil,
          or_false] at hlp
        rcases hlp with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hr1_w : clauseWidth r1 ≤ 4 := by
      let S : Finset (Lit (2 * G.numVerts)) :=
        {⟨xorVarY w, true⟩, ⟨copyVar u a, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩}
      have hsub : ∀ l ∈ r1, l ∈ S := by
        intro l hl
        rcases hr1_mem l hl with rfl | rfl | rfl | rfl <;> simp [S]
      have hcard : S.card ≤ 4 := finset_card_le_4 _ _ _ _
      exact le_trans (clauseWidth_le_of_subset_finset hsub) hcard
    let s2 := s1.pushResolve (xorVarX w) iw i1 h1_w h1_i1 hrepW.1 (by simp [pebOR2PropClause]) hr1_w
    let i2 := s1.cfg.length
    have h2_i2 : s2.cfg[i2]? = some r1 := by
      simp [s2, i2, OR2DerState.pushResolve, r1]
    -- Step 3: download `pebOR2PropClause G u w v a true`
    let s3 := s2.pushDownload (pebOR2PropClause G u w v a true) (mem_pebOR2CNF_prop hp a true)
    let i3 := s2.cfg.length
    have h3_i2 : s3.cfg[i2]? = some r1 := by
      have hi2_lt : i2 < s2.cfg.length := by simp [s2, i2, OR2DerState.pushResolve]
      simp [s3, OR2DerState.pushDownload, List.getElem?_append_left hi2_lt, h2_i2]
    have h3_i3 : s3.cfg[i3]? = some (pebOR2PropClause G u w v a true) := by
      simp [s3, i3, OR2DerState.pushDownload]
    -- Step 4: resolve `r1` and `prop(a, true)` on `xorVarY w`
    have hyw_r1 : ⟨xorVarY w, true⟩ ∈ r1 := by
      rw [exactResolvent_mem_iff]
      exact Or.inl ⟨hrepW.2.1, lit_ne_of_var_ne (xorVarY_ne_xorVarX w w) true true⟩
    let r2 := exactResolvent r1 (pebOR2PropClause G u w v a true) (xorVarY w)
    have hr2_mem : ∀ l ∈ r2,
        l = ⟨copyVar u a, false⟩ ∨ l = ⟨xorVarX v, true⟩ ∨ l = ⟨xorVarY v, true⟩ := by
      intro l hl
      rw [exactResolvent_mem_iff] at hl
      rcases hl with ⟨hl1, hne⟩ | ⟨hlp, hne⟩
      · rcases hr1_mem l hl1 with rfl | hrest
        · exact absurd rfl hne
        · exact hrest
      · simp only [pebOR2PropClause, copyVar_true, List.mem_cons, List.not_mem_nil,
          or_false] at hlp
        rcases hlp with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have hr2_w : clauseWidth r2 ≤ 4 := by
      let S : Finset (Lit (2 * G.numVerts)) :=
        {⟨copyVar u a, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩}
      have hsub : ∀ l ∈ r2, l ∈ S := by
        intro l hl
        rcases hr2_mem l hl with rfl | rfl | rfl <;> simp [S]
      have hcard : S.card ≤ 3 := finset_card_le_3 _ _ _
      exact le_trans (clauseWidth_le_of_subset_finset hsub) (by omega)
    let s4 := s3.pushResolve (xorVarY w) i2 i3 h3_i2 h3_i3 hyw_r1 (by simp [pebOR2PropClause]) hr2_w
    refine ⟨s4, s3.cfg.length, r2, ?_, ?_, ?_, ?_, hr2_mem, ?_, ?_⟩
    · simp [s4, s3, s2, s1, OR2DerState.pushDownload, OR2DerState.pushResolve]
    · intro i hi
      have hlt1 : i < s1.cfg.length := by simp [s1, OR2DerState.pushDownload]; omega
      have hlt2 : i < s2.cfg.length := by simp [s2, OR2DerState.pushResolve]; omega
      have hlt3 : i < s3.cfg.length := by simp [s3, OR2DerState.pushDownload]; omega
      simp [s4, s3, s2, s1, OR2DerState.pushDownload, OR2DerState.pushResolve,
        List.getElem?_append_left hi, List.getElem?_append_left hlt1,
        List.getElem?_append_left hlt2, List.getElem?_append_left hlt3]
    · simp [s4, OR2DerState.pushResolve, r2]
    · rw [exactResolvent_mem_iff]
      exact Or.inr ⟨by simp [pebOR2PropClause],
        lit_ne_of_var_ne (copyVar_ne_of_vert_ne huw a true) false false⟩
    · rw [exactResolvent_mem_iff]
      exact Or.inr ⟨by simp [pebOR2PropClause],
        lit_ne_of_var_ne (xorVarX_ne_xorVarY v w) true false⟩
    · rw [exactResolvent_mem_iff]
      exact Or.inr ⟨by simp [pebOR2PropClause],
        lit_ne_of_var_ne (fun h => hwv (xorVarY_inj h).symm) true false⟩
  -- Run `elimW` for `a = false` and `a = true`, then resolve against `cu` on `xorVarX u` & `xorVarY u`
  obtain ⟨sA, iA, cA, hsA_len, hsA_pres, hsA_idx, hcA_u, hcA_sub, hcA_vx, hcA_vy⟩ :=
    elimW st false hiw
  have hsA_w : sA.cfg[iw]? = some cw := (hsA_pres iw hiw_lt).trans hiw
  have hsA_u : sA.cfg[iu]? = some cu := (hsA_pres iu hiu_lt).trans hiu
  obtain ⟨sB, iB, cB, hsB_len, hsB_pres, hsB_idx, hcB_u, hcB_sub, hcB_vx, hcB_vy⟩ :=
    elimW sA true hsA_w
  have hiA_lt : iA < sA.cfg.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hsA_idx; cases hsA_idx
  have hiu_sA_lt : iu < sA.cfg.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hsA_u; cases hsA_u
  have hsB_iA : sB.cfg[iA]? = some cA := (hsB_pres iA hiA_lt).trans hsA_idx
  have hsB_u : sB.cfg[iu]? = some cu := (hsB_pres iu hiu_sA_lt).trans hsA_u
  -- Resolve `cu` and `cA` on `xorVarX u`
  let q1 := exactResolvent cu cA (xorVarX u)
  have hq1_mem : ∀ l ∈ q1,
      l = ⟨xorVarY u, true⟩ ∨ l = ⟨xorVarX v, true⟩ ∨ l = ⟨xorVarY v, true⟩ := by
    intro l hl
    rw [exactResolvent_mem_iff] at hl
    rcases hl with ⟨hlu, hne⟩ | ⟨hlA, hne⟩
    · rcases hrepU.2.2 l hlu with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
    · rcases hcA_sub l hlA with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hq1_w : clauseWidth q1 ≤ 4 := by
    let S : Finset (Lit (2 * G.numVerts)) :=
      {⟨xorVarY u, true⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩}
    have hsub : ∀ l ∈ q1, l ∈ S := by
      intro l hl; rcases hq1_mem l hl with rfl | rfl | rfl <;> simp [S]
    have hcard : S.card ≤ 3 := finset_card_le_3 _ _ _
    exact le_trans (clauseWidth_le_of_subset_finset hsub) (by omega)
  let sC := sB.pushResolve (xorVarX u) iu iA hsB_u hsB_iA hrepU.1 hcA_u hq1_w
  let iC := sB.cfg.length
  have hiB_lt : iB < sB.cfg.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hsB_idx; cases hsB_idx
  have hsC_iC : sC.cfg[iC]? = some q1 := by simp [sC, iC, OR2DerState.pushResolve, q1]
  have hsC_iB : sC.cfg[iB]? = some cB := by
    simp [sC, OR2DerState.pushResolve, List.getElem?_append_left hiB_lt, hsB_idx]
  -- Resolve `q1` and `cB` on `xorVarY u`
  have hyu_q1 : ⟨xorVarY u, true⟩ ∈ q1 := by
    rw [exactResolvent_mem_iff]
    exact Or.inl ⟨hrepU.2.1, lit_ne_of_var_ne (xorVarY_ne_xorVarX u u) true true⟩
  let q2 := exactResolvent q1 cB (xorVarY u)
  have hq2_mem : ∀ l ∈ q2, l = ⟨xorVarX v, true⟩ ∨ l = ⟨xorVarY v, true⟩ := by
    intro l hl
    rw [exactResolvent_mem_iff] at hl
    rcases hl with ⟨hl1, hne⟩ | ⟨hlB, hne⟩
    · rcases hq1_mem l hl1 with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hcB_sub l hlB with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hq2_w : clauseWidth q2 ≤ 4 := by
    let S : Finset (Lit (2 * G.numVerts)) := {⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩}
    have hsub : ∀ l ∈ q2, l ∈ S := by
      intro l hl; rcases hq2_mem l hl with rfl | rfl <;> simp [S]
    have hcard : S.card ≤ 2 := finset_card_le_2 _ _
    exact le_trans (clauseWidth_le_of_subset_finset hsub) (by omega)
  let sD := sC.pushResolve (xorVarY u) iC iB hsC_iC hsC_iB hyu_q1 hcB_u hq2_w
  refine ⟨sD, sC.cfg.length, q2, ?_, ?_, ?_, ?_⟩
  · simp [sD, sC, OR2DerState.pushResolve]; omega
  · intro i hi
    have hltA : i < sA.cfg.length := by
      have hEq := hsA_pres i hi
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hEq
      have hne : st.cfg[i]?.isSome := by simp [List.getElem?_eq_getElem hi]
      rw [← hEq] at hne; simp at hne
    have hltB : i < sB.cfg.length := by
      have hEq := hsB_pres i hltA
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hEq
      have hne : sA.cfg[i]?.isSome := by simp [List.getElem?_eq_getElem hltA]
      rw [← hEq] at hne; simp at hne
    have hltC : i < sC.cfg.length := by simp [sC, OR2DerState.pushResolve]; omega
    rw [show sD.cfg[i]? = sC.cfg[i]? from by
      simp [sD, OR2DerState.pushResolve, List.getElem?_append_left hltC]]
    rw [show sC.cfg[i]? = sB.cfg[i]? from by
      simp [sC, OR2DerState.pushResolve, List.getElem?_append_left hltB]]
    exact (hsB_pres i hltA).trans (hsA_pres i hi)
  · simp [sD, OR2DerState.pushResolve, q2]
  · refine ⟨?_, ?_, hq2_mem⟩
    · rw [exactResolvent_mem_iff]
      exact Or.inr ⟨hcB_vx, lit_ne_of_var_ne (xorVarX_ne_xorVarY v u) true false⟩
    · rw [exactResolvent_mem_iff]
      exact Or.inr ⟨hcB_vy, lit_ne_of_var_ne (fun h => huv (xorVarY_inj h).symm) true false⟩

/-- **Constant-Width (`≤ 4`), Linear-Length Resolution Refutation of `pebOR2CNF G`:**
every `OR₂`-substituted pebbling contradiction admits a weakening-free `ResConfigProof` of step
length at most `10 * G.numVerts + 4` and clause width at most `4`. -/
theorem pebOR2CNF_linear_length_const_width (G : PebDAG) :
    ∃ π : ResConfigProof (pebOR2CNF G),
      π.length ≤ 10 * G.numVerts + 4 ∧ π.maxWidth ≤ 4 := by
  have hbuild : ∀ k (hk : k ≤ G.numVerts),
      ∃ st : OR2DerState G,
        st.steps.length ≤ 10 * k ∧
        ∀ (v : Fin G.numVerts), v.val < k →
          ∃ (idx : Nat) (c : Clause (2 * G.numVerts)), st.cfg[idx]? = some c ∧ IsOR2TrueRep v c := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨OR2DerState.init G, by simp [OR2DerState.init], fun v hv => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨st, hlen, hprev⟩ := ih (by omega)
      let v : Fin G.numVerts := ⟨k, by omega⟩
      cases hpar : G.parents v with
      | none =>
        let st' := st.pushDownload (pebOR2TrueClause G v) (mem_pebOR2CNF_source hpar)
        refine ⟨st', ?_, fun w hw => ?_⟩
        · simp [st', OR2DerState.pushDownload]; omega
        · by_cases hwk : w.val < k
          · obtain ⟨idx, c, hidx, hrep⟩ := hprev w hwk
            have hidx_lt : idx < st.cfg.length := by
              by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hidx; cases hidx
            exact ⟨idx, c, by
              simp [st', OR2DerState.pushDownload, List.getElem?_append_left hidx_lt, hidx], hrep⟩
          · have hwv : w = v := Fin.ext (show w.val = k by omega)
            subst hwv
            refine ⟨st.cfg.length, pebOR2TrueClause G v,
              by simp [st', OR2DerState.pushDownload], ?_⟩
            refine ⟨by simp [pebOR2TrueClause], by simp [pebOR2TrueClause], fun l hl => ?_⟩
            simp only [pebOR2TrueClause, List.mem_cons, List.not_mem_nil, or_false] at hl
            exact hl
      | some uw =>
        rcases uw with ⟨u, w⟩
        have hac := G.acyclic v u w hpar
        obtain ⟨iu, cu, hiu, hrepU⟩ := hprev u (by simpa [v] using hac.1)
        obtain ⟨iw, cw, hiw, hrepW⟩ := hprev w (by simpa [v] using hac.2)
        obtain ⟨st', iv, cv, hlen', hpres, hiv, hrepV⟩ :=
          derive_internal_or2 st hpar hiu hiw hrepU hrepW
        refine ⟨st', by omega, fun x hx => ?_⟩
        by_cases hxk : x.val < k
        · obtain ⟨idx, c, hidx, hrep⟩ := hprev x hxk
          have hidx_lt : idx < st.cfg.length := by
            by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hidx; cases hidx
          exact ⟨idx, c, (hpres idx hidx_lt).trans hidx, hrep⟩
        · have hxv : x = v := Fin.ext (show x.val = k by omega)
          subst hxv
          exact ⟨iv, cv, hiv, hrepV⟩
  obtain ⟨st, hlen, hall⟩ := hbuild G.numVerts le_rfl
  obtain ⟨it, ct, hit, hrepT⟩ := hall G.sink G.sink.isLt
  have hit_lt : it < st.cfg.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hit; cases hit
  -- Download `[⟨xorVarX G.sink, false⟩]` and resolve with `ct` on `xorVarX G.sink`
  let s1 := st.pushDownload [⟨xorVarX G.sink, false⟩] (mem_pebOR2CNF_sinkX G)
  let i1 := st.cfg.length
  have h1_it : s1.cfg[it]? = some ct := by
    simp [s1, OR2DerState.pushDownload, List.getElem?_append_left hit_lt, hit]
  have h1_i1 : s1.cfg[i1]? = some [⟨xorVarX G.sink, false⟩] := by
    simp [s1, i1, OR2DerState.pushDownload]
  let r1 := exactResolvent ct [⟨xorVarX G.sink, false⟩] (xorVarX G.sink)
  have hr1_mem : ∀ l ∈ r1, l = ⟨xorVarY G.sink, true⟩ := by
    intro l hl
    rw [exactResolvent_mem_iff] at hl
    rcases hl with ⟨hlt, hne⟩ | ⟨hl1, hne⟩
    · rcases hrepT.2.2 l hlt with rfl | rfl
      · exact absurd rfl hne
      · rfl
    · simp only [List.mem_singleton] at hl1
      exact absurd hl1 hne
  have hr1_w : clauseWidth r1 ≤ 4 := by
    have hsub : ∀ l ∈ r1, l ∈ ({⟨xorVarY G.sink, true⟩} : Finset (Lit (2 * G.numVerts))) := by
      intro l hl; simp [hr1_mem l hl]
    have h := clauseWidth_le_of_subset_finset hsub
    simp at h; omega
  let s2 := s1.pushResolve (xorVarX G.sink) it i1 h1_it h1_i1 hrepT.1 (by simp) hr1_w
  let i2 := s1.cfg.length
  have h2_i2 : s2.cfg[i2]? = some r1 := by simp [s2, i2, OR2DerState.pushResolve, r1]
  -- Download `[⟨xorVarY G.sink, false⟩]` and resolve with `r1` on `xorVarY G.sink` to get `[]`
  let s3 := s2.pushDownload [⟨xorVarY G.sink, false⟩] (mem_pebOR2CNF_sinkY G)
  let i3 := s2.cfg.length
  have hi2_lt : i2 < s2.cfg.length := by simp [s2, i2, OR2DerState.pushResolve]
  have h3_i2 : s3.cfg[i2]? = some r1 := by
    simp [s3, OR2DerState.pushDownload, List.getElem?_append_left hi2_lt, h2_i2]
  have h3_i3 : s3.cfg[i3]? = some [⟨xorVarY G.sink, false⟩] := by
    simp [s3, i3, OR2DerState.pushDownload]
  have hyt_r1 : ⟨xorVarY G.sink, true⟩ ∈ r1 := by
    rw [exactResolvent_mem_iff]
    exact Or.inl ⟨hrepT.2.1, lit_ne_of_var_ne (xorVarY_ne_xorVarX G.sink G.sink) true true⟩
  have hr2_nil : exactResolvent r1 [⟨xorVarY G.sink, false⟩] (xorVarY G.sink) = [] := by
    cases h : exactResolvent r1 [⟨xorVarY G.sink, false⟩] (xorVarY G.sink) with
    | nil => rfl
    | cons l ls =>
      have hl : l ∈ exactResolvent r1 [⟨xorVarY G.sink, false⟩] (xorVarY G.sink) := by simp [h]
      rw [exactResolvent_mem_iff] at hl
      rcases hl with ⟨hl1, hne⟩ | ⟨hl2, hne⟩
      · exact absurd (hr1_mem l hl1) hne
      · simp only [List.mem_singleton] at hl2
        exact absurd hl2 hne
  have hr2_w : clauseWidth (exactResolvent r1 [⟨xorVarY G.sink, false⟩] (xorVarY G.sink)) ≤ 4 := by
    rw [hr2_nil]
    have h0 : clauseWidth ([] : Clause (2 * G.numVerts)) = 0 := by
      rw [← card_clauseSet_eq_clauseWidth]; simp [clauseSet]
    omega
  let s4 := s3.pushResolve (xorVarY G.sink) i2 i3 h3_i2 h3_i3 hyt_r1 (by simp) hr2_w
  let π : ResConfigProof (pebOR2CNF G) := {
    steps := s4.steps
    valid := s4.hvalid
    derives_nil := by
      rw [s4.hrun]
      simp [s4, OR2DerState.pushResolve, hr2_nil]
  }
  refine ⟨π, ?_, ?_⟩
  · change s4.steps.length ≤ 10 * G.numVerts + 4
    simp only [s4, s3, s2, s1, OR2DerState.pushDownload, OR2DerState.pushResolve,
      List.length_append, List.length_singleton]
    omega
  · apply resConfigTraceMaxWidth_le [] π.steps 4
    intro m hm
    have hcfg : ∀ (cs : List (Clause (2 * G.numVerts))) (acc : Nat),
        acc ≤ 4 → (∀ c ∈ cs, clauseWidth c ≤ 4) →
        cs.foldl (fun a c => max a (clauseWidth c)) acc ≤ 4 := by
      intro cs
      induction cs with
      | nil => intro acc ha _; exact ha
      | cons c cs ihc =>
        intro acc ha hall
        exact ihc (max acc (clauseWidth c)) (max_le ha (hall c (List.mem_cons_self ..)))
          (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact hcfg m 0 (Nat.zero_le 4) (s4.hwidth m hm)

/-- `DAGResProof` corollary: `pebOR2CNF G` has a DAG Resolution refutation of linear size
`≤ 10 * G.numVerts + 5` and constant width `≤ 4`. -/
theorem pebOR2CNF_dagRes_linear_const_width (G : PebDAG) :
    ∃ π : DAGResProof (pebOR2CNF G), π.size ≤ 10 * G.numVerts + 5 ∧ π.width ≤ 4 := by
  obtain ⟨p, hlen, hw⟩ := pebOR2CNF_linear_length_const_width G
  have hspec := resConfig_to_dagRes_spec p
  exact ⟨resConfig_to_dagRes p, by omega, le_trans hspec.2 hw⟩

/-- `ResSpaceProof` corollary: `pebOR2CNF G` has a blackboard `ResSpaceProof` of linear length
`≤ 10 * G.numVerts + 4` and constant width `≤ 4`. -/
theorem pebOR2CNF_resSpace_linear_const_width (G : PebDAG) :
    ∃ π : ResSpaceProof (pebOR2CNF G),
      π.steps.length ≤ 10 * G.numVerts + 4 ∧
      (∀ m ∈ resSpaceTrace [] π.steps, ∀ c ∈ m, clauseWidth c ≤ 4) := by
  obtain ⟨p, hlen, hw⟩ := pebOR2CNF_linear_length_const_width G
  have hspec := resConfigToResSpaceSteps_spec (pebOR2CNF G) [] p.steps p.valid
  refine ⟨p.toResSpace, ?_, fun m hm c hc => ?_⟩
  · change (resConfigToResSpaceSteps [] p.steps).length ≤ 10 * G.numVerts + 4
    have hlen' : p.steps.length ≤ 10 * G.numVerts + 4 := hlen
    omega
  · have hmem : m ∈ resConfigTrace [] p.steps := hspec.2.2.1 ▸ hm
    exact le_trans (clauseWidth_le_cfgMaxWidth hc) (le_trans (cfgMaxWidth_le_resConfig_maxWidth p hmem) hw)

/-! ## Section 3: Pebble-Subconfiguration Derivation Game & Black–White Pebbling Projection -/

/-- A pebble subconfiguration on `G`: either `some v` paired with white support `W` (representing
the Horn dependency `W → v`), or `none` paired with `W` (representing `W → ⊥`). -/
structure PebSubcfg (G : PebDAG) where
  head : Option (Fin G.numVerts)
  white : Finset (Fin G.numVerts)
deriving DecidableEq

/-- The parent vertex set of `v` in `G` (`∅` for sources, `{u, w}` for internal vertices). -/
def dagParentSet (G : PebDAG) (v : Fin G.numVerts) : Finset (Fin G.numVerts) :=
  match G.parents v with
  | none => ∅
  | some (u, w) => {u, w}

/-- `ParentsPebbled` holds iff `dagParentSet G v ⊆ cfg.pebbles`. -/
theorem parentsPebbled_iff_subset {G : PebDAG} (cfg : BWPebConfig G) (v : Fin G.numVerts) :
    cfg.ParentsPebbled v ↔ dagParentSet G v ⊆ cfg.pebbles := by
  unfold BWPebConfig.ParentsPebbled dagParentSet
  cases hpar : G.parents v with
  | none => simp
  | some uw =>
    rcases uw with ⟨u, w⟩
    constructor
    · intro h x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu | hxw
      · subst hxu; exact (h x w rfl).1
      · subst hxw; exact (h u x rfl).2
    · intro h u' w' heq
      injection heq with hpair
      have hu : u = u' := congrArg Prod.fst hpair
      have hw : w = w' := congrArg Prod.snd hpair
      subst hu; subst hw
      exact ⟨h (Finset.mem_insert_self u {w}),
        h (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))⟩

/-- One atomic event in a pebble-subconfiguration derivation on `G`, indexed by unique integer
node IDs (`Nat`):
- `introVert id v`: introduces `v⟨dagParentSet G v⟩` at ID `id`;
- `introSink id`: introduces `⊥⟨{G.sink}⟩` at ID `id`;
- `merge id outerId innerId u`: merges live `outerId = h⟨W₁⟩` (`u ∈ W₁`) with live
  `innerId = u⟨W₂⟩` to create `id = h⟨(W₁ \ {u}) ∪ W₂⟩`;
- `erase id`: drops ID `id` from the live set. -/
inductive SubcfgEvent (G : PebDAG) where
  | introVert (id : Nat) (v : Fin G.numVerts)
  | introSink (id : Nat)
  | merge (id outerId innerId : Nat) (u : Fin G.numVerts)
  | erase (id : Nat)

/-- The node ID created or erased by a `SubcfgEvent`. -/
def SubcfgEvent.targetId {G : PebDAG} : SubcfgEvent G → Nat
  | .introVert id _ => id
  | .introSink id => id
  | .merge id _ _ _ => id
  | .erase id => id

/-- Semantic state of a live subconfiguration table (list of `(id, subcfg)` pairs). -/
abbrev SubcfgLive (G : PebDAG) := List (Nat × PebSubcfg G)

/-- Lookup a live subconfiguration by ID. -/
def liveLookup {G : PebDAG} (live : SubcfgLive G) (id : Nat) : Option (PebSubcfg G) :=
  (live.find? (fun p => p.1 == id)).map Prod.snd

/-- Remove all entries with ID `id` from a live table. -/
def liveErase {G : PebDAG} (live : SubcfgLive G) (id : Nat) : SubcfgLive G :=
  live.filter (fun p => p.1 != id)

/-- Black pebbles of a live subconfiguration table: all `v` appearing as `head = some v`. -/
def liveBlack {G : PebDAG} (live : SubcfgLive G) : Finset (Fin G.numVerts) :=
  live.foldr (fun p acc => match p.2.head with | some v => insert v acc | none => acc) ∅

/-- White pebbles of a live subconfiguration table: union of all `white` sets. -/
def liveWhite {G : PebDAG} (live : SubcfgLive G) : Finset (Fin G.numVerts) :=
  live.foldr (fun p acc => p.2.white ∪ acc) ∅

/-- Total distinct pebbles (`liveBlack ∪ liveWhite`) of a live subconfiguration table. -/
def livePebbles {G : PebDAG} (live : SubcfgLive G) : Finset (Fin G.numVerts) :=
  liveBlack live ∪ liveWhite live

/-- Membership characterization for `liveBlack live`: `v` is black iff some live entry has
`head = some v`. -/
theorem mem_liveBlack_iff {G : PebDAG} (live : SubcfgLive G) (v : Fin G.numVerts) :
    v ∈ liveBlack live ↔ ∃ p ∈ live, p.2.head = some v := by
  induction live with
  | nil => simp [liveBlack]
  | cons x xs ih =>
    have hstep : liveBlack (x :: xs) =
        match x.2.head with | some u => insert u (liveBlack xs) | none => liveBlack xs := rfl
    rw [hstep]
    cases hx : x.2.head with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨p, hp, hph⟩; exact ⟨p, List.mem_cons_of_mem _ hp, hph⟩
      · rintro ⟨p, hp, hph⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · simp [hx] at hph
        · exact ⟨p, hp', hph⟩
    | some u =>
      simp only [Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨p, hp, hph⟩)
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · exact ⟨p, List.mem_cons_of_mem _ hp, hph⟩
      · rintro ⟨p, hp, hph⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · left; rw [hx] at hph; exact Option.some.inj hph.symm
        · exact Or.inr ⟨p, hp', hph⟩

/-- Membership characterization for `liveWhite live`: `w` is white iff `w ∈ p.2.white` for some
live entry `p`. -/
theorem mem_liveWhite_iff {G : PebDAG} (live : SubcfgLive G) (w : Fin G.numVerts) :
    w ∈ liveWhite live ↔ ∃ p ∈ live, w ∈ p.2.white := by
  induction live with
  | nil => simp [liveWhite]
  | cons x xs ih =>
    have hstep : liveWhite (x :: xs) = x.2.white ∪ liveWhite xs := rfl
    rw [hstep, Finset.mem_union, ih]
    constructor
    · rintro (hx | ⟨p, hp, hpw⟩)
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · exact ⟨p, List.mem_cons_of_mem _ hp, hpw⟩
    · rintro ⟨p, hp, hpw⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inl hpw
      · exact Or.inr ⟨p, hp', hpw⟩

/-- Apply one `SubcfgEvent` to a live subconfiguration table. -/
def applySubcfgEvent {G : PebDAG} (live : SubcfgLive G) : SubcfgEvent G → SubcfgLive G
  | .introVert id v => (id, ⟨some v, dagParentSet G v⟩) :: live
  | .introSink id => (id, ⟨none, {G.sink}⟩) :: live
  | .merge id oid iid u =>
      match liveLookup live oid, liveLookup live iid with
      | some o, some i => (id, ⟨o.head, (o.white.erase u) ∪ i.white⟩) :: live
      | _, _ => live
  | .erase id => liveErase live id

/-- Validity predicate for one `SubcfgEvent` on the current live table (freshness of new IDs is
tracked via `used : Finset Nat`). -/
def subcfgEventValid {G : PebDAG} (live : SubcfgLive G) (used : Finset Nat) :
    SubcfgEvent G → Prop
  | .introVert id _ => id ∉ used
  | .introSink id => id ∉ used
  | .merge id oid iid u =>
      id ∉ used ∧
      ∃ o i : PebSubcfg G,
        liveLookup live oid = some o ∧
        liveLookup live iid = some i ∧
        i.head = some u ∧ u ∈ o.white
  | .erase _ => True

/-- Run a sequence of `SubcfgEvent`s from an initial live table. -/
def runSubcfgEvents {G : PebDAG} (live : SubcfgLive G) : List (SubcfgEvent G) → SubcfgLive G
  | [] => live
  | e :: es => runSubcfgEvents (applySubcfgEvent live e) es

/-- Validity of a sequence of `SubcfgEvent`s starting from `(live, used)`. -/
def subcfgEventsValid {G : PebDAG} (live : SubcfgLive G) (used : Finset Nat) :
    List (SubcfgEvent G) → Prop
  | [] => True
  | e :: es =>
      subcfgEventValid live used e ∧
      subcfgEventsValid (applySubcfgEvent live e)
        (match e with | .erase _ => used | _ => insert e.targetId used) es

/-- Peak pebble count (`(livePebbles live).card`) along a sequence of `SubcfgEvent`s. -/
def subcfgEventsPeak {G : PebDAG} (live : SubcfgLive G) : List (SubcfgEvent G) → Nat
  | [] => (livePebbles live).card
  | e :: es => max (livePebbles live).card (subcfgEventsPeak (applySubcfgEvent live e) es)

/-- A complete pebble-subconfiguration refutation of `G`: a valid sequence of `SubcfgEvent`s
starting from `[]` that reaches a live entry `(finalId, ⟨none, ∅⟩)` (`⊥⟨∅⟩`). -/
structure SubcfgDeriv (G : PebDAG) where
  events : List (SubcfgEvent G)
  finalId : Nat
  hvalid : subcfgEventsValid [] ∅ events
  hfinal : liveLookup (runSubcfgEvents [] events) finalId = some ⟨none, ∅⟩

/-- Peak pebble count of a `SubcfgDeriv G`. -/
def SubcfgDeriv.peak {G : PebDAG} (D : SubcfgDeriv G) : Nat :=
  subcfgEventsPeak [] D.events

/-! ### Subconfiguration-to-Black–White-Pebbling Simulation

To project any `SubcfgDeriv G` to a valid `BWPebTrace G` of peak `≤ D.peak`, we:
1. Compute the backward-closed ancestor ID set `anc : Finset Nat` of `D.finalId` in the merge DAG.
2. Prune `D.events` to `events' := D.events.filter (fun e => e.targetId ∈ anc)`.
   - Every surviving `merge` has both parents in `anc`, so `events'` remains valid and derives
     `(D.finalId, ⟨none, ∅⟩)` at every step with a sub-table `live' ⊆ live`, hence
     `subcfgEventsPeak [] events' ≤ D.peak`.
   - Every surviving node ID `id ∈ anc` contributes to `D.finalId = ⟨none, ∅⟩`, so every white
     pebble `w` introduced in a surviving `introVert`/`introSink` MUST later be matched by a
     surviving `introVert _ w` (before `D.finalId` is reached, since `D.finalId.white = ∅`!).
3. Simulate `events'` forward with a `BWPebConfig G` maintaining the invariant:
   - `B = liveBlack live'` (exact equality!),
   - `W ⊆ liveWhite live'` (hence `B ∪ W ⊆ livePebbles live'`, so `|B ∪ W| ≤ D.peak`!),
   - Every vertex `w ∈ W` is guaranteed to be eliminated by a future `introVert _ w` (in fact,
     more simply: we only ever place a white pebble on `w` when `w` enters `liveWhite`, and we
     `removeWhite w` on `introVert _ w`, which ALREADY has `dagParentSet G w ⊆ B ∪ W`!).
   - **Key subtlety check:** what if `w` enters `W` at `introVert _ v` (with parent `w`), then is
     merged away by an *earlier* `introVert _ w` that was ALREADY live? Wait: if `introVert _ w`
     was ALREADY live when `introVert _ v` ran, then **`w ∈ liveBlack live' = B`**, so we
     NEVER place a white pebble on `w` at `introVert _ v` (since `w ∈ B` already satisfies
     `w ∈ B ∪ W`!!)!
   - What if `introVert _ w` ran earlier, was *erased* before `introVert _ v`, and now
     `introVert _ v` places `w ∈ W`? Because `v`'s node is in `anc` (it reaches `⟨none, ∅⟩`),
     `w` MUST be eliminated from `v`'s white set by a merge with some `innerId` having head `w`
     that is LIVE AFTER `introVert _ v` — wait: that `innerId` could have been created BEFORE
     `introVert _ v`? NO! If `innerId` (with head `w`) was created before `introVert _ v` AND is
     still live after `introVert _ v`, then `innerId` WAS LIVE AT `introVert _ v`, so `w ∈ B`
     at `introVert _ v`!! Therefore `w` was NEVER placed white at `introVert _ v`!!
   - **Therefore EVERY vertex `w ∈ W` has a FUTURE `introVert _ w` in the remaining pruned
     events!** And at that future `introVert _ w`, `dagParentSet G w` is pebbled first, so
     `removeWhite w` is 100% legal and removes `w` from `W`! At the end (after reaching
     `⟨none, ∅⟩` and removing all black pebbles), `W = ∅` and `B = ∅`!
-/

/-- A valid step list of `BWPebConfig G` from `c0` to `c1` with peak bounded by `M`. -/
private structure BWPebSegment (G : PebDAG) (c0 c1 : BWPebConfig G) (M : Nat) where
  cfgs : List (BWPebConfig G)
  hnonempty : 0 < cfgs.length
  hfirst : cfgs[0]'hnonempty = c0
  hlast : cfgs[cfgs.length - 1]'(Nat.sub_lt hnonempty Nat.zero_lt_one) = c1
  hvalid : BWPebValidSeq G cfgs
  hpeak : ∀ c ∈ cfgs, c.card ≤ M

private def BWPebSegment.refl {G : PebDAG} (c : BWPebConfig G) {M : Nat} (hc : c.card ≤ M) :
    BWPebSegment G c c M where
  cfgs := [c]
  hnonempty := Nat.zero_lt_one
  hfirst := rfl
  hlast := rfl
  hvalid := fun i hi => by simp at hi
  hpeak := fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hc

private def BWPebSegment.single {G : PebDAG} {c0 c1 : BWPebConfig G} (hstep : BWPebStep G c0 c1)
    {M : Nat} (h0 : c0.card ≤ M) (h1 : c1.card ≤ M) : BWPebSegment G c0 c1 M where
  cfgs := [c0, c1]
  hnonempty := by simp
  hfirst := rfl
  hlast := rfl
  hvalid := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hstep
  hpeak := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption

private def BWPebSegment.trans {G : PebDAG} {c0 c1 c2 : BWPebConfig G} {M : Nat}
    (s1 : BWPebSegment G c0 c1 M) (s2 : BWPebSegment G c1 c2 M) : BWPebSegment G c0 c2 M :=
  let tail2 := s2.cfgs.tail
  have hlen_tail : s2.cfgs.length = tail2.length + 1 := by
    cases h : s2.cfgs with
    | nil => have := s2.hnonempty; simp [h] at this
    | cons x xs => simp [tail2, h]
  have hcons : s2.cfgs = c1 :: tail2 := by
    cases h : s2.cfgs with
    | nil => have := s2.hnonempty; simp [h] at this
    | cons x xs =>
      have hx : x = c1 := by have := s2.hfirst; simp [h] at this; exact this
      subst hx; simp [tail2, h]
  { cfgs := s1.cfgs ++ tail2
    hnonempty := by rw [List.length_append]; have := s1.hnonempty; omega
    hfirst := by rw [List.getElem_append_left s1.hnonempty]; exact s1.hfirst
    hlast := by
      by_cases hte : tail2.length = 0
      · have hnil : tail2 = [] := List.eq_nil_of_length_eq_zero hte
        have h2eq : s2.cfgs = [c1] := by rw [hcons, hnil]
        have hc12 : c1 = c2 := by have := s2.hlast; simp [h2eq] at this; exact this
        have hlen1 := s1.hnonempty
        have hl : (s1.cfgs ++ tail2).length - 1 = s1.cfgs.length - 1 := by
          rw [List.length_append, hte, Nat.add_zero]
        have hlt1 : (s1.cfgs ++ tail2).length - 1 < s1.cfgs.length := by omega
        rw [List.getElem_append_left hlt1]
        exact (by convert s1.hlast using 2 : s1.cfgs[(s1.cfgs ++ tail2).length - 1]'hlt1 = c1).trans hc12
      · have hpos : 0 < tail2.length := Nat.pos_of_ne_zero hte
        have hlen1 := s1.hnonempty
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        have hlast2 := s2.hlast
        have hidx : (s1.cfgs ++ tail2).length - 1 - s1.cfgs.length = tail2.length - 1 := by
          rw [List.length_append]; omega
        have hget : s2.cfgs[s2.cfgs.length - 1]'(Nat.sub_lt s2.hnonempty Nat.zero_lt_one) =
            tail2[tail2.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
          have hs2 : s2.cfgs.length - 1 = (tail2.length - 1) + 1 := by omega
          have hopt : s2.cfgs[s2.cfgs.length - 1]? =
              some (tail2[tail2.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) := by
            rw [hs2, hcons]
            simp [List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.zero_lt_one)]
          rw [List.getElem?_eq_getElem (Nat.sub_lt s2.hnonempty Nat.zero_lt_one)] at hopt
          exact Option.some.inj hopt
        have h1 : tail2[(s1.cfgs ++ tail2).length - 1 - s1.cfgs.length]'(by
            rw [List.length_append]; omega) =
            tail2[tail2.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
          congr 1
        rw [h1, ← hget]
        exact hlast2
    hvalid := by
      intro i hi
      rw [List.length_append] at hi
      by_cases hi1 : i + 1 < s1.cfgs.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hi1), List.getElem_append_left hi1]
        exact s1.hvalid i hi1
      · by_cases hieq : i + 1 = s1.cfgs.length
        · have hi_eq : i = s1.cfgs.length - 1 := by omega
          rw [List.getElem_append_left (by omega)]
          rw [List.getElem_append_right (by omega)]
          have hstep0 := s2.hvalid 0 (by rw [hlen_tail]; omega)
          have hleft : s1.cfgs[i]'(by omega) = c1 := by
            have := s1.hlast; convert this using 2
          rw [hleft]
          have h0 : s2.cfgs[0]'(by omega) = c1 := s2.hfirst
          have h1 : s2.cfgs[1]'(by rw [hlen_tail]; omega) =
              tail2[0]'(by omega) := by
            simp [hcons]
          have hidx0 : i + 1 - s1.cfgs.length = 0 := by omega
          simpa [h0, h1, hidx0] using hstep0
        · have hge : s1.cfgs.length ≤ i := by omega
          rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
          have hstepj := s2.hvalid (i - s1.cfgs.length + 1) (by rw [hlen_tail]; omega)
          have hl : s2.cfgs[i - s1.cfgs.length + 1]'(by rw [hlen_tail]; omega) =
              tail2[i - s1.cfgs.length]'(by omega) := by simp [hcons]
          have hr : s2.cfgs[i - s1.cfgs.length + 2]'(by rw [hlen_tail]; omega) =
              tail2[i + 1 - s1.cfgs.length]'(by omega) := by
            have heq : i + 1 - s1.cfgs.length = i - s1.cfgs.length + 1 := by omega
            simp [hcons, heq]
          simpa [hl, hr] using hstepj
    hpeak := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact s1.hpeak c h1
      · exact s2.hpeak c (by rw [hcons]; exact List.mem_cons_of_mem _ h2) }

private theorem BWPebSegment.first_mem {G : PebDAG} {c0 c1 : BWPebConfig G} {M : Nat}
    (s : BWPebSegment G c0 c1 M) : c0 ∈ s.cfgs :=
  List.mem_iff_getElem.mpr ⟨0, s.hnonempty, s.hfirst⟩

private theorem BWPebSegment.last_mem {G : PebDAG} {c0 c1 : BWPebConfig G} {M : Nat}
    (s : BWPebSegment G c0 c1 M) : c1 ∈ s.cfgs :=
  List.mem_iff_getElem.mpr ⟨s.cfgs.length - 1, Nat.sub_lt s.hnonempty Nat.zero_lt_one, s.hlast⟩

private theorem BWPebSegment.mem_trans_left {G : PebDAG} {c0 c1 c2 : BWPebConfig G} {M : Nat}
    (s1 : BWPebSegment G c0 c1 M) (s2 : BWPebSegment G c1 c2 M) {c : BWPebConfig G}
    (hc : c ∈ s1.cfgs) : c ∈ (s1.trans s2).cfgs :=
  List.mem_append_left _ hc

private theorem BWPebSegment.mem_trans_right {G : PebDAG} {c0 c1 c2 : BWPebConfig G} {M : Nat}
    (s1 : BWPebSegment G c0 c1 M) (s2 : BWPebSegment G c1 c2 M) {c : BWPebConfig G}
    (hc : c ∈ s2.cfgs) : c ∈ (s1.trans s2).cfgs := by
  have hcons : s2.cfgs = c1 :: s2.cfgs.tail := by
    cases h : s2.cfgs with
    | nil => have := s2.hnonempty; simp [h] at this
    | cons x xs =>
      have hx : x = c1 := by have := s2.hfirst; simp [h] at this; exact this
      subst hx; simp
  rw [hcons] at hc
  rcases List.mem_cons.mp hc with rfl | htail
  · exact List.mem_append_left _ s1.last_mem
  · exact List.mem_append_right _ htail

/-- Place white pebbles on a list of vertices `vs` (skipping any already in `c.pebbles`), keeping
all intermediate configurations inside `c.pebbles ∪ vs.toFinset` and preserving `Disjoint black white`. -/
private def placeWhiteList {G : PebDAG} (c : BWPebConfig G) (vs : List (Fin G.numVerts))
    {M : Nat} (hM : (c.pebbles ∪ vs.toFinset).card ≤ M) :
    Σ c' : BWPebConfig G,
      BWPebSegment G c c' M ×'
        (c'.black = c.black ∧
         c.white ⊆ c'.white ∧
         c'.white ⊆ c.white ∪ (vs.toFinset \ c.black) ∧
         ∀ v ∈ vs, v ∈ c'.pebbles) := by
  induction vs generalizing c with
  | nil =>
    exact ⟨c, BWPebSegment.refl c (by simpa [BWPebConfig.card] using hM), rfl,
      Finset.Subset.rfl, by simp, fun _ h => by cases h⟩
  | cons v vs ih =>
    by_cases hv : v ∈ c.pebbles
    · have hM' : (c.pebbles ∪ vs.toFinset).card ≤ M := by
        refine le_trans (Finset.card_le_card ?_) hM
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (by simp [h2])
      obtain ⟨c', seg, hb, hws, hw, hmem⟩ := ih c hM'
      refine ⟨c', seg, hb, hws, ?_, fun x hx => ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp (hw hx) with hx0 | hxs
        · exact Finset.mem_union_left _ hx0
        · rcases Finset.mem_sdiff.mp hxs with ⟨hxv, hxb⟩
          exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨by simp [hxv], hxb⟩)
      · rcases List.mem_cons.mp hx with rfl | hxs
        · rcases Finset.mem_union.mp hv with hvB | hvW
          · exact Finset.mem_union_left _ (hb ▸ hvB)
          · exact Finset.mem_union_right _ (hws hvW)
        · exact hmem x hxs
    · have hvNotB : v ∉ c.black := fun hb => hv (Finset.mem_union_left _ hb)
      let c1 : BWPebConfig G := { black := c.black, white := insert v c.white }
      have hpeb1 : c1.pebbles = insert v c.pebbles := by
        ext x; simp [c1, BWPebConfig.pebbles, Finset.mem_union, Finset.mem_insert]
      have hsub1 : c1.pebbles ∪ vs.toFinset = c.pebbles ∪ (v :: vs).toFinset := by
        ext x; simp [hpeb1, Finset.mem_union, Finset.mem_insert]
      have hc0_le : c.card ≤ M :=
        le_trans (Finset.card_le_card Finset.subset_union_left) hM
      have hc1_le : c1.card ≤ M := by
        have : c1.pebbles ⊆ c.pebbles ∪ (v :: vs).toFinset := by
          rw [← hsub1]; exact Finset.subset_union_left
        exact le_trans (Finset.card_le_card this) hM
      have seg1 : BWPebSegment G c c1 M :=
        BWPebSegment.single (BWPebStep.placeWhite v) hc0_le hc1_le
      obtain ⟨c', seg2, hb, hws, hw, hmem⟩ := ih c1 (by rw [hsub1]; exact hM)
      refine ⟨c', seg1.trans seg2, hb, (Finset.subset_insert v c.white).trans hws, ?_, fun x hx => ?_⟩
      · intro x hx
        have h1 := hw hx
        simp only [c1, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
          List.toFinset_cons] at h1 ⊢
        rcases h1 with (rfl | hx0) | ⟨hxv, hxb⟩
        · exact Or.inr ⟨Or.inl rfl, hvNotB⟩
        · exact Or.inl hx0
        · exact Or.inr ⟨Or.inr hxv, hxb⟩
      · rcases List.mem_cons.mp hx with rfl | hxs
        · exact Finset.mem_union_right _ (hws (Finset.mem_insert_self x c.white))
        · exact hmem x hxs

-- Remove all black pebbles from a configuration `c` one by one without exceeding `c.card`.
private noncomputable def removeAllBlack {G : PebDAG} (c : BWPebConfig G) {M : Nat} (hM : c.card ≤ M) :
    Σ c' : BWPebConfig G, BWPebSegment G c c' M ×' (c'.black = ∅ ∧ c'.white = c.white) := by
  have aux : ∀ (bs : List (Fin G.numVerts)) (c0 : BWPebConfig G),
      c0.card ≤ M → c0.black ⊆ bs.toFinset →
      Σ c' : BWPebConfig G, BWPebSegment G c0 c' M ×' (c'.black = ∅ ∧ c'.white = c0.white) := by
    intro bs
    induction bs with
    | nil =>
      intro c0 h0 hsub
      have hbe : c0.black = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      exact ⟨c0, BWPebSegment.refl c0 h0, hbe, rfl⟩
    | cons b bs ih =>
      intro c0 h0 hsub
      let c1 : BWPebConfig G := { black := c0.black.erase b, white := c0.white }
      have h1 : c1.card ≤ M := by
        have hsub1 : c1.pebbles ⊆ c0.pebbles :=
          Finset.union_subset_union_left (Finset.erase_subset b c0.black)
        exact le_trans (Finset.card_le_card hsub1) h0
      have hsub' : c1.black ⊆ bs.toFinset := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        have hmem := hsub hx'.2
        simp only [List.toFinset_cons, Finset.mem_insert] at hmem
        exact hmem.resolve_left hx'.1
      have seg1 : BWPebSegment G c0 c1 M := BWPebSegment.single (BWPebStep.removeBlack b) h0 h1
      obtain ⟨c', seg2, hb, hw⟩ := ih c1 h1 hsub'
      exact ⟨c', seg1.trans seg2, hb, hw⟩
  exact aux c.black.toList c hM (by intro x hx; simp [hx])

/-- Every vertex in `BWPebTrace.cfgs` has cardinality at most `tr.peak`. -/
private theorem foldl_max_le_of_all {G : PebDAG} (cfgs : List (BWPebConfig G)) (M : Nat)
    (hall : ∀ c ∈ cfgs, c.card ≤ M) :
    ∀ acc, acc ≤ M → cfgs.foldl (fun a c => max a c.card) acc ≤ M := by
  induction cfgs with
  | nil => intro acc hacc; exact hacc
  | cons x xs ih =>
    intro acc hacc
    exact ih (fun c hc => hall c (List.mem_cons_of_mem _ hc))
      (max acc x.card) (max_le hacc (hall x (List.mem_cons_self ..)))

private theorem liveLookup_cons {G : PebDAG} (id : Nat) (s : PebSubcfg G)
    (live : SubcfgLive G) (k : Nat) :
    liveLookup ((id, s) :: live) k = if id == k then some s else liveLookup live k := by
  simp only [liveLookup, List.find?_cons]
  cases h : (id == k) <;> simp

private theorem liveLookup_erase {G : PebDAG} (live : SubcfgLive G) (id k : Nat) :
    liveLookup (liveErase live id) k = if k == id then none else liveLookup live k := by
  induction live with
  | nil => simp [liveLookup, liveErase]
  | cons x xs ih =>
    simp only [liveErase, List.filter_cons]
    by_cases hxi : x.1 = id
    · subst hxi
      simp only [bne_self_eq_false, ↓reduceIte]
      by_cases hki : k = x.1
      · subst hki; simpa [liveErase, beq_self_eq_true] using ih
      · simp only [liveLookup, List.find?_cons]
        have hxk : (x.1 == k) = false := beq_false_of_ne (Ne.symm hki)
        have hkx : (k == x.1) = false := beq_false_of_ne hki
        simp only [hxk, hkx, ↓reduceIte] at ih ⊢
        exact ih
    · have hxb : (x.1 != id) = true := bne_iff_ne.mpr hxi
      simp only [hxb, ↓reduceIte, liveLookup, List.find?_cons]
      by_cases hxk : x.1 = k
      · subst hxk
        have hki : (x.1 == id) = false := beq_false_of_ne hxi
        simp [hki]
      · have hxkf : (x.1 == k) = false := beq_false_of_ne hxk
        simp only [hxkf, ↓reduceIte]
        exact ih

private theorem mem_of_liveLookup_eq_some {G : PebDAG} {live : SubcfgLive G} {id : Nat}
    {s : PebSubcfg G} (h : liveLookup live id = some s) : (id, s) ∈ live := by
  unfold liveLookup at h
  cases hf : live.find? (fun p => p.1 == id) with
  | none => simp [hf] at h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    rcases p with ⟨pid, ps⟩
    simp only at hpred h
    subst hpred; subst h
    exact hmem

private theorem liveLookup_mem_used {G : PebDAG} :
    ∀ (es : List (SubcfgEvent G)) (live : SubcfgLive G) (used : Finset Nat),
      (∀ p ∈ live, p.1 ∈ used) →
      ∀ p ∈ runSubcfgEvents live es,
        p.1 ∈ used ∨ ∃ e ∈ es, e.targetId = p.1 := by
  intro es
  induction es with
  | nil => intro live used hlive p hp; exact Or.inl (hlive p hp)
  | cons e es ih =>
    intro live used hlive p hp
    cases e with
    | introVert id v =>
      have h1 : ∀ q ∈ applySubcfgEvent live (.introVert id v), q.1 ∈ insert id used := by
        intro q hq
        simp only [applySubcfgEvent, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Finset.mem_insert_self id used
        · exact Finset.mem_insert_of_mem (hlive q hq)
      rcases ih _ (insert id used) h1 p hp with hmem | ⟨e', he', hid⟩
      · rcases Finset.mem_insert.mp hmem with rfl | hused
        · exact Or.inr ⟨.introVert p.1 v, List.mem_cons_self .., rfl⟩
        · exact Or.inl hused
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hid⟩
    | introSink id =>
      have h1 : ∀ q ∈ applySubcfgEvent live (.introSink id), q.1 ∈ insert id used := by
        intro q hq
        simp only [applySubcfgEvent, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Finset.mem_insert_self id used
        · exact Finset.mem_insert_of_mem (hlive q hq)
      rcases ih _ (insert id used) h1 p hp with hmem | ⟨e', he', hid⟩
      · rcases Finset.mem_insert.mp hmem with rfl | hused
        · exact Or.inr ⟨.introSink p.1, List.mem_cons_self .., rfl⟩
        · exact Or.inl hused
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hid⟩
    | merge id oid iid u =>
      have h1 : ∀ q ∈ applySubcfgEvent live (.merge id oid iid u), q.1 ∈ insert id used := by
        intro q hq
        dsimp only [applySubcfgEvent] at hq
        split at hq
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact Finset.mem_insert_self id used
          · exact Finset.mem_insert_of_mem (hlive q hq)
        · exact Finset.mem_insert_of_mem (hlive q hq)
      rcases ih _ (insert id used) h1 p hp with hmem | ⟨e', he', hid⟩
      · rcases Finset.mem_insert.mp hmem with rfl | hused
        · exact Or.inr ⟨.merge p.1 oid iid u, List.mem_cons_self .., rfl⟩
        · exact Or.inl hused
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hid⟩
    | erase id =>
      have h1 : ∀ q ∈ applySubcfgEvent live (.erase id), q.1 ∈ used := by
        intro q hq
        exact hlive q (List.mem_of_mem_filter hq)
      rcases ih _ used h1 p hp with hmem | ⟨e', he', hid⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hid⟩

/-- A live table `live'` is the `anc`-restriction of `live` if every entry of `live'` has ID in
`anc` and `liveLookup live' k = liveLookup live k` for all `k ∈ anc`, AND `live' ⊆ live`. -/
private def IsAncSubtable {G : PebDAG} (anc : Finset Nat) (live' live : SubcfgLive G) : Prop :=
  (∀ p ∈ live', p ∈ live ∧ p.1 ∈ anc) ∧
  (∀ k ∈ anc, liveLookup live' k = liveLookup live k)

private theorem isAncSubtable_pebbles_subset {G : PebDAG} {anc : Finset Nat}
    {live' live : SubcfgLive G} (h : IsAncSubtable anc live' live) :
    livePebbles live' ⊆ livePebbles live := by
  intro v hv
  rcases Finset.mem_union.mp hv with hvB | hvW
  · rw [mem_liveBlack_iff] at hvB
    rcases hvB with ⟨p, hp, hph⟩
    exact Finset.mem_union_left _ ((mem_liveBlack_iff live v).mpr ⟨p, (h.1 p hp).1, hph⟩)
  · rw [mem_liveWhite_iff] at hvW
    rcases hvW with ⟨p, hp, hpw⟩
    exact Finset.mem_union_right _ ((mem_liveWhite_iff live v).mpr ⟨p, (h.1 p hp).1, hpw⟩)

/-- Backward-closed ancestor reachability in the merge DAG of `es`: `IsMergeAnc es x y` means `x`
is an ancestor of `y` via zero or more `merge` events in `es`. -/
private inductive IsMergeAnc {G : PebDAG} (es : List (SubcfgEvent G)) : Nat → Nat → Prop where
  | refl (x : Nat) : IsMergeAnc es x x
  | step_left {id oid iid u y : Nat} {v : Fin G.numVerts}
      (he : .merge id oid iid v ∈ es) (h : IsMergeAnc es id y) :
      IsMergeAnc es oid y
  | step_right {id oid iid y : Nat} {v : Fin G.numVerts}
      (he : .merge id oid iid v ∈ es) (h : IsMergeAnc es id y) :
      IsMergeAnc es iid y

/-- Finite universe of IDs appearing in `es` together with `finalId`. -/
private def eventUnivIds {G : PebDAG} (es : List (SubcfgEvent G)) (finalId : Nat) : Finset Nat :=
  insert finalId (es.foldr (fun e acc =>
    match e with
    | .introVert id _ => insert id acc
    | .introSink id => insert id acc
    | .merge id oid iid _ => insert id (insert oid (insert iid acc))
    | .erase id => insert id acc) ∅)

-- Noncomputable finite ancestor set of `finalId` inside `eventUnivIds es finalId`.
private noncomputable def ancSet {G : PebDAG} (es : List (SubcfgEvent G)) (finalId : Nat) :
    Finset Nat := by
  classical
  exact (eventUnivIds es finalId).filter (fun x => IsMergeAnc es x finalId)

private theorem mem_ancSet_iff {G : PebDAG} (es : List (SubcfgEvent G)) (finalId x : Nat) :
    x ∈ ancSet es finalId ↔ x ∈ eventUnivIds es finalId ∧ IsMergeAnc es x finalId := by
  classical
  simp [ancSet]

private theorem mem_eventUnivIds_of_merge {G : PebDAG} {es : List (SubcfgEvent G)}
    {id oid iid : Nat} {u : Fin G.numVerts} (he : .merge id oid iid u ∈ es) (finalId : Nat) :
    oid ∈ eventUnivIds es finalId ∧ iid ∈ eventUnivIds es finalId := by
  have aux : ∀ (ls : List (SubcfgEvent G)), .merge id oid iid u ∈ ls →
      oid ∈ ls.foldr (fun e (acc : Finset Nat) =>
        match e with
        | .introVert id _ => insert id acc
        | .introSink id => insert id acc
        | .merge id oid iid _ => insert id (insert oid (insert iid acc))
        | .erase id => insert id acc) (∅ : Finset Nat) ∧
      iid ∈ ls.foldr (fun e (acc : Finset Nat) =>
        match e with
        | .introVert id _ => insert id acc
        | .introSink id => insert id acc
        | .merge id oid iid _ => insert id (insert oid (insert iid acc))
        | .erase id => insert id acc) (∅ : Finset Nat) := by
    intro ls hls
    induction ls with
    | nil => cases hls
    | cons e ls ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hls with rfl | hmem
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
      · obtain ⟨ho, hi⟩ := ih hmem
        cases e with
        | introVert _ _ => exact ⟨Finset.mem_insert_of_mem ho, Finset.mem_insert_of_mem hi⟩
        | introSink _ => exact ⟨Finset.mem_insert_of_mem ho, Finset.mem_insert_of_mem hi⟩
        | merge _ _ _ _ =>
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ho)),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))⟩
        | erase _ => exact ⟨Finset.mem_insert_of_mem ho, Finset.mem_insert_of_mem hi⟩
  obtain ⟨ho, hi⟩ := aux es he
  exact ⟨Finset.mem_insert_of_mem ho, Finset.mem_insert_of_mem hi⟩

private theorem mem_ancSet_self {G : PebDAG} (es : List (SubcfgEvent G)) (finalId : Nat) :
    finalId ∈ ancSet es finalId := by
  rw [mem_ancSet_iff]
  exact ⟨Finset.mem_insert_self _ _, IsMergeAnc.refl finalId⟩

/-- Predicate stating that `anc` is backward-closed under all `merge` events in `es`. -/
private def AncClosed {G : PebDAG} (anc : Finset Nat) (es : List (SubcfgEvent G)) : Prop :=
  ∀ e ∈ es, match e with
    | .merge id oid iid _ => id ∈ anc → oid ∈ anc ∧ iid ∈ anc
    | _ => True

private theorem ancSet_closed {G : PebDAG} (es : List (SubcfgEvent G)) (finalId : Nat) :
    AncClosed (ancSet es finalId) es := by
  intro e he
  cases e with
  | introVert _ _ => trivial
  | introSink _ => trivial
  | erase _ => trivial
  | merge id oid iid u =>
    intro hid
    rw [mem_ancSet_iff] at hid
    obtain ⟨ho, hi⟩ := mem_eventUnivIds_of_merge he finalId
    rw [mem_ancSet_iff, mem_ancSet_iff]
    exact ⟨⟨ho, IsMergeAnc.step_left (u := 0) he hid.2⟩, ⟨hi, IsMergeAnc.step_right he hid.2⟩⟩

/-- Pruning `es` to events whose `targetId ∈ anc` (when `AncClosed anc es`) preserves validity,
maintains `IsAncSubtable anc live' live`, and never exceeds `subcfgEventsPeak`. -/
private theorem prune_subcfgEvents {G : PebDAG} (anc : Finset Nat) :
    ∀ (es : List (SubcfgEvent G)) (live' live : SubcfgLive G) (used : Finset Nat),
      AncClosed anc es →
      subcfgEventsValid live used es →
      IsAncSubtable anc live' live →
      let es' := es.filter (fun e => decide (e.targetId ∈ anc))
      subcfgEventsValid live' used es' ∧
      IsAncSubtable anc (runSubcfgEvents live' es') (runSubcfgEvents live es) ∧
      subcfgEventsPeak live' es' ≤ subcfgEventsPeak live es := by
  intro es
  induction es with
  | nil =>
    intro live' live used _ _ hsub
    refine ⟨trivial, hsub, Finset.card_le_card (isAncSubtable_pebbles_subset hsub)⟩
  | cons e es ih =>
    intro live' live used hcl hval hsub
    have hcl_es : AncClosed anc es := fun e' he' => hcl e' (List.mem_cons_of_mem _ he')
    rcases hval with ⟨hv_e, hv_es⟩
    have hcard_le : (livePebbles live').card ≤ (livePebbles live).card :=
      Finset.card_le_card (isAncSubtable_pebbles_subset hsub)
    by_cases hkeep : e.targetId ∈ anc
    · have hflt : (e :: es).filter (fun x => decide (x.targetId ∈ anc)) =
          e :: es.filter (fun x => decide (x.targetId ∈ anc)) := by
        simp [List.filter_cons, hkeep]
      rw [hflt]
      -- Show `subcfgEventValid live' used e` and `IsAncSubtable anc (apply live' e) (apply live e)`
      have hstep : subcfgEventValid live' used e ∧
          IsAncSubtable anc (applySubcfgEvent live' e) (applySubcfgEvent live e) := by
        cases e with
        | introVert id v =>
          refine ⟨hv_e, ?_, ?_⟩
          · intro p hp
            simp only [applySubcfgEvent, List.mem_cons] at hp ⊢
            rcases hp with rfl | hp'
            · exact ⟨Or.inl rfl, hkeep⟩
            · exact ⟨Or.inr (hsub.1 p hp').1, (hsub.1 p hp').2⟩
          · intro k hk
            simp only [applySubcfgEvent, liveLookup_cons]
            split_ifs
            · rfl
            · exact hsub.2 k hk
        | introSink id =>
          refine ⟨hv_e, ?_, ?_⟩
          · intro p hp
            simp only [applySubcfgEvent, List.mem_cons] at hp ⊢
            rcases hp with rfl | hp'
            · exact ⟨Or.inl rfl, hkeep⟩
            · exact ⟨Or.inr (hsub.1 p hp').1, (hsub.1 p hp').2⟩
          · intro k hk
            simp only [applySubcfgEvent, liveLookup_cons]
            split_ifs
            · rfl
            · exact hsub.2 k hk
        | merge id oid iid u =>
          have hpar := hcl (.merge id oid iid u) (List.mem_cons_self ..) hkeep
          obtain ⟨hf, o, i, ho, hi, hih, huo⟩ := hv_e
          have ho' : liveLookup live' oid = some o := (hsub.2 oid hpar.1).trans ho
          have hi' : liveLookup live' iid = some i := (hsub.2 iid hpar.2).trans hi
          refine ⟨⟨hf, o, i, ho', hi', hih, huo⟩, ?_, ?_⟩
          · intro p hp
            simp only [applySubcfgEvent, ho', hi', ho, hi, List.mem_cons] at hp ⊢
            rcases hp with rfl | hp'
            · exact ⟨Or.inl rfl, hkeep⟩
            · exact ⟨Or.inr (hsub.1 p hp').1, (hsub.1 p hp').2⟩
          · intro k hk
            simp only [applySubcfgEvent, ho', hi', ho, hi, liveLookup_cons]
            split_ifs
            · rfl
            · exact hsub.2 k hk
        | erase id =>
          refine ⟨trivial, ?_, ?_⟩
          · intro p hp
            simp only [applySubcfgEvent, liveErase, List.mem_filter] at hp ⊢
            exact ⟨⟨(hsub.1 p hp.1).1, hp.2⟩, (hsub.1 p hp.1).2⟩
          · intro k hk
            simp only [applySubcfgEvent, liveLookup_erase]
            split_ifs
            · rfl
            · exact hsub.2 k hk
      obtain ⟨hv', hs', hp'⟩ :=
        ih (applySubcfgEvent live' e) (applySubcfgEvent live e)
          (match e with | .erase _ => used | _ => insert e.targetId used)
          hcl_es hv_es hstep.2
      exact ⟨⟨hstep.1, hv'⟩, hs', max_le_max hcard_le hp'⟩
    · have hflt : (e :: es).filter (fun x => decide (x.targetId ∈ anc)) =
          es.filter (fun x => decide (x.targetId ∈ anc)) := by
        simp [List.filter_cons, hkeep]
      rw [hflt]
      -- `e.targetId ∉ anc`: skipping `e` preserves `IsAncSubtable anc live' (apply live e)`!
      have hsub_skip : IsAncSubtable anc live' (applySubcfgEvent live e) := by
        cases e with
        | introVert id v =>
          refine ⟨fun p hp => ⟨List.mem_cons_of_mem _ (hsub.1 p hp).1, (hsub.1 p hp).2⟩, ?_⟩
          intro k hk
          have hne : (id == k) = false := beq_false_of_ne (fun h => hkeep (h ▸ hk))
          simp [applySubcfgEvent, liveLookup_cons, hne, hsub.2 k hk]
        | introSink id =>
          refine ⟨fun p hp => ⟨List.mem_cons_of_mem _ (hsub.1 p hp).1, (hsub.1 p hp).2⟩, ?_⟩
          intro k hk
          have hne : (id == k) = false := beq_false_of_ne (fun h => hkeep (h ▸ hk))
          simp [applySubcfgEvent, liveLookup_cons, hne, hsub.2 k hk]
        | merge id oid iid u =>
          refine ⟨fun p hp => ?_, fun k hk => ?_⟩
          · dsimp only [applySubcfgEvent]
            split
            · exact ⟨List.mem_cons_of_mem _ (hsub.1 p hp).1, (hsub.1 p hp).2⟩
            · exact hsub.1 p hp
          · dsimp only [applySubcfgEvent]
            split
            · have hne : (id == k) = false := beq_false_of_ne (fun h => hkeep (h ▸ hk))
              simp [liveLookup_cons, hne, hsub.2 k hk]
            · exact hsub.2 k hk
        | erase id =>
          refine ⟨fun p hp => ?_, fun k hk => ?_⟩
          · simp only [applySubcfgEvent, liveErase, List.mem_filter, bne_iff_ne]
            exact ⟨⟨(hsub.1 p hp).1, fun h => hkeep (h ▸ (hsub.1 p hp).2)⟩, (hsub.1 p hp).2⟩
          · have hne : (k == id) = false := beq_false_of_ne (fun h => hkeep (h ▸ hk))
            simp [applySubcfgEvent, liveLookup_erase, hne, hsub.2 k hk]
      have hval_used_mono : ∀ (ls : List (SubcfgEvent G)) (l0 : SubcfgLive G)
          (u1 u2 : Finset Nat), u1 ⊆ u2 → subcfgEventsValid l0 u2 ls →
          subcfgEventsValid l0 u1 ls := by
        intro ls
        induction ls with
        | nil => intro _ _ _ _ _; trivial
        | cons x xs ihx =>
          intro l0 u1 u2 hu ⟨hx, hxs⟩
          refine ⟨?_, ihx _ _ _ ?_ hxs⟩
          · cases x with
            | introVert id _ => exact fun hm => hx (hu hm)
            | introSink id => exact fun hm => hx (hu hm)
            | merge id oid iid u => exact ⟨fun hm => hx.1 (hu hm), hx.2⟩
            | erase _ => trivial
          · cases x with
            | erase _ => exact hu
            | _ => exact Finset.insert_subset_insert _ hu
      let used' := match e with | .erase _ => used | _ => insert e.targetId used
      have hu_sub : used ⊆ used' := by
        cases e <;> simp [used', Finset.subset_insert]
      obtain ⟨hv', hs', hp'⟩ := ih live' (applySubcfgEvent live e) used' hcl_es hv_es hsub_skip
      exact ⟨hval_used_mono _ _ used used' hu_sub hv', hs', le_trans hp' (le_max_right _ _)⟩

/-- A `live` entry's ID never collides with a fresh ID not in `used`. -/
private def LiveIdsIn {G : PebDAG} (live : SubcfgLive G) (used : Finset Nat) : Prop :=
  ∀ p ∈ live, p.1 ∈ used

/-- If every merge in `pre` only references parents in `used`, and every merge in `suf` creates a
fresh ID `∉ used`, then any merge path in `pre ++ suf` starting from `x ∉ used` lies entirely in
`suf`. -/
private theorem isMergeAnc_tail_of_fresh {G : PebDAG}
    (pre suf : List (SubcfgEvent G)) (used : Finset Nat)
    (hpre_used : ∀ e ∈ pre, match e with
      | .merge _ oid iid _ => oid ∈ used ∧ iid ∈ used
      | _ => True)
    (hsuf_fresh : ∀ e ∈ suf, match e with
      | .merge id _ _ _ => id ∉ used
      | _ => True)
    {x y : Nat} (hanc : IsMergeAnc (pre ++ suf) x y) (hx : x ∉ used) :
    IsMergeAnc suf x y := by
  induction hanc with
  | refl z => exact IsMergeAnc.refl z
  | @step_left id oid iid u y v he hrest ih =>
    rcases List.mem_append.mp he with hpre | hsuf
    · exact absurd (hpre_used _ hpre).1 hx
    · exact IsMergeAnc.step_left (u := 0) hsuf (ih (hsuf_fresh _ hsuf))
  | @step_right id oid iid y v he hrest ih =>
    rcases List.mem_append.mp he with hpre | hsuf
    · exact absurd (hpre_used _ hpre).2 hx
    · exact IsMergeAnc.step_right hsuf (ih (hsuf_fresh _ hsuf))

/-- Every merge event in a valid tail `es` starting from `used` creates an ID outside `used`. -/
private theorem valid_tail_merge_fresh {G : PebDAG} :
    ∀ (es : List (SubcfgEvent G)) (live : SubcfgLive G) (used : Finset Nat),
      subcfgEventsValid live used es →
      ∀ e ∈ es, match e with
        | .merge id _ _ _ => id ∉ used
        | _ => True := by
  intro es
  induction es with
  | nil => intro _ _ _ _ h; cases h
  | cons e es ih =>
    intro live used ⟨hv_e, hv_es⟩ e' he'
    rcases List.mem_cons.mp he' with rfl | hes
    · cases e' with
      | introVert _ _ => trivial
      | introSink _ => trivial
      | merge id oid iid u => exact hv_e.1
      | erase _ => trivial
    · have hsub := ih _ _ hv_es e' hes
      cases e' with
      | introVert _ _ => trivial
      | introSink _ => trivial
      | erase _ => trivial
      | merge id oid iid u =>
        intro hm
        apply hsub
        cases e <;> simp only [Finset.mem_insert]
        · exact Or.inr hm
        · exact Or.inr hm
        · exact Or.inr hm
        · exact hm

/-- Every `IsMergeAnc es x y` is preserved when `es` is filtered to `es.filter (· ∈ anc)` provided
`AncClosed anc es` and `y ∈ anc`. -/
private theorem isMergeAnc_filter_of_closed {G : PebDAG} {anc : Finset Nat}
    {es : List (SubcfgEvent G)} (hcl : AncClosed anc es) {x y : Nat}
    (hanc : IsMergeAnc es x y) (hy : y ∈ anc) :
    IsMergeAnc (es.filter (fun e => decide (e.targetId ∈ anc))) x y ∧ x ∈ anc := by
  induction hanc with
  | refl z => exact ⟨IsMergeAnc.refl z, hy⟩
  | @step_left id oid iid u y v he _ ih =>
    obtain ⟨hrest, hid⟩ := ih hy
    have hpar := hcl _ he hid
    have hflt : SubcfgEvent.merge id oid iid v ∈
        es.filter (fun e => decide (e.targetId ∈ anc)) :=
      List.mem_filter.mpr ⟨he, decide_eq_true hid⟩
    exact ⟨IsMergeAnc.step_left (u := 0) hflt hrest, hpar.1⟩
  | @step_right id oid iid y v he _ ih =>
    obtain ⟨hrest, hid⟩ := ih hy
    have hpar := hcl _ he hid
    have hflt : SubcfgEvent.merge id oid iid v ∈
        es.filter (fun e => decide (e.targetId ∈ anc)) :=
      List.mem_filter.mpr ⟨he, decide_eq_true hid⟩
    exact ⟨IsMergeAnc.step_right hflt hrest, hpar.2⟩

/-- Core inductive simulator invariant: on a pruned valid event suffix `suf`, every white pebble
`w ∈ c.white` is witnessed by some currently live entry `(id, sub)` with `w ∈ sub.white` that
reaches `finalId` via `IsMergeAnc suf id finalId`. Because `c.black` and `c.white` remain disjoint
and `c.black = liveBlack live`, every `merge` inherits `w` unless `u = w` (excluded by disjointness),
every `erase` preserves live ancestors of `finalId`, and `suf = []` forces `c.white = ∅`. -/
private def WhiteWitnessed {G : PebDAG} (suf : List (SubcfgEvent G)) (live : SubcfgLive G)
    (finalId : Nat) (W : Finset (Fin G.numVerts)) : Prop :=
  ∀ w ∈ W, ∃ id sub, liveLookup live id = some sub ∧ w ∈ sub.white ∧ IsMergeAnc suf id finalId

private theorem whiteWitnessed_subset_liveWhite {G : PebDAG} {suf : List (SubcfgEvent G)}
    {live : SubcfgLive G} {finalId : Nat} {W : Finset (Fin G.numVerts)}
    (hw : WhiteWitnessed suf live finalId W) : W ⊆ liveWhite live := by
  intro w hwm
  obtain ⟨id, sub, hlook, hws, _⟩ := hw w hwm
  exact (mem_liveWhite_iff live w).mpr ⟨(id, sub), mem_of_liveLookup_eq_some hlook, hws⟩

private theorem not_isMergeAnc_of_none {G : PebDAG} :
    ∀ (es : List (SubcfgEvent G)) (live : SubcfgLive G) (used : Finset Nat) (finalId : Nat),
      LiveIdsIn live used →
      subcfgEventsValid live used es →
      liveLookup (runSubcfgEvents live es) finalId = some ⟨none, ∅⟩ →
      ∀ x ∈ used, liveLookup live x = none → ¬ IsMergeAnc es x finalId := by
  intro es live used finalId hlive hval hfin x hx_used hnone hanc
  -- Prove that if `x ∈ used` and `liveLookup live x = none`, then `liveLookup` stays `none`
  -- throughout `es`, so NO merge in `es` can ever use `x` as `oid` or `iid`, and `x ≠ finalId`!
  have hstay : ∀ (ls : List (SubcfgEvent G)) (l : SubcfgLive G) (u : Finset Nat),
      LiveIdsIn l u → subcfgEventsValid l u ls → x ∈ u → liveLookup l x = none →
      liveLookup (runSubcfgEvents l ls) x = none ∧
      ∀ id oid iid v, SubcfgEvent.merge id oid iid v ∈ ls → oid ≠ x ∧ iid ≠ x := by
    intro ls
    induction ls with
    | nil =>
      intro l u _ _ _ hlx
      exact ⟨hlx, fun _ _ _ _ h => by cases h⟩
    | cons e ls ih =>
      intro l u hl ⟨hv_e, hv_ls⟩ hxu hlx
      cases e with
      | introVert id v =>
        have hxne : id ≠ x := fun h => hv_e (h ▸ hxu)
        have hlive1 : LiveIdsIn (applySubcfgEvent l (.introVert id v)) (insert id u) := by
          intro p hp
          simp only [applySubcfgEvent, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hl p hp')
        have hlx1 : liveLookup (applySubcfgEvent l (.introVert id v)) x = none := by
          simp [applySubcfgEvent, liveLookup_cons, beq_false_of_ne hxne, hlx]
        obtain ⟨hfin1, hnm1⟩ := ih _ (insert id u) hlive1 hv_ls (Finset.mem_insert_of_mem hxu) hlx1
        refine ⟨hfin1, fun id' oid iid w hm => ?_⟩
        rcases List.mem_cons.mp hm with h1 | h2
        · cases h1
        · exact hnm1 id' oid iid w h2
      | introSink id =>
        have hxne : id ≠ x := fun h => hv_e (h ▸ hxu)
        have hlive1 : LiveIdsIn (applySubcfgEvent l (.introSink id)) (insert id u) := by
          intro p hp
          simp only [applySubcfgEvent, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hl p hp')
        have hlx1 : liveLookup (applySubcfgEvent l (.introSink id)) x = none := by
          simp [applySubcfgEvent, liveLookup_cons, beq_false_of_ne hxne, hlx]
        obtain ⟨hfin1, hnm1⟩ := ih _ (insert id u) hlive1 hv_ls (Finset.mem_insert_of_mem hxu) hlx1
        refine ⟨hfin1, fun id' oid iid w hm => ?_⟩
        rcases List.mem_cons.mp hm with h1 | h2
        · cases h1
        · exact hnm1 id' oid iid w h2
      | merge id oid iid w =>
        obtain ⟨hfresh, o, i, ho, hi, _, _⟩ := hv_e
        have hxne : id ≠ x := fun h => hfresh (h ▸ hxu)
        have hoid_ne : oid ≠ x := fun h => by rw [h, hlx] at ho; cases ho
        have hiid_ne : iid ≠ x := fun h => by rw [h, hlx] at hi; cases hi
        have hlive1 : LiveIdsIn (applySubcfgEvent l (.merge id oid iid w)) (insert id u) := by
          intro p hp
          simp only [applySubcfgEvent, ho, hi, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hl p hp')
        have hlx1 : liveLookup (applySubcfgEvent l (.merge id oid iid w)) x = none := by
          simp [applySubcfgEvent, ho, hi, liveLookup_cons, beq_false_of_ne hxne, hlx]
        obtain ⟨hfin1, hnm1⟩ := ih _ (insert id u) hlive1 hv_ls (Finset.mem_insert_of_mem hxu) hlx1
        refine ⟨hfin1, fun id' oid' iid' w' hm => ?_⟩
        rcases List.mem_cons.mp hm with h1 | h2
        · injection h1 with _ hoid' hiid' _
          subst hoid'; subst hiid'; exact ⟨hoid_ne, hiid_ne⟩
        · exact hnm1 id' oid' iid' w' h2
      | erase id =>
        have hlive1 : LiveIdsIn (applySubcfgEvent l (.erase id)) u :=
          fun p hp => hl p (List.mem_of_mem_filter hp)
        have hlx1 : liveLookup (applySubcfgEvent l (.erase id)) x = none := by
          simp only [applySubcfgEvent, liveLookup_erase]
          split_ifs <;> [rfl; exact hlx]
        obtain ⟨hfin1, hnm1⟩ := ih _ u hlive1 hv_ls hxu hlx1
        refine ⟨hfin1, fun id' oid' iid' w' hm => ?_⟩
        rcases List.mem_cons.mp hm with h1 | h2
        · cases h1
        · exact hnm1 id' oid' iid' w' h2
  obtain ⟨hfin_none, hnomerge⟩ := hstay es live used hlive hval hx_used hnone
  cases hanc with
  | refl =>
    rw [hfin] at hfin_none; cases hfin_none
  | step_left he _ =>
    exact (hnomerge _ _ _ _ he).1 rfl
  | step_right he _ =>
    exact (hnomerge _ _ _ _ he).2 rfl

/-- Helper: `IsMergeAnc (e :: es) x y` reduces to `IsMergeAnc es x y` when `e` is not a `merge`
whose parent is `x` (and for `introVert`/`introSink`/`erase`, unconditionally!). -/
private theorem isMergeAnc_cons_nonmerge {G : PebDAG} {e : SubcfgEvent G}
    {es : List (SubcfgEvent G)} (hnm : ∀ id oid iid u, e ≠ .merge id oid iid u)
    {x y : Nat} (h : IsMergeAnc (e :: es) x y) : IsMergeAnc es x y := by
  induction h with
  | refl z => exact IsMergeAnc.refl z
  | step_left he _ ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact absurd rfl (hnm _ _ _ _)
    · exact IsMergeAnc.step_left (u := 0) hmem ih
  | step_right he _ ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact absurd rfl (hnm _ _ _ _)
    · exact IsMergeAnc.step_right hmem ih

/-- Helper: for `e = merge id oid iid u` with `id ∉ used`, `oid, iid ∈ used`, and every merge in
`es` creating a fresh ID `∉ used`, any `IsMergeAnc (e :: es) x y` either already holds in `es`,
OR has `(x = oid ∨ x = iid) ∧ IsMergeAnc es id y`. -/
private theorem isMergeAnc_cons_merge {G : PebDAG} {id oid iid : Nat} {u : Fin G.numVerts}
    {es : List (SubcfgEvent G)} {used : Finset Nat}
    (hid : id ∉ used) (hoid : oid ∈ used) (hiid : iid ∈ used)
    (hes_fresh : ∀ e ∈ es, match e with
      | .merge id' _ _ _ => id' ∉ used
      | _ => True)
    {x y : Nat} (h : IsMergeAnc (.merge id oid iid u :: es) x y) :
    IsMergeAnc es x y ∨ ((x = oid ∨ x = iid) ∧ IsMergeAnc es id y) := by
  have hnot_in_used : ∀ z, z ∉ used → IsMergeAnc (.merge id oid iid u :: es) z y →
      IsMergeAnc es z y := by
    intro z hz hanc
    have hpre : ∀ e ∈ ([SubcfgEvent.merge id oid iid u] : List (SubcfgEvent G)),
        match e with
        | .merge _ o i _ => o ∈ used ∧ i ∈ used
        | _ => True := by
      intro e he
      simp only [List.mem_singleton] at he
      subst he; exact ⟨hoid, hiid⟩
    exact isMergeAnc_tail_of_fresh [.merge id oid iid u] es used hpre hes_fresh hanc hz
  cases h with
  | refl => exact Or.inl (IsMergeAnc.refl _)
  | @step_left id' oid' iid' _ _ v' he hrest =>
    rcases List.mem_cons.mp he with heq | hmem
    · injection heq with h1 h2 h3 _
      subst h1; subst h2; subst h3
      exact Or.inr ⟨Or.inl rfl, hnot_in_used _ hid hrest⟩
    · have hid' : id' ∉ used := hes_fresh _ hmem
      exact Or.inl (IsMergeAnc.step_left (u := 0) hmem (hnot_in_used id' hid' hrest))
  | @step_right id' oid' iid' _ v' he hrest =>
    rcases List.mem_cons.mp he with heq | hmem
    · injection heq with h1 h2 h3 _
      subst h1; subst h2; subst h3
      exact Or.inr ⟨Or.inr rfl, hnot_in_used _ hid hrest⟩
    · have hid' : id' ∉ used := hes_fresh _ hmem
      exact Or.inl (IsMergeAnc.step_right hmem (hnot_in_used id' hid' hrest))

/-- Core simulator: given a pruned valid event suffix `suf` (with `esAll = pre ++ suf`), simulate
`suf` starting from `c` by valid `BWPebStep` moves staying within peak `M`, reaching a final
configuration `cEnd` with `cEnd.white = ∅`, and visiting `G.sink` whenever `G.sink ∈ c.pebbles`
or some event in `suf` is `.introSink _`. -/
private theorem simulatePruned {G : PebDAG} (finalId : Nat) :
    ∀ (suf : List (SubcfgEvent G)) (pre : List (SubcfgEvent G))
      (live : SubcfgLive G) (used : Finset Nat) (c : BWPebConfig G) (M : Nat),
      LiveIdsIn live used →
      (∀ e ∈ pre, match e with | .merge _ oid iid _ => oid ∈ used ∧ iid ∈ used | _ => True) →
      subcfgEventsValid live used suf →
      (∀ e ∈ suf, IsMergeAnc (pre ++ suf) e.targetId finalId) →
      liveLookup (runSubcfgEvents live suf) finalId = some ⟨none, ∅⟩ →
      subcfgEventsPeak live suf ≤ M →
      c.black = liveBlack live →
      Disjoint c.black c.white →
      WhiteWitnessed suf live finalId c.white →
      ∃ (cEnd : BWPebConfig G) (seg : BWPebSegment G c cEnd M),
        cEnd.white = ∅ ∧
        ((G.sink ∈ c.pebbles ∨ ∃ id, SubcfgEvent.introSink id ∈ suf) →
          ∃ c0 ∈ seg.cfgs, G.sink ∈ c0.pebbles) := by
  intro suf
  induction suf with
  | nil =>
    intro pre live used c M _ _ _ _ hfin hpeak hB _ hW
    have hWe : c.white = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      obtain ⟨id, sub, hlook, hws, hanc⟩ := hW w hw
      cases hanc with
      | refl =>
        simp only [runSubcfgEvents] at hfin
        rw [hfin] at hlook
        injection hlook with heq
        rw [← heq] at hws
        exact Finset.notMem_empty w hws
      | step_left he _ => cases he
      | step_right he _ => cases he
    have hc_le : c.card ≤ M := by
      have hsub : c.pebbles ⊆ livePebbles live := by
        rw [BWPebConfig.pebbles, hB, hWe, Finset.union_empty]
        exact Finset.subset_union_left
      exact le_trans (Finset.card_le_card hsub) hpeak
    refine ⟨c, BWPebSegment.refl c hc_le, hWe, fun h => ?_⟩
    rcases h with hs | ⟨_, hm⟩
    · exact ⟨c, List.mem_cons_self .., hs⟩
    · cases hm
  | cons e es ih =>
    intro pre live used c M hlive hpre hval hanc_all hfin hpeak hB hdisj hW
    rcases hval with ⟨hv_e, hv_es⟩
    have hpeak_cur : (livePebbles live).card ≤ M := le_trans (le_max_left _ _) hpeak
    have hpeak_es : subcfgEventsPeak (applySubcfgEvent live e) es ≤ M :=
      le_trans (le_max_right _ _) hpeak
    have hc_sub_live : c.pebbles ⊆ livePebbles live :=
      Finset.union_subset_union (hB ▸ Finset.Subset.rfl) (whiteWitnessed_subset_liveWhite hW)
    have hc_le : c.card ≤ M := le_trans (Finset.card_le_card hc_sub_live) hpeak_cur
    have hsplit : pre ++ (e :: es) = (pre ++ [e]) ++ es := by simp
    cases e with
    | introVert id v =>
      let live1 := applySubcfgEvent live (.introVert id v)
      let used1 := insert id used
      have hlive1 : LiveIdsIn live1 used1 := by
        intro p hp
        simp only [live1, applySubcfgEvent, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hlive p hp')
      have hpre1 : ∀ e' ∈ pre ++ [.introVert id v],
          match e' with | .merge _ oid iid _ => oid ∈ used1 ∧ iid ∈ used1 | _ => True := by
        intro e' he'
        rcases List.mem_append.mp he' with hp' | hs'
        · have h1 := hpre e' hp'
          cases e' with
          | merge _ oid iid _ =>
            exact ⟨Finset.mem_insert_of_mem h1.1, Finset.mem_insert_of_mem h1.2⟩
          | _ => trivial
        · simp only [List.mem_singleton] at hs'; subst hs'; trivial
      have hanc_id : IsMergeAnc es id finalId := by
        have ha0 := hanc_all (.introVert id v) (List.mem_cons_self ..)
        have htail := isMergeAnc_tail_of_fresh pre (.introVert id v :: es) used hpre
          (valid_tail_merge_fresh (.introVert id v :: es) live used ⟨hv_e, hv_es⟩) ha0 hv_e
        exact isMergeAnc_cons_nonmerge (fun _ _ _ _ h => by cases h) htail
      -- Step 1: place white pebbles on `dagParentSet G v`
      let pars := (dagParentSet G v).toList
      have hpars_sub : c.pebbles ∪ pars.toFinset ⊆ livePebbles live1 := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxc | hxp
        · have hxL := hc_sub_live hxc
          rcases Finset.mem_union.mp hxL with hxB | hxW
          · rw [mem_liveBlack_iff] at hxB
            rcases hxB with ⟨p, hp, hph⟩
            exact Finset.mem_union_left _
              ((mem_liveBlack_iff live1 x).mpr ⟨p, List.mem_cons_of_mem _ hp, hph⟩)
          · rw [mem_liveWhite_iff] at hxW
            rcases hxW with ⟨p, hp, hpw⟩
            exact Finset.mem_union_right _
              ((mem_liveWhite_iff live1 x).mpr ⟨p, List.mem_cons_of_mem _ hp, hpw⟩)
        · have hxD : x ∈ dagParentSet G v := by simpa [pars] using hxp
          exact Finset.mem_union_right _
            ((mem_liveWhite_iff live1 x).mpr ⟨(id, ⟨some v, dagParentSet G v⟩),
              List.mem_cons_self .., hxD⟩)
      have hpeak1 : (livePebbles live1).card ≤ M := by
        cases es with
        | nil => exact hpeak_es
        | cons _ _ => exact le_trans (le_max_left _ _) hpeak_es
      obtain ⟨c1, seg1, hc1B, hc1Ws, hc1Wsub, hc1pars⟩ :=
        placeWhiteList c pars (le_trans (Finset.card_le_card hpars_sub) hpeak1)
      have hc1_par : c1.ParentsPebbled v := by
        rw [parentsPebbled_iff_subset]
        intro p hp
        exact hc1pars p (by simpa [pars] using hp)
      -- Step 2: `placeBlack v`
      let c2 : BWPebConfig G := { black := insert v c1.black, white := c1.white }
      have hc1_sub_live1 : c1.pebbles ⊆ livePebbles live1 := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxB | hxW
        · exact hpars_sub (Finset.mem_union_left _ (Finset.mem_union_left _ (hc1B ▸ hxB)))
        · rcases Finset.mem_union.mp (hc1Wsub hxW) with hx0 | hxp
          · exact hpars_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hx0))
          · exact hpars_sub (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxp).1)
      have hc2_sub_live1 : c2.pebbles ⊆ livePebbles live1 := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxB | hxW
        · rcases Finset.mem_insert.mp hxB with rfl | hxB1
          · exact Finset.mem_union_left _
              ((mem_liveBlack_iff live1 x).mpr ⟨(id, ⟨some x, dagParentSet G x⟩),
                List.mem_cons_self .., rfl⟩)
          · exact hc1_sub_live1 (Finset.mem_union_left _ hxB1)
        · exact hc1_sub_live1 (Finset.mem_union_right _ hxW)
      have seg2 : BWPebSegment G c1 c2 M :=
        BWPebSegment.single (BWPebStep.placeBlack v hc1_par)
          (le_trans (Finset.card_le_card hc1_sub_live1) hpeak1)
          (le_trans (Finset.card_le_card hc2_sub_live1) hpeak1)
      -- Step 3: `removeWhite v` (valid since `c1.pebbles ⊆ c2.pebbles` so `c2.ParentsPebbled v`!)
      have hc2_par : c2.ParentsPebbled v := by
        rw [parentsPebbled_iff_subset]
        intro p hp
        have hp1 := (parentsPebbled_iff_subset c1 v).mp hc1_par hp
        rcases Finset.mem_union.mp hp1 with hpB | hpW
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hpB)
        · exact Finset.mem_union_right _ hpW
      let c3 : BWPebConfig G := { black := c2.black, white := c2.white.erase v }
      have hc3_sub_live1 : c3.pebbles ⊆ livePebbles live1 :=
        (Finset.union_subset_union_right (Finset.erase_subset v c2.white)).trans hc2_sub_live1
      have seg3 : BWPebSegment G c2 c3 M :=
        BWPebSegment.single (BWPebStep.removeWhite v hc2_par)
          (le_trans (Finset.card_le_card hc2_sub_live1) hpeak1)
          (le_trans (Finset.card_le_card hc3_sub_live1) hpeak1)
      have hc3B : c3.black = liveBlack live1 := by
        ext x
        simp only [c3, c2, hc1B, hB, live1, applySubcfgEvent, liveBlack, List.foldr_cons,
          Finset.mem_insert]
      have hc3disj : Disjoint c3.black c3.white := by
        rw [Finset.disjoint_left]
        intro x hxB hxW
        have hxWe := Finset.mem_erase.mp hxW
        have hxB1 : x ∈ c.black := by
          have := Finset.mem_insert.mp (show x ∈ insert v c1.black from hxB)
          exact hc1B ▸ this.resolve_left hxWe.1
        rcases Finset.mem_union.mp (hc1Wsub hxWe.2) with hxW0 | hxp
        · exact Finset.disjoint_left.mp hdisj hxB1 hxW0
        · exact (Finset.mem_sdiff.mp hxp).2 hxB1
      have hc3W : WhiteWitnessed es live1 finalId c3.white := by
        intro w hw
        have hwe := Finset.mem_erase.mp hw
        rcases Finset.mem_union.mp (hc1Wsub hwe.2) with hw0 | hwp
        · obtain ⟨idw, subw, hlookw, hww, hancw⟩ := hW w hw0
          have hid_ne : id ≠ idw :=
            fun heq => hv_e (heq ▸ hlive (idw, subw) (mem_of_liveLookup_eq_some hlookw))
          refine ⟨idw, subw, ?_, hww, isMergeAnc_cons_nonmerge (fun _ _ _ _ h => by cases h) hancw⟩
          simp [live1, applySubcfgEvent, liveLookup_cons, beq_false_of_ne hid_ne, hlookw]
        · have hwD : w ∈ dagParentSet G v := by simpa [pars] using (Finset.mem_sdiff.mp hwp).1
          refine ⟨id, ⟨some v, dagParentSet G v⟩, ?_, hwD, hanc_id⟩
          simp [live1, applySubcfgEvent, liveLookup_cons]
      obtain ⟨cEnd, segRest, hEndW, hEndSink⟩ :=
        ih (pre ++ [.introVert id v]) live1 used1 c3 M hlive1 hpre1 hv_es
          (fun e' he' => hsplit ▸ hanc_all e' (List.mem_cons_of_mem _ he'))
          hfin hpeak_es hc3B hc3disj hc3W
      let segAll := (seg1.trans seg2).trans (seg3.trans segRest)
      refine ⟨cEnd, segAll, hEndW, fun hs => ?_⟩
      rcases hs with hsC | ⟨sid, hmemS⟩
      · exact ⟨c, segAll.first_mem, hsC⟩
      · rcases List.mem_cons.mp hmemS with h1 | h2
        · cases h1
        · obtain ⟨c0, hc0, hs0⟩ := hEndSink (Or.inr ⟨sid, h2⟩)
          exact ⟨c0, BWPebSegment.mem_trans_right (seg1.trans seg2) (seg3.trans segRest)
            (BWPebSegment.mem_trans_right seg3 segRest hc0), hs0⟩
    | introSink id =>
      let live1 := applySubcfgEvent live (.introSink id)
      let used1 := insert id used
      have hlive1 : LiveIdsIn live1 used1 := by
        intro p hp
        simp only [live1, applySubcfgEvent, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hlive p hp')
      have hpre1 : ∀ e' ∈ pre ++ [.introSink id],
          match e' with | .merge _ oid iid _ => oid ∈ used1 ∧ iid ∈ used1 | _ => True := by
        intro e' he'
        rcases List.mem_append.mp he' with hp' | hs'
        · have h1 := hpre e' hp'
          cases e' with
          | merge _ oid iid _ =>
            exact ⟨Finset.mem_insert_of_mem h1.1, Finset.mem_insert_of_mem h1.2⟩
          | _ => trivial
        · simp only [List.mem_singleton] at hs'; subst hs'; trivial
      have hanc_id : IsMergeAnc es id finalId := by
        have ha0 := hanc_all (.introSink id) (List.mem_cons_self ..)
        have htail := isMergeAnc_tail_of_fresh pre (.introSink id :: es) used hpre
          (valid_tail_merge_fresh (.introSink id :: es) live used ⟨hv_e, hv_es⟩) ha0 hv_e
        exact isMergeAnc_cons_nonmerge (fun _ _ _ _ h => by cases h) htail
      have hpeak1 : (livePebbles live1).card ≤ M := by
        cases es with
        | nil => exact hpeak_es
        | cons _ _ => exact le_trans (le_max_left _ _) hpeak_es
      have hsink_sub : c.pebbles ∪ ([G.sink] : List (Fin G.numVerts)).toFinset ⊆ livePebbles live1 := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxc | hxs
        · have hxL := hc_sub_live hxc
          rcases Finset.mem_union.mp hxL with hxB | hxW
          · rw [mem_liveBlack_iff] at hxB
            rcases hxB with ⟨p, hp, hph⟩
            exact Finset.mem_union_left _
              ((mem_liveBlack_iff live1 x).mpr ⟨p, List.mem_cons_of_mem _ hp, hph⟩)
          · rw [mem_liveWhite_iff] at hxW
            rcases hxW with ⟨p, hp, hpw⟩
            exact Finset.mem_union_right _
              ((mem_liveWhite_iff live1 x).mpr ⟨p, List.mem_cons_of_mem _ hp, hpw⟩)
        · have hxeq : x = G.sink := by simpa using hxs
          subst hxeq
          exact Finset.mem_union_right _
            ((mem_liveWhite_iff live1 G.sink).mpr ⟨(id, ⟨none, {G.sink}⟩),
              List.mem_cons_self .., Finset.mem_singleton_self G.sink⟩)
      obtain ⟨c1, seg1, hc1B, _, hc1Wsub, hc1sink⟩ :=
        placeWhiteList c [G.sink] (le_trans (Finset.card_le_card hsink_sub) hpeak1)
      have hc1B_eq : c1.black = liveBlack live1 := by
        rw [hc1B, hB]; simp [live1, applySubcfgEvent, liveBlack]
      have hc1disj : Disjoint c1.black c1.white := by
        rw [Finset.disjoint_left]
        intro x hxB hxW
        have hxB0 : x ∈ c.black := hc1B ▸ hxB
        rcases Finset.mem_union.mp (hc1Wsub hxW) with hxW0 | hxs
        · exact Finset.disjoint_left.mp hdisj hxB0 hxW0
        · exact (Finset.mem_sdiff.mp hxs).2 hxB0
      have hc1W : WhiteWitnessed es live1 finalId c1.white := by
        intro w hw
        rcases Finset.mem_union.mp (hc1Wsub hw) with hw0 | hws
        · obtain ⟨idw, subw, hlookw, hww, hancw⟩ := hW w hw0
          have hid_ne : id ≠ idw :=
            fun heq => hv_e (heq ▸ hlive (idw, subw) (mem_of_liveLookup_eq_some hlookw))
          refine ⟨idw, subw, ?_, hww, isMergeAnc_cons_nonmerge (fun _ _ _ _ h => by cases h) hancw⟩
          simp [live1, applySubcfgEvent, liveLookup_cons, beq_false_of_ne hid_ne, hlookw]
        · have hweq : w = G.sink := by
            have := (Finset.mem_sdiff.mp hws).1
            simpa using this
          subst hweq
          refine ⟨id, ⟨none, {G.sink}⟩, ?_, Finset.mem_singleton_self G.sink, hanc_id⟩
          simp [live1, applySubcfgEvent, liveLookup_cons]
      obtain ⟨cEnd, segRest, hEndW, hEndSink⟩ :=
        ih (pre ++ [.introSink id]) live1 used1 c1 M hlive1 hpre1 hv_es
          (fun e' he' => hsplit ▸ hanc_all e' (List.mem_cons_of_mem _ he'))
          hfin hpeak_es hc1B_eq hc1disj hc1W
      let segAll := seg1.trans segRest
      refine ⟨cEnd, segAll, hEndW, fun _ => ?_⟩
      refine ⟨c1, BWPebSegment.mem_trans_left seg1 segRest seg1.last_mem,
        hc1sink G.sink (List.mem_cons_self ..)⟩
    | merge id oid iid u =>
      obtain ⟨hfresh, o, i, ho, hi, hih, huo⟩ := hv_e
      let subNew : PebSubcfg G := ⟨o.head, (o.white.erase u) ∪ i.white⟩
      let live1 := applySubcfgEvent live (.merge id oid iid u)
      have hlive1_eq : live1 = (id, subNew) :: live := by
        simp [live1, applySubcfgEvent, ho, hi, subNew]
      let used1 := insert id used
      have hoid_used : oid ∈ used := hlive (oid, o) (mem_of_liveLookup_eq_some ho)
      have hiid_used : iid ∈ used := hlive (iid, i) (mem_of_liveLookup_eq_some hi)
      have hlive1 : LiveIdsIn live1 used1 := by
        intro p hp
        rw [hlive1_eq] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hlive p hp')
      have hpre1 : ∀ e' ∈ pre ++ [.merge id oid iid u],
          match e' with | .merge _ o' i' _ => o' ∈ used1 ∧ i' ∈ used1 | _ => True := by
        intro e' he'
        rcases List.mem_append.mp he' with hp' | hs'
        · have h1 := hpre e' hp'
          cases e' with
          | merge _ o' i' _ =>
            exact ⟨Finset.mem_insert_of_mem h1.1, Finset.mem_insert_of_mem h1.2⟩
          | _ => trivial
        · simp only [List.mem_singleton] at hs'; subst hs'
          exact ⟨Finset.mem_insert_of_mem hoid_used, Finset.mem_insert_of_mem hiid_used⟩
      have hcB1 : c.black = liveBlack live1 := by
        ext x
        rw [hB, hlive1_eq, mem_liveBlack_iff, mem_liveBlack_iff]
        constructor
        · rintro ⟨p, hp, hph⟩; exact ⟨p, List.mem_cons_of_mem _ hp, hph⟩
        · rintro ⟨p, hmem, hph⟩
          rcases List.mem_cons.mp hmem with rfl | hp
          · exact ⟨(oid, o), mem_of_liveLookup_eq_some ho, hph⟩
          · exact ⟨p, hp, hph⟩
      have hes_fresh : ∀ e' ∈ es, match e' with | .merge id' _ _ _ => id' ∉ used | _ => True := by
        intro e' he'
        have h1 := valid_tail_merge_fresh es live1 used1 hv_es e' he'
        cases e' with
        | merge id' _ _ _ => exact fun hm => h1 (Finset.mem_insert_of_mem hm)
        | _ => trivial
      have hcW1 : WhiteWitnessed es live1 finalId c.white := by
        intro w hw
        have hu_black : u ∈ c.black := by
          rw [hB, mem_liveBlack_iff]
          exact ⟨(iid, i), mem_of_liveLookup_eq_some hi, hih⟩
        have hwu : w ≠ u := fun heq => Finset.disjoint_left.mp hdisj hu_black (heq ▸ hw)
        obtain ⟨idw, subw, hlookw, hww, hancw⟩ := hW w hw
        rcases isMergeAnc_cons_merge hfresh hoid_used hiid_used hes_fresh hancw with hstay | ⟨hpar, htoId⟩
        · have hid_ne : id ≠ idw :=
            fun heq => hfresh (heq ▸ hlive (idw, subw) (mem_of_liveLookup_eq_some hlookw))
          refine ⟨idw, subw, ?_, hww, hstay⟩
          rw [hlive1_eq, liveLookup_cons, beq_false_of_ne hid_ne]; exact hlookw
        · refine ⟨id, subNew, ?_, ?_, htoId⟩
          · rw [hlive1_eq, liveLookup_cons]; simp
          · rcases hpar with rfl | rfl
            · rw [ho] at hlookw; injection hlookw with hsub; subst hsub
              exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu, hww⟩)
            · rw [hi] at hlookw; injection hlookw with hsub; subst hsub
              exact Finset.mem_union_right _ hww
      obtain ⟨cEnd, segRest, hEndW, hEndSink⟩ :=
        ih (pre ++ [.merge id oid iid u]) live1 used1 c M hlive1 hpre1 hv_es
          (fun e' he' => hsplit ▸ hanc_all e' (List.mem_cons_of_mem _ he'))
          hfin hpeak_es hcB1 hdisj hcW1
      refine ⟨cEnd, segRest, hEndW, fun hs => ?_⟩
      rcases hs with hsC | ⟨sid, hmemS⟩
      · exact hEndSink (Or.inl hsC)
      · rcases List.mem_cons.mp hmemS with h1 | h2
        · cases h1
        · exact hEndSink (Or.inr ⟨sid, h2⟩)
    | erase id =>
      let live1 := applySubcfgEvent live (.erase id)
      have hlive1 : LiveIdsIn live1 used := fun p hp => hlive p (List.mem_of_mem_filter hp)
      have hpre1 : ∀ e' ∈ pre ++ [.erase id],
          match e' with | .merge _ o' i' _ => o' ∈ used ∧ i' ∈ used | _ => True := by
        intro e' he'
        rcases List.mem_append.mp he' with hp' | hs'
        · exact hpre e' hp'
        · simp only [List.mem_singleton] at hs'; subst hs'; trivial
      -- Remove any black pebble `b ∈ c.black \ liveBlack live1` (all `removeBlack` moves are free!)
      have hremB : ∀ (rem : List (Fin G.numVerts)) (c0 : BWPebConfig G),
          c0.card ≤ M → liveBlack live1 ⊆ c0.black → c0.black ⊆ liveBlack live1 ∪ rem.toFinset →
          ∃ seg : BWPebSegment G c0 ⟨liveBlack live1, c0.white⟩ M, True := by
        intro rem
        induction rem with
        | nil =>
          intro c0 h0 hlo hhi
          have hbeq : c0.black = liveBlack live1 :=
            Finset.Subset.antisymm (by simpa using hhi) hlo
          have hceq : c0 = ⟨liveBlack live1, c0.white⟩ := by
            rcases c0 with ⟨cb, cw⟩
            dsimp only at hbeq ⊢
            rw [hbeq]
          rw [← hceq]
          exact ⟨BWPebSegment.refl c0 h0, trivial⟩
        | cons b bs ihb =>
          intro c0 h0 hlo hhi
          by_cases hb : b ∈ liveBlack live1
          · refine ihb c0 h0 hlo ?_
            intro x hx
            have := hhi hx
            simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at this ⊢
            rcases this with h1 | rfl | h2
            · exact Or.inl h1
            · exact Or.inl hb
            · exact Or.inr h2
          · let c1 : BWPebConfig G := { black := c0.black.erase b, white := c0.white }
            have h1 : c1.card ≤ M := by
              have hsub1 : c1.pebbles ⊆ c0.pebbles :=
                Finset.union_subset_union_left (Finset.erase_subset b c0.black)
              exact le_trans (Finset.card_le_card hsub1) h0
            have hlo1 : liveBlack live1 ⊆ c1.black := fun x hx =>
              Finset.mem_erase.mpr ⟨fun hxb => hb (hxb ▸ hx), hlo hx⟩
            have hhi1 : c1.black ⊆ liveBlack live1 ∪ bs.toFinset := by
              intro x hx
              have hxe := Finset.mem_erase.mp hx
              have := hhi hxe.2
              simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at this ⊢
              rcases this with h1 | h2 | h3
              · exact Or.inl h1
              · exact absurd h2 hxe.1
              · exact Or.inr h3
            obtain ⟨seg2, _⟩ := ihb c1 h1 hlo1 hhi1
            exact ⟨(BWPebSegment.single (BWPebStep.removeBlack b) h0 h1).trans seg2, trivial⟩
      have hlo0 : liveBlack live1 ⊆ c.black := by
        rw [hB]
        intro x hx
        rw [mem_liveBlack_iff] at hx ⊢
        rcases hx with ⟨p, hp, hph⟩
        exact ⟨p, List.mem_of_mem_filter hp, hph⟩
      obtain ⟨segRem, _⟩ := hremB c.black.toList c hc_le hlo0 (by intro x hx; simp [hx])
      let c1 : BWPebConfig G := ⟨liveBlack live1, c.white⟩
      have hc1disj : Disjoint c1.black c1.white := hdisj.mono_left hlo0
      have hc1W : WhiteWitnessed es live1 finalId c1.white := by
        intro w hw
        obtain ⟨idw, subw, hlookw, hww, hancw⟩ := hW w hw
        have hanc_es : IsMergeAnc es idw finalId :=
          isMergeAnc_cons_nonmerge (fun _ _ _ _ h => by cases h) hancw
        have hidw_used : idw ∈ used := hlive (idw, subw) (mem_of_liveLookup_eq_some hlookw)
        have hne_id : idw ≠ id := by
          intro heq; subst heq
          have hnone : liveLookup live1 idw = none := by
            simp [live1, applySubcfgEvent, liveLookup_erase]
          exact not_isMergeAnc_of_none es live1 used finalId hlive1 hv_es hfin idw hidw_used hnone
            hanc_es
        refine ⟨idw, subw, ?_, hww, hanc_es⟩
        simp [live1, applySubcfgEvent, liveLookup_erase, beq_false_of_ne hne_id, hlookw]
      obtain ⟨cEnd, segRest, hEndW, hEndSink⟩ :=
        ih (pre ++ [.erase id]) live1 used c1 M hlive1 hpre1 hv_es
          (fun e' he' => hsplit ▸ hanc_all e' (List.mem_cons_of_mem _ he'))
          hfin hpeak_es rfl hc1disj hc1W
      let segAll := segRem.trans segRest
      refine ⟨cEnd, segAll, hEndW, fun hs => ?_⟩
      rcases hs with hsC | ⟨sid, hmemS⟩
      · exact ⟨c, segAll.first_mem, hsC⟩
      · rcases List.mem_cons.mp hmemS with h1 | h2
        · cases h1
        · obtain ⟨c0, hc0, hs0⟩ := hEndSink (Or.inr ⟨sid, h2⟩)
          exact ⟨c0, BWPebSegment.mem_trans_right segRem segRest hc0, hs0⟩

/-- Every valid `SubcfgDeriv G` must contain at least one `.introSink _` event, since `⟨none, ∅⟩`
can only inherit `head = none` from an `.introSink _` event. -/
private theorem subcfgDeriv_has_introSink {G : PebDAG} :
    ∀ (es : List (SubcfgEvent G)) (live : SubcfgLive G) (used : Finset Nat),
      subcfgEventsValid live used es →
      (∀ p ∈ live, p.2.head ≠ none) →
      ∀ p ∈ runSubcfgEvents live es, p.2.head = none →
        ∃ id, SubcfgEvent.introSink id ∈ es := by
  intro es
  induction es with
  | nil =>
    intro live _ _ hnone p hp hph
    exact absurd hph (hnone p hp)
  | cons e es ih =>
    intro live used ⟨hv_e, hv_es⟩ hnone p hp hph
    cases e with
    | introVert id v =>
      have hnone1 : ∀ q ∈ applySubcfgEvent live (.introVert id v), q.2.head ≠ none := by
        intro q hq
        simp only [applySubcfgEvent, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · simp
        · exact hnone q hq'
      obtain ⟨sid, hsid⟩ := ih _ _ hv_es hnone1 p hp hph
      exact ⟨sid, List.mem_cons_of_mem _ hsid⟩
    | introSink id =>
      exact ⟨id, List.mem_cons_self ..⟩
    | merge id oid iid u =>
      obtain ⟨_, o, i, ho, hi, _, _⟩ := hv_e
      have hnone1 : ∀ q ∈ applySubcfgEvent live (.merge id oid iid u), q.2.head ≠ none := by
        intro q hq
        simp only [applySubcfgEvent, ho, hi, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hnone (oid, o) (mem_of_liveLookup_eq_some ho)
        · exact hnone q hq'
      obtain ⟨sid, hsid⟩ := ih _ _ hv_es hnone1 p hp hph
      exact ⟨sid, List.mem_cons_of_mem _ hsid⟩
    | erase id =>
      have hnone1 : ∀ q ∈ applySubcfgEvent live (.erase id), q.2.head ≠ none :=
        fun q hq => hnone q (List.mem_of_mem_filter hq)
      obtain ⟨sid, hsid⟩ := ih _ _ hv_es hnone1 p hp hph
      exact ⟨sid, List.mem_cons_of_mem _ hsid⟩

/-- **Subconfiguration-to-Black–White-Pebbling Projection Theorem (`subcfgDeriv_to_bwPebTrace`):**
every valid pebble-subconfiguration refutation `D : SubcfgDeriv G` projects to a complete
`BWPebTrace G` of peak pebble count at most `D.peak`. -/
theorem subcfgDeriv_to_bwPebTrace {G : PebDAG} (D : SubcfgDeriv G) :
    ∃ tr : BWPebTrace G, tr.peak ≤ D.peak := by
  classical
  let anc := ancSet D.events D.finalId
  have hcl : AncClosed anc D.events := ancSet_closed D.events D.finalId
  have hfin_anc : D.finalId ∈ anc := mem_ancSet_self D.events D.finalId
  let es' := D.events.filter (fun e => decide (e.targetId ∈ anc))
  have hsub0 : IsAncSubtable anc ([] : SubcfgLive G) [] := by
    constructor
    · intro p hp; cases hp
    · intro _ _; rfl
  obtain ⟨hval', hsub_end, hpeak'⟩ := prune_subcfgEvents anc D.events [] [] ∅ hcl D.hvalid hsub0
  have hfin' : liveLookup (runSubcfgEvents [] es') D.finalId = some ⟨none, ∅⟩ :=
    (hsub_end.2 D.finalId hfin_anc).trans D.hfinal
  have hanc_all' : ∀ e ∈ es', IsMergeAnc ([] ++ es') e.targetId D.finalId := by
    intro e he
    have hmem := List.mem_filter.mp he
    have he_anc : e.targetId ∈ anc := of_decide_eq_true hmem.2
    have hanc_orig : IsMergeAnc D.events e.targetId D.finalId :=
      ((mem_ancSet_iff D.events D.finalId e.targetId).mp he_anc).2
    exact (isMergeAnc_filter_of_closed hcl hanc_orig hfin_anc).1
  obtain ⟨cEnd, seg1, hEndW, hEndSink⟩ :=
    simulatePruned D.finalId es' [] [] ∅ ⟨∅, ∅⟩ D.peak
      (fun _ h => by cases h)
      (fun _ h => by cases h)
      hval' hanc_all' hfin' hpeak' rfl (by simp [liveBlack])
      (fun _ h => by cases h)
  have hEnd_card : cEnd.card ≤ D.peak := seg1.hpeak cEnd seg1.last_mem
  obtain ⟨cFinal, seg2, hFinB, hFinW⟩ := removeAllBlack cEnd hEnd_card
  have hFinal_eq : cFinal = ⟨∅, ∅⟩ := by
    cases cFinal; simp_all
  let segFull := seg1.trans seg2
  have hhasSink : ∃ id, SubcfgEvent.introSink id ∈ es' :=
    subcfgDeriv_has_introSink es' [] ∅ hval' (fun _ h => by cases h)
      (D.finalId, ⟨none, ∅⟩) (mem_of_liveLookup_eq_some hfin') rfl
  obtain ⟨cSink, hcSink_mem, hSinkPeb⟩ := hEndSink (Or.inr hhasSink)
  have hcSink_full : cSink ∈ segFull.cfgs := BWPebSegment.mem_trans_left seg1 seg2 hcSink_mem
  obtain ⟨iSink, hiSink, hgetSink⟩ := List.mem_iff_getElem.mp hcSink_full
  let tr : BWPebTrace G := {
    cfgs := segFull.cfgs
    hnonempty := segFull.hnonempty
    hstart := segFull.hfirst
    hend := segFull.hlast.trans hFinal_eq
    hsteps := segFull.hvalid
    hsink := ⟨iSink, hiSink, hgetSink ▸ hSinkPeb⟩
  }
  refine ⟨tr, ?_⟩
  exact foldl_max_le_of_all segFull.cfgs D.peak segFull.hpeak 0 (Nat.zero_le _)

/-- Corollary: `bwPebCost G ≤ D.peak` for every `D : SubcfgDeriv G`. -/
theorem bwPebCost_le_subcfgDeriv_peak {G : PebDAG} (D : SubcfgDeriv G) :
    bwPebCost G ≤ D.peak := by
  obtain ⟨tr, htr⟩ := subcfgDeriv_to_bwPebTrace D
  exact Nat.sInf_le ⟨tr, htr⟩

end PNP.NarrowSpaciousPebblingCore








