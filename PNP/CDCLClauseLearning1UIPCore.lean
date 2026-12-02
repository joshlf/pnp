/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CDCLAssertingLearningCore
import PNP.CDCLRestartsEquivDAGRes

/-!
# CDCL Implication Graphs, Asserting Learning Schemes, and RUP Absorption Core

This module builds directly on `CDCLAssertingLearningCore` and `CDCLRestartsEquivDAGRes` to
formalize the concrete clause-learning, implication-graph, and Reverse Unit Propagation (`RUP`)
absorption engine of Atserias, Fichte, & Thurley (*JAIR* 40:353–373, 2011) and Pipatsrisawat &
Darwiche (*Artificial Intelligence* 175:512–525, 2011):

* **Implication graphs & asserting clauses:** `ImplicationEdge`, `ImpReachable`,
  `trailWF_implication_acyclic`, `trailWF_decision_unique_at_level`, `IsAssertingClause`,
  and `isAssertingClause_iff`.
* **Conflict & restart accounting and conflict-bounded `CDCL → DAGRes` compilation:**
  `cdclConflictCount`, `cdclRestartCount`, `cdclConflicts`, `cdclRestarts`, and
  `cdclRefutation_to_dagRes_conflicts` (`δ.size ≤ cnf.length + 1 + cdclConflicts π * (n + 1)`).
* **Generic asserting learning schemes (`AssertingLearningScheme`):** uniform interface
  instantiated by both `1-UIP` learning (`firstUIPScheme`) and `Last-UIP` / decision-literal
  learning (`extractLastUIPActions`, `lastUIPDecisionScheme`).
* **Reverse Unit Propagation (`RUP`) absorption & `1`-empowering clauses:** `IsAbsorbed`,
  `isAbsorbed_iff_upClose_none`, `IsOneEmpowering`, and
  `upAbsorbed_iff_absorbed_and_not_empowering`.
* **Pipatsrisawat–Darwiche / AFT Absorption-Learning Lemmas:**
  - `aft_branch_on_negClause_progress`: for ANY `AssertingLearningScheme S`, branching along
    `¬(C \ {l})` then `¬l` on a `1`-empowering pair `(C, l)` executes `1` conflict (`≤ n + 2`
    steps) and strictly increases `upScore db (C \ {l})`.
  - `aft_absorb_clause`: any `AssertingLearningScheme S` (including `1-UIP` and `Last-UIP`)
    strongly absorbs an `IsAbsorbed` clause `C` in at most `clauseWidth C * (n + 1)` conflicts
    and `clauseWidth C * (n + 1) * (n + 2)` CDCL steps.
-/

namespace PNP.CDCLClauseLearning1UIPCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes

/-! ## Section 1: Trail Helpers, Implication Graphs, & Semantic `IsAssertingClause` -/

/-- Decidable check whether a trail entry is a decision entry (`reason? = none`). -/
def isDecisionEntry {n : Nat} (e : TrailEntry n) : Bool :=
  e.reason?.isNone

/-- If variable `v` appears on `tr`, then `trailAssign tr v` is `some b` for some Boolean `b`. -/
theorem trailAssign_some_of_hasVar {n : Nat} :
    ∀ {tr : List (TrailEntry n)} {v : Fin n},
      trailHasVar tr v = true → ∃ b : Bool, trailAssign tr v = some b
  | [], _, h => by simp [trailHasVar] at h
  | e :: rest, v, h => by
      dsimp only [trailAssign]
      by_cases hv : v = e.entryLit.var
      · subst hv; exact ⟨e.entryLit.sign, assignSet_self _ _ _⟩
      · rw [assignSet_ne _ hv]
        have hrest : trailHasVar rest v = true := by
          simp only [trailHasVar, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h
          rcases h with heq | hmem
          · exact absurd heq.symm hv
          · exact hmem
        exact trailAssign_some_of_hasVar hrest

/-- Direct implication-graph edge `u → v` on trail `tr` under database `db`: variable `v` is
unit-propagated by some clause `db[rIdx]` that also contains a literal on variable `u ≠ v`. -/
def ImplicationEdge {n : Nat} (db : List (Clause n)) (tr : List (TrailEntry n))
    (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ e ∈ tr, e.entryLit.var = v ∧
    ∃ rIdx rC, e.reason? = some rIdx ∧ db[rIdx]? = some rC ∧
      ∃ lt ∈ rC, lt.var = u

/-- Reflexive-transitive reachability in the implication graph of `(db, tr)`. -/
inductive ImpReachable {n : Nat} (db : List (Clause n)) (tr : List (TrailEntry n)) :
    Fin n → Fin n → Prop where
  | refl (v : Fin n) : ImpReachable db tr v v
  | step {u w v : Fin n} :
      ImplicationEdge db tr u w → ImpReachable db tr w v → ImpReachable db tr u v

/-- Position of the newest entry for variable `v` on trail `tr`, counted from the oldest end
(`0` if `v` is absent, `rest.length + 1` when `v` is at the head of `e :: rest`). -/
def trailAgeRank {n : Nat} : List (TrailEntry n) → Fin n → Nat
  | [], _ => 0
  | e :: rest, v => if e.entryLit.var = v then rest.length + 1 else trailAgeRank rest v

private theorem trailAgeRank_le_length {n : Nat} :
    ∀ (tr : List (TrailEntry n)) (v : Fin n), trailAgeRank tr v ≤ tr.length
  | [], _ => Nat.le_refl 0
  | e :: rest, v => by
      dsimp only [trailAgeRank, List.length_cons]
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (trailAgeRank_le_length rest v)

private theorem trailHasVar_of_ageRank_pos {n : Nat} :
    ∀ {tr : List (TrailEntry n)} {v : Fin n},
      0 < trailAgeRank tr v → trailHasVar tr v = true
  | [], _, h => by simp [trailAgeRank] at h
  | x :: xs, v, h => by
      dsimp only [trailAgeRank] at h
      by_cases hx : x.entryLit.var = v
      · exact trailHasVar_eq_true.mpr ⟨x, List.mem_cons_self, hx⟩
      · simp only [hx, ↓reduceIte] at h
        obtain ⟨e', he', hv'⟩ := trailHasVar_eq_true.mp (trailHasVar_of_ageRank_pos h)
        exact trailHasVar_eq_true.mpr ⟨e', List.mem_cons_of_mem _ he', hv'⟩

private theorem trailAgeRank_pos_of_hasVar {n : Nat} :
    ∀ {tr : List (TrailEntry n)} {v : Fin n},
      trailHasVar tr v = true → 0 < trailAgeRank tr v
  | [], _, h => by simp [trailHasVar] at h
  | x :: xs, v, h => by
      dsimp only [trailAgeRank]
      by_cases hx : x.entryLit.var = v
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have hxs : trailHasVar xs v = true := by
          simp only [trailHasVar, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h
          rcases h with heq | hm
          · exact absurd heq hx
          · exact hm
        exact trailAgeRank_pos_of_hasVar hxs

private theorem trailWF_edge_hasVar_src {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      ∀ {u v : Fin n}, ImplicationEdge db tr u v → trailHasVar tr u = true
  | [], _, _, _, ⟨_, _, he, _, _⟩ => by cases he
  | x :: xs, hwf, u, v, ⟨hne, e', he', hv', rIdx, rC, hreas, hget, lt, hlt, hltv⟩ => by
      rcases List.mem_cons.mp he' with heq | hmem
      · subst heq
        have hunit : isUnitReason db xs e'.entryLit rIdx = true := by
          simp only [trailWF, hreas, Bool.and_eq_true] at hwf
          exact hwf.1.2.2
        dsimp only [isUnitReason] at hunit
        rw [hget] at hunit
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hunit
        have hlt_f : lt.falsifiedBy (trailAssign xs) = true := by
          rcases hunit.2 lt hlt with hEq | hF
          · exfalso; apply hne; rw [← hltv, hEq, hv']
          · exact hF
        obtain ⟨e'', he'', hl''⟩ := mem_litNeg_of_falsifiedBy_trail hlt_f
        exact trailHasVar_eq_true.mpr ⟨e'', List.mem_cons_of_mem _ he'', by rw [hl'', litNeg_var, hltv]⟩
      · have hxs := trailWF_edge_hasVar_src (trailWF_tail hwf)
          ⟨hne, e', hmem, hv', rIdx, rC, hreas, hget, lt, hlt, hltv⟩
        obtain ⟨e'', he'', hv''⟩ := trailHasVar_eq_true.mp hxs
        exact trailHasVar_eq_true.mpr ⟨e'', List.mem_cons_of_mem _ he'', hv''⟩

private theorem trailWF_ageRank_lt_of_edge {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      ∀ {u v : Fin n}, ImplicationEdge db tr u v → trailAgeRank tr u < trailAgeRank tr v
  | [], _, _, _, ⟨_, _, he, _, _⟩ => by cases he
  | e :: rest, hwf, u, v, ⟨hne, e', he', hv', rIdx, rC, hreas, hget, lt, hlt, hltv⟩ => by
      have hwf_split : trailHasVar rest e.entryLit.var = false ∧ trailWF db rest = true := by
        simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true'] at hwf
        exact ⟨hwf.1.1, hwf.2⟩
      rcases List.mem_cons.mp he' with heq | hmem
      · subst heq
        have hne' : e'.entryLit.var ≠ u := by rw [hv']; exact hne.symm
        have hage_u : trailAgeRank (e' :: rest) u = trailAgeRank rest u := by
          dsimp only [trailAgeRank]; simp [hne']
        have hage_v : trailAgeRank (e' :: rest) v = rest.length + 1 := by
          dsimp only [trailAgeRank]; simp [hv']
        rw [hage_u, hage_v]
        exact Nat.lt_succ_of_le (trailAgeRank_le_length rest u)
      · have hv_ne : e.entryLit.var ≠ v := fun heq => by
          have hh := trailHasVar_eq_true.mpr ⟨e', hmem, by rw [hv', ← heq]⟩
          rw [hh] at hwf_split; cases hwf_split.1
        have hedge_rest : ImplicationEdge db rest u v :=
          ⟨hne, e', hmem, hv', rIdx, rC, hreas, hget, lt, hlt, hltv⟩
        have hih := trailWF_ageRank_lt_of_edge hwf_split.2 hedge_rest
        have hu_rest : trailHasVar rest u = true :=
          trailWF_edge_hasVar_src hwf_split.2 hedge_rest
        have hu_ne : e.entryLit.var ≠ u := fun heq => by
          rw [← heq, hwf_split.1] at hu_rest; cases hu_rest
        dsimp only [trailAgeRank]
        simp only [hu_ne, hv_ne, ↓reduceIte]
        exact hih

/-- **Acyclicity of Trail Implication Graphs:** on any well-formed trail (`trailWF db tr = true`),
every non-trivial implication-graph path strictly increases `trailAgeRank`; in particular, no
variable has a non-trivial cycle to itself. -/
theorem trailWF_implication_acyclic {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    (hwf : trailWF db tr = true) {u v : Fin n}
    (hedge : ImplicationEdge db tr u v) (hreach : ImpReachable db tr v u) : False := by
  have hlt : trailAgeRank tr u < trailAgeRank tr v := trailWF_ageRank_lt_of_edge hwf hedge
  have hle : ∀ {x y : Fin n}, ImpReachable db tr x y → trailAgeRank tr x ≤ trailAgeRank tr y := by
    intro x y hr
    induction hr with
    | refl _ => exact Nat.le_refl _
    | step hxy _ ih => exact Nat.le_trans (Nat.le_of_lt (trailWF_ageRank_lt_of_edge hwf hxy)) ih
  have hvu := hle hreach
  omega

/-- On any well-formed trail, every decision level has at most one decision entry. -/
theorem trailWF_decision_unique_at_level {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      ∀ {e₁ e₂ : TrailEntry n}, e₁ ∈ tr → e₂ ∈ tr →
        e₁.reason? = none → e₂.reason? = none → e₁.level = e₂.level → e₁ = e₂
  | [], _, _, _, h1, _, _, _, _ => by cases h1
  | e :: rest, hwf, e₁, e₂, h1, h2, hr1, hr2, hlvl => by
      rcases List.mem_cons.mp h1 with heq1 | hm1
      · subst heq1
        rcases List.mem_cons.mp h2 with heq2 | hm2
        · exact heq2.symm
        · exfalso
          simp only [trailWF, hr1, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
          have hlt := hwf.1.2.2 e₂ hm2
          omega
      · rcases List.mem_cons.mp h2 with heq2 | hm2
        · subst heq2
          exfalso
          simp only [trailWF, hr2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
          have hlt := hwf.1.2.2 e₁ hm1
          omega
        · exact trailWF_decision_unique_at_level (trailWF_tail hwf) hm1 hm2 hr1 hr2 hlvl

/-- Semantic proposition characterizing an asserting clause `c` at assertion level `assertLvl`
with backjump level `bjLevel < assertLvl` on trail `tr`. -/
def IsAssertingClause {n : Nat} (tr : List (TrailEntry n)) (assertLvl bjLevel : Nat)
    (c : Clause n) : Prop :=
  0 < assertLvl ∧
  assertLvl ≤ currentLevel tr ∧
  bjLevel < assertLvl ∧
  Clause.falsifiedBy (trailAssign tr) c = true ∧
  (c.filter (fun lt => decide (trailVarLevel tr lt.var = assertLvl))).length = 1 ∧
  ∀ lt ∈ c, trailVarLevel tr lt.var = assertLvl ∨ trailVarLevel tr lt.var ≤ bjLevel

/-- Exact equivalence between the decidable guard `isAssertingClause` and semantic
`IsAssertingClause`. -/
theorem isAssertingClause_iff {n : Nat} (tr : List (TrailEntry n)) (assertLvl bjLevel : Nat)
    (c : Clause n) :
    isAssertingClause tr assertLvl bjLevel c = true ↔ IsAssertingClause tr assertLvl bjLevel c := by
  simp only [isAssertingClause, IsAssertingClause, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, and_assoc]

/-! ## Section 2: Conflict & Restart Metrics and Conflict-Bounded `CDCL → DAGRes` Compilation -/

/-- Number of conflict-learning steps (`learn1UIP` or `closeAtLevel0`) in a CDCL trace. -/
def cdclConflictCount {n : Nat} : List (CDCLStep n) → Nat
  | [] => 0
  | s :: ss =>
      (match s with
       | .learn1UIP _ _ _ _ _ => 1
       | .closeAtLevel0 _ _ => 1
       | _ => 0) + cdclConflictCount ss

/-- Number of `.restart` steps in a CDCL trace. -/
def cdclRestartCount {n : Nat} : List (CDCLStep n) → Nat
  | [] => 0
  | .restart :: ss => 1 + cdclRestartCount ss
  | _ :: ss => cdclRestartCount ss

/-- Additivity of `cdclConflictCount` across list concatenation. -/
theorem cdclConflictCount_append {n : Nat} (s₁ s₂ : List (CDCLStep n)) :
    cdclConflictCount (s₁ ++ s₂) = cdclConflictCount s₁ + cdclConflictCount s₂ := by
  induction s₁ with
  | nil => simp [cdclConflictCount]
  | cons s ss ih =>
      simp only [List.cons_append, cdclConflictCount, ih, Nat.add_assoc]

/-- Additivity of `cdclRestartCount` across list concatenation. -/
theorem cdclRestartCount_append {n : Nat} (s₁ s₂ : List (CDCLStep n)) :
    cdclRestartCount (s₁ ++ s₂) = cdclRestartCount s₁ + cdclRestartCount s₂ := by
  induction s₁ with
  | nil => simp [cdclRestartCount]
  | cons s ss ih =>
      cases s <;> simp only [List.cons_append, cdclRestartCount, ih, Nat.add_assoc]

/-- Every conflict step is a step of the trace, so `cdclConflictCount ss ≤ ss.length`. -/
theorem cdclConflictCount_le_length {n : Nat} (ss : List (CDCLStep n)) :
    cdclConflictCount ss ≤ ss.length := by
  induction ss with
  | nil => exact Nat.le_refl 0
  | cons s ss ih =>
      cases s <;> simp only [cdclConflictCount, List.length_cons] <;> omega

/-- Number of conflict-learning transitions (`learn1UIP` / `closeAtLevel0`) in a `CDCLRefutation`. -/
def cdclConflicts {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf) : Nat :=
  cdclConflictCount π.steps

/-- Number of restart transitions in a `CDCLRefutation`. -/
def cdclRestarts {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf) : Nat :=
  cdclRestartCount π.steps

/-- `cdclConflicts π ≤ π.size` for every `CDCLRefutation`. -/
theorem cdclConflicts_le_size {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf) :
    cdclConflicts π ≤ π.size :=
  cdclConflictCount_le_length π.steps

private theorem dagStepsValid_append' {n : Nat} {cnf : CNF n} {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp [dagStepsValid]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.nil_append]

private structure DAGCompState {n : Nat} (cnf : CNF n) (db : List (Clause n)) : Type where
  steps : List (DAGResStep n)
  clauses : List (Clause n)
  len_eq : clauses.length = steps.length
  clauses_eq : clauses = steps.map DAGResStep.clause
  valid : dagStepsValid cnf [] steps = true
  dbMap : List Nat
  map_len : dbMap.length = db.length
  map_ok : ∀ (i : Nat) (c : Clause n), db[i]? = some c →
    ∃ idx : Nat, dbMap[i]? = some idx ∧ idx < steps.length ∧ clauses[idx]? = some c

private def dagCompPush {n : Nat} {cnf : CNF n} {db : List (Clause n)} (ds : DAGCompState cnf db)
    (s : DAGResStep n) (hs : s.isValid cnf ds.clauses = true) :
    { p : DAGCompState cnf db × Nat //
      p.1.steps.length = ds.steps.length + 1 ∧
      p.2 = ds.steps.length ∧
      p.1.clauses[p.2]? = some s.clause ∧
      ∀ idx c, idx < ds.steps.length → ds.clauses[idx]? = some c → p.1.clauses[idx]? = some c } := by
  let ds' : DAGCompState cnf db :=
    { steps := ds.steps ++ [s]
      clauses := ds.clauses ++ [s.clause]
      len_eq := by simp [ds.len_eq]
      clauses_eq := by simp [ds.clauses_eq]
      valid := by
        rw [dagStepsValid_append', ds.valid, Bool.true_and, List.nil_append, ← ds.clauses_eq]
        simp [dagStepsValid, hs]
      dbMap := ds.dbMap
      map_len := ds.map_len
      map_ok := fun i c hc => by
        obtain ⟨idx, hmap, hlt, hcl⟩ := ds.map_ok i c hc
        refine ⟨idx, hmap, by simp; omega, ?_⟩
        rw [List.getElem?_append_left (by rw [ds.len_eq]; exact hlt)]
        exact hcl }
  refine ⟨(ds', ds.steps.length), by simp [ds'], rfl, ?_, fun idx c hlt hcl => ?_⟩
  · dsimp only [ds']
    rw [List.getElem?_append_right (by rw [ds.len_eq])]
    simp [ds.len_eq]
  · dsimp only [ds']
    rw [List.getElem?_append_left (by rw [ds.len_eq]; exact hlt)]
    exact hcl

private def dagCompAppendDB {n : Nat} {cnf : CNF n} {db : List (Clause n)}
    (ds : DAGCompState cnf db) (c : Clause n) (idx : Nat) (hlt : idx < ds.steps.length)
    (hcl : ds.clauses[idx]? = some c) : DAGCompState cnf (db ++ [c]) where
  steps := ds.steps
  clauses := ds.clauses
  len_eq := ds.len_eq
  clauses_eq := ds.clauses_eq
  valid := ds.valid
  dbMap := ds.dbMap ++ [idx]
  map_len := by simp [ds.map_len]
  map_ok := fun i d hd => by
    by_cases hi : i < db.length
    · rw [List.getElem?_append_left hi] at hd
      obtain ⟨j, hmap, hjlt, hjcl⟩ := ds.map_ok i d hd
      exact ⟨j, by rw [List.getElem?_append_left (by rw [ds.map_len]; exact hi)]; exact hmap,
        hjlt, hjcl⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hd
      have hi_eq : i - db.length = 0 := by
        cases hsub : i - db.length with
        | zero => rfl
        | succ m => rw [hsub] at hd; simp at hd
      rw [hi_eq] at hd
      simp at hd
      subst hd
      refine ⟨idx, ?_, hlt, hcl⟩
      rw [List.getElem?_append_right (by rw [ds.map_len]; exact Nat.le_of_not_lt hi)]
      simp [ds.map_len, hi_eq]

private theorem initDAGCompStateAux {n : Nat} (cnf : CNF n) :
    ∀ (k : Nat), k ≤ cnf.length →
      ∃ ds : DAGCompState cnf (cnf.take k), ds.steps.length = k
  | 0, _ =>
      ⟨{ steps := [], clauses := [], len_eq := rfl, clauses_eq := rfl, valid := rfl,
         dbMap := [], map_len := rfl, map_ok := fun _ _ h => by simp at h }, rfl⟩
  | k + 1, hk => by
      obtain ⟨ds, hlen⟩ := initDAGCompStateAux cnf k (Nat.le_of_succ_le hk)
      have hvalid : (DAGResStep.axiomClause cnf[k]).isValid cnf ds.clauses = true := by
        dsimp only [DAGResStep.isValid]
        exact decide_eq_true (List.getElem_mem hk)
      let p := dagCompPush ds (.axiomClause cnf[k]) hvalid
      have hcl : p.val.1.clauses[p.val.2]? = some cnf[k] := p.property.2.2.1
      have hlt : p.val.2 < p.val.1.steps.length := by
        have := p.property.1; have := p.property.2.1; omega
      have htake : cnf.take (k + 1) = cnf.take k ++ [cnf[k]] := List.take_succ_eq_append_getElem hk
      rw [htake]
      exact ⟨dagCompAppendDB p.val.1 cnf[k] p.val.2 hlt hcl, by
        dsimp only [dagCompAppendDB]; rw [p.property.1, hlen]⟩

private theorem initDAGCompState {n : Nat} (cnf : CNF n) :
    ∃ ds : DAGCompState cnf cnf, ds.steps.length = cnf.length := by
  obtain ⟨ds, hlen⟩ := initDAGCompStateAux cnf cnf.length (Nat.le_refl _)
  refine ⟨{ steps := ds.steps
            clauses := ds.clauses
            len_eq := ds.len_eq
            clauses_eq := ds.clauses_eq
            valid := ds.valid
            dbMap := ds.dbMap
            map_len := by simpa using ds.map_len
            map_ok := fun i c hc => ds.map_ok i c (by simpa using hc) }, hlen⟩

private theorem memBool_iff' {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons y ys ih =>
      simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      exact ⟨fun h => h.elim Or.inl (fun hy => Or.inr (ih.mp hy)),
        fun h => h.elim Or.inl (fun hy => Or.inr (ih.mpr hy))⟩

private theorem resolveStep_to_dagStep {n : Nat} {cnf : CNF n} {cls : List (Clause n)}
    {i j : Nat} {cur rC nextC : Clause n} {targetLit : Lit n}
    (hi : cls[i]? = some cur) (hj : cls[j]? = some rC)
    (hok : resolveStepBool cur rC targetLit nextC = true) :
    ∃ s : DAGResStep n, s.isValid cnf cls = true ∧ s.clause = nextC := by
  rcases targetLit with ⟨v, sgn⟩
  cases sgn with
  | true =>
      simp only [resolveStepBool, litNeg, Bool.not_true, ↓reduceIte, Bool.and_eq_true,
        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, memBool_iff'] at hok
      obtain ⟨⟨⟨hneg, hpos⟩, hr_pos⟩, hcur_neg⟩ := hok
      refine ⟨.resolve v j i nextC, ?_, rfl⟩
      dsimp only [DAGResStep.isValid]
      rw [hj, hi]
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hpos, hneg⟩, hr_pos⟩, hcur_neg⟩
  | false =>
      simp only [resolveStepBool, litNeg, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, memBool_iff'] at hok
      obtain ⟨⟨⟨hneg, hpos⟩, hcur_pos⟩, hr_neg⟩ := hok
      refine ⟨.resolve v i j nextC, ?_, rfl⟩
      dsimp only [DAGResStep.isValid]
      rw [hi, hj]
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hneg, hpos⟩, hcur_pos⟩, hr_neg⟩

private theorem compileWalkChainComp {n : Nat} {cnf : CNF n} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)} {acts : List (Option (Clause n))} {cur res : Clause n}
      (ds : DAGCompState cnf db) (curIdx : Nat),
      curIdx < ds.steps.length →
      ds.clauses[curIdx]? = some cur →
      walkConflictChain db tr acts cur = some res →
      ∃ ds' : DAGCompState cnf db, ∃ resIdx : Nat,
        resIdx < ds'.steps.length ∧
        ds'.clauses[resIdx]? = some res ∧
        ds'.steps.length ≤ ds.steps.length + tr.length
  | tr, [], cur, res, ds, curIdx, hlt, hcl, hw => by
      cases tr <;> simp only [walkConflictChain] at hw <;> cases hw <;>
        exact ⟨ds, curIdx, hlt, hcl, Nat.le_add_right _ _⟩
  | [], _ :: _, _, _, _, _, _, _, hw => by cases hw
  | e :: rest, none :: as, cur, res, ds, curIdx, hlt, hcl, hw => by
      dsimp only [walkConflictChain] at hw
      cases hall : cur.all (fun lt => decide (lt.var ≠ e.entryLit.var)) with
      | false => rw [hall] at hw; simp at hw
      | true =>
          rw [hall] at hw; simp only [↓reduceIte] at hw
          obtain ⟨ds', rIdx, hrlt, hrcl, hlen⟩ := compileWalkChainComp ds curIdx hlt hcl hw
          exact ⟨ds', rIdx, hrlt, hrcl, by simp only [List.length_cons]; omega⟩
  | e :: rest, some nextC :: as, cur, res, ds, curIdx, hlt, hcl, hw => by
      dsimp only [walkConflictChain] at hw
      cases hr : e.reason? with
      | none => rw [hr] at hw; cases hw
      | some rIdx =>
          rw [hr] at hw; dsimp only at hw
          cases hg : db[rIdx]? with
          | none => rw [hg] at hw; cases hw
          | some rC =>
              rw [hg] at hw; dsimp only at hw
              cases hok : (resolveStepBool cur rC e.entryLit nextC &&
                  nextC.all (fun lt => decide (lt.var ≠ e.entryLit.var)) &&
                  Clause.falsifiedBy (trailAssign rest) nextC) with
              | false => rw [hok] at hw; simp at hw
              | true =>
                  rw [hok] at hw; simp only [↓reduceIte] at hw
                  simp only [Bool.and_eq_true] at hok
                  obtain ⟨dagRIdx, _, _, hdagRCl⟩ := ds.map_ok rIdx rC hg
                  obtain ⟨step, hstepV, hstepC⟩ := resolveStep_to_dagStep hcl hdagRCl hok.1.1
                  let p := dagCompPush ds step hstepV
                  have hp_cl : p.val.1.clauses[p.val.2]? = some nextC := by
                    rw [p.property.2.2.1, hstepC]
                  have hp_lt : p.val.2 < p.val.1.steps.length := by
                    have := p.property.1; have := p.property.2.1; omega
                  obtain ⟨ds', resIdx, hresLt, hresCl, hlen'⟩ :=
                    compileWalkChainComp p.val.1 p.val.2 hp_lt hp_cl hw
                  exact ⟨ds', resIdx, hresLt, hresCl, by
                    have := p.property.1; simp only [List.length_cons]; omega⟩

private theorem compileCDCLStepsConflicts {n : Nat} {cnf : CNF n} :
    ∀ (st : CDCLState n) (ds : DAGCompState cnf st.db) (steps : List (CDCLStep n)),
      trailWF st.db st.tr = true →
      cdclStepsValid st steps = true →
      ∃ ds' : DAGCompState cnf (cdclExec st steps).db,
        ds'.steps.length ≤ ds.steps.length + cdclConflictCount steps * (n + 1)
  | st, ds, [], _, _ => ⟨ds, Nat.le_add_right _ _⟩
  | st, ds, s :: ss, hwf, hv => by
      simp only [cdclStepsValid, Bool.and_eq_true] at hv
      have hwf' := trailWF_step hwf hv.1
      cases s with
      | decide l =>
          obtain ⟨ds', hlen'⟩ := compileCDCLStepsConflicts (CDCLStep.decide l |>.apply st) ds ss hwf' hv.2
          exact ⟨ds', by simpa [cdclConflictCount] using hlen'⟩
      | unitProp rIdx l =>
          obtain ⟨ds', hlen'⟩ :=
            compileCDCLStepsConflicts (CDCLStep.unitProp rIdx l |>.apply st) ds ss hwf' hv.2
          exact ⟨ds', by simpa [cdclConflictCount] using hlen'⟩
      | restart =>
          obtain ⟨ds', hlen'⟩ := compileCDCLStepsConflicts (CDCLStep.restart.apply st) ds ss hwf' hv.2
          exact ⟨ds', by simpa [cdclConflictCount] using hlen'⟩
      | learn1UIP startIdx actions learned assertLvl bjLevel =>
          dsimp only [CDCLStep.isValid] at hv
          cases hg : st.db[startIdx]? with
          | none => rw [hg] at hv; cases hv.1
          | some c₀ =>
              rw [hg] at hv
              simp only [Bool.and_eq_true, beq_iff_eq] at hv
              obtain ⟨dag0, _, _, hcl0⟩ := ds.map_ok startIdx c₀ hg
              have hwk : (DAGResStep.weaken dag0 (dedupLits c₀)).isValid cnf ds.clauses = true := by
                simp only [DAGResStep.isValid, hcl0, List.all_eq_true, decide_eq_true_eq]
                exact fun lt hlt => mem_dedupLits.mpr hlt
              let p1 := dagCompPush ds (.weaken dag0 (dedupLits c₀)) hwk
              have hp1_lt : p1.val.2 < p1.val.1.steps.length := by
                have := p1.property.1; have := p1.property.2.1; omega
              have hp1_cl : p1.val.1.clauses[p1.val.2]? = some (dedupLits c₀) := p1.property.2.2.1
              obtain ⟨ds2, resIdx, hresLt, hresCl, hlen2⟩ :=
                compileWalkChainComp p1.val.1 p1.val.2 hp1_lt hp1_cl hv.1.1.2
              have htr_le : st.tr.length ≤ n := trail_length_le_of_nodup (trailWF_nodup hwf)
              let ds3 : DAGCompState cnf (st.db ++ [learned]) :=
                dagCompAppendDB ds2 learned resIdx hresLt hresCl
              obtain ⟨ds', hlen'⟩ := compileCDCLStepsConflicts
                (CDCLStep.learn1UIP startIdx actions learned assertLvl bjLevel |>.apply st)
                ds3 ss hwf' hv.2
              refine ⟨ds', ?_⟩
              have hp1_len := p1.property.1
              dsimp only [ds3, dagCompAppendDB] at hlen'
              simp only [cdclConflictCount, Nat.add_mul, Nat.one_mul]
              omega
      | closeAtLevel0 startIdx actions =>
          dsimp only [CDCLStep.isValid] at hv
          cases hg : st.db[startIdx]? with
          | none => rw [hg] at hv; cases hv.1
          | some c₀ =>
              rw [hg] at hv
              simp only [Bool.and_eq_true, beq_iff_eq] at hv
              obtain ⟨dag0, _, _, hcl0⟩ := ds.map_ok startIdx c₀ hg
              have hwk : (DAGResStep.weaken dag0 (dedupLits c₀)).isValid cnf ds.clauses = true := by
                simp only [DAGResStep.isValid, hcl0, List.all_eq_true, decide_eq_true_eq]
                exact fun lt hlt => mem_dedupLits.mpr hlt
              let p1 := dagCompPush ds (.weaken dag0 (dedupLits c₀)) hwk
              have hp1_lt : p1.val.2 < p1.val.1.steps.length := by
                have := p1.property.1; have := p1.property.2.1; omega
              have hp1_cl : p1.val.1.clauses[p1.val.2]? = some (dedupLits c₀) := p1.property.2.2.1
              obtain ⟨ds2, resIdx, hresLt, hresCl, hlen2⟩ :=
                compileWalkChainComp p1.val.1 p1.val.2 hp1_lt hp1_cl hv.1.2
              have htr_le : st.tr.length ≤ n := trail_length_le_of_nodup (trailWF_nodup hwf)
              let ds3 : DAGCompState cnf (st.db ++ [[]]) :=
                dagCompAppendDB ds2 [] resIdx hresLt hresCl
              obtain ⟨ds', hlen'⟩ := compileCDCLStepsConflicts
                (CDCLStep.closeAtLevel0 startIdx actions |>.apply st)
                ds3 ss hwf' hv.2
              refine ⟨ds', ?_⟩
              have hp1_len := p1.property.1
              dsimp only [ds3, dagCompAppendDB] at hlen'
              simp only [cdclConflictCount, Nat.add_mul, Nat.one_mul]
              omega

/-- **Conflict-Bounded `CDCL → DAGRes` Translation (`cdclRefutation_to_dagRes_conflicts`):**
every `CDCLRefutation cnf` compiles constructively to a `DAGResProof cnf` whose size depends only
on the conflict count `cdclConflicts π`:
`δ.size ≤ cnf.length + 1 + cdclConflicts π * (n + 1)`. -/
theorem cdclRefutation_to_dagRes_conflicts {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf) :
    ∃ δ : DAGResProof cnf, δ.size ≤ cnf.length + 1 + cdclConflicts π * (n + 1) := by
  obtain ⟨ds0, hlen0⟩ := initDAGCompState cnf
  obtain ⟨ds1, hlen1⟩ := compileCDCLStepsConflicts { db := cnf, tr := [] } ds0 π.steps rfl π.valid
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp π.refuted
  obtain ⟨nilIdx, _, _, hcl⟩ := ds1.map_ok i [] hi
  have hweak : (DAGResStep.weaken nilIdx []).isValid cnf ds1.clauses = true := by
    dsimp only [DAGResStep.isValid]; rw [hcl]; rfl
  let p2 := dagCompPush ds1 (.weaken nilIdx []) hweak
  let ds2 := p2.val.1
  have hlen2 : ds2.steps.length = ds1.steps.length + 1 := p2.property.1
  have hne : ds2.steps ≠ [] := fun h => by
    have hz : ds2.steps.length = 0 := by rw [h]; rfl
    omega
  have hlast : (ds2.steps.getLast hne).clause = [] := by
    dsimp only [ds2, p2, dagCompPush] at hne ⊢
    simp [DAGResStep.clause]
  refine ⟨⟨ds2.steps, ds2.valid, hne, hlast⟩, ?_⟩
  dsimp only [DAGResProof.size, cdclConflicts]
  omega

/-! ## Section 3: `1-UIP`, `Last-UIP` Decision Learning, & Generic `AssertingLearningScheme` -/

/-- Constructive `Last-UIP` / current-level decision-literal conflict analyzer: resolves away every
propagated literal at level `L > 0` while at least one level-`L` literal remains, stopping at the
oldest UIP (the negated decision literal of level `L` on any quiescent-before-decision trail). -/
def extractLastUIPActions {n : Nat} (db : List (Clause n)) (L : Nat) :
    List (TrailEntry n) → Clause n → List (Option (Clause n)) × Clause n
  | [], cur => ([], cur)
  | e :: rest, cur =>
      if memBool (litNeg e.entryLit) cur then
        match e.reason? with
        | none => ([], cur)
        | some rIdx =>
            match db[rIdx]? with
            | none => ([], cur)
            | some rC =>
                let nextC := resolveOnVar cur rC e.entryLit.var
                if (nextC.filter (fun lt => decide (trailVarLevel rest lt.var = L))).isEmpty then
                  ([], cur)
                else
                  let res := extractLastUIPActions db L rest nextC
                  (some nextC :: res.1, res.2)
      else
        let res := extractLastUIPActions db L rest cur
        (none :: res.1, res.2)

private theorem trailWF_append_right' {n : Nat} {db : List (Clause n)} :
    ∀ {pref suf : List (TrailEntry n)}, trailWF db (pref ++ suf) = true → trailWF db suf = true
  | [], _, h => h
  | _ :: ps, _, h => trailWF_append_right' (pref := ps) (trailWF_tail h)

private theorem trailVarLevel_suffix_eq' {n : Nat} {db : List (Clause n)}
    {tr : List (TrailEntry n)} (hwf : trailWF db tr = true) :
    ∀ {pref suf : List (TrailEntry n)} {lt : Lit n},
      tr = pref ++ suf →
      lt.falsifiedBy (trailAssign suf) = true →
      trailVarLevel suf lt.var = trailVarLevel tr lt.var := by
  intro pref suf lt heq hlf
  obtain ⟨e, he, hl⟩ := mem_litNeg_of_falsifiedBy_trail hlf
  have hwf_suf : trailWF db suf = true := by
    rw [heq] at hwf; exact trailWF_append_right' hwf
  have he_tr : e ∈ tr := by rw [heq]; exact List.mem_append_right _ he
  have h1 := trailVarLevel_of_mem hwf_suf e he
  have h2 := trailVarLevel_of_mem hwf e he_tr
  rw [hl, litNeg_var] at h1 h2
  rw [h1, h2]

private theorem trailAssign_cons_ne' {n : Nat} (e : TrailEntry n) (rest : List (TrailEntry n))
    {v : Fin n} (hne : v ≠ e.entryLit.var) :
    trailAssign (e :: rest) v = trailAssign rest v :=
  assignSet_ne (trailAssign rest) hne e.entryLit.sign

private theorem falsifiedBy_tail_of_not_litNeg {n : Nat}
    {e : TrailEntry n} {rest : List (TrailEntry n)} {cur : Clause n}
    (hcf : Clause.falsifiedBy (trailAssign (e :: rest)) cur = true)
    (hnot : litNeg e.entryLit ∉ cur) :
    Clause.falsifiedBy (trailAssign rest) cur = true ∧
    cur.all (fun lt => decide (lt.var ≠ e.entryLit.var)) = true := by
  have hall_ne : ∀ lt ∈ cur, lt.var ≠ e.entryLit.var := by
    intro lt hlt hv
    have hf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt
    have hself : trailAssign (e :: rest) e.entryLit.var = some e.entryLit.sign :=
      assignSet_self (trailAssign rest) e.entryLit.var e.entryLit.sign
    rw [hv, hself] at hf
    have hlt_eq : lt = litNeg e.entryLit := by
      rcases lt with ⟨lv, ls⟩; rcases e with ⟨⟨ev, es⟩, _, _⟩
      dsimp only [litNeg] at hv hf ⊢; subst hv
      cases ls <;> cases es <;> simp at hf ⊢
    exact hnot (hlt_eq ▸ hlt)
  refine ⟨(Clause.falsifiedBy_iff (trailAssign rest) cur).mpr fun lt hlt => ?_,
    List.all_eq_true.mpr fun lt hlt => decide_eq_true (hall_ne lt hlt)⟩
  have hf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt
  rw [trailAssign_cons_ne' e rest (hall_ne lt hlt)] at hf
  exact hf

/-- Correctness of `extractLastUIPActions`: resolves all propagated entries at level `L > 0`
until reaching the unique decision literal of level `L`, yielding a valid `walkConflictChain`
and asserting clause at level `L`. -/
theorem extractLastUIPActions_valid {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    (hwf_tr : trailWF db tr = true) {L : Nat} (hL : 0 < L) :
    ∀ {pref suf : List (TrailEntry n)} {cur : Clause n},
      tr = pref ++ suf →
      cur.Nodup →
      Clause.falsifiedBy (trailAssign suf) cur = true →
      (∀ lt ∈ cur, trailVarLevel suf lt.var ≤ L) →
      1 ≤ (cur.filter (fun lt => decide (trailVarLevel suf lt.var = L))).length →
      let res := extractLastUIPActions db L suf cur
      walkConflictChain db suf res.1 cur = some res.2 ∧
      isAssertingClause tr L (maxBelowLevel tr L res.2) res.2 = true := by
  intro pref suf
  induction suf generalizing pref with
  | nil =>
      intro cur _ _ hcf _ hcnt
      exfalso
      have hnil : cur = [] := (Clause.falsifiedBy_emptyAssign_iff cur).mp hcf
      subst hnil; simp at hcnt
  | cons e rest ih =>
      intro cur heq hnd hcf hle hcnt
      have hwf_suf : trailWF db (e :: rest) = true := by
        rw [heq] at hwf_tr; exact trailWF_append_right' hwf_tr
      dsimp only [extractLastUIPActions]
      cases hmem : memBool (litNeg e.entryLit) cur with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : litNeg e.entryLit ∉ cur := fun hm => by
            have := memBool_iff'.mpr hm; rw [this] at hmem; cases hmem
          obtain ⟨hcf_r, hall_ne⟩ := falsifiedBy_tail_of_not_litNeg hcf hnot
          have hvar_eq : ∀ lt ∈ cur, trailVarLevel rest lt.var = trailVarLevel (e :: rest) lt.var := by
            intro lt hlt
            have hne := of_decide_eq_true ((List.all_eq_true.mp hall_ne) lt hlt)
            exact (trailVarLevel_cons_ne e rest hne.symm).symm
          have hle_r : ∀ lt ∈ cur, trailVarLevel rest lt.var ≤ L := fun lt hlt => by
            rw [hvar_eq lt hlt]; exact hle lt hlt
          have hfilt_eq : cur.filter (fun lt => decide (trailVarLevel rest lt.var = L)) =
              cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) := by
            clear hcnt hle hle_r hcf hcf_r hall_ne hnot hmem hwf_suf heq hnd
            induction cur with
            | nil => rfl
            | cons x xs ihc =>
                simp only [List.filter_cons, hvar_eq x List.mem_cons_self]
                rw [ihc (fun y hy => hvar_eq y (List.mem_cons_of_mem _ hy))]
          have hcnt_r : 1 ≤ (cur.filter (fun lt => decide (trailVarLevel rest lt.var = L))).length := by
            rw [hfilt_eq]; exact hcnt
          have hih := ih (pref := pref ++ [e]) (cur := cur)
            (by rw [heq, List.append_assoc, List.singleton_append]) hnd hcf_r hle_r hcnt_r
          refine ⟨?_, hih.2⟩
          simp only [walkConflictChain, hall_ne, ↓reduceIte]
          exact hih.1
      | true =>
          simp only [↓reduceIte]
          have hcur_mem : litNeg e.entryLit ∈ cur := memBool_iff'.mp hmem
          have he_lvl_le : e.level ≤ L := by
            have h1 := hle (litNeg e.entryLit) hcur_mem
            have h2 := trailVarLevel_of_mem hwf_suf e List.mem_cons_self
            rw [litNeg_var, h2] at h1; exact h1
          cases hr : e.reason? with
          | none =>
              -- e is a decision entry and litNeg e.entryLit ∈ cur.
              -- Every entry in rest has level < e.level ≤ L; since cur has ≥ 1 literal at level L,
              -- e.level MUST equal L and litNeg e.entryLit is the UNIQUE literal at level L!
              have hrest_lt : ∀ e' ∈ rest, e'.level < e.level := by
                simp only [trailWF, hr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf_suf
                exact hwf_suf.1.2.2
              have hother_lt : ∀ lt ∈ cur, lt ≠ litNeg e.entryLit →
                  trailVarLevel (e :: rest) lt.var < e.level := by
                intro lt hlt hne
                have hf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt
                have hv_ne : lt.var ≠ e.entryLit.var := fun hveq => by
                  have hself : trailAssign (e :: rest) e.entryLit.var = some e.entryLit.sign :=
                    assignSet_self (trailAssign rest) e.entryLit.var e.entryLit.sign
                  rw [hveq, hself] at hf
                  have hlt_eq : lt = litNeg e.entryLit := by
                    rcases lt with ⟨lv, ls⟩; rcases e with ⟨⟨ev, es⟩, _, _⟩
                    dsimp only [litNeg] at hveq hf ⊢; subst hveq
                    cases ls <;> cases es <;> simp at hf ⊢
                  exact hne hlt_eq
                rw [trailAssign_cons_ne' e rest hv_ne] at hf
                obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some hf
                have hlvl' := trailVarLevel_of_mem hwf_suf e' (List.mem_cons_of_mem _ he')
                rw [hl'] at hlvl'
                rw [hlvl']
                exact hrest_lt e' he'
              have he_eq_L : e.level = L := by
                have hex : ∃ lt ∈ cur, trailVarLevel (e :: rest) lt.var = L := by
                  cases hf : cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) with
                  | nil => rw [hf] at hcnt; simp at hcnt
                  | cons u _ =>
                      have hu : u ∈ cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) := by
                        rw [hf]; exact List.mem_cons_self
                      obtain ⟨h1, h2⟩ := List.mem_filter.mp hu
                      exact ⟨u, h1, of_decide_eq_true h2⟩
                obtain ⟨u, hu_m, hu_l⟩ := hex
                by_cases hue : u = litNeg e.entryLit
                · subst hue
                  have h2 := trailVarLevel_of_mem hwf_suf e List.mem_cons_self
                  rw [litNeg_var, h2] at hu_l; exact hu_l
                · have hlt := hother_lt u hu_m hue; omega
              have htr_eq : ∀ lt ∈ cur, trailVarLevel tr lt.var = trailVarLevel (e :: rest) lt.var :=
                fun lt hlt => (trailVarLevel_suffix_eq' hwf_tr heq
                  (beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt))).symm
              have hcur_tr_f : Clause.falsifiedBy (trailAssign tr) cur = true := by
                refine (Clause.falsifiedBy_iff (trailAssign tr) cur).mpr fun lt hlt => ?_
                have hlf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt)
                have hgen : ∀ (p : List (TrailEntry n)),
                    trailWF db (p ++ e :: rest) = true →
                    lt.falsifiedBy (trailAssign (e :: rest)) = true →
                    lt.falsifiedBy (trailAssign (p ++ e :: rest)) = true := by
                  intro p hp h1
                  induction p with
                  | nil => exact h1
                  | cons x xs ihp =>
                      have h2 := clause_falsifiedBy_cons hp (c := [lt]) (by
                        simp [Clause.falsifiedBy, ihp (trailWF_tail hp)])
                      simpa [Clause.falsifiedBy] using h2
                exact beq_iff_eq.mp (by rw [heq]; exact hgen pref (by rw [← heq]; exact hwf_tr) hlf)
              have hL_le_tr : L ≤ currentLevel tr := by
                rw [← he_eq_L]
                exact trailWF_le_currentLevel hwf_tr e (by rw [heq]; exact List.mem_append_right _ List.mem_cons_self)
              have hle_tr : ∀ lt ∈ cur, trailVarLevel tr lt.var ≤ L := fun lt hlt => by
                rw [htr_eq lt hlt]; exact hle lt hlt
              have hbj := maxBelowLevel_spec hL hle_tr
              have hfilt_len : (cur.filter (fun lt => decide (trailVarLevel tr lt.var = L))).length = 1 := by
                have hnd_f := hnd.filter (fun lt => decide (trailVarLevel tr lt.var = L))
                have he_in : litNeg e.entryLit ∈
                    cur.filter (fun lt => decide (trailVarLevel tr lt.var = L)) := by
                  refine List.mem_filter.mpr ⟨hcur_mem, decide_eq_true ?_⟩
                  rw [htr_eq _ hcur_mem, litNeg_var, trailVarLevel_of_mem hwf_suf e List.mem_cons_self, he_eq_L]
                have hall_eq : ∀ x ∈ cur.filter (fun lt => decide (trailVarLevel tr lt.var = L)),
                    x = litNeg e.entryLit := by
                  intro x hx
                  obtain ⟨hxm, hxl⟩ := List.mem_filter.mp hx
                  have hxl' := of_decide_eq_true hxl
                  rw [htr_eq x hxm] at hxl'
                  by_contra hne
                  have hlt := hother_lt x hxm hne
                  omega
                cases hf : cur.filter (fun lt => decide (trailVarLevel tr lt.var = L)) with
                | nil => rw [hf] at he_in; cases he_in
                | cons a rs =>
                    cases rs with
                    | nil => rfl
                    | cons b bs =>
                        exfalso
                        rw [hf] at hnd_f
                        have ha := hall_eq a (by rw [hf]; exact List.mem_cons_self)
                        have hb := hall_eq b (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                        exact (List.nodup_cons.mp hnd_f).1 (by rw [ha, ← hb]; exact List.mem_cons_self)
              refine ⟨rfl, ?_⟩
              rw [isAssertingClause_iff]
              refine ⟨hL, hL_le_tr, hbj.1, hcur_tr_f, hfilt_len, fun lt hlt => ?_⟩
              by_cases hEq : trailVarLevel tr lt.var = L
              · exact Or.inl hEq
              · exact Or.inr (hbj.2 lt hlt hEq)
          | some rIdx =>
              have hunit : isUnitReason db rest e.entryLit rIdx = true := by
                simp only [trailWF, hr, Bool.and_eq_true] at hwf_suf
                exact hwf_suf.1.2.2
              cases hget : db[rIdx]? with
              | none => dsimp only [isUnitReason] at hunit; rw [hget] at hunit; cases hunit
              | some rC =>
                  dsimp only
                  have hstep := resolveOnVar_step_valid hwf_suf hcf hget hunit hcur_mem
                  let nextC := resolveOnVar cur rC e.entryLit.var
                  have hnd_next : nextC.Nodup := nodup_resolveOnVar cur rC e.entryLit.var
                  have hle_next : ∀ lt ∈ nextC, trailVarLevel rest lt.var ≤ L := by
                    intro lt _
                    have he_cur : e.level = currentLevel rest := by
                      simp only [trailWF, hr, Bool.and_eq_true, decide_eq_true_eq] at hwf_suf
                      exact hwf_suf.1.2.1.1
                    have hle_r := trailVarLevel_le_currentLevel (trailWF_tail hwf_suf) lt.var
                    omega
                  rw [hget]; dsimp only
                  cases hemp : ((resolveOnVar cur rC e.entryLit.var).filter
                      (fun lt => decide (trailVarLevel rest lt.var = L))).isEmpty with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hcnt_next :
                          1 ≤ (nextC.filter (fun lt => decide (trailVarLevel rest lt.var = L))).length := by
                        cases hf : nextC.filter (fun lt => decide (trailVarLevel rest lt.var = L)) with
                        | nil => rw [hf] at hemp; simp at hemp
                        | cons _ _ => simp
                      have hih := ih (pref := pref ++ [e]) (cur := nextC)
                        (by rw [heq, List.append_assoc, List.singleton_append])
                        hnd_next hstep.2.2 hle_next hcnt_next
                      refine ⟨?_, hih.2⟩
                      dsimp only [walkConflictChain]
                      rw [hr]; dsimp only; rw [hget]; dsimp only
                      simp only [hstep.1, hstep.2.1, hstep.2.2, Bool.and_self, ↓reduceIte]
                      exact hih.1
                  | true =>
                      simp only [↓reduceIte]
                      -- Every literal of cur at level L MUST be litNeg e.entryLit (since any other
                      -- literal of cur at level L has var ≠ e.entryLit.var and would lie in nextC!).
                      have hnone_rest : ∀ lt ∈ nextC, trailVarLevel rest lt.var ≠ L := by
                        intro lt hlt hl
                        have hmem_f : lt ∈ nextC.filter (fun q => decide (trailVarLevel rest q.var = L)) :=
                          List.mem_filter.mpr ⟨hlt, decide_eq_true hl⟩
                        cases hf : nextC.filter (fun q => decide (trailVarLevel rest q.var = L)) with
                        | nil => rw [hf] at hmem_f; cases hmem_f
                        | cons _ _ => rw [hf] at hemp; simp at hemp
                      have huniq_cur : ∀ lt ∈ cur, trailVarLevel (e :: rest) lt.var = L →
                          lt = litNeg e.entryLit := by
                        intro lt hlt hl
                        by_cases hv : lt.var = e.entryLit.var
                        · have hf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt
                          have hself : trailAssign (e :: rest) e.entryLit.var = some e.entryLit.sign :=
                            assignSet_self (trailAssign rest) e.entryLit.var e.entryLit.sign
                          rw [hv, hself] at hf
                          rcases lt with ⟨lv, ls⟩; rcases e with ⟨⟨ev, es⟩, _, _⟩
                          dsimp only [litNeg] at hv hf ⊢; subst hv
                          cases ls <;> cases es <;> simp at hf ⊢
                        · exfalso
                          have hmem_n : lt ∈ nextC := mem_resolveOnVar.mpr ⟨Or.inl hlt, hv⟩
                          have hl_r : trailVarLevel rest lt.var = L := by
                            rw [← trailVarLevel_cons_ne e rest (Ne.symm hv)]; exact hl
                          exact hnone_rest lt hmem_n hl_r
                      have he_eq_L : e.level = L := by
                        cases hf : cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) with
                        | nil => rw [hf] at hcnt; simp at hcnt
                        | cons u _ =>
                            have hu : u ∈ cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) := by
                              rw [hf]; exact List.mem_cons_self
                            obtain ⟨h1, h2⟩ := List.mem_filter.mp hu
                            have hue := huniq_cur u h1 (of_decide_eq_true h2)
                            subst hue
                            have h3 := trailVarLevel_of_mem hwf_suf e List.mem_cons_self
                            rw [litNeg_var, h3] at h2
                            exact of_decide_eq_true h2
                      have htr_eq : ∀ lt ∈ cur, trailVarLevel tr lt.var = trailVarLevel (e :: rest) lt.var :=
                        fun lt hlt => (trailVarLevel_suffix_eq' hwf_tr heq
                          (beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt))).symm
                      have hcur_tr_f : Clause.falsifiedBy (trailAssign tr) cur = true := by
                        refine (Clause.falsifiedBy_iff (trailAssign tr) cur).mpr fun lt hlt => ?_
                        have hlf := beq_iff_eq.mpr
                          ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt)
                        have hgen : ∀ (p : List (TrailEntry n)),
                            trailWF db (p ++ e :: rest) = true →
                            lt.falsifiedBy (trailAssign (e :: rest)) = true →
                            lt.falsifiedBy (trailAssign (p ++ e :: rest)) = true := by
                          intro p hp h1
                          induction p with
                          | nil => exact h1
                          | cons x xs ihp =>
                              have h2 := clause_falsifiedBy_cons hp (c := [lt]) (by
                                simp [Clause.falsifiedBy, ihp (trailWF_tail hp)])
                              simpa [Clause.falsifiedBy] using h2
                        exact beq_iff_eq.mp (by rw [heq]; exact hgen pref (by rw [← heq]; exact hwf_tr) hlf)
                      have hL_le_tr : L ≤ currentLevel tr := by
                        rw [← he_eq_L]
                        exact trailWF_le_currentLevel hwf_tr e
                          (by rw [heq]; exact List.mem_append_right _ List.mem_cons_self)
                      have hle_tr : ∀ lt ∈ cur, trailVarLevel tr lt.var ≤ L := fun lt hlt => by
                        rw [htr_eq lt hlt]; exact hle lt hlt
                      have hbj := maxBelowLevel_spec hL hle_tr
                      have hfilt_len : (cur.filter (fun lt => decide (trailVarLevel tr lt.var = L))).length = 1 := by
                        have hnd_f := hnd.filter (fun lt => decide (trailVarLevel tr lt.var = L))
                        have he_in : litNeg e.entryLit ∈
                            cur.filter (fun lt => decide (trailVarLevel tr lt.var = L)) := by
                          refine List.mem_filter.mpr ⟨hcur_mem, decide_eq_true ?_⟩
                          rw [htr_eq _ hcur_mem, litNeg_var, trailVarLevel_of_mem hwf_suf e List.mem_cons_self, he_eq_L]
                        have hall_eq : ∀ x ∈ cur.filter (fun lt => decide (trailVarLevel tr lt.var = L)),
                            x = litNeg e.entryLit := by
                          intro x hx
                          obtain ⟨hxm, hxl⟩ := List.mem_filter.mp hx
                          have hxl' := of_decide_eq_true hxl
                          rw [htr_eq x hxm] at hxl'
                          exact huniq_cur x hxm hxl'
                        cases hf : cur.filter (fun lt => decide (trailVarLevel tr lt.var = L)) with
                        | nil => rw [hf] at he_in; cases he_in
                        | cons a rs =>
                            cases rs with
                            | nil => rfl
                            | cons b bs =>
                                exfalso
                                rw [hf] at hnd_f
                                have ha := hall_eq a (by rw [hf]; exact List.mem_cons_self)
                                have hb := hall_eq b (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                                exact (List.nodup_cons.mp hnd_f).1 (by rw [ha, ← hb]; exact List.mem_cons_self)
                      refine ⟨rfl, ?_⟩
                      rw [isAssertingClause_iff]
                      refine ⟨hL, hL_le_tr, hbj.1, hcur_tr_f, hfilt_len, fun lt hlt => ?_⟩
                      by_cases hEq : trailVarLevel tr lt.var = L
                      · exact Or.inl hEq
                      · exact Or.inr (hbj.2 lt hlt hEq)

/-- Generic conflict-analysis interface for any asserting CDCL learning scheme (such as `1-UIP`
or `Last-UIP` decision-literal learning): given a valid conflict `(db, tr, cIdx)`, emits either a
valid `closeAtLevel0` step (learning `[]`) or a valid `learn1UIP` asserting step. -/
structure AssertingLearningScheme (n : Nat) where
  -- Conflict analyzer returning a `learn1UIP` or `closeAtLevel0` step.
  analyze : List (Clause n) → List (TrailEntry n) → Nat → CDCLStep n
  -- Extracted learned clause (`[]` for `closeAtLevel0`).
  learnedClause : List (Clause n) → List (TrailEntry n) → Nat → Clause n
  -- Specification on every well-formed trail with a falsified conflict clause `db[cIdx]`.
  spec : ∀ (db : List (Clause n)) (tr : List (TrailEntry n)) (cIdx : Nat) (c₀ : Clause n),
    trailWF db tr = true →
    db[cIdx]? = some c₀ →
    Clause.falsifiedBy (trailAssign tr) c₀ = true →
    let step := analyze db tr cIdx
    let D := learnedClause db tr cIdx
    step.isValid { db := db, tr := tr } = true ∧
    (step.apply { db := db, tr := tr }).db = db ++ [D] ∧
    cdclConflictCount [step] = 1 ∧
    (D = [] ∨ ∃ assertLvl bjLevel, isAssertingClause tr assertLvl bjLevel D = true)

/-- Concrete **`1-UIP` Asserting Learning Scheme (`firstUIPScheme`)** backed by
`CDCLAssertingLearningCore.extract1UIPActions` and `extractEmptyLevel0Actions`. -/
def firstUIPScheme (n : Nat) : AssertingLearningScheme n where
  analyze := fun db tr cIdx =>
    let c₀ := dedupLits (db.getD cIdx [])
    let L := maxLitLevel tr c₀
    if L = 0 then
      .closeAtLevel0 cIdx (extractEmptyLevel0Actions db tr c₀).1
    else
      let res := extract1UIPActions db L tr c₀
      .learn1UIP cIdx res.1 res.2 L (maxBelowLevel tr L res.2)
  learnedClause := fun db tr cIdx =>
    let c₀ := dedupLits (db.getD cIdx [])
    let L := maxLitLevel tr c₀
    if L = 0 then []
    else (extract1UIPActions db L tr c₀).2
  spec := fun db tr cIdx c₀ hwf hget hcf => by
    have hgetD : db.getD cIdx [] = c₀ := by simp [hget]
    have hded_f : Clause.falsifiedBy (trailAssign tr) (dedupLits c₀) = true :=
      (Clause.falsifiedBy_iff _ _).mpr fun lt hlt =>
        (Clause.falsifiedBy_iff _ _).mp hcf lt (mem_dedupLits.mp hlt)
    dsimp only
    rw [hgetD]
    by_cases hL0 : maxLitLevel tr (dedupLits c₀) = 0
    · simp only [hL0, ↓reduceIte]
      have hzero : ∀ lt ∈ dedupLits c₀, trailVarLevel tr lt.var = 0 := fun lt hlt => by
        have hle := trailVarLevel_le_maxLitLevel (tr := tr) hlt; omega
      have h0 := extractEmptyLevel0Actions_valid hwf (pref := []) rfl hded_f hzero
      refine ⟨?_, rfl, rfl, Or.inl trivial⟩
      dsimp only [CDCLStep.isValid]; rw [hget]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hcf, h0.1⟩
    · simp only [hL0, ↓reduceIte]
      have hLpos : 0 < maxLitLevel tr (dedupLits c₀) := Nat.pos_of_ne_zero hL0
      obtain ⟨u, hu_mem, hu_lvl⟩ := exists_lit_at_maxLitLevel hLpos
      have hcnt : 1 ≤ ((dedupLits c₀).filter
          (fun lt => decide (trailVarLevel tr lt.var = maxLitLevel tr (dedupLits c₀)))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hu_mem, decide_eq_true hu_lvl⟩)
      have h1 := extract1UIPActions_valid hwf hLpos (pref := []) rfl (nodup_dedupLits c₀)
        hded_f (fun lt hlt => trailVarLevel_le_maxLitLevel hlt) hcnt
      refine ⟨?_, rfl, rfl, Or.inr ⟨maxLitLevel tr (dedupLits c₀),
        maxBelowLevel tr (maxLitLevel tr (dedupLits c₀)) _, h1.2⟩⟩
      dsimp only [CDCLStep.isValid]; rw [hget]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hcf, h1.1⟩, h1.2⟩

/-- Concrete **`Last-UIP` / Decision-Scheme Learning (`lastUIPDecisionScheme`)** backed by
`extractLastUIPActions` and `extractEmptyLevel0Actions`. -/
def lastUIPDecisionScheme (n : Nat) : AssertingLearningScheme n where
  analyze := fun db tr cIdx =>
    let c₀ := dedupLits (db.getD cIdx [])
    let L := maxLitLevel tr c₀
    if L = 0 then
      .closeAtLevel0 cIdx (extractEmptyLevel0Actions db tr c₀).1
    else
      let res := extractLastUIPActions db L tr c₀
      .learn1UIP cIdx res.1 res.2 L (maxBelowLevel tr L res.2)
  learnedClause := fun db tr cIdx =>
    let c₀ := dedupLits (db.getD cIdx [])
    let L := maxLitLevel tr c₀
    if L = 0 then []
    else (extractLastUIPActions db L tr c₀).2
  spec := fun db tr cIdx c₀ hwf hget hcf => by
    have hgetD : db.getD cIdx [] = c₀ := by simp [hget]
    have hded_f : Clause.falsifiedBy (trailAssign tr) (dedupLits c₀) = true :=
      (Clause.falsifiedBy_iff _ _).mpr fun lt hlt =>
        (Clause.falsifiedBy_iff _ _).mp hcf lt (mem_dedupLits.mp hlt)
    dsimp only
    rw [hgetD]
    by_cases hL0 : maxLitLevel tr (dedupLits c₀) = 0
    · simp only [hL0, ↓reduceIte]
      have hzero : ∀ lt ∈ dedupLits c₀, trailVarLevel tr lt.var = 0 := fun lt hlt => by
        have hle := trailVarLevel_le_maxLitLevel (tr := tr) hlt; omega
      have h0 := extractEmptyLevel0Actions_valid hwf (pref := []) rfl hded_f hzero
      refine ⟨?_, rfl, rfl, Or.inl trivial⟩
      dsimp only [CDCLStep.isValid]; rw [hget]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hcf, h0.1⟩
    · simp only [hL0, ↓reduceIte]
      have hLpos : 0 < maxLitLevel tr (dedupLits c₀) := Nat.pos_of_ne_zero hL0
      obtain ⟨u, hu_mem, hu_lvl⟩ := exists_lit_at_maxLitLevel hLpos
      have hcnt : 1 ≤ ((dedupLits c₀).filter
          (fun lt => decide (trailVarLevel tr lt.var = maxLitLevel tr (dedupLits c₀)))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hu_mem, decide_eq_true hu_lvl⟩)
      have h1 := extractLastUIPActions_valid hwf hLpos (pref := []) rfl (nodup_dedupLits c₀)
        hded_f (fun lt hlt => trailVarLevel_le_maxLitLevel hlt) hcnt
      refine ⟨?_, rfl, rfl, Or.inr ⟨maxLitLevel tr (dedupLits c₀),
        maxBelowLevel tr (maxLitLevel tr (dedupLits c₀)) _, h1.2⟩⟩
      dsimp only [CDCLStep.isValid]; rw [hget]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hcf, h1.1⟩, h1.2⟩

/-! ## Section 4: Public UP-Closure Specs, RUP Absorption (`IsAbsorbed`), & `1`-Empowering -/

private theorem findUnitLitInAssign_some' {n : Nat} {ρ : PartialAssign n} {c : Clause n} :
    ∀ {rem : Clause n} {lt : Lit n},
      (∀ p ∈ rem, p ∈ c) →
      findUnitLitInAssign? ρ c rem = some lt →
      lt ∈ c ∧ ρ lt.var = none ∧ ∀ p ∈ c, p ≠ lt → p.falsifiedBy ρ = true
  | [], _, _, h => by cases h
  | x :: xs, lt, hsub, h => by
      dsimp only [findUnitLitInAssign?] at h
      cases hxv : ρ x.var with
      | some _ =>
          rw [hxv] at h
          exact findUnitLitInAssign_some' (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) h
      | none =>
          rw [hxv] at h
          cases hall : c.all (fun p => decide (p = x) || p.falsifiedBy ρ) with
          | true =>
              rw [hall] at h; cases h
              refine ⟨hsub x List.mem_cons_self, hxv, fun p hp hne => ?_⟩
              have hpx := (List.all_eq_true.mp hall) p hp
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hpx
              exact hpx.elim (fun heq => absurd heq hne) id
          | false =>
              rw [hall] at h
              exact findUnitLitInAssign_some' (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) h

private theorem findUnitLitInAssign_none' {n : Nat} {ρ : PartialAssign n} {c : Clause n} :
    ∀ {rem : Clause n},
      findUnitLitInAssign? ρ c rem = none →
      ∀ lt ∈ rem, ρ lt.var = none → ∃ p ∈ c, p ≠ lt ∧ p.falsifiedBy ρ = false
  | [], _, _, h, _ => by cases h
  | x :: xs, h, lt, hlt, hnone => by
      dsimp only [findUnitLitInAssign?] at h
      rcases List.mem_cons.mp hlt with heq | hmem
      · subst heq
        rw [hnone] at h
        cases hall : c.all (fun p => decide (p = lt) || p.falsifiedBy ρ) with
        | true => rw [hall] at h; simp at h
        | false =>
            have hex : ∃ p ∈ c, (decide (p = lt) || p.falsifiedBy ρ) = false := by
              by_contra hno
              have ht : c.all (fun p => decide (p = lt) || p.falsifiedBy ρ) = true :=
                List.all_eq_true.mpr fun p hp => by
                  cases hb : (decide (p = lt) || p.falsifiedBy ρ) with
                  | true => rfl
                  | false => exfalso; exact hno ⟨p, hp, hb⟩
              rw [ht] at hall; cases hall
            obtain ⟨p, hp, hpf⟩ := hex
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpf
            exact ⟨p, hp, hpf.1, hpf.2⟩
      · cases hxv : ρ x.var with
        | some _ => rw [hxv] at h; exact findUnitLitInAssign_none' h lt hmem hnone
        | none =>
            rw [hxv] at h
            cases hall : c.all (fun p => decide (p = x) || p.falsifiedBy ρ) with
            | true => rw [hall] at h; simp at h
            | false =>
                rw [hall] at h
                exact findUnitLitInAssign_none' h lt hmem hnone

private theorem findUnitAssign_some' {n : Nat} :
    ∀ {db : List (Clause n)} {ρ : PartialAssign n} {lt : Lit n},
      findUnitAssign? db ρ = some lt →
      ∃ c ∈ db, lt ∈ c ∧ ρ lt.var = none ∧ ∀ p ∈ c, p ≠ lt → p.falsifiedBy ρ = true
  | [], _, _, h => by cases h
  | c :: cs, ρ, lt, h => by
      dsimp only [findUnitAssign?] at h
      cases hf : findUnitLitInAssign? ρ c c with
      | some x =>
          rw [hf] at h; cases h
          obtain ⟨h1, h2, h3⟩ := findUnitLitInAssign_some' (fun _ hp => hp) hf
          exact ⟨c, List.mem_cons_self, h1, h2, h3⟩
      | none =>
          rw [hf] at h
          obtain ⟨d, hd, h1, h2, h3⟩ := findUnitAssign_some' h
          exact ⟨d, List.mem_cons_of_mem _ hd, h1, h2, h3⟩

private theorem findUnitAssign_none' {n : Nat} :
    ∀ {db : List (Clause n)} {ρ : PartialAssign n},
      findUnitAssign? db ρ = none →
      ∀ c ∈ db, ∀ lt ∈ c, ρ lt.var = none → ∃ p ∈ c, p ≠ lt ∧ p.falsifiedBy ρ = false
  | [], _, _, _, hc, _, _, _ => by cases hc
  | c :: cs, ρ, h, d, hd, lt, hlt, hnone => by
      dsimp only [findUnitAssign?] at h
      cases hf : findUnitLitInAssign? ρ c c with
      | some _ => rw [hf] at h; cases h
      | none =>
          rw [hf] at h
          rcases List.mem_cons.mp hd with heq | hmem
          · subst heq; exact findUnitLitInAssign_none' hf lt hlt hnone
          · exact findUnitAssign_none' h d hmem lt hlt hnone

private theorem assignSub_assignSet_of_none' {n : Nat} {ρ : PartialAssign n}
    {v : Fin n} {b : Bool} (hnone : ρ v = none) : AssignSub ρ (assignSet ρ v b) := by
  intro w bw hw
  by_cases hvw : w = v
  · subst hvw; rw [hnone] at hw; cases hw
  · rw [assignSet_ne _ hvw]; exact hw

private theorem lit_falsifiedBy_of_sub' {n : Nat} {ρ₁ ρ₂ : PartialAssign n} {p : Lit n}
    (hsub : AssignSub ρ₁ ρ₂) (hf : p.falsifiedBy ρ₁ = true) : p.falsifiedBy ρ₂ = true := by
  dsimp only [Lit.falsifiedBy] at hf ⊢
  exact beq_iff_eq.mpr (hsub p.var (!p.sign) (beq_iff_eq.mp hf))

/-- Public soundness and leastness theorem for `upCloseAssign`. -/
theorem upCloseAssign_sound_least_pub {n : Nat} {db : List (Clause n)} :
    ∀ (fuel : Nat) {ρ₀ ρTarget : PartialAssign n},
      AssignSub ρ₀ ρTarget →
      IsUPQuiescentAssign db ρTarget →
      n < countAssigned ρ₀ + fuel →
      ∃ ρ', upCloseAssign db fuel ρ₀ = some ρ' ∧
        AssignSub ρ₀ ρ' ∧ AssignSub ρ' ρTarget ∧ IsUPQuiescentAssign db ρ'
  | 0, ρ₀, _, _, _, hcnt => by have := countAssigned_le ρ₀; omega
  | fuel + 1, ρ₀, ρTarget, hsub, hq, hcnt => by
      have hno_conf : db.any (fun c => Clause.falsifiedBy ρ₀ c) = false := by
        cases h : db.any (fun c => Clause.falsifiedBy ρ₀ c) with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨c, hc, hcf⟩ := List.any_eq_true.mp h
            have hc' := Clause.falsifiedBy_of_sub hsub hcf
            rw [hq.1 c hc] at hc'; cases hc'
      dsimp only [upCloseAssign]
      rw [hno_conf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfu : findUnitAssign? db ρ₀ with
      | none =>
          refine ⟨ρ₀, rfl, assignSub_refl ρ₀, hsub, fun c hc => ?_, findUnitAssign_none' hfu⟩
          cases hf : Clause.falsifiedBy ρ₀ c with
          | false => rfl
          | true =>
              exfalso
              have hany : db.any (fun d => Clause.falsifiedBy ρ₀ d) = true :=
                List.any_eq_true.mpr ⟨c, hc, hf⟩
              rw [hany] at hno_conf; cases hno_conf
      | some lt =>
          obtain ⟨c, hc, hlt, hnone, hall⟩ := findUnitAssign_some' hfu
          have hallT : ∀ p ∈ c, p ≠ lt → p.falsifiedBy ρTarget = true := fun p hp hne =>
            lit_falsifiedBy_of_sub' hsub (hall p hp hne)
          have hrhoT : ρTarget lt.var = some lt.sign := by
            cases hrv : ρTarget lt.var with
            | none =>
                obtain ⟨p, hp, hne, hnf⟩ := hq.2 c hc lt hlt hrv
                rw [hallT p hp hne] at hnf; cases hnf
            | some b =>
                cases hsb : b == lt.sign with
                | true => rw [beq_iff_eq.mp hsb]
                | false =>
                    exfalso
                    have hfl : lt.falsifiedBy ρTarget = true := by
                      dsimp only [Lit.falsifiedBy]; rw [hrv]
                      cases b <;> cases hs : lt.sign <;> simp [hs] at hsb ⊢
                    have hcf : Clause.falsifiedBy ρTarget c = true :=
                      (Clause.falsifiedBy_iff ρTarget c).mpr fun p hp => by
                        by_cases hpe : p = lt
                        · rw [hpe]; exact beq_iff_eq.mp hfl
                        · exact beq_iff_eq.mp (hallT p hp hpe)
                    rw [hq.1 c hc] at hcf; cases hcf
          have hsub_step := assignSub_assignSet_of_none' (b := lt.sign) hnone
          have hsub_tgt : AssignSub (assignSet ρ₀ lt.var lt.sign) ρTarget := by
            intro w bw hw
            by_cases hwv : w = lt.var
            · subst hwv; rw [assignSet_self] at hw; cases hw; exact hrhoT
            · rw [assignSet_ne _ hwv] at hw; exact hsub w bw hw
          have hinc := countAssigned_lt_of_witness hsub_step hnone (assignSet_self ρ₀ lt.var lt.sign)
          obtain ⟨ρ', hup', h1', h2', hq'⟩ :=
            upCloseAssign_sound_least_pub fuel hsub_tgt hq (by omega)
          exact ⟨ρ', hup', assignSub_trans hsub_step h1', h2', hq'⟩

/-- Public specification when `upCloseAssign` returns `some ρ'`. -/
theorem upCloseAssign_some_spec_pub {n : Nat} {db : List (Clause n)} :
    ∀ (fuel : Nat) {ρ₀ ρ' : PartialAssign n},
      upCloseAssign db fuel ρ₀ = some ρ' →
      n < countAssigned ρ₀ + fuel →
      AssignSub ρ₀ ρ' ∧ IsUPQuiescentAssign db ρ'
  | 0, ρ₀, _, _, hcnt => by have := countAssigned_le ρ₀; omega
  | fuel + 1, ρ₀, ρ', h, hcnt => by
      dsimp only [upCloseAssign] at h
      by_cases hconf : db.any (fun c => Clause.falsifiedBy ρ₀ c) = true
      · simp only [hconf, ↓reduceIte] at h; cases h
      · have hconff : db.any (fun c => Clause.falsifiedBy ρ₀ c) = false := Bool.eq_false_iff.mpr hconf
        simp only [hconff, Bool.false_eq_true, ↓reduceIte] at h
        cases hfu : findUnitAssign? db ρ₀ with
        | none =>
            rw [hfu] at h; cases h
            refine ⟨assignSub_refl ρ₀, fun c hc => ?_, findUnitAssign_none' hfu⟩
            cases hf : Clause.falsifiedBy ρ₀ c with
            | false => rfl
            | true =>
                exfalso
                have hany : db.any (fun d => Clause.falsifiedBy ρ₀ d) = true :=
                  List.any_eq_true.mpr ⟨c, hc, hf⟩
                rw [hany] at hconff; cases hconff
        | some lt =>
            rw [hfu] at h
            obtain ⟨_, _, _, hnone, _⟩ := findUnitAssign_some' hfu
            have hstep := assignSub_assignSet_of_none' (b := lt.sign) hnone
            have hinc := countAssigned_lt_of_witness hstep hnone (assignSet_self ρ₀ lt.var lt.sign)
            obtain ⟨hsub, hq⟩ := upCloseAssign_some_spec_pub fuel h (by omega)
            exact ⟨assignSub_trans hstep hsub, hq⟩

/-- Every literal in a variable-distinct list `ls` is falsified by `seedAssign ls`. -/
theorem seedAssign_falsifies_of_nodup_vars {n : Nat} :
    ∀ {ls : List (Lit n)}, (ls.map Lit.var).Nodup →
      ∀ l ∈ ls, l.falsifiedBy (seedAssign ls) = true
  | [], _, _, h => by cases h
  | x :: xs, hnd, l, hl => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hl with heq | hmem
      · subst heq
        dsimp only [Lit.falsifiedBy, seedAssign]
        rw [assignSet_self]; exact beq_self_eq_true _
      · have hne : l.var ≠ x.var := fun heq => hnd.1 (List.mem_map.mpr ⟨l, hmem, heq⟩)
        dsimp only [Lit.falsifiedBy, seedAssign]
        rw [assignSet_ne _ hne]
        exact seedAssign_falsifies_of_nodup_vars hnd.2 l hmem

/-- If `ρ` falsifies every literal in `ls`, then `AssignSub (seedAssign ls) ρ`. -/
theorem seedAssign_sub_pub {n : Nat} {ρ : PartialAssign n} :
    ∀ {ls : List (Lit n)}, (∀ l ∈ ls, l.falsifiedBy ρ = true) → AssignSub (seedAssign ls) ρ
  | [], _, _, _, h => by simp [seedAssign, emptyAssign] at h
  | l :: ls, hf, v, b, hv => by
      dsimp only [seedAssign] at hv
      by_cases hvw : v = l.var
      · subst hvw; rw [assignSet_self] at hv; cases hv
        exact beq_iff_eq.mp (hf l List.mem_cons_self)
      · rw [assignSet_ne _ hvw] at hv
        exact seedAssign_sub_pub (fun x hx => hf x (List.mem_cons_of_mem _ hx)) v b hv

/-- **Reverse Unit Propagation (`RUP`) / AFT Absorption (`IsAbsorbed db C`):**
no UP-quiescent partial assignment for `db` falsifies `C`. -/
def IsAbsorbed {n : Nat} (db : List (Clause n)) (C : Clause n) : Prop :=
  ∀ ρ : PartialAssign n, IsUPQuiescentAssign db ρ → Clause.falsifiedBy ρ C = false

/-- Monotonicity of `IsAbsorbed` under database growth (`db ⊆ db'`). -/
theorem isAbsorbed_mono {n : Nat} {db db' : List (Clause n)}
    (hsub : ∀ c ∈ db, c ∈ db') {C : Clause n} (ha : IsAbsorbed db C) :
    IsAbsorbed db' C :=
  fun ρ hq => ha ρ (isUPQuiescentAssign_mono hsub hq)

/-- Strong absorption (`UPAbsorbed`) implies RUP absorption (`IsAbsorbed`). -/
theorem isAbsorbed_of_upAbsorbed {n : Nat} {db : List (Clause n)} {C : Clause n}
    (ha : UPAbsorbed db C) : IsAbsorbed db C := ha.1

/-- Any resolvent of two strongly absorbed (`UPAbsorbed`) clauses is immediately `IsAbsorbed` (RUP). -/
theorem isAbsorbed_of_resolve {n : Nat} {db : List (Clause n)} {v : Fin n}
    {c₁ c₂ C : Clause n} (ha1 : UPAbsorbed db c₁) (ha2 : UPAbsorbed db c₂)
    (hm1 : (⟨v, true⟩ : Lit n) ∈ c₁) (hm2 : (⟨v, false⟩ : Lit n) ∈ c₂)
    (hs1 : ∀ l ∈ c₁, l = ⟨v, true⟩ ∨ l ∈ C) (hs2 : ∀ l ∈ c₂, l = ⟨v, false⟩ ∨ l ∈ C) :
    IsAbsorbed db C :=
  resolve_not_falsified ha1 ha2 hm1 hm2 hs1 hs2

/-- **Exact RUP Characterization (`isAbsorbed_iff_upClose_none`):** for any non-tautological clause
`C`, `IsAbsorbed db C` holds if and only if unit propagation closure from `¬C` terminates in a
conflict (`none`). -/
theorem isAbsorbed_iff_upClose_none {n : Nat} {db : List (Clause n)} {C : Clause n}
    (hnd : ((dedupLits C).map Lit.var).Nodup) :
    IsAbsorbed db C ↔ upCloseAssign db (n + 1) (seedAssign (dedupLits C)) = none := by
  constructor
  · intro habs
    cases hup : upCloseAssign db (n + 1) (seedAssign (dedupLits C)) with
    | none => rfl
    | some ρ =>
        exfalso
        obtain ⟨hsub, hq⟩ := upCloseAssign_some_spec_pub (n + 1) hup (by omega)
        have hcf : Clause.falsifiedBy ρ C = true := (Clause.falsifiedBy_iff ρ C).mpr fun l hl => by
          have hf0 := seedAssign_falsifies_of_nodup_vars hnd l (mem_dedupLits.mpr hl)
          exact beq_iff_eq.mp (lit_falsifiedBy_of_sub' hsub hf0)
        rw [habs ρ hq] at hcf; cases hcf
  · intro hnone ρ hq
    cases hcf : Clause.falsifiedBy ρ C with
    | false => rfl
    | true =>
        exfalso
        have hall : ∀ l ∈ dedupLits C, l.falsifiedBy ρ = true := fun l hl =>
          beq_iff_eq.mpr ((Clause.falsifiedBy_iff ρ C).mp hcf l (mem_dedupLits.mp hl))
        obtain ⟨ρ', hup', _, _, _⟩ :=
          upCloseAssign_sound_least_pub (n + 1) (seedAssign_sub_pub hall) hq (by omega)
        rw [hnone] at hup'; cases hup'

/-- A literal `l ∈ C` is **`1`-empowering** (`IsOneEmpowering db C l`) if `C` is RUP-absorbed
yet setting `¬(C \ {l})` does not force `l` by unit propagation. -/
def IsOneEmpowering {n : Nat} (db : List (Clause n)) (C : Clause n) (l : Lit n) : Prop :=
  IsAbsorbed db C ∧ l ∈ C ∧ ¬ UPAbsorbedFor db C l

/-- Strong absorption (`UPAbsorbed db C`) holds iff `C` is RUP-absorbed and has no `1`-empowering
literal. -/
theorem upAbsorbed_iff_absorbed_and_not_empowering {n : Nat} {db : List (Clause n)} {C : Clause n} :
    UPAbsorbed db C ↔ IsAbsorbed db C ∧ ∀ l ∈ C, ¬ IsOneEmpowering db C l := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun l hl h1e => h1e.2.2 (h2 l hl)⟩
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun l hl => ?_⟩
    by_contra hna
    exact h2 l hl ⟨h1, hl, hna⟩

/-- Public spec for `findDupVarPair?`. -/
theorem findDupVarPair_spec_pub {n : Nat} :
    ∀ {ls : List (Lit n)}, ls.Nodup →
      match findDupVarPair? ls with
      | some (l₁, l₂) => l₁ ∈ ls ∧ l₂ ∈ ls ∧ l₂.var = l₁.var ∧ l₂ ≠ l₁
      | none => (ls.map Lit.var).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      simp only [List.nodup_cons] at hnd
      dsimp only [findDupVarPair?]
      cases hf : xs.find? (fun p => decide (p.var = x.var)) with
      | some p =>
          have hmem := List.mem_of_find?_eq_some hf
          have hp_eq : p.var = x.var := by
            have hpred : ∀ (ys : List (Lit n)) (q : Lit n),
                ys.find? (fun r => decide (r.var = x.var)) = some q → q.var = x.var := by
              intro ys q h
              induction ys with
              | nil => cases h
              | cons y ys ih =>
                  dsimp only [List.find?] at h
                  cases hdec : decide (y.var = x.var) with
                  | true => rw [hdec] at h; cases h; exact of_decide_eq_true hdec
                  | false => rw [hdec] at h; exact ih h
            exact hpred xs p hf
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hmem, hp_eq,
            fun hpeq => hnd.1 (hpeq ▸ hmem)⟩
      | none =>
          have hih := findDupVarPair_spec_pub hnd.2
          cases hrec : findDupVarPair? xs with
          | some q =>
              rw [hrec] at hih
              exact ⟨List.mem_cons_of_mem _ hih.1, List.mem_cons_of_mem _ hih.2.1, hih.2.2⟩
          | none =>
              rw [hrec] at hih
              have hnin : x.var ∉ xs.map Lit.var := fun hm => by
                obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
                have hfalse := List.find?_eq_none.mp hf p hp
                simp [hpeq] at hfalse
              exact List.nodup_cons.mpr ⟨hnin, hih⟩

/-- Append helper for `cdclStepsValid`. -/
theorem cdclStepsValid_append_pub {n : Nat} :
    ∀ (s₁ s₂ : List (CDCLStep n)) (st : CDCLState n),
      cdclStepsValid st (s₁ ++ s₂) = (cdclStepsValid st s₁ && cdclStepsValid (cdclExec st s₁) s₂)
  | [], _, _ => by simp [cdclStepsValid, cdclExec]
  | s :: ss, s₂, st => by
      simp only [List.cons_append, cdclStepsValid, cdclExec,
        cdclStepsValid_append_pub ss s₂ (s.apply st), Bool.and_assoc]

/-- Append helper for `cdclExec`. -/
theorem cdclExec_append_pub {n : Nat} :
    ∀ (s₁ s₂ : List (CDCLStep n)) (st : CDCLState n),
      cdclExec st (s₁ ++ s₂) = cdclExec (cdclExec st s₁) s₂
  | [], _, _ => rfl
  | s :: ss, s₂, st => cdclExec_append_pub ss s₂ (s.apply st)

private theorem cdclState_eq_pub {n : Nat} {st : CDCLState n} {db : List (Clause n)}
    {tr : List (TrailEntry n)} (hdb : st.db = db) (htr : st.tr = tr) :
    st = { db := db, tr := tr } := by
  cases st; simp only at hdb htr; subst hdb htr; rfl

/-- Public spec for `runUP` from `CDCLRestartsEquivDAGRes`. -/
theorem runUP_spec_pub {n : Nat} {db : List (Clause n)} :
    ∀ (fuel : Nat) {tr : List (TrailEntry n)} {decs : List (Lit n)} {L : Nat},
      trailWF db tr = true →
      TrailDecisionsFrom decs tr →
      (∀ e ∈ tr, e.level ≤ L) →
      currentLevel tr = L →
      n < tr.length + fuel →
      let res := runUP db fuel tr
      cdclStepsValid { db := db, tr := tr } res.1 = true ∧
      (cdclExec { db := db, tr := tr } res.1).db = db ∧
      (cdclExec { db := db, tr := tr } res.1).tr = res.2.1 ∧
      cdclConflictCount res.1 = 0 ∧
      trailWF db res.2.1 = true ∧
      TrailDecisionsFrom decs res.2.1 ∧
      (∀ e ∈ res.2.1, e.level ≤ L) ∧
      currentLevel res.2.1 = L ∧
      res.1.length + tr.length = res.2.1.length ∧
      (∀ v b, trailAssign tr v = some b → trailAssign res.2.1 v = some b) ∧
      (match res.2.2 with
       | some cIdx => ∃ c, db[cIdx]? = some c ∧ Clause.falsifiedBy (trailAssign res.2.1) c = true
       | none => IsUPQuiescentAssign db (trailAssign res.2.1)) := by
  have hfc_some : ∀ {tr : List (TrailEntry n)} {idx : Nat} {xs : List (Clause n)} {cIdx : Nat},
      findConflictClauseAux? tr idx xs = some cIdx →
      ∃ c, xs[cIdx - idx]? = some c ∧ idx ≤ cIdx ∧ Clause.falsifiedBy (trailAssign tr) c = true := by
    intro tr idx xs
    induction xs generalizing idx with
    | nil => intro _ h; cases h
    | cons c cs ih =>
        intro cIdx h
        dsimp only [findConflictClauseAux?] at h
        cases hcf : Clause.falsifiedBy (trailAssign tr) c with
        | true =>
            rw [hcf] at h; simp only [↓reduceIte] at h; cases h
            exact ⟨c, by simp, Nat.le_refl _, hcf⟩
        | false =>
            rw [hcf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨d, hd, hle, hdf⟩ := ih h
            have hsub : cIdx - idx = (cIdx - (idx + 1)) + 1 := by omega
            exact ⟨d, by rw [hsub]; exact hd, by omega, hdf⟩
  have hfc_none : ∀ {tr : List (TrailEntry n)} {idx : Nat} {xs : List (Clause n)},
      findConflictClauseAux? tr idx xs = none →
      ∀ c ∈ xs, Clause.falsifiedBy (trailAssign tr) c = false := by
    intro tr idx xs
    induction xs generalizing idx with
    | nil => intro _ _ hc; cases hc
    | cons c cs ih =>
        intro h d hd
        dsimp only [findConflictClauseAux?] at h
        cases hcf : Clause.falsifiedBy (trailAssign tr) c with
        | true => rw [hcf] at h; simp at h
        | false =>
            rw [hcf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            rcases List.mem_cons.mp hd with heq | hm
            · subst heq; exact hcf
            · exact ih h d hm
  have hfl_some : ∀ {tr : List (TrailEntry n)} {rC rem : Clause n} {lt : Lit n},
      (∀ p ∈ rem, p ∈ rC) →
      findUnitLitInClause? tr rC rem = some lt →
      lt ∈ rC ∧ !(trailHasVar tr lt.var) = true ∧
      rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr)) = true := by
    intro tr rC rem
    induction rem with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
        intro lt hsub h
        dsimp only [findUnitLitInClause?] at h
        cases hhas : trailHasVar tr x.var with
        | true =>
            rw [hhas] at h
            exact ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) h
        | false =>
            rw [hhas] at h
            cases hall : rC.all (fun p => decide (p = x) || p.falsifiedBy (trailAssign tr)) with
            | true =>
                rw [hall] at h; cases h
                exact ⟨hsub x List.mem_cons_self, by simp [hhas], hall⟩
            | false =>
                rw [hall] at h
                exact ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) h
  have hfl_none : ∀ {tr : List (TrailEntry n)} {rC rem : Clause n},
      findUnitLitInClause? tr rC rem = none →
      ∀ lt ∈ rem, trailAssign tr lt.var = none →
      ∃ p ∈ rC, p ≠ lt ∧ p.falsifiedBy (trailAssign tr) = false := by
    intro tr rC rem
    induction rem with
    | nil => intro _ _ h _; cases h
    | cons x xs ih =>
        intro h lt hlt hnone
        dsimp only [findUnitLitInClause?] at h
        rcases List.mem_cons.mp hlt with heq | hm
        · subst heq
          have hnh : trailHasVar tr lt.var = false := by
            cases hh : trailHasVar tr lt.var with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨b, hb⟩ := trailAssign_some_of_hasVar hh
                rw [hb] at hnone; cases hnone
          rw [hnh] at h
          cases hall : rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr)) with
          | true => rw [hall] at h; simp at h
          | false =>
              have hex : ∃ p ∈ rC, (decide (p = lt) || p.falsifiedBy (trailAssign tr)) = false := by
                by_contra hno
                have ht : rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr)) = true :=
                  List.all_eq_true.mpr fun p hp => by
                    cases hb : (decide (p = lt) || p.falsifiedBy (trailAssign tr)) with
                    | true => rfl
                    | false => exfalso; exact hno ⟨p, hp, hb⟩
                rw [ht] at hall; cases hall
              obtain ⟨p, hp, hpf⟩ := hex
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpf
              exact ⟨p, hp, hpf.1, hpf.2⟩
        · cases hh : trailHasVar tr x.var with
          | true => rw [hh] at h; exact ih h lt hm hnone
          | false =>
              rw [hh] at h
              cases hall : rC.all (fun p => decide (p = x) || p.falsifiedBy (trailAssign tr)) with
              | true => rw [hall] at h; simp at h
              | false =>
                  rw [hall] at h
                  exact ih h lt hm hnone
  have hfu_some : ∀ {tr : List (TrailEntry n)} {idx : Nat} {xs : List (Clause n)}
      {rIdx : Nat} {lt : Lit n},
      findUnitStepAux? tr idx xs = some (rIdx, lt) →
      ∃ rC, xs[rIdx - idx]? = some rC ∧ idx ≤ rIdx ∧
        lt ∈ rC ∧ !(trailHasVar tr lt.var) = true ∧
        rC.all (fun p => decide (p = lt) || p.falsifiedBy (trailAssign tr)) = true := by
    intro tr idx xs
    induction xs generalizing idx with
    | nil => intro _ _ h; cases h
    | cons c cs ih =>
        intro rIdx lt h
        dsimp only [findUnitStepAux?] at h
        cases hf : findUnitLitInClause? tr c c with
        | some x =>
            rw [hf] at h; cases h
            obtain ⟨h1, h2, h3⟩ := hfl_some (fun _ hp => hp) hf
            exact ⟨c, by simp, Nat.le_refl _, h1, h2, h3⟩
        | none =>
            rw [hf] at h
            obtain ⟨d, hd, hle, h1, h2, h3⟩ := ih h
            have hsub : rIdx - idx = (rIdx - (idx + 1)) + 1 := by omega
            exact ⟨d, by rw [hsub]; exact hd, by omega, h1, h2, h3⟩
  have hfu_none : ∀ {tr : List (TrailEntry n)} {idx : Nat} {xs : List (Clause n)},
      findUnitStepAux? tr idx xs = none →
      ∀ c ∈ xs, ∀ lt ∈ c, trailAssign tr lt.var = none →
      ∃ p ∈ c, p ≠ lt ∧ p.falsifiedBy (trailAssign tr) = false := by
    intro tr idx xs
    induction xs generalizing idx with
    | nil => intro _ _ hc _ _ _; cases hc
    | cons c cs ih =>
        intro h d hd lt hlt hnone
        dsimp only [findUnitStepAux?] at h
        cases hf : findUnitLitInClause? tr c c with
        | some _ => rw [hf] at h; cases h
        | none =>
            rw [hf] at h
            rcases List.mem_cons.mp hd with heq | hm
            · subst heq; exact hfl_none hf lt hlt hnone
            · exact ih h d hm lt hlt hnone
  intro fuel
  induction fuel with
  | zero =>
      intro tr _ _ hwf _ _ _ hlen
      have := trail_length_le_of_nodup (trailWF_nodup hwf)
      omega
  | succ fuel ih =>
      intro tr decs L hwf hdec hle hcur hlen
      dsimp only [runUP]
      cases hcf : findConflictClause? db tr with
      | some cIdx =>
          obtain ⟨c, hc, _, hcf'⟩ := hfc_some hcf
          simp only [Nat.sub_zero] at hc
          exact ⟨rfl, rfl, rfl, rfl, hwf, hdec, hle, hcur, Nat.zero_add _, fun _ _ h => h,
            ⟨c, hc, hcf'⟩⟩
      | none =>
          cases hfu : findUnitStep? db tr with
          | none =>
              exact ⟨rfl, rfl, rfl, rfl, hwf, hdec, hle, hcur, Nat.zero_add _, fun _ _ h => h,
                ⟨hfc_none hcf, hfu_none hfu⟩⟩
          | some p =>
              rcases p with ⟨rIdx, lt⟩
              obtain ⟨rC, hrC, _, hlt_m, hnh, hall⟩ := hfu_some hfu
              simp only [Nat.sub_zero] at hrC
              have hunit : isUnitReason db tr lt rIdx = true := by
                dsimp only [isUnitReason]; rw [hrC]
                rw [Bool.and_eq_true, Bool.and_eq_true]
                exact ⟨⟨memBool_iff'.mpr hlt_m, by simpa using hnh⟩, hall⟩
              have hvalid : (CDCLStep.unitProp rIdx lt).isValid { db := db, tr := tr } = true := hunit
              let tr1 : List (TrailEntry n) := ⟨lt, currentLevel tr, some rIdx⟩ :: tr
              have hwf1 := trailWF_step (s := .unitProp rIdx lt) (st := { db := db, tr := tr }) hwf hvalid
              have hdec1 : TrailDecisionsFrom decs tr1 := fun e he hr => by
                rcases List.mem_cons.mp he with heq | hm
                · subst heq; cases hr
                · exact hdec e hm hr
              have hle1 : ∀ e ∈ tr1, e.level ≤ L := fun e he => by
                rcases List.mem_cons.mp he with heq | hm
                · subst heq; dsimp only; omega
                · exact hle e hm
              have hcur1 : currentLevel tr1 = L := hcur
              have hsub1 : ∀ v b, trailAssign tr v = some b → trailAssign tr1 v = some b := by
                intro v b hvb
                have hne : v ≠ lt.var := fun hveq => by
                  subst hveq
                  obtain ⟨e, he, hl⟩ := mem_of_trailAssign_some hvb
                  have hh := trailHasVar_eq_true.mpr ⟨e, he, by rw [hl]⟩
                  rw [hh] at hnh; cases hnh
                exact by dsimp only [trailAssign, tr1]; rw [assignSet_ne _ hne]; exact hvb
              have hrec := ih (tr := tr1) hwf1 hdec1 hle1 hcur1 (by
                dsimp only [tr1, List.length_cons]; omega)
              obtain ⟨hv', hdb', htr', hcc', hwf', hdec', hle', hcur', hlen', hsub', hout'⟩ := hrec
              dsimp only [cdclStepsValid, cdclExec, CDCLStep.apply, cdclConflictCount]
              refine ⟨by rw [hvalid, Bool.true_and]; exact hv', hdb', htr',
                by simp only [Nat.zero_add]; exact hcc',
                hwf', hdec', hle', hcur',
                by dsimp only [tr1, List.length_cons] at hlen' ⊢; omega,
                fun v b hvb => hsub' v b (hsub1 v b hvb), hout'⟩

/-- Public specification for `closeFromAbsorbedEmpty` including exact conflict count `≤ 1`. -/
theorem closeFromAbsorbedEmpty_spec_pub {n : Nat} {db : List (Clause n)}
    (ha : IsAbsorbed db []) :
    cdclStepsValid { db := db, tr := [] } (closeFromAbsorbedEmpty db) = true ∧
    [] ∈ (cdclExec { db := db, tr := [] } (closeFromAbsorbedEmpty db)).db ∧
    cdclConflictCount (closeFromAbsorbedEmpty db) ≤ 1 ∧
    (closeFromAbsorbedEmpty db).length ≤ n + 1 := by
  dsimp only [closeFromAbsorbedEmpty]
  by_cases he : db.any List.isEmpty = true
  · simp only [he, ↓reduceIte]
    obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp he
    have hnil : c = [] := by cases c <;> simp at hce ⊢
    subst hnil
    exact ⟨rfl, hc, Nat.zero_le _, Nat.zero_le _⟩
  · have hef : db.any List.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte]
    have hup := runUP_spec_pub (n + 1) (db := db) (tr := []) (decs := []) (L := 0)
      rfl (fun _ h => by cases h) (fun _ h => by cases h) rfl (by omega)
    obtain ⟨huv, hudb, hutr, hucc, huwf, _, _, hucur, hulen, _, huout⟩ := hup
    cases hu2 : (runUP db (n + 1) []).2.2 with
    | none =>
        exfalso
        rw [hu2] at huout
        have hf := ha (trailAssign (runUP db (n + 1) []).2.1) huout
        simp [Clause.falsifiedBy] at hf
    | some cIdx =>
        rw [hu2] at huout
        obtain ⟨c₀, hget, hcf⟩ := huout
        have hc0_eq : db.getD cIdx [] = c₀ := by simp [hget]
        have hded_f : Clause.falsifiedBy (trailAssign (runUP db (n + 1) []).2.1) (dedupLits c₀) = true :=
          (Clause.falsifiedBy_iff _ _).mpr fun p hp =>
            (Clause.falsifiedBy_iff _ _).mp hcf p (mem_dedupLits.mp hp)
        have hzero : ∀ p ∈ dedupLits c₀, trailVarLevel (runUP db (n + 1) []).2.1 p.var = 0 := by
          intro p _
          have hle := trailVarLevel_le_currentLevel huwf p.var
          rw [hucur] at hle; omega
        have h0 := extractEmptyLevel0Actions_valid huwf (pref := []) rfl hded_f hzero
        let closeStep : CDCLStep n :=
          .closeAtLevel0 cIdx (extractEmptyLevel0Actions db (runUP db (n + 1) []).2.1
            (dedupLits (db.getD cIdx []))).1
        have hst := cdclState_eq_pub hudb hutr
        have hval : cdclStepsValid { db := db, tr := [] }
            ((runUP db (n + 1) []).1 ++ [closeStep]) = true := by
          rw [cdclStepsValid_append_pub, huv, Bool.true_and, hst]
          dsimp only [cdclStepsValid, CDCLStep.isValid, closeStep]
          rw [hc0_eq, hget]
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨hcf, h0.1⟩, trivial⟩
        have hdb' : [] ∈ (cdclExec { db := db, tr := [] }
            ((runUP db (n + 1) []).1 ++ [closeStep])).db := by
          rw [cdclExec_append_pub, hst]
          exact List.mem_append_right _ List.mem_cons_self
        have hcc' : cdclConflictCount ((runUP db (n + 1) []).1 ++ [closeStep]) ≤ 1 := by
          rw [cdclConflictCount_append, hucc]; dsimp only [closeStep, cdclConflictCount]; omega
        have hlen' : ((runUP db (n + 1) []).1 ++ [closeStep]).length ≤ n + 1 := by
          have hle_n := trail_length_le_of_nodup (trailWF_nodup huwf)
          simp only [List.length_append, List.length_singleton] at hulen ⊢
          omega
        exact ⟨hval, hdb', hcc', hlen'⟩

/-! ## Section 5: Pipatsrisawat–Darwiche / AFT Absorption-Learning Engine -/

/-- Branch sequentially along the negated literals of `lits`, running unit propagation after each
decision and stopping immediately upon the first conflict. -/
def branchNegLitsAndUP {n : Nat} (db : List (Clause n)) :
    List (Lit n) → List (TrailEntry n) → List (CDCLStep n) × List (TrailEntry n) × Option Nat
  | [], tr => ([], tr, none)
  | l :: ls, tr =>
      if trailHasVar tr l.var then
        branchNegLitsAndUP db ls tr
      else
        let dec := CDCLStep.decide (litNeg l)
        let tr1 := ⟨litNeg l, currentLevel tr + 1, none⟩ :: tr
        let up := runUP db (n + 1) tr1
        match up.2.2 with
        | some cIdx => (dec :: up.1, up.2.1, some cIdx)
        | none =>
            let rest := branchNegLitsAndUP db ls up.2.1
            (dec :: (up.1 ++ rest.1), rest.2.1, rest.2.2)

/-- Full single-run branch-and-UP helper starting from the empty trail. -/
def runBranchNegLits {n : Nat} (db : List (Clause n)) (lits : List (Lit n)) :
    List (CDCLStep n) × List (TrailEntry n) × Option Nat :=
  let up0 := runUP db (n + 1) []
  match up0.2.2 with
  | some cIdx => (up0.1, up0.2.1, some cIdx)
  | none =>
      let b := branchNegLitsAndUP db lits up0.2.1
      (up0.1 ++ b.1, b.2.1, b.2.2)

/-- Specification of `branchNegLitsAndUP`. -/
theorem branchNegLitsAndUP_spec {n : Nat} {db : List (Clause n)} :
    ∀ (lits : List (Lit n)) {tr : List (TrailEntry n)} {decs : List (Lit n)},
      trailWF db tr = true →
      IsUPQuiescentAssign db (trailAssign tr) →
      TrailDecisionsFrom decs tr →
      (∀ l ∈ lits, l ∈ decs) →
      let res := branchNegLitsAndUP db lits tr
      cdclStepsValid { db := db, tr := tr } res.1 = true ∧
      (cdclExec { db := db, tr := tr } res.1).db = db ∧
      (cdclExec { db := db, tr := tr } res.1).tr = res.2.1 ∧
      cdclConflictCount res.1 = 0 ∧
      trailWF db res.2.1 = true ∧
      TrailDecisionsFrom decs res.2.1 ∧
      res.1.length + tr.length = res.2.1.length ∧
      AssignSub (trailAssign tr) (trailAssign res.2.1) ∧
      (match res.2.2 with
       | some cIdx => ∃ c, db[cIdx]? = some c ∧ Clause.falsifiedBy (trailAssign res.2.1) c = true
       | none => IsUPQuiescentAssign db (trailAssign res.2.1) ∧
           ∀ l ∈ lits, trailHasVar res.2.1 l.var = true)
  | [], tr, _, hwf, hq, hdec, _ =>
      ⟨rfl, rfl, rfl, rfl, hwf, hdec, Nat.zero_add _, assignSub_refl _,
       ⟨hq, fun _ h => by cases h⟩⟩
  | l :: ls, tr, decs, hwf, hq, hdec, hlits => by
      dsimp only [branchNegLitsAndUP]
      cases hhas : trailHasVar tr l.var with
      | true =>
          simp only [↓reduceIte]
          have hih := branchNegLitsAndUP_spec ls hwf hq hdec
            (fun x hx => hlits x (List.mem_cons_of_mem _ hx))
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hih
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
          cases hc : (branchNegLitsAndUP db ls tr).2.2 with
          | some cIdx => rw [hc] at h9; exact h9
          | none =>
              rw [hc] at h9
              refine ⟨h9.1, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with heq | hxm
              · subst heq
                obtain ⟨b, hb⟩ := trailAssign_some_of_hasVar hhas
                obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some (h8 x.var b hb)
                exact trailHasVar_eq_true.mpr ⟨e', he', by rw [hl']⟩
              · exact h9.2 x hxm
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hdec_v : (CDCLStep.decide (litNeg l)).isValid { db := db, tr := tr } = true := by
            dsimp only [CDCLStep.isValid]; rw [litNeg_var, hhas]; rfl
          let tr1 : List (TrailEntry n) := ⟨litNeg l, currentLevel tr + 1, none⟩ :: tr
          have hwf1 := trailWF_step (s := .decide (litNeg l)) (st := { db := db, tr := tr }) hwf hdec_v
          have hdec1 : TrailDecisionsFrom decs tr1 := fun e he hr => by
            rcases List.mem_cons.mp he with heq | hm
            · subst heq; exact ⟨l, hlits l List.mem_cons_self, rfl⟩
            · exact hdec e hm hr
          have hsub1 : AssignSub (trailAssign tr) (trailAssign tr1) :=
            assignSub_assignSet_of_none' (by rw [litNeg_var]; exact trailAssign_none_of_not_hasVar hhas)
          have hup := runUP_spec_pub (n + 1) (db := db) (tr := tr1) (decs := decs)
            (L := currentLevel tr1) hwf1 hdec1 (fun e he => trailWF_le_currentLevel hwf1 e he)
            rfl (by omega)
          obtain ⟨huv, hudb, hutr, hucc, huwf, hudec, _, _, hulen, husub, huout⟩ := hup
          cases hu2 : (runUP db (n + 1) tr1).2.2 with
          | some cIdx =>
              rw [hu2] at huout
              dsimp only
              refine ⟨by dsimp only [cdclStepsValid, CDCLStep.apply]; rw [hdec_v, Bool.true_and]; exact huv,
                hudb, hutr, by simp only [cdclConflictCount, Nat.zero_add]; exact hucc, huwf, hudec,
                by simp only [List.length_cons, tr1] at hulen ⊢; omega,
                assignSub_trans hsub1 husub, huout⟩
          | none =>
              rw [hu2] at huout
              dsimp only
              have hrec := branchNegLitsAndUP_spec ls huwf huout hudec
                (fun x hx => hlits x (List.mem_cons_of_mem _ hx))
              obtain ⟨hrv, hrdb, hrtr, hrcc, hrwf, hrdec, hrlen, hrsub, hrout⟩ := hrec
              have hst1 := cdclState_eq_pub hudb hutr
              refine ⟨?_, ?_, ?_, ?_, hrwf, hrdec, ?_,
                assignSub_trans hsub1 (assignSub_trans husub hrsub), ?_⟩
              · dsimp only [cdclStepsValid, CDCLStep.apply]
                rw [hdec_v, Bool.true_and, cdclStepsValid_append_pub, huv, Bool.true_and, hst1]
                exact hrv
              · dsimp only [cdclExec, CDCLStep.apply]
                rw [cdclExec_append_pub, hst1]; exact hrdb
              · dsimp only [cdclExec, CDCLStep.apply]
                rw [cdclExec_append_pub, hst1]; exact hrtr
              · simp only [cdclConflictCount, cdclConflictCount_append, Nat.zero_add]
                dsimp only [tr1] at hucc hrcc; rw [hucc, hrcc]
              · simp only [List.length_cons, List.length_append, tr1] at hulen hrlen ⊢
                omega
              · cases hrc : (branchNegLitsAndUP db ls (runUP db (n + 1) tr1).2.1).2.2 with
                | some cIdx => rw [hrc] at hrout; exact hrout
                | none =>
                    rw [hrc] at hrout
                    refine ⟨hrout.1, fun x hx => ?_⟩
                    rcases List.mem_cons.mp hx with heq | hxm
                    · subst heq
                      have htr1_l : trailAssign tr1 x.var = some (!x.sign) := by
                        dsimp only [tr1, trailAssign, litNeg]; exact assignSet_self _ _ _
                      have hfin_l := hrsub x.var (!x.sign) (husub x.var (!x.sign) htr1_l)
                      obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some hfin_l
                      exact trailHasVar_eq_true.mpr ⟨e', he', by rw [hl']⟩
                    · exact hrout.2 x hxm

/-- If `ρTarget` is UP-quiescent for `db` and falsifies every literal in `lits`, then
`branchNegLitsAndUP db lits tr` cannot conflict and finishes at `ρ' ⊆ ρTarget` falsifying `lits`. -/
theorem branchNegLitsAndUP_no_conflict_of_target {n : Nat} {db : List (Clause n)}
    {lits : List (Lit n)} {tr : List (TrailEntry n)} {ρTarget : PartialAssign n}
    (hwf : trailWF db tr = true)
    (hq : IsUPQuiescentAssign db (trailAssign tr))
    (hsub : AssignSub (trailAssign tr) ρTarget)
    (hqT : IsUPQuiescentAssign db ρTarget)
    (hfT : ∀ l ∈ lits, l.falsifiedBy ρTarget = true) :
    let res := branchNegLitsAndUP db lits tr
    res.2.2 = none ∧
    AssignSub (trailAssign res.2.1) ρTarget ∧
    IsUPQuiescentAssign db (trailAssign res.2.1) ∧
    ∀ l ∈ lits, l.falsifiedBy (trailAssign res.2.1) = true := by
  have hspec := branchNegLitsAndUP_spec (db := db) lits (tr := tr)
    (decs := tr.map (fun e => litNeg e.entryLit) ++ lits) hwf hq
    (fun e he _ => ⟨litNeg e.entryLit,
      List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), (litNeg_litNeg _).symm⟩)
    (fun l hl => List.mem_append_right _ hl)
  obtain ⟨_, _, _, _, hwf', hdec', _, _, hout'⟩ := hspec
  have hsubT : AssignSub (trailAssign (branchNegLitsAndUP db lits tr).2.1) ρTarget := by
    refine trailAssign_sub_of_decisions hqT (fun lt hlt => ?_) hwf' hdec'
    rcases List.mem_append.mp hlt with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      have hself : trailAssign tr e.entryLit.var = some e.entryLit.sign := by
        have hgen : ∀ (t : List (TrailEntry n)), trailWF db t = true → e ∈ t →
            trailAssign t e.entryLit.var = some e.entryLit.sign := by
          intro t
          induction t with
          | nil => intro _ h; cases h
          | cons x xs ih =>
              intro hwt hme
              rcases List.mem_cons.mp hme with heq | hmx
              · subst heq; exact assignSet_self _ _ _
              · have hnin : trailHasVar xs x.entryLit.var = false := by
                  simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true'] at hwt; exact hwt.1.1
                have hne : e.entryLit.var ≠ x.entryLit.var := fun heq => by
                  have hh := trailHasVar_eq_true.mpr ⟨e, hmx, heq⟩
                  rw [hh] at hnin; cases hnin
                rw [trailAssign_cons_ne' x xs hne]
                exact ih (trailWF_tail hwt) hmx
        exact hgen tr hwf he
      have heT := hsub e.entryLit.var e.entryLit.sign hself
      dsimp only [Lit.falsifiedBy, litNeg]
      rw [Bool.not_not, heT]; exact beq_self_eq_true _
    · exact hfT lt h2
  cases hc : (branchNegLitsAndUP db lits tr).2.2 with
  | some cIdx =>
      exfalso
      rw [hc] at hout'
      obtain ⟨c, hget, hcf⟩ := hout'
      have hcfT := Clause.falsifiedBy_of_sub hsubT hcf
      rw [hqT.1 c (List.mem_of_getElem? hget)] at hcfT
      cases hcfT
  | none =>
      rw [hc] at hout'; dsimp only at hout'
      refine ⟨hc, hsubT, hout'.1, fun l hl => ?_⟩
      obtain ⟨b, hb⟩ := trailAssign_some_of_hasVar (hout'.2 l hl)
      have hbT := hsubT l.var b hb
      have hlT : ρTarget l.var = some (!l.sign) := beq_iff_eq.mp (hfT l hl)
      rw [hlT] at hbT; cases hbT
      dsimp only [Lit.falsifiedBy]; rw [hb]; exact beq_self_eq_true _

/-- Single-conflict universal absorption-learning step: branch along `others ++ [lt]`, learn via
`S` upon conflict, and restart. -/
def aftLearnOnce {n : Nat} (S : AssertingLearningScheme n) (db : List (Clause n))
    (others : List (Lit n)) (lt : Lit n) : List (CDCLStep n) × List (Clause n) :=
  let br := runBranchNegLits db (others ++ [lt])
  match br.2.2 with
  | none => (br.1 ++ [.restart], db)
  | some cIdx =>
      let stp := S.analyze db br.2.1 cIdx
      let D := S.learnedClause db br.2.1 cIdx
      (br.1 ++ [stp, .restart], db ++ [D])

/-- **Pipatsrisawat–Darwiche / AFT Single-Conflict Progress Lemma (`aft_branch_on_negClause_progress`):**
for ANY `AssertingLearningScheme S` (including `1-UIP` and `Last-UIP`), if `C` is non-tautological,
`IsAbsorbed db C`, and `lt ∈ C` is `1`-empowering (`¬ UPAbsorbedFor db C lt`), then
`aftLearnOnce S db others lt` produces a valid CDCL trace of length `≤ n + 2` with `1` conflict
and `1` restart, adding one clause `D` that strictly increases `upScore db others`. -/
theorem aft_branch_on_negClause_progress {n : Nat} (S : AssertingLearningScheme n)
    {db : List (Clause n)} {C : Clause n} {lt : Lit n}
    (hnd : ((dedupLits C).map Lit.var).Nodup)
    (hlt : lt ∈ C) (habs : IsAbsorbed db C) (hnot : ¬ UPAbsorbedFor db C lt) :
    let others := (dedupLits C).filter (fun p => decide (p ≠ lt))
    let out := aftLearnOnce S db others lt
    cdclStepsValid { db := db, tr := [] } out.1 = true ∧
    (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
    (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
    (∀ c ∈ db, c ∈ out.2) ∧
    cdclConflictCount out.1 = 1 ∧
    cdclRestartCount out.1 = 1 ∧
    out.1.length ≤ n + 2 ∧
    upScore db others < upScore out.2 others := by
  intro others
  have hothers_iff : ∀ p, p ∈ others ↔ p ∈ C ∧ p ≠ lt := fun p => by
    simp only [others, List.mem_filter, mem_dedupLits, decide_eq_true_eq]
  have hnd_o : (others.map Lit.var).Nodup := hnd.sublist (List.filter_sublist.map Lit.var)
  have hlt_nin_o : lt.var ∉ others.map Lit.var := by
    intro hm
    obtain ⟨p, hp, hpv⟩ := List.mem_map.mp hm
    obtain ⟨hpC, hpne⟩ := (hothers_iff p).mp hp
    have h_eq : ∀ {xs : List (Lit n)}, (xs.map Lit.var).Nodup →
        ∀ a ∈ xs, ∀ b ∈ xs, a.var = b.var → a = b := by
      intro xs hxn
      induction xs with
      | nil => intro _ ha; cases ha
      | cons y ys ih =>
          simp only [List.map_cons, List.nodup_cons] at hxn
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with ha1 | ha'
          · subst ha1
            rcases List.mem_cons.mp hb with hb1 | hb'
            · exact hb1.symm
            · exact absurd (List.mem_map.mpr ⟨b, hb', hab.symm⟩) hxn.1
          · rcases List.mem_cons.mp hb with hb1 | hb'
            · subst hb1; exact absurd (List.mem_map.mpr ⟨a, ha', hab⟩) hxn.1
            · exact ih hxn.2 a ha' b hb' hab
    exact hpne (h_eq hnd p (mem_dedupLits.mpr hpC) lt (mem_dedupLits.mpr hlt) hpv)
  have hex_rho : ∃ ρ0 : PartialAssign n, IsUPQuiescentAssign db ρ0 ∧
      (∀ p ∈ others, p.falsifiedBy ρ0 = true) ∧ ρ0 lt.var = none := by
    have hnot' : ∃ ρ0 : PartialAssign n, IsUPQuiescentAssign db ρ0 ∧
        (∀ p ∈ C, p ≠ lt → p.falsifiedBy ρ0 = true) ∧ ρ0 lt.var ≠ some lt.sign := by
      by_contra hall
      apply hnot; intro ρ hq hf; by_contra hne; exact hall ⟨ρ, hq, hf, hne⟩
    obtain ⟨ρ0, hq0, hf0, hne0⟩ := hnot'
    refine ⟨ρ0, hq0, fun p hp => hf0 p ((hothers_iff p).mp hp).1 ((hothers_iff p).mp hp).2, ?_⟩
    cases hlv : ρ0 lt.var with
    | none => rfl
    | some b =>
        exfalso
        by_cases hbs : b = lt.sign
        · exact hne0 (by rw [hlv, hbs])
        · have hlf : lt.falsifiedBy ρ0 = true := by
            dsimp only [Lit.falsifiedBy]; rw [hlv]
            cases b <;> cases hs : lt.sign <;> simp [hs] at hbs ⊢
          have hCf : Clause.falsifiedBy ρ0 C = true := (Clause.falsifiedBy_iff ρ0 C).mpr fun p hp => by
            by_cases hpe : p = lt
            · rw [hpe]; exact beq_iff_eq.mp hlf
            · exact beq_iff_eq.mp (hf0 p hp hpe)
          rw [habs ρ0 hq0] at hCf; cases hCf
  obtain ⟨ρ0, hq0, hf0, hlt0_none⟩ := hex_rho
  obtain ⟨ρStar, hupStar, hseedStar, hStar0, hqStar⟩ :=
    upCloseAssign_sound_least_pub (n + 1) (seedAssign_sub_pub hf0) hq0 (by omega)
  have hltStar_none : ρStar lt.var = none := by
    cases hv : ρStar lt.var with
    | none => rfl
    | some b => rw [hStar0 lt.var b hv] at hlt0_none; cases hlt0_none
  have hfStar : ∀ p ∈ others, p.falsifiedBy ρStar = true := fun p hp =>
    lit_falsifiedBy_of_sub' hseedStar (seedAssign_falsifies_of_nodup_vars hnd_o p hp)
  have hup0 := runUP_spec_pub (n + 1) (db := db) (tr := []) (decs := []) (L := 0)
    rfl (fun _ h => by cases h) (fun _ h => by cases h) rfl (by omega)
  obtain ⟨hu0v, hu0db, hu0tr, hu0cc, hu0wf, hu0dec, _, _, hu0len, _, hu0out⟩ := hup0
  have hsub0Star : AssignSub (trailAssign (runUP db (n + 1) []).2.1) ρStar :=
    trailAssign_sub_of_decisions hqStar (fun _ h => by cases h) hu0wf hu0dec
  have hu0_none : (runUP db (n + 1) []).2.2 = none := by
    cases h : (runUP db (n + 1) []).2.2 with
    | none => rfl
    | some cIdx =>
        exfalso; rw [h] at hu0out
        obtain ⟨c, hg, hcf⟩ := hu0out
        have hcf' := Clause.falsifiedBy_of_sub hsub0Star hcf
        rw [hqStar.1 c (List.mem_of_getElem? hg)] at hcf'; cases hcf'
  rw [hu0_none] at hu0out
  have hbr_append : ∀ (xs ys : List (Lit n)) (tr : List (TrailEntry n)),
      (branchNegLitsAndUP db xs tr).2.2 = none →
      branchNegLitsAndUP db (xs ++ ys) tr =
        let b1 := branchNegLitsAndUP db xs tr
        let b2 := branchNegLitsAndUP db ys b1.2.1
        (b1.1 ++ b2.1, b2.2.1, b2.2.2) := by
    intro xs ys
    induction xs with
    | nil => intro tr _; simp [branchNegLitsAndUP]
    | cons x xs ih =>
        intro tr hnone
        dsimp only [List.cons_append, branchNegLitsAndUP] at hnone ⊢
        cases hhas : trailHasVar tr x.var with
        | true =>
            rw [hhas] at hnone; simp only [↓reduceIte] at hnone ⊢
            exact ih tr hnone
        | false =>
            rw [hhas] at hnone; simp only [Bool.false_eq_true, ↓reduceIte] at hnone ⊢
            cases hu : (runUP db (n + 1) (⟨litNeg x, currentLevel tr + 1, none⟩ :: tr)).2.2 with
            | some cIdx => rw [hu] at hnone; cases hnone
            | none =>
                rw [hu] at hnone
                have hrec := ih _ hnone
                rw [hrec]; simp [List.append_assoc]
  have hbo := branchNegLitsAndUP_no_conflict_of_target hu0wf hu0out hsub0Star hqStar hfStar
  obtain ⟨hbo_none, hbo_subStar, hbo_q, hbo_hf⟩ := hbo
  let trO := (branchNegLitsAndUP db others (runUP db (n + 1) []).2.1).2.1
  have hbo_spec := branchNegLitsAndUP_spec (db := db) others
    (tr := (runUP db (n + 1) []).2.1) (decs := others) hu0wf hu0out
    (trailDecisionsFrom_mono (fun _ h => by cases h) hu0dec)
    (fun _ hl => hl)
  obtain ⟨hbov, hbodb, hbotr, hbocc, hbowf, hbodec, hbolen, _, _⟩ := hbo_spec
  have hStar_sub_trO : AssignSub ρStar (trailAssign trO) := by
    obtain ⟨ρ', hup', _, hsub', _⟩ :=
      upCloseAssign_sound_least_pub (n + 1) (seedAssign_sub_pub hbo_hf) hbo_q (by omega)
    rw [hupStar] at hup'; cases hup'; exact hsub'
  have htrO_eq_Star : ∀ v, trailAssign trO v = ρStar v := fun v => by
    cases hv : trailAssign trO v with
    | some b => exact (hbo_subStar v b hv).symm
    | none =>
        cases hs : ρStar v with
        | none => rfl
        | some b => rw [hStar_sub_trO v b hs] at hv; cases hv
  have hlt_unassigned : trailHasVar trO lt.var = false := by
    cases hh : trailHasVar trO lt.var with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨b, hb⟩ := trailAssign_some_of_hasVar hh
        rw [htrO_eq_Star lt.var, hltStar_none] at hb; cases hb
  let trD : List (TrailEntry n) := ⟨litNeg lt, currentLevel trO + 1, none⟩ :: trO
  have hdecL_v : (CDCLStep.decide (litNeg lt)).isValid { db := db, tr := trO } = true := by
    dsimp only [CDCLStep.isValid]; rw [litNeg_var, hlt_unassigned]; rfl
  have hwfD := trailWF_step (s := .decide (litNeg lt)) (st := { db := db, tr := trO }) hbowf hdecL_v
  have hupD := runUP_spec_pub (n + 1) (db := db) (tr := trD)
    (decs := lt :: others) (L := currentLevel trD) hwfD
    (fun e he hr => by
      rcases List.mem_cons.mp he with heq | hm
      · subst heq; exact ⟨lt, List.mem_cons_self, rfl⟩
      · obtain ⟨p, hp, hpe⟩ := hbodec e hm hr
        exact ⟨p, List.mem_cons_of_mem _ hp, hpe⟩)
    (fun e he => trailWF_le_currentLevel hwfD e he) rfl (by omega)
  obtain ⟨huDv, huDdb, huDtr, huDcc, huDwf, _, _, huDcur, huDlen, huDsub, huDout⟩ := hupD
  cases huD2 : (runUP db (n + 1) trD).2.2 with
  | none =>
      exfalso; rw [huD2] at huDout
      have hCf : Clause.falsifiedBy (trailAssign (runUP db (n + 1) trD).2.1) C = true := by
        refine (Clause.falsifiedBy_iff _ C).mpr fun p hp => ?_
        by_cases hpe : p = lt
        · subst hpe
          have h1 : trailAssign trD p.var = some (!p.sign) := by
            dsimp only [trD, trailAssign, litNeg]; exact assignSet_self _ _ _
          exact huDsub p.var (!p.sign) h1
        · have hp_o : p ∈ others := (hothers_iff p).mpr ⟨hp, hpe⟩
          have hp_trO := beq_iff_eq.mp (hbo_hf p hp_o)
          have hne : p.var ≠ lt.var := fun heq => hlt_nin_o (List.mem_map.mpr ⟨p, hp_o, heq⟩)
          have hp_trD : trailAssign trD p.var = some (!p.sign) := by
            dsimp only [trD, trailAssign, litNeg]; rw [assignSet_ne _ hne]; exact hp_trO
          exact huDsub p.var (!p.sign) hp_trD
      rw [habs _ huDout] at hCf; cases hCf
  | some cIdx =>
      rw [huD2] at huDout
      obtain ⟨c₀, hc0_get, hc0_f⟩ := huDout
      let trF := (runUP db (n + 1) trD).2.1
      have hbr_full : runBranchNegLits db (others ++ [lt]) =
          ((runUP db (n + 1) []).1 ++
            ((branchNegLitsAndUP db others (runUP db (n + 1) []).2.1).1 ++
              (CDCLStep.decide (litNeg lt) :: (runUP db (n + 1) trD).1)),
           trF, some cIdx) := by
        dsimp only [runBranchNegLits]
        rw [hu0_none, hbr_append others [lt] _ hbo_none]
        dsimp only [branchNegLitsAndUP, trO]
        rw [hlt_unassigned]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have huD2' : (runUP db (n + 1)
            ({ entryLit := litNeg lt, level := currentLevel trO + 1, reason? := none } :: trO)).2.2 =
            some cIdx := huD2
        rw [huD2']
      have hS := S.spec db trF cIdx c₀ huDwf hc0_get hc0_f
      obtain ⟨hSv, hSdb, hScc, hSD⟩ := hS
      let D := S.learnedClause db trF cIdx
      let stepS := S.analyze db trF cIdx
      have hrc_up : ∀ (f : Nat) (t : List (TrailEntry n)), cdclRestartCount (runUP db f t).1 = 0 := by
        intro f
        induction f with
        | zero => intro _; rfl
        | succ f ih =>
            intro t; dsimp only [runUP]
            cases findConflictClause? db t with
            | some _ => rfl
            | none =>
                cases findUnitStep? db t with
                | none => rfl
                | some _ => exact ih _
      have hrc_br : ∀ (ls : List (Lit n)) (t : List (TrailEntry n)),
          cdclRestartCount (branchNegLitsAndUP db ls t).1 = 0 := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro t; dsimp only [branchNegLitsAndUP]
            cases trailHasVar t x.var with
            | true => exact ih t
            | false =>
                cases (runUP db (n + 1) _).2.2 with
                | some _ => exact hrc_up _ _
                | none =>
                    change cdclRestartCount ((runUP db (n + 1) _).1 ++ (branchNegLitsAndUP db xs _).1) = 0
                    rw [cdclRestartCount_append, hrc_up, ih]
      have hst0 := cdclState_eq_pub hu0db hu0tr
      have hstO := cdclState_eq_pub hbodb hbotr
      have hstD : (CDCLStep.decide (litNeg lt)).apply { db := db, tr := trO } =
          { db := db, tr := trD } := rfl
      have hbr_v : cdclStepsValid { db := db, tr := [] }
          (runBranchNegLits db (others ++ [lt])).1 = true ∧
          (cdclExec { db := db, tr := [] } (runBranchNegLits db (others ++ [lt])).1).db = db ∧
          (cdclExec { db := db, tr := [] } (runBranchNegLits db (others ++ [lt])).1).tr = trF ∧
          cdclConflictCount (runBranchNegLits db (others ++ [lt])).1 = 0 ∧
          cdclRestartCount (runBranchNegLits db (others ++ [lt])).1 = 0 ∧
          (runBranchNegLits db (others ++ [lt])).1.length = trF.length := by
        rw [hbr_full]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [cdclStepsValid_append_pub, hu0v, Bool.true_and, hst0,
              cdclStepsValid_append_pub, hbov, Bool.true_and, hstO]
          dsimp only [cdclStepsValid]; rw [hdecL_v, Bool.true_and, hstD]; exact huDv
        · rw [cdclExec_append_pub, hst0, cdclExec_append_pub, hstO]
          dsimp only [cdclExec]; rw [hstD]; exact huDdb
        · rw [cdclExec_append_pub, hst0, cdclExec_append_pub, hstO]
          dsimp only [cdclExec]; rw [hstD]; exact huDtr
        · rw [cdclConflictCount_append, cdclConflictCount_append, hu0cc, hbocc]
          dsimp only [cdclConflictCount]; omega
        · rw [cdclRestartCount_append, cdclRestartCount_append, hrc_up, hrc_br]
          change 0 + (0 + cdclRestartCount (runUP db (n + 1) trD).1) = 0
          rw [hrc_up]
        · simp only [List.length_append, List.length_cons, List.length_nil] at hu0len hbolen huDlen ⊢
          dsimp only [trF, trD, trO, List.length_cons] at hbolen huDlen ⊢
          omega
      have hstF := cdclState_eq_pub hbr_v.2.1 hbr_v.2.2.1
      have hS_no_restart : cdclRestartCount [stepS] = 0 := by
        dsimp only [stepS]
        cases hst : S.analyze db trF cIdx <;>
          (rw [hst] at hScc; dsimp only [cdclConflictCount] at hScc) <;>
          first | omega | rfl
      have hscore_lt : upScore db others < upScore (db ++ [D]) others := by
        dsimp only [upScore]; rw [hupStar]
        cases hupNew : upCloseAssign (db ++ [D]) (n + 1) (seedAssign others) with
        | none =>
            dsimp only
            have h1 := countAssigned_lt_of_witness (assignSub_assignSet_of_none' hltStar_none)
              hltStar_none (assignSet_self ρStar lt.var true)
            have h2 := countAssigned_le (assignSet ρStar lt.var true)
            omega
        | some ρNew =>
            obtain ⟨hseedNew, hqNew⟩ := upCloseAssign_some_spec_pub (n + 1) hupNew (by omega)
            have hqNew_db := isUPQuiescentAssign_mono (fun c hc => List.mem_append_left _ hc) hqNew
            obtain ⟨ρ', hup', _, hStarNew, _⟩ :=
              upCloseAssign_sound_least_pub (n + 1) hseedNew hqNew_db (by omega)
            rw [hupStar] at hup'; cases hup'
            have htrF_le_trO : ∀ (p : Lit n),
                p.falsifiedBy (trailAssign trF) = true →
                trailVarLevel trF p.var ≤ currentLevel trO →
                p.falsifiedBy ρStar = true := by
              intro p hpf hpl
              have htrF_pref : ∃ suff, trF = suff ++ trD ∧ ∀ e ∈ suff, e.level = currentLevel trD := by
                have hgen : ∀ (fuel : Nat) (t : List (TrailEntry n)) (L : Nat),
                    currentLevel t = L →
                    ∃ suff, (runUP db fuel t).2.1 = suff ++ t ∧ ∀ e ∈ suff, e.level = L := by
                  intro fuel
                  induction fuel with
                  | zero => intro t _ _; exact ⟨[], rfl, fun _ h => by cases h⟩
                  | succ f ih =>
                      intro t L hL; dsimp only [runUP]
                      cases findConflictClause? db t with
                      | some _ => exact ⟨[], rfl, fun _ h => by cases h⟩
                      | none =>
                          cases findUnitStep? db t with
                          | none => exact ⟨[], rfl, fun _ h => by cases h⟩
                          | some q =>
                              obtain ⟨s, hs, hsl⟩ := ih (⟨q.2, currentLevel t, some q.1⟩ :: t) L hL
                              refine ⟨s ++ [⟨q.2, currentLevel t, some q.1⟩], by rw [hs]; simp, fun e he => ?_⟩
                              rcases List.mem_append.mp he with h1 | h2
                              · exact hsl e h1
                              · obtain rfl := List.mem_singleton.mp h2; exact hL
                exact hgen (n + 1) trD (currentLevel trD) rfl
              obtain ⟨suff, hsuff, hsuffL⟩ := htrF_pref
              have htrF_eq : trF.dropWhile (fun e => decide (currentLevel trO < e.level)) = trO := by
                have hdrop_s : ∀ xs : List (TrailEntry n),
                    (∀ e ∈ xs, currentLevel trO < e.level) →
                    (xs ++ trO).dropWhile (fun e => decide (currentLevel trO < e.level)) =
                      trO.dropWhile (fun e => decide (currentLevel trO < e.level)) := by
                  intro xs hxs
                  induction xs with
                  | nil => rfl
                  | cons x xs ih =>
                      dsimp only [List.cons_append, List.dropWhile]
                      rw [decide_eq_true (hxs x List.mem_cons_self)]
                      exact ih (fun e he => hxs e (List.mem_cons_of_mem _ he))
                have hdrop_trO : trO.dropWhile (fun e => decide (currentLevel trO < e.level)) = trO := by
                  cases trO with
                  | nil => rfl
                  | cons y ys => simp [List.dropWhile, currentLevel]
                rw [hsuff]
                let decEntry : TrailEntry n := ⟨litNeg lt, currentLevel trO + 1, none⟩
                have hassoc : suff ++ trD = (suff ++ [decEntry]) ++ trO := by
                  simp [trD, decEntry]
                rw [hassoc, hdrop_s, hdrop_trO]
                intro e he
                rcases List.mem_append.mp he with h1 | h2
                · have := hsuffL e h1; dsimp only [trD, currentLevel] at this ⊢; omega
                · obtain rfl := List.mem_singleton.mp h2; dsimp only [decEntry]; omega
              have hdrop_f := dropWhile_preserves_falsified_le (currentLevel trO) huDwf hpf hpl
              rw [htrF_eq] at hdrop_f
              dsimp only [Lit.falsifiedBy] at hdrop_f ⊢
              rw [← htrO_eq_Star p.var]; exact hdrop_f
            have hD_in : D ∈ db ++ [D] := List.mem_append_right _ List.mem_cons_self
            rcases hSD with hDnil | ⟨assertLvl, bjLevel, hass⟩
            · exfalso
              have hfD := hqNew.1 D hD_in
              dsimp only [D] at hfD
              rw [hDnil] at hfD; simp [Clause.falsifiedBy] at hfD
            · have hass' := (isAssertingClause_iff trF assertLvl bjLevel D).mp hass
              have hbj_lt : bjLevel < assertLvl := hass'.2.2.1
              have hle_cur : assertLvl ≤ currentLevel trO + 1 := by
                have h1 := hass'.2.1; rw [huDcur] at h1; exact h1
              by_cases hlt_lvl : assertLvl ≤ currentLevel trO
              · exfalso
                have hDf : Clause.falsifiedBy ρStar D = true :=
                  (Clause.falsifiedBy_iff ρStar D).mpr fun p hp => by
                    have hpf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff _ D).mp hass'.2.2.2.1 p hp)
                    have hpl : trailVarLevel trF p.var ≤ currentLevel trO := by
                      rcases hass'.2.2.2.2.2 p hp with h1 | h2 <;> omega
                    exact beq_iff_eq.mp (htrF_le_trO p hpf hpl)
                have hDfNew := Clause.falsifiedBy_of_sub hStarNew hDf
                rw [hqNew.1 D hD_in] at hDfNew; cases hDfNew
              · have hEq_lvl : assertLvl = currentLevel trO + 1 := by omega
                obtain ⟨u, hu_mem, hu_nin, _⟩ := unit_of_isAssertingClause huDwf hass
                have hu_lvl : trailVarLevel trF u.var = currentLevel trO + 1 := by
                  rcases hass'.2.2.2.2.2 u hu_mem with h1 | h2
                  · omega
                  · exfalso
                    have hpf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff _ D).mp hass'.2.2.2.1 u hu_mem)
                    have hdf := dropWhile_preserves_falsified_le bjLevel huDwf hpf h2
                    have hhas := trailHasVar_of_falsifiedBy hdf
                    rw [hhas] at hu_nin; cases hu_nin
                have hu_none_Star : ρStar u.var = none := by
                  rw [← htrO_eq_Star u.var]
                  cases hhas : trailHasVar trO u.var with
                  | false => exact trailAssign_none_of_not_hasVar hhas
                  | true =>
                      exfalso
                      obtain ⟨e, he, hve⟩ := trailHasVar_eq_true.mp hhas
                      have he_le : e.level ≤ currentLevel trO := trailWF_le_currentLevel hbowf e he
                      have htrF_mem : e ∈ trF := by
                        have hgen : ∀ (f : Nat) (t : List (TrailEntry n)),
                            e ∈ t → e ∈ (runUP db f t).2.1 := by
                          intro f
                          induction f with
                          | zero => intro _ h; exact h
                          | succ f ih =>
                              intro t ht; dsimp only [runUP]
                              cases findConflictClause? db t with
                              | some _ => exact ht
                              | none =>
                                  cases findUnitStep? db t with
                                  | none => exact ht
                                  | some q => exact ih _ (List.mem_cons_of_mem _ ht)
                        exact hgen (n + 1) trD (List.mem_cons_of_mem _ he)
                      have hlvl_e := trailVarLevel_of_mem huDwf e htrF_mem
                      rw [hve, hu_lvl] at hlvl_e; omega
                have hothers_New : ∀ p ∈ D, p ≠ u → p.falsifiedBy ρNew = true := by
                  intro p hp hne
                  have hpf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff _ D).mp hass'.2.2.2.1 p hp)
                  have hpl : trailVarLevel trF p.var ≤ currentLevel trO := by
                    by_cases hp_eq : trailVarLevel trF p.var = assertLvl
                    · exfalso
                      have hfilt_nd := hass'.2.2.2.2.1
                      have hp_in : p ∈ D.filter (fun q => decide (trailVarLevel trF q.var = assertLvl)) :=
                        List.mem_filter.mpr ⟨hp, decide_eq_true hp_eq⟩
                      have hu_in : u ∈ D.filter (fun q => decide (trailVarLevel trF q.var = assertLvl)) :=
                        List.mem_filter.mpr ⟨hu_mem, decide_eq_true (by omega)⟩
                      cases hf : D.filter (fun q => decide (trailVarLevel trF q.var = assertLvl)) with
                      | nil => rw [hf] at hu_in; cases hu_in
                      | cons a rs =>
                          cases rs with
                          | cons _ _ => rw [hf] at hfilt_nd; simp at hfilt_nd
                          | nil =>
                              rw [hf, List.mem_singleton] at hp_in hu_in
                              exact hne (by rw [hp_in, hu_in])
                    · rcases hass'.2.2.2.2.2 p hp with h1 | h2
                      · exact absurd h1 hp_eq
                      · omega
                  exact lit_falsifiedBy_of_sub' hStarNew (htrF_le_trO p hpf hpl)
                have hu_New : ρNew u.var = some u.sign := by
                  cases hrv : ρNew u.var with
                  | none =>
                      obtain ⟨p, hp, hne, hnf⟩ := hqNew.2 D hD_in u hu_mem hrv
                      rw [hothers_New p hp hne] at hnf; cases hnf
                  | some b =>
                      cases hsb : b == u.sign with
                      | true => rw [beq_iff_eq.mp hsb]
                      | false =>
                          exfalso
                          have hfl : u.falsifiedBy ρNew = true := by
                            dsimp only [Lit.falsifiedBy]; rw [hrv]
                            cases b <;> cases hs : u.sign <;> simp [hs] at hsb ⊢
                          have hDf : Clause.falsifiedBy ρNew D = true :=
                            (Clause.falsifiedBy_iff ρNew D).mpr fun p hp => by
                              by_cases hpe : p = u
                              · rw [hpe]; exact beq_iff_eq.mp hfl
                              · exact beq_iff_eq.mp (hothers_New p hp hpe)
                          rw [hqNew.1 D hD_in] at hDf; cases hDf
                exact countAssigned_lt_of_witness hStarNew hu_none_Star hu_New
      have hbr_c : (runBranchNegLits db (others ++ [lt])).2.2 = some cIdx := by rw [hbr_full]
      have hbr_t : (runBranchNegLits db (others ++ [lt])).2.1 = trF := by rw [hbr_full]
      dsimp only [aftLearnOnce]
      rw [hbr_c, hbr_t]
      refine ⟨?_, ?_, ?_, fun c hc => List.mem_append_left _ hc, ?_, ?_, ?_, hscore_lt⟩
      · rw [cdclStepsValid_append_pub, hbr_v.1, Bool.true_and, hstF]
        dsimp only [cdclStepsValid]; rw [hSv]; rfl
      · rw [cdclExec_append_pub, hstF]
        dsimp only [cdclExec, CDCLStep.apply]; exact hSdb
      · rw [cdclExec_append_pub, hstF]; rfl
      · rw [cdclConflictCount_append, hbr_v.2.2.2.1]
        simpa [cdclConflictCount] using hScc
      · rw [cdclRestartCount_append, hbr_v.2.2.2.2.1]
        have hrc2 : cdclRestartCount [stepS, .restart] = 1 := by
          have : [stepS, CDCLStep.restart] = [stepS] ++ [.restart] := rfl
          rw [this, cdclRestartCount_append, hS_no_restart]; rfl
        simpa [stepS] using hrc2
      · rw [List.length_append, hbr_v.2.2.2.2.2]
        have htr_le := trail_length_le_of_nodup (trailWF_nodup huDwf)
        simp only [List.length_cons, List.length_nil]
        dsimp only [trF] at *
        omega

/-- Iterate `aftLearnOnce` up to `fuel` conflicts to absorb literal `lt` of clause `C` under any
`AssertingLearningScheme S`. -/
def aftAbsorbLitAux {n : Nat} (S : AssertingLearningScheme n) (others : List (Lit n))
    (lt : Lit n) : Nat → List (Clause n) → List (CDCLStep n) × List (Clause n)
  | 0, db => ([], db)
  | fuel + 1, db =>
      match upCloseAssign db (n + 1) (seedAssign others) with
      | none => ([], db)
      | some ρ =>
          if ρ lt.var == some lt.sign then ([], db)
          else
            let r1 := aftLearnOnce S db others lt
            let r2 := aftAbsorbLitAux S others lt fuel r1.2
            (r1.1 ++ r2.1, r2.2)

private theorem aftAbsorbLitAux_spec {n : Nat} (S : AssertingLearningScheme n)
    {C : Clause n} {lt : Lit n}
    (hnd : ((dedupLits C).map Lit.var).Nodup) (hlt : lt ∈ C) :
    let others := (dedupLits C).filter (fun p => decide (p ≠ lt))
    ∀ (fuel : Nat) (db : List (Clause n)),
      IsAbsorbed db C →
      (n + 1) - upScore db others ≤ fuel →
      let out := aftAbsorbLitAux S others lt fuel db
      cdclStepsValid { db := db, tr := [] } out.1 = true ∧
      (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
      (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
      (∀ c ∈ db, c ∈ out.2) ∧
      cdclConflictCount out.1 ≤ fuel ∧
      out.1.length ≤ fuel * (n + 2) ∧
      UPAbsorbedFor out.2 C lt := by
  intro others fuel
  have hothers_iff : ∀ p, p ∈ others ↔ p ∈ C ∧ p ≠ lt := fun p => by
    simp only [others, List.mem_filter, mem_dedupLits, decide_eq_true_eq]
  have habs_of_check : ∀ {db : List (Clause n)},
      (match upCloseAssign db (n + 1) (seedAssign others) with
       | none => True
       | some ρ => ρ lt.var = some lt.sign) →
      UPAbsorbedFor db C lt := by
    intro db hchk ρ hq hf
    have hfo : ∀ p ∈ others, p.falsifiedBy ρ = true := fun p hp =>
      hf p ((hothers_iff p).mp hp).1 ((hothers_iff p).mp hp).2
    obtain ⟨ρ', hup', _, hsub', _⟩ :=
      upCloseAssign_sound_least_pub (n + 1) (seedAssign_sub_pub hfo) hq (by omega)
    rw [hup'] at hchk
    exact hsub' lt.var lt.sign hchk
  induction fuel with
  | zero =>
      intro db _ hrem
      have hsc_ge : n + 1 ≤ upScore db others := by omega
      have hnone : upCloseAssign db (n + 1) (seedAssign others) = none := by
        dsimp only [upScore] at hsc_ge
        cases h : upCloseAssign db (n + 1) (seedAssign others) with
        | none => rfl
        | some ρ =>
            rw [h] at hsc_ge; dsimp only at hsc_ge
            have := countAssigned_le ρ; omega
      refine ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _, Nat.zero_le _, habs_of_check ?_⟩
      dsimp only [aftAbsorbLitAux]
      rw [hnone]; trivial
  | succ fuel ih =>
      intro db habs hrem
      dsimp only [aftAbsorbLitAux]
      cases hup : upCloseAssign db (n + 1) (seedAssign others) with
      | none =>
          exact ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _, Nat.zero_le _,
            habs_of_check (by rw [hup]; trivial)⟩
      | some ρ =>
          dsimp only
          cases hchk : (ρ lt.var == some lt.sign) with
          | true =>
              simp only [↓reduceIte]
              exact ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _, Nat.zero_le _,
                habs_of_check (by rw [hup]; exact beq_iff_eq.mp hchk)⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hnot : ¬ UPAbsorbedFor db C lt := by
                intro ha
                obtain ⟨hseed, hq⟩ := upCloseAssign_some_spec_pub (n + 1) hup (by omega)
                have hnd_o : (others.map Lit.var).Nodup :=
                  hnd.sublist (List.filter_sublist.map Lit.var)
                have hfo : ∀ p ∈ C, p ≠ lt → p.falsifiedBy ρ = true := fun p hp hne =>
                  lit_falsifiedBy_of_sub' hseed
                    (seedAssign_falsifies_of_nodup_vars hnd_o p ((hothers_iff p).mpr ⟨hp, hne⟩))
                have hlt_eq := ha ρ hq hfo
                rw [hlt_eq] at hchk; simp at hchk
              have h1 := aft_branch_on_negClause_progress S hnd hlt habs hnot
              obtain ⟨hv1, hdb1, htr1, hsub1, hcc1, _, hlen1, hsc1⟩ := h1
              change upScore db others < upScore (aftLearnOnce S db others lt).2 others at hsc1
              change cdclConflictCount (aftLearnOnce S db others lt).1 = 1 at hcc1
              change (aftLearnOnce S db others lt).1.length ≤ n + 2 at hlen1
              have h2 := ih (aftLearnOnce S db others lt).2 (isAbsorbed_mono hsub1 habs) (by omega)
              obtain ⟨hv2, hdb2, htr2, hsub2, hcc2, hlen2, ha2⟩ := h2
              have hst1 := cdclState_eq_pub hdb1 htr1
              refine ⟨?_, ?_, ?_, fun c hc => hsub2 c (hsub1 c hc), ?_, ?_, ha2⟩
              · rw [cdclStepsValid_append_pub, hv1, Bool.true_and, hst1]; exact hv2
              · rw [cdclExec_append_pub, hst1]; exact hdb2
              · rw [cdclExec_append_pub, hst1]; exact htr2
              · rw [cdclConflictCount_append]; omega
              · simp only [List.length_append, Nat.succ_mul]; omega

/-- Absorb every literal in `rem` of clause `C` under arbitrary `AssertingLearningScheme S`. -/
def aftAbsorbClauseAux {n : Nat} (S : AssertingLearningScheme n) (C : Clause n) :
    List (Lit n) → List (Clause n) → List (CDCLStep n) × List (Clause n)
  | [], db => ([], db)
  | lt :: rest, db =>
      let others := (dedupLits C).filter (fun p => decide (p ≠ lt))
      let r1 := aftAbsorbLitAux S others lt (n + 1) db
      let r2 := aftAbsorbClauseAux S C rest r1.2
      (r1.1 ++ r2.1, r2.2)

/-- Absorb an `IsAbsorbed` clause `C` into strong absorption (`UPAbsorbed`) under ANY
`AssertingLearningScheme S` (including `1-UIP` and `Last-UIP`). -/
def aftAbsorbClause {n : Nat} (S : AssertingLearningScheme n) (C : Clause n)
    (db : List (Clause n)) : List (CDCLStep n) × List (Clause n) :=
  match findDupVarPair? (dedupLits C) with
  | some _ => ([], db)
  | none => aftAbsorbClauseAux S C (dedupLits C) db

/-- **Universal AFT Clause-Absorption Theorem (`aft_absorb_clause`):**
under ANY `AssertingLearningScheme S` (including `1-UIP` and `Last-UIP`), any RUP-absorbed clause
`C` becomes strongly absorbed (`UPAbsorbed`) in at most `clauseWidth C * (n + 1)` conflicts and
`clauseWidth C * (n + 1) * (n + 2)` CDCL steps. -/
theorem aft_absorb_clause {n : Nat} (S : AssertingLearningScheme n)
    {C : Clause n} {db : List (Clause n)} (habs : IsAbsorbed db C) :
    let out := aftAbsorbClause S C db
    cdclStepsValid { db := db, tr := [] } out.1 = true ∧
    (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
    (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
    (∀ c ∈ db, c ∈ out.2) ∧
    cdclConflictCount out.1 ≤ clauseWidth C * (n + 1) ∧
    out.1.length ≤ clauseWidth C * (n + 1) * (n + 2) ∧
    UPAbsorbed out.2 C := by
  dsimp only [aftAbsorbClause]
  have hdup_spec := findDupVarPair_spec_pub (nodup_dedupLits C)
  cases hdup : findDupVarPair? (dedupLits C) with
  | some p =>
      rw [hdup] at hdup_spec
      rcases p with ⟨l₁, l₂⟩
      exact ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _, Nat.zero_le _,
        upAbsorbed_of_tautology (mem_dedupLits.mp hdup_spec.1) (mem_dedupLits.mp hdup_spec.2.1)
          hdup_spec.2.2.1 hdup_spec.2.2.2⟩
  | none =>
      rw [hdup] at hdup_spec
      have haux : ∀ (rem : List (Lit n)) (db0 : List (Clause n)),
          (∀ lt ∈ rem, lt ∈ C) →
          IsAbsorbed db0 C →
          let out := aftAbsorbClauseAux S C rem db0
          cdclStepsValid { db := db0, tr := [] } out.1 = true ∧
          (cdclExec { db := db0, tr := [] } out.1).db = out.2 ∧
          (cdclExec { db := db0, tr := [] } out.1).tr = [] ∧
          (∀ c ∈ db0, c ∈ out.2) ∧
          cdclConflictCount out.1 ≤ rem.length * (n + 1) ∧
          out.1.length ≤ rem.length * (n + 1) * (n + 2) ∧
          ∀ lt ∈ rem, UPAbsorbedFor out.2 C lt := by
        intro rem
        induction rem with
        | nil =>
            intro db0 _ _
            exact ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩
        | cons lt rest ih =>
            intro db0 hmem habs0
            dsimp only [aftAbsorbClauseAux]
            have h1 := aftAbsorbLitAux_spec S hdup_spec (hmem lt List.mem_cons_self) (n + 1) db0
              habs0 (Nat.sub_le _ _)
            obtain ⟨hv1, hdb1, htr1, hsub1, hcc1, hlen1, ha1⟩ := h1
            have h2 := ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
              (isAbsorbed_mono hsub1 habs0)
            obtain ⟨hv2, hdb2, htr2, hsub2, hcc2, hlen2, ha2⟩ := h2
            have hst1 := cdclState_eq_pub hdb1 htr1
            refine ⟨?_, ?_, ?_, fun c hc => hsub2 c (hsub1 c hc), ?_, ?_, fun x hx => ?_⟩
            · rw [cdclStepsValid_append_pub, hv1, Bool.true_and, hst1]; exact hv2
            · rw [cdclExec_append_pub, hst1]; exact hdb2
            · rw [cdclExec_append_pub, hst1]; exact htr2
            · rw [cdclConflictCount_append, List.length_cons, Nat.succ_mul]; omega
            · rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_mul]; omega
            · rcases List.mem_cons.mp hx with heq | hxm
              · subst heq; exact upAbsorbedFor_mono hsub2 ha1
              · exact ha2 x hxm
      obtain ⟨hv, hdb, htr, hsub, hcc, hlen, ha⟩ :=
        haux (dedupLits C) db (fun x hx => mem_dedupLits.mp hx) habs
      refine ⟨hv, hdb, htr, hsub, hcc, hlen,
        ⟨isAbsorbed_mono hsub habs, fun lt hlt => ha lt (mem_dedupLits.mpr hlt)⟩⟩

end PNP.CDCLClauseLearning1UIPCore
