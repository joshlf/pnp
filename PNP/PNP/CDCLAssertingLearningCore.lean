/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BussFregePHPPolyProof
import PNP.BoundedDepthFregeAndInterpolation

/-!
# CDCL with Asserting `1UIP` Clause Learning and Restarts (`CDCL+Restarts ≤_p DAGRes`)

This module formalizes Conflict-Driven Clause Learning (`CDCL`) with implication-graph
unit propagation, reverse-trail asserting `1UIP` clause learning, non-chronological
backjumping, and arbitrary restarts as a propositional `CNFProofSystem`, complementing
executable SAT/LRUP verification in Lean with formal proof-complexity upper bounds
and polynomial simulation theory:

* `TrailEntry`, `trailAssign`, `isUnitReason`, `trailWF`: trail state, decision levels,
  and inductive well-formedness for decision/propagation implication graphs.
* `walkConflictChain`, `IsAssertingClause`, `extract1UIPChain`, `extractEmptyLevel0Chain`:
  explicit reverse-trail input-resolution conflict analysis producing asserting `1UIP`
  learned clauses (or `[]` at level `0`) from any valid conflict.
* `CDCLStep`, `CDCLState`, `CDCLRefutation`, `cdclSystem`, `cdcl_sound`,
  `cdcl_sound_unSatWord`: choice-free soundness of `CDCL+Restarts`.
* `cdclRefutation_to_dagRes` and `dagRes_p_simulates_cdcl`: polynomial translation
  (`O(|cnf| + |π| * (n + 1))` steps) proving `CDCL+Restarts ≤_p DAGRes`.

All definitions are computable (`100%`) and soundness (`cdcl_sound`, `cdcl_sound_unSatWord`) is
strictly choice-free (`[propext, Quot.sound]`, `0` `sorry`).
-/

namespace PNP.CDCLAssertingLearningCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)

/-! ## Section 1: Trails, Implication-Graph Unit Reasons, and Well-Formedness -/

/-- Complement literal `¬l` flipping Boolean polarity while preserving the variable. -/
def litNeg {n : Nat} (l : Lit n) : Lit n :=
  ⟨l.var, !l.sign⟩

/-- Negating a literal twice recovers the original literal. -/
@[simp] theorem litNeg_litNeg {n : Nat} (l : Lit n) : litNeg (litNeg l) = l := by
  cases l with | mk v s => simp [litNeg]

/-- A literal and its negation share the same variable. -/
@[simp] theorem litNeg_var {n : Nat} (l : Lit n) : (litNeg l).var = l.var := rfl

private theorem lit_eval_litNeg {n : Nat} (l : Lit n) (a : Assignment n) :
    (litNeg l).eval a = !l.eval a := by
  rcases l with ⟨v, s⟩
  dsimp only [Lit.eval, litNeg]
  cases a v <;> cases s <;> rfl

private theorem memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons y ys ih =>
      simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      exact ⟨(fun h => h.elim Or.inl (fun hy => Or.inr (ih.mp hy))),
        (fun h => h.elim Or.inl (fun hy => Or.inr (ih.mpr hy)))⟩

private theorem memBool_false_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs
  · exact ⟨(fun _ h => by have := memBool_iff.mpr h; rw [hm] at this; cases this), (fun _ => rfl)⟩
  · exact ⟨(fun h => by cases h), (fun h => absurd (memBool_iff.mp hm) h)⟩

private theorem lit_falsifiedBy_assignSet_self {n : Nat} (ρ : PartialAssign n)
    (l l' : Lit n) (hvar : l'.var = l.var) :
    l'.falsifiedBy (assignSet ρ l.var l.sign) = decide (l' = litNeg l) := by
  rcases l with ⟨v, s⟩
  rcases l' with ⟨v', s'⟩
  dsimp only at hvar
  subst hvar
  simp only [Lit.falsifiedBy, assignSet_self, litNeg]
  cases s <;> cases s' <;> simp

private theorem lit_falsifiedBy_assignSet_ne {n : Nat} (ρ : PartialAssign n)
    {v : Fin n} {b : Bool} {l' : Lit n} (hne : l'.var ≠ v) :
    l'.falsifiedBy (assignSet ρ v b) = l'.falsifiedBy ρ := by
  simp only [Lit.falsifiedBy, assignSet_ne ρ hne]

/-- An entry on the CDCL assignment trail, storing its assigned literal, decision level,
and optional database index of the unit clause that propagated it. -/
structure TrailEntry (n : Nat) where
  -- Literal assigned by this trail entry (`⟨v, s⟩` sets `v := s`).
  entryLit : Lit n
  -- Decision level (`0` for root propagations, positive after decisions).
  level : Nat
  -- `none` for a decision entry; `some rIdx` for unit propagation by `db[rIdx]`.
  reason? : Option Nat
  deriving DecidableEq, Repr

/-- Partial Boolean assignment induced by a trail (ordered newest-first at the head). -/
def trailAssign {n : Nat} : List (TrailEntry n) → PartialAssign n
  | [] => emptyAssign n
  | e :: rest => assignSet (trailAssign rest) e.entryLit.var e.entryLit.sign

/-- Decision level at the head of the trail (`0` on the empty trail). -/
def currentLevel {n : Nat} : List (TrailEntry n) → Nat
  | [] => 0
  | e :: _ => e.level

/-- Boolean check whether variable `v` currently appears on trail `tr`. -/
def trailHasVar {n : Nat} (tr : List (TrailEntry n)) (v : Fin n) : Bool :=
  tr.any (fun e => decide (e.entryLit.var = v))

/-- Decision level recorded on trail `tr` for variable `v` (`0` if unassigned). -/
def trailVarLevel {n : Nat} : List (TrailEntry n) → Fin n → Nat
  | [], _ => 0
  | e :: rest, v => if e.entryLit.var = v then e.level else trailVarLevel rest v

/-- Equivalence between `trailHasVar tr v = true` and `∃ e ∈ tr, e.entryLit.var = v`. -/
theorem trailHasVar_eq_true {n : Nat} {tr : List (TrailEntry n)} {v : Fin n} :
    trailHasVar tr v = true ↔ ∃ e ∈ tr, e.entryLit.var = v := by
  simp only [trailHasVar, List.any_eq_true, decide_eq_true_eq]

/-- When `trailHasVar tr v = false`, `trailAssign tr v = none`. -/
theorem trailAssign_none_of_not_hasVar {n : Nat} :
    ∀ {tr : List (TrailEntry n)} {v : Fin n},
      trailHasVar tr v = false → trailAssign tr v = none
  | [], _, _ => rfl
  | e :: rest, v, hv => by
      have hdisj : decide (e.entryLit.var = v) = false ∧ trailHasVar rest v = false := by
        simpa only [trailHasVar, List.any_cons, Bool.or_eq_false_iff] using hv
      have hne : v ≠ e.entryLit.var := fun h => by
        have : decide (e.entryLit.var = v) = true := decide_eq_true h.symm
        rw [this] at hdisj
        cases hdisj.1
      dsimp only [trailAssign]
      rw [assignSet_ne _ hne]
      exact trailAssign_none_of_not_hasVar hdisj.2

/-- If `trailAssign tr v = some b`, then `⟨v, b⟩` appears in some entry of `tr`. -/
theorem mem_of_trailAssign_some {n : Nat} :
    ∀ {tr : List (TrailEntry n)} {v : Fin n} {b : Bool},
      trailAssign tr v = some b → ∃ e ∈ tr, e.entryLit = ⟨v, b⟩
  | [], _, _, h => by simp [trailAssign, emptyAssign] at h
  | e :: rest, v, b, h => by
      dsimp only [trailAssign] at h
      by_cases hv : v = e.entryLit.var
      · rw [hv, assignSet_self] at h
        cases h
        exact ⟨e, List.mem_cons_self, by rcases e with ⟨⟨ev, es⟩, _, _⟩; dsimp only at hv ⊢; subst hv; rfl⟩
      · rw [assignSet_ne _ hv] at h
        obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some h
        exact ⟨e', List.mem_cons_of_mem _ he', hl'⟩

/-- If `l` is falsified by `trailAssign tr`, then `litNeg l` appears on `tr`. -/
theorem mem_litNeg_of_falsifiedBy_trail {n : Nat} {tr : List (TrailEntry n)} {l : Lit n}
    (hf : l.falsifiedBy (trailAssign tr) = true) :
    ∃ e ∈ tr, e.entryLit = litNeg l := by
  have ha : trailAssign tr l.var = some (!l.sign) := beq_iff_eq.mp hf
  exact mem_of_trailAssign_some ha

/-- If `l` is falsified by `trailAssign tr`, then `trailHasVar tr l.var = true`. -/
theorem trailHasVar_of_falsifiedBy {n : Nat} {tr : List (TrailEntry n)} {l : Lit n}
    (hf : l.falsifiedBy (trailAssign tr) = true) : trailHasVar tr l.var = true := by
  obtain ⟨e, he, hlit⟩ := mem_litNeg_of_falsifiedBy_trail hf
  exact trailHasVar_eq_true.mpr ⟨e, he, by rw [hlit]; rfl⟩

/-- Every variable on a trail with distinct variables yields a trail length bound `tr.length ≤ n`. -/
theorem trail_length_le_of_nodup {n : Nat} {tr : List (TrailEntry n)}
    (hnd : (tr.map (fun e => e.entryLit.var)).Nodup) : tr.length ≤ n := by
  have hsub : ∀ v ∈ tr.map (fun e => e.entryLit.var), v ∈ List.finRange n := fun v _ => List.mem_finRange v
  have hle := nodup_length_le_of_subset _ (List.finRange n) hnd hsub
  simpa only [List.length_map, List.length_finRange] using hle

/-- Decidable check that `db[rIdx]` is a valid unit reason for `targetLit` relative to prefix `pref`. -/
def isUnitReason {n : Nat} (db : List (Clause n)) (pref : List (TrailEntry n))
    (targetLit : Lit n) (rIdx : Nat) : Bool :=
  match db[rIdx]? with
  | none => false
  | some rC =>
      memBool targetLit rC &&
      !(trailHasVar pref targetLit.var) &&
      rC.all (fun lt => decide (lt = targetLit) || lt.falsifiedBy (trailAssign pref))

/-- Recursive well-formedness check on a trail relative to clause database `db`.
Ensures distinct variables, non-increasing levels, a unique root decision at each positive
level, and valid unit reasons for all propagated entries. -/
def trailWF {n : Nat} (db : List (Clause n)) : List (TrailEntry n) → Bool
  | [] => true
  | e :: rest =>
      !(trailHasVar rest e.entryLit.var) &&
      (match e.reason? with
       | none =>
           decide (0 < e.level) &&
           decide (e.level = currentLevel rest + 1) &&
           rest.all (fun e' => decide (e'.level < e.level))
       | some rIdx =>
           decide (e.level = currentLevel rest) &&
           rest.all (fun e' => decide (e'.level ≤ e.level)) &&
           isUnitReason db rest e.entryLit rIdx) &&
      trailWF db rest

/-- Any suffix of a well-formed trail remains well-formed. -/
theorem trailWF_tail {n : Nat} {db : List (Clause n)} {e : TrailEntry n}
    {rest : List (TrailEntry n)} (hwf : trailWF db (e :: rest) = true) :
    trailWF db rest = true := by
  simp only [trailWF, Bool.and_eq_true] at hwf
  exact hwf.2

/-- Variable distinctness (`Nodup`) holds on every well-formed trail. -/
theorem trailWF_nodup {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      (tr.map (fun e => e.entryLit.var)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, hwf => by
      simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true'] at hwf
      have hnin : e.entryLit.var ∉ rest.map (fun e' => e'.entryLit.var) := by
        intro hmem
        obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
        have hhas : trailHasVar rest e.entryLit.var = true := trailHasVar_eq_true.mpr ⟨e', he', heq⟩
        rw [hhas] at hwf
        cases hwf.1.1
      exact List.nodup_cons.mpr ⟨hnin, trailWF_nodup hwf.2⟩

/-- Every entry `e' ∈ tr` on a well-formed trail satisfies `e'.level ≤ currentLevel tr`. -/
theorem trailWF_le_currentLevel {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      ∀ e' ∈ tr, e'.level ≤ currentLevel tr
  | [], _, _, h => by cases h
  | e :: rest, hwf, e', he' => by
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact Nat.le_refl _
      · simp only [trailWF, Bool.and_eq_true] at hwf
        dsimp only [currentLevel]
        cases hr : e.reason? with
        | none =>
            rw [hr] at hwf
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
            exact Nat.le_of_lt (hwf.1.2.2 e' hmem)
        | some rIdx =>
            rw [hr] at hwf
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
            exact hwf.1.2.1.2 e' hmem

/-- `trailWF` is monotone under appending learned clauses to `db`. -/
theorem isUnitReason_append {n : Nat} {db : List (Clause n)} {pref : List (TrailEntry n)}
    {targetLit : Lit n} {rIdx : Nat} (extra : List (Clause n))
    (h : isUnitReason db pref targetLit rIdx = true) :
    isUnitReason (db ++ extra) pref targetLit rIdx = true := by
  dsimp only [isUnitReason] at h ⊢
  cases hget : db[rIdx]? with
  | none => rw [hget] at h; cases h
  | some rC =>
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
      rw [hget] at h
      rw [List.getElem?_append_left hlt, hget]
      exact h

/-- `trailWF` is preserved when appending new clauses to `db`. -/
theorem trailWF_append {n : Nat} {db : List (Clause n)} (extra : List (Clause n)) :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      trailWF (db ++ extra) tr = true
  | [], _ => rfl
  | e :: rest, hwf => by
      simp only [trailWF, Bool.and_eq_true] at hwf ⊢
      refine ⟨⟨hwf.1.1, ?_⟩, trailWF_append extra hwf.2⟩
      cases hr : e.reason? with
      | none => rw [hr] at hwf; exact hwf.1.2
      | some rIdx =>
          rw [hr] at hwf
          simp only [Bool.and_eq_true] at hwf ⊢
          exact ⟨hwf.1.2.1, isUnitReason_append extra hwf.1.2.2⟩

/-- `trailWF` is preserved under dropping any predicate-defined prefix (`dropWhile`). -/
theorem trailWF_dropWhile {n : Nat} {db : List (Clause n)} (p : TrailEntry n → Bool) :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      trailWF db (tr.dropWhile p) = true
  | [], _ => rfl
  | e :: rest, hwf => by
      dsimp only [List.dropWhile]
      cases hp : p e with
      | false => exact hwf
      | true => exact trailWF_dropWhile p (trailWF_tail hwf)

/-- Extending `tr` with `e` preserves falsification of any already-falsified clause. -/
theorem clause_falsifiedBy_cons {n : Nat} {db : List (Clause n)} {e : TrailEntry n}
    {rest : List (TrailEntry n)} {c : Clause n}
    (hwf : trailWF db (e :: rest) = true)
    (hf : c.falsifiedBy (trailAssign rest) = true) :
    c.falsifiedBy (trailAssign (e :: rest)) = true := by
  refine Clause.falsifiedBy_of_sub (fun v b hv => ?_) hf
  obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some hv
  have hnin : trailHasVar rest e.entryLit.var = false := by
    simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true'] at hwf
    exact hwf.1.1
  have hne : v ≠ e.entryLit.var := by
    intro hveq
    have hvar : e'.entryLit.var = e.entryLit.var := by rw [← hveq]; exact congrArg Lit.var hl'
    have hhas : trailHasVar rest e.entryLit.var = true := trailHasVar_eq_true.mpr ⟨e', he', hvar⟩
    rw [hhas] at hnin
    cases hnin
  dsimp only [trailAssign]
  rw [assignSet_ne _ hne]
  exact hv

/-- Looking up `e.entryLit.var` at the head of `e :: rest` returns `e.level`. -/
@[simp] theorem trailVarLevel_cons_self {n : Nat} (e : TrailEntry n)
    (rest : List (TrailEntry n)) :
    trailVarLevel (e :: rest) e.entryLit.var = e.level := by
  simp [trailVarLevel]

/-- Looking up `v ≠ e.entryLit.var` on `e :: rest` recurses to `rest`. -/
theorem trailVarLevel_cons_ne {n : Nat} (e : TrailEntry n) (rest : List (TrailEntry n))
    {v : Fin n} (hne : e.entryLit.var ≠ v) :
    trailVarLevel (e :: rest) v = trailVarLevel rest v := by
  simp [trailVarLevel, hne]

/-- Every literal falsified by `trailAssign tr` has variable present on `tr`. -/
theorem trailVarLevel_le_currentLevel {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      ∀ v : Fin n, trailVarLevel tr v ≤ currentLevel tr
  | [], _, _ => Nat.zero_le 0
  | e :: rest, hwf, v => by
      dsimp only [trailVarLevel, currentLevel]
      split_ifs with heq
      · exact Nat.le_refl _
      · exact Nat.le_trans (trailVarLevel_le_currentLevel (trailWF_tail hwf) v) (by
          cases rest with
          | nil => exact Nat.zero_le _
          | cons e' rest' =>
              exact trailWF_le_currentLevel hwf e' (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Any entry `e ∈ tr` on a well-formed trail records `trailVarLevel tr e.entryLit.var = e.level`. -/
theorem trailVarLevel_of_mem {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      ∀ e ∈ tr, trailVarLevel tr e.entryLit.var = e.level
  | [], _, _, h => by cases h
  | e' :: rest, hwf, e, he => by
      rcases List.mem_cons.mp he with rfl | hmem
      · exact trailVarLevel_cons_self _ _
      · have hnin : trailHasVar rest e'.entryLit.var = false := by
          simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true'] at hwf
          exact hwf.1.1
        have hne : e'.entryLit.var ≠ e.entryLit.var := by
          intro heq
          have hhas : trailHasVar rest e'.entryLit.var = true :=
            trailHasVar_eq_true.mpr ⟨e, hmem, heq.symm⟩
          rw [hhas] at hnin
          cases hnin
        rw [trailVarLevel_cons_ne e' rest hne]
        exact trailVarLevel_of_mem (trailWF_tail hwf) e hmem

/-- Dropping the prefix of level `> bjLevel` preserves all falsified literals at level `≤ bjLevel`. -/
theorem dropWhile_preserves_falsified_le {n : Nat} {db : List (Clause n)}
    (bjLevel : Nat) :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      ∀ {lt : Lit n}, lt.falsifiedBy (trailAssign tr) = true →
        trailVarLevel tr lt.var ≤ bjLevel →
        lt.falsifiedBy (trailAssign (tr.dropWhile (fun e => decide (bjLevel < e.level)))) = true
  | [], _, lt, hf, _ => hf
  | e :: rest, hwf, lt, hf, hle => by
      dsimp only [List.dropWhile]
      cases hcmp : decide (bjLevel < e.level) with
      | false => exact hf
      | true =>
          have hlt_e : bjLevel < e.level := of_decide_eq_true hcmp
          have hne : e.entryLit.var ≠ lt.var := by
            intro heq
            rw [← heq, trailVarLevel_cons_self] at hle
            omega
          have hf' : lt.falsifiedBy (trailAssign rest) = true := by
            dsimp only [trailAssign] at hf
            rwa [lit_falsifiedBy_assignSet_ne _ hne.symm] at hf
          rw [trailVarLevel_cons_ne e rest hne] at hle
          exact dropWhile_preserves_falsified_le bjLevel (trailWF_tail hwf) hf' hle

private theorem mem_of_dropWhile {α : Type} {p : α → Bool} {x : α} :
    ∀ {xs : List α}, x ∈ xs.dropWhile p → x ∈ xs
  | [], hx => hx
  | y :: ys, hx => by
      dsimp only [List.dropWhile] at hx
      cases hpy : p y with
      | false => simp only [hpy] at hx; exact hx
      | true => simp only [hpy] at hx; exact List.mem_cons_of_mem _ (mem_of_dropWhile hx)

/-- Dropping the prefix of level `> bjLevel` unassigns every variable whose trail level exceeds `bjLevel`. -/
theorem dropWhile_unassigns_gt {n : Nat} {db : List (Clause n)} (bjLevel : Nat) :
    ∀ {tr : List (TrailEntry n)}, trailWF db tr = true →
      ∀ {v : Fin n}, bjLevel < trailVarLevel tr v →
        trailHasVar (tr.dropWhile (fun e => decide (bjLevel < e.level))) v = false
  | [], _, v, hgt => by dsimp [trailVarLevel] at hgt; omega
  | e :: rest, hwf, v, hgt => by
      dsimp only [List.dropWhile]
      cases hcmp : decide (bjLevel < e.level) with
      | true =>
          by_cases heq : e.entryLit.var = v
          · have hnin : trailHasVar rest e.entryLit.var = false := by
              simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true'] at hwf
              exact hwf.1.1
            have hsub : ∀ x ∈ rest.dropWhile (fun e' => decide (bjLevel < e'.level)), x ∈ rest :=
              fun x hx => mem_of_dropWhile hx
            cases hres : trailHasVar (rest.dropWhile (fun e' => decide (bjLevel < e'.level))) v
            · rfl
            · obtain ⟨e', he', hv'⟩ := trailHasVar_eq_true.mp hres
              have hhas : trailHasVar rest e.entryLit.var = true :=
                trailHasVar_eq_true.mpr ⟨e', hsub e' he', by rw [hv', heq]⟩
              rw [hhas] at hnin
              cases hnin
          · rw [trailVarLevel_cons_ne e rest heq] at hgt
            exact dropWhile_unassigns_gt bjLevel (trailWF_tail hwf) hgt
      | false =>
          have hle_e : e.level ≤ bjLevel := Nat.le_of_not_lt (of_decide_eq_false hcmp)
          exfalso
          by_cases heq : e.entryLit.var = v
          · rw [← heq, trailVarLevel_cons_self] at hgt; omega
          · rw [trailVarLevel_cons_ne e rest heq] at hgt
            have he_mem : ∃ e' ∈ rest, e'.entryLit.var = v ∧ e'.level = trailVarLevel rest v := by
              clear heq hle_e hcmp hwf
              induction rest with
              | nil => simp [trailVarLevel] at hgt
              | cons a as ih =>
                  dsimp only [trailVarLevel] at hgt ⊢
                  split_ifs with ha
                  · exact ⟨a, List.mem_cons_self, ha, rfl⟩
                  · simp only [ha, ↓reduceIte] at hgt
                    obtain ⟨e', he', hv', hl'⟩ := ih hgt
                    exact ⟨e', List.mem_cons_of_mem _ he', hv', hl'⟩
            obtain ⟨e', he', _, hl'⟩ := he_mem
            have hle_e' := trailWF_le_currentLevel hwf e' (List.mem_cons_of_mem _ he')
            dsimp only [currentLevel] at hle_e'
            omega


/-! ## Section 2: Resolvent Steps, Asserting Clauses, and Constructive `1UIP` Analysis -/

/-- Deduplicated resolvent of `c₁` and `c₂` obtained by dropping all literals over variable `v`. -/
def resolveOnVar {n : Nat} (c₁ c₂ : Clause n) (v : Fin n) : Clause n :=
  dedupLits ((c₁.filter (fun lt => decide (lt.var ≠ v))) ++
    (c₂.filter (fun lt => decide (lt.var ≠ v))))

/-- Membership characterization for `resolveOnVar`: literals from `c₁` or `c₂` with `var ≠ v`. -/
theorem mem_resolveOnVar {n : Nat} {c₁ c₂ : Clause n} {v : Fin n} {lt : Lit n} :
    lt ∈ resolveOnVar c₁ c₂ v ↔ (lt ∈ c₁ ∨ lt ∈ c₂) ∧ lt.var ≠ v := by
  dsimp only [resolveOnVar]
  rw [mem_dedupLits, List.mem_append, List.mem_filter, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨h1, hne⟩ | ⟨h2, hne⟩)
    · exact ⟨Or.inl h1, hne⟩
    · exact ⟨Or.inr h2, hne⟩
  · rintro ⟨h1 | h2, hne⟩
    · exact Or.inl ⟨h1, hne⟩
    · exact Or.inr ⟨h2, hne⟩

/-- `resolveOnVar` has no duplicate literals. -/
theorem nodup_resolveOnVar {n : Nat} (c₁ c₂ : Clause n) (v : Fin n) :
    (resolveOnVar c₁ c₂ v).Nodup :=
  nodup_dedupLits _

/-- Check that `nextC` is a valid resolution step between `cur` (containing `¬targetLit`) and reason
clause `rC` (containing `targetLit`) on `targetLit.var`, matching `DAGResStep.resolve` polarity. -/
def resolveStepBool {n : Nat} (cur rC : Clause n) (targetLit : Lit n) (nextC : Clause n) : Bool :=
  memBool (litNeg targetLit) cur &&
  memBool targetLit rC &&
  (if targetLit.sign then rC else cur).all (fun l => decide (l = ⟨targetLit.var, true⟩) || memBool l nextC) &&
  (if targetLit.sign then cur else rC).all (fun l => decide (l = ⟨targetLit.var, false⟩) || memBool l nextC)

/-- A valid `resolveStepBool` step is semantically sound under any satisfying assignment. -/
theorem resolveStepBool_sound {n : Nat} {cur rC : Clause n} {targetLit : Lit n} {nextC : Clause n}
    (hstep : resolveStepBool cur rC targetLit nextC = true) {a : Assignment n}
    (hcur : Clause.eval cur a = true) (hrC : Clause.eval rC a = true) :
    Clause.eval nextC a = true := by
  simp only [resolveStepBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, memBool_iff] at hstep
  obtain ⟨⟨⟨_, _⟩, hL⟩, hR⟩ := hstep
  cases hs : targetLit.sign <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hL hR
  · cases hav : a targetLit.var with
    | false =>
        obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff cur a).mp hcur
        rcases hL l hl with rfl | hin
        · simp [Lit.eval, hav] at hev
        · exact (Clause.eval_eq_true_iff nextC a).mpr ⟨l, hin, hev⟩
    | true =>
        obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff rC a).mp hrC
        rcases hR l hl with rfl | hin
        · simp [Lit.eval, hav] at hev
        · exact (Clause.eval_eq_true_iff nextC a).mpr ⟨l, hin, hev⟩
  · cases hav : a targetLit.var with
    | false =>
        obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff rC a).mp hrC
        rcases hL l hl with rfl | hin
        · simp [Lit.eval, hav] at hev
        · exact (Clause.eval_eq_true_iff nextC a).mpr ⟨l, hin, hev⟩
    | true =>
        obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff cur a).mp hcur
        rcases hR l hl with rfl | hin
        · simp [Lit.eval, hav] at hev
        · exact (Clause.eval_eq_true_iff nextC a).mpr ⟨l, hin, hev⟩

/-- Constructive validity of `resolveOnVar cur rC e.entryLit.var` from a well-formed unit reason. -/
theorem resolveOnVar_step_valid {n : Nat} {db : List (Clause n)} {e : TrailEntry n}
    {rest : List (TrailEntry n)} {rIdx : Nat} {rC cur : Clause n}
    (hwf : trailWF db (e :: rest) = true)
    (hcur_f : cur.falsifiedBy (trailAssign (e :: rest)) = true)
    (hget : db[rIdx]? = some rC)
    (hunit : isUnitReason db rest e.entryLit rIdx = true)
    (hmem_neg : litNeg e.entryLit ∈ cur) :
    resolveStepBool cur rC e.entryLit (resolveOnVar cur rC e.entryLit.var) = true ∧
    (resolveOnVar cur rC e.entryLit.var).all (fun lt => decide (lt.var ≠ e.entryLit.var)) = true ∧
    (resolveOnVar cur rC e.entryLit.var).falsifiedBy (trailAssign rest) = true := by
  dsimp only [isUnitReason] at hunit
  rw [hget] at hunit
  simp only [Bool.and_eq_true, Bool.not_eq_true', memBool_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hunit
  obtain ⟨⟨hlit_rC, hnin⟩, hall_rC⟩ := hunit
  have hcur_all : ∀ l ∈ cur, l = litNeg e.entryLit ∨ l ∈ resolveOnVar cur rC e.entryLit.var := by
    intro l hl
    by_cases hvar : l.var = e.entryLit.var
    · left
      have hf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcur_f l hl)
      change l.falsifiedBy (assignSet (trailAssign rest) e.entryLit.var e.entryLit.sign) = true at hf
      rw [lit_falsifiedBy_assignSet_self _ e.entryLit l hvar] at hf
      exact of_decide_eq_true hf
    · right
      exact mem_resolveOnVar.mpr ⟨Or.inl hl, hvar⟩
  have hrC_all : ∀ l ∈ rC, l = e.entryLit ∨ l ∈ resolveOnVar cur rC e.entryLit.var := by
    intro l hl
    by_cases hvar : l.var = e.entryLit.var
    · left
      rcases hall_rC l hl with rfl | hf
      · rfl
      · exfalso
        have hhas := trailHasVar_of_falsifiedBy hf
        rw [hvar, hnin] at hhas
        cases hhas
    · right
      exact mem_resolveOnVar.mpr ⟨Or.inr hl, hvar⟩
  have hstep : resolveStepBool cur rC e.entryLit (resolveOnVar cur rC e.entryLit.var) = true := by
    simp only [resolveStepBool, Bool.and_eq_true, memBool_iff, List.all_eq_true,
      Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hmem_neg, hlit_rC⟩, ?_⟩, ?_⟩
    · cases hs : e.entryLit.sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · intro l hl
        rcases hcur_all l hl with rfl | hin
        · left; simp [litNeg, hs]
        · right; exact hin
      · intro l hl
        rcases hrC_all l hl with rfl | hin
        · left; rcases e with ⟨⟨ev, es⟩, _, _⟩; dsimp only at hs ⊢; subst hs; rfl
        · right; exact hin
    · cases hs : e.entryLit.sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · intro l hl
        rcases hrC_all l hl with rfl | hin
        · left; rcases e with ⟨⟨ev, es⟩, _, _⟩; dsimp only at hs ⊢; subst hs; rfl
        · right; exact hin
      · intro l hl
        rcases hcur_all l hl with rfl | hin
        · left; simp [litNeg, hs]
        · right; exact hin
  have hno_v : (resolveOnVar cur rC e.entryLit.var).all (fun lt => decide (lt.var ≠ e.entryLit.var)) = true :=
    List.all_eq_true.mpr fun lt hlt => decide_eq_true (mem_resolveOnVar.mp hlt).2
  have hf_rest : (resolveOnVar cur rC e.entryLit.var).falsifiedBy (trailAssign rest) = true := by
    refine (Clause.falsifiedBy_iff (trailAssign rest) _).mpr fun lt hlt => ?_
    obtain ⟨hmem, hne⟩ := mem_resolveOnVar.mp hlt
    rcases hmem with hl1 | hl2
    · have hf1 := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcur_f lt hl1
      dsimp only [Lit.falsifiedBy, trailAssign] at hf1 ⊢
      rwa [assignSet_ne _ hne] at hf1
    · rcases hall_rC lt hl2 with rfl | hfr
      · exact absurd rfl hne
      · exact beq_iff_eq.mp hfr
  exact ⟨hstep, hno_v, hf_rest⟩

/-- Replay and validate a reverse-trail resolution action list synchronized with trail `tr`. -/
def walkConflictChain {n : Nat} (db : List (Clause n)) :
    List (TrailEntry n) → List (Option (Clause n)) → Clause n → Option (Clause n)
  | _, [], cur => some cur
  | [], _ :: _, _ => none
  | e :: rest, none :: acts, cur =>
      if cur.all (fun lt => decide (lt.var ≠ e.entryLit.var))
      then walkConflictChain db rest acts cur
      else none
  | e :: rest, some nextC :: acts, cur =>
      match e.reason? with
      | none => none
      | some rIdx =>
          match db[rIdx]? with
          | none => none
          | some rC =>
              if resolveStepBool cur rC e.entryLit nextC &&
                 nextC.all (fun lt => decide (lt.var ≠ e.entryLit.var)) &&
                 nextC.falsifiedBy (trailAssign rest)
              then walkConflictChain db rest acts nextC
              else none

/-- A successful `walkConflictChain` consumes at most `tr.length` actions. -/
theorem walkConflictChain_length_le {n : Nat} {db : List (Clause n)} :
    ∀ {tr : List (TrailEntry n)} {acts : List (Option (Clause n))} {cur out : Clause n},
      walkConflictChain db tr acts cur = some out → acts.length ≤ tr.length
  | _, [], _, _, _ => Nat.zero_le _
  | [], _ :: _, _, _, h => by simp [walkConflictChain] at h
  | e :: rest, none :: acts, cur, out, h => by
      simp only [walkConflictChain] at h
      split_ifs at h with hok
      simp only [List.length_cons]
      exact Nat.succ_le_succ (walkConflictChain_length_le h)
  | e :: rest, some nextC :: acts, cur, out, h => by
      simp only [walkConflictChain] at h
      cases hr : e.reason? with
      | none => rw [hr] at h; cases h
      | some rIdx =>
          rw [hr] at h
          dsimp only at h
          cases hg : db[rIdx]? with
          | none => rw [hg] at h; cases h
          | some rC =>
              rw [hg] at h
              dsimp only at h
              split_ifs at h with hok
              simp only [List.length_cons]
              exact Nat.succ_le_succ (walkConflictChain_length_le h)

/-- Semantic soundness of `walkConflictChain`: any assignment satisfying `db` and `cur`
satisfies the derived clause `out`. -/
theorem walkConflictChain_sound_eval {n : Nat} {db : List (Clause n)} {a : Assignment n}
    (hdb : ∀ c ∈ db, Clause.eval c a = true) :
    ∀ {tr : List (TrailEntry n)} {acts : List (Option (Clause n))} {cur out : Clause n},
      walkConflictChain db tr acts cur = some out →
      Clause.eval cur a = true → Clause.eval out a = true
  | _, [], cur, out, h, hcur => by
      simp only [walkConflictChain] at h
      cases h; exact hcur
  | [], _ :: _, _, _, h, _ => by simp [walkConflictChain] at h
  | e :: rest, none :: acts, cur, out, h, hcur => by
      simp only [walkConflictChain] at h
      split_ifs at h
      exact walkConflictChain_sound_eval hdb h hcur
  | e :: rest, some nextC :: acts, cur, out, h, hcur => by
      simp only [walkConflictChain] at h
      cases hr : e.reason? with
      | none => rw [hr] at h; cases h
      | some rIdx =>
          rw [hr] at h
          dsimp only at h
          cases hg : db[rIdx]? with
          | none => rw [hg] at h; cases h
          | some rC =>
              rw [hg] at h
              dsimp only at h
              split_ifs at h with hok
              simp only [Bool.and_eq_true] at hok
              have hrC := hdb rC (List.mem_of_getElem? hg)
              have hnext := resolveStepBool_sound hok.1.1 hcur hrC
              exact walkConflictChain_sound_eval hdb h hnext

/-- Decidable check that clause `c` is an asserting clause at level `assertLvl > bjLevel`
under trail `tr`: falsified by `tr`, containing a unique literal at `assertLvl`, and
every other literal falsified at level `≤ bjLevel`. -/
def isAssertingClause {n : Nat} (tr : List (TrailEntry n)) (assertLvl bjLevel : Nat)
    (c : Clause n) : Bool :=
  decide (0 < assertLvl) &&
  decide (assertLvl ≤ currentLevel tr) &&
  decide (bjLevel < assertLvl) &&
  c.falsifiedBy (trailAssign tr) &&
  decide ((c.filter (fun lt => decide (trailVarLevel tr lt.var = assertLvl))).length = 1) &&
  c.all (fun lt => decide (trailVarLevel tr lt.var = assertLvl) ||
                   decide (trailVarLevel tr lt.var ≤ bjLevel))

/-- Any asserting clause `c` is unit after non-chronological backjumping to `bjLevel`. -/
theorem unit_of_isAssertingClause {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    {assertLvl bjLevel : Nat} {c : Clause n}
    (hwf : trailWF db tr = true)
    (hass : isAssertingClause tr assertLvl bjLevel c = true) :
    let trBj := tr.dropWhile (fun e => decide (bjLevel < e.level))
    ∃ uipLit ∈ c,
      !(trailHasVar trBj uipLit.var) = true ∧
      ∀ lt ∈ c, lt ≠ uipLit → lt.falsifiedBy (trailAssign trBj) = true := by
  simp only [isAssertingClause, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hass
  obtain ⟨⟨⟨⟨⟨_, _⟩, hbj_lt⟩, hcf⟩, hlen1⟩, hall⟩ := hass
  cases hfilt : c.filter (fun lt => decide (trailVarLevel tr lt.var = assertLvl)) with
  | nil => rw [hfilt] at hlen1; simp at hlen1
  | cons uipLit rest =>
      cases rest with
      | cons _ _ => rw [hfilt] at hlen1; simp at hlen1
      | nil =>
          have huip_filt : uipLit ∈ c.filter (fun lt => decide (trailVarLevel tr lt.var = assertLvl)) := by
            rw [hfilt]; exact List.mem_cons_self
          obtain ⟨huip_mem, huip_lvl⟩ := List.mem_filter.mp huip_filt
          have huip_eq : trailVarLevel tr uipLit.var = assertLvl := of_decide_eq_true huip_lvl
          have hnin : !(trailHasVar (tr.dropWhile (fun e => decide (bjLevel < e.level)))
              uipLit.var) = true := by
            rw [dropWhile_unassigns_gt bjLevel hwf (v := uipLit.var) (by omega)]
            rfl
          refine ⟨uipLit, huip_mem, hnin, fun lt hlt hne => ?_⟩
          have hnot_eq : trailVarLevel tr lt.var ≠ assertLvl := by
            intro heq
            have hin : lt ∈ c.filter (fun l => decide (trailVarLevel tr l.var = assertLvl)) :=
              List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩
            rw [hfilt, List.mem_singleton] at hin
            exact hne hin
          have hle_bj : trailVarLevel tr lt.var ≤ bjLevel := by
            rcases hall lt hlt with h1 | h2
            · exact absurd h1 hnot_eq
            · exact h2
          have hf_tr := (Clause.falsifiedBy_iff (trailAssign tr) c).mp hcf lt hlt
          exact dropWhile_preserves_falsified_le bjLevel hwf (beq_iff_eq.mpr hf_tr) hle_bj

/-- Maximum decision level among literals in clause `c` under trail `tr` (`0` on `[]`). -/
def maxLitLevel {n : Nat} (tr : List (TrailEntry n)) (c : Clause n) : Nat :=
  c.foldl (fun m lt => max m (trailVarLevel tr lt.var)) 0

/-- Every literal in `c` has trail level at most `maxLitLevel tr c`. -/
theorem trailVarLevel_le_maxLitLevel {n : Nat} {tr : List (TrailEntry n)} {c : Clause n}
    {lt : Lit n} (hlt : lt ∈ c) : trailVarLevel tr lt.var ≤ maxLitLevel tr c := by
  suffices h : ∀ (cs : Clause n) (init : Nat),
      init ≤ cs.foldl (fun m l => max m (trailVarLevel tr l.var)) init ∧
      ∀ x ∈ cs, trailVarLevel tr x.var ≤ cs.foldl (fun m l => max m (trailVarLevel tr l.var)) init from
    (h c 0).2 lt hlt
  intro cs
  induction cs with
  | nil => intro init; exact ⟨Nat.le_refl _, fun _ hx => by cases hx⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (trailVarLevel tr d.var))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih1
      · exact ih2 x hmem

/-- When `0 < maxLitLevel tr c`, at least one literal of `c` attains level `maxLitLevel tr c`. -/
theorem exists_lit_at_maxLitLevel {n : Nat} {tr : List (TrailEntry n)} :
    ∀ {c : Clause n}, 0 < maxLitLevel tr c →
      ∃ lt ∈ c, trailVarLevel tr lt.var = maxLitLevel tr c := by
  suffices h : ∀ (cs : Clause n) (init : Nat),
      (init = cs.foldl (fun m l => max m (trailVarLevel tr l.var)) init) ∨
      (∃ lt ∈ cs, trailVarLevel tr lt.var =
        cs.foldl (fun m l => max m (trailVarLevel tr l.var)) init) by
    intro c hpos
    rcases h c 0 with heq | hex
    · dsimp only [maxLitLevel] at hpos; rw [← heq] at hpos; omega
    · exact hex
  intro cs
  induction cs with
  | nil => intro init; exact Or.inl rfl
  | cons d ds ih =>
      intro init
      dsimp only [List.foldl]
      rcases ih (max init (trailVarLevel tr d.var)) with heq | ⟨lt, hmem, hlt⟩
      · by_cases hle : init ≤ trailVarLevel tr d.var
        · right
          refine ⟨d, List.mem_cons_self, ?_⟩
          rw [← heq, Nat.max_eq_right hle]
        · left
          rw [← heq, Nat.max_eq_left (Nat.le_of_not_ge hle)]
      · exact Or.inr ⟨lt, List.mem_cons_of_mem _ hmem, hlt⟩

/-- Maximum literal level strictly below `L` in clause `c` (`0` if none exist). -/
def maxBelowLevel {n : Nat} (tr : List (TrailEntry n)) (L : Nat) (c : Clause n) : Nat :=
  c.foldl (fun m lt => if trailVarLevel tr lt.var = L then m else max m (trailVarLevel tr lt.var)) 0

/-- Every literal of `c` at level `≠ L` has level `≤ maxBelowLevel tr L c`,
and `maxBelowLevel < L` when `0 < L` and all literals are `≤ L`. -/
theorem maxBelowLevel_spec {n : Nat} {tr : List (TrailEntry n)} {L : Nat} (hL : 0 < L)
    {c : Clause n} (hle : ∀ lt ∈ c, trailVarLevel tr lt.var ≤ L) :
    maxBelowLevel tr L c < L ∧
    ∀ lt ∈ c, trailVarLevel tr lt.var ≠ L → trailVarLevel tr lt.var ≤ maxBelowLevel tr L c := by
  suffices h : ∀ (cs : Clause n) (init : Nat), init < L → (∀ lt ∈ cs, trailVarLevel tr lt.var ≤ L) →
      let res := cs.foldl (fun m lt =>
        if trailVarLevel tr lt.var = L then m else max m (trailVarLevel tr lt.var)) init
      init ≤ res ∧ res < L ∧
      ∀ lt ∈ cs, trailVarLevel tr lt.var ≠ L → trailVarLevel tr lt.var ≤ res from
    let r := h c 0 hL hle
    ⟨r.2.1, r.2.2⟩
  intro cs
  induction cs with
  | nil => intro init hi _; exact ⟨Nat.le_refl _, hi, fun _ hx _ => by cases hx⟩
  | cons d ds ih =>
      intro init hi hcs
      have hd_le := hcs d List.mem_cons_self
      by_cases hdeq : trailVarLevel tr d.var = L
      · dsimp only [List.foldl]; simp only [hdeq, ↓reduceIte]
        obtain ⟨ih1, ih2, ih3⟩ := ih init hi (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
        refine ⟨ih1, ih2, fun x hx hne => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd hdeq hne
        · exact ih3 x hmem hne
      · have hmax_lt : max init (trailVarLevel tr d.var) < L := by
          have : trailVarLevel tr d.var < L := Nat.lt_of_le_of_ne hd_le hdeq
          exact Nat.max_lt.mpr ⟨hi, this⟩
        dsimp only [List.foldl]; simp only [hdeq, ↓reduceIte]
        obtain ⟨ih1, ih2, ih3⟩ := ih (max init (trailVarLevel tr d.var)) hmax_lt
          (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih1, ih2, fun x hx hne => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right _ _) ih1
        · exact ih3 x hmem hne

/-- Constructive `1UIP` reverse-trail conflict resolver: stops as soon as `≤ 1` literal of `cur`
remains at target level `L > 0`. -/
def extract1UIPActions {n : Nat} (db : List (Clause n)) (L : Nat) :
    List (TrailEntry n) → Clause n → List (Option (Clause n)) × Clause n
  | [], cur => ([], cur)
  | e :: rest, cur =>
      if decide ((cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length ≤ 1)
      then ([], cur)
      else if memBool (litNeg e.entryLit) cur then
        match e.reason? with
        | none => ([], cur)
        | some rIdx =>
            match db[rIdx]? with
            | none => ([], cur)
            | some rC =>
                let nextC := resolveOnVar cur rC e.entryLit.var
                let res := extract1UIPActions db L rest nextC
                (some nextC :: res.1, res.2)
      else
        let res := extract1UIPActions db L rest cur
        (none :: res.1, res.2)

/-- Constructive level-`0` conflict resolver eliminating all level-`0` propagated literals to `[]`. -/
def extractEmptyLevel0Actions {n : Nat} (db : List (Clause n)) :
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
                let res := extractEmptyLevel0Actions db rest nextC
                (some nextC :: res.1, res.2)
      else
        let res := extractEmptyLevel0Actions db rest cur
        (none :: res.1, res.2)

private theorem trailVarLevel_suffix_eq {n : Nat} {db : List (Clause n)} :
    ∀ {tr pref suf : List (TrailEntry n)}, trailWF db tr = true →
      tr = pref ++ suf → ∀ {lt : Lit n},
        lt.falsifiedBy (trailAssign suf) = true →
        trailVarLevel suf lt.var = trailVarLevel tr lt.var
  | _, [], _, _, heq, _, _ => by cases heq; rfl
  | e :: rest, p :: pref, suf, hwf, heq, lt, hf => by
      cases heq
      have hhas : trailHasVar (pref ++ suf) lt.var = true := by
        obtain ⟨e', he', hl'⟩ := mem_litNeg_of_falsifiedBy_trail hf
        exact trailHasVar_eq_true.mpr ⟨e', List.mem_append_right pref he', by rw [hl']; rfl⟩
      have hnin : trailHasVar (pref ++ suf) e.entryLit.var = false := by
        simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true'] at hwf
        exact hwf.1.1
      have hne : e.entryLit.var ≠ lt.var := fun h => by
        rw [h, hhas] at hnin; cases hnin
      rw [trailVarLevel_cons_ne e _ hne]
      exact trailVarLevel_suffix_eq (trailWF_tail hwf) rfl hf

private theorem filter_trailVarLevel_cons_eq {n : Nat} (e : TrailEntry n) (rest : List (TrailEntry n))
    (L : Nat) :
    ∀ (cur : Clause n), (∀ lt ∈ cur, lt.var ≠ e.entryLit.var) →
      cur.filter (fun lt => decide (trailVarLevel rest lt.var = L)) =
      cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))
  | [], _ => rfl
  | d :: ds, hno => by
      have hne := hno d List.mem_cons_self
      have hl := trailVarLevel_cons_ne e rest hne.symm
      have hrest := filter_trailVarLevel_cons_eq e rest L ds (fun l hl' => hno l (List.mem_cons_of_mem _ hl'))
      dsimp only [List.filter]
      rw [hl, hrest]

private theorem trailWF_append_right {n : Nat} {db : List (Clause n)} :
    ∀ {pref suf : List (TrailEntry n)}, trailWF db (pref ++ suf) = true → trailWF db suf = true
  | [], _, h => h
  | _ :: _, _, h => trailWF_append_right (trailWF_tail h)

private theorem clause_falsifiedBy_append_right {n : Nat} {db : List (Clause n)} :
    ∀ {pref suf : List (TrailEntry n)} {c : Clause n},
      trailWF db (pref ++ suf) = true →
      c.falsifiedBy (trailAssign suf) = true →
      c.falsifiedBy (trailAssign (pref ++ suf)) = true
  | [], _, _, _, hf => hf
  | _ :: _, _, _, hwf, hf =>
      clause_falsifiedBy_cons hwf (clause_falsifiedBy_append_right (trailWF_tail hwf) hf)

private theorem resolveOnVar_preserves_one_at_L {n : Nat} {db : List (Clause n)}
    {e : TrailEntry n} {rest : List (TrailEntry n)} {rC cur : Clause n} {L : Nat}
    (_hwf : trailWF db (e :: rest) = true)
    (hnd : cur.Nodup)
    (hcur_f : cur.falsifiedBy (trailAssign (e :: rest)) = true)
    (hgt1 : 1 < (cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length)
    (_hno_v : ∀ lt ∈ resolveOnVar cur rC e.entryLit.var, lt.var ≠ e.entryLit.var)
    (_hf_rest : (resolveOnVar cur rC e.entryLit.var).falsifiedBy (trailAssign rest) = true) :
    1 ≤ ((resolveOnVar cur rC e.entryLit.var).filter
      (fun lt => decide (trailVarLevel rest lt.var = L))).length := by
  rcases hfilt : cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) with
    _ | ⟨x, _ | ⟨y, ys⟩⟩
  · have hlt1 : 1 < (cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length := hgt1
    rw [hfilt] at hlt1
    simp at hlt1
  · have hlt1 : 1 < (cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length := hgt1
    rw [hfilt] at hlt1
    simp at hlt1
  · have hnd_f : (x :: y :: ys).Nodup := by rw [← hfilt]; exact hnd.filter _
    have hxy : x ≠ y := fun heq => by
      subst heq
      exact (List.nodup_cons.mp hnd_f).1 List.mem_cons_self
    have hfx : x ∈ cur ∧ trailVarLevel (e :: rest) x.var = L := by
      have hm := List.mem_filter.mp (by rw [hfilt]; exact List.mem_cons_self :
        x ∈ cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)))
      exact ⟨hm.1, of_decide_eq_true hm.2⟩
    have hfy : y ∈ cur ∧ trailVarLevel (e :: rest) y.var = L := by
      have hm := List.mem_filter.mp (by rw [hfilt]; exact List.mem_cons_of_mem x List.mem_cons_self :
        y ∈ cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)))
      exact ⟨hm.1, of_decide_eq_true hm.2⟩
    have hne_one : x.var ≠ e.entryLit.var ∨ y.var ≠ e.entryLit.var := by
      by_cases hx : x.var = e.entryLit.var
      · by_cases hy : y.var = e.entryLit.var
        · exfalso
          have hxf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcur_f x hfx.1)
          have hyf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcur_f y hfy.1)
          change x.falsifiedBy (assignSet (trailAssign rest) e.entryLit.var e.entryLit.sign) = true at hxf
          change y.falsifiedBy (assignSet (trailAssign rest) e.entryLit.var e.entryLit.sign) = true at hyf
          rw [lit_falsifiedBy_assignSet_self _ e.entryLit x hx] at hxf
          rw [lit_falsifiedBy_assignSet_self _ e.entryLit y hy] at hyf
          have hxe := of_decide_eq_true hxf
          have hye := of_decide_eq_true hyf
          exact hxy (hxe.trans hye.symm)
        · exact Or.inr hy
      · exact Or.inl hx
    rcases hne_one with hne | hne
    · have hmem_r : x ∈ resolveOnVar cur rC e.entryLit.var :=
        mem_resolveOnVar.mpr ⟨Or.inl hfx.1, hne⟩
      have hlvl : trailVarLevel rest x.var = L := by
        have h := trailVarLevel_cons_ne e rest hne.symm
        rw [← h, hfx.2]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem_r, decide_eq_true hlvl⟩)
    · have hmem_r : y ∈ resolveOnVar cur rC e.entryLit.var :=
        mem_resolveOnVar.mpr ⟨Or.inl hfy.1, hne⟩
      have hlvl : trailVarLevel rest y.var = L := by
        have h := trailVarLevel_cons_ne e rest hne.symm
        rw [← h, hfy.2]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem_r, decide_eq_true hlvl⟩)

/-- Correctness of `extract1UIPActions`: given any trail prefix/suffix satisfying `trailWF` and
`1 ≤ countAtLevel L cur` with all levels `≤ L`, produces a valid `walkConflictChain` and asserting clause. -/
theorem extract1UIPActions_valid {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)}
    (hwf_tr : trailWF db tr = true) {L : Nat} (hL : 0 < L) :
    ∀ {pref suf : List (TrailEntry n)} {cur : Clause n},
      tr = pref ++ suf →
      cur.Nodup →
      cur.falsifiedBy (trailAssign suf) = true →
      (∀ lt ∈ cur, trailVarLevel suf lt.var ≤ L) →
      1 ≤ (cur.filter (fun lt => decide (trailVarLevel suf lt.var = L))).length →
      let res := extract1UIPActions db L suf cur
      walkConflictChain db suf res.1 cur = some res.2 ∧
      isAssertingClause tr L (maxBelowLevel tr L res.2) res.2 = true := by
  intro pref suf
  induction suf generalizing pref with
  | nil =>
      intro cur heq hnd hcf hle hcnt
      exfalso
      have hnil : cur = [] := (Clause.falsifiedBy_emptyAssign_iff cur).mp hcf
      subst hnil
      simp at hcnt
  | cons e rest ih =>
      intro cur heq hnd hcf hle hcnt
      have hwf_suf : trailWF db (e :: rest) = true := by
        have htr := hwf_tr
        rw [heq] at htr
        exact trailWF_append_right htr
      dsimp only [extract1UIPActions]
      by_cases hstop : (cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length ≤ 1
      · simp only [decide_eq_true hstop, ↓reduceIte]
        dsimp only [walkConflictChain]
        refine ⟨rfl, ?_⟩
        have hlen1 : (cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length = 1 :=
          Nat.le_antisymm hstop hcnt
        have htr_eq : ∀ lt ∈ cur, trailVarLevel tr lt.var = trailVarLevel (e :: rest) lt.var := fun lt hlt =>
          (trailVarLevel_suffix_eq hwf_tr heq
            (beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt))).symm
        have hfilt_eq : cur.filter (fun lt => decide (trailVarLevel tr lt.var = L)) =
            cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) := by
          clear hstop hlen1 hcnt
          induction cur with
          | nil => rfl
          | cons d ds ihd =>
              have h1 := htr_eq d List.mem_cons_self
              have hrest := ihd (List.nodup_cons.mp hnd).2
                ((Clause.falsifiedBy_iff _ _).mpr fun l hl =>
                  (Clause.falsifiedBy_iff _ _).mp hcf l (List.mem_cons_of_mem _ hl))
                (fun l hl => hle l (List.mem_cons_of_mem _ hl))
                (fun l hl => htr_eq l (List.mem_cons_of_mem _ hl))
              dsimp only [List.filter]
              rw [h1, hrest]
        have htr_le : ∀ lt ∈ cur, trailVarLevel tr lt.var ≤ L := fun lt hlt => by
          rw [htr_eq lt hlt]; exact hle lt hlt
        obtain ⟨hbj_lt, hbj_le⟩ := maxBelowLevel_spec hL htr_le
        have hL_le_tr : L ≤ currentLevel tr := by
          have hpos : 0 < (cur.filter (fun lt => decide (trailVarLevel tr lt.var = L))).length := by
            rw [hfilt_eq]; exact hcnt
          rcases hfl : cur.filter (fun lt => decide (trailVarLevel tr lt.var = L)) with _ | ⟨x, _⟩
          · rw [hfl] at hpos; cases hpos
          · have hmx := List.mem_filter.mp (by rw [hfl]; exact List.mem_cons_self :
                x ∈ cur.filter (fun lt => decide (trailVarLevel tr lt.var = L)))
            rw [← of_decide_eq_true hmx.2]
            exact trailVarLevel_le_currentLevel hwf_tr x.var
        have hcf_tr : cur.falsifiedBy (trailAssign tr) = true := by
          have hwf' := hwf_tr
          rw [heq] at hwf' ⊢
          exact clause_falsifiedBy_append_right hwf' hcf
        simp only [isAssertingClause, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true]
        refine ⟨⟨⟨⟨⟨hL, hL_le_tr⟩, hbj_lt⟩, hcf_tr⟩, ?_⟩, ?_⟩
        · rw [hfilt_eq]; exact hlen1
        · intro lt hlt
          by_cases heql : trailVarLevel tr lt.var = L
          · exact Or.inl heql
          · exact Or.inr (hbj_le lt hlt heql)
      · simp only [decide_eq_false hstop, Bool.false_eq_true, ↓reduceIte]
        have hgt1 : 1 < (cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length :=
          Nat.lt_of_not_ge hstop
        by_cases hneg : litNeg e.entryLit ∈ cur
        · simp only [memBool_iff.mpr hneg, ↓reduceIte]
          have he_lvl : e.level = L := by
            have hle_e : e.level ≤ L := by
              have h := hle (litNeg e.entryLit) hneg
              rwa [litNeg_var, trailVarLevel_cons_self] at h
            by_cases heqL : e.level = L
            · exact heqL
            · exfalso
              have hlt_L : e.level < L := Nat.lt_of_le_of_ne hle_e heqL
              have hpos : 0 < (cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L))).length :=
                Nat.lt_trans (Nat.zero_lt_succ 0) hgt1
              rcases hfl : cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)) with _ | ⟨x, _⟩
              · rw [hfl] at hpos; cases hpos
              · have hx := List.mem_filter.mp (by rw [hfl]; exact List.mem_cons_self :
                    x ∈ cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)))
                have hxl := of_decide_eq_true hx.2
                have hx_le : trailVarLevel (e :: rest) x.var ≤ e.level := by
                  by_cases hxe : e.entryLit.var = x.var
                  · rw [← hxe, trailVarLevel_cons_self]
                  · rw [trailVarLevel_cons_ne e rest hxe]
                    have hxf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf x hx.1
                    dsimp only [trailAssign] at hxf
                    rw [assignSet_ne _ (Ne.symm hxe)] at hxf
                    obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some hxf
                    have he'l := trailVarLevel_of_mem (trailWF_tail hwf_suf) e' he'
                    have hv' : e'.entryLit.var = x.var := by rw [hl']
                    rw [← hv', he'l]
                    exact Nat.le_trans (trailWF_le_currentLevel hwf_suf e' (List.mem_cons_of_mem _ he'))
                      (Nat.le_refl _)
                omega
          cases hr : e.reason? with
          | none =>
              exfalso
              have hrest_lt : ∀ e' ∈ rest, e'.level < L := by
                simp only [trailWF, hr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf_suf
                intro e' he'; rw [← he_lvl]; exact hwf_suf.1.2.2 e' he'
              have hsub_one : ∀ x ∈ cur.filter (fun lt => decide (trailVarLevel (e :: rest) lt.var = L)),
                  x ∈ [litNeg e.entryLit] := by
                intro x hx
                obtain ⟨hx_mem, hx_lvl⟩ := List.mem_filter.mp hx
                have hxeq := of_decide_eq_true hx_lvl
                have hxvar : x.var = e.entryLit.var := by
                  by_contra hne
                  rw [trailVarLevel_cons_ne e rest (Ne.symm hne)] at hxeq
                  have hxf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf x hx_mem
                  dsimp only [trailAssign] at hxf
                  rw [assignSet_ne _ hne] at hxf
                  obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some hxf
                  have he'l := trailVarLevel_of_mem (trailWF_tail hwf_suf) e' he'
                  have hv' : e'.entryLit.var = x.var := by rw [hl']
                  have hlt_x := hrest_lt e' he'
                  rw [← hv', he'l] at hxeq
                  omega
                have hxf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf x hx_mem)
                change x.falsifiedBy (assignSet (trailAssign rest) e.entryLit.var e.entryLit.sign) = true at hxf
                rw [lit_falsifiedBy_assignSet_self _ e.entryLit x hxvar] at hxf
                exact List.mem_singleton.mpr (of_decide_eq_true hxf)
              have hle1 := nodup_length_le_of_subset _ [litNeg e.entryLit] (hnd.filter _) hsub_one
              simp at hle1
              omega
          | some rIdx =>
              have hunit_r : isUnitReason db rest e.entryLit rIdx = true := by
                simp only [trailWF, hr, Bool.and_eq_true] at hwf_suf
                exact hwf_suf.1.2.2
              cases hg : db[rIdx]? with
              | none => dsimp [isUnitReason] at hunit_r; rw [hg] at hunit_r; cases hunit_r
              | some rC =>
                  obtain ⟨hstep, hnov, hfr⟩ := resolveOnVar_step_valid hwf_suf hcf hg hunit_r hneg
                  have hno_v : ∀ lt ∈ resolveOnVar cur rC e.entryLit.var, lt.var ≠ e.entryLit.var := fun lt hlt =>
                    of_decide_eq_true (List.all_eq_true.mp hnov lt hlt)
                  have hle_next : ∀ lt ∈ resolveOnVar cur rC e.entryLit.var, trailVarLevel rest lt.var ≤ L := by
                    intro lt hlt
                    have hf_lt := (Clause.falsifiedBy_iff (trailAssign rest) _).mp hfr lt hlt
                    obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some hf_lt
                    have he'l := trailVarLevel_of_mem (trailWF_tail hwf_suf) e' he'
                    have hv' : e'.entryLit.var = lt.var := by rw [hl']
                    rw [← hv', he'l, ← he_lvl]
                    exact trailWF_le_currentLevel hwf_suf e' (List.mem_cons_of_mem _ he')
                  have hcnt_next := resolveOnVar_preserves_one_at_L hwf_suf hnd hcf hgt1 hno_v hfr
                  have hih := ih (pref := pref ++ [e]) (cur := resolveOnVar cur rC e.entryLit.var)
                    (by rw [heq, List.append_assoc, List.singleton_append])
                    (nodup_resolveOnVar _ _ _) hfr hle_next hcnt_next
                  dsimp only
                  rw [hg]; dsimp only
                  dsimp only [walkConflictChain]
                  rw [hr]; dsimp only; rw [hg]; dsimp only
                  have hcond : (resolveStepBool cur rC e.entryLit (resolveOnVar cur rC e.entryLit.var) &&
                      (resolveOnVar cur rC e.entryLit.var).all (fun lt => decide (lt.var ≠ e.entryLit.var)) &&
                      (resolveOnVar cur rC e.entryLit.var).falsifiedBy (trailAssign rest)) = true := by
                    simp only [Bool.and_eq_true]
                    exact ⟨⟨hstep, hnov⟩, hfr⟩
                  simp only [hcond, ↓reduceIte]
                  exact hih
        · simp only [memBool_false_iff.mpr hneg, Bool.false_eq_true, ↓reduceIte]
          have hno_v : ∀ lt ∈ cur, lt.var ≠ e.entryLit.var := by
            intro lt hlt heqv
            have hf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt)
            change lt.falsifiedBy (assignSet (trailAssign rest) e.entryLit.var e.entryLit.sign) = true at hf
            rw [lit_falsifiedBy_assignSet_self _ e.entryLit lt heqv] at hf
            rw [of_decide_eq_true hf] at hlt
            exact hneg hlt
          have hcur_all : cur.all (fun lt => decide (lt.var ≠ e.entryLit.var)) = true :=
            List.all_eq_true.mpr fun lt hlt => decide_eq_true (hno_v lt hlt)
          have hcf_rest : cur.falsifiedBy (trailAssign rest) = true := by
            refine (Clause.falsifiedBy_iff (trailAssign rest) cur).mpr fun lt hlt => ?_
            have hf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt
            dsimp only [trailAssign] at hf ⊢
            rwa [assignSet_ne _ (hno_v lt hlt)] at hf
          have hle_rest : ∀ lt ∈ cur, trailVarLevel rest lt.var ≤ L := fun lt hlt => by
            rw [← trailVarLevel_cons_ne e rest (hno_v lt hlt).symm]
            exact hle lt hlt
          have hcnt_rest : 1 ≤ (cur.filter (fun lt => decide (trailVarLevel rest lt.var = L))).length := by
            rw [filter_trailVarLevel_cons_eq e rest L cur hno_v]
            exact hcnt
          have hih := ih (pref := pref ++ [e]) (cur := cur)
            (by rw [heq, List.append_assoc, List.singleton_append])
            hnd hcf_rest hle_rest hcnt_rest
          dsimp only [walkConflictChain]
          simp only [hcur_all, ↓reduceIte]
          exact hih

/-- Correctness of `extractEmptyLevel0Actions`: when every literal in `cur` is at level `0`,
resolving backwards along `tr` always yields `[]`. -/
theorem extractEmptyLevel0Actions_valid {n : Nat} {db : List (Clause n)}
    {tr : List (TrailEntry n)} (hwf_tr : trailWF db tr = true) :
    ∀ {pref suf : List (TrailEntry n)} {cur : Clause n},
      tr = pref ++ suf →
      cur.falsifiedBy (trailAssign suf) = true →
      (∀ lt ∈ cur, trailVarLevel suf lt.var = 0) →
      let res := extractEmptyLevel0Actions db suf cur
      walkConflictChain db suf res.1 cur = some [] ∧ res.2 = [] := by
  intro pref suf
  induction suf generalizing pref with
  | nil =>
      intro cur _ hcf _
      have hnil : cur = [] := (Clause.falsifiedBy_emptyAssign_iff cur).mp hcf
      subst hnil
      exact ⟨rfl, rfl⟩
  | cons e rest ih =>
      intro cur heq hcf hzero
      have hwf_suf : trailWF db (e :: rest) = true := by
        have htr := hwf_tr
        rw [heq] at htr
        exact trailWF_append_right htr
      dsimp only [extractEmptyLevel0Actions]
      by_cases hneg : litNeg e.entryLit ∈ cur
      · simp only [memBool_iff.mpr hneg, ↓reduceIte]
        have he_zero : e.level = 0 := by
          have hz := hzero (litNeg e.entryLit) hneg
          rwa [litNeg_var, trailVarLevel_cons_self] at hz
        cases hr : e.reason? with
        | none =>
            exfalso
            simp only [trailWF, hr, Bool.and_eq_true, decide_eq_true_eq] at hwf_suf
            omega
        | some rIdx =>
            have hunit_r : isUnitReason db rest e.entryLit rIdx = true := by
              simp only [trailWF, hr, Bool.and_eq_true] at hwf_suf
              exact hwf_suf.1.2.2
            cases hg : db[rIdx]? with
            | none => dsimp [isUnitReason] at hunit_r; rw [hg] at hunit_r; cases hunit_r
            | some rC =>
                obtain ⟨hstep, hnov, hfr⟩ := resolveOnVar_step_valid hwf_suf hcf hg hunit_r hneg
                have hzero_next : ∀ lt ∈ resolveOnVar cur rC e.entryLit.var, trailVarLevel rest lt.var = 0 := by
                  intro lt hlt
                  have hf_lt := (Clause.falsifiedBy_iff (trailAssign rest) _).mp hfr lt hlt
                  obtain ⟨e', he', hl'⟩ := mem_of_trailAssign_some hf_lt
                  have he'l := trailVarLevel_of_mem (trailWF_tail hwf_suf) e' he'
                  have hv' : e'.entryLit.var = lt.var := by rw [hl']
                  have hle0 := trailWF_le_currentLevel hwf_suf e' (List.mem_cons_of_mem _ he')
                  dsimp only [currentLevel] at hle0
                  rw [← hv', he'l]
                  omega
                have hih := ih (pref := pref ++ [e]) (cur := resolveOnVar cur rC e.entryLit.var)
                  (by rw [heq, List.append_assoc, List.singleton_append]) hfr hzero_next
                dsimp only
                rw [hg]; dsimp only
                dsimp only [walkConflictChain]
                rw [hr]; dsimp only; rw [hg]; dsimp only
                have hcond : (resolveStepBool cur rC e.entryLit (resolveOnVar cur rC e.entryLit.var) &&
                    (resolveOnVar cur rC e.entryLit.var).all (fun lt => decide (lt.var ≠ e.entryLit.var)) &&
                    (resolveOnVar cur rC e.entryLit.var).falsifiedBy (trailAssign rest)) = true := by
                  simp only [Bool.and_eq_true]
                  exact ⟨⟨hstep, hnov⟩, hfr⟩
                simp only [hcond, ↓reduceIte]
                exact hih
      · simp only [memBool_false_iff.mpr hneg, Bool.false_eq_true, ↓reduceIte]
        have hno_v : ∀ lt ∈ cur, lt.var ≠ e.entryLit.var := by
          intro lt hlt heqv
          have hf := beq_iff_eq.mpr ((Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt)
          change lt.falsifiedBy (assignSet (trailAssign rest) e.entryLit.var e.entryLit.sign) = true at hf
          rw [lit_falsifiedBy_assignSet_self _ e.entryLit lt heqv] at hf
          rw [of_decide_eq_true hf] at hlt
          exact hneg hlt
        have hcur_all : cur.all (fun lt => decide (lt.var ≠ e.entryLit.var)) = true :=
          List.all_eq_true.mpr fun lt hlt => decide_eq_true (hno_v lt hlt)
        have hcf_rest : cur.falsifiedBy (trailAssign rest) = true := by
          refine (Clause.falsifiedBy_iff (trailAssign rest) cur).mpr fun lt hlt => ?_
          have hf := (Clause.falsifiedBy_iff (trailAssign (e :: rest)) cur).mp hcf lt hlt
          dsimp only [trailAssign] at hf ⊢
          rwa [assignSet_ne _ (hno_v lt hlt)] at hf
        have hzero_rest : ∀ lt ∈ cur, trailVarLevel rest lt.var = 0 := fun lt hlt => by
          rw [← trailVarLevel_cons_ne e rest (hno_v lt hlt).symm]
          exact hzero lt hlt
        have hih := ih (pref := pref ++ [e]) (cur := cur)
          (by rw [heq, List.append_assoc, List.singleton_append]) hcf_rest hzero_rest
        dsimp only [walkConflictChain]
        simp only [hcur_all, ↓reduceIte]
        exact hih

/-! ## Section 3: `CDCLState`, `CDCLStep`, `CDCLRefutation`, Soundness, & `CDCL ≤_p DAGRes` -/

/-- A single transition of a CDCL solver with restarts. -/
inductive CDCLStep (n : Nat) where
  -- Decide unassigned literal `l` at decision level `currentLevel + 1`.
  | decide (l : Lit n)
  -- Unit-propagate literal `l` from clause `db[rIdx]` at the current decision level.
  | unitProp (rIdx : Nat) (l : Lit n)
  -- Reverse-trail `1UIP` conflict analysis deriving asserting `learned` and backjumping to `bjLevel`.
  | learn1UIP (startIdx : Nat) (actions : List (Option (Clause n)))
      (learned : Clause n) (assertLvl bjLevel : Nat)
  -- Reverse-trail conflict resolution deriving the empty clause `[]`.
  | closeAtLevel0 (startIdx : Nat) (actions : List (Option (Clause n)))
  -- Restart: discard the current assignment trail (`tr := []`) while keeping all learned clauses.
  | restart
  deriving DecidableEq, Repr

/-- Solver state consisting of the clause database `db` and current assignment trail `tr`. -/
structure CDCLState (n : Nat) where
  -- Active database of input and learned clauses.
  db : List (Clause n)
  -- Current assignment trail (newest-first).
  tr : List (TrailEntry n)
  deriving DecidableEq, Repr

/-- Decidable step validity guard for `CDCLStep n` from state `st`. -/
def CDCLStep.isValid {n : Nat} (st : CDCLState n) : CDCLStep n → Bool
  | .decide l => !(trailHasVar st.tr l.var)
  | .unitProp rIdx l => isUnitReason st.db st.tr l rIdx
  | .learn1UIP startIdx actions learned assertLvl bjLevel =>
      match st.db[startIdx]? with
      | none => false
      | some c₀ =>
          c₀.falsifiedBy (trailAssign st.tr) &&
          (walkConflictChain st.db st.tr actions (dedupLits c₀) == some learned) &&
          isAssertingClause st.tr assertLvl bjLevel learned
  | .closeAtLevel0 startIdx actions =>
      match st.db[startIdx]? with
      | none => false
      | some c₀ =>
          c₀.falsifiedBy (trailAssign st.tr) &&
          (walkConflictChain st.db st.tr actions (dedupLits c₀) == some [])
  | .restart => true

private def dropAboveLevel {n : Nat} (bjLevel : Nat) (tr : List (TrailEntry n)) :
    List (TrailEntry n) :=
  tr.dropWhile (fun e => decide (bjLevel < e.level))

/-- Execute a `CDCLStep n` transition on solver state `st`. -/
def CDCLStep.apply {n : Nat} (st : CDCLState n) : CDCLStep n → CDCLState n
  | .decide l => { st with tr := ⟨l, currentLevel st.tr + 1, none⟩ :: st.tr }
  | .unitProp rIdx l => { st with tr := ⟨l, currentLevel st.tr, some rIdx⟩ :: st.tr }
  | .learn1UIP _ _ learned _ bjLevel =>
      { db := st.db ++ [learned]
        tr := dropAboveLevel bjLevel st.tr }
  | .closeAtLevel0 _ _ => { st with db := st.db ++ [[]] }
  | .restart => { st with tr := [] }

/-- Validate a sequence of `CDCLStep n` transitions from state `st`. -/
def cdclStepsValid {n : Nat} : CDCLState n → List (CDCLStep n) → Bool
  | _, [] => true
  | st, s :: ss => s.isValid st && cdclStepsValid (s.apply st) ss

/-- Execute a sequence of `CDCLStep n` transitions from state `st`. -/
def cdclExec {n : Nat} : CDCLState n → List (CDCLStep n) → CDCLState n
  | st, [] => st
  | st, s :: ss => cdclExec (s.apply st) ss

/-- Applying a valid `CDCLStep` preserves `trailWF`. -/
theorem trailWF_step {n : Nat} {st : CDCLState n} {s : CDCLStep n}
    (hwf : trailWF st.db st.tr = true) (hv : s.isValid st = true) :
    trailWF (s.apply st).db (s.apply st).tr = true := by
  cases s with
  | decide l =>
      dsimp only [CDCLStep.isValid, CDCLStep.apply] at hv ⊢
      simp only [trailWF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨hv, ⟨⟨Nat.succ_pos _, trivial⟩, ?_⟩⟩, hwf⟩
      intro e' he'
      exact Nat.lt_succ_of_le (trailWF_le_currentLevel hwf e' he')
  | unitProp rIdx l =>
      dsimp only [CDCLStep.isValid, CDCLStep.apply] at hv ⊢
      have hnin : trailHasVar st.tr l.var = false := by
        dsimp only [isUnitReason] at hv
        cases hg : st.db[rIdx]? with
        | none => rw [hg] at hv; cases hv
        | some rC =>
            rw [hg] at hv
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
            exact hv.1.2
      simp only [trailWF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨hnin, ⟨⟨trivial, fun e' he' => trailWF_le_currentLevel hwf e' he'⟩, hv⟩⟩, hwf⟩
  | learn1UIP _ _ learned _ bjLevel =>
      dsimp only [CDCLStep.apply, dropAboveLevel]
      exact trailWF_append [learned] (trailWF_dropWhile _ hwf)
  | closeAtLevel0 _ _ =>
      dsimp only [CDCLStep.apply]
      exact trailWF_append [[]] hwf
  | restart => rfl

/-- Valid `CDCL+Restarts` refutation deriving `[]` in the clause database from `cnf`. -/
structure CDCLRefutation {n : Nat} (cnf : CNF n) where
  -- Sequence of valid CDCL transitions (decisions, unit propagations, 1UIP learnings, restarts, level-0 close).
  steps : List (CDCLStep n)
  -- All steps pass `cdclStepsValid` starting from `{ db := cnf, tr := [] }`.
  valid : cdclStepsValid { db := cnf, tr := [] } steps = true
  -- The empty clause `[]` is present in the final clause database.
  refuted : [] ∈ (cdclExec { db := cnf, tr := [] } steps).db

/-- Proof size of a `CDCLRefutation` measured by transition step count `π.steps.length`. -/
def CDCLRefutation.size {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf) : Nat :=
  π.steps.length

/-- Semantic preservation of clause database satisfiability across `cdclStepsValid` (choice-free). -/
theorem cdclStepsValid_sound_eval {n : Nat} {a : Assignment n} :
    ∀ {st : CDCLState n} {steps : List (CDCLStep n)},
      (∀ c ∈ st.db, Clause.eval c a = true) →
      cdclStepsValid st steps = true →
      ∀ c ∈ (cdclExec st steps).db, Clause.eval c a = true
  | _, [], hdb, _, c, hc => hdb c hc
  | st, s :: ss, hdb, hv, c, hc => by
      simp only [cdclStepsValid, Bool.and_eq_true] at hv
      refine cdclStepsValid_sound_eval (st := s.apply st) (fun d hd => ?_) hv.2 c hc
      cases s with
      | decide _ => exact hdb d hd
      | unitProp _ _ => exact hdb d hd
      | restart => exact hdb d hd
      | learn1UIP startIdx actions learned _ _ =>
          dsimp only [CDCLStep.apply] at hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hdb d h1
          · obtain rfl := List.mem_singleton.mp h2
            dsimp only [CDCLStep.isValid] at hv
            cases hg : st.db[startIdx]? with
            | none => rw [hg] at hv; cases hv.1
            | some c₀ =>
                rw [hg] at hv
                simp only [Bool.and_eq_true, beq_iff_eq] at hv
                have hc₀ : Clause.eval c₀ a = true := hdb c₀ (List.mem_of_getElem? hg)
                have hded : Clause.eval (dedupLits c₀) a = true := by
                  obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₀ a).mp hc₀
                  exact (Clause.eval_eq_true_iff _ a).mpr ⟨lt, mem_dedupLits.mpr hlt, hev⟩
                exact walkConflictChain_sound_eval hdb hv.1.1.2 hded
      | closeAtLevel0 startIdx actions =>
          dsimp only [CDCLStep.apply] at hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hdb d h1
          · obtain rfl := List.mem_singleton.mp h2
            dsimp only [CDCLStep.isValid] at hv
            cases hg : st.db[startIdx]? with
            | none => rw [hg] at hv; cases hv.1
            | some c₀ =>
                rw [hg] at hv
                simp only [Bool.and_eq_true, beq_iff_eq] at hv
                have hc₀ : Clause.eval c₀ a = true := hdb c₀ (List.mem_of_getElem? hg)
                have hded : Clause.eval (dedupLits c₀) a = true := by
                  obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₀ a).mp hc₀
                  exact (Clause.eval_eq_true_iff _ a).mpr ⟨lt, mem_dedupLits.mpr hlt, hev⟩
                exact walkConflictChain_sound_eval hdb hv.1.2 hded

/-- **Soundness of `CDCL+Restarts` (`[propext, Quot.sound]`):** any valid `CDCLRefutation cnf`
certifies `CNF.Unsatisfiable cnf`. -/
theorem cdcl_sound {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf) :
    CNF.Unsatisfiable cnf := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso
      have hnil := cdclStepsValid_sound_eval (st := { db := cnf, tr := [] })
        (fun c hc => (CNF.eval_eq_true_iff cnf a).mp ha c hc) π.valid [] π.refuted
      cases hnil

/-- Word-level soundness of `CDCL+Restarts` wired directly to `OptimalProofSystems.unSatWord`. -/
theorem cdcl_sound_unSatWord {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (cdcl_sound π)

/-- `CDCL+Restarts` packaged as a `CNFProofSystem`. -/
def cdclSystem : CNFProofSystem where
  Proof := CDCLRefutation
  size := CDCLRefutation.size
  sound := cdcl_sound

/-! ### Polynomial Translation `CDCL+Restarts ≤_p DAGRes` -/

private theorem dagStepsValid_append {n : Nat} {cnf : CNF n} {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp [dagStepsValid]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc, List.append_assoc,
        List.nil_append]

private structure DAGState {n : Nat} (cnf : CNF n) (db : List (Clause n)) : Type where
  steps : List (DAGResStep n)
  clauses : List (Clause n)
  len_eq : clauses.length = steps.length
  clauses_eq : clauses = steps.map DAGResStep.clause
  valid : dagStepsValid cnf [] steps = true
  dbMap : List Nat
  map_len : dbMap.length = db.length
  map_ok : ∀ (i : Nat) (c : Clause n), db[i]? = some c →
    ∃ idx : Nat, dbMap[i]? = some idx ∧ idx < steps.length ∧ clauses[idx]? = some c

private def dagStatePush {n : Nat} {cnf : CNF n} {db : List (Clause n)} (ds : DAGState cnf db)
    (s : DAGResStep n) (hs : s.isValid cnf ds.clauses = true) :
    { p : DAGState cnf db × Nat //
      p.1.steps.length = ds.steps.length + 1 ∧
      p.2 = ds.steps.length ∧
      p.1.clauses[p.2]? = some s.clause ∧
      ∀ idx c, idx < ds.steps.length → ds.clauses[idx]? = some c → p.1.clauses[idx]? = some c } := by
  let ds' : DAGState cnf db :=
    { steps := ds.steps ++ [s]
      clauses := ds.clauses ++ [s.clause]
      len_eq := by simp [ds.len_eq]
      clauses_eq := by simp [ds.clauses_eq]
      valid := by
        rw [dagStepsValid_append, ds.valid, Bool.true_and, List.nil_append]
        simp only [dagStepsValid, Bool.and_true, ← ds.clauses_eq]
        exact hs
      dbMap := ds.dbMap
      map_len := ds.map_len
      map_ok := fun i c hc => by
        obtain ⟨idx, hidx, hlt, hcl⟩ := ds.map_ok i c hc
        exact ⟨idx, hidx, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hlt, by
          rw [List.getElem?_append_left (by rw [ds.len_eq]; exact hlt), hcl]⟩ }
  refine ⟨(ds', ds.steps.length), by simp [ds'], rfl, ?_, fun idx c hlt hcl => ?_⟩
  · dsimp only [ds']
    rw [List.getElem?_append_right (by rw [ds.len_eq]), ds.len_eq, Nat.sub_self,
      List.getElem?_cons_zero]
  · dsimp only [ds']
    rw [List.getElem?_append_left (by rw [ds.len_eq]; exact hlt), hcl]

private def dagStateAppendDB {n : Nat} {cnf : CNF n} {db : List (Clause n)} (ds : DAGState cnf db)
    (newC : Clause n) (idx : Nat) (hlt : idx < ds.steps.length) (hcl : ds.clauses[idx]? = some newC) :
    DAGState cnf (db ++ [newC]) where
  steps := ds.steps
  clauses := ds.clauses
  len_eq := ds.len_eq
  clauses_eq := ds.clauses_eq
  valid := ds.valid
  dbMap := ds.dbMap ++ [idx]
  map_len := by simp [ds.map_len]
  map_ok := fun i c hc => by
    by_cases hi : i < db.length
    · rw [List.getElem?_append_left hi] at hc
      obtain ⟨j, hj, hjlt, hjcl⟩ := ds.map_ok i c hc
      exact ⟨j, by rw [List.getElem?_append_left (by rw [ds.map_len]; exact hi), hj], hjlt, hjcl⟩
    · have hlen : db.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem?_append_right hlen] at hc
      have hic : i - db.length = 0 := by
        cases hd : i - db.length with
        | zero => rfl
        | succ k => rw [hd, List.getElem?_cons_succ] at hc; cases hc
      rw [hic, List.getElem?_cons_zero] at hc
      cases hc
      have heq : i = db.length := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [ds.map_len]), ds.map_len, Nat.sub_self,
        List.getElem?_cons_zero]
      exact ⟨idx, rfl, hlt, hcl⟩

private def dagStateCastDB {n : Nat} {cnf : CNF n} {db : List (Clause n)} (ds : DAGState cnf db) :
    DAGState cnf db := ds

private def initDAGStateAux {n : Nat} (cnf : CNF n) :
    ∀ (pref : CNF n), (∀ c ∈ pref, c ∈ cnf) →
      { ds : DAGState cnf pref // ds.steps.length = pref.length }
  | [], _ => ⟨{
      steps := []
      clauses := []
      len_eq := rfl
      clauses_eq := rfl
      valid := rfl
      dbMap := []
      map_len := rfl
      map_ok := fun i _ h => by cases i <;> cases h }, rfl⟩
  | c :: cs, hsub =>
      let ⟨ds0, hlen0⟩ := initDAGStateAux cnf cs (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
      let hstep : (DAGResStep.axiomClause c).isValid cnf ds0.clauses = true :=
        decide_eq_true (hsub c List.mem_cons_self)
      let ⟨⟨ds1, idx1⟩, hlen1, _, hcl1, _⟩ := dagStatePush ds0 (.axiomClause c) hstep
      ⟨{
        steps := ds1.steps
        clauses := ds1.clauses
        len_eq := ds1.len_eq
        clauses_eq := ds1.clauses_eq
        valid := ds1.valid
        dbMap := idx1 :: ds1.dbMap
        map_len := by simp [ds1.map_len]
        map_ok := fun i d hd => by
          cases i with
          | zero =>
              cases hd
              exact ⟨idx1, rfl, by rw [hlen1, hlen0]; omega, hcl1⟩
          | succ j =>
              obtain ⟨idx, hidx, hlt, hcl⟩ := ds1.map_ok j d hd
              exact ⟨idx, hidx, hlt, hcl⟩ }, by rw [hlen1, hlen0]; rfl⟩

private def initDAGState {n : Nat} (cnf : CNF n) :
    { ds : DAGState cnf cnf // ds.steps.length = cnf.length } :=
  initDAGStateAux cnf cnf (fun _ hc => hc)

private def compileConflictChain {n : Nat} {cnf : CNF n} {db : List (Clause n)} :
    ∀ (ds : DAGState cnf db) (tr : List (TrailEntry n)) (acts : List (Option (Clause n)))
      (cur : Clause n) (curIdx : Nat),
      curIdx < ds.steps.length →
      ds.clauses[curIdx]? = some cur →
      ∀ {out : Clause n}, walkConflictChain db tr acts cur = some out →
      { p : DAGState cnf db × Nat //
        p.1.steps.length ≤ ds.steps.length + acts.length ∧
        p.2 < p.1.steps.length ∧
        p.1.clauses[p.2]? = some out }
  | ds, _, [], cur, curIdx, hlt, hcl, out, hwalk => by
      simp only [walkConflictChain] at hwalk
      cases hwalk
      exact ⟨(ds, curIdx), Nat.le_refl _, hlt, hcl⟩
  | ds, [], _ :: _, _, _, _, _, _, hwalk => by simp [walkConflictChain] at hwalk
  | ds, e :: rest, none :: acts, cur, curIdx, hlt, hcl, out, hwalk => by
      dsimp only [walkConflictChain] at hwalk
      split_ifs at hwalk
      obtain ⟨p, hlen, hp_lt, hp_cl⟩ :=
        compileConflictChain ds rest acts cur curIdx hlt hcl hwalk
      exact ⟨p, Nat.le_trans hlen (by simp [List.length_cons]), hp_lt, hp_cl⟩
  | ds, e :: rest, some nextC :: acts, cur, curIdx, hlt, hcl, out, hwalk => by
      dsimp only [walkConflictChain] at hwalk
      cases hre : e.reason? with
      | none => rw [hre] at hwalk; cases hwalk
      | some rIdx =>
      rw [hre] at hwalk; dsimp only at hwalk
      cases hgr : db[rIdx]? with
      | none => rw [hgr] at hwalk; cases hwalk
      | some rC =>
      rw [hgr] at hwalk; dsimp only at hwalk
      have hboth : resolveStepBool cur rC e.entryLit nextC = true ∧
          walkConflictChain db rest acts nextC = some out := by
        split_ifs at hwalk with hok
        simp only [Bool.and_eq_true] at hok
        exact ⟨hok.1.1, hwalk⟩
      have hcond := hboth.1
      have hwalk' := hboth.2
      let rDagIdx : Nat := (ds.dbMap[rIdx]?).getD 0
      have hr_spec : rDagIdx < ds.steps.length ∧ ds.clauses[rDagIdx]? = some rC := by
        obtain ⟨idx, hidx, hlt, hcl⟩ := ds.map_ok rIdx rC hgr
        have heq : rDagIdx = idx := by simp [rDagIdx, hidx]
        rw [heq]; exact ⟨hlt, hcl⟩
      have hr_lt := hr_spec.1
      have hr_cl := hr_spec.2
      have hs_pair : { s : DAGResStep n //
          s.isValid cnf ds.clauses = true ∧ s.clause = nextC } := by
        simp only [resolveStepBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, memBool_iff] at hcond
        obtain ⟨⟨⟨hneg, hpos⟩, hL⟩, hR⟩ := hcond
        cases hs : e.entryLit.sign with
        | true =>
            simp only [hs, ↓reduceIte] at hL hR
            let stp := DAGResStep.resolve e.entryLit.var rDagIdx curIdx nextC
            refine ⟨stp, ?_, rfl⟩
            dsimp only [stp, DAGResStep.isValid]
            rw [hr_cl, hcl]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨(by
                cases hlit : e.entryLit with
                | mk v b =>
                    rw [hlit] at hpos hs
                    dsimp only at hs ⊢
                    subst hs
                    exact hpos),
                (by simp [litNeg, hs] at hneg; exact hneg)⟩,
              fun l hl => hL l hl⟩, fun l hl => hR l hl⟩
        | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hL hR
            let stp := DAGResStep.resolve e.entryLit.var curIdx rDagIdx nextC
            refine ⟨stp, ?_, rfl⟩
            dsimp only [stp, DAGResStep.isValid]
            rw [hcl, hr_cl]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨(by simp [litNeg, hs] at hneg; exact hneg),
                (by
                  cases hlit : e.entryLit with
                  | mk v b =>
                      rw [hlit] at hpos hs
                      dsimp only at hs ⊢
                      subst hs
                      exact hpos)⟩,
              fun l hl => hL l hl⟩, fun l hl => hR l hl⟩
      let p1 := dagStatePush ds hs_pair.1 hs_pair.2.1
      let ds1 := p1.val.1
      let nextIdx := p1.val.2
      have hlen1 : ds1.steps.length = ds.steps.length + 1 := p1.property.1
      have hidx1 : nextIdx = ds.steps.length := p1.property.2.1
      have hcl1 : ds1.clauses[nextIdx]? = some hs_pair.1.clause := p1.property.2.2.1
      have hnext_lt : nextIdx < ds1.steps.length := by omega
      have hnext_cl : ds1.clauses[nextIdx]? = some nextC := by rw [← hs_pair.2.2]; exact hcl1
      let pRec := compileConflictChain ds1 rest acts nextC nextIdx hnext_lt hnext_cl hwalk'
      exact ⟨pRec.val, Nat.le_trans pRec.property.1 (by rw [hlen1, List.length_cons]; omega),
        pRec.property.2.1, pRec.property.2.2⟩

private def compileCDCLSteps {n : Nat} {cnf : CNF n} :
    ∀ (st : CDCLState n) (ds : DAGState cnf st.db) (steps : List (CDCLStep n)),
      trailWF st.db st.tr = true →
      cdclStepsValid st steps = true →
      { ds' : DAGState cnf (cdclExec st steps).db //
        ds'.steps.length ≤ ds.steps.length + steps.length * (n + 1) }
  | st, ds, [], _, _ => ⟨ds, Nat.le_add_right _ _⟩
  | st, ds, s :: ss, hwf, hv => by
      simp only [cdclStepsValid, Bool.and_eq_true] at hv
      have hwf' := trailWF_step hwf hv.1
      cases s with
      | decide l =>
          exact let ⟨ds', hlen⟩ := compileCDCLSteps (CDCLStep.decide l |>.apply st) ds ss hwf' hv.2
          ⟨ds', Nat.le_trans hlen (by simp [List.length_cons, Nat.succ_mul]; try omega)⟩
      | unitProp rIdx l =>
          exact let ⟨ds', hlen⟩ := compileCDCLSteps (CDCLStep.unitProp rIdx l |>.apply st) ds ss hwf' hv.2
          ⟨ds', Nat.le_trans hlen (by simp [List.length_cons, Nat.succ_mul]; try omega)⟩
      | restart =>
          exact let ⟨ds', hlen⟩ := compileCDCLSteps (CDCLStep.restart |>.apply st) ds ss hwf' hv.2
          ⟨ds', Nat.le_trans hlen (by simp [List.length_cons, Nat.succ_mul]; try omega)⟩
      | learn1UIP startIdx actions learned assertLvl bjLevel =>
          dsimp only [CDCLStep.isValid] at hv
          cases hgc : st.db[startIdx]? with
          | none => rw [hgc] at hv; exact False.elim (by cases hv.1)
          | some c₀ =>
              have hwalk : walkConflictChain st.db st.tr actions (dedupLits c₀) = some learned := by
                rw [hgc] at hv
                simp only [Bool.and_eq_true, beq_iff_eq] at hv
                exact hv.1.1.2
              let startDagIdx : Nat := (ds.dbMap[startIdx]?).getD 0
              have hstart_spec : startDagIdx < ds.steps.length ∧ ds.clauses[startDagIdx]? = some c₀ := by
                obtain ⟨idx, hidx, hlt, hcl⟩ := ds.map_ok startIdx c₀ hgc
                have heq : startDagIdx = idx := by simp [startDagIdx, hidx]
                rw [heq]; exact ⟨hlt, hcl⟩
              have hded_valid : (DAGResStep.weaken startDagIdx (dedupLits c₀)).isValid cnf ds.clauses = true := by
                dsimp only [DAGResStep.isValid]
                rw [hstart_spec.2]
                exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (mem_dedupLits.mpr hlt)
              let p1 := dagStatePush ds (.weaken startDagIdx (dedupLits c₀)) hded_valid
              let ds1 := p1.val.1
              let dedIdx := p1.val.2
              have hlen1 : ds1.steps.length = ds.steps.length + 1 := p1.property.1
              have hidx1 : dedIdx = ds.steps.length := p1.property.2.1
              have hcl1 : ds1.clauses[dedIdx]? = some (dedupLits c₀) := p1.property.2.2.1
              have hded_lt : dedIdx < ds1.steps.length := by omega
              let p2 := compileConflictChain ds1 st.tr actions (dedupLits c₀) dedIdx hded_lt hcl1 hwalk
              let ds2 := p2.val.1
              let outIdx := p2.val.2
              have hlen2 : ds2.steps.length ≤ ds1.steps.length + actions.length := p2.property.1
              have hout_lt : outIdx < ds2.steps.length := p2.property.2.1
              have hout_cl : ds2.clauses[outIdx]? = some learned := p2.property.2.2
              have hacts_le : actions.length ≤ n :=
                Nat.le_trans (walkConflictChain_length_le hwalk)
                  (trail_length_le_of_nodup (trailWF_nodup hwf))
              let ds3 := dagStateAppendDB ds2 learned outIdx hout_lt hout_cl
              let ⟨ds', hlen'⟩ :=
                compileCDCLSteps (CDCLStep.learn1UIP startIdx actions learned assertLvl bjLevel |>.apply st)
                  ds3 ss hwf' hv.2
              exact ⟨ds', by
                dsimp only [ds3, dagStateAppendDB] at hlen'
                simp only [List.length_cons, Nat.succ_mul]
                omega⟩
      | closeAtLevel0 startIdx actions =>
          dsimp only [CDCLStep.isValid] at hv
          cases hgc : st.db[startIdx]? with
          | none => rw [hgc] at hv; exact False.elim (by cases hv.1)
          | some c₀ =>
              have hwalk : walkConflictChain st.db st.tr actions (dedupLits c₀) = some [] := by
                rw [hgc] at hv
                simp only [Bool.and_eq_true, beq_iff_eq] at hv
                exact hv.1.2
              let startDagIdx : Nat := (ds.dbMap[startIdx]?).getD 0
              have hstart_spec : startDagIdx < ds.steps.length ∧ ds.clauses[startDagIdx]? = some c₀ := by
                obtain ⟨idx, hidx, hlt, hcl⟩ := ds.map_ok startIdx c₀ hgc
                have heq : startDagIdx = idx := by simp [startDagIdx, hidx]
                rw [heq]; exact ⟨hlt, hcl⟩
              have hded_valid : (DAGResStep.weaken startDagIdx (dedupLits c₀)).isValid cnf ds.clauses = true := by
                dsimp only [DAGResStep.isValid]
                rw [hstart_spec.2]
                exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (mem_dedupLits.mpr hlt)
              let p1 := dagStatePush ds (.weaken startDagIdx (dedupLits c₀)) hded_valid
              let ds1 := p1.val.1
              let dedIdx := p1.val.2
              have hlen1 : ds1.steps.length = ds.steps.length + 1 := p1.property.1
              have hidx1 : dedIdx = ds.steps.length := p1.property.2.1
              have hcl1 : ds1.clauses[dedIdx]? = some (dedupLits c₀) := p1.property.2.2.1
              have hded_lt : dedIdx < ds1.steps.length := by omega
              let p2 := compileConflictChain ds1 st.tr actions (dedupLits c₀) dedIdx hded_lt hcl1 hwalk
              let ds2 := p2.val.1
              let outIdx := p2.val.2
              have hlen2 : ds2.steps.length ≤ ds1.steps.length + actions.length := p2.property.1
              have hout_lt : outIdx < ds2.steps.length := p2.property.2.1
              have hout_cl : ds2.clauses[outIdx]? = some [] := p2.property.2.2
              have hacts_le : actions.length ≤ n :=
                Nat.le_trans (walkConflictChain_length_le hwalk)
                  (trail_length_le_of_nodup (trailWF_nodup hwf))
              let ds3 := dagStateAppendDB ds2 [] outIdx hout_lt hout_cl
              let ⟨ds', hlen'⟩ :=
                compileCDCLSteps (CDCLStep.closeAtLevel0 startIdx actions |>.apply st)
                  ds3 ss hwf' hv.2
              exact ⟨ds', by
                dsimp only [ds3, dagStateAppendDB] at hlen'
                simp only [List.length_cons, Nat.succ_mul]
                omega⟩

/-- Constructive polynomial-size translation from any `CDCLRefutation cnf` to a `DAGResProof cnf`
with step count at most `cnf.length + 1 + π.steps.length * (n + 1)`. -/
theorem cdclRefutation_to_dagRes {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf) :
    ∃ δ : DAGResProof cnf, δ.size ≤ cnf.length + 1 + π.steps.length * (n + 1) := by
  obtain ⟨ds0, hlen0⟩ := initDAGState cnf
  obtain ⟨ds1, hlen1⟩ := compileCDCLSteps { db := cnf, tr := [] } ds0 π.steps rfl π.valid
  have hex : ∃ i, (cdclExec { db := cnf, tr := [] } π.steps).db[i]? = some ([] : Clause n) :=
    List.mem_iff_getElem?.mp π.refuted
  obtain ⟨i, hi⟩ := hex
  obtain ⟨nilIdx, _, hlt, hcl⟩ := ds1.map_ok i [] hi
  have hweak : (DAGResStep.weaken nilIdx []).isValid cnf ds1.clauses = true := by
    dsimp only [DAGResStep.isValid]
    rw [hcl]
    rfl
  let p2 := dagStatePush ds1 (.weaken nilIdx []) hweak
  let ds2 := p2.val.1
  have hlen2 : ds2.steps.length = ds1.steps.length + 1 := p2.property.1
  have hne : ds2.steps ≠ [] := fun h => by
    have hz : ds2.steps.length = 0 := by rw [h]; rfl
    omega
  have hlast : (ds2.steps.getLast hne).clause = [] := by
    dsimp only [ds2, p2, dagStatePush] at hne ⊢
    simp [DAGResStep.clause]
  refine ⟨⟨ds2.steps, ds2.valid, hne, hlast⟩, ?_⟩
  dsimp only [DAGResProof.size]
  omega

private theorem cnf_length_le_cnfSize {n : Nat} :
    ∀ cnf : CNF n, cnf.length ≤ cnfSize cnf
  | [] => Nat.le_refl 0
  | c :: cs => by
      have ih := cnf_length_le_cnfSize cs
      simp only [cnfSize, List.length_cons]
      omega

/-- **`CDCL+Restarts ≤_p DAGRes`:** general DAG Resolution polynomially simulates `cdclSystem`. -/
theorem dagRes_p_simulates_cdcl : PSimulates dagResSystem cdclSystem := by
  refine ⟨1, 2, fun {n cnf} π => ?_⟩
  obtain ⟨δ, hsz⟩ := cdclRefutation_to_dagRes π
  refine ⟨δ, ?_⟩
  dsimp only [dagResSystem, cdclSystem, CDCLRefutation.size]
  have hcnf_len : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
  let Z := π.steps.length + cnfSize cnf + n + 2
  have h1 : cnf.length + 1 ≤ Z := by dsimp only [Z]; omega
  have hnp : n + 1 ≤ Z := by dsimp only [Z]; omega
  have hp1 : π.steps.length + 1 ≤ Z := by dsimp only [Z]; omega
  have hbound : cnf.length + 1 + π.steps.length * (n + 1) ≤ 1 * Z ^ 2 := by
    rw [Nat.one_mul, Nat.pow_two]
    calc cnf.length + 1 + π.steps.length * (n + 1)
        ≤ Z + π.steps.length * Z := Nat.add_le_add h1 (Nat.mul_le_mul_left _ hnp)
      _ = (1 + π.steps.length) * Z := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ Z * Z := Nat.mul_le_mul_right Z (by omega)
  exact Nat.le_trans hsz hbound

end PNP.CDCLAssertingLearningCore
