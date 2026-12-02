/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GalesiThapenPebbleGameCore
import PNP.BSWWidthBoundedResAutomator
import PNP.OrderingPrincipleSeparation
import PNP.PebblingDAGAndBWCore

/-!
# Galesi–Thapen Backward-Induction Pebble Solver & `O(1)`-Pebble Upper Bounds

This module formalizes Galesi & Thapen's (2005, *SAT 2005*, LNCS 3569, pp. 76–90) automated
narrow-resolution proof search via backward induction on the `k`-pebble game together with
explicit `O(1)`-pebble Prover winning strategies and polynomial `DAGRes` refutations:

1. **Computable `k`-Pebble Backward-Induction Solver (`Section 1`):**
   - Implements `gtSolvePebbleGame F k : Option (DAGResProof F)` by fixed-point backward induction
     over `allPartAssignsLe n k`, accumulating a deduplicated narrow width-`≤ k` `DAGRes` table.
   - Proves exact soundness (`gtSolvePebbleGame_sound`), completeness (`gtSolvePebbleGame_complete`,
     `gtSolvePebbleGame_isSome_iff`), exact DAG proof size bounds (`gtSolvePebbleGame_size_bound`:
     `π.size ≤ (2 * n + 1) ^ k` and `π.width ≤ k` whenever `IsKLocalCNF F k`, and
     `π.size ≤ 3 * (2 * n + 1) ^ k` with `narrowWidth π ≤ k` unconditionally), and an explicit
     `n ^ {O(k)}` work-step bound (`gtSolvePebbleGameSteps_bound`).
2. **`4`-Pebble Prover Strategy & `O(n^3)` `DAGRes` Refutation for Extended `LOP_n` (`Section 2`):**
   - Defines the `3`-CNF Tseitin-extended Linear Ordering Principle `extLopCNF n`
     (`IsKLocalCNF (extLopCNF n) 3`) using prefix-disjunction witness variables and proves exact
     equisatisfiability with `OrderingPrincipleSeparation.gtCNF n` (`extLopCNF_equisat_gtCNF`).
   - Constructs an explicit width-`≤ 4`, size-`≤ 8 * n ^ 3 + 7 * n ^ 2 + 3 * n + 4`
     `DAGResProof (extLopCNF n)` (`extLop_width4_dagRes_refutation`) and compiles it choice-free
     into a `4`-pebble Prover winning strategy with `O(n^3)` query depth
     (`gt_lop_const_pebble_strategy`), alongside `gtCNF`'s `O(n^3)` `DAGRes` refutation
     (`gtCNF_dagRes_poly_refutation`).
3. **Tree and DAG Pebbling Formulas (`Section 3`):**
   - Formalizes the `3`-CNF pebbling contradiction `pebCNF G` for any fan-in-2 `G : PebDAG`
     (`PebblingDAGAndBWCore.PebDAG`), proving `pebCNF_two_pebble_and_linear_dagRes` (`2`-pebble
     Prover winning strategy and width-`≤ 3`, narrow-width-`≤ 2`, size-`≤ 3 * G.numVerts + 2`
     `DAGResProof` for every `PebDAG`, instantiated on complete binary trees `treePebDAG h` and
     pyramids `pyrPebDAG h`).
   - Formalizes black pebbling traces (`BlackPebTrace G s`) and proves the direct structural
     compiler `blackPebTrace_to_gtProverStrategy`.

## References

- Nicola Galesi and Neil Thapen (2005), *Resolution and Pebbling Games*, SAT 2005, LNCS 3569,
  pp. 76–90, `doi:10.1007/11499107_6`.
- Gunnar Stålmarck (1996), *Short resolution proofs for a sequence of tricky formulas*, Acta
  Informatica 33(3), 277–280.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GalesiThapenGameUpperBoundsAndSearch

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BSWWidthBoundedResAutomator
open PNP.OrderingPrincipleSeparation
open PNP.RegularResAndROBP
open PNP.GalesiThapenPebbleGameCore
open PNP (PebDAG treePebDAG pyrPebDAG)

/-! ## Section 1: Computable `k`-Pebble Backward-Induction Solver (`gtSolvePebbleGame`) -/

private theorem dagStepsValid_append_step {n : Nat} {F : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (s : DAGResStep n),
      dagStepsValid F prev steps = true →
      s.isValid F (prev ++ steps.map DAGResStep.clause) = true →
      dagStepsValid F prev (steps ++ [s]) = true
  | [], prev, s, _, hs => by simpa [dagStepsValid] using hs
  | d :: ds, prev, s, hv, hs => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      change (d.isValid F prev && dagStepsValid F (prev ++ [d.clause]) (ds ++ [s])) = true
      rw [Bool.and_eq_true]
      refine ⟨hv.1, dagStepsValid_append_step ds (prev ++ [d.clause]) s hv.2 ?_⟩
      rwa [List.append_assoc,
        show [d.clause] ++ ds.map DAGResStep.clause = (d :: ds).map DAGResStep.clause from rfl]

private theorem dagStepsValid_take {n : Nat} {F : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (m : Nat),
      dagStepsValid F prev steps = true →
      dagStepsValid F prev (steps.take m) = true
  | _, _, 0, _ => rfl
  | [], _, _ + 1, _ => rfl
  | s :: ss, prev, m + 1, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.take_succ_cons, dagStepsValid, Bool.and_eq_true]
      exact ⟨hv.1, dagStepsValid_take ss (prev ++ [s.clause]) m hv.2⟩

private theorem falsifiedBy_of_mem_iff {n : Nat} {ρ : PartialAssign n} {c₁ c₂ : Clause n}
    (hiff : ∀ l, l ∈ c₁ ↔ l ∈ c₂) (hf : c₁.falsifiedBy ρ = true) :
    c₂.falsifiedBy ρ = true := by
  rw [Clause.falsifiedBy_iff] at hf ⊢
  exact fun l hl => hf l ((hiff l).mpr hl)

/-- Certified append-only state of the `k`-pebble backward-induction solver `gtSolvePebbleGame F k`.
Stores deduplicated canonical derived clauses of width `≤ k` paired with their index in a valid
narrow width-`≤ k` `DAGResStep` list. -/
structure PebbleSolverState {n : Nat} (F : CNF n) (k : Nat) where
  -- Pairs `(canonClause, stepIdx)` of distinct canonical clauses of width `≤ k`.
  entries : List (Clause n × Nat)
  -- Valid narrow width-`≤ k` `DAGResStep` derivation prefix.
  steps : List (DAGResStep n)
  -- Prefix validity against `F`.
  steps_valid : dagStepsValid F [] steps = true
  -- Narrow width-`≤ k` invariant on all derived steps.
  steps_narrow : steps.all (isNarrowStep k) = true
  -- Every recorded entry carries a canonical clause.
  entries_canon : ∀ e ∈ entries, IsCanonClause e.1
  -- Every recorded entry has length at most `k`.
  entries_len : ∀ e ∈ entries, e.1.length ≤ k
  -- Canonical clauses in `entries` are pairwise distinct.
  entries_nodup : (entries.map Prod.fst).Nodup
  -- Each entry index points to a step in `steps` with the exact same literal set.
  entries_idx : ∀ e ∈ entries, e.2 < steps.length ∧
    ∃ rawC : Clause n, GetElem?.getElem? (steps.map DAGResStep.clause) e.2 = some rawC ∧
      (∀ l, l ∈ rawC ↔ l ∈ e.1)
  -- Unconditional DAG size ratio: at most 3 steps per distinct canonical clause of width `≤ k`.
  steps_len_le : steps.length ≤ 3 * entries.length
  -- Exact 1-to-1 ratio and standard width bound `≤ k` whenever `F` is `k`-local.
  klocal_exact : IsKLocalCNF F k →
    steps.length = entries.length ∧ ∀ s ∈ steps, clauseWidth s.clause ≤ k

/-- Cardinality upper bound on `S.entries` (`≤ (2 * n + 1) ^ k`). -/
theorem PebbleSolverState.entries_length_le {n k : Nat} {F : CNF n}
    (S : PebbleSolverState F k) : S.entries.length ≤ (2 * n + 1) ^ k := by
  have hle := clause_list_length_le (S.entries.map Prod.fst) S.entries_nodup fun c hc => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact S.entries_len e he
  rwa [List.length_map] at hle

/-- Empty initial `PebbleSolverState F k`. -/
def PebbleSolverState.empty {n : Nat} (F : CNF n) (k : Nat) : PebbleSolverState F k where
  entries := []
  steps := []
  steps_valid := rfl
  steps_narrow := rfl
  entries_canon := fun _ h => nomatch h
  entries_len := fun _ h => nomatch h
  entries_nodup := List.nodup_nil
  entries_idx := fun _ h => nomatch h
  steps_len_le := Nat.le_refl 0
  klocal_exact := fun _ => ⟨rfl, fun _ h => nomatch h⟩

private def hasEntryClause {n : Nat} (entries : List (Clause n × Nat)) (c : Clause n) : Bool :=
  entries.any fun e => decide (e.1 = c)

private theorem hasEntryClause_eq_true_iff {n : Nat} (entries : List (Clause n × Nat))
    (c : Clause n) : hasEntryClause entries c = true ↔ c ∈ entries.map Prod.fst := by
  dsimp only [hasEntryClause]
  rw [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨e, he, heq⟩
    exact ⟨e, he, of_decide_eq_true heq⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, decide_eq_true rfl⟩

/-- Insert a width-`≤ k` axiom `c ∈ F` into `S` (1 step if its canonical form is new). -/
def PebbleSolverState.addAxiom {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (c : Clause n) (hc : c ∈ F) (hw : clauseWidth c ≤ k) : PebbleSolverState F k :=
  let cc := canonSort c
  if hmem : hasEntryClause S.entries cc = true then
    S
  else
    let newIdx := S.steps.length
    let step : DAGResStep n := .axiomClause c
    { entries := S.entries ++ [(cc, newIdx)]
      steps := S.steps ++ [step]
      steps_valid := by
        refine dagStepsValid_append_step S.steps [] step S.steps_valid ?_
        simpa [step, DAGResStep.isValid] using hc
      steps_narrow := by
        rw [List.all_append, Bool.and_eq_true]
        exact ⟨S.steps_narrow, rfl⟩
      entries_canon := by
        intro e he
        rcases List.mem_append.mp he with heS | heNew
        · exact S.entries_canon e heS
        · obtain rfl := List.mem_singleton.mp heNew
          exact isCanonClause_canonSort c
      entries_len := by
        intro e he
        rcases List.mem_append.mp he with heS | heNew
        · exact S.entries_len e heS
        · obtain rfl := List.mem_singleton.mp heNew
          rw [canonSort_length_eq_width]
          exact hw
      entries_nodup := by
        rw [List.map_append, List.map_singleton]
        refine List.nodup_append.mpr ⟨S.entries_nodup, List.nodup_singleton cc, ?_⟩
        intro a ha b hb heq
        obtain rfl := List.mem_singleton.mp hb
        subst heq
        exact hmem ((hasEntryClause_eq_true_iff S.entries cc).mpr ha)
      entries_idx := by
        intro e he
        rcases List.mem_append.mp he with heS | heNew
        · obtain ⟨hlt, rawC, hget, hiff⟩ := S.entries_idx e heS
          refine ⟨by rw [List.length_append, List.length_singleton]; omega, rawC, ?_, hiff⟩
          rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hlt)]
          exact hget
        · obtain rfl := List.mem_singleton.mp heNew
          refine ⟨by rw [List.length_append, List.length_singleton]; omega, c, ?_,
            fun l => (mem_canonSort c l).symm⟩
          dsimp only [newIdx, step]
          rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]),
            List.length_map, Nat.sub_self]
          rfl
      steps_len_le := by
        have hle := S.steps_len_le
        simp only [List.length_append, List.length_singleton]
        omega
      klocal_exact := by
        intro hloc
        obtain ⟨heq, hw_all⟩ := S.klocal_exact hloc
        refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun s hs => ?_⟩
        rcases List.mem_append.mp hs with hsS | hsNew
        · exact hw_all s hsS
        · obtain rfl := List.mem_singleton.mp hsNew
          exact hw }

private theorem addAxiom_preserves_entries {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (c : Clause n) (hc : c ∈ F) (hw : clauseWidth c ≤ k) :
    ∀ e ∈ S.entries, e ∈ (S.addAxiom c hc hw).entries := by
  intro e he
  dsimp only [PebbleSolverState.addAxiom]
  split_ifs
  · exact he
  · exact List.mem_append_left _ he

private theorem addAxiom_mem_canon {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (c : Clause n) (hc : c ∈ F) (hw : clauseWidth c ≤ k) :
    canonSort c ∈ (S.addAxiom c hc hw).entries.map Prod.fst := by
  dsimp only [PebbleSolverState.addAxiom]
  split_ifs with hmem
  · exact (hasEntryClause_eq_true_iff S.entries (canonSort c)).mp hmem
  · rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

private def seedAxiomsAux {n k : Nat} {F : CNF n} :
    ∀ (cs : List (Clause n)), (∀ c ∈ cs, c ∈ F) → PebbleSolverState F k → PebbleSolverState F k
  | [], _, S => S
  | c :: cs, hsub, S =>
      let S₁ :=
        if hw : clauseWidth c ≤ k then
          S.addAxiom c (hsub c List.mem_cons_self) hw
        else S
      seedAxiomsAux cs (fun x hx => hsub x (List.mem_cons_of_mem c hx)) S₁

private theorem seedAxiomsAux_preserves {n k : Nat} {F : CNF n} :
    ∀ (cs : List (Clause n)) (hsub : ∀ c ∈ cs, c ∈ F) (S : PebbleSolverState F k),
      ∀ e ∈ S.entries, e ∈ (seedAxiomsAux cs hsub S).entries
  | [], _, _, _, he => he
  | c :: cs, hsub, S, e, he => by
      dsimp only [seedAxiomsAux]
      apply seedAxiomsAux_preserves
      split_ifs with hw
      · exact addAxiom_preserves_entries S c _ hw e he
      · exact he

private theorem seedAxiomsAux_covers {n k : Nat} {F : CNF n} :
    ∀ (cs : List (Clause n)) (hsub : ∀ c ∈ cs, c ∈ F) (S : PebbleSolverState F k)
      (c : Clause n), c ∈ cs → clauseWidth c ≤ k →
      canonSort c ∈ (seedAxiomsAux cs hsub S).entries.map Prod.fst
  | [], _, _, _, hc, _ => nomatch hc
  | a :: cs, hsub, S, c, hc, hw => by
      dsimp only [seedAxiomsAux]
      rcases List.mem_cons.mp hc with rfl | hrest
      · simp only [hw, ↓reduceDIte]
        have hmem := addAxiom_mem_canon S c (hsub c List.mem_cons_self) hw
        obtain ⟨e, he, hfst⟩ := List.mem_map.mp hmem
        exact List.mem_map.mpr ⟨e, seedAxiomsAux_preserves cs _ _ e he, hfst⟩
      · exact seedAxiomsAux_covers cs _ _ c hrest hw

/-- Initial seeded `PebbleSolverState F k` containing all axioms of `F` of width `≤ k`. -/
def seedPebbleSolver {n : Nat} (F : CNF n) (k : Nat) : PebbleSolverState F k :=
  seedAxiomsAux F (fun _ h => h) (PebbleSolverState.empty F k)

/-- Every axiom `c ∈ F` with `clauseWidth c ≤ k` is present (in canonical form) in
`seedPebbleSolver F k`. -/
theorem seedPebbleSolver_covers {n k : Nat} {F : CNF n} {c : Clause n}
    (hc : c ∈ F) (hw : clauseWidth c ≤ k) :
    canonSort c ∈ (seedPebbleSolver F k).entries.map Prod.fst :=
  seedAxiomsAux_covers F (fun _ h => h) (PebbleSolverState.empty F k) c hc hw

/-- Resolution insertion step for `PebbleSolverState F k`: given left and right witnesses
(either existing entries in `S.entries`, or wide axioms from `F`) resolving on `v` to a width-`≤ k`
canonical clause `R`, appends at most `3` steps (and exactly `1` step when both witnesses come from
`S.entries`, which is always the case under `IsKLocalCNF F k`). -/
def PebbleSolverState.addResolved {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (v : Fin n)
    (wL : Sum { e : Clause n × Nat // e ∈ S.entries } { c : Clause n // c ∈ F ∧ ¬ IsKLocalCNF F k })
    (wR : Sum { e : Clause n × Nat // e ∈ S.entries } { c : Clause n // c ∈ F ∧ ¬ IsKLocalCNF F k })
    (cL cR : Clause n)
    (hcL : match wL with | Sum.inl e => cL = e.1.1 | Sum.inr a => cL = a.1)
    (hcR : match wR with | Sum.inl e => cR = e.1.1 | Sum.inr a => cR = a.1)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hwR : clauseWidth (canonResolvent v cL cR) ≤ k) : PebbleSolverState F k :=
  let R := canonSort (canonResolvent v cL cR)
  if hmem : hasEntryClause S.entries R = true then
    S
  else
    let extraL : List (DAGResStep n) :=
      match wL with | Sum.inl _ => [] | Sum.inr a => [.axiomClause a.1]
    let iL : Nat :=
      match wL with | Sum.inl e => e.1.2 | Sum.inr _ => S.steps.length
    let extraR : List (DAGResStep n) :=
      match wR with | Sum.inl _ => [] | Sum.inr a => [.axiomClause a.1]
    let iR : Nat :=
      match wR with | Sum.inl e => e.1.2 | Sum.inr _ => S.steps.length + extraL.length
    let prefSteps := S.steps ++ extraL ++ extraR
    let resStep : DAGResStep n := .resolve v iL iR R
    let newSteps := prefSteps ++ [resStep]
    have hpref_valid : dagStepsValid F [] prefSteps = true := by
      have h1 : dagStepsValid F [] (S.steps ++ extraL) = true := by
        cases wL with
        | inl _ => simpa [extraL] using S.steps_valid
        | inr a =>
            refine dagStepsValid_append_step S.steps [] (.axiomClause a.1) S.steps_valid ?_
            simpa [DAGResStep.isValid] using a.2.1
      cases wR with
      | inl _ => simpa [prefSteps, extraR] using h1
      | inr a =>
          refine dagStepsValid_append_step (S.steps ++ extraL) [] (.axiomClause a.1) h1 ?_
          simpa [DAGResStep.isValid] using a.2.1
    have hgetL : ∃ rawL : Clause n,
        GetElem?.getElem? (prefSteps.map DAGResStep.clause) iL = some rawL ∧
          (∀ l, l ∈ rawL ↔ l ∈ cL) := by
      cases wL with
      | inl e =>
          dsimp only at hcL
          obtain ⟨hlt, rawL, hget, hiff⟩ := S.entries_idx e.1 e.2
          refine ⟨rawL, ?_, fun l => (hiff l).trans (by rw [hcL])⟩
          dsimp only [prefSteps, iL]
          rw [List.append_assoc, List.map_append,
            List.getElem?_append_left (by rw [List.length_map]; exact hlt)]
          exact hget
      | inr a =>
          dsimp only at hcL
          refine ⟨a.1, ?_, fun l => by rw [hcL]⟩
          dsimp only [prefSteps, iL, extraL]
          rw [List.map_append, List.getElem?_append_left
              (by rw [List.length_map, List.length_append, List.length_singleton]; omega),
            List.map_append,
            List.getElem?_append_right (by rw [List.length_map]),
            List.length_map, Nat.sub_self]
          rfl
    have hgetR : ∃ rawR : Clause n,
        GetElem?.getElem? (prefSteps.map DAGResStep.clause) iR = some rawR ∧
          (∀ l, l ∈ rawR ↔ l ∈ cR) := by
      cases wR with
      | inl e =>
          dsimp only at hcR
          obtain ⟨hlt, rawR, hget, hiff⟩ := S.entries_idx e.1 e.2
          refine ⟨rawR, ?_, fun l => (hiff l).trans (by rw [hcR])⟩
          dsimp only [prefSteps, iR]
          rw [List.append_assoc, List.map_append,
            List.getElem?_append_left (by rw [List.length_map]; exact hlt)]
          exact hget
      | inr a =>
          dsimp only at hcR
          refine ⟨a.1, ?_, fun l => by rw [hcR]⟩
          dsimp only [prefSteps, iR, extraR]
          rw [List.map_append,
            List.getElem?_append_right (by rw [List.length_map, List.length_append]),
            List.length_map, List.length_append, Nat.sub_self]
          rfl
    have hres_valid : resStep.isValid F (prefSteps.map DAGResStep.clause) = true := by
      obtain ⟨rawL, hL, hiffL⟩ := hgetL
      obtain ⟨rawR, hR, hiffR⟩ := hgetR
      dsimp only [resStep, DAGResStep.isValid]
      change (match GetElem?.getElem? (prefSteps.map DAGResStep.clause) iL,
          GetElem?.getElem? (prefSteps.map DAGResStep.clause) iR with
        | some cL₀, some cR₀ =>
            decide (⟨v, true⟩ ∈ cL₀) && decide (⟨v, false⟩ ∈ cR₀) &&
              (cL₀.all fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ R)) &&
              (cR₀.all fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ R))
        | _, _ => false) = true
      rw [hL, hR]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨(hiffL _).mpr hvL, (hiffR _).mpr hvR⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
      · by_cases heq : lt = ⟨v, true⟩
        · exact Or.inl heq
        · refine Or.inr ((mem_canonSort _ lt).mpr (mem_dedupLits.mpr (List.mem_append_left _ ?_)))
          exact List.mem_filter.mpr ⟨(hiffL lt).mp hlt, decide_eq_true heq⟩
      · by_cases heq : lt = ⟨v, false⟩
        · exact Or.inl heq
        · refine Or.inr ((mem_canonSort _ lt).mpr (mem_dedupLits.mpr (List.mem_append_right _ ?_)))
          exact List.mem_filter.mpr ⟨(hiffR lt).mp hlt, decide_eq_true heq⟩
    have hR_width : clauseWidth R ≤ k := by
      rw [isCanonClause_width_eq_length (isCanonClause_canonSort _), canonSort_length_eq_width]
      exact hwR
    { entries := S.entries ++ [(R, prefSteps.length)]
      steps := newSteps
      steps_valid := by
        refine dagStepsValid_append_step prefSteps [] resStep hpref_valid ?_
        simpa using hres_valid
      steps_narrow := by
        dsimp only [newSteps, prefSteps]
        rw [List.all_append, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true,
          Bool.and_eq_true]
        refine ⟨⟨⟨S.steps_narrow, ?_⟩, ?_⟩, ?_⟩
        · cases wL <;> rfl
        · cases wR <;> rfl
        · simp only [List.all_cons, List.all_nil, Bool.and_true, resStep, isNarrowStep,
            decide_eq_true_eq]
          exact hR_width
      entries_canon := by
        intro e he
        rcases List.mem_append.mp he with heS | heNew
        · exact S.entries_canon e heS
        · obtain rfl := List.mem_singleton.mp heNew
          exact isCanonClause_canonSort _
      entries_len := by
        intro e he
        rcases List.mem_append.mp he with heS | heNew
        · exact S.entries_len e heS
        · obtain rfl := List.mem_singleton.mp heNew
          rw [canonSort_length_eq_width]
          exact hwR
      entries_nodup := by
        rw [List.map_append, List.map_singleton]
        refine List.nodup_append.mpr ⟨S.entries_nodup, List.nodup_singleton R, ?_⟩
        intro a ha b hb heq
        obtain rfl := List.mem_singleton.mp hb
        subst heq
        exact hmem ((hasEntryClause_eq_true_iff S.entries R).mpr ha)
      entries_idx := by
        intro e he
        rcases List.mem_append.mp he with heS | heNew
        · obtain ⟨hlt, rawC, hget, hiff⟩ := S.entries_idx e heS
          have hlen_le : S.steps.length ≤ prefSteps.length := by
            dsimp only [prefSteps]; simp only [List.length_append]; omega
          refine ⟨by dsimp only [newSteps]; rw [List.length_append, List.length_singleton]; omega,
            rawC, ?_, hiff⟩
          dsimp only [newSteps, prefSteps]
          rw [List.append_assoc, List.append_assoc, List.map_append,
            List.getElem?_append_left (by rw [List.length_map]; exact hlt)]
          exact hget
        · obtain rfl := List.mem_singleton.mp heNew
          refine ⟨by simp only [newSteps, List.length_append, List.length_singleton]; omega,
            R, ?_, fun _ => Iff.rfl⟩
          dsimp only [newSteps, resStep]
          rw [List.map_append,
            List.getElem?_append_right (by rw [List.length_map]),
            List.length_map, Nat.sub_self]
          rfl
      steps_len_le := by
        have hle := S.steps_len_le
        have hexL : extraL.length ≤ 1 := by cases wL <;> simp [extraL]
        have hexR : extraR.length ≤ 1 := by cases wR <;> simp [extraR]
        dsimp only [newSteps, prefSteps]
        simp only [List.length_append, List.length_singleton]
        omega
      klocal_exact := by
        intro hloc
        obtain ⟨heq, hw_all⟩ := S.klocal_exact hloc
        have hexL : extraL = [] := by
          cases wL with
          | inl _ => rfl
          | inr a => exact False.elim (a.2.2 hloc)
        have hexR : extraR = [] := by
          cases wR with
          | inl _ => rfl
          | inr a => exact False.elim (a.2.2 hloc)
        refine ⟨?_, fun s hs => ?_⟩
        · dsimp only [newSteps, prefSteps]
          rw [hexL, hexR]
          simp only [List.append_nil, List.length_append, List.length_singleton]
          omega
        · dsimp only [newSteps, prefSteps] at hs
          rw [hexL, hexR, List.append_nil, List.append_nil] at hs
          rcases List.mem_append.mp hs with hsS | hsNew
          · exact hw_all s hsS
          · obtain rfl := List.mem_singleton.mp hsNew
            exact hR_width }

private theorem addResolved_preserves_entries {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (v : Fin n) (wL wR) (cL cR : Clause n) (hcL hcR hvL hvR hwR) :
    ∀ e ∈ S.entries, e ∈ (S.addResolved v wL wR cL cR hcL hcR hvL hvR hwR).entries := by
  intro e he
  dsimp only [PebbleSolverState.addResolved]
  split_ifs
  · exact he
  · exact List.mem_append_left _ he

private theorem addResolved_mem_resolvent {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (v : Fin n) (wL wR) (cL cR : Clause n) (hcL hcR hvL hvR hwR) :
    canonSort (canonResolvent v cL cR) ∈
      (S.addResolved v wL wR cL cR hcL hcR hvL hvR hwR).entries.map Prod.fst := by
  dsimp only [PebbleSolverState.addResolved]
  split_ifs with hmem
  · exact (hasEntryClause_eq_true_iff S.entries _).mp hmem
  · rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

private def findEntryFalsified {n : Nat} (entries : List (Clause n × Nat))
    (σ : PartialAssign n) :
    Option { e : Clause n × Nat // e ∈ entries ∧ e.1.falsifiedBy σ = true } :=
  let p : Clause n × Nat → Bool := fun e => e.1.falsifiedBy σ
  match h : entries.find? p with
  | none => none
  | some e => some ⟨e, List.mem_of_find?_eq_some h, List.find?_some (p := p) h⟩

private theorem findEntryFalsified_eq_none {n : Nat} {entries : List (Clause n × Nat)}
    {σ : PartialAssign n} (h : findEntryFalsified entries σ = none) :
    ∀ e ∈ entries, e.1.falsifiedBy σ = false := by
  intro e he
  let p : Clause n × Nat → Bool := fun e => e.1.falsifiedBy σ
  cases hf : entries.find? p with
  | some e₀ =>
      exfalso
      have hsome : (findEntryFalsified entries σ).isSome = true := by
        dsimp only [findEntryFalsified]
        change (match h' : entries.find? p with | none => none | some x => some _).isSome = true
        generalize_proofs
        split
        · next heq => rw [hf] at heq; cases heq
        · rfl
      rw [h] at hsome; cases hsome
  | none =>
      have hnf := List.find?_eq_none.mp hf e he
      cases hb : e.1.falsifiedBy σ with
      | false => rfl
      | true => exact False.elim (hnf hb)

private def findAxiomFalsified {n : Nat} (F : CNF n) (σ : PartialAssign n) :
    Option { c : Clause n // c ∈ F ∧ c.falsifiedBy σ = true } :=
  let p : Clause n → Bool := fun c => c.falsifiedBy σ
  match h : F.find? p with
  | none => none
  | some c => some ⟨c, List.mem_of_find?_eq_some h, List.find?_some (p := p) h⟩

private theorem findAxiomFalsified_eq_none {n : Nat} {F : CNF n} {σ : PartialAssign n}
    (h : findAxiomFalsified F σ = none) :
    ∀ c ∈ F, c.falsifiedBy σ = false := by
  intro c hc
  let p : Clause n → Bool := fun c => c.falsifiedBy σ
  cases hf : F.find? p with
  | some c₀ =>
      exfalso
      have hsome : (findAxiomFalsified F σ).isSome = true := by
        dsimp only [findAxiomFalsified]
        change (match h' : F.find? p with | none => none | some x => some _).isSome = true
        generalize_proofs
        split
        · next heq => rw [hf] at heq; cases heq
        · rfl
      rw [h] at hsome; cases hsome
  | none =>
      have hnf := List.find?_eq_none.mp hf c hc
      cases hb : c.falsifiedBy σ with
      | false => rfl
      | true => exact False.elim (hnf hb)

private def findSolverWitness {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (hseeded : ∀ c ∈ F, clauseWidth c ≤ k → canonSort c ∈ S.entries.map Prod.fst)
    (σ : PartialAssign n) :
    Option (Sum { e : Clause n × Nat // e ∈ S.entries ∧ e.1.falsifiedBy σ = true }
      { c : Clause n // c ∈ F ∧ c.falsifiedBy σ = true ∧ ¬ IsKLocalCNF F k }) :=
  match hE : findEntryFalsified S.entries σ with
  | some e => some (Sum.inl e)
  | none =>
      match findAxiomFalsified F σ with
      | none => none
      | some c =>
          some (Sum.inr ⟨c.1, c.2.1, c.2.2, fun hloc => by
            have hw : clauseWidth c.1 ≤ k := Nat.le_trans (clauseWidth_le_cnfWidth c.2.1) hloc
            obtain ⟨e, he, hfst⟩ := List.mem_map.mp (hseeded c.1 c.2.1 hw)
            have hf_e : e.1.falsifiedBy σ = true := by
              rw [hfst]
              exact falsifiedBy_of_mem_iff (fun l => (mem_canonSort c.1 l).symm) c.2.2
            have hnf := findEntryFalsified_eq_none hE e he
            rw [hnf] at hf_e
            cases hf_e⟩)

private def stripSolverWitness {n k : Nat} {F : CNF n} {S : PebbleSolverState F k}
    {σ : PartialAssign n}
    (w : Sum { e : Clause n × Nat // e ∈ S.entries ∧ e.1.falsifiedBy σ = true }
      { c : Clause n // c ∈ F ∧ c.falsifiedBy σ = true ∧ ¬ IsKLocalCNF F k }) :
    Sum { e : Clause n × Nat // e ∈ S.entries } { c : Clause n // c ∈ F ∧ ¬ IsKLocalCNF F k } :=
  match w with
  | Sum.inl e => Sum.inl ⟨e.1, e.2.1⟩
  | Sum.inr a => Sum.inr ⟨a.1, a.2.1, a.2.2.2⟩

private def tryResolveAtVar {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (hseeded : ∀ c ∈ F, clauseWidth c ≤ k → canonSort c ∈ S.entries.map Prod.fst)
    (ρ : PartialAssign n) (hcard : assignCard ρ ≤ k) (v : Fin n) : PebbleSolverState F k :=
  match findSolverWitness S hseeded (assignSet ρ v false),
        findSolverWitness S hseeded (assignSet ρ v true) with
  | some wF, some wT =>
      let cF : Clause n := match wF with | Sum.inl e => e.1.1 | Sum.inr a => a.1
      let cT : Clause n := match wT with | Sum.inl e => e.1.1 | Sum.inr a => a.1
      have hfF : cF.falsifiedBy (assignSet ρ v false) = true := by
        cases wF with | inl e => exact e.2.2 | inr a => exact a.2.2.1
      have hfT : cT.falsifiedBy (assignSet ρ v true) = true := by
        cases wT with | inl e => exact e.2.2 | inr a => exact a.2.2.1
      if hmemF : (⟨v, true⟩ : Lit n) ∈ cF then
        if hmemT : (⟨v, false⟩ : Lit n) ∈ cT then
          have hfR : (canonResolvent v cF cT).falsifiedBy ρ = true :=
            canonResolvent_falsifiedBy hfF hfT
          have hwR : clauseWidth (canonResolvent v cF cT) ≤ k :=
            Nat.le_trans (clauseWidth_le_assignCard_of_falsifiedBy hfR) hcard
          S.addResolved v (stripSolverWitness wF) (stripSolverWitness wT) cF cT
            (by cases wF <;> rfl) (by cases wT <;> rfl) hmemF hmemT hwR
        else
          S
      else
        S
  | _, _ => S

private theorem tryResolveAtVar_preserves {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (hseeded : ∀ c ∈ F, clauseWidth c ≤ k → canonSort c ∈ S.entries.map Prod.fst)
    (ρ : PartialAssign n) (hcard : assignCard ρ ≤ k) (v : Fin n) :
    ∀ e ∈ S.entries, e ∈ (tryResolveAtVar S hseeded ρ hcard v).entries := by
  intro e he
  dsimp only [tryResolveAtVar]
  cases findSolverWitness S hseeded (assignSet ρ v false) with
  | none => exact he
  | some wF =>
      cases findSolverWitness S hseeded (assignSet ρ v true) with
      | none => exact he
      | some wT =>
          dsimp only
          split_ifs
          · exact addResolved_preserves_entries S v _ _ _ _ _ _ _ _ _ e he
          · exact he
          · exact he

private theorem tryResolveAtVar_covers {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (hseeded : ∀ c ∈ F, clauseWidth c ≤ k → canonSort c ∈ S.entries.map Prod.fst)
    (ρ : PartialAssign n) (hcard : assignCard ρ ≤ k) (v : Fin n)
    (hF : (∃ e ∈ S.entries, e.1.falsifiedBy (assignSet ρ v false) = true) ∨
      (∃ c ∈ F, c.falsifiedBy (assignSet ρ v false) = true))
    (hT : (∃ e ∈ S.entries, e.1.falsifiedBy (assignSet ρ v true) = true) ∨
      (∃ c ∈ F, c.falsifiedBy (assignSet ρ v true) = true)) :
    ∃ e ∈ (tryResolveAtVar S hseeded ρ hcard v).entries, e.1.falsifiedBy ρ = true := by
  have hnonempty : ∀ {σ : PartialAssign n},
      ((∃ e ∈ S.entries, e.1.falsifiedBy σ = true) ∨ (∃ c ∈ F, c.falsifiedBy σ = true)) →
      (findSolverWitness S hseeded σ).isSome = true := by
    intro σ hor
    unfold findSolverWitness
    split
    · rfl
    · next hE =>
        split
        · next hA =>
            exfalso
            rcases hor with ⟨e, he, hf⟩ | ⟨c, hc, hf⟩
            · rw [findEntryFalsified_eq_none hE e he] at hf; cases hf
            · rw [findAxiomFalsified_eq_none hA c hc] at hf; cases hf
        · rfl
  have hSomeF := hnonempty hF
  have hSomeT := hnonempty hT
  dsimp only [tryResolveAtVar]
  cases hwF : findSolverWitness S hseeded (assignSet ρ v false) with
  | none => rw [hwF] at hSomeF; cases hSomeF
  | some wF =>
      cases hwT : findSolverWitness S hseeded (assignSet ρ v true) with
      | none => rw [hwT] at hSomeT; cases hSomeT
      | some wT =>
          dsimp only
          split_ifs with hmemF hmemT
          · have hfF : (match wF with | Sum.inl e => e.1.1 | Sum.inr a => a.1).falsifiedBy
                (assignSet ρ v false) = true := by
              cases wF with | inl e => exact e.2.2 | inr a => exact a.2.2.1
            have hfT : (match wT with | Sum.inl e => e.1.1 | Sum.inr a => a.1).falsifiedBy
                (assignSet ρ v true) = true := by
              cases wT with | inl e => exact e.2.2 | inr a => exact a.2.2.1
            have hmemR := addResolved_mem_resolvent S v
              (stripSolverWitness wF) (stripSolverWitness wT) _ _
              (by cases wF <;> rfl) (by cases wT <;> rfl) hmemF hmemT
              (Nat.le_trans (clauseWidth_le_assignCard_of_falsifiedBy
                (canonResolvent_falsifiedBy hfF hfT)) hcard)
            obtain ⟨e, he, hfst⟩ := List.mem_map.mp hmemR
            refine ⟨e, he, ?_⟩
            rw [hfst]
            exact falsifiedBy_of_mem_iff (fun l => (mem_canonSort _ l).symm)
              (canonResolvent_falsifiedBy hfF hfT)
          · have hfT : (match wT with | Sum.inl e => e.1.1 | Sum.inr a => a.1).falsifiedBy
                (assignSet ρ v true) = true := by
              cases wT with | inl e => exact e.2.2 | inr a => exact a.2.2.1
            have hfT_ρ : (match wT with | Sum.inl e => e.1.1 | Sum.inr a => a.1).falsifiedBy ρ = true := by
              rw [Clause.falsifiedBy_iff] at hfT ⊢
              intro lt hlt
              have hlt_t := hfT lt hlt
              by_cases hv : lt.var = v
              · exfalso
                cases lt with
                | mk lv ls =>
                    dsimp only at hv hlt_t
                    subst hv
                    rw [assignSet_self] at hlt_t
                    cases ls
                    · exact hmemT hlt
                    · cases hlt_t
              · rwa [assignSet_ne ρ hv] at hlt_t
            cases wT with
            | inl e => exact ⟨e.1, e.2.1, hfT_ρ⟩
            | inr a =>
                have hw_a : clauseWidth a.1 ≤ k :=
                  Nat.le_trans (clauseWidth_le_assignCard_of_falsifiedBy hfT_ρ) hcard
                obtain ⟨e, he, hfst⟩ := List.mem_map.mp (hseeded a.1 a.2.1 hw_a)
                refine ⟨e, he, ?_⟩
                rw [hfst]
                exact falsifiedBy_of_mem_iff (fun l => (mem_canonSort a.1 l).symm) hfT_ρ
          · have hfF : (match wF with | Sum.inl e => e.1.1 | Sum.inr a => a.1).falsifiedBy
                (assignSet ρ v false) = true := by
              cases wF with | inl e => exact e.2.2 | inr a => exact a.2.2.1
            have hfF_ρ : (match wF with | Sum.inl e => e.1.1 | Sum.inr a => a.1).falsifiedBy ρ = true := by
              rw [Clause.falsifiedBy_iff] at hfF ⊢
              intro lt hlt
              have hlt_f := hfF lt hlt
              by_cases hv : lt.var = v
              · exfalso
                cases lt with
                | mk lv ls =>
                    dsimp only at hv hlt_f
                    subst hv
                    rw [assignSet_self] at hlt_f
                    cases ls
                    · cases hlt_f
                    · exact hmemF hlt
              · rwa [assignSet_ne ρ hv] at hlt_f
            cases wF with
            | inl e => exact ⟨e.1, e.2.1, hfF_ρ⟩
            | inr a =>
                have hw_a : clauseWidth a.1 ≤ k :=
                  Nat.le_trans (clauseWidth_le_assignCard_of_falsifiedBy hfF_ρ) hcard
                obtain ⟨e, he, hfst⟩ := List.mem_map.mp (hseeded a.1 a.2.1 hw_a)
                refine ⟨e, he, ?_⟩
                rw [hfst]
                exact falsifiedBy_of_mem_iff (fun l => (mem_canonSort a.1 l).symm) hfF_ρ

private structure SeededState {n : Nat} (F : CNF n) (k : Nat) where
  state : PebbleSolverState F k
  seeded : ∀ c ∈ F, clauseWidth c ≤ k → canonSort c ∈ state.entries.map Prod.fst

private def seedInitialState {n : Nat} (F : CNF n) (k : Nat) : SeededState F k :=
  ⟨seedPebbleSolver F k, fun _ hc hw => seedPebbleSolver_covers hc hw⟩

private def stepStateVar {n k : Nat} {F : CNF n} (S : SeededState F k)
    (ρ : PartialAssign n) (hcard : assignCard ρ ≤ k) (v : Fin n) : SeededState F k where
  state := tryResolveAtVar S.state S.seeded ρ hcard v
  seeded c hc hw := by
    obtain ⟨e, he, hfst⟩ := List.mem_map.mp (S.seeded c hc hw)
    exact List.mem_map.mpr ⟨e, tryResolveAtVar_preserves S.state S.seeded ρ hcard v e he, hfst⟩

private def sweepVars {n k : Nat} {F : CNF n} (ρ : PartialAssign n) (hcard : assignCard ρ ≤ k) :
    List (Fin n) → SeededState F k → SeededState F k
  | [], S => S
  | v :: vs, S => sweepVars ρ hcard vs (stepStateVar S ρ hcard v)

private theorem sweepVars_preserves {n k : Nat} {F : CNF n} (ρ : PartialAssign n)
    (hcard : assignCard ρ ≤ k) :
    ∀ (vs : List (Fin n)) (S : SeededState F k),
      ∀ e ∈ S.state.entries, e ∈ (sweepVars ρ hcard vs S).state.entries
  | [], _, _, he => he
  | v :: vs, S, e, he =>
      sweepVars_preserves ρ hcard vs (stepStateVar S ρ hcard v) e
        (tryResolveAtVar_preserves S.state S.seeded ρ hcard v e he)

private theorem sweepVars_covers_of_mem {n k : Nat} {F : CNF n} (ρ : PartialAssign n)
    (hcard : assignCard ρ ≤ k) :
    ∀ (vs : List (Fin n)) (S : SeededState F k) (v : Fin n), v ∈ vs →
      ((∃ e ∈ S.state.entries, e.1.falsifiedBy (assignSet ρ v false) = true) ∨
        (∃ c ∈ F, c.falsifiedBy (assignSet ρ v false) = true)) →
      ((∃ e ∈ S.state.entries, e.1.falsifiedBy (assignSet ρ v true) = true) ∨
        (∃ c ∈ F, c.falsifiedBy (assignSet ρ v true) = true)) →
      ∃ e ∈ (sweepVars ρ hcard vs S).state.entries, e.1.falsifiedBy ρ = true
  | [], _, _, hv, _, _ => nomatch hv
  | u :: vs, S, v, hv, hF, hT => by
      dsimp only [sweepVars]
      rcases List.mem_cons.mp hv with rfl | hrest
      · obtain ⟨e, he, hfe⟩ := tryResolveAtVar_covers S.state S.seeded ρ hcard v hF hT
        exact ⟨e, sweepVars_preserves ρ hcard vs (stepStateVar S ρ hcard v) e he, hfe⟩
      · have hF' : (∃ e ∈ (stepStateVar S ρ hcard u).state.entries,
            e.1.falsifiedBy (assignSet ρ v false) = true) ∨
            (∃ c ∈ F, c.falsifiedBy (assignSet ρ v false) = true) :=
          hF.elim
            (fun ⟨e, he, hf⟩ => Or.inl ⟨e, tryResolveAtVar_preserves S.state S.seeded ρ hcard u e he, hf⟩)
            Or.inr
        have hT' : (∃ e ∈ (stepStateVar S ρ hcard u).state.entries,
            e.1.falsifiedBy (assignSet ρ v true) = true) ∨
            (∃ c ∈ F, c.falsifiedBy (assignSet ρ v true) = true) :=
          hT.elim
            (fun ⟨e, he, hf⟩ => Or.inl ⟨e, tryResolveAtVar_preserves S.state S.seeded ρ hcard u e he, hf⟩)
            Or.inr
        exact sweepVars_covers_of_mem ρ hcard vs (stepStateVar S ρ hcard u) v hrest hF' hT'

private def sweepAssigns {n k : Nat} {F : CNF n} :
    ∀ (rs : List (PartialAssign n)), (∀ ρ ∈ rs, assignCard ρ ≤ k) →
      SeededState F k → SeededState F k
  | [], _, S => S
  | ρ :: rs, hcards, S =>
      let S₁ := sweepVars ρ (hcards ρ List.mem_cons_self) (List.finRange n) S
      sweepAssigns rs (fun σ hσ => hcards σ (List.mem_cons_of_mem ρ hσ)) S₁

private theorem sweepAssigns_preserves {n k : Nat} {F : CNF n} :
    ∀ (rs : List (PartialAssign n)) (hcards : ∀ ρ ∈ rs, assignCard ρ ≤ k)
      (S : SeededState F k),
      ∀ e ∈ S.state.entries, e ∈ (sweepAssigns rs hcards S).state.entries
  | [], _, _, _, he => he
  | ρ :: rs, hcards, S, e, he =>
      sweepAssigns_preserves rs _ _ e
        (sweepVars_preserves ρ (hcards ρ List.mem_cons_self) (List.finRange n) S e he)

private theorem sweepAssigns_covers_of_mem {n k : Nat} {F : CNF n} :
    ∀ (rs : List (PartialAssign n)) (hcards : ∀ ρ ∈ rs, assignCard ρ ≤ k)
      (S : SeededState F k) (ρ : PartialAssign n), ρ ∈ rs → ∀ (v : Fin n),
      ((∃ e ∈ S.state.entries, e.1.falsifiedBy (assignSet ρ v false) = true) ∨
        (∃ c ∈ F, c.falsifiedBy (assignSet ρ v false) = true)) →
      ((∃ e ∈ S.state.entries, e.1.falsifiedBy (assignSet ρ v true) = true) ∨
        (∃ c ∈ F, c.falsifiedBy (assignSet ρ v true) = true)) →
      ∃ e ∈ (sweepAssigns rs hcards S).state.entries, e.1.falsifiedBy ρ = true
  | [], _, _, _, hρ, _, _, _ => nomatch hρ
  | ρ₀ :: rs, hcards, S, ρ, hρ, v, hF, hT => by
      dsimp only [sweepAssigns]
      rcases List.mem_cons.mp hρ with rfl | hrest
      · obtain ⟨e, he, hfe⟩ := sweepVars_covers_of_mem ρ (hcards ρ List.mem_cons_self)
          (List.finRange n) S v (List.mem_finRange v) hF hT
        exact ⟨e, sweepAssigns_preserves rs _ _ e he, hfe⟩
      · have hF' : (∃ e ∈ (sweepVars ρ₀ (hcards ρ₀ List.mem_cons_self) (List.finRange n) S).state.entries,
            e.1.falsifiedBy (assignSet ρ v false) = true) ∨
            (∃ c ∈ F, c.falsifiedBy (assignSet ρ v false) = true) :=
          hF.elim
            (fun ⟨e, he, hf⟩ => Or.inl ⟨e, sweepVars_preserves ρ₀ _ (List.finRange n) S e he, hf⟩)
            Or.inr
        have hT' : (∃ e ∈ (sweepVars ρ₀ (hcards ρ₀ List.mem_cons_self) (List.finRange n) S).state.entries,
            e.1.falsifiedBy (assignSet ρ v true) = true) ∨
            (∃ c ∈ F, c.falsifiedBy (assignSet ρ v true) = true) :=
          hT.elim
            (fun ⟨e, he, hf⟩ => Or.inl ⟨e, sweepVars_preserves ρ₀ _ (List.finRange n) S e he, hf⟩)
            Or.inr
        exact sweepAssigns_covers_of_mem rs _ _ ρ hrest v hF' hT'

private def gtBackwardSweep {n k : Nat} {F : CNF n} (S : SeededState F k) : SeededState F k :=
  sweepAssigns (allPartAssignsLe n k) (fun ρ hρ => (mem_allPartAssignsLe_iff ρ).mp hρ) S

private theorem gtBackwardSweep_preserves {n k : Nat} {F : CNF n} (S : SeededState F k) :
    ∀ e ∈ S.state.entries, e ∈ (gtBackwardSweep S).state.entries :=
  sweepAssigns_preserves _ _ S

private theorem gtBackwardSweep_length_ge {n k : Nat} {F : CNF n} (S : SeededState F k) :
    S.state.entries.length ≤ (gtBackwardSweep S).state.entries.length := by
  have hsub : ∀ c ∈ S.state.entries.map Prod.fst, c ∈ (gtBackwardSweep S).state.entries.map Prod.fst := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact List.mem_map.mpr ⟨e, gtBackwardSweep_preserves S e he, rfl⟩
  have hle := nodup_length_le_of_subset _ _ S.state.entries_nodup hsub
  simpa only [List.length_map] using hle

private def gtBackwardFixpoint {n k : Nat} {F : CNF n} :
    Nat → SeededState F k → SeededState F k
  | 0, S => S
  | fuel + 1, S =>
      let S' := gtBackwardSweep S
      if S'.state.entries.length == S.state.entries.length then S
      else gtBackwardFixpoint fuel S'

private theorem gtBackwardFixpoint_is_fixpoint {n k : Nat} {F : CNF n} :
    ∀ (fuel : Nat) (S : SeededState F k),
      (2 * n + 1) ^ k - S.state.entries.length < fuel →
      (gtBackwardSweep (gtBackwardFixpoint fuel S)).state.entries.length =
        (gtBackwardFixpoint fuel S).state.entries.length
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | fuel + 1, S, h => by
      dsimp only [gtBackwardFixpoint]
      cases heq : ((gtBackwardSweep S).state.entries.length == S.state.entries.length) with
      | true =>
          simp only [↓reduceIte]
          exact beq_iff_eq.mp heq
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hge := gtBackwardSweep_length_ge S
          have hne : (gtBackwardSweep S).state.entries.length ≠ S.state.entries.length :=
            beq_eq_false_iff_ne.mp heq
          have hlt : S.state.entries.length < (gtBackwardSweep S).state.entries.length := by omega
          have hcap := (gtBackwardSweep S).state.entries_length_le
          exact gtBackwardFixpoint_is_fixpoint fuel (gtBackwardSweep S) (by omega)

private theorem entries_mem_of_preserves_eq_len {n k : Nat} {F : CNF n}
    (S : SeededState F k)
    (heq : (gtBackwardSweep S).state.entries.length = S.state.entries.length) :
    ∀ e ∈ (gtBackwardSweep S).state.entries, e.1 ∈ S.state.entries.map Prod.fst := by
  intro e he
  by_contra hnin
  have hnd : (e.1 :: S.state.entries.map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨hnin, S.state.entries_nodup⟩
  have hsub : ∀ c ∈ e.1 :: S.state.entries.map Prod.fst,
      c ∈ (gtBackwardSweep S).state.entries.map Prod.fst := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact List.mem_map.mpr ⟨e, he, rfl⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hrest
      exact List.mem_map.mpr ⟨e₀, gtBackwardSweep_preserves S e₀ he₀, rfl⟩
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  simp only [List.length_cons, List.length_map] at hle
  omega

private theorem fixpoint_covers_strategy {n k : Nat} {F : CNF n} (S : SeededState F k)
    (hfix : (gtBackwardSweep S).state.entries.length = S.state.entries.length) :
    ∀ {ρ : PartialAssign n}, GTProverStrategy F k ρ →
      (∃ e ∈ S.state.entries, e.1.falsifiedBy ρ = true) ∨
      (∃ c ∈ F, c.falsifiedBy ρ = true)
  | _, .axiomWin c hc hf => Or.inr ⟨c, hc, hf⟩
  | _, .forget _ hsub strat =>
      (fixpoint_covers_strategy S hfix strat).elim
        (fun ⟨e, he, hf⟩ => Or.inl ⟨e, he, Clause.falsifiedBy_of_sub hsub hf⟩)
        (fun ⟨c, hc, hf⟩ => Or.inr ⟨c, hc, Clause.falsifiedBy_of_sub hsub hf⟩)
  | ρ, .query v hcard onF onT => by
      have hF := fixpoint_covers_strategy S hfix onF
      have hT := fixpoint_covers_strategy S hfix onT
      have hmemρ : ρ ∈ allPartAssignsLe n k := (mem_allPartAssignsLe_iff ρ).mpr hcard
      obtain ⟨e', he', hfe'⟩ := sweepAssigns_covers_of_mem (allPartAssignsLe n k)
        (fun σ hσ => (mem_allPartAssignsLe_iff σ).mp hσ) S ρ hmemρ v hF hT
      have hin : e'.1 ∈ S.state.entries.map Prod.fst :=
        entries_mem_of_preserves_eq_len S hfix e' he'
      obtain ⟨e, he, hfst⟩ := List.mem_map.mp hin
      exact Or.inl ⟨e, he, by rwa [hfst]⟩

private def buildProofFromNilEntry {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (e : Clause n × Nat) (he_mem : e ∈ S.entries) (he_nil : e.1 = []) : DAGResProof F := by
  have hidx := S.entries_idx e he_mem
  have hlt : e.2 < S.steps.length := hidx.1
  let pref := S.steps.take (e.2 + 1)
  have hlen : pref.length = e.2 + 1 := by
    dsimp only [pref]
    rw [List.length_take]
    exact Nat.min_eq_left (Nat.succ_le_of_lt hlt)
  have hne : pref ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    cases hlen
  have hlast : (pref.getLast hne).clause = [] := by
    obtain ⟨rawC, hget, hiff⟩ := hidx.2
    have hstep_eq : (pref.getLast hne).clause = rawC := by
      rw [List.getLast_eq_getElem hne]
      have hpos : pref.length - 1 = e.2 := by omega
      have hget' : GetElem?.getElem? (S.steps.map DAGResStep.clause) e.2 =
          some (S.steps[e.2]'hlt).clause := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
      rw [hget] at hget'
      have hraw : rawC = (S.steps[e.2]'hlt).clause := Option.some.inj hget'
      have hlt' : pref.length - 1 < pref.length := by omega
      have hget_take : pref[pref.length - 1]'hlt' = S.steps[e.2]'hlt := by
        dsimp only [pref]
        rw [List.getElem_take]
        congr 1
      rw [hget_take, hraw]
    rw [hstep_eq]
    cases hrc : rawC with
    | nil => rfl
    | cons x xs =>
        exfalso
        have hx : x ∈ e.1 := (hiff x).mp (by rw [hrc]; exact List.mem_cons_self)
        rw [he_nil] at hx
        cases hx
  exact
    { steps := pref
      valid := dagStepsValid_take S.steps [] (e.2 + 1) S.steps_valid
      nonempty := hne
      last_nil := hlast }

private theorem buildProofFromNilEntry_props {n k : Nat} {F : CNF n} (S : PebbleSolverState F k)
    (e : Clause n × Nat) (he_mem : e ∈ S.entries) (he_nil : e.1 = []) :
    let π := buildProofFromNilEntry S e he_mem he_nil
    narrowWidth π ≤ k ∧
    π.size ≤ 3 * (2 * n + 1) ^ k ∧
    (IsKLocalCNF F k → π.width ≤ k ∧ π.size ≤ (2 * n + 1) ^ k) := by
  intro π
  have hsteps_eq : π.steps = S.steps.take (e.2 + 1) := rfl
  have hsub_take : ∀ s ∈ π.steps, s ∈ S.steps := fun s hs => by
    rw [hsteps_eq] at hs
    exact List.mem_of_mem_take hs
  have hnw : narrowWidth π ≤ k := by
    rw [narrowWidth_le_iff_all_isNarrowStep, List.all_eq_true]
    intro s hs
    exact List.all_eq_true.mp S.steps_narrow s (hsub_take s hs)
  have htake_le : π.size ≤ S.steps.length := by
    change π.steps.length ≤ S.steps.length
    rw [hsteps_eq, List.length_take]
    exact Nat.min_le_right _ _
  have hcap := S.entries_length_le
  have hsz3 : π.size ≤ 3 * (2 * n + 1) ^ k :=
    Nat.le_trans htake_le (Nat.le_trans S.steps_len_le (Nat.mul_le_mul_left 3 hcap))
  refine ⟨hnw, hsz3, fun hloc => ?_⟩
  obtain ⟨heq_len, hw_all⟩ := S.klocal_exact hloc
  refine ⟨dagStepsWidth_le_of_all fun s hs => hw_all s (hsub_take s hs), ?_⟩
  omega

private def extractProofFromState {n k : Nat} {F : CNF n} (S : PebbleSolverState F k) :
    Option (DAGResProof F) :=
  match h : S.entries.find? (fun e : Clause n × Nat => decide (e.1 = [])) with
  | none => none
  | some e =>
      some (buildProofFromNilEntry S e (List.mem_of_find?_eq_some h)
        (of_decide_eq_true (List.find?_some (p := fun e : Clause n × Nat => decide (e.1 = [])) h)))

/-- **Computable `k`-Pebble Backward-Induction Solver (`gtSolvePebbleGame F k`):**
Decides `GTPebbleGame F k` (equivalently `HasNarrowRes F k`) by fixed-point backward induction over
`allPartAssignsLe n k` and extracts an explicit `DAGResProof F` whenever Prover wins. -/
def gtSolvePebbleGame {n : Nat} (F : CNF n) (k : Nat) : Option (DAGResProof F) :=
  let S_fix := gtBackwardFixpoint ((2 * n + 1) ^ k + 1) (seedInitialState F k)
  extractProofFromState S_fix.state

/-- **Soundness & Exact Size Bound (`gtSolvePebbleGame_sound`):**
Whenever `gtSolvePebbleGame F k = some π`:
1. `narrowWidth π ≤ k` and `π.size ≤ 3 * (2 * n + 1) ^ k` unconditionally (certifying
   `F.Unsatisfiable` and `GTPebbleGame F k`).
2. Whenever `IsKLocalCNF F k` (`cnfWidth F ≤ k`), `π.width ≤ k` and `π.size ≤ (2 * n + 1) ^ k`. -/
theorem gtSolvePebbleGame_sound {n k : Nat} {F : CNF n} {π : DAGResProof F}
    (h : gtSolvePebbleGame F k = some π) :
    narrowWidth π ≤ k ∧
    π.size ≤ 3 * (2 * n + 1) ^ k ∧
    F.Unsatisfiable ∧
    GTPebbleGame F k ∧
    (IsKLocalCNF F k → π.width ≤ k ∧ π.size ≤ (2 * n + 1) ^ k) := by
  let S_fix := gtBackwardFixpoint ((2 * n + 1) ^ k + 1) (seedInitialState F k)
  have hext : extractProofFromState S_fix.state = some π := h
  unfold extractProofFromState at hext
  split at hext
  · cases hext
  · next e hfind =>
      let π₀ := buildProofFromNilEntry S_fix.state e (List.mem_of_find?_eq_some hfind)
        (of_decide_eq_true (List.find?_some (p := fun e : Clause n × Nat => decide (e.1 = [])) hfind))
      have hπ : π₀ = π := Option.some.inj hext
      subst hπ
      obtain ⟨hnw, hsz3, hkl⟩ := buildProofFromNilEntry_props S_fix.state e
        (List.mem_of_find?_eq_some hfind)
        (of_decide_eq_true (List.find?_some (p := fun e : Clause n × Nat => decide (e.1 = [])) hfind))
      exact ⟨hnw, hsz3, dagRes_sound π₀,
        (gt_pebble_game_iff_narrow_res F k).1.mpr ⟨⟨π₀, hnw⟩⟩, hkl⟩

/-- **Completeness (`gtSolvePebbleGame_complete`):**
Whenever Prover wins `GTPebbleGame F k` (equivalently `HasNarrowRes F k`), `gtSolvePebbleGame F k`
returns `some π` with an explicit narrow width-`≤ k` `DAGResProof F`. -/
theorem gtSolvePebbleGame_complete {n k : Nat} {F : CNF n} (hwin : GTPebbleGame F k) :
    ∃ π : DAGResProof F, gtSolvePebbleGame F k = some π := by
  rcases hwin with ⟨P⟩
  let S_fix := gtBackwardFixpoint ((2 * n + 1) ^ k + 1) (seedInitialState F k)
  have hfix : (gtBackwardSweep S_fix).state.entries.length = S_fix.state.entries.length :=
    gtBackwardFixpoint_is_fixpoint ((2 * n + 1) ^ k + 1) (seedInitialState F k) (by omega)
  have hcov := fixpoint_covers_strategy S_fix hfix P
  have hex_nil : ∃ e ∈ S_fix.state.entries, e.1 = [] := by
    rcases hcov with ⟨e, he, hf⟩ | ⟨c, hc, hf⟩
    · exact ⟨e, he, (Clause.falsifiedBy_emptyAssign_iff e.1).mp hf⟩
    · have hc_nil : c = [] := (Clause.falsifiedBy_emptyAssign_iff c).mp hf
      have hw0 : clauseWidth c ≤ k := by rw [hc_nil, clauseWidth_nil]; exact Nat.zero_le k
      obtain ⟨e, he, hfst⟩ := List.mem_map.mp (S_fix.seeded c hc hw0)
      rw [hc_nil] at hfst
      exact ⟨e, he, hfst⟩
  change ∃ π : DAGResProof F, extractProofFromState S_fix.state = some π
  unfold extractProofFromState
  split
  · next hnone =>
      exfalso
      obtain ⟨e, he, hnil⟩ := hex_nil
      exact List.find?_eq_none.mp hnone e he (decide_eq_true hnil)
  · exact ⟨_, rfl⟩

/-- Exact decision equivalence for `gtSolvePebbleGame F k`. -/
theorem gtSolvePebbleGame_isSome_iff {n : Nat} (F : CNF n) (k : Nat) :
    ((gtSolvePebbleGame F k).isSome = true ↔ GTPebbleGame F k) ∧
    ((gtSolvePebbleGame F k).isSome = true ↔ HasNarrowRes F k) := by
  have h1 : (gtSolvePebbleGame F k).isSome = true ↔ GTPebbleGame F k := by
    constructor
    · intro hs
      cases h : gtSolvePebbleGame F k with
      | none => rw [h] at hs; cases hs
      | some π => exact (gtSolvePebbleGame_sound h).2.2.2.1
    · intro hwin
      obtain ⟨π, hπ⟩ := gtSolvePebbleGame_complete hwin
      rw [hπ]
      rfl
  exact ⟨h1, h1.trans (gt_pebble_game_iff_narrow_res F k).1⟩

/-- **Exact Size-Bounded Narrow Refutation Extraction (`gtSolvePebbleGame_size_bound`):**
Whenever `GTPebbleGame F k` holds, `gtSolvePebbleGame F k` extracts an explicit `DAGResProof F` of
narrow width `≤ k` and size `≤ 3 * (2 * n + 1) ^ k` (and whenever `IsKLocalCNF F k`, width `≤ k`
and size `≤ (2 * n + 1) ^ k`). -/
theorem gtSolvePebbleGame_size_bound {n k : Nat} {F : CNF n} (hwin : GTPebbleGame F k) :
    ∃ π : DAGResProof F,
      gtSolvePebbleGame F k = some π ∧
      narrowWidth π ≤ k ∧
      π.size ≤ 3 * (2 * n + 1) ^ k ∧
      (IsKLocalCNF F k → π.width ≤ k ∧ π.size ≤ (2 * n + 1) ^ k) := by
  obtain ⟨π, hπ⟩ := gtSolvePebbleGame_complete hwin
  obtain ⟨hnw, hsz3, _, _, hkl⟩ := gtSolvePebbleGame_sound hπ
  exact ⟨π, hπ, hnw, hsz3, hkl⟩

/-- Explicit upper bound on the number of backward-induction witness-probe operations executed by
`gtSolvePebbleGame F k`. -/
def gtSolvePebbleGameSteps {n : Nat} (F : CNF n) (k : Nat) : Nat :=
  ((2 * n + 1) ^ k + 1) * (allPartAssignsLe n k).length * (n + 1) * ((2 * n + 1) ^ k + F.length + 1)

private def assignToCanonClause {n : Nat} (ρ : PartialAssign n) : Clause n :=
  canonSort ((assignDom ρ).filterMap fun v => (ρ v).map fun b => ⟨v, !b⟩)

private theorem assignToCanonClause_inj {n : Nat} {ρ₁ ρ₂ : PartialAssign n}
    (h : assignToCanonClause ρ₁ = assignToCanonClause ρ₂) : ρ₁ = ρ₂ := by
  funext v
  have hmem : ∀ b : Bool, ρ₁ v = some b ↔ ρ₂ v = some b := by
    intro b
    have hiff : (⟨v, !b⟩ : Lit n) ∈ assignToCanonClause ρ₁ ↔
        (⟨v, !b⟩ : Lit n) ∈ assignToCanonClause ρ₂ := by rw [h]
    have hspec : ∀ (ρ : PartialAssign n),
        (⟨v, !b⟩ : Lit n) ∈ assignToCanonClause ρ ↔ ρ v = some b := by
      intro ρ
      dsimp only [assignToCanonClause]
      rw [mem_canonSort, List.mem_filterMap]
      constructor
      · rintro ⟨u, _, hmap⟩
        cases hru : ρ u with
        | none => rw [hru] at hmap; cases hmap
        | some b' =>
            rw [hru, Option.map_some, Option.some.injEq] at hmap
            have hv_eq : u = v := congrArg Lit.var hmap
            have hb_eq : (!b') = (!b) := congrArg Lit.sign hmap
            subst hv_eq
            have hb' : b' = b := by cases b <;> cases b' <;> first | rfl | cases hb_eq
            subst hb'
            exact hru
      · intro hrv
        refine ⟨v, (mem_assignDom_iff ρ v).mpr (by rw [hrv]; rfl), ?_⟩
        rw [hrv, Option.map_some]
    rw [hspec ρ₁, hspec ρ₂] at hiff
    exact hiff
  cases h1 : ρ₁ v with
  | none =>
      cases h2 : ρ₂ v with
      | none => rfl
      | some b =>
          have := (hmem b).mpr h2
          rw [h1] at this; cases this
  | some b =>
      exact ((hmem b).mp h1).symm

/-- Exact cardinality bound `(allPartAssignsLe n k).length ≤ (2 * n + 1) ^ k`. -/
theorem allPartAssignsLe_length_le_pow (n k : Nat) :
    (allPartAssignsLe n k).length ≤ (2 * n + 1) ^ k := by
  let cs := (allPartAssignsLe n k).map assignToCanonClause
  have hnd : cs.Nodup := List.Nodup.map (fun _ _ h => assignToCanonClause_inj h)
    (allPartAssignsLe_nodup n k)
  have hlen : ∀ c ∈ cs, c.length ≤ k := by
    intro c hc
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hc
    dsimp only [assignToCanonClause]
    rw [canonSort_length_eq_width]
    let lits : Clause n := (assignDom ρ).filterMap fun v => (ρ v).map fun b => ⟨v, !b⟩
    have h1 : clauseWidth lits ≤ lits.length := length_dedupLits_le lits
    have h2 : lits.length ≤ (assignDom ρ).length := List.length_filterMap_le _ _
    have h3 : (assignDom ρ).length ≤ k := (mem_allPartAssignsLe_iff ρ).mp hρ
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  have hle := clause_list_length_le cs hnd hlen
  simpa only [cs, List.length_map] using hle

/-- **`n ^ {O(k)}` Backward-Induction Complexity Bound (`gtSolvePebbleGameSteps_bound`):**
Total backward-induction work is bounded by
`((2 * n + 1) ^ k + 1) * (2 * n + 1) ^ k * (n + 1) * ((2 * n + 1) ^ k + F.length + 1)`. -/
theorem gtSolvePebbleGameSteps_bound {n : Nat} (F : CNF n) (k : Nat) :
    gtSolvePebbleGameSteps F k ≤
      ((2 * n + 1) ^ k + 1) * (2 * n + 1) ^ k * (n + 1) * ((2 * n + 1) ^ k + F.length + 1) := by
  dsimp only [gtSolvePebbleGameSteps]
  have h1 := allPartAssignsLe_length_le_pow n k
  have h2 := Nat.mul_le_mul_left ((2 * n + 1) ^ k + 1) h1
  have h3 := Nat.mul_le_mul_right (n + 1) h2
  exact Nat.mul_le_mul_right ((2 * n + 1) ^ k + F.length + 1) h3

/-! ## Section 2: `4`-Pebble Prover Strategy & `O(n^3)` `DAGRes` Refutation for Extended `LOP_n` -/

/-- Certified append-only `DAGRes` proof builder maintaining width `≤ w` on all steps. -/
structure WidthDAGBuilder {n : Nat} (F : CNF n) (w : Nat) where
  -- Accumulated valid `DAGResStep` list.
  steps : List (DAGResStep n)
  -- Validity of all steps against `F`.
  valid : dagStepsValid F [] steps = true
  -- Uniform clause-width bound `≤ w` on every step.
  width_le : ∀ s ∈ steps, clauseWidth s.clause ≤ w

/-- Empty `WidthDAGBuilder F w`. -/
def WidthDAGBuilder.empty {n : Nat} (F : CNF n) (w : Nat) : WidthDAGBuilder F w where
  steps := []
  valid := rfl
  width_le := fun _ h => nomatch h

/-- Predicate asserting that clause `c` sits at step index `idx` inside builder `B`. -/
def WidthDAGBuilder.HasAt {n w : Nat} {F : CNF n} (B : WidthDAGBuilder F w)
    (idx : Nat) (c : Clause n) : Prop :=
  idx < B.steps.length ∧ GetElem?.getElem? (B.steps.map DAGResStep.clause) idx = some c

/-- Append a single valid step of width `≤ w` to `B`. -/
def WidthDAGBuilder.push {n w : Nat} {F : CNF n} (B : WidthDAGBuilder F w)
    (s : DAGResStep n) (hv : s.isValid F (B.steps.map DAGResStep.clause) = true)
    (hw : clauseWidth s.clause ≤ w) : WidthDAGBuilder F w where
  steps := B.steps ++ [s]
  valid := dagStepsValid_append_step B.steps [] s B.valid (by simpa using hv)
  width_le := by
    intro t ht
    rcases List.mem_append.mp ht with htB | htNew
    · exact B.width_le t htB
    · obtain rfl := List.mem_singleton.mp htNew
      exact hw

private theorem push_preserves_hasAt {n w : Nat} {F : CNF n} (B : WidthDAGBuilder F w)
    (s : DAGResStep n) (hv : s.isValid F (B.steps.map DAGResStep.clause) = true)
    (hw : clauseWidth s.clause ≤ w) {idx : Nat} {c : Clause n} (h : B.HasAt idx c) :
    (B.push s hv hw).HasAt idx c := by
  have h1 := h.1
  refine ⟨by dsimp only [WidthDAGBuilder.push]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
  dsimp only [WidthDAGBuilder.push]
  rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact h1)]
  exact h.2

private theorem push_hasAt_new {n w : Nat} {F : CNF n} (B : WidthDAGBuilder F w)
    (s : DAGResStep n) (hv : s.isValid F (B.steps.map DAGResStep.clause) = true)
    (hw : clauseWidth s.clause ≤ w) :
    (B.push s hv hw).HasAt B.steps.length s.clause := by
  refine ⟨by dsimp only [WidthDAGBuilder.push]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
  dsimp only [WidthDAGBuilder.push]
  rw [List.map_append,
    List.getElem?_append_right (by rw [List.length_map]),
    List.length_map, Nat.sub_self]
  rfl

private theorem clauseWidth_le_of_length_le {n w : Nat} {c : Clause n} (h : c.length ≤ w) :
    clauseWidth c ≤ w :=
  Nat.le_trans (length_dedupLits_le c) h

/-- Append an axiom clause `c ∈ F` of width `≤ w` to `B`. -/
def WidthDAGBuilder.pushAxiom {n w : Nat} {F : CNF n} (B : WidthDAGBuilder F w)
    (c : Clause n) (hc : c ∈ F) (hw : clauseWidth c ≤ w) : WidthDAGBuilder F w :=
  B.push (.axiomClause c) (by simpa [DAGResStep.isValid] using hc) hw

/-- Append a weakening step from `idx` (`c₀`) to `c` of width `≤ w`. -/
def WidthDAGBuilder.pushWeaken {n w : Nat} {F : CNF n} (B : WidthDAGBuilder F w)
    (idx : Nat) (c₀ c : Clause n) (h0 : B.HasAt idx c₀)
    (hsub : ∀ l ∈ c₀, l ∈ c) (hw : clauseWidth c ≤ w) : WidthDAGBuilder F w :=
  B.push (.weaken idx c)
    (by
      dsimp only [DAGResStep.isValid]
      change (match GetElem?.getElem? (B.steps.map DAGResStep.clause) idx with
        | none => false
        | some c' => c'.all fun lt => decide (lt ∈ c)) = true
      rw [h0.2, List.all_eq_true]
      exact fun l hl => decide_eq_true (hsub l hl))
    hw

/-- Append a resolution step on pivot `v` from `iL` (`cL`) and `iR` (`cR`) to `c` of width `≤ w`. -/
def WidthDAGBuilder.pushResolve {n w : Nat} {F : CNF n} (B : WidthDAGBuilder F w)
    (v : Fin n) (iL iR : Nat) (cL cR c : Clause n)
    (hL : B.HasAt iL cL) (hR : B.HasAt iR cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (hw : clauseWidth c ≤ w) : WidthDAGBuilder F w :=
  B.push (.resolve v iL iR c)
    (by
      dsimp only [DAGResStep.isValid]
      change (match GetElem?.getElem? (B.steps.map DAGResStep.clause) iL,
          GetElem?.getElem? (B.steps.map DAGResStep.clause) iR with
        | some cL₀, some cR₀ =>
            decide (⟨v, true⟩ ∈ cL₀) && decide (⟨v, false⟩ ∈ cR₀) &&
              (cL₀.all fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
              (cR₀.all fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
        | _, _ => false) = true
      rw [hL.2, hR.2]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      exact ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩)
    hw

/-- Finalize a `WidthDAGBuilder F w` containing `[]` at `idx` into a certified `DAGResProof F`
with `π.width ≤ w`, `π.size ≤ B.steps.length`, and every step of `π` drawn from `B.steps`. -/
def WidthDAGBuilder.finish {n w : Nat} {F : CNF n} (B : WidthDAGBuilder F w)
    (idx : Nat) (h : B.HasAt idx []) :
    { π : DAGResProof F // π.width ≤ w ∧ π.size ≤ B.steps.length ∧ ∀ s ∈ π.steps, s ∈ B.steps } := by
  have h1 : idx < B.steps.length := h.1
  have h2 : GetElem?.getElem? (B.steps.map DAGResStep.clause) idx = some [] := h.2
  let pref := B.steps.take (idx + 1)
  have hlen : pref.length = idx + 1 := by
    dsimp only [pref]
    rw [List.length_take]
    exact Nat.min_eq_left (Nat.succ_le_of_lt h1)
  have hne : pref ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    cases hlen
  have hlast : (pref.getLast hne).clause = [] := by
    rw [List.getLast_eq_getElem hne]
    have hpos : pref.length - 1 = idx := by omega
    have hget' : GetElem?.getElem? (B.steps.map DAGResStep.clause) idx =
        some (B.steps[idx]'h1).clause := by
      rw [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some]
    rw [h2] at hget'
    have hnil_step : (B.steps[idx]'h1).clause = [] := (Option.some.inj hget').symm
    have hlt' : pref.length - 1 < pref.length := by omega
    have hget_take : pref[pref.length - 1]'hlt' = B.steps[idx]'h1 := by
      dsimp only [pref]
      rw [List.getElem_take]
      congr 1
    rw [hget_take, hnil_step]
  let π : DAGResProof F :=
    { steps := pref
      valid := dagStepsValid_take B.steps [] (idx + 1) B.valid
      nonempty := hne
      last_nil := hlast }
  refine ⟨π, dagStepsWidth_le_of_all fun s hs => B.width_le s (List.mem_of_mem_take hs),
    by change pref.length ≤ B.steps.length; dsimp only [pref]; rw [List.length_take]; exact Nat.min_le_right _ _,
    fun s hs => List.mem_of_mem_take hs⟩

private theorem dagStepsValid_step_at_local {n : Nat} {F : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid F prev steps = true →
      ∀ (i : Nat) (hi : i < steps.length),
        (steps[i]'hi).isValid F (prev ++ (steps.take i).map DAGResStep.clause) = true
  | [], _, _, _, hi => nomatch hi
  | s :: ss, prev, hv, 0, _ => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simpa only [List.take_zero, List.map_nil, List.append_nil, List.getElem_cons_zero] using hv.1
  | s :: ss, prev, hv, i + 1, hi => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hi' : i < ss.length := Nat.lt_of_succ_lt_succ hi
      have ih := dagStepsValid_step_at_local ss (prev ++ [s.clause]) hv.2 i hi'
      simpa only [List.take_succ_cons, List.map_cons, List.append_assoc, List.singleton_append,
        List.getElem_cons_succ] using ih

private theorem index_lt_of_take_map {α β : Type} (xs : List α) (f : α → β)
    {i j : Nat} {b : β} (h : GetElem?.getElem? (List.map f (xs.take i)) j = some b) :
    j < i ∧ j < xs.length := by
  have hlt : j < (List.map f (xs.take i)).length := by
    rcases Nat.lt_or_ge j (List.map f (xs.take i)).length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at h
      cases h
  rw [List.length_map, List.length_take] at hlt
  exact ⟨Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _),
    Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)⟩

private theorem getElem?_take_map_local {α β : Type} (xs : List α) (f : α → β) {i j : Nat}
    (hj : j < i) (hi : i ≤ xs.length) :
    GetElem?.getElem? ((xs.take i).map f) j = some (f (xs[j]'(Nat.lt_of_lt_of_le hj hi))) := by
  have hj_take : j < (xs.take i).length := by
    rw [List.length_take]
    exact Nat.lt_min.mpr ⟨hj, Nat.lt_of_lt_of_le hj hi⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem hj_take, Option.map_some, List.getElem_take]

private def narrowStepsToBoundedDepthStrategy {n k : Nat} {F : CNF n}
    (steps : List (DAGResStep n))
    (hvalid : dagStepsValid F [] steps = true)
    (hnarrow : steps.all (isNarrowStep k) = true) :
    ∀ (fuel i : Nat) (_hfuel : i < fuel) (hi : i < steps.length) (ρ : PartialAssign n),
      (steps[i]'hi).clause.falsifiedBy ρ = true →
      { P : GTProverStrategy F k ρ // P.queryDepth ≤ i }
  | 0, _, hfuel, _, _, _ => False.elim (Nat.not_lt_zero _ hfuel)
  | fuel + 1, i, hfuel, hi, ρ, hf => by
      have hstep := dagStepsValid_step_at_local steps [] hvalid i hi
      rw [List.nil_append] at hstep
      have hstep_n : isNarrowStep k (steps[i]'hi) = true :=
        List.all_eq_true.mp hnarrow (steps[i]'hi) (List.getElem_mem hi)
      let pref := List.map DAGResStep.clause (steps.take i)
      cases hs : steps[i] with
      | axiomClause c =>
          rw [hs] at hstep hf
          exact ⟨.axiomWin c (of_decide_eq_true hstep) hf, Nat.zero_le i⟩
      | weaken idx c =>
          rw [hs] at hstep hf
          change (match pref[idx]? with
            | none => false
            | some c₀ => c₀.all fun lt => decide (lt ∈ c)) = true at hstep
          cases hget : pref[idx]? with
          | none => rw [hget] at hstep; cases hstep
          | some c₀ =>
              rw [hget, List.all_eq_true] at hstep
              obtain ⟨hidx_lt, hidx_len⟩ := index_lt_of_take_map steps DAGResStep.clause hget
              have hget_eq := getElem?_take_map_local steps DAGResStep.clause hidx_lt (Nat.le_of_lt hi)
              change pref[idx]? = some (steps[idx]'hidx_len).clause at hget_eq
              rw [hget] at hget_eq
              have hc₀_eq : c₀ = (steps[idx]'hidx_len).clause := Option.some.inj hget_eq
              have hf₀ : (steps[idx]'hidx_len).clause.falsifiedBy ρ = true := by
                rw [← hc₀_eq, Clause.falsifiedBy_iff]
                intro lt hlt
                exact (Clause.falsifiedBy_iff ρ c).mp hf lt (of_decide_eq_true (hstep lt hlt))
              have hidx_fuel : idx < fuel := Nat.lt_of_lt_of_le hidx_lt (Nat.le_of_lt_succ hfuel)
              let ⟨P, hd⟩ := narrowStepsToBoundedDepthStrategy steps hvalid hnarrow fuel idx
                hidx_fuel hidx_len ρ hf₀
              exact ⟨P, Nat.le_trans hd (Nat.le_of_lt hidx_lt)⟩
      | resolve v iL iR c =>
          rw [hs] at hstep hstep_n hf
          change (match pref[iL]?, pref[iR]? with
            | some cL, some cR =>
                decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) &&
                  (cL.all fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
                  (cR.all fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
            | _, _ => false) = true at hstep
          cases hL : pref[iL]? with
          | none => rw [hL] at hstep; cases hstep
          | some cL =>
              cases hR : pref[iR]? with
              | none => rw [hL, hR] at hstep; cases hstep
              | some cR =>
                  rw [hL, hR] at hstep
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hstep
                  obtain ⟨⟨_, hsubL⟩, hsubR⟩ := hstep
                  obtain ⟨hiL_lt, hiL_len⟩ := index_lt_of_take_map steps DAGResStep.clause hL
                  obtain ⟨hiR_lt, hiR_len⟩ := index_lt_of_take_map steps DAGResStep.clause hR
                  have hcL_eq : cL = (steps[iL]'hiL_len).clause := by
                    have h := getElem?_take_map_local steps DAGResStep.clause hiL_lt (Nat.le_of_lt hi)
                    change pref[iL]? = some (steps[iL]'hiL_len).clause at h
                    rw [hL] at h; exact Option.some.inj h
                  have hcR_eq : cR = (steps[iR]'hiR_len).clause := by
                    have h := getElem?_take_map_local steps DAGResStep.clause hiR_lt (Nat.le_of_lt hi)
                    change pref[iR]? = some (steps[iR]'hiR_len).clause at h
                    rw [hR] at h; exact Option.some.inj h
                  have hiL_fuel : iL < fuel := Nat.lt_of_lt_of_le hiL_lt (Nat.le_of_lt_succ hfuel)
                  have hiR_fuel : iR < fuel := Nat.lt_of_lt_of_le hiR_lt (Nat.le_of_lt_succ hfuel)
                  have hcw : clauseWidth c ≤ k := of_decide_eq_true hstep_n
                  let ρ₀ := assignRestrict ρ (clauseVars c)
                  have hsub₀ : SubAssign ρ₀ ρ := assignRestrict_subAssign ρ (clauseVars c)
                  have hcard₀ : assignCard ρ₀ ≤ k :=
                    Nat.le_trans (assignCard_assignRestrict_le ρ (clauseVars c))
                      (Nat.le_trans (clauseVarWidth_le_clauseWidth c) hcw)
                  have hfc₀ : c.falsifiedBy ρ₀ = true :=
                    falsifiedBy_assignRestrict_of_vars_sub
                      (fun _ hlt => var_mem_clauseVars_of_mem hlt) hf
                  cases hrv : ρ₀ v with
                  | some val =>
                      cases val with
                      | false =>
                          have hfL : (steps[iL]'hiL_len).clause.falsifiedBy ρ₀ = true := by
                            rw [← hcL_eq, Clause.falsifiedBy_iff]
                            intro lt hlt
                            rcases hsubL lt hlt with rfl | hlt_c
                            · exact hrv
                            · exact (Clause.falsifiedBy_iff ρ₀ c).mp hfc₀ lt hlt_c
                          let ⟨PL, hdL⟩ := narrowStepsToBoundedDepthStrategy steps hvalid hnarrow
                            fuel iL hiL_fuel hiL_len ρ₀ hfL
                          exact ⟨.forget ρ₀ hsub₀ PL, Nat.le_trans hdL (Nat.le_of_lt hiL_lt)⟩
                      | true =>
                          have hfR : (steps[iR]'hiR_len).clause.falsifiedBy ρ₀ = true := by
                            rw [← hcR_eq, Clause.falsifiedBy_iff]
                            intro lt hlt
                            rcases hsubR lt hlt with rfl | hlt_c
                            · exact hrv
                            · exact (Clause.falsifiedBy_iff ρ₀ c).mp hfc₀ lt hlt_c
                          let ⟨PR, hdR⟩ := narrowStepsToBoundedDepthStrategy steps hvalid hnarrow
                            fuel iR hiR_fuel hiR_len ρ₀ hfR
                          exact ⟨.forget ρ₀ hsub₀ PR, Nat.le_trans hdR (Nat.le_of_lt hiR_lt)⟩
                  | none =>
                      have hfcF : c.falsifiedBy (assignSet ρ₀ v false) = true :=
                        Clause.falsifiedBy_of_sub (subAssign_assignSet_of_none hrv false) hfc₀
                      have hfcT : c.falsifiedBy (assignSet ρ₀ v true) = true :=
                        Clause.falsifiedBy_of_sub (subAssign_assignSet_of_none hrv true) hfc₀
                      have hfL : (steps[iL]'hiL_len).clause.falsifiedBy (assignSet ρ₀ v false) = true := by
                        rw [← hcL_eq, Clause.falsifiedBy_iff]
                        intro lt hlt
                        rcases hsubL lt hlt with rfl | hlt_c
                        · exact assignSet_self ρ₀ v false
                        · exact (Clause.falsifiedBy_iff _ c).mp hfcF lt hlt_c
                      have hfR : (steps[iR]'hiR_len).clause.falsifiedBy (assignSet ρ₀ v true) = true := by
                        rw [← hcR_eq, Clause.falsifiedBy_iff]
                        intro lt hlt
                        rcases hsubR lt hlt with rfl | hlt_c
                        · exact assignSet_self ρ₀ v true
                        · exact (Clause.falsifiedBy_iff _ c).mp hfcT lt hlt_c
                      let ⟨PL, hdL⟩ := narrowStepsToBoundedDepthStrategy steps hvalid hnarrow
                        fuel iL hiL_fuel hiL_len (assignSet ρ₀ v false) hfL
                      let ⟨PR, hdR⟩ := narrowStepsToBoundedDepthStrategy steps hvalid hnarrow
                        fuel iR hiR_fuel hiR_len (assignSet ρ₀ v true) hfR
                      refine ⟨.forget ρ₀ hsub₀ (.query v hcard₀ PL PR), ?_⟩
                      dsimp only [GTProverStrategy.queryDepth]
                      have h1 : PL.queryDepth + 1 ≤ i := Nat.le_trans (Nat.succ_le_succ hdL) hiL_lt
                      have h2 : PR.queryDepth + 1 ≤ i := Nat.le_trans (Nat.succ_le_succ hdR) hiR_lt
                      omega

/-- Compile any `NarrowRes F k` refutation into a `GTProverStrategy F k (emptyAssign n)` whose
query depth is bounded by `π.proof.size`. -/
def narrowRes_to_boundedDepthStrategy {n k : Nat} {F : CNF n} (π : NarrowRes F k) :
    { P : GTProverStrategy F k (emptyAssign n) // P.queryDepth ≤ π.proof.size } := by
  have hpos : 0 < π.proof.steps.length := List.length_pos_of_ne_nil π.proof.nonempty
  have hlast_lt : π.proof.steps.length - 1 < π.proof.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hnarrow : π.proof.steps.all (isNarrowStep k) = true :=
    (narrowWidth_le_iff_all_isNarrowStep π.proof).mp π.narrow
  have hlast_nil : (π.proof.steps[π.proof.steps.length - 1]'hlast_lt).clause = [] := by
    rw [← List.getLast_eq_getElem π.proof.nonempty]
    exact π.proof.last_nil
  have hf : (π.proof.steps[π.proof.steps.length - 1]'hlast_lt).clause.falsifiedBy
      (emptyAssign n) = true := by
    rw [hlast_nil]; rfl
  let ⟨P, hd⟩ := narrowStepsToBoundedDepthStrategy π.proof.steps π.proof.valid hnarrow
    π.proof.steps.length (π.proof.steps.length - 1) hlast_lt hlast_lt (emptyAssign n) hf
  exact ⟨P, Nat.le_trans hd (Nat.sub_le _ _)⟩

/-- Total number of Boolean variables in the `3`-CNF Tseitin-extended Linear Ordering Principle
`extLopCNF n`: `n * n` order variables `x_{i, j}` plus `n * (n + 1)` prefix-witness variables `p_{i, r}`. -/
def extLopVars (n : Nat) : Nat :=
  n * n + n * (n + 1)

/-- Order variable `x_{i, j}` ("`i < j`") inside `Fin (extLopVars n)`. -/
def extLopX (n : Nat) (i j : Fin n) : Fin (extLopVars n) :=
  ⟨(gtVar n i j).val, Nat.lt_of_lt_of_le (gtVar n i j).isLt (Nat.le_add_right _ _)⟩

/-- Prefix-disjunction witness variable `p_{i, r}` encoding `⋁_{j < r, j ≠ i} x_{i, j}` inside
`Fin (extLopVars n)`. -/
def extLopP (n : Nat) (i : Fin n) (r : Fin (n + 1)) : Fin (extLopVars n) :=
  ⟨n * n + i.val * (n + 1) + r.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have hmul : (i.val + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [extLopVars]
    omega⟩

/-- Asymmetry clause `¬x_{i, j} ∨ ¬x_{j, i}` in `extLopCNF n`. -/
def extLopAsymClause (n : Nat) (i j : Fin n) : Clause (extLopVars n) :=
  [⟨extLopX n i j, false⟩, ⟨extLopX n j i, false⟩]

/-- Transitivity clause `¬x_{i, j} ∨ ¬x_{j, k} ∨ x_{i, k}` in `extLopCNF n`. -/
def extLopTransClause (n : Nat) (i j k : Fin n) : Clause (extLopVars n) :=
  [⟨extLopX n i j, false⟩, ⟨extLopX n j k, false⟩, ⟨extLopX n i k, true⟩]

/-- Empty-prefix unit clause `[¬p_{i, 0}]` in `extLopCNF n`. -/
def extLopZeroClause (n : Nat) (i : Fin n) : Clause (extLopVars n) :=
  [⟨extLopP n i ⟨0, Nat.succ_pos n⟩, false⟩]

/-- Full-prefix no-maximum unit clause `[p_{i, n}]` in `extLopCNF n`. -/
def extLopTopClause (n : Nat) (i : Fin n) : Clause (extLopVars n) :=
  [⟨extLopP n i ⟨n, Nat.lt_succ_self n⟩, true⟩]

/-- Skip-down clause `¬p_{i, i+1} ∨ p_{i, i}` in `extLopCNF n`. -/
def extLopSkipDown (n : Nat) (i : Fin n) : Clause (extLopVars n) :=
  [⟨extLopP n i ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, false⟩,
   ⟨extLopP n i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, true⟩]

/-- Skip-up clause `¬p_{i, i} ∨ p_{i, i+1}` in `extLopCNF n`. -/
def extLopSkipUp (n : Nat) (i : Fin n) : Clause (extLopVars n) :=
  [⟨extLopP n i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, false⟩,
   ⟨extLopP n i ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, true⟩]

/-- Prefix-splitting clause `¬p_{i, r+1} ∨ p_{i, r} ∨ x_{i, r}` for `r ≠ i`. -/
def extLopSplitClause (n : Nat) (i r : Fin n) : Clause (extLopVars n) :=
  [⟨extLopP n i ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, false⟩,
   ⟨extLopP n i ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, true⟩,
   ⟨extLopX n i r, true⟩]

/-- Witness implication `¬x_{i, r} ∨ p_{i, r+1}` for `r ≠ i`. -/
def extLopImpX (n : Nat) (i r : Fin n) : Clause (extLopVars n) :=
  [⟨extLopX n i r, false⟩, ⟨extLopP n i ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, true⟩]

/-- Prefix monotonicity `¬p_{i, r} ∨ p_{i, r+1}` for any `r : Fin n`. -/
def extLopImpPrev (n : Nat) (i r : Fin n) : Clause (extLopVars n) :=
  [⟨extLopP n i ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, false⟩,
   ⟨extLopP n i ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, true⟩]

/-- All asymmetry clauses of `extLopCNF n`. -/
def extLopAsymClauses (n : Nat) : CNF (extLopVars n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (j ≠ i)).map fun j => extLopAsymClause n i j

/-- All transitivity clauses of `extLopCNF n`. -/
def extLopTransClauses (n : Nat) : CNF (extLopVars n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (j ≠ i)).flatMap fun j =>
      ((List.finRange n).filter fun k => decide (k ≠ i) && decide (k ≠ j)).map fun k =>
        extLopTransClause n i j k

/-- All prefix-witness definition clauses of `extLopCNF n`. -/
def extLopWitnessClauses (n : Nat) : CNF (extLopVars n) :=
  (List.finRange n).flatMap fun i =>
    [extLopZeroClause n i, extLopTopClause n i, extLopSkipDown n i, extLopSkipUp n i] ++
      ((List.finRange n).flatMap fun r =>
        if r = i then [extLopImpPrev n i r]
        else [extLopSplitClause n i r, extLopImpX n i r, extLopImpPrev n i r])

/-- **`3`-CNF Tseitin-Extended Linear Ordering Principle (`extLopCNF n`):**
Conservative `3`-CNF extension of `OrderingPrincipleSeparation.gtCNF n` splitting each wide
no-maximum disjunction `⋁_{j ≠ i} x_{i, j}` via prefix witness variables `p_{i, r}`. -/
def extLopCNF (n : Nat) : CNF (extLopVars n) :=
  extLopAsymClauses n ++ extLopTransClauses n ++ extLopWitnessClauses n

private theorem extLopAsym_mem {n : Nat} {i j : Fin n} (hne : i ≠ j) :
    extLopAsymClause n i j ∈ extLopCNF n := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne.symm⟩, rfl⟩

private theorem extLopTrans_mem {n : Nat} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    extLopTransClause n i j k ∈ extLopCNF n := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij.symm⟩, ?_⟩
  refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, ?_⟩, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hik.symm, hjk.symm⟩

private theorem extLopZero_mem {n : Nat} (i : Fin n) : extLopZeroClause n i ∈ extLopCNF n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  exact List.mem_append_left _ List.mem_cons_self

private theorem extLopTop_mem {n : Nat} (i : Fin n) : extLopTopClause n i ∈ extLopCNF n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem extLopSkipDown_mem {n : Nat} (i : Fin n) : extLopSkipDown n i ∈ extLopCNF n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem extLopSplit_mem {n : Nat} {i r : Fin n} (hne : r ≠ i) :
    extLopSplitClause n i r ∈ extLopCNF n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩)
  simp only [hne, ↓reduceIte]
  exact List.mem_cons_self

private theorem extLopImpX_mem {n : Nat} {i r : Fin n} (hne : r ≠ i) :
    extLopImpX n i r ∈ extLopCNF n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩)
  simp only [hne, ↓reduceIte]
  exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem extLopImpPrev_mem {n : Nat} (i r : Fin n) :
    extLopImpPrev n i r ∈ extLopCNF n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩)
  by_cases hri : r = i
  · simp only [hri, ↓reduceIte]; exact List.mem_cons_self
  · simp only [hri, ↓reduceIte]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- `extLopCNF n` is a `3`-local CNF (`IsKLocalCNF (extLopCNF n) 3`). -/
theorem extLopCNF_isKLocal_3 (n : Nat) : IsKLocalCNF (extLopCNF n) 3 := by
  apply cnfWidth_le_of_all
  intro c hc
  apply clauseWidth_le_of_length_le
  dsimp only [extLopCNF] at hc
  rcases List.mem_append.mp hc with h1 | hwit
  · rcases List.mem_append.mp h1 with hasym | htrans
    · obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp hasym
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
      simp [extLopAsymClause]
    · obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp htrans
      obtain ⟨_, _, h3⟩ := List.mem_flatMap.mp h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3
      simp [extLopTransClause]
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hwit
    rcases List.mem_append.mp hi with hbase | hstep
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
      rcases hbase with rfl | rfl | rfl | rfl <;>
        simp [extLopZeroClause, extLopTopClause, extLopSkipDown, extLopSkipUp]
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hstep
      split_ifs at hr
      · simp only [List.mem_singleton] at hr; subst hr; simp [extLopImpPrev]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          simp [extLopSplitClause, extLopImpX, extLopImpPrev]

/-- Exact equisatisfiability of `extLopCNF n` and `OrderingPrincipleSeparation.gtCNF n`. -/
theorem extLopCNF_equisat_gtCNF (n : Nat) :
    (∃ α : Assignment (extLopVars n), (extLopCNF n).eval α = true) ↔
    (∃ β : Assignment (n * n), (gtCNF n).eval β = true) := by
  constructor
  · rintro ⟨α, hα⟩
    have hall := (CNF.eval_eq_true_iff (extLopCNF n) α).mp hα
    let β : Assignment (n * n) := fun v => α ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩
    refine ⟨β, (CNF.eval_eq_true_iff (gtCNF n) β).mpr fun c hc => ?_⟩
    dsimp only [gtCNF] at hc
    rcases List.mem_append.mp hc with h1 | hnomax
    · rcases List.mem_append.mp h1 with hasym | htrans
      · obtain ⟨i, _, h2⟩ := List.mem_flatMap.mp hasym
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2
        have hne : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hj).2).symm
        simpa only [gtAsymClause, extLopAsymClause, extLopX, β, Clause.eval, Lit.eval,
          List.any_cons, List.any_nil] using hall _ (extLopAsym_mem hne)
      · obtain ⟨i, _, h2⟩ := List.mem_flatMap.mp htrans
        obtain ⟨j, hj, h3⟩ := List.mem_flatMap.mp h2
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h3
        have hij : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hj).2).symm
        have hfk := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hk).2
        have hik : i ≠ k := (of_decide_eq_true hfk.1).symm
        have hjk : j ≠ k := (of_decide_eq_true hfk.2).symm
        simpa only [gtTransClause, extLopTransClause, extLopX, β, Clause.eval, Lit.eval,
          List.any_cons, List.any_nil] using hall _ (extLopTrans_mem hij hjk hik)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnomax
      have hwalk : ∀ (r : Nat) (hr : r ≤ n),
          α (extLopP n i ⟨r, Nat.lt_succ_of_le hr⟩) = true →
          ∃ j : Fin n, j.val < r ∧ j ≠ i ∧ α (extLopX n i j) = true := by
        intro r
        induction r with
        | zero =>
            intro _ hp
            have hz := hall _ (extLopZero_mem i)
            simp only [extLopZeroClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil,
              Bool.or_false, hp] at hz
            cases hz
        | succ r ih =>
            intro hr hp
            have hrlt : r < n := by omega
            let rf : Fin n := ⟨r, hrlt⟩
            by_cases hri : rf = i
            · have hsk := hall _ (extLopSkipDown_mem i)
              have hp_i : α (extLopP n i ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true := by
                have heq : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) =
                    ⟨r + 1, Nat.lt_succ_of_le hr⟩ := Fin.ext (congrArg (·.val + 1) hri.symm)
                rwa [heq]
              simp only [extLopSkipDown, Clause.eval, Lit.eval, List.any_cons, List.any_nil,
                Bool.or_false, hp_i] at hsk
              have hp_prev : α (extLopP n i ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hrlt)⟩) = true := by
                have hval : r = i.val := congrArg Fin.val hri
                have heq : (⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hrlt)⟩ : Fin (n + 1)) =
                    ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := Fin.ext hval
                rw [heq]
                cases h1 : α (extLopP n i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;> simp_all
              obtain ⟨j, hjlt, hjne, hjx⟩ := ih (Nat.le_of_lt hrlt) hp_prev
              exact ⟨j, Nat.lt_succ_of_lt hjlt, hjne, hjx⟩
            · have hsp := hall _ (extLopSplit_mem hri)
              simp only [extLopSplitClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil,
                Bool.or_false] at hsp
              dsimp only [rf] at hsp
              rw [hp] at hsp
              cases hx : α (extLopX n i rf) with
              | true => exact ⟨rf, Nat.lt_succ_self r, hri, hx⟩
              | false =>
                  have hx' : α (extLopX n i ⟨r, hrlt⟩) = false := hx
                  rw [hx'] at hsp
                  have hp_prev : α (extLopP n i ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hrlt)⟩) = true := by
                    cases h1 : α (extLopP n i ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hrlt)⟩) <;> simp_all
                  obtain ⟨j, hjlt, hjne, hjx⟩ := ih (Nat.le_of_lt hrlt) hp_prev
                  exact ⟨j, Nat.lt_succ_of_lt hjlt, hjne, hjx⟩
      have htop := hall _ (extLopTop_mem i)
      simp only [extLopTopClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil,
        Bool.or_false] at htop
      have hpn : α (extLopP n i ⟨n, Nat.lt_succ_self n⟩) = true := by
        cases h0 : α (extLopP n i ⟨n, Nat.lt_succ_self n⟩) <;> simp_all
      obtain ⟨j, _, hjne, hjx⟩ := hwalk n (Nat.le_refl n) hpn
      rw [Clause.eval_eq_true_iff]
      refine ⟨⟨gtVar n i j, true⟩, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjne⟩, rfl⟩
      · simpa only [Lit.eval, β, extLopX, beq_iff_eq] using hjx
  · rintro ⟨β, hβ⟩
    cases n with
    | zero => exact ⟨fun v => False.elim (Nat.not_lt_zero _ v.isLt), rfl⟩
    | succ m =>
        exfalso
        have huns := (gtCNF_unsat (m + 1) (Nat.succ_pos m)).1 β
        rw [huns] at hβ
        cases hβ

/-- Prefix-transitivity helper clause `C(a, b, r) := [¬x_{a, b}, ¬p_{b, r}, p_{a, r}]` (width `3`). -/
def extLopTransWalkClause (n : Nat) (a b : Fin n) (r : Fin (n + 1)) : Clause (extLopVars n) :=
  [⟨extLopX n a b, false⟩, ⟨extLopP n b r, false⟩, ⟨extLopP n a r, true⟩]

private def extLop_pushTransWalkStep {n : Nat} (B : WidthDAGBuilder (extLopCNF n) 4)
    (a b : Fin n) (hab : a ≠ b) (r : Fin n) (hrb : r ≠ b)
    (idxPrev : Nat)
    (hPrev : B.HasAt idxPrev (extLopTransWalkClause n a b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)) :
    { p : WidthDAGBuilder (extLopCNF n) 4 × Nat //
      p.1.HasAt p.2 (extLopTransWalkClause n a b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) ∧
      (∀ idx c, B.HasAt idx c → p.1.HasAt idx c) ∧
      p.1.steps.length ≤ B.steps.length + 8 } := by
  let r0 : Fin (n + 1) := ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
  let r1 : Fin (n + 1) := ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
  by_cases hra : r = a
  · subst hra
    let B1 := B.pushAxiom (extLopSplitClause n b r) (extLopSplit_mem hab)
      (clauseWidth_le_of_length_le (by simp [extLopSplitClause]))
    have hSp : B1.HasAt B.steps.length (extLopSplitClause n b r) := push_hasAt_new B _ _ _
    let B2 := B1.pushAxiom (extLopAsymClause n r b) (extLopAsym_mem hab)
      (clauseWidth_le_of_length_le (by simp [extLopAsymClause]))
    have hAs : B2.HasAt B1.steps.length (extLopAsymClause n r b) := push_hasAt_new B1 _ _ _
    have hSp2 : B2.HasAt B.steps.length (extLopSplitClause n b r) := push_preserves_hasAt B1 _ _ _ hSp
    let mid1 : Clause (extLopVars n) :=
      [⟨extLopX n r b, false⟩, ⟨extLopP n b r1, false⟩, ⟨extLopP n b r0, true⟩]
    let B3 := B2.pushResolve (extLopX n b r) B.steps.length B1.steps.length _ _ mid1
      hSp2 hAs
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (by intro l hl; simp only [extLopSplitClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp [mid1, r0, r1])
      (by intro l hl; simp only [extLopAsymClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [mid1])
      (clauseWidth_le_of_length_le (by simp [mid1]))
    have hM1 : B3.HasAt B2.steps.length mid1 := push_hasAt_new B2 _ _ _
    have hP3 : B3.HasAt idxPrev (extLopTransWalkClause n r b r0) :=
      push_preserves_hasAt B2 _ _ _ (push_preserves_hasAt B1 _ _ _ (push_preserves_hasAt B _ _ _ hPrev))
    let mid2 : Clause (extLopVars n) :=
      [⟨extLopX n r b, false⟩, ⟨extLopP n b r1, false⟩, ⟨extLopP n r r0, true⟩]
    let B4 := B3.pushResolve (extLopP n b r0) B2.steps.length idxPrev _ _ mid2
      hM1 hP3
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (by intro l hl; simp only [mid1, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp [mid2])
      (by intro l hl; simp only [extLopTransWalkClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp [mid2])
      (clauseWidth_le_of_length_le (by simp [mid2]))
    have hM2 : B4.HasAt B3.steps.length mid2 := push_hasAt_new B3 _ _ _
    let B5 := B4.pushAxiom (extLopImpPrev n r r) (extLopImpPrev_mem r r)
      (clauseWidth_le_of_length_le (by simp [extLopImpPrev]))
    have hIP : B5.HasAt B4.steps.length (extLopImpPrev n r r) := push_hasAt_new B4 _ _ _
    have hM2_5 : B5.HasAt B3.steps.length mid2 := push_preserves_hasAt B4 _ _ _ hM2
    let B6 := B5.pushResolve (extLopP n r r0) B3.steps.length B4.steps.length _ _
      (extLopTransWalkClause n r b r1) hM2_5 hIP
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
      (by intro l hl; simp only [mid2, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp [extLopTransWalkClause])
      (by intro l hl; simp only [extLopImpPrev, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [extLopTransWalkClause, r0, r1])
      (clauseWidth_le_of_length_le (by simp [extLopTransWalkClause]))
    have hOut : B6.HasAt B5.steps.length (extLopTransWalkClause n r b r1) := push_hasAt_new B5 _ _ _
    refine ⟨(B6, B5.steps.length), hOut, fun idx c h => ?_, ?_⟩
    · dsimp only
      exact push_preserves_hasAt B5 _ _ _ (push_preserves_hasAt B4 _ _ _
        (push_preserves_hasAt B3 _ _ _ (push_preserves_hasAt B2 _ _ _
          (push_preserves_hasAt B1 _ _ _ (push_preserves_hasAt B _ _ _ h)))))
    · dsimp only
      simp only [B6, B5, B4, B3, B2, B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.pushResolve,
        WidthDAGBuilder.push, List.length_append, List.length_singleton]
      omega
  · let B1 := B.pushAxiom (extLopTransClause n a b r) (extLopTrans_mem hab (Ne.symm hrb) (Ne.symm hra))
      (clauseWidth_le_of_length_le (by simp [extLopTransClause]))
    have hTr : B1.HasAt B.steps.length (extLopTransClause n a b r) := push_hasAt_new B _ _ _
    let B2 := B1.pushAxiom (extLopImpX n a r) (extLopImpX_mem hra)
      (clauseWidth_le_of_length_le (by simp [extLopImpX]))
    have hIX : B2.HasAt B1.steps.length (extLopImpX n a r) := push_hasAt_new B1 _ _ _
    have hTr2 : B2.HasAt B.steps.length (extLopTransClause n a b r) := push_preserves_hasAt B1 _ _ _ hTr
    let mid1 : Clause (extLopVars n) :=
      [⟨extLopX n a b, false⟩, ⟨extLopX n b r, false⟩, ⟨extLopP n a r1, true⟩]
    let B3 := B2.pushResolve (extLopX n a r) B.steps.length B1.steps.length _ _ mid1
      hTr2 hIX
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
      (by intro l hl; simp only [extLopTransClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp [mid1])
      (by intro l hl; simp only [extLopImpX, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [mid1, r1])
      (clauseWidth_le_of_length_le (by simp [mid1]))
    have hM1 : B3.HasAt B2.steps.length mid1 := push_hasAt_new B2 _ _ _
    let B4 := B3.pushAxiom (extLopSplitClause n b r) (extLopSplit_mem hrb)
      (clauseWidth_le_of_length_le (by simp [extLopSplitClause]))
    have hSp : B4.HasAt B3.steps.length (extLopSplitClause n b r) := push_hasAt_new B3 _ _ _
    have hM1_4 : B4.HasAt B2.steps.length mid1 := push_preserves_hasAt B3 _ _ _ hM1
    let mid2 : Clause (extLopVars n) :=
      [⟨extLopX n a b, false⟩, ⟨extLopP n b r1, false⟩, ⟨extLopP n b r0, true⟩, ⟨extLopP n a r1, true⟩]
    let B5 := B4.pushResolve (extLopX n b r) B3.steps.length B2.steps.length _ _ mid2
      hSp hM1_4
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (by intro l hl; simp only [extLopSplitClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp [mid2, r0, r1])
      (by intro l hl; simp only [mid1, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp [mid2])
      (clauseWidth_le_of_length_le (by simp [mid2]))
    have hM2 : B5.HasAt B4.steps.length mid2 := push_hasAt_new B4 _ _ _
    have hP5 : B5.HasAt idxPrev (extLopTransWalkClause n a b r0) :=
      push_preserves_hasAt B4 _ _ _ (push_preserves_hasAt B3 _ _ _
        (push_preserves_hasAt B2 _ _ _ (push_preserves_hasAt B1 _ _ _
          (push_preserves_hasAt B _ _ _ hPrev))))
    let mid3 : Clause (extLopVars n) :=
      [⟨extLopX n a b, false⟩, ⟨extLopP n b r1, false⟩, ⟨extLopP n a r0, true⟩, ⟨extLopP n a r1, true⟩]
    let B6 := B5.pushResolve (extLopP n b r0) B4.steps.length idxPrev _ _ mid3
      hM2 hP5
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (by intro l hl; simp only [mid2, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> simp [mid3])
      (by intro l hl; simp only [extLopTransWalkClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp [mid3])
      (clauseWidth_le_of_length_le (by simp [mid3]))
    have hM3 : B6.HasAt B5.steps.length mid3 := push_hasAt_new B5 _ _ _
    let B7 := B6.pushAxiom (extLopImpPrev n a r) (extLopImpPrev_mem a r)
      (clauseWidth_le_of_length_le (by simp [extLopImpPrev]))
    have hIP : B7.HasAt B6.steps.length (extLopImpPrev n a r) := push_hasAt_new B6 _ _ _
    have hM3_7 : B7.HasAt B5.steps.length mid3 := push_preserves_hasAt B6 _ _ _ hM3
    let B8 := B7.pushResolve (extLopP n a r0) B5.steps.length B6.steps.length _ _
      (extLopTransWalkClause n a b r1) hM3_7 hIP
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
      (by intro l hl; simp only [mid3, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> simp [extLopTransWalkClause])
      (by intro l hl; simp only [extLopImpPrev, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [extLopTransWalkClause, r0, r1])
      (clauseWidth_le_of_length_le (by simp [extLopTransWalkClause]))
    have hOut : B8.HasAt B7.steps.length (extLopTransWalkClause n a b r1) := push_hasAt_new B7 _ _ _
    refine ⟨(B8, B7.steps.length), hOut, fun idx c h => ?_, ?_⟩
    · dsimp only
      exact push_preserves_hasAt B7 _ _ _ (push_preserves_hasAt B6 _ _ _
        (push_preserves_hasAt B5 _ _ _ (push_preserves_hasAt B4 _ _ _
          (push_preserves_hasAt B3 _ _ _ (push_preserves_hasAt B2 _ _ _
            (push_preserves_hasAt B1 _ _ _ (push_preserves_hasAt B _ _ _ h)))))))
    · dsimp only
      simp only [B8, B7, B6, B5, B4, B3, B2, B1, WidthDAGBuilder.pushAxiom,
        WidthDAGBuilder.pushResolve, WidthDAGBuilder.push, List.length_append, List.length_singleton]
      omega

private def extLop_buildTransWalkUpTo {n : Nat} (B : WidthDAGBuilder (extLopCNF n) 4)
    (a b : Fin n) (hab : a ≠ b) :
    ∀ (m : Nat) (hm : m ≤ b.val),
      { p : WidthDAGBuilder (extLopCNF n) 4 × Nat //
        p.1.HasAt p.2 (extLopTransWalkClause n a b ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt hm b.isLt)⟩) ∧
        (∀ idx c, B.HasAt idx c → p.1.HasAt idx c) ∧
        p.1.steps.length ≤ B.steps.length + 8 * m + 2 }
  | 0, _ => by
      let B1 := B.pushAxiom (extLopZeroClause n b) (extLopZero_mem b)
        (clauseWidth_le_of_length_le (by simp [extLopZeroClause]))
      have hZ : B1.HasAt B.steps.length (extLopZeroClause n b) := push_hasAt_new B _ _ _
      let B2 := B1.pushWeaken B.steps.length _
        (extLopTransWalkClause n a b ⟨0, Nat.succ_pos n⟩) hZ
        (by intro l hl; simp only [extLopZeroClause, List.mem_singleton] at hl; subst hl
            exact List.mem_cons_of_mem _ List.mem_cons_self)
        (clauseWidth_le_of_length_le (by simp [extLopTransWalkClause]))
      have hOut : B2.HasAt B1.steps.length (extLopTransWalkClause n a b ⟨0, Nat.succ_pos n⟩) :=
        push_hasAt_new B1 _ _ _
      refine ⟨(B2, B1.steps.length), hOut, fun idx c h => ?_, ?_⟩
      · dsimp only
        exact push_preserves_hasAt B1 _ _ _ (push_preserves_hasAt B _ _ _ h)
      · dsimp only
        simp only [B2, B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.pushWeaken,
          WidthDAGBuilder.push, List.length_append, List.length_singleton]
        omega
  | m + 1, hm => by
      let prev := extLop_buildTransWalkUpTo B a b hab m (Nat.le_of_succ_le hm)
      have hmlt : m < n := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hm) (Nat.le_of_lt b.isLt)
      let rf : Fin n := ⟨m, hmlt⟩
      have hrb : rf ≠ b := fun heq => by
        have hv := congrArg Fin.val heq
        dsimp only [rf] at hv
        omega
      let next := extLop_pushTransWalkStep prev.1.1 a b hab rf hrb prev.1.2 prev.2.1
      refine ⟨next.1, next.2.1, fun idx c h => next.2.2.1 idx c (prev.2.2.1 idx c h), ?_⟩
      have h1 := prev.2.2.2
      have h2 := next.2.2.2
      omega

private def extLop_initTopUnits {n : Nat} :
    ∀ (cnt : Nat), cnt ≤ n →
      { p : WidthDAGBuilder (extLopCNF n) 4 × (Fin n → Nat) //
        (∀ i : Fin n, i.val < cnt →
          p.1.HasAt (p.2 i) [⟨extLopP n i ⟨n, Nat.lt_succ_self n⟩, true⟩]) ∧
        p.1.steps.length ≤ cnt }
  | 0, _ => ⟨(WidthDAGBuilder.empty (extLopCNF n) 4, fun _ => 0),
      fun _ hi => False.elim (Nat.not_lt_zero _ hi), Nat.le_refl 0⟩
  | cnt + 1, hcnt => by
      let prev := extLop_initTopUnits cnt (Nat.le_of_succ_le hcnt)
      let i₀ : Fin n := ⟨cnt, hcnt⟩
      let B1 := prev.1.1.pushAxiom (extLopTopClause n i₀) (extLopTop_mem i₀)
        (clauseWidth_le_of_length_le (by simp [extLopTopClause]))
      let tbl1 : Fin n → Nat := fun i => if i = i₀ then prev.1.1.steps.length else prev.1.2 i
      refine ⟨(B1, tbl1), fun i hi => ?_, ?_⟩
      · dsimp only [tbl1]
        by_cases heq : i = i₀
        · subst heq
          simp only [↓reduceIte]
          exact push_hasAt_new prev.1.1 _ _ _
        · simp only [heq, ↓reduceIte]
          have hne : i.val ≠ cnt := fun h => heq (Fin.ext h)
          exact push_preserves_hasAt prev.1.1 _ _ _ (prev.2.1 i (by omega))
      · dsimp only
        have hlen := prev.2.2
        simp only [B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.push, List.length_append, List.length_singleton]
        omega

private def extLop_elimLayerLoop {n : Nat} (r : Nat) (hr : r < n)
    (B : WidthDAGBuilder (extLopCNF n) 4)
    (tblPrev : Fin n → Nat)
    (htblPrev : ∀ i : Fin n, i.val < r + 1 →
      B.HasAt (tblPrev i) [⟨extLopP n i ⟨r + 1, Nat.succ_lt_succ hr⟩, true⟩])
    (idxM : Nat)
    (hM : B.HasAt idxM [⟨extLopP n ⟨r, hr⟩ ⟨r, Nat.lt_succ_of_lt hr⟩, true⟩]) :
    ∀ (cnt : Nat), cnt ≤ r →
      { p : WidthDAGBuilder (extLopCNF n) 4 × (Fin n → Nat) //
        (∀ i : Fin n, i.val < cnt →
          p.1.HasAt (p.2 i) [⟨extLopP n i ⟨r, Nat.lt_succ_of_lt hr⟩, true⟩]) ∧
        (∀ idx c, B.HasAt idx c → p.1.HasAt idx c) ∧
        p.1.steps.length ≤ B.steps.length + cnt * (8 * n + 6) }
  | 0, _ => ⟨(B, fun _ => 0), fun _ hi => False.elim (Nat.not_lt_zero _ hi),
      fun _ _ h => h, by dsimp only; omega⟩
  | cnt + 1, hcnt => by
      let prev := extLop_elimLayerLoop r hr B tblPrev htblPrev idxM hM cnt (Nat.le_of_succ_le hcnt)
      let i₀ : Fin n := ⟨cnt, Nat.lt_trans hcnt hr⟩
      let m : Fin n := ⟨r, hr⟩
      have him : i₀ ≠ m := fun heq => by
        have hv := congrArg Fin.val heq
        dsimp only [i₀, m] at hv
        omega
      let tw := extLop_buildTransWalkUpTo prev.1.1 i₀ m him r (Nat.le_refl r)
      have hM_tw : tw.1.1.HasAt idxM [⟨extLopP n m ⟨r, Nat.lt_succ_of_lt hr⟩, true⟩] :=
        tw.2.2.1 idxM _ (prev.2.2.1 idxM _ hM)
      have hI_tw : tw.1.1.HasAt (tblPrev i₀) [⟨extLopP n i₀ ⟨r + 1, Nat.succ_lt_succ hr⟩, true⟩] :=
        tw.2.2.1 (tblPrev i₀) _ (prev.2.2.1 (tblPrev i₀) _ (htblPrev i₀ (by dsimp only [i₀]; omega)))
      let cl1 : Clause (extLopVars n) :=
        [⟨extLopX n i₀ m, false⟩, ⟨extLopP n i₀ ⟨r, Nat.lt_succ_of_lt hr⟩, true⟩]
      let B1 := tw.1.1.pushResolve (extLopP n m ⟨r, Nat.lt_succ_of_lt hr⟩) idxM tw.1.2 _ _ cl1
        hM_tw tw.2.1
        List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (by intro l hl; simp only [List.mem_singleton] at hl; exact Or.inl hl)
        (by intro l hl; simp only [extLopTransWalkClause, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> simp [cl1])
        (clauseWidth_le_of_length_le (by simp [cl1]))
      have hCl1 : B1.HasAt tw.1.1.steps.length cl1 := push_hasAt_new tw.1.1 _ _ _
      have hI1 : B1.HasAt (tblPrev i₀) [⟨extLopP n i₀ ⟨r + 1, Nat.succ_lt_succ hr⟩, true⟩] :=
        push_preserves_hasAt tw.1.1 _ _ _ hI_tw
      let B2 := B1.pushAxiom (extLopSplitClause n i₀ m) (extLopSplit_mem him.symm)
        (clauseWidth_le_of_length_le (by simp [extLopSplitClause]))
      have hSp : B2.HasAt B1.steps.length (extLopSplitClause n i₀ m) := push_hasAt_new B1 _ _ _
      have hCl1_2 : B2.HasAt tw.1.1.steps.length cl1 := push_preserves_hasAt B1 _ _ _ hCl1
      have hI2 : B2.HasAt (tblPrev i₀) [⟨extLopP n i₀ ⟨r + 1, Nat.succ_lt_succ hr⟩, true⟩] :=
        push_preserves_hasAt B1 _ _ _ hI1
      let cl2 : Clause (extLopVars n) :=
        [⟨extLopP n i₀ ⟨r, Nat.lt_succ_of_lt hr⟩, true⟩, ⟨extLopX n i₀ m, true⟩]
      let B3 := B2.pushResolve (extLopP n i₀ ⟨r + 1, Nat.succ_lt_succ hr⟩)
        (tblPrev i₀) B1.steps.length _ _ cl2
        hI2 hSp
        List.mem_cons_self
        List.mem_cons_self
        (by intro l hl; simp only [List.mem_singleton] at hl; exact Or.inl hl)
        (by intro l hl; simp only [extLopSplitClause, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> simp [cl2, m])
        (clauseWidth_le_of_length_le (by simp [cl2]))
      have hCl2 : B3.HasAt B2.steps.length cl2 := push_hasAt_new B2 _ _ _
      have hCl1_3 : B3.HasAt tw.1.1.steps.length cl1 := push_preserves_hasAt B2 _ _ _ hCl1_2
      let unitC : Clause (extLopVars n) := [⟨extLopP n i₀ ⟨r, Nat.lt_succ_of_lt hr⟩, true⟩]
      let B4 := B3.pushResolve (extLopX n i₀ m) B2.steps.length tw.1.1.steps.length _ _ unitC
        hCl2 hCl1_3
        (List.mem_cons_of_mem _ List.mem_cons_self)
        List.mem_cons_self
        (by intro l hl; simp only [cl2, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [unitC])
        (by intro l hl; simp only [cl1, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [unitC])
        (clauseWidth_le_of_length_le (by simp [unitC]))
      have hpres_all : ∀ idx c, prev.1.1.HasAt idx c → B4.HasAt idx c := fun idx c h =>
        push_preserves_hasAt B3 _ _ _ (push_preserves_hasAt B2 _ _ _
          (push_preserves_hasAt B1 _ _ _ (push_preserves_hasAt tw.1.1 _ _ _ (tw.2.2.1 idx c h))))
      let tblNew : Fin n → Nat := fun i => if i = i₀ then B3.steps.length else prev.1.2 i
      refine ⟨(B4, tblNew), fun i hi => ?_, fun idx c h => hpres_all idx c (prev.2.2.1 idx c h), ?_⟩
      · dsimp only [tblNew]
        by_cases heq : i = i₀
        · subst heq
          simp only [↓reduceIte]
          exact push_hasAt_new B3 _ _ _
        · simp only [heq, ↓reduceIte]
          have hne : i.val ≠ cnt := fun h => heq (Fin.ext h)
          exact hpres_all _ _ (prev.2.1 i (by omega))
      · dsimp only
        have h1 := prev.2.2.2
        have h2 := tw.2.2.2
        have hstep4 : B4.steps.length = tw.1.1.steps.length + 4 := by
          simp only [B4, B3, B2, B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.pushResolve,
            WidthDAGBuilder.push, List.length_append, List.length_singleton]
        have hmul : (cnt + 1) * (8 * n + 6) = cnt * (8 * n + 6) + (8 * n + 6) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

private def extLop_elimLayersDown {n : Nat} (hn : 1 ≤ n) :
    ∀ (stepsDown : Nat), stepsDown ≤ n - 1 →
      let r := n - stepsDown
      { p : WidthDAGBuilder (extLopCNF n) 4 × (Fin n → Nat) //
        (∀ i : Fin n, i.val < r →
          p.1.HasAt (p.2 i) [⟨extLopP n i ⟨r, by omega⟩, true⟩]) ∧
        p.1.steps.length ≤ n + stepsDown * (2 + n * (8 * n + 6)) }
  | 0, _ => by
      let init := extLop_initTopUnits n (Nat.le_refl n)
      refine ⟨init.1, fun i hi => init.2.1 i (by omega), ?_⟩
      have h := init.2.2
      omega
  | s + 1, hs => by
      let prev := extLop_elimLayersDown hn s (Nat.le_of_succ_le hs)
      let r := n - (s + 1)
      have hr : r < n := by dsimp only [r]; omega
      have hprev_r : n - s = r + 1 := by dsimp only [r]; omega
      let m : Fin n := ⟨r, hr⟩
      have hM_prev : prev.1.1.HasAt (prev.1.2 m) [⟨extLopP n m ⟨r + 1, Nat.succ_lt_succ hr⟩, true⟩] := by
        have h := prev.2.1 m (by dsimp only [m]; omega)
        have hfin : (⟨n - s, by omega⟩ : Fin (n + 1)) = ⟨r + 1, Nat.succ_lt_succ hr⟩ := Fin.ext hprev_r
        exact hfin ▸ h
      let B1 := prev.1.1.pushAxiom (extLopSkipDown n m) (extLopSkipDown_mem m)
        (clauseWidth_le_of_length_le (by simp [extLopSkipDown]))
      have hSk : B1.HasAt prev.1.1.steps.length (extLopSkipDown n m) := push_hasAt_new prev.1.1 _ _ _
      have hM1 : B1.HasAt (prev.1.2 m) [⟨extLopP n m ⟨r + 1, Nat.succ_lt_succ hr⟩, true⟩] :=
        push_preserves_hasAt prev.1.1 _ _ _ hM_prev
      let B2 := B1.pushResolve (extLopP n m ⟨r + 1, Nat.succ_lt_succ hr⟩)
        (prev.1.2 m) prev.1.1.steps.length _ _ [⟨extLopP n m ⟨r, Nat.lt_succ_of_lt hr⟩, true⟩]
        hM1 hSk
        List.mem_cons_self
        List.mem_cons_self
        (by intro l hl; simp only [List.mem_singleton] at hl; exact Or.inl hl)
        (by intro l hl; simp only [extLopSkipDown, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [m])
        (clauseWidth_le_of_length_le (by simp))
      have hM2 : B2.HasAt B1.steps.length [⟨extLopP n m ⟨r, Nat.lt_succ_of_lt hr⟩, true⟩] :=
        push_hasAt_new B1 _ _ _
      have htblB2 : ∀ i : Fin n, i.val < r + 1 →
          B2.HasAt (prev.1.2 i) [⟨extLopP n i ⟨r + 1, Nat.succ_lt_succ hr⟩, true⟩] := by
        intro i hi
        have h := prev.2.1 i (by omega)
        have hfin : (⟨n - s, by omega⟩ : Fin (n + 1)) = ⟨r + 1, Nat.succ_lt_succ hr⟩ := Fin.ext hprev_r
        exact push_preserves_hasAt B1 _ _ _ (push_preserves_hasAt prev.1.1 _ _ _ (hfin ▸ h))
      let layer := extLop_elimLayerLoop r hr B2 prev.1.2 htblB2 B1.steps.length hM2 r (Nat.le_refl r)
      refine ⟨layer.1, layer.2.1, ?_⟩
      have h1 := prev.2.2
      have h2 := layer.2.2.2
      have hB2 : B2.steps.length = prev.1.1.steps.length + 2 := by
        simp only [B2, B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.pushResolve,
          WidthDAGBuilder.push, List.length_append, List.length_singleton]
      have hrn : r * (8 * n + 6) ≤ n * (8 * n + 6) := Nat.mul_le_mul_right _ (Nat.le_of_lt hr)
      have hmul : (s + 1) * (2 + n * (8 * n + 6)) = s * (2 + n * (8 * n + 6)) + (2 + n * (8 * n + 6)) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Width-`4`, `O(n^3)` `DAGRes` Refutation of Extended `LOP_n` (`extLop_width4_dagRes_refutation`):**
For every `n ≥ 1`, constructs an explicit `DAGResProof (extLopCNF n)` with uniform clause width
`≤ 4` and total proof size `≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4`. -/
theorem extLop_width4_dagRes_refutation (n : Nat) (hn : 1 ≤ n) :
    ∃ π : DAGResProof (extLopCNF n),
      π.width ≤ 4 ∧ π.size ≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4 := by
  let finLayer := extLop_elimLayersDown hn (n - 1) (Nat.le_refl _)
  let i0 : Fin n := ⟨0, hn⟩
  have h1_eq : n - (n - 1) = 1 := by omega
  have hP1 : finLayer.1.1.HasAt (finLayer.1.2 i0) [⟨extLopP n i0 ⟨1, Nat.succ_lt_succ hn⟩, true⟩] := by
    have h := finLayer.2.1 i0 (by dsimp only [i0]; omega)
    have hfin : (⟨n - (n - 1), by omega⟩ : Fin (n + 1)) = ⟨1, Nat.succ_lt_succ hn⟩ := Fin.ext h1_eq
    exact hfin ▸ h
  let B1 := finLayer.1.1.pushAxiom (extLopSkipDown n i0) (extLopSkipDown_mem i0)
    (clauseWidth_le_of_length_le (by simp [extLopSkipDown]))
  have hSk : B1.HasAt finLayer.1.1.steps.length (extLopSkipDown n i0) := push_hasAt_new finLayer.1.1 _ _ _
  have hP1_1 : B1.HasAt (finLayer.1.2 i0) [⟨extLopP n i0 ⟨1, Nat.succ_lt_succ hn⟩, true⟩] :=
    push_preserves_hasAt finLayer.1.1 _ _ _ hP1
  let B2 := B1.pushResolve (extLopP n i0 ⟨1, Nat.succ_lt_succ hn⟩)
    (finLayer.1.2 i0) finLayer.1.1.steps.length _ _ [⟨extLopP n i0 ⟨0, Nat.succ_pos n⟩, true⟩]
    hP1_1 hSk
    List.mem_cons_self
    List.mem_cons_self
    (by intro l hl; simp only [List.mem_singleton] at hl; exact Or.inl hl)
    (by intro l hl; simp only [extLopSkipDown, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp [i0])
    (clauseWidth_le_of_length_le (by simp))
  have hP0 : B2.HasAt B1.steps.length [⟨extLopP n i0 ⟨0, Nat.succ_pos n⟩, true⟩] :=
    push_hasAt_new B1 _ _ _
  let B3 := B2.pushAxiom (extLopZeroClause n i0) (extLopZero_mem i0)
    (clauseWidth_le_of_length_le (by simp [extLopZeroClause]))
  have hZ : B3.HasAt B2.steps.length (extLopZeroClause n i0) := push_hasAt_new B2 _ _ _
  have hP0_3 : B3.HasAt B1.steps.length [⟨extLopP n i0 ⟨0, Nat.succ_pos n⟩, true⟩] :=
    push_preserves_hasAt B2 _ _ _ hP0
  let B4 := B3.pushResolve (extLopP n i0 ⟨0, Nat.succ_pos n⟩) B1.steps.length B2.steps.length _ _ []
    hP0_3 hZ
    List.mem_cons_self
    List.mem_cons_self
    (by intro l hl; simp only [List.mem_singleton] at hl; exact Or.inl hl)
    (by intro l hl; simp only [extLopZeroClause, List.mem_singleton] at hl; exact Or.inl hl)
    (clauseWidth_le_of_length_le (by simp))
  have hNil : B4.HasAt B3.steps.length [] := push_hasAt_new B3 _ _ _
  let ⟨π, hw, hsz, _⟩ := B4.finish B3.steps.length hNil
  refine ⟨π, hw, ?_⟩
  have hB4 : B4.steps.length = finLayer.1.1.steps.length + 4 := by
    simp only [B4, B3, B2, B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.pushResolve,
      WidthDAGBuilder.push, List.length_append, List.length_singleton]
  have hfin := finLayer.2.2
  have hmul_le : (n - 1) * (2 + n * (8 * n + 6)) ≤ n * (2 + n * (8 * n + 6)) :=
    Nat.mul_le_mul_right _ (Nat.sub_le n 1)
  have hexpand : n * (2 + n * (8 * n + 6)) = 8 * n ^ 3 + 6 * n ^ 2 + 2 * n := by
    ring
  omega

/-- **Galesi–Thapen `4`-Pebble Prover Strategy for Extended `LOP_n` (`gt_lop_const_pebble_strategy`):**
For every `n ≥ 1`, Prover wins the `4`-pebble Galesi–Thapen game on `extLopCNF n` in polynomial
`≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4` query depth, compiling directly to a width-`≤ 4`,
size-`≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4` `DAGResProof (extLopCNF n)` (Galesi–Thapen 2005, §4). -/
theorem gt_lop_const_pebble_strategy (n : Nat) (hn : 1 ≤ n) :
    IsKLocalCNF (extLopCNF n) 3 ∧
    (extLopCNF n).Unsatisfiable ∧
    GTPebbleGame (extLopCNF n) 4 ∧
    (∃ P : GTProverStrategy (extLopCNF n) 4 (emptyAssign (extLopVars n)),
      P.queryDepth ≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4) ∧
    (∃ π : DAGResProof (extLopCNF n),
      π.width ≤ 4 ∧ π.size ≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4) := by
  obtain ⟨π, hw, hsz⟩ := extLop_width4_dagRes_refutation n hn
  let nr : NarrowRes (extLopCNF n) 4 := ⟨π, Nat.le_trans (narrowWidth_le_width π) hw⟩
  let ⟨P, hdepth⟩ := narrowRes_to_boundedDepthStrategy nr
  exact ⟨extLopCNF_isKLocal_3 n, dagRes_sound π, ⟨P⟩, ⟨P, Nat.le_trans hdepth hsz⟩, ⟨π, hw, hsz⟩⟩

/-- Polynomial `O(n^3)` `DAGRes` refutation of the original (unextended) Linear Ordering Principle
`OrderingPrincipleSeparation.gtCNF n`, compiled from `gtCNF_regularRes_poly_refutation`. -/
theorem gtCNF_dagRes_poly_refutation (n : Nat) (hn : 1 ≤ n) :
    (gtCNF n).Unsatisfiable ∧
    ∃ π : DAGResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n := by
  obtain ⟨π_reg, hsz⟩ := gtCNF_regularRes_poly_refutation n hn
  exact ⟨(gtCNF_unsat n hn).1, regularRes_to_dagRes π_reg, hsz⟩

/-! ## Section 3: Tree and DAG Pebbling Formulas (`pebCNF G`) & Black Pebbling Compiler -/

/-- Clause emitted for vertex `v` in the `3`-CNF pebbling contradiction `pebCNF G`:
source `[x_v]` when `G.parents v = none`, or propagation `[¬x_u, ¬x_w, x_v]` when
`G.parents v = some (u, w)`. -/
def pebVertexClause (G : PebDAG) (v : Fin G.numVerts) : Clause G.numVerts :=
  match G.parents v with
  | none => [⟨v, true⟩]
  | some (u, w) => [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩]

/-- Standard `3`-CNF pebbling contradiction `pebCNF G` for any fan-in-2 `G : PebDAG`:
all vertex clauses `pebVertexClause G v` plus sink negation `[¬x_{sink}]`. -/
def pebCNF (G : PebDAG) : CNF G.numVerts :=
  (List.finRange G.numVerts).map (pebVertexClause G) ++ [[⟨G.sink, false⟩]]

private theorem pebVertexClause_mem (G : PebDAG) (v : Fin G.numVerts) :
    pebVertexClause G v ∈ pebCNF G :=
  List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

private theorem pebSinkClause_mem (G : PebDAG) :
    ([⟨G.sink, false⟩] : Clause G.numVerts) ∈ pebCNF G :=
  List.mem_append_right _ List.mem_cons_self

/-- Every pebbling contradiction `pebCNF G` is `3`-local (`IsKLocalCNF (pebCNF G) 3`). -/
theorem pebCNF_isKLocal_3 (G : PebDAG) : IsKLocalCNF (pebCNF G) 3 := by
  apply cnfWidth_le_of_all
  intro c hc
  apply clauseWidth_le_of_length_le
  dsimp only [pebCNF] at hc
  rcases List.mem_append.mp hc with hv | hs
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
    dsimp only [pebVertexClause]
    cases G.parents v <;> simp
  · obtain rfl := List.mem_singleton.mp hs
    simp

private def pebBuildUnits (G : PebDAG) :
    ∀ (cnt : Nat) (_hcnt : cnt ≤ G.numVerts),
      { p : WidthDAGBuilder (pebCNF G) 3 × (Fin G.numVerts → Nat) //
        (∀ v : Fin G.numVerts, v.val < cnt → p.1.HasAt (p.2 v) [⟨v, true⟩]) ∧
        p.1.steps.all (isNarrowStep 2) = true ∧
        p.1.steps.length ≤ 3 * cnt }
  | 0, _ => ⟨(WidthDAGBuilder.empty (pebCNF G) 3, fun _ => 0),
      fun _ hv => False.elim (Nat.not_lt_zero _ hv), rfl, Nat.le_refl 0⟩
  | cnt + 1, hcnt => by
      let prev := pebBuildUnits G cnt (Nat.le_of_succ_le hcnt)
      let v : Fin G.numVerts := ⟨cnt, hcnt⟩
      cases hpar : G.parents v with
      | none =>
          have hvc : pebVertexClause G v = [⟨v, true⟩] := by
            dsimp only [pebVertexClause]; rw [hpar]
          let B1 := prev.1.1.pushAxiom [⟨v, true⟩] (hvc ▸ pebVertexClause_mem G v)
            (clauseWidth_le_of_length_le (by simp))
          let tbl1 : Fin G.numVerts → Nat := fun x => if x = v then prev.1.1.steps.length else prev.1.2 x
          refine ⟨(B1, tbl1), fun x hx => ?_, ?_, ?_⟩
          · dsimp only [tbl1]
            by_cases heq : x = v
            · subst heq; simp only [↓reduceIte]; exact push_hasAt_new prev.1.1 _ _ _
            · simp only [heq, ↓reduceIte]
              have hne : x.val ≠ cnt := fun h => heq (Fin.ext h)
              exact push_preserves_hasAt prev.1.1 _ _ _ (prev.2.1 x (by omega))
          · dsimp only [B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.push]
            rw [List.all_append, Bool.and_eq_true]
            exact ⟨prev.2.2.1, rfl⟩
          · have hlen := prev.2.2.2
            simp only [B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.push, List.length_append, List.length_singleton]
            omega
      | some uw =>
          rcases uw with ⟨u, w⟩
          obtain ⟨hu_lt, hw_lt⟩ := G.acyclic v u w hpar
          have hvc : pebVertexClause G v = [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩] := by
            dsimp only [pebVertexClause]; rw [hpar]
          have hU : prev.1.1.HasAt (prev.1.2 u) [⟨u, true⟩] := prev.2.1 u hu_lt
          have hW : prev.1.1.HasAt (prev.1.2 w) [⟨w, true⟩] := prev.2.1 w hw_lt
          let B1 := prev.1.1.pushAxiom [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩]
            (hvc ▸ pebVertexClause_mem G v) (clauseWidth_le_of_length_le (by simp))
          have hAx : B1.HasAt prev.1.1.steps.length [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩] :=
            push_hasAt_new prev.1.1 _ _ _
          have hU1 : B1.HasAt (prev.1.2 u) [⟨u, true⟩] := push_preserves_hasAt prev.1.1 _ _ _ hU
          have hW1 : B1.HasAt (prev.1.2 w) [⟨w, true⟩] := push_preserves_hasAt prev.1.1 _ _ _ hW
          let mid : Clause G.numVerts := [⟨w, false⟩, ⟨v, true⟩]
          let B2 := B1.pushResolve u (prev.1.2 u) prev.1.1.steps.length _ _ mid
            hU1 hAx
            List.mem_cons_self
            List.mem_cons_self
            (by intro l hl; simp only [List.mem_singleton] at hl; exact Or.inl hl)
            (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> simp [mid])
            (clauseWidth_le_of_length_le (by simp [mid]))
          have hMid : B2.HasAt B1.steps.length mid := push_hasAt_new B1 _ _ _
          have hW2 : B2.HasAt (prev.1.2 w) [⟨w, true⟩] := push_preserves_hasAt B1 _ _ _ hW1
          let B3 := B2.pushResolve w (prev.1.2 w) B1.steps.length _ _ [⟨v, true⟩]
            hW2 hMid
            List.mem_cons_self
            List.mem_cons_self
            (by intro l hl; simp only [List.mem_singleton] at hl; exact Or.inl hl)
            (by intro l hl; simp only [mid, List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl <;> simp)
            (clauseWidth_le_of_length_le (by simp))
          let tbl3 : Fin G.numVerts → Nat := fun x => if x = v then B2.steps.length else prev.1.2 x
          refine ⟨(B3, tbl3), fun x hx => ?_, ?_, ?_⟩
          · dsimp only [tbl3]
            by_cases heq : x = v
            · subst heq; simp only [↓reduceIte]; exact push_hasAt_new B2 _ _ _
            · simp only [heq, ↓reduceIte]
              have hne : x.val ≠ cnt := fun h => heq (Fin.ext h)
              exact push_preserves_hasAt B2 _ _ _
                (push_preserves_hasAt B1 _ _ _ (push_preserves_hasAt prev.1.1 _ _ _
                  (prev.2.1 x (by omega))))
          · dsimp only [B3, B2, B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.pushResolve,
              WidthDAGBuilder.push]
            rw [List.all_append, List.all_append, List.all_append, Bool.and_eq_true,
              Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨⟨prev.2.2.1, rfl⟩, ?_⟩, ?_⟩
            · simp only [List.all_cons, List.all_nil, Bool.and_true, isNarrowStep, decide_eq_true_eq]
              exact clauseWidth_le_of_length_le (by simp [mid])
            · simp only [List.all_cons, List.all_nil, Bool.and_true, isNarrowStep, decide_eq_true_eq]
              exact clauseWidth_le_of_length_le (by simp)
          · have hlen := prev.2.2.2
            simp only [B3, B2, B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.pushResolve,
              WidthDAGBuilder.push, List.length_append, List.length_singleton]
            omega

/-- **`2`-Pebble Prover Strategy & Linear `DAGRes` Refutation for Every `PebDAG`
(`pebCNF_two_pebble_and_linear_dagRes`):**
For every fan-in-2 `G : PebDAG` (including complete binary trees `treePebDAG h` and pyramids
`pyrPebDAG h`), `pebCNF G` is a `3`-local unsatisfiable CNF admitting an explicit `DAGResProof` of
width `≤ 3`, narrow width `≤ 2`, and linear size `≤ 3 * G.numVerts + 2`, compiling directly to a
`2`-pebble Prover winning strategy with query depth `≤ 3 * G.numVerts + 2`. -/
theorem pebCNF_two_pebble_and_linear_dagRes (G : PebDAG) :
    IsKLocalCNF (pebCNF G) 3 ∧
    (pebCNF G).Unsatisfiable ∧
    GTPebbleGame (pebCNF G) 2 ∧
    (∃ P : GTProverStrategy (pebCNF G) 2 (emptyAssign G.numVerts),
      P.queryDepth ≤ 3 * G.numVerts + 2) ∧
    (∃ π : DAGResProof (pebCNF G),
      narrowWidth π ≤ 2 ∧ π.width ≤ 3 ∧ π.size ≤ 3 * G.numVerts + 2) := by
  let units := pebBuildUnits G G.numVerts (Nat.le_refl _)
  have hS : units.1.1.HasAt (units.1.2 G.sink) [⟨G.sink, true⟩] := units.2.1 G.sink G.sink.isLt
  let B1 := units.1.1.pushAxiom [⟨G.sink, false⟩] (pebSinkClause_mem G)
    (clauseWidth_le_of_length_le (by simp))
  have hAx : B1.HasAt units.1.1.steps.length [⟨G.sink, false⟩] := push_hasAt_new units.1.1 _ _ _
  have hS1 : B1.HasAt (units.1.2 G.sink) [⟨G.sink, true⟩] := push_preserves_hasAt units.1.1 _ _ _ hS
  let B2 := B1.pushResolve G.sink (units.1.2 G.sink) units.1.1.steps.length _ _ []
    hS1 hAx
    List.mem_cons_self
    List.mem_cons_self
    (by intro l hl; simp only [List.mem_singleton] at hl; exact Or.inl hl)
    (by intro l hl; simp only [List.mem_singleton] at hl; exact Or.inl hl)
    (clauseWidth_le_of_length_le (by simp))
  have hNil : B2.HasAt B1.steps.length [] := push_hasAt_new B1 _ _ _
  let ⟨π, hw, hsz, hsub⟩ := B2.finish B1.steps.length hNil
  have hB2_narrow : B2.steps.all (isNarrowStep 2) = true := by
    dsimp only [B2, B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.pushResolve, WidthDAGBuilder.push]
    rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨units.2.2.1, rfl⟩, rfl⟩
  have hnw : narrowWidth π ≤ 2 := by
    rw [narrowWidth_le_iff_all_isNarrowStep, List.all_eq_true]
    intro s hs
    exact List.all_eq_true.mp hB2_narrow s (hsub s hs)
  have hB2_len : B2.steps.length ≤ 3 * G.numVerts + 2 := by
    have h1 := units.2.2.2
    simp only [B2, B1, WidthDAGBuilder.pushAxiom, WidthDAGBuilder.pushResolve,
      WidthDAGBuilder.push, List.length_append, List.length_singleton]
    omega
  have hsz' : π.size ≤ 3 * G.numVerts + 2 := Nat.le_trans hsz hB2_len
  let ⟨P, hd⟩ := narrowRes_to_boundedDepthStrategy ⟨π, hnw⟩
  exact ⟨pebCNF_isKLocal_3 G, dagRes_sound π, ⟨P⟩, ⟨P, Nat.le_trans hd hsz'⟩, ⟨π, hnw, hw, hsz'⟩⟩

/-- Instantiation on complete binary trees `treePebDAG h hh` and pyramids `pyrPebDAG h hh`. -/
theorem pebCNF_tree_and_pyramid_upper_bounds (h : Nat) (hh : 1 ≤ h) :
    (GTPebbleGame (pebCNF (treePebDAG h hh)) 2 ∧
      ∃ π : DAGResProof (pebCNF (treePebDAG h hh)),
        narrowWidth π ≤ 2 ∧ π.width ≤ 3 ∧ π.size ≤ 3 * (treePebDAG h hh).numVerts + 2) ∧
    (GTPebbleGame (pebCNF (pyrPebDAG h hh)) 2 ∧
      ∃ π : DAGResProof (pebCNF (pyrPebDAG h hh)),
        narrowWidth π ≤ 2 ∧ π.width ≤ 3 ∧ π.size ≤ 3 * (pyrPebDAG h hh).numVerts + 2) := by
  obtain ⟨_, _, hT_g, _, hT_p⟩ := pebCNF_two_pebble_and_linear_dagRes (treePebDAG h hh)
  obtain ⟨_, _, hP_g, _, hP_p⟩ := pebCNF_two_pebble_and_linear_dagRes (pyrPebDAG h hh)
  exact ⟨⟨hT_g, hT_p⟩, ⟨hP_g, hP_p⟩⟩

/-- Single transition step in a black pebbling of `G : PebDAG` within pebble budget `s`:
either delete pebbles (`del`) or place a pebble on `v` (`place`) whose parents already
lie in `S` while `S` has at most `s` pebbles. -/
inductive BlackPebStep (G : PebDAG) (s : Nat) (S S' : List (Fin G.numVerts)) : Type where
  -- Pebble removal step: `S' ⊆ S`.
  | del (hsub : ∀ x ∈ S', x ∈ S) : BlackPebStep G s S S'
  -- Pebble placement step: place pebble on `v` when `S.length ≤ s` and parents of `v` are in `S`.
  | place (v : Fin G.numVerts) (hlen : S.length ≤ s) (hsub : ∀ x ∈ S', x = v ∨ x ∈ S)
      (hpars : ∀ u w, G.parents v = some (u, w) → u ∈ S ∧ w ∈ S) : BlackPebStep G s S S'

/-- A black pebbling trace `BlackPebTrace G s` starting from `[]` and reaching a configuration
containing `G.sink`, with every placement executed from a configuration of size `≤ s`. -/
structure BlackPebTrace (G : PebDAG) (s : Nat) where
  -- Sequence of pebble sets (vertex lists).
  configs : List (List (Fin G.numVerts))
  -- Non-emptiness of `configs`.
  nonempty : configs ≠ []
  -- Starts with the empty configuration `[]`.
  init_nil : configs.head nonempty = []
  -- Ends with a configuration containing `G.sink`.
  sink_final : G.sink ∈ configs.getLast nonempty
  -- Every consecutive transition is a valid `BlackPebStep G s`.
  steps_valid : ∀ (i : Nat) (hi : i + 1 < configs.length),
    BlackPebStep G s (configs[i]'(Nat.lt_of_succ_lt hi)) (configs[i + 1]'hi)

private def allTrueAssign {n : Nat} (S : List (Fin n)) : PartialAssign n :=
  fun v => if memBool v S then some true else none

private theorem memBool_true_of_mem_local {α : Type} [DecidableEq α] {x : α} :
    ∀ {S : List α}, x ∈ S → memBool x S = true
  | [], hx => nomatch hx
  | y :: ys, hx => by
      dsimp only [memBool, List.any_cons]
      rcases List.mem_cons.mp hx with rfl | hys
      · simp
      · have ih := memBool_true_of_mem_local hys
        dsimp only [memBool] at ih
        rw [ih, Bool.or_true]

private theorem mem_of_memBool_true_local {α : Type} [DecidableEq α] {x : α} :
    ∀ {S : List α}, memBool x S = true → x ∈ S
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [memBool, List.any_cons] at h
      rcases (Bool.or_eq_true _ _).mp h with hxy | hys
      · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_of_memBool_true_local hys)

private theorem allTrueAssign_of_mem {n : Nat} {S : List (Fin n)} {v : Fin n} (hv : v ∈ S) :
    allTrueAssign S v = some true := by
  dsimp only [allTrueAssign]
  rw [memBool_true_of_mem_local hv]
  rfl

private theorem allTrueAssign_card_le {n : Nat} (S : List (Fin n)) :
    assignCard (allTrueAssign S) ≤ S.length := by
  have hsub : ∀ v ∈ assignDom (allTrueAssign S), v ∈ S := by
    intro v hv
    rw [mem_assignDom_iff] at hv
    dsimp only [allTrueAssign] at hv
    cases hm : memBool v S with
    | false => rw [hm] at hv; cases hv
    | true => exact mem_of_memBool_true_local hm
  exact nodup_length_le_of_subset _ S (assignDom_nodup _) hsub

private theorem subAssign_allTrueAssign_of_subset {n : Nat} {S₁ S₂ : List (Fin n)}
    (hsub : ∀ x ∈ S₁, x ∈ S₂) : SubAssign (allTrueAssign S₁) (allTrueAssign S₂) := by
  intro v b hv
  dsimp only [allTrueAssign] at hv
  cases hm : memBool v S₁ with
  | false => rw [hm] at hv; cases hv
  | true =>
      rw [hm] at hv
      have hb : b = true := (Option.some.inj hv).symm
      subst hb
      exact allTrueAssign_of_mem (hsub v (mem_of_memBool_true_local hm))

private def blackPebConfigsToStrategy {G : PebDAG} {s : Nat} :
    ∀ (cfgs : List (List (Fin G.numVerts))) (hne : cfgs ≠ []),
      G.sink ∈ cfgs.getLast hne →
      (∀ (i : Nat) (hi : i + 1 < cfgs.length),
        BlackPebStep G s (cfgs[i]'(Nat.lt_of_succ_lt hi)) (cfgs[i + 1]'hi)) →
      { P : GTProverStrategy (pebCNF G) s (allTrueAssign (cfgs.head hne)) //
        P.queryDepth ≤ cfgs.length }
  | [], hne, _, _ => False.elim (hne rfl)
  | [S], _, hsink, _ => by
      have hf : Clause.falsifiedBy (allTrueAssign S) ([⟨G.sink, false⟩] : Clause G.numVerts) = true := by
        rw [Clause.falsifiedBy_iff]
        intro lt hlt
        obtain rfl := List.mem_singleton.mp hlt
        exact allTrueAssign_of_mem hsink
      exact ⟨.axiomWin [⟨G.sink, false⟩] (pebSinkClause_mem G) hf, Nat.zero_le 1⟩
  | S :: S' :: rest, _, hsink, hsteps => by
      have hstep0 : BlackPebStep G s S S' := hsteps 0 (by simp)
      let tailCfgs := S' :: rest
      have hne' : tailCfgs ≠ [] := List.cons_ne_nil _ _
      have hsink' : G.sink ∈ tailCfgs.getLast hne' := hsink
      have hsteps' : ∀ (i : Nat) (hi : i + 1 < tailCfgs.length),
          BlackPebStep G s (tailCfgs[i]'(Nat.lt_of_succ_lt hi)) (tailCfgs[i + 1]'hi) :=
        fun i hi => hsteps (i + 1) (Nat.succ_lt_succ hi)
      let ⟨Pnext, hdnext⟩ := blackPebConfigsToStrategy tailCfgs hne' hsink' hsteps'
      cases hstep0 with
      | del hdel =>
          exact ⟨.forget (allTrueAssign S') (subAssign_allTrueAssign_of_subset hdel) Pnext,
            Nat.le_trans hdnext (Nat.le_succ _)⟩
      | place v hlenS hsubS' hpars =>
          have hcard : assignCard (allTrueAssign S) ≤ s :=
            Nat.le_trans (allTrueAssign_card_le S) hlenS
          have hsubT : SubAssign (allTrueAssign S') (assignSet (allTrueAssign S) v true) := by
            intro x b hx
            dsimp only [allTrueAssign] at hx
            cases hm : memBool x S' with
            | false => rw [hm] at hx; cases hx
            | true =>
                rw [hm] at hx
                have hb : b = true := (Option.some.inj hx).symm
                subst hb
                rcases hsubS' x (mem_of_memBool_true_local hm) with rfl | hxS
                · exact assignSet_self _ _ true
                · by_cases hxv : x = v
                  · subst hxv; exact assignSet_self _ _ true
                  · rw [assignSet_ne _ hxv]; exact allTrueAssign_of_mem hxS
          let honF : GTProverStrategy (pebCNF G) s (assignSet (allTrueAssign S) v false) :=
            match hpv : G.parents v with
            | none =>
                have hvc : pebVertexClause G v = [⟨v, true⟩] := by
                  dsimp only [pebVertexClause]; rw [hpv]
                .axiomWin [⟨v, true⟩] (hvc ▸ pebVertexClause_mem G v) (by
                  rw [Clause.falsifiedBy_iff]
                  intro lt hlt
                  obtain rfl := List.mem_singleton.mp hlt
                  exact assignSet_self _ v false)
            | some (u, w) =>
                have hpars' := hpars u w hpv
                have hacyc := G.acyclic v u w hpv
                have huv : u ≠ v := fun h => Nat.ne_of_lt hacyc.1 (congrArg Fin.val h)
                have hwv : w ≠ v := fun h => Nat.ne_of_lt hacyc.2 (congrArg Fin.val h)
                have hvc : pebVertexClause G v = [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩] := by
                  dsimp only [pebVertexClause]; rw [hpv]
                .axiomWin [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩] (hvc ▸ pebVertexClause_mem G v) (by
                  rw [Clause.falsifiedBy_iff]
                  intro lt hlt
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                  rcases hlt with rfl | rfl | rfl
                  · rw [assignSet_ne _ huv]; exact allTrueAssign_of_mem hpars'.1
                  · rw [assignSet_ne _ hwv]; exact allTrueAssign_of_mem hpars'.2
                  · exact assignSet_self _ v false)
          refine ⟨.query v hcard honF (.forget (allTrueAssign S') hsubT Pnext), ?_⟩
          have hdepthF : honF.queryDepth = 0 := by
            dsimp only [honF]
            split <;> rfl
          change max honF.queryDepth Pnext.queryDepth + 1 ≤ (S :: S' :: rest).length
          rw [hdepthF]
          simp only [Nat.zero_max, List.length_cons]
          exact Nat.succ_le_succ hdnext

/-- **Direct Black-Pebbling to Galesi–Thapen Prover Compiler (`blackPebTrace_to_gtProverStrategy`):**
Any black pebbling trace `BlackPebTrace G s` compiles directly into a `GTProverStrategy (pebCNF G) s`
from `emptyAssign G.numVerts` with query depth `≤ tr.configs.length`, and hence into a
`NarrowRes (pebCNF G) s` refutation! -/
theorem blackPebTrace_to_gtProverStrategy {G : PebDAG} {s : Nat} (tr : BlackPebTrace G s) :
    GTPebbleGame (pebCNF G) s ∧
    HasNarrowRes (pebCNF G) s ∧
    ∃ P : GTProverStrategy (pebCNF G) s (emptyAssign G.numVerts),
      P.queryDepth ≤ tr.configs.length := by
  let ⟨P0, hd0⟩ := blackPebConfigsToStrategy tr.configs tr.nonempty tr.sink_final tr.steps_valid
  have hsub : SubAssign (allTrueAssign (tr.configs.head tr.nonempty)) (emptyAssign G.numVerts) := by
    rw [tr.init_nil]
    intro v b hv
    cases hv
  let P : GTProverStrategy (pebCNF G) s (emptyAssign G.numVerts) := .forget _ hsub P0
  refine ⟨⟨P⟩, (gt_pebble_game_iff_narrow_res (pebCNF G) s).1.mp ⟨P⟩, ⟨P, hd0⟩⟩

end PNP.GalesiThapenGameUpperBoundsAndSearch
