/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import PNP.BKPSDPLLOrderedAverageCase
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Operational Satisfiable-Instance `DPLL`, First-Wrong-Branch Principle, `DrunkenDPLL`, and `MyopicDPLL`

Formalizes SAT-finding (not refutation-only!) `DPLL` execution semantics together with both
adaptive solver families studied by Alekhnovich, Hirsch, and Itsykson (*ICALP* 2004 /
*J. Automated Reasoning* 35(1–3):51–72, 2006, `doi:10.1007/s10817-005-9006-x`):

1. **Satisfiable-Instance `DPLL` Execution Trees (`DPLLSatTree`, `Section 1`):**
   - Unlike refutation trees (`DPLLTree`, `BKPSDLLTree`), a SAT-finding `DPLL` solver halts
     immediately upon reaching a satisfying witness (`sat`) or satisfying partial assignment
     (`allClausesSatBy`), backtracks out of falsified clauses (`falsified`) and failed `firstBit`
     branches (`branchBoth`), and avoids exploring the second child (`branchFirst`) whenever the
     first child already succeeds.
   - Formalizes partial-assignment CNF restriction (`restrictCNF`, `restrictVarMap`), proving
     exact satisfaction equivalence (`restrictCNF_eval_iff`), `DPLL` projection
     (`dpllTreeToRestrictedRefutation`), and extraction of `TreeResProof` / `DAGResProof`
     refutations from any failed `DPLLSatTree` (`failed_dpllSatTree_gives_res_proofs`).
   - Proves the **First-Wrong-Branch Principle (`dpll_wrong_branch_treeRes_cost`)**: if an
     execution trace `t` enters any failed subtree `sub` at partial assignment `ρSub` (for example,
     the first wrong branch `x_i ← ¬α*(x_i)` before reaching a unique solution `α*`), then `t`
     requires at least `sub.steps` steps, and `restrictCNF ρSub cnf` admits a `TreeResProof` of
     leaf count `≤ t.steps` and a `DAGResProof` of size `≤ 2 * t.steps`.

2. **Operational `DrunkenDPLL`, `MyopicDPLL K`, and `UnrestrictedDPLL` Solvers (`Section 2`):**
   - **`DrunkenDPLL` (`drunkenRun`):** an arbitrary adaptive heuristic inspecting the full formula
     `cnf`, branch history `hist`, and current partial assignment `ρ` to select `unitProp`,
     `pureLit`, or `branch v`, paired with a random coin oracle `ω : Assignment n` selecting the
     first branch polarity `ω v` on every unforced branch.
   - **`MyopicDPLL K` (`MyopicView`, `MyopicQueryTree`, `myopicRun`):** an adaptive `K`-myopic
     solver seeing the unsigned variable-incidence skeleton `cnfSkel`, `ρ`, branch history,
     already-unit / falsified / pure items under `ρ`, and path-accumulated queried clauses, plus
     adaptively querying up to `K` exact clauses of `cnf` per step before choosing its action.
   - **`UnrestrictedDPLL` (`unrestrictedRun`):** full-formula heuristic choosing both variable and
     preferred polarity (used to contrast non-myopic satisfiable solving against `DrunkenDPLL` and
     `MyopicDPLL K`).
   - All three runners terminate unconditionally via well-founded recursion on `unassignedCount ρ`
     and are fail-closed valid (`drunkenRun_valid`, `myopicRun_valid`, `unrestrictedRun_valid`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AHIMyopicDrunkenDPLLCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BKPSDPLLOrderedAverageCase

/-! ## Section 1: Partial Assignments, `CNF` Restriction, `DPLLSatTree`, & First-Wrong-Branch -/

/-- Total assignment `a : Assignment n` extends partial assignment `ρ : PartialAssign n`. -/
def assignAgrees {n : Nat} (a : Assignment n) (ρ : PartialAssign n) : Prop :=
  ∀ v : Fin n, ∀ b : Bool, ρ v = some b → a v = b

/-- Decidable Boolean check for `assignAgrees a ρ`. -/
def assignAgreesBool {n : Nat} (a : Assignment n) (ρ : PartialAssign n) : Bool :=
  (List.finRange n).all fun v =>
    match ρ v with
    | none => true
    | some b => a v == b

/-- Characterization of `assignAgreesBool a ρ = true` as `assignAgrees a ρ`. -/
theorem assignAgreesBool_iff {n : Nat} (a : Assignment n) (ρ : PartialAssign n) :
    assignAgreesBool a ρ = true ↔ assignAgrees a ρ := by
  dsimp only [assignAgreesBool, assignAgrees]
  rw [List.all_eq_true]
  constructor
  · intro h v b hρ
    have hv := h v (List.mem_finRange v)
    rw [hρ] at hv
    exact beq_iff_eq.mp hv
  · intro h v _
    cases hρ : ρ v with
    | none => rfl
    | some b => exact beq_iff_eq.mpr (h v b hρ)

/-- Every assignment agrees with `emptyAssign n`. -/
theorem assignAgrees_emptyAssign {n : Nat} (a : Assignment n) :
    assignAgrees a (emptyAssign n) :=
  fun _ _ h => by cases h

/-- Extending `ρ` on `v` to `b` agrees with `a` iff `a` agrees with `ρ` and `a v = b`. -/
theorem assignAgrees_assignSet_iff {n : Nat} {a : Assignment n} {ρ : PartialAssign n}
    {v : Fin n} {b : Bool} (hnone : ρ v = none) :
    assignAgrees a (assignSet ρ v b) ↔ assignAgrees a ρ ∧ a v = b := by
  constructor
  · intro h
    refine ⟨fun u bu hu => ?_, h v b (assignSet_self ρ v b)⟩
    have hne : u ≠ v := fun heq => by rw [heq, hnone] at hu; cases hu
    exact h u bu (by rwa [assignSet_ne ρ hne b])
  · rintro ⟨hρ, hav⟩ u bu hu
    by_cases huv : u = v
    · subst huv
      rw [assignSet_self] at hu
      have hb : b = bu := Option.some.inj hu
      rw [hav, hb]
    · rw [assignSet_ne ρ huv b] at hu
      exact hρ u bu hu

/-- Default total completion of `ρ` (assigning `false` to unassigned coordinates). -/
def extendDefault {n : Nat} (ρ : PartialAssign n) : Assignment n :=
  fun v => (ρ v).getD false

/-- `extendDefault ρ` always extends `ρ`. -/
theorem extendDefault_agrees {n : Nat} (ρ : PartialAssign n) :
    assignAgrees (extendDefault ρ) ρ := by
  intro v b hρ
  simp [extendDefault, hρ]

/-- Check whether partial assignment `ρ` satisfies every clause of `cnf`. -/
def allClausesSatBy {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : Bool :=
  cnf.all (clauseSatisfiedBy ρ)

/-- If `allClausesSatBy cnf ρ = true`, then every total extension `a` of `ρ` satisfies `cnf`. -/
theorem allClausesSatBy_sound {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    (hsat : allClausesSatBy cnf ρ = true) {a : Assignment n} (hag : assignAgrees a ρ) :
    cnf.eval a = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  have hcs : clauseSatisfiedBy ρ c = true :=
    (List.all_eq_true.mp hsat) c hc
  obtain ⟨l, hl, hρl⟩ := (clauseSatisfiedBy_iff ρ c).mp hcs
  refine (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, ?_⟩
  dsimp only [Lit.eval]
  rw [hag l.var l.sign hρl]
  exact beq_self_eq_true l.sign

/-- Number of variables unassigned under `ρ : PartialAssign n`. -/
def unassignedCount {n : Nat} (ρ : PartialAssign n) : Nat :=
  ((List.finRange n).filter (fun v => (ρ v).isNone)).length

private theorem filter_length_lt_of_flip {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (p q : α → Bool) (v : α) (hv : v ∈ l)
    (hpv : p v = true) (hqv : q v = false)
    (hmono : ∀ u ∈ l, u ≠ v → q u = true → p u = true) :
    (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => cases hv
  | cons x xs ih =>
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hl
      rw [List.filter_cons, List.filter_cons]
      rcases List.mem_cons.mp hv with rfl | hx_mem
      · rw [hpv, hqv]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        have hle : (xs.filter q).length ≤ (xs.filter p).length := by
          have hsub : ∀ u ∈ xs.filter q, u ∈ xs.filter p := fun u hu => by
            obtain ⟨hu_xs, hqu⟩ := List.mem_filter.mp hu
            have hne : u ≠ v := fun heq => hx_nin (heq ▸ hu_xs)
            exact List.mem_filter.mpr ⟨hu_xs, hmono u (List.mem_cons_of_mem v hu_xs) hne hqu⟩
          exact PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (hxs_nd.filter q) hsub
        omega
      · have ih' := ih hxs_nd hx_mem (fun u hu hne hqu =>
            hmono u (List.mem_cons_of_mem x hu) hne hqu)
        have hne_xv : x ≠ v := fun heq => hx_nin (heq ▸ hx_mem)
        cases hqx : q x with
        | false =>
            cases hpx : p x <;> simp <;> omega
        | true =>
            have hpx : p x = true := hmono x List.mem_cons_self hne_xv hqx
            simp only [hqx, hpx, ↓reduceIte, List.length_cons]
            omega

/-- Assigning an unassigned variable `v` strictly decreases `unassignedCount ρ`. -/
theorem unassignedCount_assignSet_lt {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    (b : Bool) (hnone : ρ v = none) :
    unassignedCount (assignSet ρ v b) < unassignedCount ρ := by
  dsimp only [unassignedCount]
  refine filter_length_lt_of_flip (List.finRange n) (List.nodup_finRange n)
    (fun u => (ρ u).isNone) (fun u => (assignSet ρ v b u).isNone) v (List.mem_finRange v)
    (by simp [hnone]) (by simp [assignSet_self]) ?_
  intro u _ hne hqu
  rwa [assignSet_ne ρ hne b] at hqu

/-- If not all clauses are satisfied and no clause is falsified under `ρ`, then at least one
variable remains unassigned under `ρ`. -/
theorem exists_unassigned_of_unfinished {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    (hnotsat : allClausesSatBy cnf ρ = false)
    (hnofals : cnf.any (fun c => c.falsifiedBy ρ) = false) :
    ∃ v : Fin n, ρ v = none := by
  by_contra hno
  have hall_some : ∀ v : Fin n, ∃ b : Bool, ρ v = some b := by
    intro v
    cases hv : ρ v with
    | none => exact False.elim (hno ⟨v, hv⟩)
    | some b => exact ⟨b, rfl⟩
  have hext : allClausesSatBy cnf ρ = true := by
    dsimp only [allClausesSatBy]
    rw [List.all_eq_true]
    intro c hc
    by_contra hnsat
    have hfals : c.falsifiedBy ρ = true := by
      refine (Clause.falsifiedBy_iff ρ c).mpr fun l hl => ?_
      obtain ⟨b, hb⟩ := hall_some l.var
      have hne : b ≠ l.sign := by
        intro heq
        subst heq
        have hsat : clauseSatisfiedBy ρ c = true :=
          (clauseSatisfiedBy_iff ρ c).mpr ⟨l, hl, hb⟩
        exact hnsat hsat
      rw [hb]
      cases hs : l.sign <;> cases b <;> simp_all
    have hany : cnf.any (fun d => d.falsifiedBy ρ) = true :=
      List.any_eq_true.mpr ⟨c, hc, hfals⟩
    rw [hany] at hnofals
    cases hnofals
  rw [hext] at hnotsat
  cases hnotsat

/-- Variable map encoding `ρ : PartialAssign n` into `Fin n → Sum Bool (Fin n)` for
`projectDAGResProof`. -/
def restrictVarMap {n : Nat} (ρ : PartialAssign n) : Fin n → Sum Bool (Fin n) :=
  fun v => match ρ v with
    | some b => Sum.inl b
    | none => Sum.inr v

/-- Restrict a single clause `c` under partial assignment `ρ`. -/
def restrictClause {n : Nat} (ρ : PartialAssign n) (c : Clause n) : Clause n :=
  projClause (restrictVarMap ρ) c

/-- Restrict a `CNF n` under partial assignment `ρ`, dropping clauses already satisfied by `ρ`
and removing literals falsified by `ρ`. -/
def restrictCNF {n : Nat} (ρ : PartialAssign n) (cnf : CNF n) : CNF n :=
  (cnf.filter (fun c => !clauseFixedTrue (restrictVarMap ρ) c)).map (restrictClause ρ)

/-- Every non-satisfied clause of `cnf` projects into `restrictCNF ρ cnf`. -/
theorem restrictCNF_axiom_ok {n : Nat} (ρ : PartialAssign n) (cnf : CNF n) :
    ∀ c ∈ cnf, clauseFixedTrue (restrictVarMap ρ) c = false →
      projClause (restrictVarMap ρ) c ∈ restrictCNF ρ cnf := by
  intro c hc hnf
  exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hnf]⟩, rfl⟩

private theorem clauseFixedTrue_restrictVarMap_iff {n : Nat} (ρ : PartialAssign n) (c : Clause n) :
    clauseFixedTrue (restrictVarMap ρ) c = true ↔ ∃ l ∈ c, ρ l.var = some l.sign := by
  simp only [clauseFixedTrue, List.any_eq_true, litFixedTrue, restrictVarMap]
  constructor
  · rintro ⟨l, hl, hfix⟩
    cases hρ : ρ l.var with
    | none => rw [hρ] at hfix; cases hfix
    | some b =>
        rw [hρ] at hfix
        have hbeq : b = l.sign := beq_iff_eq.mp hfix
        subst hbeq
        exact ⟨l, hl, hρ⟩
  · rintro ⟨l, hl, hρ⟩
    exact ⟨l, hl, by rw [hρ]; exact beq_self_eq_true l.sign⟩

private theorem restrictClause_eval_of_agrees {n : Nat} {ρ : PartialAssign n} {a : Assignment n}
    (hag : assignAgrees a ρ) {c : Clause n}
    (hnf : clauseFixedTrue (restrictVarMap ρ) c = false) :
    (restrictClause ρ c).eval a = c.eval a := by
  have hnot_fix : ∀ l ∈ c, ρ l.var ≠ some l.sign := by
    intro l hl hρ
    have hft : clauseFixedTrue (restrictVarMap ρ) c = true :=
      (clauseFixedTrue_restrictVarMap_iff ρ c).mpr ⟨l, hl, hρ⟩
    rw [hft] at hnf
    cases hnf
  cases hca : c.eval a with
  | true =>
      obtain ⟨l, hl, hla⟩ := (Clause.eval_eq_true_iff c a).mp hca
      have hnone : ρ l.var = none := by
        cases hρ : ρ l.var with
        | none => rfl
        | some b =>
            exfalso
            have hab := hag l.var b hρ
            have hsign : b = l.sign := by
              dsimp only [Lit.eval] at hla
              rw [hab] at hla
              exact beq_iff_eq.mp hla
            exact hnot_fix l hl (hsign ▸ hρ)
      have hmem : l ∈ restrictClause ρ c := by
        dsimp only [restrictClause, projClause]
        refine List.mem_filterMap.mpr ⟨l, hl, ?_⟩
        simp [restrictVarMap, hnone]
      exact (Clause.eval_eq_true_iff _ a).mpr ⟨l, hmem, hla⟩
  | false =>
      cases hrc : (restrictClause ρ c).eval a with
      | false => rfl
      | true =>
          obtain ⟨l', hl', hl'a⟩ := (Clause.eval_eq_true_iff _ a).mp hrc
          obtain ⟨l, hl, hmap⟩ := List.mem_filterMap.mp hl'
          dsimp only [restrictVarMap] at hmap
          cases hρ : ρ l.var with
          | none =>
              rw [hρ] at hmap
              have hl_eq : l' = ⟨l.var, l.sign⟩ := (Option.some.inj hmap).symm
              have hla : l.eval a = true := by simpa [hl_eq, Lit.eval] using hl'a
              have hct : c.eval a = true := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hla⟩
              rw [hct] at hca
              cases hca
          | some b =>
              rw [hρ] at hmap
              cases hmap

/-- On any total extension `a` of `ρ`, `restrictCNF ρ cnf` evaluates identically to `cnf`. -/
theorem restrictCNF_eval_iff {n : Nat} {ρ : PartialAssign n} {cnf : CNF n} {a : Assignment n}
    (hag : assignAgrees a ρ) :
    (restrictCNF ρ cnf).eval a = cnf.eval a := by
  cases hce : cnf.eval a with
  | true =>
      rw [CNF.eval_eq_true_iff] at hce ⊢
      intro c' hc'
      dsimp only [restrictCNF] at hc'
      obtain ⟨c, hc, hnf⟩ := List.mem_map.mp hc'
      obtain ⟨hc_in, hnot⟩ := List.mem_filter.mp hc
      have hnf' : clauseFixedTrue (restrictVarMap ρ) c = false := by
        simpa using hnot
      rw [← hnf, restrictClause_eval_of_agrees hag hnf']
      exact hce c hc_in
  | false =>
      by_contra hne
      have hr : (restrictCNF ρ cnf).eval a = true := Bool.eq_true_of_not_eq_false hne
      rw [CNF.eval_eq_true_iff] at hr
      have hce' : cnf.eval a = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        cases hft : clauseFixedTrue (restrictVarMap ρ) c with
        | true =>
            obtain ⟨l, hl, hρl⟩ := (clauseFixedTrue_restrictVarMap_iff ρ c).mp hft
            refine (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, ?_⟩
            dsimp only [Lit.eval]
            rw [hag l.var l.sign hρl]
            exact beq_self_eq_true l.sign
        | false =>
            have hc' : restrictClause ρ c ∈ restrictCNF ρ cnf :=
              restrictCNF_axiom_ok ρ cnf c hc hft
            have hre := hr (restrictClause ρ c) hc'
            rwa [restrictClause_eval_of_agrees hag hft] at hre
      rw [hce'] at hce
      cases hce

/-- `restrictCNF ρ cnf` is unsatisfiable iff no total extension `a` of `ρ` satisfies `cnf`. -/
theorem restrictCNF_unsat_iff {n : Nat} (ρ : PartialAssign n) (cnf : CNF n) :
    (restrictCNF ρ cnf).Unsatisfiable ↔ ∀ a : Assignment n, assignAgrees a ρ → cnf.eval a = false := by
  constructor
  · intro hu a hag
    rw [← restrictCNF_eval_iff hag]
    exact hu a
  · intro hno a
    let a' : Assignment n := fun v => match ρ v with | some b => b | none => a v
    have hag' : assignAgrees a' ρ := fun v b hv => by simp [a', hv]
    have ha'_false : (restrictCNF ρ cnf).eval a' = false := by
      rw [restrictCNF_eval_iff hag']
      exact hno a' hag'
    have hvars : ∀ c' ∈ restrictCNF ρ cnf, ∀ l ∈ c', a' l.var = a l.var := by
      intro c' hc' l hl
      dsimp only [restrictCNF] at hc'
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨lt, _, hmap⟩ := List.mem_filterMap.mp hl
      dsimp only [restrictVarMap] at hmap
      cases hρ : ρ lt.var with
      | some b => rw [hρ] at hmap; cases hmap
      | none =>
          rw [hρ] at hmap
          have hl_eq : l = ⟨lt.var, lt.sign⟩ := (Option.some.inj hmap).symm
          have hlv : l.var = lt.var := congrArg Lit.var hl_eq
          simp [a', hlv, hρ]
    have heq_eval : (restrictCNF ρ cnf).eval a = (restrictCNF ρ cnf).eval a' := by
      have hgen : ∀ cs : CNF n, (∀ c' ∈ cs, ∀ l ∈ c', a' l.var = a l.var) →
          cs.eval a = cs.eval a' := by
        intro cs hcs
        induction cs with
        | nil => rfl
        | cons c' rest ihc =>
            have hc'_var : c'.eval a = c'.eval a' := by
              have hcl : ∀ (cl : Clause n), (∀ l ∈ cl, a' l.var = a l.var) →
                  cl.eval a = cl.eval a' := by
                intro cl hcl
                induction cl with
                | nil => rfl
                | cons lt lts ihl =>
                    simp only [Clause.eval_cons]
                    have hlt : lt.eval a = lt.eval a' := by
                      dsimp only [Lit.eval]
                      rw [hcl lt List.mem_cons_self]
                    rw [hlt, ihl fun x hx => hcl x (List.mem_cons_of_mem lt hx)]
              exact hcl c' (hcs c' List.mem_cons_self)
            simp only [CNF.eval, List.all_cons] at ihc ⊢
            rw [hc'_var, ihc fun d hd => hcs d (List.mem_cons_of_mem c' hd)]
      exact hgen (restrictCNF ρ cnf) hvars
    rw [heq_eval, ha'_false]

/-- Satisfiable-instance `DPLL` execution trace over `n` Boolean variables. -/
inductive DPLLSatTree (n : Nat) where
  -- Terminal satisfying assignment witness.
  | sat (witness : Assignment n)
  -- Contradiction leaf (`c ∈ cnf` falsified by current partial assignment).
  | falsified (c : Clause n)
  -- Forced unit-propagation step (`l.var := l.sign`).
  | unitProp (c : Clause n) (l : Lit n) (sub : DPLLSatTree n)
  -- Forced pure-literal step (`l.var := l.sign`).
  | pureLit (l : Lit n) (sub : DPLLSatTree n)
  -- Branching node whose first polarity `firstBit` already succeeded (`second` unexplored).
  | branchFirst (v : Fin n) (firstBit : Bool) (onFirst : DPLLSatTree n)
  -- Branching node whose first polarity failed (`unsat`) and backtracked to `!firstBit`.
  | branchBoth (v : Fin n) (firstBit : Bool) (onFirst onSecond : DPLLSatTree n)

/-- Return status of a `DPLLSatTree`: `true` for SAT, `false` for UNSAT. -/
def DPLLSatTree.result {n : Nat} : DPLLSatTree n → Bool
  | .sat _ => true
  | .falsified _ => false
  | .unitProp _ _ sub => sub.result
  | .pureLit _ sub => sub.result
  | .branchFirst _ _ onFirst => onFirst.result
  | .branchBoth _ _ _ onSecond => onSecond.result

/-- Operational step count of a `DPLLSatTree` (number of visited nodes). -/
def DPLLSatTree.steps {n : Nat} : DPLLSatTree n → Nat
  | .sat _ => 1
  | .falsified _ => 1
  | .unitProp _ _ sub => 1 + sub.steps
  | .pureLit _ sub => 1 + sub.steps
  | .branchFirst _ _ onFirst => 1 + onFirst.steps
  | .branchBoth _ _ onFirst onSecond => 1 + onFirst.steps + onSecond.steps

/-- Every `DPLLSatTree` takes at least `1` step. -/
theorem DPLLSatTree.one_le_steps {n : Nat} (t : DPLLSatTree n) : 1 ≤ t.steps := by
  cases t <;> simp [DPLLSatTree.steps]; omega

/-- Operational validity checker for `DPLLSatTree` on `cnf` under partial assignment `ρ`. -/
def DPLLSatTree.isValid {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : DPLLSatTree n → Bool
  | .sat α => cnf.eval α && assignAgreesBool α ρ
  | .falsified c => decide (c ∈ cnf) && Clause.falsifiedBy ρ c
  | .unitProp c l sub =>
      decide (c ∈ cnf) && clauseIsUnitAt ρ c l && sub.isValid cnf (assignSet ρ l.var l.sign)
  | .pureLit l sub =>
      litIsPureIn cnf ρ l && sub.isValid cnf (assignSet ρ l.var l.sign)
  | .branchFirst v b onFirst =>
      (ρ v).isNone && onFirst.result && onFirst.isValid cnf (assignSet ρ v b)
  | .branchBoth v b onFirst onSecond =>
      (ρ v).isNone && (!onFirst.result) &&
        onFirst.isValid cnf (assignSet ρ v b) && onSecond.isValid cnf (assignSet ρ v (!b))

/-- SAT soundness: if `t.isValid cnf ρ = true` and `t.result = true`, then `cnf` has a
satisfying assignment extending `ρ`. -/
theorem dpllSatTree_sat_sound {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {t : DPLLSatTree n} (hv : t.isValid cnf ρ = true) (hres : t.result = true) :
    ∃ a : Assignment n, cnf.eval a = true ∧ assignAgrees a ρ := by
  induction t generalizing ρ with
  | sat α =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true, assignAgreesBool_iff] at hv
      exact ⟨α, hv⟩
  | falsified _ =>
      cases hres
  | unitProp c l sub ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨⟨_, hunit⟩, hsub⟩ := hv
      obtain ⟨a, ha, hag⟩ := ih hsub hres
      have hnone : ρ l.var = none := by
        simp only [clauseIsUnitAt, Bool.and_eq_true, Option.isNone_iff_eq_none] at hunit
        exact hunit.1.2
      exact ⟨a, ha, ((assignAgrees_assignSet_iff hnone).mp hag).1⟩
  | pureLit l sub ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hpure, hsub⟩ := hv
      obtain ⟨a, ha, hag⟩ := ih hsub hres
      have hnone : ρ l.var = none := by
        simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
        exact hpure.1
      exact ⟨a, ha, ((assignAgrees_assignSet_iff hnone).mp hag).1⟩
  | branchFirst v b onFirst ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, _⟩, hsub⟩ := hv
      obtain ⟨a, ha, hag⟩ := ih hsub hres
      exact ⟨a, ha, ((assignAgrees_assignSet_iff hnone).mp hag).1⟩
  | branchBoth v b onFirst onSecond _ ihR =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨⟨hnone, _⟩, _⟩, hsubR⟩ := hv
      obtain ⟨a, ha, hag⟩ := ihR hsubR hres
      exact ⟨a, ha, ((assignAgrees_assignSet_iff hnone).mp hag).1⟩

/-- Compile a failed `DPLLSatTree` (`result = false`) into a valid `BKPSDLLTree`. -/
def DPLLSatTree.toBKPSDLL {n : Nat} : DPLLSatTree n → BKPSDLLTree n
  | .sat _ => .falsified []
  | .falsified c => .falsified c
  | .unitProp c l sub => .unitProp c l sub.toBKPSDLL
  | .pureLit l sub => .pureLit l sub.toBKPSDLL
  | .branchFirst _ _ onFirst => onFirst.toBKPSDLL
  | .branchBoth v b onFirst onSecond =>
      if b then .branch v onSecond.toBKPSDLL onFirst.toBKPSDLL
      else .branch v onFirst.toBKPSDLL onSecond.toBKPSDLL

/-- `toBKPSDLL` preserves validity under `ρ` whenever `t.result = false`, with `size ≤ t.steps`. -/
theorem dpllSatTree_toBKPSDLL_spec {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {t : DPLLSatTree n} (hv : t.isValid cnf ρ = true) (hres : t.result = false) :
    t.toBKPSDLL.isValid cnf ρ = true ∧ t.toBKPSDLL.size ≤ t.steps := by
  induction t generalizing ρ with
  | sat _ =>
      cases hres
  | falsified c =>
      exact ⟨hv, Nat.le_refl 1⟩
  | unitProp c l sub ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨⟨hcm, hunit⟩, hsub⟩ := hv
      obtain ⟨hv', hs'⟩ := ih hsub hres
      refine ⟨?_, ?_⟩
      · simp only [DPLLSatTree.toBKPSDLL, BKPSDLLTree.isValid, Bool.and_eq_true]
        exact ⟨⟨hcm, hunit⟩, hv'⟩
      · simp only [DPLLSatTree.toBKPSDLL, BKPSDLLTree.size, DPLLSatTree.steps]
        omega
  | pureLit l sub ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hpure, hsub⟩ := hv
      obtain ⟨hv', hs'⟩ := ih hsub hres
      refine ⟨?_, ?_⟩
      · simp only [DPLLSatTree.toBKPSDLL, BKPSDLLTree.isValid, Bool.and_eq_true]
        exact ⟨hpure, hv'⟩
      · simp only [DPLLSatTree.toBKPSDLL, BKPSDLLTree.size, DPLLSatTree.steps]
        omega
  | branchFirst v b onFirst _ =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      dsimp only [DPLLSatTree.result] at hres
      rw [hv.1.2] at hres
      cases hres
  | branchBoth v b onFirst onSecond ihL ihR =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
      obtain ⟨⟨⟨hnone, hf1⟩, hv1⟩, hv2⟩ := hv
      obtain ⟨hvb1, hsb1⟩ := ihL hv1 hf1
      obtain ⟨hvb2, hsb2⟩ := ihR hv2 hres
      dsimp only [DPLLSatTree.toBKPSDLL]
      cases b with
      | false =>
          refine ⟨?_, ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, BKPSDLLTree.isValid, Bool.and_eq_true]
            exact ⟨⟨hnone, hvb1⟩, hvb2⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, BKPSDLLTree.size, DPLLSatTree.steps]
            omega
      | true =>
          refine ⟨?_, ?_⟩
          · simp only [↓reduceIte, BKPSDLLTree.isValid, Bool.and_eq_true]
            exact ⟨⟨hnone, hvb2⟩, hvb1⟩
          · simp only [↓reduceIte, BKPSDLLTree.size, DPLLSatTree.steps]
            omega

/-- Restrict a `DPLLTree n` valid for `cnf` under `ρ` into a `DPLLTree n` valid for
`restrictCNF ρ cnf` under `emptyAssign n`. -/
def dpllTreeToRestricted {n : Nat} (ρ : PartialAssign n) : DPLLTree n → DPLLTree n
  | .falsified c => .falsified (restrictClause ρ c)
  | .branch v l r => .branch v (dpllTreeToRestricted ρ l) (dpllTreeToRestricted ρ r)

/-- `dpllTreeToRestricted` preserves `leaves` and `size` identically. -/
theorem dpllTreeToRestricted_size_leaves {n : Nat} (ρ : PartialAssign n) (d : DPLLTree n) :
    (dpllTreeToRestricted ρ d).leaves = d.leaves ∧
    (dpllTreeToRestricted ρ d).size = d.size := by
  induction d with
  | falsified _ => simp [dpllTreeToRestricted, DPLLTree.leaves, DPLLTree.size]
  | branch v l r ihL ihR =>
      simp only [dpllTreeToRestricted, DPLLTree.leaves, DPLLTree.size, ihL.1, ihR.1, ihL.2, ihR.2,
        and_self]

private theorem dpllTreeToRestricted_valid_aux {n : Nat} (cnf : CNF n) (ρ₁ : PartialAssign n) :
    ∀ (d : DPLLTree n) (ρ₂ : PartialAssign n),
      (∀ v, (ρ₁ v).isSome → (ρ₂ v).isNone) →
      d.isValid cnf (fun v => match ρ₁ v with | some b => some b | none => ρ₂ v) = true →
      (dpllTreeToRestricted ρ₁ d).isValid (restrictCNF ρ₁ cnf) ρ₂ = true := by
  intro d
  induction d with
  | falsified c =>
      intro ρ₂ _ hv
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hcmem, hcf⟩ := hv
      let ρ := fun v => match ρ₁ v with | some b => some b | none => ρ₂ v
      have hfc : c.falsifiedBy ρ = true := hcf
      have hft1 : clauseFixedTrue (restrictVarMap ρ₁) c = false := by
        cases hc : clauseFixedTrue (restrictVarMap ρ₁) c with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨l, hl, hρ1⟩ := (clauseFixedTrue_restrictVarMap_iff ρ₁ c).mp hc
            have hfl := (Clause.falsifiedBy_iff ρ c).mp hfc l hl
            have hρl : ρ l.var = some l.sign := by simp [ρ, hρ1]
            rw [hρl] at hfl
            have hs := Option.some.inj hfl
            cases hs' : l.sign <;> simp [hs'] at hs
      have hc_mem : restrictClause ρ₁ c ∈ restrictCNF ρ₁ cnf :=
        restrictCNF_axiom_ok ρ₁ cnf c hcmem hft1
      have hcf_r : (restrictClause ρ₁ c).falsifiedBy ρ₂ = true := by
        refine (Clause.falsifiedBy_iff ρ₂ _).mpr fun l hl => ?_
        obtain ⟨lt, hlt, hmap⟩ := List.mem_filterMap.mp hl
        dsimp only [restrictVarMap] at hmap
        cases hρ1 : ρ₁ lt.var with
        | some _ => rw [hρ1] at hmap; cases hmap
        | none =>
            rw [hρ1] at hmap
            have hl_eq : l = ⟨lt.var, lt.sign⟩ := (Option.some.inj hmap).symm
            have hfl := (Clause.falsifiedBy_iff ρ c).mp hfc lt hlt
            have hρ_eq : ρ lt.var = ρ₂ lt.var := by simp [ρ, hρ1]
            rw [hρ_eq] at hfl
            simpa [hl_eq] using hfl
      simp only [dpllTreeToRestricted, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc_mem, hcf_r⟩
  | branch v l r ihL ihR =>
      intro ρ₂ hdisj hv
      let ρ := fun u => match ρ₁ u with | some b => some b | none => ρ₂ u
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hvL⟩, hvR⟩ := hv
      have hv_none1 : ρ₁ v = none := by
        cases h1 : ρ₁ v with
        | none => rfl
        | some b => simp [ρ, h1] at hnone
      have hv_none2 : ρ₂ v = none := by
        simpa [ρ, hv_none1] using hnone
      have hdisj' : ∀ b u, (ρ₁ u).isSome → (assignSet ρ₂ v b u).isNone := by
        intro b u hu
        by_cases huv : u = v
        · subst huv; simp [hv_none1] at hu
        · rw [assignSet_ne ρ₂ huv b]; exact hdisj u hu
      have hcomm : ∀ b : Bool,
          (fun u => match ρ₁ u with | some bx => some bx | none => assignSet ρ₂ v b u) =
          assignSet ρ v b := by
        intro b
        funext u
        by_cases huv : u = v
        · subst huv; simp [ρ, hv_none1, assignSet_self]
        · simp [ρ, assignSet_ne ρ₂ huv b, assignSet_ne ρ huv b]
      have hL_raw : DPLLTree.isValid cnf
          (fun u => match ρ₁ u with | some bx => some bx | none => assignSet ρ₂ v false u) l = true := by
        simpa [hcomm false] using hvL
      have hR_raw : DPLLTree.isValid cnf
          (fun u => match ρ₁ u with | some bx => some bx | none => assignSet ρ₂ v true u) r = true := by
        simpa [hcomm true] using hvR
      simp only [dpllTreeToRestricted, DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
      exact ⟨⟨hv_none2, ihL (assignSet ρ₂ v false) (hdisj' false) hL_raw⟩,
        ihR (assignSet ρ₂ v true) (hdisj' true) hR_raw⟩

/-- Convert any `DPLLTree n` valid for `cnf` under `ρ` into a `DPLLRefutation (restrictCNF ρ cnf)`
with identical `leaves` and `size`. -/
def dpllTreeToRestrictedRefutation {n : Nat} {cnf : CNF n} (ρ : PartialAssign n)
    (d : DPLLTree n) (hv : d.isValid cnf ρ = true) :
    DPLLRefutation (restrictCNF ρ cnf) where
  tree := dpllTreeToRestricted ρ d
  valid := dpllTreeToRestricted_valid_aux cnf ρ d (emptyAssign n) (fun _ _ => rfl)
    (by
      have heq : (fun v => match ρ v with | some b => some b | none => emptyAssign n v) = ρ := by
        funext v; cases ρ v <;> rfl
      rwa [heq])

/-- `TreeResTree.size ≤ 2 * TreeResTree.leaves` for every Tree-Like Resolution tree. -/
theorem treeResTree_size_le_two_mul_leaves {n : Nat} (t : TreeResTree n) :
    t.size ≤ 2 * t.leaves := by
  have h : t.size + 1 ≤ 2 * t.leaves := by
    induction t with
    | leaf _ => simp [TreeResTree.size, TreeResTree.leaves]
    | resolve _ _ _ _ ihL ihR =>
        simp only [TreeResTree.size, TreeResTree.leaves]
        omega
  omega

/-- Any failed `DPLLSatTree` (`result = false`) valid for `cnf` under `ρ` yields a `DPLLRefutation`,
a `TreeResProof`, and a `DAGResProof` of `restrictCNF ρ cnf`, all of size `≤ 2 * sub.steps`. -/
theorem failed_dpllSatTree_gives_res_proofs {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {sub : DPLLSatTree n} (hv : sub.isValid cnf ρ = true) (hres : sub.result = false) :
    (∃ d : DPLLRefutation (restrictCNF ρ cnf),
      d.tree.leaves ≤ sub.steps ∧ d.tree.size ≤ 2 * sub.steps) ∧
    (∃ tr : TreeResProof (restrictCNF ρ cnf),
      tr.tree.leaves ≤ sub.steps ∧ tr.tree.size ≤ 2 * sub.steps) ∧
    (∃ π : DAGResProof (restrictCNF ρ cnf), π.size ≤ 2 * sub.steps) := by
  obtain ⟨hbk_v, hbk_sz⟩ := dpllSatTree_toBKPSDLL_spec hv hres
  let dpTree := bkpsDLLToDPLL sub.toBKPSDLL
  have hdp_v : dpTree.isValid cnf ρ = true := bkpsDLLToDPLL_valid sub.toBKPSDLL ρ hbk_v
  have hdp_bd := bkpsDLLToDPLL_size_leaves_le sub.toBKPSDLL
  have hlu := sub.toBKPSDLL.leaves_add_unitSteps_le_size
  have hdp_lv : dpTree.leaves ≤ sub.steps :=
    le_trans hdp_bd.1 (le_trans hlu hbk_sz)
  have hdp_sz : dpTree.size ≤ 2 * sub.steps :=
    le_trans hdp_bd.2 (Nat.mul_le_mul_left 2 hbk_sz)
  let dRef := dpllTreeToRestrictedRefutation ρ dpTree hdp_v
  have hd_sl := dpllTreeToRestricted_size_leaves ρ dpTree
  have hdRef_lv : dRef.tree.leaves ≤ sub.steps := by
    change (dpllTreeToRestricted ρ dpTree).leaves ≤ sub.steps
    rw [hd_sl.1]; exact hdp_lv
  have hdRef_sz : dRef.tree.size ≤ 2 * sub.steps := by
    change (dpllTreeToRestricted ρ dpTree).size ≤ 2 * sub.steps
    rw [hd_sl.2]; exact hdp_sz
  let tr := dRef.toTreeRes
  have htr_lv : tr.tree.leaves ≤ sub.steps :=
    le_trans (dpllToTreeRes_leaves_le dRef.tree (emptyAssign n)) hdRef_lv
  have htr_sz : tr.tree.size ≤ 2 * sub.steps :=
    le_trans (treeResTree_size_le_two_mul_leaves tr.tree) (Nat.mul_le_mul_left 2 htr_lv)
  obtain ⟨π, hπ_sz, _⟩ := treeRes_embeds_in_dagRes tr
  exact ⟨⟨dRef, hdRef_lv, hdRef_sz⟩, ⟨tr, htr_lv, htr_sz⟩, ⟨π, le_trans hπ_sz htr_sz⟩⟩

/-- Predicate asserting that `sub` occurs as a subtree of `t` rooted at partial assignment `ρSub`
when `t` starts from `ρ₀`. -/
inductive SubtreeAt {n : Nat} : DPLLSatTree n → PartialAssign n → DPLLSatTree n → PartialAssign n → Prop where
  | refl (t : DPLLSatTree n) (ρ : PartialAssign n) : SubtreeAt t ρ t ρ
  | unitProp (c : Clause n) (l : Lit n) (sub tgt : DPLLSatTree n) (ρ ρSub : PartialAssign n) :
      SubtreeAt sub (assignSet ρ l.var l.sign) tgt ρSub →
      SubtreeAt (.unitProp c l sub) ρ tgt ρSub
  | pureLit (l : Lit n) (sub tgt : DPLLSatTree n) (ρ ρSub : PartialAssign n) :
      SubtreeAt sub (assignSet ρ l.var l.sign) tgt ρSub →
      SubtreeAt (.pureLit l sub) ρ tgt ρSub
  | branchFirst (v : Fin n) (b : Bool) (onFirst tgt : DPLLSatTree n) (ρ ρSub : PartialAssign n) :
      SubtreeAt onFirst (assignSet ρ v b) tgt ρSub →
      SubtreeAt (.branchFirst v b onFirst) ρ tgt ρSub
  | branchBothFirst (v : Fin n) (b : Bool) (onFirst onSecond tgt : DPLLSatTree n)
      (ρ ρSub : PartialAssign n) :
      SubtreeAt onFirst (assignSet ρ v b) tgt ρSub →
      SubtreeAt (.branchBoth v b onFirst onSecond) ρ tgt ρSub
  | branchBothSecond (v : Fin n) (b : Bool) (onFirst onSecond tgt : DPLLSatTree n)
      (ρ ρSub : PartialAssign n) :
      SubtreeAt onSecond (assignSet ρ v (!b)) tgt ρSub →
      SubtreeAt (.branchBoth v b onFirst onSecond) ρ tgt ρSub

/-- Any subtree occurring inside a valid `DPLLSatTree` is valid at its root assignment `ρSub`
and has `tgt.steps ≤ t.steps`. -/
theorem subtreeAt_spec {n : Nat} {cnf : CNF n} {t tgt : DPLLSatTree n}
    {ρ ρSub : PartialAssign n} (hsub : SubtreeAt t ρ tgt ρSub) (hv : t.isValid cnf ρ = true) :
    tgt.isValid cnf ρSub = true ∧ tgt.steps ≤ t.steps := by
  induction hsub with
  | refl => exact ⟨hv, Nat.le_refl _⟩
  | unitProp _ _ _ _ _ _ _ ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hvt, hst⟩ := ih hv.2
      exact ⟨hvt, by simp only [DPLLSatTree.steps]; omega⟩
  | pureLit _ _ _ _ _ _ ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hvt, hst⟩ := ih hv.2
      exact ⟨hvt, by simp only [DPLLSatTree.steps]; omega⟩
  | branchFirst _ _ _ _ _ _ _ ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hvt, hst⟩ := ih hv.2
      exact ⟨hvt, by simp only [DPLLSatTree.steps]; omega⟩
  | branchBothFirst _ _ _ _ _ _ _ _ ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hvt, hst⟩ := ih hv.1.2
      exact ⟨hvt, by simp only [DPLLSatTree.steps]; omega⟩
  | branchBothSecond _ _ _ _ _ _ _ _ ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hvt, hst⟩ := ih hv.2
      exact ⟨hvt, by simp only [DPLLSatTree.steps]; omega⟩

/-- **First-Wrong-Branch Principle (`dpll_wrong_branch_treeRes_cost`):**
if a valid SAT-finding `DPLL` execution trace `t` enters any failed (`result = false`) subtree
`tgt` at partial assignment `ρSub` (for example, at the first wrong branch `x_i ← ¬α*(x_i)`), then
`restrictCNF ρSub cnf` admits `DPLLRefutation`, `TreeResProof`, and `DAGResProof` refutations of
size `≤ 2 * t.steps`. -/
theorem dpll_wrong_branch_treeRes_cost {n : Nat} {cnf : CNF n} {t tgt : DPLLSatTree n}
    {ρ₀ ρSub : PartialAssign n} (hv : t.isValid cnf ρ₀ = true)
    (hsub : SubtreeAt t ρ₀ tgt ρSub) (hfail : tgt.result = false) :
    (∃ d : DPLLRefutation (restrictCNF ρSub cnf),
      d.tree.leaves ≤ t.steps ∧ d.tree.size ≤ 2 * t.steps) ∧
    (∃ tr : TreeResProof (restrictCNF ρSub cnf),
      tr.tree.leaves ≤ t.steps ∧ tr.tree.size ≤ 2 * t.steps) ∧
    (∃ π : DAGResProof (restrictCNF ρSub cnf), π.size ≤ 2 * t.steps) := by
  obtain ⟨hv_tgt, hle_tgt⟩ := subtreeAt_spec hsub hv
  obtain ⟨⟨d, hdl, hds⟩, ⟨tr, htl, hts⟩, ⟨π, hπs⟩⟩ := failed_dpllSatTree_gives_res_proofs hv_tgt hfail
  exact ⟨⟨d, le_trans hdl hle_tgt, le_trans hds (Nat.mul_le_mul_left 2 hle_tgt)⟩,
    ⟨tr, le_trans htl hle_tgt, le_trans hts (Nat.mul_le_mul_left 2 hle_tgt)⟩,
    ⟨π, le_trans hπs (Nat.mul_le_mul_left 2 hle_tgt)⟩⟩

/-! ## Section 2: Adaptive `DrunkenDPLL`, `MyopicDPLL K`, and `UnrestrictedDPLL` Solvers -/

/-- Branching/propagation action chosen by a `DrunkenDPLL` heuristic (variable only on branches). -/
inductive DrunkenAction (n : Nat) where
  | unitProp (c : Clause n) (l : Lit n)
  | pureLit (l : Lit n)
  | branch (v : Fin n)

/-- Adaptive `DrunkenDPLL` variable-selection heuristic inspecting the entire `cnf`, current
branch history `List (Fin n × Bool)`, and current partial assignment `ρ`. -/
abbrev DrunkenHeuristic (n : Nat) :=
  CNF n → List (Fin n × Bool) → PartialAssign n → DrunkenAction n

/-- Branching/propagation action chosen by `MyopicDPLL` or `UnrestrictedDPLL`. -/
inductive DPLLAction (n : Nat) where
  | unitProp (c : Clause n) (l : Lit n)
  | pureLit (l : Lit n)
  | branch (v : Fin n) (firstBit : Bool)

/-- Adaptive `UnrestrictedDPLL` heuristic inspecting the full formula `cnf`, branch history, and `ρ`
and choosing both the branching variable and preferred first polarity. -/
abbrev UnrestrictedHeuristic (n : Nat) :=
  CNF n → List (Fin n × Bool) → PartialAssign n → DPLLAction n

/-- Return the first clause in `cnf` falsified by partial assignment `ρ`, if any. -/
def findFalsifiedClause {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) :
    Option (Clause n) :=
  cnf.find? (fun c => c.falsifiedBy ρ)

/-- `findFalsifiedClause cnf ρ = none` iff `cnf.any (fun c => c.falsifiedBy ρ) = false`. -/
theorem findFalsifiedClause_eq_none_iff {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) :
    findFalsifiedClause cnf ρ = none ↔ cnf.any (fun c => c.falsifiedBy ρ) = false := by
  dsimp only [findFalsifiedClause]
  constructor
  · intro h
    cases hany : cnf.any (fun c => c.falsifiedBy ρ) with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨c, hc, hcf⟩ := List.any_eq_true.mp hany
        have hbad := List.find?_eq_none.mp h c hc
        rw [hcf] at hbad
        exact hbad rfl
  · intro h
    cases hf : cnf.find? (fun c => c.falsifiedBy ρ) with
    | none => rfl
    | some c =>
        exfalso
        have hc := List.mem_of_find?_eq_some hf
        have hcf := List.find?_some hf
        have hany := List.any_eq_true.mpr ⟨c, hc, hcf⟩
        rw [hany] at h
        cases h

/-- If some satisfying assignment `a` agrees with `ρ`, then `findFalsifiedClause cnf ρ = none`. -/
theorem findFalsifiedClause_eq_none_of_sat {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {a : Assignment n} (hsat : cnf.eval a = true) (hag : assignAgrees a ρ) :
    findFalsifiedClause cnf ρ = none := by
  rw [findFalsifiedClause_eq_none_iff]
  cases hany : cnf.any (fun c => c.falsifiedBy ρ) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc, hcf⟩ := List.any_eq_true.mp hany
      have hce := (CNF.eval_eq_true_iff cnf a).mp hsat c hc
      obtain ⟨lt, hlt, hlta⟩ := (Clause.eval_eq_true_iff c a).mp hce
      have hfl := (Clause.falsifiedBy_iff ρ c).mp hcf lt hlt
      have ha_lt := hag lt.var (!lt.sign) hfl
      dsimp only [Lit.eval] at hlta
      rw [ha_lt] at hlta
      cases hbs : lt.sign <;> simp [hbs] at hlta

/-- Return the smallest unassigned variable under `ρ`, if any variable remains `none`. -/
def firstUnassignedVar {n : Nat} (ρ : PartialAssign n) : Option (Fin n) :=
  (List.finRange n).find? (fun v => (ρ v).isNone)

/-- Any variable returned by `firstUnassignedVar ρ` is unassigned under `ρ`. -/
theorem firstUnassignedVar_isNone {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    (hf : firstUnassignedVar ρ = some v) : ρ v = none := by
  dsimp only [firstUnassignedVar] at hf
  exact Option.isNone_iff_eq_none.mp (List.find?_eq_some_iff_append.mp hf).1

/-- If some variable `v` is unassigned under `ρ`, then `firstUnassignedVar ρ ≠ none`. -/
theorem firstUnassignedVar_ne_none {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    (hv : ρ v = none) : firstUnassignedVar ρ ≠ none := by
  intro h
  dsimp only [firstUnassignedVar] at h
  have hbad := List.find?_eq_none.mp h v (List.mem_finRange v)
  simp [hv] at hbad

/-- Execute `DrunkenDPLL` from `(ρ, hist)` using heuristic `H` and branch-polarity coin oracle
`ω : Assignment n`, returning an operational `DPLLSatTree n`. -/
def drunkenRun {n : Nat} (cnf : CNF n) (H : DrunkenHeuristic n) (ω : Assignment n)
    (ρ : PartialAssign n) (hist : List (Fin n × Bool)) : DPLLSatTree n :=
  match findFalsifiedClause cnf ρ with
  | some c => .falsified c
  | none =>
      if allClausesSatBy cnf ρ then
        .sat (extendDefault ρ)
      else
        let fallback : DPLLSatTree n :=
          match hfb : firstUnassignedVar ρ with
          | none => .sat (extendDefault ρ)
          | some v =>
              have hnone : ρ v = none := firstUnassignedVar_isNone hfb
              have _hdecF : unassignedCount (assignSet ρ v (ω v)) < unassignedCount ρ :=
                unassignedCount_assignSet_lt (ω v) hnone
              have _hdecS : unassignedCount (assignSet ρ v (!(ω v))) < unassignedCount ρ :=
                unassignedCount_assignSet_lt (!(ω v)) hnone
              let onFirst := drunkenRun cnf H ω (assignSet ρ v (ω v)) ((v, ω v) :: hist)
              if onFirst.result then .branchFirst v (ω v) onFirst
              else .branchBoth v (ω v) onFirst
                (drunkenRun cnf H ω (assignSet ρ v (!(ω v))) ((v, !(ω v)) :: hist))
        match H cnf hist ρ with
        | .unitProp c l =>
            if hunit : decide (c ∈ cnf) && clauseIsUnitAt ρ c l then
              have hnone : ρ l.var = none := by
                simp only [Bool.and_eq_true, clauseIsUnitAt, Option.isNone_iff_eq_none] at hunit
                exact hunit.2.1.2
              have _hdec : unassignedCount (assignSet ρ l.var l.sign) < unassignedCount ρ :=
                unassignedCount_assignSet_lt l.sign hnone
              .unitProp c l (drunkenRun cnf H ω (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist))
            else fallback
        | .pureLit l =>
            if hpure : litIsPureIn cnf ρ l then
              have hnone : ρ l.var = none := by
                simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
                exact hpure.1
              have _hdec : unassignedCount (assignSet ρ l.var l.sign) < unassignedCount ρ :=
                unassignedCount_assignSet_lt l.sign hnone
              .pureLit l (drunkenRun cnf H ω (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist))
            else fallback
        | .branch v =>
            if hnone : ρ v = none then
              have _hdecF : unassignedCount (assignSet ρ v (ω v)) < unassignedCount ρ :=
                unassignedCount_assignSet_lt (ω v) hnone
              have _hdecS : unassignedCount (assignSet ρ v (!(ω v))) < unassignedCount ρ :=
                unassignedCount_assignSet_lt (!(ω v)) hnone
              let onFirst := drunkenRun cnf H ω (assignSet ρ v (ω v)) ((v, ω v) :: hist)
              if onFirst.result then .branchFirst v (ω v) onFirst
              else .branchBoth v (ω v) onFirst
                (drunkenRun cnf H ω (assignSet ρ v (!(ω v))) ((v, !(ω v)) :: hist))
            else fallback
termination_by unassignedCount ρ

/-- `drunkenRun` always returns a valid `DPLLSatTree` on `cnf` under `ρ`. -/
theorem drunkenRun_valid {n : Nat} (cnf : CNF n) (H : DrunkenHeuristic n) (ω : Assignment n)
    (ρ : PartialAssign n) (hist : List (Fin n × Bool)) :
    (drunkenRun cnf H ω ρ hist).isValid cnf ρ = true := by
  induction huc : unassignedCount ρ using Nat.strong_induction_on generalizing ρ hist with
  | _ k ih =>
      rw [drunkenRun]
      cases hfals : findFalsifiedClause cnf ρ with
      | some c =>
          simp only [DPLLSatTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_of_find?_eq_some hfals, List.find?_some hfals⟩
      | none =>
          by_cases hsat : allClausesSatBy cnf ρ = true
          · simp only [hsat, ↓reduceIte, DPLLSatTree.isValid, Bool.and_eq_true, assignAgreesBool_iff]
            exact ⟨allClausesSatBy_sound hsat (extendDefault_agrees ρ), extendDefault_agrees ρ⟩
          · have hsat_f : allClausesSatBy cnf ρ = false := Bool.eq_false_iff.mpr hsat
            simp only [hsat_f, Bool.false_eq_true, ↓reduceIte]
            have hbranch_valid : ∀ (v : Fin n) (hvnone : ρ v = none),
                let onFirst := drunkenRun cnf H ω (assignSet ρ v (ω v)) ((v, ω v) :: hist)
                (if onFirst.result then DPLLSatTree.branchFirst v (ω v) onFirst
                 else DPLLSatTree.branchBoth v (ω v) onFirst
                   (drunkenRun cnf H ω (assignSet ρ v (!(ω v))) ((v, !(ω v)) :: hist))).isValid
                  cnf ρ = true := by
              intro v hvnone
              have hdecF : unassignedCount (assignSet ρ v (ω v)) < k := by
                rw [← huc]; exact unassignedCount_assignSet_lt (ω v) hvnone
              have hdecS : unassignedCount (assignSet ρ v (!(ω v))) < k := by
                rw [← huc]; exact unassignedCount_assignSet_lt (!(ω v)) hvnone
              have hvF := ih _ hdecF (assignSet ρ v (ω v)) ((v, ω v) :: hist) rfl
              have hvS := ih _ hdecS (assignSet ρ v (!(ω v))) ((v, !(ω v)) :: hist) rfl
              dsimp only
              cases hres : (drunkenRun cnf H ω (assignSet ρ v (ω v)) ((v, ω v) :: hist)).result
              · simp only [Bool.false_eq_true, ↓reduceIte, DPLLSatTree.isValid, Bool.and_eq_true,
                  Option.isNone_iff_eq_none, Bool.not_eq_true']
                exact ⟨⟨⟨hvnone, hres⟩, hvF⟩, hvS⟩
              · simp only [↓reduceIte, DPLLSatTree.isValid, Bool.and_eq_true,
                  Option.isNone_iff_eq_none]
                exact ⟨⟨hvnone, hres⟩, hvF⟩
            have hfb_valid :
                (match hfb : firstUnassignedVar ρ with
                  | none => DPLLSatTree.sat (extendDefault ρ)
                  | some v =>
                      let onFirst := drunkenRun cnf H ω (assignSet ρ v (ω v)) ((v, ω v) :: hist)
                      if onFirst.result then DPLLSatTree.branchFirst v (ω v) onFirst
                      else DPLLSatTree.branchBoth v (ω v) onFirst
                        (drunkenRun cnf H ω (assignSet ρ v (!(ω v))) ((v, !(ω v)) :: hist))).isValid
                  cnf ρ = true := by
              cases hfb : firstUnassignedVar ρ with
              | some v => exact hbranch_valid v (firstUnassignedVar_isNone hfb)
              | none =>
                  exfalso
                  obtain ⟨v, hv⟩ := exists_unassigned_of_unfinished hsat_f
                    ((findFalsifiedClause_eq_none_iff cnf ρ).mp hfals)
                  dsimp only [firstUnassignedVar] at hfb
                  have hbad := List.find?_eq_none.mp hfb v (List.mem_finRange v)
                  simp [hv] at hbad
            cases H cnf hist ρ with
            | unitProp c l =>
                by_cases hunit : (decide (c ∈ cnf) && clauseIsUnitAt ρ c l) = true
                · simp only [hunit, ↓reduceDIte, DPLLSatTree.isValid, Bool.and_eq_true, true_and]
                  have hnone : ρ l.var = none := by
                    simp only [Bool.and_eq_true, clauseIsUnitAt, Option.isNone_iff_eq_none] at hunit
                    exact hunit.2.1.2
                  have hdec : unassignedCount (assignSet ρ l.var l.sign) < k := by
                    rw [← huc]; exact unassignedCount_assignSet_lt l.sign hnone
                  exact ih _ hdec (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) rfl
                · simp only [hunit, ↓reduceDIte]
                  exact hfb_valid
            | pureLit l =>
                by_cases hpure : litIsPureIn cnf ρ l = true
                · simp only [hpure, ↓reduceDIte, DPLLSatTree.isValid, Bool.and_eq_true, true_and]
                  have hnone : ρ l.var = none := by
                    simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
                    exact hpure.1
                  have hdec : unassignedCount (assignSet ρ l.var l.sign) < k := by
                    rw [← huc]; exact unassignedCount_assignSet_lt l.sign hnone
                  exact ih _ hdec (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) rfl
                · simp only [hpure, ↓reduceDIte]
                  exact hfb_valid
            | branch v =>
                by_cases hnone : ρ v = none
                · simp only [hnone, ↓reduceDIte]
                  exact hbranch_valid v hnone
                · simp only [hnone, ↓reduceDIte]
                  exact hfb_valid

/-- Execute `UnrestrictedDPLL` from `(ρ, hist)` using heuristic `H`, returning an operational
`DPLLSatTree n`. -/
def unrestrictedRun {n : Nat} (cnf : CNF n) (H : UnrestrictedHeuristic n)
    (ρ : PartialAssign n) (hist : List (Fin n × Bool)) : DPLLSatTree n :=
  match findFalsifiedClause cnf ρ with
  | some c => .falsified c
  | none =>
      if allClausesSatBy cnf ρ then
        .sat (extendDefault ρ)
      else
        let fallback : DPLLSatTree n :=
          match hfb : firstUnassignedVar ρ with
          | none => .sat (extendDefault ρ)
          | some v =>
              have hnone : ρ v = none := firstUnassignedVar_isNone hfb
              have _hdecF : unassignedCount (assignSet ρ v false) < unassignedCount ρ :=
                unassignedCount_assignSet_lt false hnone
              have _hdecS : unassignedCount (assignSet ρ v true) < unassignedCount ρ :=
                unassignedCount_assignSet_lt true hnone
              let onFirst := unrestrictedRun cnf H (assignSet ρ v false) ((v, false) :: hist)
              if onFirst.result then .branchFirst v false onFirst
              else .branchBoth v false onFirst
                (unrestrictedRun cnf H (assignSet ρ v true) ((v, true) :: hist))
        match H cnf hist ρ with
        | .unitProp c l =>
            if hunit : decide (c ∈ cnf) && clauseIsUnitAt ρ c l then
              have hnone : ρ l.var = none := by
                simp only [Bool.and_eq_true, clauseIsUnitAt, Option.isNone_iff_eq_none] at hunit
                exact hunit.2.1.2
              have _hdec : unassignedCount (assignSet ρ l.var l.sign) < unassignedCount ρ :=
                unassignedCount_assignSet_lt l.sign hnone
              .unitProp c l (unrestrictedRun cnf H (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist))
            else fallback
        | .pureLit l =>
            if hpure : litIsPureIn cnf ρ l then
              have hnone : ρ l.var = none := by
                simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
                exact hpure.1
              have _hdec : unassignedCount (assignSet ρ l.var l.sign) < unassignedCount ρ :=
                unassignedCount_assignSet_lt l.sign hnone
              .pureLit l (unrestrictedRun cnf H (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist))
            else fallback
        | .branch v b =>
            if hnone : ρ v = none then
              have _hdecF : unassignedCount (assignSet ρ v b) < unassignedCount ρ :=
                unassignedCount_assignSet_lt b hnone
              have _hdecS : unassignedCount (assignSet ρ v (!b)) < unassignedCount ρ :=
                unassignedCount_assignSet_lt (!b) hnone
              let onFirst := unrestrictedRun cnf H (assignSet ρ v b) ((v, b) :: hist)
              if onFirst.result then .branchFirst v b onFirst
              else .branchBoth v b onFirst
                (unrestrictedRun cnf H (assignSet ρ v (!b)) ((v, !b) :: hist))
            else fallback
termination_by unassignedCount ρ

/-- `unrestrictedRun` always returns a valid `DPLLSatTree` on `cnf` under `ρ`. -/
theorem unrestrictedRun_valid {n : Nat} (cnf : CNF n) (H : UnrestrictedHeuristic n)
    (ρ : PartialAssign n) (hist : List (Fin n × Bool)) :
    (unrestrictedRun cnf H ρ hist).isValid cnf ρ = true := by
  induction huc : unassignedCount ρ using Nat.strong_induction_on generalizing ρ hist with
  | _ k ih =>
      rw [unrestrictedRun]
      cases hfals : findFalsifiedClause cnf ρ with
      | some c =>
          simp only [DPLLSatTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_of_find?_eq_some hfals, List.find?_some hfals⟩
      | none =>
          by_cases hsat : allClausesSatBy cnf ρ = true
          · simp only [hsat, ↓reduceIte, DPLLSatTree.isValid, Bool.and_eq_true, assignAgreesBool_iff]
            exact ⟨allClausesSatBy_sound hsat (extendDefault_agrees ρ), extendDefault_agrees ρ⟩
          · have hsat_f : allClausesSatBy cnf ρ = false := Bool.eq_false_iff.mpr hsat
            simp only [hsat_f, Bool.false_eq_true, ↓reduceIte]
            have hbranch_valid : ∀ (v : Fin n) (b : Bool) (hvnone : ρ v = none),
                let onFirst := unrestrictedRun cnf H (assignSet ρ v b) ((v, b) :: hist)
                (if onFirst.result then DPLLSatTree.branchFirst v b onFirst
                 else DPLLSatTree.branchBoth v b onFirst
                   (unrestrictedRun cnf H (assignSet ρ v (!b)) ((v, !b) :: hist))).isValid
                  cnf ρ = true := by
              intro v b hvnone
              have hdecF : unassignedCount (assignSet ρ v b) < k := by
                rw [← huc]; exact unassignedCount_assignSet_lt b hvnone
              have hdecS : unassignedCount (assignSet ρ v (!b)) < k := by
                rw [← huc]; exact unassignedCount_assignSet_lt (!b) hvnone
              have hvF := ih _ hdecF (assignSet ρ v b) ((v, b) :: hist) rfl
              have hvS := ih _ hdecS (assignSet ρ v (!b)) ((v, !b) :: hist) rfl
              dsimp only
              cases hres : (unrestrictedRun cnf H (assignSet ρ v b) ((v, b) :: hist)).result
              · simp only [Bool.false_eq_true, ↓reduceIte, DPLLSatTree.isValid, Bool.and_eq_true,
                  Option.isNone_iff_eq_none, Bool.not_eq_true']
                exact ⟨⟨⟨hvnone, hres⟩, hvF⟩, hvS⟩
              · simp only [↓reduceIte, DPLLSatTree.isValid, Bool.and_eq_true,
                  Option.isNone_iff_eq_none]
                exact ⟨⟨hvnone, hres⟩, hvF⟩
            have hfb_valid :
                (match hfb : firstUnassignedVar ρ with
                  | none => DPLLSatTree.sat (extendDefault ρ)
                  | some v =>
                      let onFirst := unrestrictedRun cnf H (assignSet ρ v false) ((v, false) :: hist)
                      if onFirst.result then DPLLSatTree.branchFirst v false onFirst
                      else DPLLSatTree.branchBoth v false onFirst
                        (unrestrictedRun cnf H (assignSet ρ v true) ((v, true) :: hist))).isValid
                  cnf ρ = true := by
              cases hfb : firstUnassignedVar ρ with
              | some v => exact hbranch_valid v false (firstUnassignedVar_isNone hfb)
              | none =>
                  exfalso
                  obtain ⟨v, hv⟩ := exists_unassigned_of_unfinished hsat_f
                    ((findFalsifiedClause_eq_none_iff cnf ρ).mp hfals)
                  dsimp only [firstUnassignedVar] at hfb
                  have hbad := List.find?_eq_none.mp hfb v (List.mem_finRange v)
                  simp [hv] at hbad
            cases H cnf hist ρ with
            | unitProp c l =>
                by_cases hunit : (decide (c ∈ cnf) && clauseIsUnitAt ρ c l) = true
                · simp only [hunit, ↓reduceDIte, DPLLSatTree.isValid, Bool.and_eq_true, true_and]
                  have hnone : ρ l.var = none := by
                    simp only [Bool.and_eq_true, clauseIsUnitAt, Option.isNone_iff_eq_none] at hunit
                    exact hunit.2.1.2
                  have hdec : unassignedCount (assignSet ρ l.var l.sign) < k := by
                    rw [← huc]; exact unassignedCount_assignSet_lt l.sign hnone
                  exact ih _ hdec (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) rfl
                · simp only [hunit, ↓reduceDIte]
                  exact hfb_valid
            | pureLit l =>
                by_cases hpure : litIsPureIn cnf ρ l = true
                · simp only [hpure, ↓reduceDIte, DPLLSatTree.isValid, Bool.and_eq_true, true_and]
                  have hnone : ρ l.var = none := by
                    simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
                    exact hpure.1
                  have hdec : unassignedCount (assignSet ρ l.var l.sign) < k := by
                    rw [← huc]; exact unassignedCount_assignSet_lt l.sign hnone
                  exact ih _ hdec (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) rfl
                · simp only [hpure, ↓reduceDIte]
                  exact hfb_valid
            | branch v b =>
                by_cases hnone : ρ v = none
                · simp only [hnone, ↓reduceDIte]
                  exact hbranch_valid v b hnone
                · simp only [hnone, ↓reduceDIte]
                  exact hfb_valid

/-- Unsigned variable-incidence skeleton of a `CNF n` formula (exposing all variables per clause
while hiding literal signs). -/
abbrev CNFSkel (n : Nat) := List (List (Fin n))

/-- Extract the unsigned variable-incidence skeleton of `cnf`. -/
def cnfSkel {n : Nat} (cnf : CNF n) : CNFSkel n :=
  cnf.map (List.map Lit.var)

/-- Index-tag helper `zipIdxAux xs k` pairing each element with `k + position`. -/
def zipIdxAux {α : Type} : List α → Nat → List (α × Nat)
  | [], _ => []
  | x :: xs, k => (x, k) :: zipIdxAux xs (k + 1)

/-- Membership characterization for `zipIdxAux xs k`. -/
theorem mem_zipIdxAux_iff {α : Type} (xs : List α) (k : Nat) (p : α × Nat) :
    p ∈ zipIdxAux xs k ↔ ∃ i : Nat, ∃ c : α, xs[i]? = some c ∧ p = (c, k + i) := by
  induction xs generalizing k with
  | nil => simp [zipIdxAux]
  | cons x xs ih =>
      simp only [zipIdxAux, List.mem_cons, ih (k + 1)]
      constructor
      · rintro (rfl | ⟨i, c, hget, heq⟩)
        · exact ⟨0, x, rfl, rfl⟩
        · refine ⟨i + 1, c, hget, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using heq
      · rintro ⟨i, c, hget, rfl⟩
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget; left; rfl
        | succ i' =>
            right
            refine ⟨i', c, hget, ?_⟩
            simp [Nat.add_assoc, Nat.add_comm i' 1]

/-- All unit clauses of `cnf` under `ρ`, tagged with clause index and unique unassigned literal. -/
def indexedUnitClauses {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) :
    List (Nat × Clause n × Lit n) :=
  (zipIdxAux cnf 0).filterMap fun ⟨c, idx⟩ =>
    match c.find? (fun l => clauseIsUnitAt ρ c l) with
    | some l => some (idx, c, l)
    | none => none

/-- All falsified clauses of `cnf` under `ρ`, tagged with clause index. -/
def indexedFalsifiedClauses {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) :
    List (Nat × Clause n) :=
  (zipIdxAux cnf 0).filterMap fun ⟨c, idx⟩ =>
    if c.falsifiedBy ρ then some (idx, c) else none

/-- All pure literals of `cnf` under `ρ`. -/
def allPureLits {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : List (Lit n) :=
  ((List.finRange n).flatMap fun v => [⟨v, false⟩, ⟨v, true⟩]).filter
    (fun l => litIsPureIn cnf ρ l)

/-- Public view exposed to a `K`-myopic `DPLL` solver at state `(ρ, hist, queried)`. -/
structure MyopicView (n : Nat) where
  -- Unsigned clause variable-incidence skeleton.
  skel : CNFSkel n
  -- Current partial assignment.
  assign : PartialAssign n
  -- Branch/propagation path history.
  hist : List (Fin n × Bool)
  -- Unit clauses currently visible under `assign`.
  unitClauses : List (Nat × Clause n × Lit n)
  -- Falsified clauses currently visible under `assign`.
  falsifiedClauses : List (Nat × Clause n)
  -- Pure literals currently visible under `assign`.
  pureLits : List (Lit n)
  -- Exact clauses queried so far along the current search path.
  queriedClauses : List (Nat × Clause n)
  -- Whether `assign` already satisfies every clause of `cnf`.
  allSatisfied : Bool

/-- Construct the `MyopicView` of `cnf` at `(ρ, hist, queried)`. -/
def makeMyopicView {n : Nat} (cnf : CNF n) (ρ : PartialAssign n)
    (hist : List (Fin n × Bool)) (queried : List (Nat × Clause n)) : MyopicView n where
  skel := cnfSkel cnf
  assign := ρ
  hist := hist
  unitClauses := indexedUnitClauses cnf ρ
  falsifiedClauses := indexedFalsifiedClauses cnf ρ
  pureLits := allPureLits cnf ρ
  queriedClauses := queried
  allSatisfied := allClausesSatBy cnf ρ

/-- Adaptive `K`-step clause-query decision tree for `MyopicDPLL K`. -/
inductive MyopicQueryTree (n : Nat) : Nat → Type where
  -- Stop querying and emit decision `d`.
  | decide {k : Nat} (d : DPLLAction n) : MyopicQueryTree n k
  -- Read clause `clauseIdx` (`cnf[clauseIdx]?`) and branch adaptively on the result.
  | query {k : Nat} (clauseIdx : Nat) (cont : Option (Clause n) → MyopicQueryTree n k) :
      MyopicQueryTree n (k + 1)

/-- Evaluate an adaptive `MyopicQueryTree n k` against `cnf`, returning the chosen `DPLLAction`
and the updated list of queried `(idx, clause)` pairs (appending at most `k` entries). -/
def evalMyopicQuery {n : Nat} (cnf : CNF n) (queried : List (Nat × Clause n)) :
    {k : Nat} → MyopicQueryTree n k → DPLLAction n × List (Nat × Clause n)
  | _, .decide d => (d, queried)
  | _, .query idx cont =>
      let res := cnf[idx]?
      let queried' := match res with | some c => (idx, c) :: queried | none => queried
      evalMyopicQuery cnf queried' (cont res)

/-- `evalMyopicQuery` adds at most `k` new queried entries, and every added entry is a valid
`(idx, cnf[idx])` pair. -/
theorem evalMyopicQuery_spec {n : Nat} (cnf : CNF n) :
    ∀ {k : Nat} (queried : List (Nat × Clause n)) (qt : MyopicQueryTree n k),
      let res := evalMyopicQuery cnf queried qt
      res.2.length ≤ queried.length + k ∧
      (∀ p ∈ res.2, p ∈ queried ∨ cnf[p.1]? = some p.2) := by
  intro k queried qt
  induction qt generalizing queried with
  | decide _ =>
      exact ⟨Nat.le_add_right _ _, fun _ hp => Or.inl hp⟩
  | query idx cont ih =>
      dsimp only [evalMyopicQuery]
      cases hget : cnf[idx]? with
      | none =>
          obtain ⟨hlen, hmem⟩ := ih none queried
          exact ⟨Nat.le_trans hlen (Nat.add_le_add_left (Nat.le_succ _) _), hmem⟩
      | some c =>
          obtain ⟨hlen, hmem⟩ := ih (some c) ((idx, c) :: queried)
          refine ⟨?_, fun p hp => ?_⟩
          · dsimp only; rw [List.length_cons] at hlen; omega
          · dsimp only at hp
            rcases hmem p hp with h_in | h_cnf
            · rcases List.mem_cons.mp h_in with rfl | h_orig
              · exact Or.inr hget
              · exact Or.inl h_orig
            · exact Or.inr h_cnf

/-- Adaptive `K`-Myopic `DPLL` heuristic mapping a `MyopicView n` to a `K`-query tree. -/
abbrev MyopicHeuristic (K n : Nat) := MyopicView n → MyopicQueryTree n K

/-- Execute `MyopicDPLL K` from `(ρ, hist, queried)` using heuristic `M`, returning a valid
`DPLLSatTree n`. -/
def myopicRun {K n : Nat} (cnf : CNF n) (M : MyopicHeuristic K n)
    (ρ : PartialAssign n) (hist : List (Fin n × Bool))
    (queried : List (Nat × Clause n)) : DPLLSatTree n :=
  match findFalsifiedClause cnf ρ with
  | some c => .falsified c
  | none =>
      if allClausesSatBy cnf ρ then
        .sat (extendDefault ρ)
      else
        let view := makeMyopicView cnf ρ hist queried
        let res := evalMyopicQuery cnf queried (M view)
        let queried' := res.2
        let fallback : DPLLSatTree n :=
          match hfb : firstUnassignedVar ρ with
          | none => .sat (extendDefault ρ)
          | some v =>
              have hnone : ρ v = none := firstUnassignedVar_isNone hfb
              have _hdecF : unassignedCount (assignSet ρ v false) < unassignedCount ρ :=
                unassignedCount_assignSet_lt false hnone
              have _hdecS : unassignedCount (assignSet ρ v true) < unassignedCount ρ :=
                unassignedCount_assignSet_lt true hnone
              let onFirst := myopicRun cnf M (assignSet ρ v false) ((v, false) :: hist) queried'
              if onFirst.result then .branchFirst v false onFirst
              else .branchBoth v false onFirst
                (myopicRun cnf M (assignSet ρ v true) ((v, true) :: hist) queried')
        match res.1 with
        | .unitProp c l =>
            if hunit : decide (c ∈ cnf) && clauseIsUnitAt ρ c l then
              have hnone : ρ l.var = none := by
                simp only [Bool.and_eq_true, clauseIsUnitAt, Option.isNone_iff_eq_none] at hunit
                exact hunit.2.1.2
              have _hdec : unassignedCount (assignSet ρ l.var l.sign) < unassignedCount ρ :=
                unassignedCount_assignSet_lt l.sign hnone
              .unitProp c l (myopicRun cnf M (assignSet ρ l.var l.sign)
                ((l.var, l.sign) :: hist) queried')
            else fallback
        | .pureLit l =>
            if hpure : litIsPureIn cnf ρ l then
              have hnone : ρ l.var = none := by
                simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
                exact hpure.1
              have _hdec : unassignedCount (assignSet ρ l.var l.sign) < unassignedCount ρ :=
                unassignedCount_assignSet_lt l.sign hnone
              .pureLit l (myopicRun cnf M (assignSet ρ l.var l.sign)
                ((l.var, l.sign) :: hist) queried')
            else fallback
        | .branch v b =>
            if hnone : ρ v = none then
              have _hdecF : unassignedCount (assignSet ρ v b) < unassignedCount ρ :=
                unassignedCount_assignSet_lt b hnone
              have _hdecS : unassignedCount (assignSet ρ v (!b)) < unassignedCount ρ :=
                unassignedCount_assignSet_lt (!b) hnone
              let onFirst := myopicRun cnf M (assignSet ρ v b) ((v, b) :: hist) queried'
              if onFirst.result then .branchFirst v b onFirst
              else .branchBoth v b onFirst
                (myopicRun cnf M (assignSet ρ v (!b)) ((v, !b) :: hist) queried')
            else fallback
termination_by unassignedCount ρ

/-- `myopicRun` always returns a valid `DPLLSatTree` on `cnf` under `ρ`. -/
theorem myopicRun_valid {K n : Nat} (cnf : CNF n) (M : MyopicHeuristic K n)
    (ρ : PartialAssign n) (hist : List (Fin n × Bool)) (queried : List (Nat × Clause n)) :
    (myopicRun cnf M ρ hist queried).isValid cnf ρ = true := by
  induction huc : unassignedCount ρ using Nat.strong_induction_on generalizing ρ hist queried with
  | _ k ih =>
      rw [myopicRun]
      cases hfals : findFalsifiedClause cnf ρ with
      | some c =>
          simp only [DPLLSatTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_of_find?_eq_some hfals, List.find?_some hfals⟩
      | none =>
          by_cases hsat : allClausesSatBy cnf ρ = true
          · simp only [hsat, ↓reduceIte, DPLLSatTree.isValid, Bool.and_eq_true, assignAgreesBool_iff]
            exact ⟨allClausesSatBy_sound hsat (extendDefault_agrees ρ), extendDefault_agrees ρ⟩
          · have hsat_f : allClausesSatBy cnf ρ = false := Bool.eq_false_iff.mpr hsat
            simp only [hsat_f, Bool.false_eq_true, ↓reduceIte]
            let view := makeMyopicView cnf ρ hist queried
            let res := evalMyopicQuery cnf queried (M view)
            let queried' := res.2
            have hbranch_valid : ∀ (v : Fin n) (b : Bool) (hvnone : ρ v = none),
                let onFirst := myopicRun cnf M (assignSet ρ v b) ((v, b) :: hist) queried'
                (if onFirst.result then DPLLSatTree.branchFirst v b onFirst
                 else DPLLSatTree.branchBoth v b onFirst
                   (myopicRun cnf M (assignSet ρ v (!b)) ((v, !b) :: hist) queried')).isValid
                  cnf ρ = true := by
              intro v b hvnone
              have hdecF : unassignedCount (assignSet ρ v b) < k := by
                rw [← huc]; exact unassignedCount_assignSet_lt b hvnone
              have hdecS : unassignedCount (assignSet ρ v (!b)) < k := by
                rw [← huc]; exact unassignedCount_assignSet_lt (!b) hvnone
              have hvF := ih _ hdecF (assignSet ρ v b) ((v, b) :: hist) queried' rfl
              have hvS := ih _ hdecS (assignSet ρ v (!b)) ((v, !b) :: hist) queried' rfl
              dsimp only
              cases hres : (myopicRun cnf M (assignSet ρ v b) ((v, b) :: hist) queried').result
              · simp only [Bool.false_eq_true, ↓reduceIte, DPLLSatTree.isValid, Bool.and_eq_true,
                  Option.isNone_iff_eq_none, Bool.not_eq_true']
                exact ⟨⟨⟨hvnone, hres⟩, hvF⟩, hvS⟩
              · simp only [↓reduceIte, DPLLSatTree.isValid, Bool.and_eq_true,
                  Option.isNone_iff_eq_none]
                exact ⟨⟨hvnone, hres⟩, hvF⟩
            have hfb_valid :
                (match hfb : firstUnassignedVar ρ with
                  | none => DPLLSatTree.sat (extendDefault ρ)
                  | some v =>
                      let onFirst := myopicRun cnf M (assignSet ρ v false) ((v, false) :: hist) queried'
                      if onFirst.result then DPLLSatTree.branchFirst v false onFirst
                      else DPLLSatTree.branchBoth v false onFirst
                        (myopicRun cnf M (assignSet ρ v true) ((v, true) :: hist) queried')).isValid
                  cnf ρ = true := by
              cases hfb : firstUnassignedVar ρ with
              | some v => exact hbranch_valid v false (firstUnassignedVar_isNone hfb)
              | none =>
                  exfalso
                  obtain ⟨v, hv⟩ := exists_unassigned_of_unfinished hsat_f
                    ((findFalsifiedClause_eq_none_iff cnf ρ).mp hfals)
                  dsimp only [firstUnassignedVar] at hfb
                  have hbad := List.find?_eq_none.mp hfb v (List.mem_finRange v)
                  simp [hv] at hbad
            cases (evalMyopicQuery cnf queried (M (makeMyopicView cnf ρ hist queried))).1 with
            | unitProp c l =>
                by_cases hunit : (decide (c ∈ cnf) && clauseIsUnitAt ρ c l) = true
                · simp only [hunit, ↓reduceDIte, DPLLSatTree.isValid, Bool.and_eq_true, true_and]
                  have hnone : ρ l.var = none := by
                    simp only [Bool.and_eq_true, clauseIsUnitAt, Option.isNone_iff_eq_none] at hunit
                    exact hunit.2.1.2
                  have hdec : unassignedCount (assignSet ρ l.var l.sign) < k := by
                    rw [← huc]; exact unassignedCount_assignSet_lt l.sign hnone
                  exact ih _ hdec (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist)
                    queried' rfl
                · simp only [hunit, ↓reduceDIte]
                  exact hfb_valid
            | pureLit l =>
                by_cases hpure : litIsPureIn cnf ρ l = true
                · simp only [hpure, ↓reduceDIte, DPLLSatTree.isValid, Bool.and_eq_true, true_and]
                  have hnone : ρ l.var = none := by
                    simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
                    exact hpure.1
                  have hdec : unassignedCount (assignSet ρ l.var l.sign) < k := by
                    rw [← huc]; exact unassignedCount_assignSet_lt l.sign hnone
                  exact ih _ hdec (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist)
                    queried' rfl
                · simp only [hpure, ↓reduceDIte]
                  exact hfb_valid
            | branch v b =>
                by_cases hnone : ρ v = none
                · simp only [hnone, ↓reduceDIte]
                  exact hbranch_valid v b hnone
                · simp only [hnone, ↓reduceDIte]
                  exact hfb_valid

end PNP.AHIMyopicDrunkenDPLLCore
