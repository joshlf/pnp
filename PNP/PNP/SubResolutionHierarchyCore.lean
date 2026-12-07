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
import PNP.PoolResolutionCore

/-!
# Sub-Resolution Proof-Complexity Hierarchy Core: Unit, Input, and Ordered Resolution

This module formalizes the core restricted resolution proof systems below Regular Resolution over
clausal `CNF n` formulas, strictly within `[propext, Quot.sound]` (`100%`
`Classical.choice`-free):

1. **Unit Resolution (`UnitResProof`, `unitResSystem`):** Resolution where at least one premise
   in every inference step is a unit clause (`[l]` up to literal repetition) and the conclusion is
   the exact resolvent up to literal multiplicity.
2. **Input Resolution (`InputResProof`, `inputResSystem`):** Resolution where at least one
   premise in every inference step is an input axiom clause `cIn ∈ cnf`.
   - Proves **Chang's Theorem (1970)** (`chang_unitRes_iff_inputRes`,
     `chang_unitRes_p_equiv_inputRes`): `UnitRes ≡_p InputRes` via a linear-size backward
     reconstruction (`unitRes_to_inputRes`, `≤ S` steps) and a quadratic peeling simulation
     (`inputRes_to_unitRes`, `≤ 2 * (S + 2)^2` steps).
   - Proves `InputRes ≤_p TreeRes` (`inputRes_to_treeRes`, `≤ 2 * S + 1` nodes).
3. **Ordered Resolution (`VarOrder`, `OrderedResProof`, `orderedResSystem`):** Regular
   resolution restricted to resolving variables in strictly increasing order along a global
   permutation `π : VarOrder n`.
   - Proves `UnitRes ≤_p OrderedRes` (`unitRes_to_orderedRes`), `InputRes ≤_p OrderedRes`
     (`orderedRes_p_simulates_inputRes`), `OrderedRes ≤_p RegularRes` (`orderedRes_to_regularRes`),
     Davis–Putnam minimal-literal soundness (`dpMinLit_to_orderedRes`), exact size-preserving
     duality with ordered falsified-clause Search ROBPs (`OrderedSearchROBP`,
     `orderedRes_searchROBP_equiv`), and refutational completeness (`orderedRes_complete`,
     `treeRes_complete`).
-/

namespace PNP.SubResolutionHierarchyCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems
open PNP.BussFregePHP (PSimulates cnfSize treeResSystem)
open PNP.TC0Frege (PSimulates.refl PSimulates.trans)
open PNP.RegularResAndROBP hiding treeResSystem
open PNP.PoolResolution

/-! ## Section 1: Exact Resolvents, Unit Checks, and List Helpers -/

/-- Negation of a propositional literal. -/
def negLit {n : Nat} (l : Lit n) : Lit n :=
  ⟨l.var, !l.sign⟩

/-- Negating a literal twice returns the original literal. -/
@[simp] theorem negLit_negLit {n : Nat} (l : Lit n) : negLit (negLit l) = l := by
  cases l with
  | mk v s => cases s <;> rfl

/-- Exact Boolean resolvent of `cL` (containing `⟨v, true⟩`) and `cR` (containing `⟨v, false⟩`)
on pivot `v`, deduplicated to avoid literal blowup. -/
def exactResolvent {n : Nat} (cL cR : Clause n) (v : Fin n) : Clause n :=
  dedupLits ((cL.filter (fun lt => decide (lt ≠ ⟨v, true⟩))) ++
    (cR.filter (fun lt => decide (lt ≠ ⟨v, false⟩))))

/-- Boolean check that `c` is an exact resolvent of `cL` and `cR` on pivot `v` up to literal
multiplicity and order. -/
def exactResValid {n : Nat} (cL cR : Clause n) (v : Fin n) (c : Clause n) : Bool :=
  decide (⟨v, true⟩ ∈ cL) &&
  decide (⟨v, false⟩ ∈ cR) &&
  cL.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
  cR.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c)) &&
  c.all (fun lt =>
    (decide (lt ≠ ⟨v, true⟩) && decide (lt ∈ cL)) ||
    (decide (lt ≠ ⟨v, false⟩) && decide (lt ∈ cR)))

/-- Membership characterization for `exactResolvent cL cR v`. -/
theorem mem_exactResolvent {n : Nat} (cL cR : Clause n) (v : Fin n) (lt : Lit n) :
    lt ∈ exactResolvent cL cR v ↔
      (lt ≠ ⟨v, true⟩ ∧ lt ∈ cL) ∨ (lt ≠ ⟨v, false⟩ ∧ lt ∈ cR) := by
  simp only [exactResolvent, mem_dedupLits, List.mem_append, List.mem_filter,
    decide_eq_true_eq]
  tauto

/-- `exactResolvent cL cR v` satisfies `exactResValid` whenever `⟨v, true⟩ ∈ cL` and
`⟨v, false⟩ ∈ cR`. -/
theorem exactResValid_exactResolvent {n : Nat} {cL cR : Clause n} {v : Fin n}
    (hL : ⟨v, true⟩ ∈ cL) (hR : ⟨v, false⟩ ∈ cR) :
    exactResValid cL cR v (exactResolvent cL cR v) = true := by
  simp only [exactResValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, mem_exactResolvent, ne_eq]
  refine ⟨⟨⟨⟨hL, hR⟩, ?_⟩, ?_⟩, ?_⟩
  · intro lt hlt
    by_cases he : lt = ⟨v, true⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl ⟨he, hlt⟩)
  · intro lt hlt
    by_cases he : lt = ⟨v, false⟩
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨he, hlt⟩)
  · intro lt hlt
    exact hlt

/-- Membership characterization extracted from `exactResValid cL cR v c = true`. -/
theorem exactResValid_mem_iff {n : Nat} {cL cR : Clause n} {v : Fin n} {c : Clause n}
    (hv : exactResValid cL cR v c = true) (lt : Lit n) :
    lt ∈ c ↔ (lt ≠ ⟨v, true⟩ ∧ lt ∈ cL) ∨ (lt ≠ ⟨v, false⟩ ∧ lt ∈ cR) := by
  simp only [exactResValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, ne_eq] at hv
  obtain ⟨⟨⟨⟨_, _⟩, hL⟩, hR⟩, hC⟩ := hv
  constructor
  · intro hlt
    exact hC lt hlt
  · rintro (⟨hne, hlt⟩ | ⟨hne, hlt⟩)
    · exact (hL lt hlt).elim (fun he => absurd he hne) id
    · exact (hR lt hlt).elim (fun he => absurd he hne) id

/-- `exactResValid` implies the left premise contains `⟨v, true⟩` and the right premise contains
`⟨v, false⟩`. -/
theorem exactResValid_pivots {n : Nat} {cL cR : Clause n} {v : Fin n} {c : Clause n}
    (hv : exactResValid cL cR v c = true) :
    ⟨v, true⟩ ∈ cL ∧ ⟨v, false⟩ ∈ cR := by
  simp only [exactResValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.1

/-- `exactResValid cL cR v c = true` implies `DAGResStep.isValid` for `.resolve v iL iR c`. -/
theorem exactResValid_to_dagStep {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (v : Fin n) (iL iR : Nat) (c : Clause n)
    (hiL : iL < prev.length) (hiR : iR < prev.length)
    (hv : exactResValid (prev.getD iL []) (prev.getD iR []) v c = true) :
    DAGResStep.isValid cnf prev (.resolve v iL iR c) = true := by
  simp only [exactResValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hv
  have h1 : prev[iL]? = some (prev[iL]'hiL) := List.getElem?_eq_getElem hiL
  have h2 : prev[iR]? = some (prev[iR]'hiR) := List.getElem?_eq_getElem hiR
  rw [List.getD_eq_getElem?_getD, h1, List.getD_eq_getElem?_getD, h2] at hv
  simp only [Option.getD_some] at hv
  dsimp only [DAGResStep.isValid]
  rw [h1, h2]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨hv.1.1.1.1, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩

/-- Evaluation soundness of exact resolution. -/
theorem exactResValid_eval_true {n : Nat} {cL cR : Clause n} {v : Fin n} {c : Clause n}
    (hv : exactResValid cL cR v c = true) {a : Assignment n}
    (haL : Clause.eval cL a = true) (haR : Clause.eval cR a = true) :
    Clause.eval c a = true := by
  cases hav : a v with
  | true =>
      obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff cR a).mp haR
      have hne : lt ≠ ⟨v, false⟩ := by
        intro he; subst he; simp [Lit.eval, hav] at hev
      have hmem : lt ∈ c := (exactResValid_mem_iff hv lt).mpr (Or.inr ⟨hne, hlt⟩)
      exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hmem, hev⟩
  | false =>
      obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff cL a).mp haL
      have hne : lt ≠ ⟨v, true⟩ := by
        intro he; subst he; simp [Lit.eval, hav] at hev
      have hmem : lt ∈ c := (exactResValid_mem_iff hv lt).mpr (Or.inl ⟨hne, hlt⟩)
      exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hmem, hev⟩

/-- Check whether clause `c` is a non-empty unit clause consisting solely of copies of `l`. -/
def isUnitClause {n : Nat} (c : Clause n) (l : Lit n) : Bool :=
  !c.isEmpty && c.all (fun lt => decide (lt = l))

/-- Specification of `isUnitClause c l = true`. -/
theorem isUnitClause_iff {n : Nat} {c : Clause n} {l : Lit n} :
    isUnitClause c l = true ↔ c ≠ [] ∧ ∀ lt ∈ c, lt = l := by
  cases c with
  | nil => simp [isUnitClause]
  | cons a xs =>
      simp only [isUnitClause, List.isEmpty_cons, Bool.not_false, Bool.true_and,
        List.all_eq_true, decide_eq_true_eq, ne_eq, reduceCtorEq, not_false_eq_true, true_and]

/-- Every member of a unit clause `[l]` equals `l`, and `l ∈ c`. -/
theorem isUnitClause_mem {n : Nat} {c : Clause n} {l : Lit n} (hu : isUnitClause c l = true) :
    l ∈ c ∧ ∀ lt ∈ c, lt = l := by
  obtain ⟨hne, hall⟩ := isUnitClause_iff.mp hu
  cases c with
  | nil => exact absurd rfl hne
  | cons a xs =>
      have ha : a = l := hall a List.mem_cons_self
      exact ⟨ha ▸ List.mem_cons_self, hall⟩

/-- Constructive index finder for an element in a list with `DecidableEq`. -/
def listFindIdx {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else listFindIdx x ys + 1

/-- `listFindIdx x xs` yields a valid index pointing to `x` whenever `x ∈ xs`. -/
theorem listFindIdx_spec {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → xs[listFindIdx x xs]? = some x
  | [], h => nomatch h
  | y :: ys, h => by
      dsimp only [listFindIdx]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ↓reduceIte, List.getElem?_cons_succ]
        rcases List.mem_cons.mp h with rfl | ht
        · exact absurd rfl hxy
        · exact listFindIdx_spec ht

/-- `listFindIdx x xs` is strictly less than `xs.length` when `x ∈ xs`. -/
theorem listFindIdx_lt {α : Type} [DecidableEq α] {x : α} {xs : List α} (hx : x ∈ xs) :
    listFindIdx x xs < xs.length :=
  (List.getElem?_eq_some_iff.mp (listFindIdx_spec hx)).1

/-- `getD` into `xs ++ ys` at index `< xs.length`. -/
theorem getD_append_left' {α : Type} (xs ys : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- `getD` into `xs ++ ys` at index `xs.length`. -/
theorem getD_append_self {α : Type} (xs ys : List α) (d : α) :
    (xs ++ ys).getD xs.length d = ys.getD 0 d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self]

/-- `getD` into `xs ++ ys` at index `xs.length ≤ i`. -/
theorem getD_append_right' {α : Type} (xs ys : List α) (d : α) {i : Nat}
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- `getLast` of `xs ++ [x]` is `x`. -/
theorem getLast_append_singleton {α : Type} (xs : List α) (x : α)
    (hne : xs ++ [x] ≠ []) : (xs ++ [x]).getLast hne = x := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.cons_append]
      rw [List.getLast_cons (by simp)]
      exact ih (by simp)

/-- Helper connecting `getLast? = some c` to `getLast`. -/
theorem getLast?_eq_some_iff_getLast {α : Type} {xs : List α} {c : α}
    (h : xs.getLast? = some c) :
    ∃ hne : xs ≠ [], xs.getLast hne = c := by
  cases xs with
  | nil => simp at h
  | cons a tl =>
      refine ⟨by simp, ?_⟩
      have heq := @List.getLast?_eq_some_getLast α (a :: tl) (by simp)
      rw [h] at heq
      exact (Option.some.inj heq).symm

private theorem memBool_eq_false' {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∉ xs) : memBool x xs = false := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [memBool, List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun he => hx (he ▸ List.mem_cons_self), ih fun hm => hx (List.mem_cons_of_mem _ hm)⟩

/-! ## Section 2: Unit Resolution (`UnitRes`) -/

/-- A step in a Unit Resolution derivation over `n` variables. -/
inductive UnitResStep (n : Nat) where
  -- An input axiom clause from the target CNF.
  | axiomClause (c : Clause n) : UnitResStep n
  -- Resolution of `iL` and `iR` on `v`, where at least one premise is unit on `v`.
  | unitResolve (v : Fin n) (iL iR : Nat) (c : Clause n) : UnitResStep n
  deriving DecidableEq, Repr

/-- The clause produced by a `UnitResStep`. -/
def UnitResStep.clause {n : Nat} : UnitResStep n → Clause n
  | .axiomClause c => c
  | .unitResolve _ _ _ c => c

/-- Local validity of a `UnitResStep` given previously derived clauses `prev`. -/
def UnitResStep.isValid {n : Nat} (cnf : CNF n) (prev : List (Clause n)) :
    UnitResStep n → Bool
  | .axiomClause c => decide (c ∈ cnf)
  | .unitResolve v iL iR c =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          exactResValid cL cR v c &&
          (isUnitClause cL ⟨v, true⟩ || isUnitClause cR ⟨v, false⟩)
      | _, _ => false

/-- Check validity of a sequence of `UnitResStep`s starting from accumulator `prev`. -/
def unitStepsValid {n : Nat} (cnf : CNF n) : List (Clause n) → List (UnitResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid cnf prev && unitStepsValid cnf (prev ++ [s.clause]) ss

/-- Concatenation law for `unitStepsValid`. -/
theorem unitStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s1 s2 : List (UnitResStep n)) :
    unitStepsValid cnf prev (s1 ++ s2) =
      (unitStepsValid cnf prev s1 && unitStepsValid cnf (prev ++ s1.map UnitResStep.clause) s2) := by
  induction s1 generalizing prev with
  | nil => simp [unitStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, unitStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.nil_append]

/-- Prefix monotonicity of `unitStepsValid`. -/
theorem unitStepsValid_take {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (ss : List (UnitResStep n)) (k : Nat)
    (hv : unitStepsValid cnf prev ss = true) :
    unitStepsValid cnf prev (ss.take k) = true := by
  induction k generalizing prev ss with
  | zero => simp [unitStepsValid]
  | succ k ih =>
      cases ss with
      | nil => simp [unitStepsValid]
      | cons s ss =>
          simp only [List.take_succ_cons, unitStepsValid, Bool.and_eq_true] at hv ⊢
          exact ⟨hv.1, ih (prev ++ [s.clause]) ss hv.2⟩

/-- Bundled Unit Resolution refutation of `cnf` deriving `[]` at its final step. -/
structure UnitResProof {n : Nat} (cnf : CNF n) where
  steps : List (UnitResStep n)
  valid : unitStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size (`π.steps.length`) of a `UnitResProof`. -/
def UnitResProof.size {n : Nat} {cnf : CNF n} (π : UnitResProof cnf) : Nat :=
  π.steps.length

/-- Translate a single `UnitResStep` into a `DAGResStep`. -/
def unitStepToDAG {n : Nat} : UnitResStep n → DAGResStep n
  | .axiomClause c => .axiomClause c
  | .unitResolve v iL iR c => .resolve v iL iR c

private theorem unitStepsValid_to_dag {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (Clause n)) (ss : List (UnitResStep n)),
      unitStepsValid cnf prev ss = true →
      dagStepsValid cnf prev (ss.map unitStepToDAG) = true
  | _, [], _ => rfl
  | prev, s :: ss, hv => by
      simp only [unitStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hs, hrest⟩ := hv
      have hd : (unitStepToDAG s).isValid cnf prev = true := by
        cases s with
        | axiomClause c => exact hs
        | unitResolve v iL iR c =>
            dsimp only [UnitResStep.isValid] at hs
            rcases hiL : prev[iL]? with _ | cL <;> rcases hiR : prev[iR]? with _ | cR
            · simp [hiL] at hs
            · simp [hiL] at hs
            · simp [hiL, hiR] at hs
            · simp only [hiL, hiR, Bool.and_eq_true] at hs
              have hltL : iL < prev.length := (List.getElem?_eq_some_iff.mp hiL).1
              have hltR : iR < prev.length := (List.getElem?_eq_some_iff.mp hiR).1
              have hgetL : prev.getD iL [] = cL := by
                rw [List.getD_eq_getElem?_getD, hiL, Option.getD_some]
              have hgetR : prev.getD iR [] = cR := by
                rw [List.getD_eq_getElem?_getD, hiR, Option.getD_some]
              exact exactResValid_to_dagStep cnf prev v iL iR c hltL hltR
                (hgetL ▸ hgetR ▸ hs.1)
      have hcl : (unitStepToDAG s).clause = s.clause := by cases s <;> rfl
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true, hd, hcl]
      exact ⟨trivial, unitStepsValid_to_dag cnf (prev ++ [s.clause]) ss hrest⟩

/-- Embed any `UnitResProof cnf` directly into `DAGResProof cnf` of identical size. -/
def unitRes_to_dagRes {n : Nat} {cnf : CNF n} (π : UnitResProof cnf) : DAGResProof cnf where
  steps := π.steps.map unitStepToDAG
  valid := unitStepsValid_to_dag cnf [] π.steps π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    have hne' : π.steps.map unitStepToDAG ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    rw [List.getLast_map (f := unitStepToDAG) hne']
    have hcl : ∀ s : UnitResStep n, (unitStepToDAG s).clause = s.clause := fun s => by
      cases s <;> rfl
    rw [hcl]
    exact π.last_nil

/-- Choice-free soundness of `UnitResProof`: any valid refutation certifies `cnf.Unsatisfiable`. -/
theorem unitRes_sound {n : Nat} {cnf : CNF n} (π : UnitResProof cnf) : cnf.Unsatisfiable :=
  dagRes_sound (unitRes_to_dagRes π)

/-- Word-level soundness of `UnitResProof` wired to `OptimalProofSystems.unSatWord`. -/
theorem unitRes_sound_unSatWord {n : Nat} {cnf : CNF n} (π : UnitResProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (unitRes_sound π)

/-- Unit Resolution packaged as a `CNFProofSystem`. -/
def unitResSystem : CNFProofSystem where
  Proof cnf := UnitResProof cnf
  size π := π.size
  sound π := unitRes_sound π

/-- General DAG Resolution polynomially simulates Unit Resolution. -/
theorem dagRes_p_simulates_unitRes : PSimulates dagResSystem unitResSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨unitRes_to_dagRes π, ?_⟩⟩
  show (unitRes_to_dagRes π).size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  simp only [DAGResProof.size, unitRes_to_dagRes, List.length_map, UnitResProof.size,
    Nat.pow_one, Nat.one_mul]
  omega

/-! ## Section 3: Input Resolution (`InputRes`) and Chang's Equivalence (`UnitRes ≡_p InputRes`) -/

/-- A step in an Input Resolution derivation over `n` variables. -/
inductive InputResStep (n : Nat) where
  -- An input axiom clause from the target CNF.
  | axiomClause (c : Clause n) : InputResStep n
  -- Resolution of previously derived clause `iPrev` with input clause `cIn ∈ cnf`.
  | inputResolve (v : Fin n) (iPrev : Nat) (cIn : Clause n) (leftIsPrev : Bool)
      (c : Clause n) : InputResStep n
  deriving DecidableEq, Repr

/-- The clause produced by an `InputResStep`. -/
def InputResStep.clause {n : Nat} : InputResStep n → Clause n
  | .axiomClause c => c
  | .inputResolve _ _ _ _ c => c

/-- Ordered list of pivot variables resolved in a sequence of `InputResStep`s. -/
def inputStepPivots {n : Nat} : List (InputResStep n) → List (Fin n)
  | [] => []
  | .axiomClause _ :: ss => inputStepPivots ss
  | .inputResolve v _ _ _ _ :: ss => v :: inputStepPivots ss

/-- Append law for `inputStepPivots`. -/
theorem inputStepPivots_append {n : Nat} (s1 s2 : List (InputResStep n)) :
    inputStepPivots (s1 ++ s2) = inputStepPivots s1 ++ inputStepPivots s2 := by
  induction s1 with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [inputStepPivots, ih]

/-- Local validity of an `InputResStep` against `cnf` and previously derived clauses `prev`. -/
def InputResStep.isValid {n : Nat} (cnf : CNF n) (prev : List (Clause n)) :
    InputResStep n → Bool
  | .axiomClause c => decide (c ∈ cnf)
  | .inputResolve v iPrev cIn leftIsPrev c =>
      match prev[iPrev]? with
      | none => false
      | some cPrev =>
          decide (cIn ∈ cnf) &&
          if leftIsPrev then exactResValid cPrev cIn v c else exactResValid cIn cPrev v c

/-- Check validity of a sequence of `InputResStep`s. -/
def inputStepsValid {n : Nat} (cnf : CNF n) : List (Clause n) → List (InputResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid cnf prev && inputStepsValid cnf (prev ++ [s.clause]) ss

/-- Concatenation law for `inputStepsValid`. -/
theorem inputStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s1 s2 : List (InputResStep n)) :
    inputStepsValid cnf prev (s1 ++ s2) =
      (inputStepsValid cnf prev s1 && inputStepsValid cnf (prev ++ s1.map InputResStep.clause) s2) := by
  induction s1 generalizing prev with
  | nil => simp [inputStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, inputStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.nil_append]

/-- Bundled Input Resolution refutation of `cnf` deriving `[]` at its final step. -/
structure InputResProof {n : Nat} (cnf : CNF n) where
  steps : List (InputResStep n)
  valid : inputStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size (`π.steps.length`) of an `InputResProof`. -/
def InputResProof.size {n : Nat} {cnf : CNF n} (π : InputResProof cnf) : Nat :=
  π.steps.length

private theorem inputStepsValid_eval_true {n : Nat} (cnf : CNF n) (a : Assignment n)
    (ha : CNF.eval cnf a = true) :
    ∀ (prev : List (Clause n)) (ss : List (InputResStep n)),
      (∀ c ∈ prev, Clause.eval c a = true) →
      inputStepsValid cnf prev ss = true →
      ∀ c ∈ prev ++ ss.map InputResStep.clause, Clause.eval c a = true
  | prev, [], hp, _, c, hc => by
      simp only [List.map_nil, List.append_nil] at hc
      exact hp c hc
  | prev, s :: ss, hp, hv, c, hc => by
      simp only [inputStepsValid, Bool.and_eq_true] at hv
      have hs : Clause.eval s.clause a = true := by
        cases s with
        | axiomClause cl =>
            exact (CNF.eval_eq_true_iff cnf a).mp ha cl (of_decide_eq_true hv.1)
        | inputResolve v iPrev cIn leftIsPrev cl =>
            dsimp only [InputResStep.isValid] at hv
            rcases hget : prev[iPrev]? with _ | cPrev
            · simp [hget] at hv
            · simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hv
              have hP : Clause.eval cPrev a = true := hp cPrev (List.mem_of_getElem? hget)
              have hI : Clause.eval cIn a = true :=
                (CNF.eval_eq_true_iff cnf a).mp ha cIn hv.1.1
              cases leftIsPrev
              · simp only [Bool.false_eq_true, ↓reduceIte] at hv
                exact exactResValid_eval_true hv.1.2 hI hP
              · simp only [↓reduceIte] at hv
                exact exactResValid_eval_true hv.1.2 hP hI
      have hp1 : ∀ cl ∈ prev ++ [s.clause], Clause.eval cl a = true := fun cl hcl => by
        rcases List.mem_append.mp hcl with h | h
        · exact hp cl h
        · simp only [List.mem_singleton] at h; exact h ▸ hs
      have ih := inputStepsValid_eval_true cnf a ha (prev ++ [s.clause]) ss hp1 hv.2 c
      have hc' : c ∈ (prev ++ [s.clause]) ++ ss.map InputResStep.clause := by
        simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hc
      exact ih hc'

/-- Choice-free soundness of `InputResProof`. -/
theorem inputRes_sound {n : Nat} {cnf : CNF n} (π : InputResProof cnf) : cnf.Unsatisfiable := by
  intro a
  by_contra htrue
  have ha : CNF.eval cnf a = true := Bool.eq_true_of_not_eq_false htrue
  have hall := inputStepsValid_eval_true cnf a ha [] π.steps (fun _ h => nomatch h) π.valid
  have hmem : (π.steps.getLast π.nonempty).clause ∈ [] ++ π.steps.map InputResStep.clause := by
    rw [List.nil_append]
    exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
  have hev := hall _ hmem
  rw [π.last_nil, Clause.eval_nil] at hev
  cases hev

/-- Word-level soundness of `InputResProof` wired to `OptimalProofSystems.unSatWord`. -/
theorem inputRes_sound_unSatWord {n : Nat} {cnf : CNF n} (π : InputResProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (inputRes_sound π)

/-- Input Resolution packaged as a `CNFProofSystem`. -/
def inputResSystem : CNFProofSystem where
  Proof cnf := InputResProof cnf
  size π := π.size
  sound π := inputRes_sound π

/-! ### Subsection 3.1: Compiling `InputResProof` to `TreeResProof` (`≤ 2 * S + 1` nodes) -/

private def inputStepsToTreesAux {n : Nat} :
    List (TreeResTree n) → List (InputResStep n) → List (TreeResTree n)
  | acc, [] => acc
  | acc, s :: ss =>
      let tNew : TreeResTree n :=
        match s with
        | .axiomClause c => .leaf c
        | .inputResolve v iPrev cIn leftIsPrev c =>
            let tPrev := acc.getD iPrev (.leaf [])
            let tIn := .leaf cIn
            if leftIsPrev then .resolve v c tPrev tIn else .resolve v c tIn tPrev
      inputStepsToTreesAux (acc ++ [tNew]) ss

private theorem treeRes_resolve_valid {n : Nat} {cnf : CNF n} {v : Fin n}
    {c : Clause n} {l r : TreeResTree n}
    (hl : l.isValid cnf = true) (hr : r.isValid cnf = true)
    (hex : exactResValid l.rootClause r.rootClause v c = true) :
    (TreeResTree.resolve v c l r).isValid cnf = true := by
  simp only [exactResValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hex
  simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true]
  exact ⟨⟨⟨⟨⟨hl, hr⟩, hex.1.1.1.1⟩, hex.1.1.1.2⟩, hex.1.1.2⟩, hex.1.2⟩

private theorem inputStepsToTreesAux_spec {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (Clause n)) (acc : List (TreeResTree n)) (ss : List (InputResStep n)),
      acc.length = prev.length →
      (∀ i < acc.length, (acc.getD i (.leaf [])).isValid cnf = true ∧
        (acc.getD i (.leaf [])).rootClause = prev.getD i [] ∧
        (acc.getD i (.leaf [])).size ≤ 2 * i + 1) →
      inputStepsValid cnf prev ss = true →
      let out := inputStepsToTreesAux acc ss
      out.length = prev.length + ss.length ∧
      ∀ i < out.length, (out.getD i (.leaf [])).isValid cnf = true ∧
        (out.getD i (.leaf [])).rootClause = (prev ++ ss.map InputResStep.clause).getD i [] ∧
        (out.getD i (.leaf [])).size ≤ 2 * i + 1
  | prev, acc, [], hlen, hinv, _ => by
      simp only [inputStepsToTreesAux, List.length_nil, Nat.add_zero, List.map_nil, List.append_nil]
      exact ⟨hlen, hinv⟩
  | prev, acc, s :: ss, hlen, hinv, hv => by
      simp only [inputStepsValid, Bool.and_eq_true] at hv
      let tNew : TreeResTree n :=
        match s with
        | .axiomClause c => .leaf c
        | .inputResolve v iPrev cIn leftIsPrev c =>
            let tPrev := acc.getD iPrev (.leaf [])
            let tIn := .leaf cIn
            if leftIsPrev then .resolve v c tPrev tIn else .resolve v c tIn tPrev
      have htNew : tNew.isValid cnf = true ∧ tNew.rootClause = s.clause ∧
          tNew.size ≤ 2 * acc.length + 1 := by
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hv.1
            exact ⟨decide_eq_true hc, rfl, by simp [tNew, TreeResTree.size]⟩
        | inputResolve v iPrev cIn leftIsPrev c =>
            dsimp only [InputResStep.isValid] at hv
            rcases hget : prev[iPrev]? with _ | cPrev
            · simp [hget] at hv
            · simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hv
              have hlt : iPrev < prev.length := (List.getElem?_eq_some_iff.mp hget).1
              have hi : iPrev < acc.length := hlen ▸ hlt
              obtain ⟨hvP, hrP, hszP⟩ := hinv iPrev hi
              have hPrevEq : (acc.getD iPrev (.leaf [])).rootClause = cPrev := by
                rw [hrP, List.getD_eq_getElem?_getD, hget, Option.getD_some]
              have hvIn : (TreeResTree.leaf cIn).isValid cnf = true := decide_eq_true hv.1.1
              have hres : (if leftIsPrev then exactResValid cPrev cIn v c
                  else exactResValid cIn cPrev v c) = true := hv.1.2
              cases leftIsPrev
              · simp only [Bool.false_eq_true, ↓reduceIte] at hres
                dsimp only [tNew]
                simp only [Bool.false_eq_true, ↓reduceIte, TreeResTree.rootClause,
                  TreeResTree.size]
                refine ⟨treeRes_resolve_valid hvIn hvP (by rwa [hPrevEq]), rfl, ?_⟩
                omega
              · simp only [↓reduceIte] at hres
                dsimp only [tNew]
                simp only [↓reduceIte, TreeResTree.rootClause, TreeResTree.size]
                refine ⟨treeRes_resolve_valid hvP hvIn (by rwa [hPrevEq]), rfl, ?_⟩
                omega
      have hlen1 : (acc ++ [tNew]).length = (prev ++ [s.clause]).length := by simp [hlen]
      have hinv1 : ∀ i < (acc ++ [tNew]).length,
          ((acc ++ [tNew]).getD i (.leaf [])).isValid cnf = true ∧
          ((acc ++ [tNew]).getD i (.leaf [])).rootClause = (prev ++ [s.clause]).getD i [] ∧
          ((acc ++ [tNew]).getD i (.leaf [])).size ≤ 2 * i + 1 := by
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < acc.length
        · rw [getD_append_left' acc [tNew] _ hlt, getD_append_left' prev [s.clause] [] (hlen ▸ hlt)]
          exact hinv i hlt
        · have heq : i = acc.length := by omega
          subst heq
          rw [getD_append_self acc [tNew], hlen, getD_append_self prev [s.clause]]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            ← hlen]
          exact htNew
      have ih := inputStepsToTreesAux_spec cnf (prev ++ [s.clause]) (acc ++ [tNew]) ss hlen1 hinv1 hv.2
      have hstep_eq : inputStepsToTreesAux acc (s :: ss) = inputStepsToTreesAux (acc ++ [tNew]) ss := by
        cases s <;> rfl
      rw [hstep_eq]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [ih.1, List.length_append, List.length_singleton, List.length_cons]
        omega
      · have ih_i := ih.2 i hi
        refine ⟨ih_i.1, ?_, ih_i.2.2⟩
        rw [ih_i.2.1]
        simp only [List.map_cons, List.append_assoc, List.singleton_append]

/-- Compile any `InputResProof cnf` into a `TreeResProof cnf` with size at most `2 * π.size + 1`. -/
theorem inputRes_to_treeRes {n : Nat} {cnf : CNF n} (π : InputResProof cnf) :
    ∃ t : TreeResProof cnf, t.tree.size ≤ 2 * π.size + 1 := by
  have hspec := inputStepsToTreesAux_spec cnf [] [] π.steps rfl (fun _ h => by simp at h) π.valid
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hspec
  let out := inputStepsToTreesAux [] π.steps
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast : π.steps.length - 1 < out.length := by rw [hspec.1]; omega
  obtain ⟨hv, hr, hsz⟩ := hspec.2 (π.steps.length - 1) hlast
  have hnil : (out.getD (π.steps.length - 1) (.leaf [])).rootClause = [] := by
    rw [hr, List.getD_eq_getElem?_getD]
    have hlt_map : π.steps.length - 1 < (π.steps.map InputResStep.clause).length := by simp [hpos]
    rw [List.getElem?_eq_getElem hlt_map, Option.getD_some,
      List.getElem_map, ← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  refine ⟨⟨out.getD (π.steps.length - 1) (.leaf []), hv, hnil⟩, ?_⟩
  show (out.getD (π.steps.length - 1) (.leaf [])).size ≤ 2 * π.steps.length + 1
  have : (out.getD (π.steps.length - 1) (.leaf [])).size ≤ 2 * (π.steps.length - 1) + 1 := hsz
  omega

/-- Tree-like Resolution polynomially simulates Input Resolution (`≤ 2 * S + 1`). -/
theorem treeRes_p_simulates_inputRes : PSimulates treeResSystem inputResSystem := by
  refine ⟨2, 1, fun {n cnf} π => ?_⟩
  obtain ⟨t, hsz⟩ := inputRes_to_treeRes π
  refine ⟨t, ?_⟩
  show t.tree.size ≤ 2 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one]
  omega

/-! ### Subsection 3.2: Chang (1970) `UnitRes → InputRes` (`≤ S`) -/

private def buildUnitAxList {n : Nat} (prev : List (Clause n)) (axAcc : List (Clause n)) :
    List (UnitResStep n) → List (Clause n)
  | [] => axAcc
  | s :: ss =>
      let axNew :=
        match s with
        | .axiomClause c => c
        | .unitResolve v iL iR _ =>
            let cL := prev.getD iL []
            if isUnitClause cL ⟨v, true⟩ then axAcc.getD iR [] else axAcc.getD iL []
      buildUnitAxList (prev ++ [s.clause]) (axAcc ++ [axNew]) ss

private theorem buildUnitAxList_spec {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (Clause n)) (axAcc : List (Clause n)) (ss : List (UnitResStep n)),
      axAcc.length = prev.length →
      (∀ i < prev.length, axAcc.getD i [] ∈ cnf ∧
        (∀ lt ∈ prev.getD i [], lt ∈ axAcc.getD i []) ∧
        ∀ lt ∈ axAcc.getD i [], lt ∈ prev.getD i [] ∨
          ∃ j < i, isUnitClause (prev.getD j []) (negLit lt) = true) →
      unitStepsValid cnf prev ss = true →
      let cls := prev ++ ss.map UnitResStep.clause
      let axs := buildUnitAxList prev axAcc ss
      axs.length = cls.length ∧
      ∀ i < cls.length, axs.getD i [] ∈ cnf ∧
        (∀ lt ∈ cls.getD i [], lt ∈ axs.getD i []) ∧
        ∀ lt ∈ axs.getD i [], lt ∈ cls.getD i [] ∨
          ∃ j < i, isUnitClause (cls.getD j []) (negLit lt) = true
  | prev, axAcc, [], hlen, hinv, _ => by
      simp only [buildUnitAxList, List.map_nil, List.append_nil]
      exact ⟨hlen, hinv⟩
  | prev, axAcc, s :: ss, hlen, hinv, hv => by
      simp only [unitStepsValid, Bool.and_eq_true] at hv
      let axNew :=
        match s with
        | .axiomClause c => c
        | .unitResolve v iL iR _ =>
            let cL := prev.getD iL []
            if isUnitClause cL ⟨v, true⟩ then axAcc.getD iR [] else axAcc.getD iL []
      have hNew : axNew ∈ cnf ∧ (∀ lt ∈ s.clause, lt ∈ axNew) ∧
          ∀ lt ∈ axNew, lt ∈ s.clause ∨
            ∃ j < prev.length, isUnitClause (prev.getD j []) (negLit lt) = true := by
        cases s with
        | axiomClause c =>
            exact ⟨of_decide_eq_true hv.1, fun _ h => h, fun lt hlt => Or.inl hlt⟩
        | unitResolve v iL iR c =>
            dsimp only [UnitResStep.isValid] at hv
            rcases hL? : prev[iL]? with _ | cL <;> rcases hR? : prev[iR]? with _ | cR
            · simp [hL?] at hv
            · simp [hL?] at hv
            · simp [hL?, hR?] at hv
            · simp only [hL?, hR?, Bool.and_eq_true, Bool.or_eq_true] at hv
              have hltL : iL < prev.length := (List.getElem?_eq_some_iff.mp hL?).1
              have hltR : iR < prev.length := (List.getElem?_eq_some_iff.mp hR?).1
              have hgetL : prev.getD iL [] = cL := by
                rw [List.getD_eq_getElem?_getD, hL?, Option.getD_some]
              have hgetR : prev.getD iR [] = cR := by
                rw [List.getD_eq_getElem?_getD, hR?, Option.getD_some]
              have hex : exactResValid cL cR v c = true := hv.1.1
              by_cases huL : isUnitClause cL ⟨v, true⟩ = true
              · have haxEq : axNew = axAcc.getD iR [] := by
                  simp only [axNew, hgetL, huL, ↓reduceIte]
                rw [haxEq]
                obtain ⟨haxIn, haxSup, haxLits⟩ := hinv iR hltR
                refine ⟨haxIn, ?_, fun lt hlt => ?_⟩
                · intro lt hlt
                  rcases (exactResValid_mem_iff hex lt).mp hlt with ⟨hne, hmemL⟩ | ⟨_, hmemR⟩
                  · exact absurd ((isUnitClause_mem huL).2 lt hmemL) hne
                  · exact haxSup lt (hgetR ▸ hmemR)
                · rcases haxLits lt hlt with hmemR | ⟨j, hjlt, hju⟩
                  · rw [hgetR] at hmemR
                    by_cases he : lt = ⟨v, false⟩
                    · exact Or.inr ⟨iL, hltL, by rw [hgetL, he]; exact huL⟩
                    · exact Or.inl ((exactResValid_mem_iff hex lt).mpr (Or.inr ⟨he, hmemR⟩))
                  · exact Or.inr ⟨j, Nat.lt_trans hjlt hltR, hju⟩
              · have huR : isUnitClause cR ⟨v, false⟩ = true :=
                  hv.1.2.elim (fun h => absurd h huL) id
                have haxEq : axNew = axAcc.getD iL [] := by
                  simp only [axNew, hgetL, huL, Bool.false_eq_true, ↓reduceIte]
                rw [haxEq]
                obtain ⟨haxIn, haxSup, haxLits⟩ := hinv iL hltL
                refine ⟨haxIn, ?_, fun lt hlt => ?_⟩
                · intro lt hlt
                  rcases (exactResValid_mem_iff hex lt).mp hlt with ⟨_, hmemL⟩ | ⟨hne, hmemR⟩
                  · exact haxSup lt (hgetL ▸ hmemL)
                  · exact absurd ((isUnitClause_mem huR).2 lt hmemR) hne
                · rcases haxLits lt hlt with hmemL | ⟨j, hjlt, hju⟩
                  · rw [hgetL] at hmemL
                    by_cases he : lt = ⟨v, true⟩
                    · exact Or.inr ⟨iR, hltR, by rw [hgetR, he]; exact huR⟩
                    · exact Or.inl ((exactResValid_mem_iff hex lt).mpr (Or.inl ⟨he, hmemL⟩))
                  · exact Or.inr ⟨j, Nat.lt_trans hjlt hltL, hju⟩
      have hlen1 : (axAcc ++ [axNew]).length = (prev ++ [s.clause]).length := by simp [hlen]
      have hinv1 : ∀ i < (prev ++ [s.clause]).length,
          (axAcc ++ [axNew]).getD i [] ∈ cnf ∧
          (∀ lt ∈ (prev ++ [s.clause]).getD i [], lt ∈ (axAcc ++ [axNew]).getD i []) ∧
          ∀ lt ∈ (axAcc ++ [axNew]).getD i [], lt ∈ (prev ++ [s.clause]).getD i [] ∨
            ∃ j < i, isUnitClause ((prev ++ [s.clause]).getD j []) (negLit lt) = true := by
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prev.length
        · rw [getD_append_left' axAcc [axNew] [] (hlen ▸ hlt),
            getD_append_left' prev [s.clause] [] hlt]
          obtain ⟨hc, hsup, hls⟩ := hinv i hlt
          refine ⟨hc, hsup, fun lt hltm => ?_⟩
          rcases hls lt hltm with hm | ⟨j, hj, hju⟩
          · exact Or.inl hm
          · exact Or.inr ⟨j, hj, by
              have hgd : (prev ++ [s.clause]).getD j [] = prev.getD j [] :=
                getD_append_left' prev [s.clause] [] (Nat.lt_trans hj hlt)
              rw [hgd]; exact hju⟩
        · have heq : i = prev.length := by omega
          subst heq
          rw [← hlen, getD_append_self axAcc [axNew], hlen, getD_append_self prev [s.clause]]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          refine ⟨hNew.1, hNew.2.1, fun lt hltm => ?_⟩
          rcases hNew.2.2 lt hltm with hm | ⟨j, hj, hju⟩
          · exact Or.inl hm
          · exact Or.inr ⟨j, hj, by
              have hgd : (prev ++ [s.clause]).getD j [] = prev.getD j [] :=
                getD_append_left' prev [s.clause] [] hj
              change isUnitClause ((prev ++ [s.clause]).getD j []) (negLit lt) = true
              rw [hgd]; exact hju⟩
      have ih := buildUnitAxList_spec cnf (prev ++ [s.clause]) (axAcc ++ [axNew]) ss hlen1 hinv1 hv.2
      dsimp only [buildUnitAxList]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [ih.1]
        simp only [List.map_cons, List.append_assoc, List.singleton_append]
      · have hi' : i < ((prev ++ [s.clause]) ++ ss.map UnitResStep.clause).length := by
          simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hi
        have ih_i := ih.2 i hi'
        simpa only [List.map_cons, List.append_assoc, List.singleton_append] using ih_i

/-- Extracts the unique literal of a non-empty unit clause, or `none` if not unit. -/
def unitLitOf {n : Nat} : Clause n → Option (Lit n)
  | [] => none
  | l :: xs => if xs.all (fun lt => decide (lt = l)) then some l else none

/-- Characterization of `unitLitOf c = some l`. -/
theorem unitLitOf_eq_some {n : Nat} {c : Clause n} {l : Lit n} :
    unitLitOf c = some l ↔ isUnitClause c l = true := by
  cases c with
  | nil => simp [unitLitOf, isUnitClause]
  | cons a xs =>
      dsimp only [unitLitOf, isUnitClause]
      simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_true,
        decide_eq_true_eq]
      split_ifs with h
      · constructor
        · intro he; cases he
          intro lt hlt
          rcases List.mem_cons.mp hlt with rfl | ht
          · rfl
          · exact h lt ht
        · intro hall
          exact congrArg some (hall a List.mem_cons_self)
      · constructor
        · intro he; cases he
        · intro hall
          exfalso; apply h
          intro lt hlt
          rw [hall lt (List.mem_cons_of_mem _ hlt), hall a List.mem_cons_self]

/-- Check whether literal `l` already appears as a unit clause strictly before index `k`. -/
def hasEarlierUnit {n : Nat} (cls : List (Clause n)) (k : Nat) (l : Lit n) : Bool :=
  (List.range k).any (fun j => isUnitClause (cls.getD j []) l)

/-- Characterization of `hasEarlierUnit cls k l = true`. -/
theorem hasEarlierUnit_iff {n : Nat} (cls : List (Clause n)) (k : Nat) (l : Lit n) :
    hasEarlierUnit cls k l = true ↔ ∃ j < k, isUnitClause (cls.getD j []) l = true := by
  simp only [hasEarlierUnit, List.any_eq_true, List.mem_range]

private def isConflictAt {n : Nat} (cls : List (Clause n)) (k : Nat) : Bool :=
  let c := cls.getD k []
  c.isEmpty ||
    match unitLitOf c with
    | some l => hasEarlierUnit cls k (negLit l)
    | none => false

private def findConflictAux {n : Nat} (cls : List (Clause n)) : Nat → Nat → Nat
  | i, 0 => i
  | i, fuel + 1 => if isConflictAt cls i then i else findConflictAux cls (i + 1) fuel

private theorem findConflictAux_spec {n : Nat} (cls : List (Clause n)) :
    ∀ (fuel i : Nat),
      isConflictAt cls (i + fuel) = true →
      let k := findConflictAux cls i fuel
      i ≤ k ∧ k ≤ i + fuel ∧ isConflictAt cls k = true ∧
        ∀ m, i ≤ m → m < k → isConflictAt cls m = false
  | 0, i, hc => by
      dsimp only [findConflictAux]
      rw [Nat.add_zero] at hc
      exact ⟨Nat.le_refl i, Nat.le_refl i, hc, fun _ hm1 hm2 => by omega⟩
  | fuel + 1, i, hc => by
      dsimp only [findConflictAux]
      by_cases hi : isConflictAt cls i = true
      · simp only [hi, ↓reduceIte]
        exact ⟨Nat.le_refl i, Nat.le_add_right i (fuel + 1), trivial, fun _ hm1 hm2 => by omega⟩
      · have hfc : isConflictAt cls i = false := Bool.eq_false_iff.mpr hi
        simp only [hfc, Bool.false_eq_true, ↓reduceIte]
        have hc' : isConflictAt cls ((i + 1) + fuel) = true := by
          have : (i + 1) + fuel = i + (fuel + 1) := by omega
          rwa [this]
        have hrec := findConflictAux_spec cls fuel (i + 1) hc'
        refine ⟨by omega, by omega, hrec.2.2.1, fun m hm1 hm2 => ?_⟩
        by_cases hmi : m = i
        · exact hmi ▸ hfc
        · exact hrec.2.2.2 m (by omega) hm2

private def unitBackNodupChain {n : Nat} (cls axs : List (Clause n))
    (curr : Clause n) (acc : List (InputResStep n)) :
    Nat → List (InputResStep n)
  | 0 => acc
  | k + 1 =>
      match unitLitOf (cls.getD k []) with
      | some l =>
          if !hasEarlierUnit cls k l && decide (negLit l ∈ curr) then
            let cIn := axs.getD k []
            let next := if l.sign then exactResolvent cIn curr l.var
                        else exactResolvent curr cIn l.var
            let step := InputResStep.inputResolve l.var (acc.length - 1) cIn (!l.sign) next
            unitBackNodupChain cls axs next (acc ++ [step]) k
          else
            unitBackNodupChain cls axs curr acc k
      | none => unitBackNodupChain cls axs curr acc k

private theorem unitBackNodupChain_spec {n : Nat} (cnf : CNF n) (cls axs : List (Clause n))
    (kStop : Nat) (hnoConf : ∀ m < kStop, isConflictAt cls m = false)
    (haxSpec : ∀ i < cls.length, axs.getD i [] ∈ cnf ∧
      (∀ lt ∈ cls.getD i [], lt ∈ axs.getD i []) ∧
      ∀ lt ∈ axs.getD i [], lt ∈ cls.getD i [] ∨
        ∃ j < i, isUnitClause (cls.getD j []) (negLit lt) = true) :
    ∀ (k : Nat), k ≤ kStop → k ≤ cls.length → ∀ (curr : Clause n)
      (acc : List (InputResStep n)) (hne : acc ≠ []),
      inputStepsValid cnf [] acc = true →
      (acc.getLast hne).clause = curr →
      (∀ lt ∈ curr, ∃ j < k, isUnitClause (cls.getD j []) (negLit lt) = true) →
      let out := unitBackNodupChain cls axs curr acc k
      ∃ hne' : out ≠ [],
        inputStepsValid cnf [] out = true ∧
        (out.getLast hne').clause = [] ∧
        out.length ≤ acc.length + k ∧
        ∃ suf : List (InputResStep n), out = acc ++ suf ∧
          (inputStepPivots suf).Nodup ∧
          (∀ v ∈ inputStepPivots suf,
            ∃ j < k, ∃ l : Lit n, l.var = v ∧ unitLitOf (cls.getD j []) = some l)
  | 0, _, _, curr, acc, hne, hv, hlast, hcurr => by
      have hnil : curr = [] := by
        cases curr with
        | nil => rfl
        | cons a _ => obtain ⟨j, hj, _⟩ := hcurr a List.mem_cons_self; omega
      rw [hnil] at hlast
      refine ⟨hne, hv, hlast, by simp [unitBackNodupChain], [], by simp [unitBackNodupChain],
        List.nodup_nil, fun _ h => by cases h⟩
  | k + 1, hkStop, hk, curr, acc, hne, hv, hlast, hcurr => by
      have hk_lt : k < cls.length := by omega
      have hk_stop : k < kStop := by omega
      rcases hlit : unitLitOf (cls.getD k []) with _ | l
      · have hcurr' : ∀ lt ∈ curr, ∃ j < k, isUnitClause (cls.getD j []) (negLit lt) = true := by
          intro lt hlt
          obtain ⟨j, hj, hju⟩ := hcurr lt hlt
          by_cases hjk : j = k
          · subst hjk
            have := unitLitOf_eq_some.mpr hju
            rw [this] at hlit
            cases hlit
          · exact ⟨j, by omega, hju⟩
        obtain ⟨hne', hv', hl', hlen', suf, hsuf_eq, hsuf_nd, hsuf_w⟩ :=
          unitBackNodupChain_spec cnf cls axs kStop hnoConf haxSpec k (by omega) (by omega)
            curr acc hne hv hlast hcurr'
        dsimp only [unitBackNodupChain]
        simp only [hlit]
        exact ⟨hne', hv', hl', Nat.le_trans hlen' (by omega), suf, hsuf_eq, hsuf_nd,
          fun v hv => let ⟨j, hj, l', hl'⟩ := hsuf_w v hv; ⟨j, Nat.lt_succ_of_lt hj, l', hl'⟩⟩
      · have hu_k : isUnitClause (cls.getD k []) l = true := unitLitOf_eq_some.mp hlit
        by_cases hearly : hasEarlierUnit cls k l = true
        · obtain ⟨j0, hj0, hju0⟩ := (hasEarlierUnit_iff cls k l).mp hearly
          have hcurr' : ∀ lt ∈ curr, ∃ j < k, isUnitClause (cls.getD j []) (negLit lt) = true := by
            intro lt hlt
            obtain ⟨j, hj, hju⟩ := hcurr lt hlt
            by_cases hjk : j = k
            · subst hjk
              have heq := (isUnitClause_mem hu_k).2 (negLit lt) (isUnitClause_mem hju).1
              exact ⟨j0, hj0, heq ▸ hju0⟩
            · exact ⟨j, by omega, hju⟩
          obtain ⟨hne', hv', hl', hlen', suf, hsuf_eq, hsuf_nd, hsuf_w⟩ :=
            unitBackNodupChain_spec cnf cls axs kStop hnoConf haxSpec k (by omega) (by omega)
              curr acc hne hv hlast hcurr'
          dsimp only [unitBackNodupChain]
          simp only [hlit, hearly, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hne', hv', hl', Nat.le_trans hlen' (by omega), suf, hsuf_eq, hsuf_nd,
            fun v hv => let ⟨j, hj, l', hl'⟩ := hsuf_w v hv; ⟨j, Nat.lt_succ_of_lt hj, l', hl'⟩⟩
        · have hne_early : hasEarlierUnit cls k l = false := Bool.eq_false_iff.mpr hearly
          by_cases hmem : negLit l ∈ curr
          · let cIn := axs.getD k []
            let next := if l.sign then exactResolvent cIn curr l.var
                        else exactResolvent curr cIn l.var
            let step := InputResStep.inputResolve l.var (acc.length - 1) cIn (!l.sign) next
            obtain ⟨hcIn, haxSup, haxLits⟩ := haxSpec k hk_lt
            have hl_in_cIn : l ∈ cIn := haxSup l (isUnitClause_mem hu_k).1
            have hex : (if !l.sign then exactResValid curr cIn l.var next
                else exactResValid cIn curr l.var next) = true := by
              cases hls : l.sign
              · have hl' : l = ⟨l.var, false⟩ := by cases l; simp_all
                have hnl : negLit l = ⟨l.var, true⟩ := by simp [negLit, hls]
                simp only [hls, Bool.false_eq_true, ↓reduceIte, Bool.not_false, next]
                exact exactResValid_exactResolvent (hnl ▸ hmem) (hl' ▸ hl_in_cIn)
              · have hl' : l = ⟨l.var, true⟩ := by cases l; simp_all
                have hnl : negLit l = ⟨l.var, false⟩ := by simp [negLit, hls]
                simp only [hls, Bool.not_true, Bool.false_eq_true, ↓reduceIte, next]
                exact exactResValid_exactResolvent (hl' ▸ hl_in_cIn) (hnl ▸ hmem)
            have hpos : 0 < acc.length := List.length_pos_of_ne_nil hne
            let accCls := acc.map InputResStep.clause
            have hlast_idx : accCls[acc.length - 1]? = some curr := by
              have hlt : acc.length - 1 < accCls.length := by simp [accCls, hpos]
              rw [List.getElem?_eq_getElem hlt]
              dsimp only [accCls]
              rw [List.getElem_map, ← List.getLast_eq_getElem hne]
              exact congrArg some hlast
            have hs_val : step.isValid cnf (acc.map InputResStep.clause) = true := by
              dsimp only [step, InputResStep.isValid]
              change (match accCls[acc.length - 1]? with | none => false | some cPrev => _) = true
              rw [hlast_idx]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hcIn, hex⟩
            have hv_next : inputStepsValid cnf [] (acc ++ [step]) = true := by
              rw [inputStepsValid_append, hv, Bool.true_and, List.nil_append]
              simp only [inputStepsValid, Bool.and_true]
              exact hs_val
            have hne_next : acc ++ [step] ≠ [] := by simp
            have hlast_next : ((acc ++ [step]).getLast hne_next).clause = next := by
              rw [getLast_append_singleton]; rfl
            have hcurr_next : ∀ lt ∈ next, ∃ j < k, isUnitClause (cls.getD j []) (negLit lt) = true := by
              intro lt hlt
              have hcases : (lt ≠ negLit l ∧ lt ∈ curr) ∨ (lt ≠ l ∧ lt ∈ cIn) := by
                cases hls : l.sign
                · have hl' : l = ⟨l.var, false⟩ := by cases l; simp_all
                  have hnl : negLit l = ⟨l.var, true⟩ := by simp [negLit, hls]
                  dsimp only [next] at hlt
                  simp only [hls, Bool.false_eq_true, ↓reduceIte, mem_exactResolvent] at hlt
                  rwa [hnl, hl']
                · have hl' : l = ⟨l.var, true⟩ := by cases l; simp_all
                  have hnl : negLit l = ⟨l.var, false⟩ := by simp [negLit, hls]
                  dsimp only [next] at hlt
                  simp only [hls, ↓reduceIte, mem_exactResolvent] at hlt
                  rcases hlt with h | h
                  · exact Or.inr (hl' ▸ h)
                  · exact Or.inl (hnl ▸ h)
              rcases hcases with ⟨hneL, hm⟩ | ⟨hneL, hm⟩
              · obtain ⟨j, hj, hju⟩ := hcurr lt hm
                by_cases hjk : j = k
                · subst hjk
                  exfalso
                  have heq := (isUnitClause_mem hu_k).2 (negLit lt) (isUnitClause_mem hju).1
                  apply hneL
                  calc lt = negLit (negLit lt) := (negLit_negLit lt).symm
                    _ = negLit l := congrArg negLit heq
                · exact ⟨j, by omega, hju⟩
              · rcases haxLits lt hm with hm_k | ⟨j, hj, hju⟩
                · exact absurd ((isUnitClause_mem hu_k).2 lt hm_k) hneL
                · exact ⟨j, hj, hju⟩
            obtain ⟨hne', hv', hl', hlen', suf, hsuf_eq, hsuf_nd, hsuf_w⟩ :=
              unitBackNodupChain_spec cnf cls axs kStop hnoConf haxSpec k (by omega) (by omega)
                next (acc ++ [step]) hne_next hv_next hlast_next hcurr_next
            have hlen'' :
                (unitBackNodupChain cls axs next (acc ++ [step]) k).length ≤ acc.length + (k + 1) := by
              have : (acc ++ [step]).length + k = acc.length + (k + 1) := by simp; omega
              omega
            have hnin_piv : l.var ∉ inputStepPivots suf := by
              intro hm
              obtain ⟨j, hj, l', hl'var, hju⟩ := hsuf_w l.var hm
              have hu_j : isUnitClause (cls.getD j []) l' = true := unitLitOf_eq_some.mp hju
              by_cases hsg : l'.sign = l.sign
              · have heq : l' = l := by cases l'; cases l; simp_all
                have hearly' : hasEarlierUnit cls k l = true :=
                  (hasEarlierUnit_iff cls k l).mpr ⟨j, hj, heq ▸ hu_j⟩
                rw [hne_early] at hearly'; cases hearly'
              · have heq : l' = negLit l := by
                  cases l'; cases l; simp only [negLit, Lit.mk.injEq] at hsg hl'var ⊢
                  refine ⟨hl'var, ?_⟩
                  cases ‹Bool› <;> cases ‹Bool› <;> simp_all
                have hneg_e : hasEarlierUnit cls k (negLit l) = true :=
                  (hasEarlierUnit_iff cls k (negLit l)).mpr ⟨j, hj, heq ▸ hu_j⟩
                have hconf := hnoConf k hk_stop
                dsimp only [isConflictAt] at hconf
                rw [hlit] at hconf
                simp only [Bool.or_eq_false_iff] at hconf
                have : (hasEarlierUnit cls k (negLit l)) = false := by
                  simpa using hconf.2
                rw [hneg_e] at this; cases this
            dsimp only [unitBackNodupChain]
            simp only [hlit, hne_early, Bool.not_false, decide_eq_true hmem, Bool.and_self, ↓reduceIte]
            refine ⟨hne', hv', hl', hlen'', step :: suf,
              by simpa only [List.append_assoc, List.singleton_append] using hsuf_eq, ?_, ?_⟩
            · dsimp only [inputStepPivots, step]
              exact List.nodup_cons.mpr ⟨hnin_piv, hsuf_nd⟩
            · intro v hv_in
              dsimp only [inputStepPivots, step] at hv_in
              rcases List.mem_cons.mp hv_in with rfl | htl
              · exact ⟨k, Nat.lt_succ_self k, l, rfl, hlit⟩
              · obtain ⟨j, hj, l', hl'⟩ := hsuf_w v htl
                exact ⟨j, Nat.lt_succ_of_lt hj, l', hl'⟩
          · have hcurr' : ∀ lt ∈ curr, ∃ j < k, isUnitClause (cls.getD j []) (negLit lt) = true := by
              intro lt hlt
              obtain ⟨j, hj, hju⟩ := hcurr lt hlt
              by_cases hjk : j = k
              · subst hjk
                have heq := (isUnitClause_mem hu_k).2 (negLit lt) (isUnitClause_mem hju).1
                have hlt_eq : lt = negLit l := by
                  calc lt = negLit (negLit lt) := (negLit_negLit lt).symm
                    _ = negLit l := congrArg negLit heq
                exact absurd (hlt_eq ▸ hlt) hmem
              · exact ⟨j, by omega, hju⟩
            obtain ⟨hne', hv', hl', hlen', suf, hsuf_eq, hsuf_nd, hsuf_w⟩ :=
              unitBackNodupChain_spec cnf cls axs kStop hnoConf haxSpec k (by omega) (by omega)
                curr acc hne hv hlast hcurr'
            dsimp only [unitBackNodupChain]
            simp only [hlit, hne_early, Bool.not_false, decide_eq_false hmem, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte]
            exact ⟨hne', hv', hl', Nat.le_trans hlen' (by omega), suf, hsuf_eq, hsuf_nd,
              fun v hv => let ⟨j, hj, l', hl'⟩ := hsuf_w v hv; ⟨j, Nat.lt_succ_of_lt hj, l', hl'⟩⟩

private theorem unitRes_to_nodupInputRes {n : Nat} {cnf : CNF n} (π : UnitResProof cnf) :
    ∃ ρ : InputResProof cnf, ρ.size ≤ π.size ∧ (inputStepPivots ρ.steps).Nodup := by
  have haxSpec := buildUnitAxList_spec cnf [] [] π.steps rfl (fun _ h => by simp at h) π.valid
  simp only [List.nil_append] at haxSpec
  let cls := π.steps.map UnitResStep.clause
  let axs := buildUnitAxList [] [] π.steps
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let k0 := π.steps.length - 1
  have hk0 : k0 < cls.length := by simp only [cls, List.length_map]; omega
  have hcls_nil : cls.getD k0 [] = [] := by
    simp only [cls, k0, List.getD_eq_getElem?_getD]
    have hlt : π.steps.length - 1 < (π.steps.map UnitResStep.clause).length := by simp [hpos]
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map,
      ← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  have hk0_conf : isConflictAt cls (0 + k0) = true := by
    rw [Nat.zero_add]
    dsimp only [isConflictAt]
    rw [hcls_nil]
    rfl
  let kStop := findConflictAux cls 0 k0
  have hfc := findConflictAux_spec cls k0 0 hk0_conf
  have hkStop_lt : kStop < cls.length := by omega
  obtain ⟨hc0, _, hcurr0⟩ := haxSpec.2 kStop hkStop_lt
  have hcurr0' : ∀ lt ∈ axs.getD kStop [], ∃ j < kStop, isUnitClause (cls.getD j []) (negLit lt) = true := by
    intro lt hlt
    rcases hcurr0 lt hlt with hm | hj
    · have hcf : isConflictAt cls kStop = true := hfc.2.2.1
      dsimp only [isConflictAt] at hcf
      have hne_c : (cls.getD kStop []).isEmpty = false := List.isEmpty_eq_false_iff.mpr fun h => by
        rw [h] at hm; cases hm
      simp only [hne_c, Bool.false_or] at hcf
      rcases hlit : unitLitOf (cls.getD kStop []) with _ | l0
      · rw [hlit] at hcf; cases hcf
      · rw [hlit] at hcf
        have hu0 : isUnitClause (cls.getD kStop []) l0 = true := unitLitOf_eq_some.mp hlit
        have heq : lt = l0 := (isUnitClause_mem hu0).2 lt hm
        rw [heq]
        exact (hasEarlierUnit_iff cls kStop (negLit l0)).mp hcf
    · exact hj
  let cStart := axs.getD kStop []
  let acc0 : List (InputResStep n) := [.axiomClause cStart]
  have hv0 : inputStepsValid cnf [] acc0 = true := by
    simp only [acc0, inputStepsValid, InputResStep.isValid, Bool.and_true, decide_eq_true_eq]
    exact hc0
  obtain ⟨hne, hv, hlast, hlen, suf, hsuf_eq, hsuf_nd, _⟩ :=
    unitBackNodupChain_spec cnf cls axs kStop (fun m hm => hfc.2.2.2 m (Nat.zero_le m) hm)
      haxSpec.2 kStop (Nat.le_refl kStop) (by omega) cStart acc0 (by simp [acc0]) hv0 rfl hcurr0'
  have hnd : (inputStepPivots (unitBackNodupChain cls axs cStart acc0 kStop)).Nodup := by
    rw [hsuf_eq, inputStepPivots_append]
    simpa [acc0, inputStepPivots] using hsuf_nd
  refine ⟨⟨unitBackNodupChain cls axs cStart acc0 kStop, hv, hne, hlast⟩, ?_, hnd⟩
  show (unitBackNodupChain cls axs cStart acc0 kStop).length ≤ π.steps.length
  have : (unitBackNodupChain cls axs cStart acc0 kStop).length ≤ 1 + kStop := by
    simpa [acc0] using hlen
  omega

/-- **Chang (1970, Direction 1):** Every `UnitResProof cnf` compiles to an `InputResProof cnf`
of size at most `π.size` (linear reconstruction). -/
theorem unitRes_to_inputRes {n : Nat} {cnf : CNF n} (π : UnitResProof cnf) :
    ∃ ρ : InputResProof cnf, ρ.size ≤ π.size := by
  obtain ⟨ρ, hsz, _⟩ := unitRes_to_nodupInputRes π
  exact ⟨ρ, hsz⟩

/-- Input Resolution polynomially simulates Unit Resolution (`≤ 1 * S`). -/
theorem inputRes_p_simulates_unitRes : PSimulates inputResSystem unitResSystem := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨ρ, hsz⟩ := unitRes_to_inputRes π
  refine ⟨ρ, ?_⟩
  show ρ.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-! ### Subsection 3.3: Chang (1970) `InputRes → UnitRes` (`≤ 2 * (S + 2)^2`) -/

private structure LinearInputChain (n : Nat) where
  head : Clause n
  links : List (Fin n × Bool × Clause n × Clause n)

private def linearChainToLast {n : Nat} (head : Clause n) :
    List (Fin n × Bool × Clause n × Clause n) → Clause n
  | [] => head
  | (_, _, _, out) :: rest => linearChainToLast out rest

private def linearChainValid {n : Nat} (base : List (Clause n)) (head : Clause n) :
    List (Fin n × Bool × Clause n × Clause n) → Bool
  | [] => true
  | (v, leftIsPrev, cIn, out) :: rest =>
      decide (cIn ∈ base) &&
      (if leftIsPrev then exactResValid head cIn v out else exactResValid cIn head v out) &&
      linearChainValid base out rest

private def linearChainHeadValid {n : Nat} (base : List (Clause n))
    (c : LinearInputChain n) : Bool :=
  decide (c.head ∈ base) && linearChainValid base c.head c.links

private def extractLinearChain {n : Nat} (ss : List (InputResStep n)) :
    Nat → Nat → LinearInputChain n
  | 0, _ => ⟨[], []⟩
  | fuel + 1, idx =>
      match ss[idx]? with
      | some (.axiomClause c) => ⟨c, []⟩
      | some (.inputResolve v iPrev cIn leftIsPrev out) =>
          let prevChain := extractLinearChain ss fuel iPrev
          ⟨prevChain.head, prevChain.links ++ [(v, leftIsPrev, cIn, out)]⟩
      | none => ⟨[], []⟩

private theorem linearChainValid_snoc {n : Nat} (base : List (Clause n)) (h : Clause n)
    (links : List (Fin n × Bool × Clause n × Clause n))
    (v : Fin n) (leftIsPrev : Bool) (cIn out : Clause n) :
    linearChainValid base h (links ++ [(v, leftIsPrev, cIn, out)]) =
      (linearChainValid base h links &&
       (decide (cIn ∈ base) &&
        if leftIsPrev then exactResValid (linearChainToLast h links) cIn v out
        else exactResValid cIn (linearChainToLast h links) v out)) := by
  induction links generalizing h with
  | nil => simp [linearChainValid, linearChainToLast]
  | cons x xs ih =>
      rcases x with ⟨v0, lp0, cIn0, out0⟩
      simp only [List.cons_append, linearChainValid, linearChainToLast, ih, Bool.and_assoc]

private theorem linearChainToLast_snoc {n : Nat} (h : Clause n)
    (links : List (Fin n × Bool × Clause n × Clause n))
    (x : Fin n × Bool × Clause n × Clause n) :
    linearChainToLast h (links ++ [x]) = x.2.2.2 := by
  induction links generalizing h with
  | nil => simp [linearChainToLast]
  | cons y ys ih => simp only [List.cons_append, linearChainToLast, ih]

private theorem linearChainValid_mono {n : Nat} {b1 b2 : List (Clause n)}
    (hsub : ∀ c ∈ b1, c ∈ b2) (h : Clause n)
    (links : List (Fin n × Bool × Clause n × Clause n))
    (hv : linearChainValid b1 h links = true) :
    linearChainValid b2 h links = true := by
  induction links generalizing h with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨v, lp, cIn, out⟩
      simp only [linearChainValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨⟨hsub cIn hv.1.1, hv.1.2⟩, ih out hv.2⟩

private theorem linearChainHeadValid_mono {n : Nat} {b1 b2 : List (Clause n)}
    (hsub : ∀ c ∈ b1, c ∈ b2) (ch : LinearInputChain n)
    (hv : linearChainHeadValid b1 ch = true) :
    linearChainHeadValid b2 ch = true := by
  simp only [linearChainHeadValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
  exact ⟨hsub ch.head hv.1, linearChainValid_mono hsub ch.head ch.links hv.2⟩

private theorem extractLinearChain_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (InputResStep n)) (idx fuel : Nat),
      inputStepsValid cnf [] ss = true →
      (hlt : idx < ss.length) →
      idx < fuel →
      let ch := extractLinearChain ss fuel idx
      linearChainHeadValid cnf ch = true ∧
      linearChainToLast ch.head ch.links = (ss[idx]'hlt).clause ∧
      ch.links.length ≤ idx := by
  intro ss idx fuel hv hlt hfuel
  have handleStep : ∀ k, (hk : k < ss.length) →
      (ss[k]'hk).isValid cnf ((ss.take k).map InputResStep.clause) = true := by
    intro k hk
    have hsplit : ss = ss.take k ++ ss.drop k := (List.take_append_drop k ss).symm
    have hval := hv
    rw [hsplit, inputStepsValid_append, List.nil_append, Bool.and_eq_true] at hval
    rcases hdrop : ss.drop k with _ | ⟨s0, srest⟩
    · have : (ss.drop k).length = 0 := by rw [hdrop]; rfl
      rw [List.length_drop] at this; omega
    · have hs0 : s0 = ss[k]'hk := by
        have := congrArg List.head? hdrop
        rw [List.head?_drop, List.getElem?_eq_getElem hk] at this
        cases this; rfl
      have hd := hval.2
      rw [hdrop, inputStepsValid, Bool.and_eq_true, hs0] at hd
      exact hd.1
  induction fuel generalizing idx with
  | zero => omega
  | succ fuel ih =>
      dsimp only [extractLinearChain]
      rw [List.getElem?_eq_getElem hlt]
      have hk := handleStep idx hlt
      cases hs : ss[idx] with
      | axiomClause c =>
          dsimp only [InputResStep.isValid, InputResStep.clause] at hk ⊢
          rw [hs] at hk
          refine ⟨?_, rfl, Nat.zero_le _⟩
          simp [linearChainHeadValid, linearChainValid, hk]
      | inputResolve v iPrev cIn leftIsPrev out =>
          dsimp only [InputResStep.isValid] at hk
          rw [hs] at hk
          let takeCls := (ss.take idx).map InputResStep.clause
          change (match takeCls[iPrev]? with | none => false | some cPrev => _) = true at hk
          rcases hget : takeCls[iPrev]? with _ | cPrev
          · simp [hget] at hk
          · obtain ⟨hiPrev_lt, hcPrev_raw⟩ := List.getElem?_eq_some_iff.mp hget
            have hiPrev : iPrev < idx := by
              dsimp only [takeCls] at hiPrev_lt
              rw [List.length_map, List.length_take] at hiPrev_lt
              omega
            have hcPrev_eq : cPrev = (ss[iPrev]'(by omega)).clause := by
              dsimp only [takeCls] at hcPrev_raw
              rw [List.getElem_map, List.getElem_take] at hcPrev_raw
              exact hcPrev_raw.symm
            have ihPrev := ih iPrev (by omega) (by omega)
            rw [hget] at hk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
            refine ⟨?_, ?_, ?_⟩
            · simp only [linearChainHeadValid, Bool.and_eq_true, decide_eq_true_eq] at ihPrev ⊢
              rw [linearChainValid_snoc, ihPrev.1.2, ihPrev.2.1, ← hcPrev_eq]
              simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨ihPrev.1.1, hk.1, hk.2⟩
            · rw [linearChainToLast_snoc]; rfl
            · rw [List.length_append, List.length_singleton]; omega

private def stripLitClause {n : Nat} (l : Lit n) (c : Clause n) : Clause n :=
  if l ∈ c then
    exactResolvent (if l.sign then c else [negLit l]) (if l.sign then [negLit l] else c) l.var
  else c

private theorem mem_stripLitClause {n : Nat} (l : Lit n) (c : Clause n) (lt : Lit n) :
    lt ∈ stripLitClause l c ↔ (lt ≠ l ∧ lt ∈ c) := by
  dsimp only [stripLitClause]
  by_cases hm : l ∈ c
  · simp only [hm, ↓reduceIte]
    rcases l with ⟨lv, false | true⟩
    · simp only [negLit, Bool.not_false, ↓reduceIte, Bool.false_eq_true, mem_exactResolvent,
        List.mem_singleton, ne_eq]
      constructor
      · rintro (⟨hne, heq⟩ | ⟨hne, hm'⟩)
        · exact absurd heq hne
        · exact ⟨hne, hm'⟩
      · rintro ⟨hne, hm'⟩
        exact Or.inr ⟨hne, hm'⟩
    · simp only [negLit, Bool.not_true, ↓reduceIte, mem_exactResolvent,
        List.mem_singleton, ne_eq]
      constructor
      · rintro (⟨hne, hm'⟩ | ⟨hne, heq⟩)
        · exact ⟨hne, hm'⟩
        · exact absurd heq hne
      · rintro ⟨hne, hm'⟩
        exact Or.inl ⟨hne, hm'⟩
  · simp only [hm, ↓reduceIte]
    constructor
    · intro hlt; exact ⟨fun he => hm (he ▸ hlt), hlt⟩
    · rintro ⟨_, hlt⟩; exact hlt

private theorem stripLitClause_eq_self {n : Nat} {l : Lit n} {c : Clause n} (h : l ∉ c) :
    stripLitClause l c = c := by
  simp only [stripLitClause, h, ↓reduceIte]

private theorem stripLitClause_unit_nil {n : Nat} {l : Lit n} {c : Clause n}
    (hu : isUnitClause c l = true) :
    stripLitClause l c = [] := by
  cases hcs : stripLitClause l c with
  | nil => rfl
  | cons a xs =>
      exfalso
      have hm : a ∈ stripLitClause l c := by rw [hcs]; exact List.mem_cons_self
      obtain ⟨hne, ha⟩ := (mem_stripLitClause l c a).mp hm
      exact hne ((isUnitClause_mem hu).2 a ha)

private def unitResolveWithUnit {n : Nat} (l : Lit n) (idxNeg idxC : Nat) (c : Clause n) :
    UnitResStep n :=
  if l.sign then .unitResolve l.var idxC idxNeg (stripLitClause l c)
  else .unitResolve l.var idxNeg idxC (stripLitClause l c)

private theorem unitResolveWithUnit_valid {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (l : Lit n) (idxNeg idxC : Nat) (c cNeg : Clause n)
    (huNeg : isUnitClause cNeg (negLit l) = true)
    (hNeg : prev[idxNeg]? = some cNeg) (hC : prev[idxC]? = some c) (hl : l ∈ c) :
    (unitResolveWithUnit l idxNeg idxC c).isValid cnf prev = true ∧
    (unitResolveWithUnit l idxNeg idxC c).clause = stripLitClause l c := by
  dsimp only [unitResolveWithUnit]
  obtain ⟨hmNeg, hallNeg⟩ := isUnitClause_mem huNeg
  rcases l with ⟨lv, false | true⟩
  · simp only [negLit, Bool.not_false, Bool.false_eq_true, ↓reduceIte, UnitResStep.isValid,
      UnitResStep.clause] at hmNeg hallNeg ⊢
    rw [hNeg, hC]
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨?_, Or.inl huNeg⟩, trivial⟩
    simp only [exactResValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, mem_stripLitClause, ne_eq]
    refine ⟨⟨⟨⟨hmNeg, hl⟩, ?_⟩, ?_⟩, ?_⟩
    · intro lt hlt; exact Or.inl (hallNeg lt hlt)
    · intro lt hlt
      by_cases he : lt = ⟨lv, false⟩
      · exact Or.inl he
      · exact Or.inr ⟨he, hlt⟩
    · rintro lt ⟨hne, hmem⟩
      exact Or.inr ⟨hne, hmem⟩
  · simp only [negLit, Bool.not_true, ↓reduceIte, UnitResStep.isValid,
      UnitResStep.clause] at hmNeg hallNeg ⊢
    rw [hC, hNeg]
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨?_, Or.inr huNeg⟩, trivial⟩
    simp only [exactResValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, mem_stripLitClause, ne_eq]
    refine ⟨⟨⟨⟨hl, hmNeg⟩, ?_⟩, ?_⟩, ?_⟩
    · intro lt hlt
      by_cases he : lt = ⟨lv, true⟩
      · exact Or.inl he
      · exact Or.inr ⟨he, hlt⟩
    · intro lt hlt; exact Or.inl (hallNeg lt hlt)
    · rintro lt ⟨hne, hmem⟩
      exact Or.inl ⟨hne, hmem⟩

private theorem exactResolvent_mem_stripLit_sub {n : Nat} {dInit cIn out d' cS : Clause n}
    {v : Fin n} {lp : Bool} {l : Lit n}
    (hexLast : (if lp = true then exactResValid dInit cIn v out else exactResValid cIn dInit v out) = true)
    (hs1 : ∀ lt ∈ d', lt ≠ l ∧ lt ∈ dInit)
    (hs2 : ∀ lt ∈ cS, lt ≠ negLit ⟨v, lp⟩ → lt ≠ l ∧ lt ∈ cIn) :
    ∀ lt ∈ (if lp then exactResolvent d' cS v else exactResolvent cS d' v),
      lt ∈ stripLitClause l out := by
  intro lt hlt
  let pivD : Lit n := ⟨v, lp⟩
  have hsplit : (lt ≠ pivD ∧ lt ∈ d') ∨ (lt ≠ negLit pivD ∧ lt ∈ cS) := by
    cases hlp : lp
    · simp only [hlp, Bool.false_eq_true, ↓reduceIte, mem_exactResolvent] at hlt
      rcases hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by simpa [negLit, pivD, hlp] using h1, h2⟩
      · exact Or.inl ⟨by simpa [pivD, hlp] using h1, h2⟩
    · simp only [hlp, ↓reduceIte, mem_exactResolvent] at hlt
      rcases hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simpa [pivD, hlp] using h1, h2⟩
      · exact Or.inr ⟨by simpa [negLit, pivD, hlp] using h1, h2⟩
  rw [mem_stripLitClause]
  rcases hsplit with ⟨hne_p, hm_d'⟩ | ⟨hne_np, hm_cS⟩
  · obtain ⟨hne_l, hm_d⟩ := hs1 lt hm_d'
    refine ⟨hne_l, ?_⟩
    cases hlp : lp
    · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hexLast
      exact (exactResValid_mem_iff hexLast lt).mpr (Or.inr ⟨by simpa [pivD, hlp] using hne_p, hm_d⟩)
    · simp only [hlp, ↓reduceIte] at hexLast
      exact (exactResValid_mem_iff hexLast lt).mpr (Or.inl ⟨by simpa [pivD, hlp] using hne_p, hm_d⟩)
  · obtain ⟨hne_l, hm_cIn⟩ := hs2 lt hm_cS hne_np
    refine ⟨hne_l, ?_⟩
    cases hlp : lp
    · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hexLast
      exact (exactResValid_mem_iff hexLast lt).mpr (Or.inl ⟨by simpa [negLit, pivD, hlp] using hne_np, hm_cIn⟩)
    · simp only [hlp, ↓reduceIte] at hexLast
      exact (exactResValid_mem_iff hexLast lt).mpr (Or.inr ⟨by simpa [negLit, pivD, hlp] using hne_np, hm_cIn⟩)

private theorem unit_peel_links {n : Nat} (cnf : CNF n) (l : Lit n) (cNeg : Clause n)
    (huNeg : isUnitClause cNeg (negLit l) = true) :
    ∀ (k : Nat) (prev : List (Clause n)) (head : Clause n)
      (links : List (Fin n × Bool × Clause n × Clause n)),
      cNeg ∈ prev →
      links.length = k →
      linearChainHeadValid prev ⟨head, links⟩ = true →
      ∃ (ext : List (UnitResStep n)) (head' : Clause n)
        (links' : List (Fin n × Bool × Clause n × Clause n)),
        unitStepsValid cnf prev ext = true ∧
        ext.length ≤ k + 1 ∧
        linearChainHeadValid (prev ++ ext.map UnitResStep.clause) ⟨head', links'⟩ = true ∧
        links'.length ≤ k ∧
        ∀ lt ∈ linearChainToLast head' links',
          lt ∈ stripLitClause l (linearChainToLast head links) := by
  intro k
  induction k with
  | zero =>
      intro prev head links hcNeg hlen hval
      cases links with
      | cons _ _ => simp at hlen
      | nil =>
          simp only [linearChainToLast]
          simp only [linearChainHeadValid, linearChainValid, Bool.and_true] at hval
          have hval' : head ∈ prev := of_decide_eq_true hval
          by_cases hhm : l ∈ head
          · let step := unitResolveWithUnit l (listFindIdx cNeg prev) (listFindIdx head prev) head
            have hstep := unitResolveWithUnit_valid cnf prev l (listFindIdx cNeg prev)
              (listFindIdx head prev) head cNeg huNeg (listFindIdx_spec hcNeg)
              (listFindIdx_spec hval') hhm
            have hstep_val : step.isValid cnf prev = true := hstep.1
            refine ⟨[step], stripLitClause l head, [], ?_, Nat.le_refl 1, ?_, Nat.zero_le 0,
              fun _ h => h⟩
            · simp only [unitStepsValid, hstep_val, Bool.and_true]
            · simp only [linearChainHeadValid, linearChainValid, List.map_singleton,
                Bool.and_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
              exact Or.inr hstep.2.symm
          · refine ⟨[], head, [], rfl, Nat.zero_le 1, ?_, Nat.zero_le 0, fun lt hlt => ?_⟩
            · simpa [linearChainHeadValid, linearChainValid] using hval'
            · rwa [stripLitClause_eq_self hhm]
  | succ k ih =>
      intro prev head links hcNeg hlen hval
      cases hsplit : links.reverse with
      | nil =>
          have : links = [] := List.reverse_eq_nil_iff.mp hsplit
          rw [this] at hlen; simp at hlen
      | cons last revInit =>
          let init := revInit.reverse
          have hlinks : links = init ++ [last] := by
            have := congrArg List.reverse hsplit
            simpa [init] using this
          rcases last with ⟨v, lp, cIn, out⟩
          have hlen_init : init.length = k := by
            have := congrArg List.length hlinks
            rw [List.length_append, List.length_singleton] at this
            omega
          rw [hlinks] at hval ⊢
          rw [linearChainToLast_snoc]
          simp only [linearChainHeadValid, Bool.and_eq_true] at hval
          have hHead : head ∈ prev := of_decide_eq_true hval.1
          have hLinksVal : linearChainValid prev head (init ++ [(v, lp, cIn, out)]) = true := hval.2
          rw [linearChainValid_snoc] at hLinksVal
          simp only [Bool.and_eq_true] at hLinksVal
          have hValInit : linearChainValid prev head init = true := hLinksVal.1
          have hcIn : cIn ∈ prev := of_decide_eq_true hLinksVal.2.1
          have hexLast : (if lp = true then exactResValid (linearChainToLast head init) cIn v out
              else exactResValid cIn (linearChainToLast head init) v out) = true := hLinksVal.2.2
          let dInit := linearChainToLast head init
          have hchPre : linearChainHeadValid prev ⟨head, init⟩ = true := by
            simp only [linearChainHeadValid, Bool.and_eq_true, decide_eq_true hHead, hValInit]
            exact ⟨trivial, trivial⟩
          obtain ⟨ext1, head', init', hv1, hlen1, hch1, hlen_init', hsub_dInit⟩ :=
            ih prev head init hcNeg hlen_init hchPre
          let d' := linearChainToLast head' init'
          let prev1 := prev ++ ext1.map UnitResStep.clause
          have hsub1 : ∀ c ∈ prev, c ∈ prev1 := fun _ hc => List.mem_append_left _ hc
          let pivD : Lit n := ⟨v, lp⟩
          by_cases hpiv_d : pivD ∈ d'
          · have hne_l_piv : l ≠ pivD := fun heq => by
              have hmem_l : l ∈ stripLitClause l dInit := hsub_dInit l (heq ▸ hpiv_d)
              exact absurd rfl ((mem_stripLitClause l dInit l).mp hmem_l).1
            have hpiv_both : (if lp = true then (⟨v, true⟩ ∈ dInit ∧ ⟨v, false⟩ ∈ cIn)
                else (⟨v, true⟩ ∈ cIn ∧ ⟨v, false⟩ ∈ dInit)) := by
              cases hlp : lp
              · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hexLast ⊢
                exact exactResValid_pivots hexLast
              · simp only [hlp, ↓reduceIte] at hexLast ⊢
                exact exactResValid_pivots hexLast
            by_cases hv_eq : l.var = v
            · have hl_neg : l = negLit pivD := by
                rcases l with ⟨lv, false | true⟩
                · dsimp only at hv_eq; subst hv_eq
                  rcases lp with _ | _
                  · exact absurd rfl hne_l_piv
                  · rfl
                · dsimp only at hv_eq; subst hv_eq
                  rcases lp with _ | _
                  · rfl
                  · exact absurd rfl hne_l_piv
              let out' := if lp then exactResolvent d' cIn v else exactResolvent cIn d' v
              have hex' : (if lp = true then exactResValid d' cIn v out'
                  else exactResValid cIn d' v out') = true := by
                cases hlp : lp
                · have hpiv_d' : ⟨v, false⟩ ∈ d' := by simpa [pivD, hlp] using hpiv_d
                  simp only [hlp, Bool.false_eq_true, ↓reduceIte, out'] at hpiv_both ⊢
                  exact exactResValid_exactResolvent hpiv_both.1 hpiv_d'
                · have hpiv_d' : ⟨v, true⟩ ∈ d' := by simpa [pivD, hlp] using hpiv_d
                  simp only [hlp, ↓reduceIte, out'] at hpiv_both ⊢
                  exact exactResValid_exactResolvent hpiv_d' hpiv_both.2
              simp only [linearChainHeadValid, Bool.and_eq_true] at hch1
              refine ⟨ext1, head', init' ++ [(v, lp, cIn, out')], hv1, by omega, ?_, by simp; omega, ?_⟩
              · simp only [linearChainHeadValid, Bool.and_eq_true, linearChainValid_snoc,
                  decide_eq_true_eq]
                exact ⟨of_decide_eq_true hch1.1, hch1.2, hsub1 cIn hcIn, hex'⟩
              · rw [linearChainToLast_snoc]
                exact exactResolvent_mem_stripLit_sub hexLast
                  (fun lt hm => (mem_stripLitClause l dInit lt).mp (hsub_dInit lt hm))
                  (fun lt hm hne => ⟨hl_neg ▸ hne, hm⟩)
            · have hcNeg1 : cNeg ∈ prev1 := hsub1 cNeg hcNeg
              have hcIn1 : cIn ∈ prev1 := hsub1 cIn hcIn
              let ext2 : List (UnitResStep n) :=
                if l ∈ cIn then [unitResolveWithUnit l (listFindIdx cNeg prev1) (listFindIdx cIn prev1) cIn]
                else []
              have hv2 : unitStepsValid cnf prev1 ext2 = true := by
                by_cases hmIn : l ∈ cIn
                · simp only [ext2, hmIn, ↓reduceIte, unitStepsValid, Bool.and_true]
                  exact (unitResolveWithUnit_valid cnf prev1 l (listFindIdx cNeg prev1)
                    (listFindIdx cIn prev1) cIn cNeg huNeg (listFindIdx_spec hcNeg1)
                    (listFindIdx_spec hcIn1) hmIn).1
                · simp only [ext2, hmIn, ↓reduceIte, unitStepsValid]
              let prev2 := prev ++ (ext1 ++ ext2).map UnitResStep.clause
              have hprev2 : prev2 = prev1 ++ ext2.map UnitResStep.clause := by
                simp [prev2, prev1, List.map_append, List.append_assoc]
              have hsub12 : ∀ c ∈ prev1, c ∈ prev2 := fun _ hc => by
                rw [hprev2]; exact List.mem_append_left _ hc
              have hcIn'_mem : stripLitClause l cIn ∈ prev2 := by
                by_cases hmIn : l ∈ cIn
                · rw [hprev2]
                  have hstep := unitResolveWithUnit_valid cnf prev1 l (listFindIdx cNeg prev1)
                    (listFindIdx cIn prev1) cIn cNeg huNeg (listFindIdx_spec hcNeg1)
                    (listFindIdx_spec hcIn1) hmIn
                  simp only [ext2, hmIn, ↓reduceIte, List.map_singleton, List.mem_append,
                    List.mem_singleton]
                  exact Or.inr hstep.2.symm
                · rw [stripLitClause_eq_self hmIn]
                  exact hsub12 cIn hcIn1
              have hnp_mem : negLit pivD ∈ stripLitClause l cIn := by
                rw [mem_stripLitClause]
                refine ⟨fun he => hv_eq ?_, ?_⟩
                · have := congrArg Lit.var he
                  simpa [negLit, pivD] using this.symm
                · cases hlp : lp
                  · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hpiv_both
                    simpa [negLit, pivD, hlp] using hpiv_both.1
                  · simp only [hlp, ↓reduceIte] at hpiv_both
                    simpa [negLit, pivD, hlp] using hpiv_both.2
              let out' := if lp then exactResolvent d' (stripLitClause l cIn) v
                          else exactResolvent (stripLitClause l cIn) d' v
              have hex' : (if lp = true then exactResValid d' (stripLitClause l cIn) v out'
                  else exactResValid (stripLitClause l cIn) d' v out') = true := by
                cases hlp : lp
                · have hpiv_d' : ⟨v, false⟩ ∈ d' := by simpa [pivD, hlp] using hpiv_d
                  have hnp' : ⟨v, true⟩ ∈ stripLitClause l cIn := by
                    simpa [negLit, pivD, hlp] using hnp_mem
                  simp only [hlp, Bool.false_eq_true, ↓reduceIte, out']
                  exact exactResValid_exactResolvent hnp' hpiv_d'
                · have hpiv_d' : ⟨v, true⟩ ∈ d' := by simpa [pivD, hlp] using hpiv_d
                  have hnp' : ⟨v, false⟩ ∈ stripLitClause l cIn := by
                    simpa [negLit, pivD, hlp] using hnp_mem
                  simp only [hlp, ↓reduceIte, out']
                  exact exactResValid_exactResolvent hpiv_d' hnp'
              have hch1' := linearChainHeadValid_mono hsub12 ⟨head', init'⟩ hch1
              simp only [linearChainHeadValid, Bool.and_eq_true] at hch1'
              have hex2_len : ext2.length ≤ 1 := by
                by_cases hmIn : l ∈ cIn <;> simp [ext2, hmIn]
              refine ⟨ext1 ++ ext2, head', init' ++ [(v, lp, stripLitClause l cIn, out')],
                ?_, ?_, ?_, by simp; omega, ?_⟩
              · rw [unitStepsValid_append, hv1]; exact hv2
              · simp only [List.length_append]; omega
              · simp only [linearChainHeadValid, Bool.and_eq_true, linearChainValid_snoc,
                  decide_eq_true_eq]
                exact ⟨of_decide_eq_true hch1'.1, hch1'.2, hcIn'_mem, hex'⟩
              · rw [linearChainToLast_snoc]
                exact exactResolvent_mem_stripLit_sub hexLast
                  (fun lt hm => (mem_stripLitClause l dInit lt).mp (hsub_dInit lt hm))
                  (fun lt hm _ => (mem_stripLitClause l cIn lt).mp hm)
          · refine ⟨ext1, head', init', hv1, by omega, hch1, by omega, fun lt hlt => ?_⟩
            obtain ⟨hne_l, hm_d⟩ := (mem_stripLitClause l dInit lt).mp (hsub_dInit lt hlt)
            have hne_p : lt ≠ pivD := fun he => hpiv_d (he ▸ hlt)
            rw [mem_stripLitClause]
            refine ⟨hne_l, ?_⟩
            cases hlp : lp
            · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hexLast
              exact (exactResValid_mem_iff hexLast lt).mpr (Or.inr ⟨by simpa [pivD, hlp] using hne_p, hm_d⟩)
            · simp only [hlp, ↓reduceIte] at hexLast
              exact (exactResValid_mem_iff hexLast lt).mpr (Or.inl ⟨by simpa [pivD, hlp] using hne_p, hm_d⟩)

private theorem unit_peel_chain {n : Nat} (cnf : CNF n) :
    ∀ (m : Nat) (prev : List (Clause n)) (head : Clause n)
      (links : List (Fin n × Bool × Clause n × Clause n)),
      links.length ≤ m →
      linearChainHeadValid prev ⟨head, links⟩ = true →
      linearChainToLast head links = [] →
      ∃ ext : List (UnitResStep n),
        unitStepsValid cnf prev ext = true ∧
        ext.length ≤ (m + 1) * (m + 1) ∧
        [] ∈ (prev ++ ext.map UnitResStep.clause) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro prev head links hlen hval hlast
      cases hsplit : links.reverse with
      | nil =>
          have hnil_links : links = [] := List.reverse_eq_nil_iff.mp hsplit
          subst hnil_links
          simp only [linearChainToLast] at hlast
          simp only [linearChainHeadValid, linearChainValid, Bool.and_true] at hval
          have hval' : head ∈ prev := of_decide_eq_true hval
          rw [hlast] at hval'
          exact ⟨[], rfl, Nat.zero_le _, List.mem_append_left _ hval'⟩
      | cons last revPrefix =>
          let prefixLinks := revPrefix.reverse
          have hlinks : links = prefixLinks ++ [last] := by
            have := congrArg List.reverse hsplit
            simpa [prefixLinks] using this
          rcases last with ⟨v, lp, cIn, out⟩
          have hlen_pre : prefixLinks.length < m := by
            have := congrArg List.length hlinks
            rw [List.length_append, List.length_singleton] at this
            omega
          rw [hlinks, linearChainToLast_snoc] at hlast
          subst hlast
          rw [hlinks] at hval
          simp only [linearChainHeadValid, Bool.and_eq_true] at hval
          have hHead : head ∈ prev := of_decide_eq_true hval.1
          have hValAll := hval.2
          rw [linearChainValid_snoc] at hValAll
          simp only [Bool.and_eq_true] at hValAll
          have hValPre : linearChainValid prev head prefixLinks = true := hValAll.1
          have hcIn : cIn ∈ prev := of_decide_eq_true hValAll.2.1
          have hexLast : (if lp = true then exactResValid (linearChainToLast head prefixLinks) cIn v []
              else exactResValid cIn (linearChainToLast head prefixLinks) v []) = true := hValAll.2.2
          let pen := linearChainToLast head prefixLinks
          let l : Lit n := ⟨v, lp⟩
          have hpiv : (if lp = true then (⟨v, true⟩ ∈ pen ∧ ⟨v, false⟩ ∈ cIn)
              else (⟨v, true⟩ ∈ cIn ∧ ⟨v, false⟩ ∈ pen)) := by
            cases lp
            · simp only [Bool.false_eq_true, ↓reduceIte] at hexLast ⊢
              exact exactResValid_pivots hexLast
            · simp only [↓reduceIte] at hexLast ⊢
              exact exactResValid_pivots hexLast
          have huPen : isUnitClause pen l = true := by
            cases hlp : lp
            · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hexLast hpiv
              rw [isUnitClause_iff]
              refine ⟨(fun h => by rw [h] at hpiv; cases hpiv.2), (fun lt hlt => ?_)⟩
              by_contra hne
              have := (exactResValid_mem_iff hexLast lt).mpr (Or.inr ⟨by simpa [l, hlp] using hne, hlt⟩)
              cases this
            · simp only [hlp, ↓reduceIte] at hexLast hpiv
              rw [isUnitClause_iff]
              refine ⟨(fun h => by rw [h] at hpiv; cases hpiv.1), (fun lt hlt => ?_)⟩
              by_contra hne
              have := (exactResValid_mem_iff hexLast lt).mpr (Or.inl ⟨by simpa [l, hlp] using hne, hlt⟩)
              cases this
          have huNeg : isUnitClause cIn (negLit l) = true := by
            cases hlp : lp
            · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hexLast hpiv
              rw [isUnitClause_iff]
              refine ⟨(fun h => by rw [h] at hpiv; cases hpiv.1), (fun lt hlt => ?_)⟩
              by_contra hne
              have hne' : lt ≠ ⟨v, true⟩ := by simpa [negLit, l, hlp] using hne
              have := (exactResValid_mem_iff hexLast lt).mpr (Or.inl ⟨hne', hlt⟩)
              cases this
            · simp only [hlp, ↓reduceIte] at hexLast hpiv
              rw [isUnitClause_iff]
              refine ⟨(fun h => by rw [h] at hpiv; cases hpiv.2), (fun lt hlt => ?_)⟩
              by_contra hne
              have hne' : lt ≠ ⟨v, false⟩ := by simpa [negLit, l, hlp] using hne
              have := (exactResValid_mem_iff hexLast lt).mpr (Or.inr ⟨hne', hlt⟩)
              cases this
          have hchPre : linearChainHeadValid prev ⟨head, prefixLinks⟩ = true := by
            simp [linearChainHeadValid, hHead, hValPre]
          obtain ⟨ext1, head', links', hv1, hlen1, hch1, hlen_links', hsub_last⟩ :=
            unit_peel_links cnf l cIn huNeg prefixLinks.length prev head prefixLinks
              hcIn rfl hchPre
          have hnil' : linearChainToLast head' links' = [] := by
            cases hlast_eq : linearChainToLast head' links' with
            | nil => rfl
            | cons a _ =>
                have ha := hsub_last a (hlast_eq ▸ List.mem_cons_self)
                rw [stripLitClause_unit_nil huPen] at ha
                cases ha
          let prev1 := prev ++ ext1.map UnitResStep.clause
          have hm_pos : 0 < m := by omega
          obtain ⟨ext2, hv2, hlen2, hmem2⟩ :=
            ih (m - 1) (by omega) prev1 head' links' (by omega) hch1 hnil'
          refine ⟨ext1 ++ ext2, ?_, ?_, ?_⟩
          · rw [unitStepsValid_append, hv1]; exact hv2
          · rw [List.length_append]
            have hm1 : (m - 1 + 1) * (m - 1 + 1) = m * m := by congr 1 <;> omega
            rw [hm1] at hlen2
            calc ext1.length + ext2.length
                ≤ prefixLinks.length + 1 + m * m := Nat.add_le_add hlen1 hlen2
              _ ≤ m + m * m := by omega
              _ ≤ (m + 1) * (m + 1) := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          · simpa [prev1, List.map_append, List.append_assoc] using hmem2

private theorem linearChainValid_subset_links {n : Nat} (base : List (Clause n))
    (head : Clause n) (links : List (Fin n × Bool × Clause n × Clause n))
    (_hv : linearChainValid base head links = true) :
    ∀ {h : Clause n} {ls : List (Fin n × Bool × Clause n × Clause n)},
      (∀ x ∈ ls, x ∈ links) → linearChainValid base h ls = true →
      linearChainValid (head :: links.map (fun x => x.2.2.1)) h ls = true := by
  intro h ls hsub hls
  induction ls generalizing h with
  | nil => rfl
  | cons y ys ih =>
      rcases y with ⟨vy, lpy, cy, oy⟩
      simp only [linearChainValid, Bool.and_eq_true, decide_eq_true_eq] at hls ⊢
      refine ⟨⟨?_, hls.1.2⟩, ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) hls.2⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hsub _ List.mem_cons_self, rfl⟩)

/-- **Chang (1970, Direction 2):** Every `InputResProof cnf` compiles to a `UnitResProof cnf`
of size at most `2 * (π.size + 2)^2` (quadratic peeling simulation). -/
theorem inputRes_to_unitRes {n : Nat} {cnf : CNF n} (π : InputResProof cnf) :
    ∃ u : UnitResProof cnf, u.size ≤ 2 * (π.size + 2) ^ 2 := by
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hspec := extractLinearChain_spec cnf π.steps (π.steps.length - 1) π.steps.length
    π.valid (by omega) (by omega)
  let ch := extractLinearChain π.steps π.steps.length (π.steps.length - 1)
  have hlast_nil : linearChainToLast ch.head ch.links = [] := by
    rw [hspec.2.1, ← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  let axClauses : List (Clause n) := ch.head :: ch.links.map (fun x => x.2.2.1)
  let initSteps : List (UnitResStep n) := axClauses.map .axiomClause
  have hch_cnf := hspec.1
  simp only [linearChainHeadValid, Bool.and_eq_true, decide_eq_true_eq] at hch_cnf
  have hax_in_cnf : ∀ c ∈ axClauses, c ∈ cnf := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact hch_cnf.1
    · rw [List.mem_map] at hmem
      obtain ⟨x, hx, rfl⟩ := hmem
      have hlv : ∀ (h : Clause n) (ls : List (Fin n × Bool × Clause n × Clause n)),
          linearChainValid cnf h ls = true → ∀ y ∈ ls, y.2.2.1 ∈ cnf := by
        intro h ls hls y hy
        induction ls generalizing h with
        | nil => cases hy
        | cons z zs ihz =>
            rcases z with ⟨vz, lpz, cz, oz⟩
            simp only [linearChainValid, Bool.and_eq_true, decide_eq_true_eq] at hls
            rcases List.mem_cons.mp hy with rfl | hyt
            · exact hls.1.1
            · exact ihz oz hls.2 hyt
      exact hlv ch.head ch.links hch_cnf.2 x hx
  have hinit_val : unitStepsValid cnf [] initSteps = true := by
    have haux : ∀ (prev cs : List (Clause n)),
        (∀ c ∈ cs, c ∈ cnf) → unitStepsValid cnf prev (cs.map .axiomClause) = true := by
      intro prev cs hcs
      induction cs generalizing prev with
      | nil => rfl
      | cons c cs ih =>
          simp only [List.map_cons, unitStepsValid, UnitResStep.isValid, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨hcs c List.mem_cons_self, ih _ (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))⟩
    exact haux [] axClauses hax_in_cnf
  let initCls := initSteps.map UnitResStep.clause
  have hinit_cls : initCls = axClauses := by
    simp [initCls, initSteps, Function.comp_def, UnitResStep.clause]
  have hch_init : linearChainHeadValid initCls ch = true := by
    rw [hinit_cls]
    simp only [linearChainHeadValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨List.mem_cons_self,
      linearChainValid_subset_links cnf ch.head ch.links hch_cnf.2 (fun _ h => h) hch_cnf.2⟩
  obtain ⟨ext, hvExt, hlenExt, hmemExt⟩ :=
    unit_peel_chain cnf ch.links.length initCls ch.head ch.links (Nat.le_refl _) hch_init hlast_nil
  let allSteps := initSteps ++ ext
  have hvAll : unitStepsValid cnf [] allSteps = true := by
    rw [unitStepsValid_append, hinit_val]; exact hvExt
  have hmemNil : [] ∈ allSteps.map UnitResStep.clause := by
    simpa [allSteps, initCls, List.map_append] using hmemExt
  let kNil := listFindIdx ([] : Clause n) (allSteps.map UnitResStep.clause)
  have hkNil_lt : kNil < allSteps.length := by
    have h := listFindIdx_lt hmemNil
    rwa [List.length_map] at h
  have hkNil_eq : (allSteps[kNil]'hkNil_lt).clause = [] := by
    have h := listFindIdx_spec hmemNil
    rw [List.getElem?_eq_getElem (by simpa using hkNil_lt), List.getElem_map] at h
    exact Option.some.inj h
  let finalSteps := allSteps.take (kNil + 1)
  have hlen_f : finalSteps.length = kNil + 1 := by
    simp [finalSteps, List.length_take, Nat.min_eq_left (by omega : kNil + 1 ≤ allSteps.length)]
  have hfinal_ne : finalSteps ≠ [] := by
    intro h
    have heq := congrArg List.length h
    rw [hlen_f] at heq
    exact absurd heq (by simp)
  have hfinal_val : unitStepsValid cnf [] finalSteps = true :=
    unitStepsValid_take cnf [] allSteps (kNil + 1) hvAll
  have hfinal_last : (finalSteps.getLast hfinal_ne).clause = [] := by
    rw [List.getLast_eq_getElem hfinal_ne]
    simp only [finalSteps, hlen_f, Nat.add_sub_cancel, List.getElem_take]
    exact hkNil_eq
  refine ⟨⟨finalSteps, hfinal_val, hfinal_ne, hfinal_last⟩, ?_⟩
  show finalSteps.length ≤ 2 * (π.steps.length + 2) ^ 2
  have hf_le : finalSteps.length ≤ initSteps.length + ext.length := by
    simp only [finalSteps, allSteps, List.length_take, List.length_append]
    exact Nat.min_le_right _ _
  have hinit_le : initSteps.length = ch.links.length + 1 := by
    simp [initSteps, axClauses]
  have hch_len : ch.links.length ≤ π.steps.length - 1 := hspec.2.2
  have h1 : initSteps.length ≤ π.steps.length + 1 := by omega
  have h2 : (ch.links.length + 1) * (ch.links.length + 1) ≤ (π.steps.length + 2) ^ 2 := by
    have : ch.links.length + 1 ≤ π.steps.length + 2 := by omega
    calc (ch.links.length + 1) * (ch.links.length + 1)
        ≤ (π.steps.length + 2) * (π.steps.length + 2) := Nat.mul_le_mul this this
      _ = (π.steps.length + 2) ^ 2 := by rw [Nat.pow_two]
  have h3 : π.steps.length + 1 ≤ (π.steps.length + 2) ^ 2 := by
    calc π.steps.length + 1 ≤ π.steps.length + 2 := by omega
      _ ≤ (π.steps.length + 2) * (π.steps.length + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ = (π.steps.length + 2) ^ 2 := by rw [Nat.pow_two]
  omega

/-- Unit Resolution polynomially simulates Input Resolution (`≤ 2 * (S + 2)^2`). -/
theorem unitRes_p_simulates_inputRes : PSimulates unitResSystem inputResSystem := by
  refine ⟨2, 2, fun {n cnf} π => ?_⟩
  obtain ⟨u, hsz⟩ := inputRes_to_unitRes π
  refine ⟨u, ?_⟩
  show u.size ≤ 2 * (π.size + cnfSize cnf + n + 2) ^ 2
  have hbase : π.size + 2 ≤ π.size + cnfSize cnf + n + 2 := by omega
  exact Nat.le_trans hsz (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 2))

/-- Choice-free existence equivalence `UnitRes ↔ InputRes` on every CNF (Chang 1970). -/
theorem chang_unitRes_iff_inputRes {n : Nat} (cnf : CNF n) :
    (∃ _ : UnitResProof cnf, True) ↔ (∃ _ : InputResProof cnf, True) :=
  ⟨fun ⟨u, _⟩ => let ⟨ρ, _⟩ := unitRes_to_inputRes u; ⟨ρ, trivial⟩,
   fun ⟨p, _⟩ => let ⟨u, _⟩ := inputRes_to_unitRes p; ⟨u, trivial⟩⟩

/-- **Chang's Theorem (1970):** `UnitRes ≡_p InputRes`. -/
theorem chang_unitRes_p_equiv_inputRes :
    PSimulates unitResSystem inputResSystem ∧ PSimulates inputResSystem unitResSystem :=
  ⟨unitRes_p_simulates_inputRes, inputRes_p_simulates_unitRes⟩

/-! ## Section 4: Ordered Resolution (`VarOrder`, `OrderedResProof`), ROBP Duality, & Completeness -/

/-- A total variable ordering over `Fin n`, represented constructively as an explicit bijection. -/
structure VarOrder (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ k, toFun (invFun k) = k

/-- Identity variable order (`0 < 1 < ... < n - 1`). -/
def VarOrder.id (n : Nat) : VarOrder n where
  toFun := fun v => v
  invFun := fun k => k
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Reverse variable order (`k ↦ n - 1 - k`), exchanging resolution order and ROBP query order. -/
def VarOrder.reverse {n : Nat} (π : VarOrder n) : VarOrder n where
  toFun := fun v => ⟨n - 1 - (π.toFun v).val, by have := (π.toFun v).isLt; omega⟩
  invFun := fun k => π.invFun ⟨n - 1 - k.val, by have := k.isLt; omega⟩
  left_inv := fun v => by
    have hlt := (π.toFun v).isLt
    have hsub : n - 1 - (n - 1 - (π.toFun v).val) = (π.toFun v).val := by omega
    have hfin : (⟨n - 1 - (n - 1 - (π.toFun v).val), by omega⟩ : Fin n) = π.toFun v :=
      Fin.ext hsub
    dsimp only
    rw [hfin, π.left_inv]
  right_inv := fun k => by
    have hlt := k.isLt
    apply Fin.ext
    dsimp only
    rw [π.right_inv]
    dsimp only
    omega

/-- Strict order comparison under `π` (`u < v` in order `π`). -/
theorem VarOrder.reverse_lt_iff {n : Nat} (π : VarOrder n) (u v : Fin n) :
    (π.reverse.toFun u).val < (π.reverse.toFun v).val ↔ (π.toFun v).val < (π.toFun u).val := by
  have hu := (π.toFun u).isLt
  have hv := (π.toFun v).isLt
  dsimp only [VarOrder.reverse]
  omega

/-- Reversing twice restores the same forward mapping. -/
theorem VarOrder.reverse_reverse_toFun {n : Nat} (π : VarOrder n) (v : Fin n) :
    π.reverse.reverse.toFun v = π.toFun v := by
  have hv := (π.toFun v).isLt
  apply Fin.ext
  dsimp only [VarOrder.reverse]
  omega

/-- Constructive `VarOrder n` placing a duplicate-free prefix list `xs` at positions
`0, 1, ..., xs.length - 1`, followed by all remaining variables. -/
def varOrderOfNodupList {n : Nat} (xs : List (Fin n)) (hnodup : xs.Nodup) : VarOrder n :=
  let rest := (List.finRange n).filter (fun v => decide (v ∉ xs))
  let full := xs ++ rest
  have hrest_nd : rest.Nodup := (List.nodup_finRange n).filter _
  have hdisj : ∀ a, a ∈ xs → a ∉ rest := fun a ha hr => by
    have := (List.mem_filter.mp hr).2
    simp [ha] at this
  have hfull_nd : full.Nodup := List.nodup_append.mpr ⟨hnodup, hrest_nd, fun a ha b hb he =>
    hdisj a ha (he ▸ hb)⟩
  have hmem_all : ∀ v : Fin n, v ∈ full := fun v => by
    by_cases hv : v ∈ xs
    · exact List.mem_append_left _ hv
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange v, by simp [hv]⟩)
  have hlen1 : full.length ≤ n := by
    have hsub : full ⊆ List.finRange n := fun v _ => List.mem_finRange v
    have := nodup_length_le_of_subset full (List.finRange n) hfull_nd hsub
    simpa [List.length_finRange] using this
  have hlen2 : n ≤ full.length := by
    have hsub : List.finRange n ⊆ full := fun v _ => hmem_all v
    have := nodup_length_le_of_subset (List.finRange n) full (List.nodup_finRange n) hsub
    simpa [List.length_finRange] using this
  have hlen_eq : full.length = n := Nat.le_antisymm hlen1 hlen2
  { toFun := fun v => ⟨listFindIdx v full, by have := listFindIdx_lt (hmem_all v); omega⟩
    invFun := fun k => full[k.val]'(by have := k.isLt; omega)
    left_inv := fun v => by
      dsimp only
      have hspec := listFindIdx_spec (hmem_all v)
      have hlt : listFindIdx v full < full.length := listFindIdx_lt (hmem_all v)
      rw [List.getElem?_eq_getElem hlt] at hspec
      exact Option.some.inj hspec
    right_inv := fun k => by
      apply Fin.ext
      dsimp only
      have hk : k.val < full.length := by rw [hlen_eq]; exact k.isLt
      have hmem : full[k.val]'hk ∈ full := List.getElem_mem hk
      have hspec := listFindIdx_spec hmem
      have hlt : listFindIdx (full[k.val]'hk) full < full.length := listFindIdx_lt hmem
      rw [List.getElem?_eq_getElem hlt] at hspec
      exact (List.Nodup.getElem_inj_iff hfull_nd).mp (Option.some.inj hspec) }

private theorem listFindIdx_prefix {α : Type} [DecidableEq α] {xs ys : List α} {x : α}
    (hx : x ∈ xs) : listFindIdx x (xs ++ ys) = listFindIdx x xs := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
      dsimp only [List.cons_append, listFindIdx]
      by_cases hxa : x = a
      · simp [hxa]
      · simp only [hxa, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact absurd rfl hxa
        · rw [ih htl]

/-- Every element in `xs` receives index `< xs.length` equal to its position in `xs` under
`varOrderOfNodupList xs hnodup`. -/
theorem varOrderOfNodupList_lt_iff {n : Nat} (xs : List (Fin n)) (hnodup : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i < j) :
    ((varOrderOfNodupList xs hnodup).toFun (xs[i]'hi)).val <
      ((varOrderOfNodupList xs hnodup).toFun (xs[j]'hj)).val := by
  dsimp only [varOrderOfNodupList]
  have hmi : xs[i]'hi ∈ xs := List.getElem_mem hi
  have hmj : xs[j]'hj ∈ xs := List.getElem_mem hj
  rw [listFindIdx_prefix hmi, listFindIdx_prefix hmj]
  have hspec_i := listFindIdx_spec hmi
  have hlt_i : listFindIdx (xs[i]'hi) xs < xs.length := listFindIdx_lt hmi
  rw [List.getElem?_eq_getElem hlt_i] at hspec_i
  have heq_i : listFindIdx (xs[i]'hi) xs = i :=
    (List.Nodup.getElem_inj_iff hnodup).mp (Option.some.inj hspec_i)
  have hspec_j := listFindIdx_spec hmj
  have hlt_j : listFindIdx (xs[j]'hj) xs < xs.length := listFindIdx_lt hmj
  rw [List.getElem?_eq_getElem hlt_j] at hspec_j
  have heq_j : listFindIdx (xs[j]'hj) xs = j :=
    (List.Nodup.getElem_inj_iff hnodup).mp (Option.some.inj hspec_j)
  omega

/-- Local check that a `DAGResStep` respects variable ordering `π` against accumulated
resolved-variable sets `prevV`. -/
def dagStepOrdered {n : Nat} (π : VarOrder n) (prevV : List (List (Fin n))) :
    DAGResStep n → Bool
  | .axiomClause _ => true
  | .weaken _ _ => true
  | .resolve v iL iR _ =>
      (prevV.getD iL []).all (fun u => decide ((π.toFun u).val < (π.toFun v).val)) &&
      (prevV.getD iR []).all (fun u => decide ((π.toFun u).val < (π.toFun v).val))

/-- Sequence check that every `DAGResStep` respects variable ordering `π`. -/
def dagStepsOrdered {n : Nat} (π : VarOrder n) :
    List (List (Fin n)) → List (DAGResStep n) → Bool
  | _, [] => true
  | prevV, s :: ss =>
      dagStepOrdered π prevV s &&
      dagStepsOrdered π (prevV ++ [dagStepResolvedVars prevV s]) ss

/-- Concatenation law for `dagStepsOrdered`. -/
theorem dagStepsOrdered_append {n : Nat} (π : VarOrder n) (prevV : List (List (Fin n)))
    (s1 s2 : List (DAGResStep n)) :
    dagStepsOrdered π prevV (s1 ++ s2) =
      (dagStepsOrdered π prevV s1 && dagStepsOrdered π (dagResolvedVarsRun prevV s1) s2) := by
  induction s1 generalizing prevV with
  | nil => simp [dagStepsOrdered, dagResolvedVarsRun]
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsOrdered, dagResolvedVarsRun, ih, Bool.and_assoc]

/-- Every `π`-ordered valid sequence of DAG resolution steps is automatically regular. -/
theorem dagStepsOrdered_implies_regular {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    ∀ (prevC : List (Clause n)) (prevV : List (List (Fin n))) (ss : List (DAGResStep n)),
      prevC.length = prevV.length →
      dagStepsValid cnf prevC ss = true →
      dagStepsOrdered π prevV ss = true →
      dagStepsRegular prevV ss = true
  | _, _, [], _, _, _ => rfl
  | prevC, prevV, s :: ss, hlen, hv, ho => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [dagStepsOrdered, Bool.and_eq_true] at ho
      have hr : dagStepRegular prevV s = true := by
        cases s with
        | axiomClause _ => rfl
        | weaken idx _ =>
            dsimp only [DAGResStep.isValid] at hv
            rcases hget : prevC[idx]? with _ | c0
            · simp [hget] at hv
            · have hlt : idx < prevC.length := (List.getElem?_eq_some_iff.mp hget).1
              dsimp only [dagStepRegular]
              exact decide_eq_true (hlen ▸ hlt)
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hv
            rcases hiL : prevC[iL]? with _ | cL <;> rcases hiR : prevC[iR]? with _ | cR
            · simp [hiL] at hv
            · simp [hiL] at hv
            · simp [hiL, hiR] at hv
            · have hltL : iL < prevV.length := hlen ▸ (List.getElem?_eq_some_iff.mp hiL).1
              have hltR : iR < prevV.length := hlen ▸ (List.getElem?_eq_some_iff.mp hiR).1
              dsimp only [dagStepOrdered] at ho
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
              dsimp only [dagStepRegular]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
              have hninL : v ∉ prevV.getD iL [] := fun hm => by
                have h := ho.1.1 v hm; omega
              have hninR : v ∉ prevV.getD iR [] := fun hm => by
                have h := ho.1.2 v hm; omega
              exact ⟨⟨⟨hltL, hltR⟩, memBool_eq_false' hninL⟩, memBool_eq_false' hninR⟩
      simp only [dagStepsRegular, Bool.and_eq_true]
      exact ⟨hr, dagStepsOrdered_implies_regular π cnf (prevC ++ [s.clause])
        (prevV ++ [dagStepResolvedVars prevV s]) ss (by simp [hlen]) hv.2 ho.2⟩

/-- Bundled `π`-Ordered Resolution refutation over `cnf`. -/
structure OrderedResProof {n : Nat} (π : VarOrder n) (cnf : CNF n) extends DAGResProof cnf where
  ordered : dagStepsOrdered π [] steps = true

/-- Proof size of an `OrderedResProof`. -/
def OrderedResProof.size {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (p : OrderedResProof π cnf) : Nat :=
  p.steps.length

/-- Embed any `OrderedResProof π cnf` directly into `RegularResProof cnf` of identical size. -/
def orderedRes_to_regularRes {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (p : OrderedResProof π cnf) : RegularResProof cnf where
  toDAGResProof := p.toDAGResProof
  regular := dagStepsOrdered_implies_regular π cnf [] [] p.steps rfl p.valid p.ordered

/-- Choice-free soundness of `OrderedResProof`. -/
theorem orderedRes_sound {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (p : OrderedResProof π cnf) : cnf.Unsatisfiable :=
  dagRes_sound p.toDAGResProof

/-- Word-level soundness of `OrderedResProof`. -/
theorem orderedRes_sound_unSatWord {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (p : OrderedResProof π cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (orderedRes_sound p)

/-- Existential Ordered Resolution proof (`∃ π, OrderedResProof π cnf`). -/
abbrev OrderedResAnyProof {n : Nat} (cnf : CNF n) : Type :=
  Σ π : VarOrder n, OrderedResProof π cnf

/-- Ordered Resolution (over all variable orders) packaged as a `CNFProofSystem`. -/
def orderedResSystem : CNFProofSystem where
  Proof cnf := OrderedResAnyProof cnf
  size p := p.2.size
  sound p := orderedRes_sound p.2

/-- Regular Resolution polynomially simulates Ordered Resolution (`≤ 1 * S`). -/
theorem regularRes_p_simulates_orderedRes : PSimulates regularResSystem orderedResSystem := by
  refine ⟨1, 1, fun {n cnf} p => ⟨orderedRes_to_regularRes p.2, ?_⟩⟩
  show (orderedRes_to_regularRes p.2).size ≤ 1 * (p.2.size + cnfSize cnf + n + 2) ^ 1
  dsimp only [RegularResProof.size, orderedRes_to_regularRes, OrderedResProof.size]
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-! ### Subsection 4.1: Davis–Putnam Minimal-Literal Ordering Equivalence -/

/-- Davis–Putnam minimal-literal condition ensuring that every resolvent `c` eliminates pivot `v`
completely (`∀ lt ∈ c, (π.toFun v).val < (π.toFun lt.var).val`) and resolves on the `π`-smallest
variable of its premises. -/
def dpMinLitElimStep {n : Nat} (π : VarOrder n) (prevC : List (Clause n)) : DAGResStep n → Bool
  | .axiomClause _ => true
  | .weaken idx c =>
      match prevC[idx]? with
      | none => false
      | some c0 =>
          c0.all (fun lt => decide (lt ∈ c)) &&
          c.all (fun lt => decide (lt ∈ c0))
  | .resolve v iL iR c =>
      match prevC[iL]?, prevC[iR]? with
      | some cL, some cR =>
          exactResValid cL cR v c &&
          cL.all (fun lt => decide ((π.toFun v).val ≤ (π.toFun lt.var).val)) &&
          cR.all (fun lt => decide ((π.toFun v).val ≤ (π.toFun lt.var).val)) &&
          c.all (fun lt => decide ((π.toFun v).val < (π.toFun lt.var).val))
      | _, _ => false

/-- Check Davis–Putnam minimal-literal elimination discipline across a sequence of steps. -/
def dpMinLitElimSteps {n : Nat} (π : VarOrder n) :
    List (Clause n) → List (DAGResStep n) → Bool
  | _, [] => true
  | prevC, s :: ss =>
      dpMinLitElimStep π prevC s && dpMinLitElimSteps π (prevC ++ [s.clause]) ss

private theorem dpMinLitElimSteps_ordered_aux {n : Nat} (π : VarOrder n) :
    ∀ (prevC : List (Clause n)) (prevV : List (List (Fin n))) (ss : List (DAGResStep n)),
      prevC.length = prevV.length →
      (∀ i < prevC.length, ∀ u ∈ prevV.getD i [], ∀ lt ∈ prevC.getD i [],
        (π.toFun u).val < (π.toFun lt.var).val) →
      dpMinLitElimSteps π prevC ss = true →
      dagStepsOrdered π prevV ss = true
  | _, _, [], _, _, _ => rfl
  | prevC, prevV, s :: ss, hlen, hinv, hdp => by
      simp only [dpMinLitElimSteps, Bool.and_eq_true] at hdp
      have hs : dagStepOrdered π prevV s = true := by
        cases s with
        | axiomClause _ => rfl
        | weaken _ _ => rfl
        | resolve v iL iR c =>
            dsimp only [dpMinLitElimStep] at hdp
            rcases hiL : prevC[iL]? with _ | cL <;> rcases hiR : prevC[iR]? with _ | cR
            · simp [hiL] at hdp
            · simp [hiL] at hdp
            · simp [hiL, hiR] at hdp
            · simp only [hiL, hiR, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdp
              have hltL : iL < prevC.length := (List.getElem?_eq_some_iff.mp hiL).1
              have hltR : iR < prevC.length := (List.getElem?_eq_some_iff.mp hiR).1
              have hgetL : prevC.getD iL [] = cL := by
                rw [List.getD_eq_getElem?_getD, hiL, Option.getD_some]
              have hgetR : prevC.getD iR [] = cR := by
                rw [List.getD_eq_getElem?_getD, hiR, Option.getD_some]
              have hpiv := exactResValid_pivots hdp.1.1.1.1
              dsimp only [dagStepOrdered]
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
              exact ⟨fun u hu => hinv iL hltL u hu ⟨v, true⟩ (hgetL ▸ hpiv.1),
                fun u hu => hinv iR hltR u hu ⟨v, false⟩ (hgetR ▸ hpiv.2)⟩
      have hlen1 : (prevC ++ [s.clause]).length = (prevV ++ [dagStepResolvedVars prevV s]).length := by
        simp [hlen]
      have hinv1 : ∀ i < (prevC ++ [s.clause]).length,
          ∀ u ∈ (prevV ++ [dagStepResolvedVars prevV s]).getD i [],
          ∀ lt ∈ (prevC ++ [s.clause]).getD i [],
            (π.toFun u).val < (π.toFun lt.var).val := by
        intro i hi u hu lt hlt
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt_i : i < prevC.length
        · have hu1 := getD_append_left' prevV [dagStepResolvedVars prevV s] [] (hlen ▸ hlt_i)
          have hl1 := getD_append_left' prevC [s.clause] [] hlt_i
          rw [hu1] at hu
          rw [hl1] at hlt
          exact hinv i hlt_i u hu lt hlt
        · have heq : i = prevC.length := by omega
          subst heq
          have hu1 := getD_append_self prevV [dagStepResolvedVars prevV s] []
          have hl1 := getD_append_self prevC [s.clause] []
          rw [← hlen] at hu1
          rw [hu1] at hu
          rw [hl1] at hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hu hlt
          cases s with
          | axiomClause _ => cases hu
          | weaken idx c =>
              dsimp only [dagStepResolvedVars] at hu
              dsimp only [dpMinLitElimStep] at hdp
              rcases hi0 : prevC[idx]? with _ | c0
              · simp [hi0] at hdp
              · simp only [hi0, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdp
                have hlt0 : idx < prevC.length := (List.getElem?_eq_some_iff.mp hi0).1
                have hget0 : prevC.getD idx [] = c0 := by
                  rw [List.getD_eq_getElem?_getD, hi0, Option.getD_some]
                exact hinv idx hlt0 u hu lt (hget0 ▸ hdp.1.2 lt hlt)
          | resolve v iL iR c =>
              dsimp only [dagStepResolvedVars] at hu
              dsimp only [dpMinLitElimStep] at hdp
              rcases hiL : prevC[iL]? with _ | cL <;> rcases hiR : prevC[iR]? with _ | cR
              · simp [hiL] at hdp
              · simp [hiL] at hdp
              · simp [hiL, hiR] at hdp
              · simp only [hiL, hiR, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdp
                have hltL : iL < prevC.length := (List.getElem?_eq_some_iff.mp hiL).1
                have hltR : iR < prevC.length := (List.getElem?_eq_some_iff.mp hiR).1
                have hgetL : prevC.getD iL [] = cL := by
                  rw [List.getD_eq_getElem?_getD, hiL, Option.getD_some]
                have hgetR : prevC.getD iR [] = cR := by
                  rw [List.getD_eq_getElem?_getD, hiR, Option.getD_some]
                simp only [DAGResStep.clause] at hlt
                have hlt_gt_v : (π.toFun v).val < (π.toFun lt.var).val := hdp.1.2 lt hlt
                simp only [List.mem_cons, List.mem_append] at hu
                rcases hu with rfl | huL | huR
                · exact hlt_gt_v
                · have hpiv := exactResValid_pivots hdp.1.1.1.1
                  have huv := hinv iL hltL u huL ⟨v, true⟩ (hgetL ▸ hpiv.1)
                  exact Nat.lt_trans huv hlt_gt_v
                · have hpiv := exactResValid_pivots hdp.1.1.1.1
                  have huv := hinv iR hltR u huR ⟨v, false⟩ (hgetR ▸ hpiv.2)
                  exact Nat.lt_trans huv hlt_gt_v
      simp only [dagStepsOrdered, Bool.and_eq_true]
      exact ⟨hs, dpMinLitElimSteps_ordered_aux π (prevC ++ [s.clause])
        (prevV ++ [dagStepResolvedVars prevV s]) ss hlen1 hinv1 hdp.2⟩

/-- Any Davis–Putnam minimal-literal elimination refutation along `π` is an `OrderedResProof π cnf`. -/
def dpMinLit_to_orderedRes {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (δ : DAGResProof cnf) (hdp : dpMinLitElimSteps π [] δ.steps = true) :
    OrderedResProof π cnf where
  toDAGResProof := δ
  ordered := dpMinLitElimSteps_ordered_aux π [] [] δ.steps rfl (fun _ h => by simp at h) hdp

/-! ### Subsection 4.2: Ordered `SearchROBP` Duality (`OrderedResProof π ↔ OrderedSearchROBP π.reverse`) -/

/-- Check whether a single `ROBPNode` respects variable query order `τ` (every variable queried
strictly below a `.branch v` node has strictly larger `τ`-rank than `v`). -/
def robpNodeOrdered {n : Nat} (τ : VarOrder n) (prevQ : List (List (Fin n))) :
    ROBPNode n → Bool
  | .sink _ => true
  | .branch v iF iT =>
      (prevQ.getD iF []).all (fun w => decide ((τ.toFun v).val < (τ.toFun w).val)) &&
      (prevQ.getD iT []).all (fun w => decide ((τ.toFun v).val < (τ.toFun w).val))

/-- Sequence check that a `ROBPNode` DAG respects variable query order `τ`. -/
def robpNodesOrdered {n : Nat} (τ : VarOrder n) :
    List (List (Fin n)) → List (ROBPNode n) → Bool
  | _, [] => true
  | prevQ, nd :: nds =>
      robpNodeOrdered τ prevQ nd &&
      robpNodesOrdered τ (prevQ ++ [robpNodeQueriedVars prevQ nd]) nds

/-- Ordered falsified-clause Search Read-Once Branching Program (`OrderedSearchROBP`). -/
structure OrderedSearchROBP {n : Nat} (τ : VarOrder n) (cnf : CNF n) extends SearchROBP cnf where
  ordered : robpNodesOrdered τ [] nodes = true

private structure OrdToROBPState (n : Nat) where
  nodes : List (ROBPNode n)
  idxMap : List Nat

private def ordToROBPStep {n : Nat} (st : OrdToROBPState n) : DAGResStep n → OrdToROBPState n
  | .axiomClause c =>
      { nodes := st.nodes ++ [.sink c]
        idxMap := st.idxMap ++ [st.nodes.length] }
  | .weaken idx _ =>
      { nodes := st.nodes
        idxMap := st.idxMap ++ [st.idxMap.getD idx 0] }
  | .resolve v iL iR _ =>
      let jL := st.idxMap.getD iL 0
      let jR := st.idxMap.getD iR 0
      { nodes := st.nodes ++ [.branch v jL jR]
        idxMap := st.idxMap ++ [st.nodes.length] }

private def ordToROBPRun {n : Nat} (st : OrdToROBPState n) :
    List (DAGResStep n) → OrdToROBPState n
  | [] => st
  | s :: ss => ordToROBPRun (ordToROBPStep st s) ss

private theorem robpNodesValid_append' {n : Nat} (cnf : CNF n)
    (prev : List (List (Fin n))) (xs ys : List (ROBPNode n)) :
    robpNodesValid cnf prev (xs ++ ys) =
      (robpNodesValid cnf prev xs && robpNodesValid cnf (robpQueriedRun prev xs) ys) := by
  induction xs generalizing prev with
  | nil => simp [robpNodesValid, robpQueriedRun]
  | cons x xs ih =>
      simp only [List.cons_append, robpNodesValid, robpQueriedRun, ih, Bool.and_assoc]

private theorem robpNodesOrdered_append {n : Nat} (τ : VarOrder n)
    (prev : List (List (Fin n))) (xs ys : List (ROBPNode n)) :
    robpNodesOrdered τ prev (xs ++ ys) =
      (robpNodesOrdered τ prev xs && robpNodesOrdered τ (robpQueriedRun prev xs) ys) := by
  induction xs generalizing prev with
  | nil => simp [robpNodesOrdered, robpQueriedRun]
  | cons x xs ih =>
      simp only [List.cons_append, robpNodesOrdered, robpQueriedRun, ih, Bool.and_assoc]

private theorem robpQueriedRun_append' {n : Nat} (prev : List (List (Fin n)))
    (xs ys : List (ROBPNode n)) :
    robpQueriedRun prev (xs ++ ys) = robpQueriedRun (robpQueriedRun prev xs) ys := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, robpQueriedRun, ih]

private theorem robpQueriedRun_length' {n : Nat} (prev : List (List (Fin n)))
    (xs : List (ROBPNode n)) :
    (robpQueriedRun prev xs).length = prev.length + xs.length := by
  induction xs generalizing prev with
  | nil => simp [robpQueriedRun]
  | cons x xs ih => simp only [robpQueriedRun, ih, List.length_append, List.length_cons, List.length_nil]; omega

private theorem robpQueriedRun_getD_prefix' {n : Nat} (prev : List (List (Fin n)))
    (xs : List (ROBPNode n)) (i : Nat) (hi : i < prev.length) :
    (robpQueriedRun prev xs).getD i [] = prev.getD i [] := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [robpQueriedRun]
      rw [ih (prev ++ [robpNodeQueriedVars prev x]) (by simp; omega)]
      exact getD_append_left' prev [robpNodeQueriedVars prev x] [] hi

private theorem robpEvalAt_append_prefix {n : Nat} {cnf : CNF n}
    {xs ys : List (ROBPNode n)}
    (_hvx : robpNodesValid cnf [] xs = true) (hvxy : robpNodesValid cnf [] (xs ++ ys) = true)
    (a : Assignment n) {i : Nat} (hi : i < xs.length) :
    robpEvalAt (xs ++ ys) a i = robpEvalAt xs a i := by
  have htk : (xs ++ ys).take xs.length = xs := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have h := robpEvalAt_take hvxy a xs.length i hi (by simp [List.length_append]; omega)
  rw [htk] at h
  exact h.symm

private theorem ordToROBP_invariant {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (ss : List (DAGResStep n)) :
    ∀ (prevC : List (Clause n)) (prevV : List (List (Fin n))) (st : OrdToROBPState n),
      prevC.length = prevV.length →
      st.idxMap.length = prevC.length →
      st.nodes.length ≤ prevC.length →
      robpNodesValid cnf [] st.nodes = true →
      robpNodesOrdered π.reverse [] st.nodes = true →
      (∀ i < prevC.length, st.idxMap.getD i 0 < st.nodes.length) →
      (∀ i < prevC.length, robpQueriedAt st.nodes (st.idxMap.getD i 0) = prevV.getD i []) →
      (∀ i < prevC.length, ∀ a : Assignment n,
        Clause.eval (prevC.getD i []) a = false →
        Clause.eval (robpEvalAt st.nodes a (st.idxMap.getD i 0)) a = false) →
      dagStepsValid cnf prevC ss = true →
      dagStepsOrdered π prevV ss = true →
      let st' := ordToROBPRun st ss
      st'.idxMap.length = prevC.length + ss.length ∧
      st'.nodes.length ≤ prevC.length + ss.length ∧
      robpNodesValid cnf [] st'.nodes = true ∧
      robpNodesOrdered π.reverse [] st'.nodes = true ∧
      (∀ i < prevC.length + ss.length, st'.idxMap.getD i 0 < st'.nodes.length) ∧
      (∀ i < prevC.length + ss.length, ∀ a : Assignment n,
        Clause.eval ((prevC ++ ss.map DAGResStep.clause).getD i []) a = false →
        Clause.eval (robpEvalAt st'.nodes a (st'.idxMap.getD i 0)) a = false) := by
  induction ss with
  | nil =>
      intro prevC prevV st _ hml hnl hnv hno hlt _ hev _ _
      simp only [ordToROBPRun, List.length_nil, Nat.add_zero, List.map_nil, List.append_nil]
      exact ⟨hml, hnl, hnv, hno, hlt, hev⟩
  | cons s ss ih =>
      intro prevC prevV st hlenEq hml hnl hnv hno hlt hqeq hev hdv hov
      simp only [dagStepsValid, Bool.and_eq_true] at hdv
      simp only [dagStepsOrdered, Bool.and_eq_true] at hov
      let st1 := ordToROBPStep st s
      let prevC1 := prevC ++ [s.clause]
      let prevV1 := prevV ++ [dagStepResolvedVars prevV s]
      have hlen1 : prevC1.length = prevV1.length := by
        simp only [prevC1, prevV1, List.length_append, List.length_singleton, hlenEq]
      have hstep :
          st1.idxMap.length = prevC1.length ∧
          st1.nodes.length ≤ prevC1.length ∧
          robpNodesValid cnf [] st1.nodes = true ∧
          robpNodesOrdered π.reverse [] st1.nodes = true ∧
          (∀ i < prevC1.length, st1.idxMap.getD i 0 < st1.nodes.length) ∧
          (∀ i < prevC1.length, robpQueriedAt st1.nodes (st1.idxMap.getD i 0) = prevV1.getD i []) ∧
          (∀ i < prevC1.length, ∀ a : Assignment n,
            Clause.eval (prevC1.getD i []) a = false →
            Clause.eval (robpEvalAt st1.nodes a (st1.idxMap.getD i 0)) a = false) := by
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hdv.1
            have hnv1 : robpNodesValid cnf [] (st.nodes ++ [.sink c]) = true := by
              rw [robpNodesValid_append', hnv, Bool.true_and]
              simp only [robpNodesValid, robpNodeValid, decide_eq_true hc, Bool.and_true]
            have hno1 : robpNodesOrdered π.reverse [] (st.nodes ++ [.sink c]) = true := by
              rw [robpNodesOrdered_append, hno, Bool.true_and]
              simp [robpNodesOrdered, robpNodeOrdered]
            refine ⟨?_, ?_, hnv1, hno1, ?_, ?_, ?_⟩
            · simp only [st1, ordToROBPStep, prevC1, List.length_append, List.length_singleton, hml]
            · simp only [st1, ordToROBPStep, prevC1, List.length_append, List.length_singleton]; omega
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, ordToROBPStep]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left' _ _ _ (by rw [hml]; exact hlti), List.length_append, List.length_singleton]
                have := hlt i hlti; omega
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_self, List.length_append, List.length_singleton]
                simp [List.getD_eq_getElem?_getD]
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, ordToROBPStep, prevV1, dagStepResolvedVars]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left' _ _ _ (by rw [hml]; exact hlti),
                  getD_append_left' _ _ _ (by rw [← hlenEq]; exact hlti)]
                dsimp only [robpQueriedAt]
                rw [robpQueriedRun_append',
                  robpQueriedRun_getD_prefix' _ _ _
                    (by rw [robpQueriedRun_length', List.length_nil, Nat.zero_add]; exact hlt i hlti)]
                exact hqeq i hlti
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_self, hml, hlenEq, getD_append_self]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
                dsimp only [robpQueriedAt]
                rw [robpQueriedRun_append']
                dsimp only [robpQueriedRun, robpNodeQueriedVars]
                have hrlen : (robpQueriedRun [] st.nodes).length = st.nodes.length := by
                  rw [robpQueriedRun_length', List.length_nil, Nat.zero_add]
                have hge := getD_append_self (robpQueriedRun [] st.nodes) [[]] []
                rwa [hrlen] at hge
            · intro i hi a hcf
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, ordToROBPStep]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left' _ _ _ (by rw [hml]; exact hlti)]
                rw [getD_append_left' _ _ _ hlti] at hcf
                rw [robpEvalAt_append_prefix hnv hnv1 _ (hlt i hlti)]
                exact hev i hlti a hcf
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_self]
                rw [getD_append_self] at hcf
                simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
                  DAGResStep.clause] at hcf ⊢
                let sinkNodes := st.nodes ++ [ROBPNode.sink c]
                have hgetSink : sinkNodes[st.nodes.length]? = some (.sink c) := by
                  simp [sinkNodes]
                rw [robpEvalAt_sink hgetSink]
                exact hcf
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hdv
            rcases hget : prevC[idx]? with _ | c0
            · simp [hget] at hdv
            · have hlt0 : idx < prevC.length := (List.getElem?_eq_some_iff.mp hget).1
              have hsub : c0.all (fun lt => decide (lt ∈ c)) = true := by simpa [hget] using hdv.1
              have hget0 : prevC.getD idx [] = c0 := by
                rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
              refine ⟨?_, ?_, hnv, hno, ?_, ?_, ?_⟩
              · simp only [st1, ordToROBPStep, prevC1, List.length_append, List.length_singleton, hml]
              · simp only [st1, ordToROBPStep, prevC1, List.length_append, List.length_singleton]; omega
              · intro i hi
                simp only [prevC1, List.length_append, List.length_singleton] at hi
                dsimp only [st1, ordToROBPStep]
                by_cases hlti : i < prevC.length
                · rw [getD_append_left' _ _ _ (by rw [hml]; exact hlti)]; exact hlt i hlti
                · have heqi : i = prevC.length := by omega
                  subst heqi
                  rw [← hml, getD_append_self]
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
                  exact hlt idx hlt0
              · intro i hi
                simp only [prevC1, List.length_append, List.length_singleton] at hi
                dsimp only [st1, ordToROBPStep, prevV1, dagStepResolvedVars]
                by_cases hlti : i < prevC.length
                · rw [getD_append_left' _ _ _ (by rw [hml]; exact hlti),
                    getD_append_left' _ _ _ (by rw [← hlenEq]; exact hlti)]
                  exact hqeq i hlti
                · have heqi : i = prevC.length := by omega
                  subst heqi
                  rw [← hml, getD_append_self, hml, hlenEq, getD_append_self]
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
                  exact hqeq idx hlt0
              · intro i hi a hcf
                simp only [prevC1, List.length_append, List.length_singleton] at hi
                dsimp only [st1, ordToROBPStep]
                by_cases hlti : i < prevC.length
                · rw [getD_append_left' _ _ _ (by rw [hml]; exact hlti)]
                  rw [getD_append_left' _ _ _ hlti] at hcf
                  exact hev i hlti a hcf
                · have heqi : i = prevC.length := by omega
                  subst heqi
                  rw [← hml, getD_append_self]
                  rw [getD_append_self] at hcf
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
                    DAGResStep.clause] at hcf ⊢
                  have hc0f : Clause.eval c0 a = false := by
                    by_contra ht
                    have ht' : Clause.eval c0 a = true := Bool.eq_true_of_not_eq_false ht
                    obtain ⟨lt, hlt_m, hev_m⟩ := (Clause.eval_eq_true_iff c0 a).mp ht'
                    simp only [List.all_eq_true, decide_eq_true_eq] at hsub
                    have hinc : lt ∈ c := hsub lt hlt_m
                    have hct : Clause.eval c a = true := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev_m⟩
                    rw [hct] at hcf; cases hcf
                  exact hev idx hlt0 a (hget0 ▸ hc0f)
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hdv
            rcases hiL : prevC[iL]? with _ | cL <;> rcases hiR : prevC[iR]? with _ | cR <;>
              first | (simp [hiL, hiR] at hdv; done) | skip
            have hltL : iL < prevC.length := (List.getElem?_eq_some_iff.mp hiL).1
            have hltR : iR < prevC.length := (List.getElem?_eq_some_iff.mp hiR).1
            have hgetL : prevC.getD iL [] = cL := by rw [List.getD_eq_getElem?_getD, hiL, Option.getD_some]
            have hgetR : prevC.getD iR [] = cR := by rw [List.getD_eq_getElem?_getD, hiR, Option.getD_some]
            simp only [hiL, hiR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hdv
            obtain ⟨⟨⟨hpivL, hpivR⟩, hsubL⟩, hsubR⟩ := hdv.1
            have hord := hov.1
            dsimp only [dagStepOrdered] at hord
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hord
            have hjL_lt : st.idxMap.getD iL 0 < st.nodes.length := hlt iL hltL
            have hjR_lt : st.idxMap.getD iR 0 < st.nodes.length := hlt iR hltR
            have hrlen : (robpQueriedRun [] st.nodes).length = st.nodes.length := by
              rw [robpQueriedRun_length', List.length_nil, Nat.zero_add]
            have hqL : (robpQueriedRun [] st.nodes).getD (st.idxMap.getD iL 0) [] = prevV.getD iL [] := hqeq iL hltL
            have hqR : (robpQueriedRun [] st.nodes).getD (st.idxMap.getD iR 0) [] = prevV.getD iR [] := hqeq iR hltR
            have hninL : v ∉ (robpQueriedRun [] st.nodes).getD (st.idxMap.getD iL 0) [] := fun hm => by
              rw [hqL] at hm; have := hord.1 v hm; omega
            have hninR : v ∉ (robpQueriedRun [] st.nodes).getD (st.idxMap.getD iR 0) [] := fun hm => by
              rw [hqR] at hm; have := hord.2 v hm; omega
            let brNode := ROBPNode.branch v (st.idxMap.getD iL 0) (st.idxMap.getD iR 0)
            have hnv1 : robpNodesValid cnf [] (st.nodes ++ [brNode]) = true := by
              rw [robpNodesValid_append', hnv, Bool.true_and]
              simp only [robpNodesValid, brNode, robpNodeValid, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, Bool.not_eq_true']
              rw [hrlen]
              exact ⟨⟨⟨hjL_lt, hjR_lt⟩, memBool_eq_false' hninL⟩, memBool_eq_false' hninR⟩
            have hno1 : robpNodesOrdered π.reverse []
                (st.nodes ++ [.branch v (st.idxMap.getD iL 0) (st.idxMap.getD iR 0)]) = true := by
              rw [robpNodesOrdered_append, hno, Bool.true_and]
              simp only [robpNodesOrdered, robpNodeOrdered, Bool.and_true, Bool.and_eq_true,
                List.all_eq_true, decide_eq_true_eq]
              rw [hqL, hqR]
              exact ⟨fun w hw => (VarOrder.reverse_lt_iff π v w).mpr (hord.1 w hw),
                fun w hw => (VarOrder.reverse_lt_iff π v w).mpr (hord.2 w hw)⟩
            refine ⟨?_, ?_, hnv1, hno1, ?_, ?_, ?_⟩
            · simp only [st1, ordToROBPStep, prevC1, List.length_append, List.length_singleton, hml]
            · simp only [st1, ordToROBPStep, prevC1, List.length_append, List.length_singleton]; omega
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, ordToROBPStep]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left' _ _ _ (by rw [hml]; exact hlti), List.length_append, List.length_singleton]
                have := hlt i hlti; omega
              · have heqi : i = prevC.length := by omega
                subst heqi
                rw [← hml, getD_append_self, List.length_append, List.length_singleton]
                simp [List.getD_eq_getElem?_getD]
            · intro i hi
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, ordToROBPStep, prevV1, dagStepResolvedVars]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left' _ _ _ (by rw [hml]; exact hlti),
                  getD_append_left' _ _ _ (by rw [← hlenEq]; exact hlti)]
                dsimp only [robpQueriedAt]
                rw [robpQueriedRun_append',
                  robpQueriedRun_getD_prefix' _ _ _ (by rw [hrlen]; exact hlt i hlti)]
                exact hqeq i hlti
              · have heqi : i = prevC.length := by omega
                subst heqi
                have hidx_self : (st.idxMap ++ [st.nodes.length]).getD st.idxMap.length 0 =
                    st.nodes.length := by rw [getD_append_self]; rfl
                rw [← hml, hidx_self, hml, hlenEq, getD_append_self]
                dsimp only [robpQueriedAt, st1, ordToROBPStep]
                rw [robpQueriedRun_append']
                dsimp only [robpQueriedRun, robpNodeQueriedVars]
                rw [hqL, hqR]
                have hge := getD_append_self (robpQueriedRun [] st.nodes)
                  [v :: (prevV.getD iL [] ++ prevV.getD iR [])] []
                rwa [hrlen] at hge
            · intro i hi a hcf
              simp only [prevC1, List.length_append, List.length_singleton] at hi
              dsimp only [st1, ordToROBPStep]
              by_cases hlti : i < prevC.length
              · rw [getD_append_left' _ _ _ (by rw [hml]; exact hlti)]
                rw [getD_append_left' _ _ _ hlti] at hcf
                rw [robpEvalAt_append_prefix hnv hnv1 _ (hlt i hlti)]
                exact hev i hlti a hcf
              · have heqi : i = prevC.length := by omega
                subst heqi
                have hidx_self : (st.idxMap ++ [st.nodes.length]).getD st.idxMap.length 0 =
                    st.nodes.length := by rw [getD_append_self]; rfl
                rw [← hml, hidx_self]; rw [getD_append_self] at hcf
                have hcf1 : Clause.eval c a = false := by
                  simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
                    DAGResStep.clause] using hcf
                let brNodes := st.nodes ++ [brNode]
                have hgetBr : brNodes[st.nodes.length]? = some brNode := by simp [brNodes]
                rw [robpEvalAt_branch hnv1 hgetBr]
                cases hav : a v
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [robpEvalAt_append_prefix hnv hnv1 _ hjL_lt]
                  apply hev iL hltL a; rw [hgetL]
                  by_contra ht
                  obtain ⟨lt, hlt_m, hev_m⟩ :=
                    (Clause.eval_eq_true_iff cL a).mp (Bool.eq_true_of_not_eq_false ht)
                  rcases hsubL lt hlt_m with hev_lit | hinc
                  · rw [hev_lit] at hev_m; simp [Lit.eval, hav] at hev_m
                  · have hct : Clause.eval c a = true := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev_m⟩
                    rw [hct] at hcf1; cases hcf1
                · simp only [↓reduceIte]
                  rw [robpEvalAt_append_prefix hnv hnv1 _ hjR_lt]
                  apply hev iR hltR a; rw [hgetR]
                  by_contra ht
                  obtain ⟨lt, hlt_m, hev_m⟩ :=
                    (Clause.eval_eq_true_iff cR a).mp (Bool.eq_true_of_not_eq_false ht)
                  rcases hsubR lt hlt_m with hev_lit | hinc
                  · rw [hev_lit] at hev_m; simp [Lit.eval, hav] at hev_m
                  · have hct : Clause.eval c a = true := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev_m⟩
                    rw [hct] at hcf1; cases hcf1
      have ih_rest := ih prevC1 prevV1 st1 hlen1 hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
        hstep.2.2.2.2.1 hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2 hdv.2 hov.2
      have hlen_p : prevC1.length = prevC.length + 1 := by simp [prevC1]
      have hlen_s : (s :: ss).length = ss.length + 1 := rfl
      refine ⟨?_, ?_, ih_rest.2.2.1, ih_rest.2.2.2.1, ?_, ?_⟩
      · have h1 := ih_rest.1; dsimp only [ordToROBPRun]; rw [h1, hlen_p, hlen_s]; omega
      · have h1 : (ordToROBPRun st1 ss).nodes.length ≤ prevC1.length + ss.length := ih_rest.2.1
        dsimp only [ordToROBPRun]
        change (ordToROBPRun st1 ss).nodes.length ≤ prevC.length + (s :: ss).length
        omega
      · intro i hi
        have hi' : i < prevC1.length + ss.length := by omega
        exact ih_rest.2.2.2.2.1 i hi'
      · intro i hi a hcf
        have hi' : i < prevC1.length + ss.length := by omega
        have hcf' : Clause.eval ((prevC1 ++ ss.map DAGResStep.clause).getD i []) a = false := by
          simpa only [prevC1, List.map_cons, List.append_assoc, List.singleton_append] using hcf
        exact ih_rest.2.2.2.2.2 i hi' a hcf'

/-- Compile any `OrderedResProof π cnf` into an `OrderedSearchROBP π.reverse cnf` of size
at most `p.size`. -/
theorem orderedRes_to_orderedSearchROBP {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (p : OrderedResProof π cnf) :
    ∃ B : OrderedSearchROBP π.reverse cnf, B.size ≤ p.size := by
  have hinv := ordToROBP_invariant π cnf p.steps [] [] ⟨[], []⟩ rfl rfl (Nat.zero_le 0)
    rfl rfl (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    p.valid p.ordered
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hinv
  let st' := ordToROBPRun ⟨[], []⟩ p.steps
  have hpos : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
  let rootIdx := st'.idxMap.getD (p.steps.length - 1) 0
  have hroot_lt : rootIdx < st'.nodes.length := hinv.2.2.2.2.1 (p.steps.length - 1) (by omega)
  have hnodes_ne : st'.nodes ≠ [] := fun h => by rw [h] at hroot_lt; simp at hroot_lt
  let nodesFin := st'.nodes.take (rootIdx + 1)
  have htake_nv : robpNodesValid cnf [] nodesFin = true := by
    have h := robpNodesValid_append' cnf [] nodesFin (st'.nodes.drop (rootIdx + 1))
    rw [List.take_append_drop, hinv.2.2.1] at h
    exact ((Bool.and_eq_true _ _).mp h.symm).1
  have htake_no : robpNodesOrdered π.reverse [] nodesFin = true := by
    have h := robpNodesOrdered_append π.reverse [] nodesFin (st'.nodes.drop (rootIdx + 1))
    rw [List.take_append_drop, hinv.2.2.2.1] at h
    exact ((Bool.and_eq_true _ _).mp h.symm).1
  have htake_len : nodesFin.length = rootIdx + 1 := by
    simp only [nodesFin, List.length_take]; omega
  have htake_ne : nodesFin ≠ [] := fun h => by
    have := congrArg List.length h; rw [htake_len] at this; simp at this
  have hlast_nil_map : (p.steps.map DAGResStep.clause).getD (p.steps.length - 1) [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hpos]),
      Option.getD_some, List.getElem_map, ← List.getLast_eq_getElem p.nonempty]
    exact p.last_nil
  have hcorrect : ∀ a : Assignment n, Clause.eval (robpEvalAt nodesFin a (nodesFin.length - 1)) a = false := by
    intro a
    rw [htake_len, Nat.add_sub_cancel]
    have h1 := robpEvalAt_take hinv.2.2.1 a (rootIdx + 1) rootIdx (by omega) hroot_lt
    rw [h1]
    exact hinv.2.2.2.2.2 (p.steps.length - 1) (by omega) a (by rw [hlast_nil_map]; rfl)
  let B : OrderedSearchROBP π.reverse cnf :=
    { nodes := nodesFin
      valid := htake_nv
      nonempty := htake_ne
      correct := hcorrect
      ordered := htake_no }
  refine ⟨B, ?_⟩
  show nodesFin.length ≤ p.steps.length
  rw [htake_len]
  have h1 : st'.nodes.length ≤ p.steps.length := hinv.2.1
  omega

private theorem robpToDAGSteps_ordered {n : Nat} (τ : VarOrder n) (cnf : CNF n) :
    ∀ (nds : List (ROBPNode n)) (prevC : List (Clause n)) (prevQ prevR : List (List (Fin n))),
      prevC.length = prevQ.length →
      prevR.length = prevQ.length →
      (∀ i < prevQ.length, ∀ u ∈ prevR.getD i [], u ∈ prevQ.getD i []) →
      robpNodesValid cnf prevQ nds = true →
      robpNodesOrdered τ prevQ nds = true →
      dagStepsOrdered τ.reverse prevR (robpToDAGStepsAux prevC nds) = true
  | [], _, _, _, _, _, _, _, _ => rfl
  | nd :: nds, prevC, prevQ, prevR, hCQ, hRQ, hsub, hv, ho => by
      simp only [robpNodesValid, Bool.and_eq_true] at hv
      simp only [robpNodesOrdered, Bool.and_eq_true] at ho
      let s := robpNodeToDAGStep prevC nd
      have hs : dagStepOrdered τ.reverse prevR s = true ∧
          ∀ u ∈ dagStepResolvedVars prevR s, u ∈ robpNodeQueriedVars prevQ nd := by
        cases nd with
        | sink c =>
            dsimp only [s, robpNodeToDAGStep, dagStepOrdered, dagStepResolvedVars, robpNodeQueriedVars]
            exact ⟨rfl, fun _ h => by cases h⟩
        | branch v iF iT =>
            have hnv := hv.1
            dsimp only [robpNodeValid] at hnv
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnv
            have hiFQ : iF < prevQ.length := hnv.1.1.1
            have hiTQ : iT < prevQ.length := hnv.1.1.2
            have hno := ho.1
            dsimp only [robpNodeOrdered] at hno
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hno
            dsimp only [s, robpNodeToDAGStep]
            cases hmemF : memBool ⟨v, true⟩ (prevC.getD iF []) with
            | false =>
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                refine ⟨rfl, fun u hu => ?_⟩
                dsimp only [dagStepResolvedVars] at hu
                exact List.mem_cons_of_mem _ (List.mem_append_left _ (hsub iF hiFQ u hu))
            | true =>
                cases hmemT : memBool ⟨v, false⟩ (prevC.getD iT []) with
                | false =>
                    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
                    refine ⟨rfl, fun u hu => ?_⟩
                    dsimp only [dagStepResolvedVars] at hu
                    exact List.mem_cons_of_mem _ (List.mem_append_right _ (hsub iT hiTQ u hu))
                | true =>
                    simp only [Bool.and_self, ↓reduceIte]
                    refine ⟨?_, fun u hu => ?_⟩
                    · dsimp only [dagStepOrdered]
                      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
                      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
                      · exact (VarOrder.reverse_lt_iff τ u v).mpr (hno.1 u (hsub iF hiFQ u hu))
                      · exact (VarOrder.reverse_lt_iff τ u v).mpr (hno.2 u (hsub iT hiTQ u hu))
                    · dsimp only [dagStepResolvedVars] at hu
                      dsimp only [robpNodeQueriedVars]
                      rcases List.mem_cons.mp hu with rfl | hlr
                      · exact List.mem_cons_self
                      · rcases List.mem_append.mp hlr with hl | hr
                        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hsub iF hiFQ u hl))
                        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hsub iT hiTQ u hr))
      have hrec := robpToDAGSteps_ordered τ cnf nds (prevC ++ [s.clause])
        (prevQ ++ [robpNodeQueriedVars prevQ nd]) (prevR ++ [dagStepResolvedVars prevR s])
        (by simp [hCQ]) (by simp [hRQ])
        (fun i hi u hu => by
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < prevQ.length
          · rw [getD_append_left' prevR [dagStepResolvedVars prevR s] [] (hRQ ▸ hlt)] at hu
            rw [getD_append_left' prevQ [robpNodeQueriedVars prevQ nd] [] hlt]
            exact hsub i hlt u hu
          · have heq : i = prevQ.length := by omega
            subst heq
            rw [← hRQ, getD_append_self] at hu
            rw [getD_append_self]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hu ⊢
            exact hs.2 u hu)
        hv.2 ho.2
      simp only [robpToDAGStepsAux, dagStepsOrdered, Bool.and_eq_true]
      exact ⟨hs.1, hrec⟩

private theorem dagStepsOrdered_congr {n : Nat} {o1 o2 : VarOrder n}
    (h : ∀ v, o1.toFun v = o2.toFun v) :
    ∀ (prevV : List (List (Fin n))) (ss : List (DAGResStep n)),
      dagStepsOrdered o1 prevV ss = true → dagStepsOrdered o2 prevV ss = true
  | _, [], _ => rfl
  | prevV, s :: ss, ho => by
      simp only [dagStepsOrdered, Bool.and_eq_true] at ho ⊢
      refine ⟨?_, dagStepsOrdered_congr h (prevV ++ [dagStepResolvedVars prevV s]) ss ho.2⟩
      cases s with
      | axiomClause _ => rfl
      | weaken _ _ => rfl
      | resolve v iL iR _ =>
          have ho1 := ho.1
          dsimp only [dagStepOrdered] at ho1 ⊢
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho1 ⊢
          refine ⟨fun u hu => ?_, fun u hu => ?_⟩
          · rw [← h u, ← h v]; exact ho1.1 u hu
          · rw [← h u, ← h v]; exact ho1.2 u hu

/-- Reindex an `OrderedResProof` between extensionally equal `VarOrder`s while preserving size. -/
def OrderedResProof.castOrder {n : Nat} {o1 o2 : VarOrder n} {cnf : CNF n}
    (h : ∀ v, o1.toFun v = o2.toFun v) (p : OrderedResProof o1 cnf) :
    OrderedResProof o2 cnf where
  toDAGResProof := p.toDAGResProof
  ordered := dagStepsOrdered_congr h [] p.steps p.ordered

/-- Compile any `OrderedSearchROBP τ cnf` into an `OrderedResProof τ.reverse cnf` of exact
size `B.size`. -/
def orderedSearchROBPToOrderedRes {n : Nat} {τ : VarOrder n} {cnf : CNF n}
    (B : OrderedSearchROBP τ cnf) : OrderedResProof τ.reverse cnf where
  toDAGResProof := (searchROBPToRegularRes B.toSearchROBP).toDAGResProof
  ordered := robpToDAGSteps_ordered τ cnf B.nodes [] [] [] rfl rfl (fun _ h => by simp at h)
    B.valid B.ordered

/-- Exact size-preserving compilation from `OrderedSearchROBP τ cnf` to
`OrderedResProof τ.reverse cnf`. -/
theorem orderedSearchROBP_to_orderedRes {n : Nat} {τ : VarOrder n} {cnf : CNF n}
    (B : OrderedSearchROBP τ cnf) :
    ∃ p : OrderedResProof τ.reverse cnf, p.size = B.size := by
  refine ⟨orderedSearchROBPToOrderedRes B, ?_⟩
  exact robpToDAGStepsAux_length [] B.nodes

/-- **Exact Size-Preserving Ordered Duality (`OrderedRes π ↔ OrderedSearchROBP π.reverse`):**
For every variable ordering `π` and unsatisfiable `cnf`, `π`-Ordered Resolution proofs and
`π.reverse`-Ordered Search ROBPs match polynomially (indeed identically up to `≤` / `=`). -/
theorem orderedRes_searchROBP_equiv {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    (∀ p : OrderedResProof π cnf, ∃ B : OrderedSearchROBP π.reverse cnf, B.size ≤ p.size) ∧
    (∀ B : OrderedSearchROBP π.reverse cnf, ∃ p : OrderedResProof π cnf, p.size = B.size) := by
  refine ⟨fun p => orderedRes_to_orderedSearchROBP p, fun B => ?_⟩
  obtain ⟨p0, hp0⟩ := orderedSearchROBP_to_orderedRes B
  exact ⟨OrderedResProof.castOrder π.reverse_reverse_toFun p0, hp0⟩

/-! ### Subsection 4.3: `UnitRes ≤_p OrderedRes` and `InputRes ≤_p OrderedRes` -/

private def inputStepsToDAGAux {n : Nat} :
    List Nat → Nat → List (InputResStep n) → List (DAGResStep n)
  | _, _, [] => []
  | idxMap, dagLen, .axiomClause c :: ss =>
      .axiomClause c :: inputStepsToDAGAux (idxMap ++ [dagLen]) (dagLen + 1) ss
  | idxMap, dagLen, .inputResolve v iPrev cIn leftIsPrev c :: ss =>
      let jPrev := idxMap.getD iPrev 0
      let step := if leftIsPrev then DAGResStep.resolve v jPrev dagLen c
                  else DAGResStep.resolve v dagLen jPrev c
      .axiomClause cIn :: step :: inputStepsToDAGAux (idxMap ++ [dagLen + 1]) (dagLen + 2) ss

private theorem inputStepsToDAGAux_length_le {n : Nat} (idxMap : List Nat) (dagLen : Nat)
    (ss : List (InputResStep n)) :
    (inputStepsToDAGAux idxMap dagLen ss).length ≤ 2 * ss.length := by
  induction ss generalizing idxMap dagLen with
  | nil => simp [inputStepsToDAGAux]
  | cons s ss ih =>
      cases s with
      | axiomClause c =>
          simp only [inputStepsToDAGAux, List.length_cons]
          have := ih (idxMap ++ [dagLen]) (dagLen + 1)
          omega
      | inputResolve v iPrev cIn leftIsPrev c =>
          simp only [inputStepsToDAGAux, List.length_cons]
          have := ih (idxMap ++ [dagLen + 1]) (dagLen + 2)
          omega

private theorem list_drop_head_of_eq_cons {α : Type} (xs tl : List α) (m : Nat) (v : α)
    (h : xs.drop m = v :: tl) :
    m < xs.length ∧ xs[m]? = some v ∧ xs.drop (m + 1) = tl := by
  induction m generalizing xs with
  | zero =>
      cases xs with
      | nil => simp at h
      | cons a rest =>
          simp only [List.drop_zero, List.cons.injEq] at h
          exact ⟨by simp, by simp [h.1], by simp [h.2]⟩
  | succ m ih =>
      cases xs with
      | nil => simp at h
      | cons a rest =>
          simp only [List.drop_succ_cons] at h
          obtain ⟨h1, h2, h3⟩ := ih rest h
          exact ⟨by simp; omega, h2, h3⟩

private theorem inputStepsToDAGAux_spec {n : Nat} (cnf : CNF n) (allPivs : List (Fin n))
    (hnd : allPivs.Nodup) :
    ∀ (ss : List (InputResStep n)) (idxMap : List Nat) (prevIn : List (Clause n))
      (prevC : List (Clause n)) (prevV : List (List (Fin n))) (m : Nat),
      prevV.length = prevC.length →
      idxMap.length = prevIn.length →
      (∀ i < prevIn.length,
        idxMap.getD i 0 < prevC.length ∧ prevC.getD (idxMap.getD i 0) [] = prevIn.getD i []) →
      (∀ j < prevV.length, ∀ u ∈ prevV.getD j [],
        ∃ r < m, allPivs[r]? = some u) →
      allPivs.drop m = inputStepPivots ss →
      inputStepsValid cnf prevIn ss = true →
      let ds := inputStepsToDAGAux idxMap prevC.length ss
      dagStepsValid cnf prevC ds = true ∧
      dagStepsOrdered (varOrderOfNodupList allPivs hnd) prevV ds = true ∧
      (∀ (hne : ss ≠ []), ∃ hds : ds ≠ [],
        (ds.getLast hds).clause = (ss.getLast hne).clause) := by
  intro ss
  induction ss with
  | nil =>
      intro _ _ _ _ _ _ _ _ _ _ _
      exact ⟨rfl, rfl, fun h => absurd rfl h⟩
  | cons s ss ih =>
      intro idxMap prevIn prevC prevV m hVC hIdx hMapInv hPivInv hDrop hv
      simp only [inputStepsValid, Bool.and_eq_true] at hv
      have hss_cases : ss = [] ∨ ss ≠ [] := match ss with | [] => Or.inl rfl | _ :: _ => Or.inr (by simp)
      cases s with
      | axiomClause c =>
          have hax : c ∈ cnf := of_decide_eq_true hv.1
          have ih_rec := ih (idxMap ++ [prevC.length]) (prevIn ++ [c]) (prevC ++ [c]) (prevV ++ [[]]) m
            (by simp [hVC]) (by simp [hIdx])
            (fun i hi => by
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < prevIn.length
              · rw [getD_append_left' idxMap [prevC.length] 0 (hIdx ▸ hlt),
                  getD_append_left' prevIn [c] [] hlt]
                have hm := hMapInv i hlt
                rw [getD_append_left' prevC [c] [] hm.1]
                refine ⟨?_, hm.2⟩
                simp only [List.length_append, List.length_singleton]; exact Nat.lt_trans hm.1 (by omega)
              · have heq : i = prevIn.length := by omega
                subst heq
                have hidx1 : (idxMap ++ [prevC.length]).getD prevIn.length 0 = prevC.length := by
                  rw [← hIdx, getD_append_self]; rfl
                have hcin1 : (prevIn ++ [c]).getD prevIn.length [] = c := by
                  rw [getD_append_self]; rfl
                rw [hidx1, hcin1, getD_append_self]
                refine ⟨by simp, rfl⟩)
            (fun j hj u hu => by
              simp only [List.length_append, List.length_singleton] at hj
              by_cases hlt : j < prevV.length
              · rw [getD_append_left' prevV [[]] [] hlt] at hu
                exact hPivInv j hlt u hu
              · have heq : j = prevV.length := by omega
                subst heq; rw [getD_append_self] at hu; cases hu)
            (by simpa [inputStepPivots] using hDrop) hv.2
          have hlen1 : (prevC ++ [c]).length = prevC.length + 1 := by simp
          rw [hlen1] at ih_rec
          refine ⟨?_, ?_, fun _ => ?_⟩
          · dsimp only [inputStepsToDAGAux]
            simp only [dagStepsValid, DAGResStep.isValid, decide_eq_true hax, DAGResStep.clause,
              Bool.true_and]
            exact ih_rec.1
          · dsimp only [inputStepsToDAGAux]
            simp only [dagStepsOrdered, dagStepOrdered, dagStepResolvedVars, Bool.true_and]
            exact ih_rec.2.1
          · rcases hss_cases with hs_nil | hne'
            · simp only [inputStepsToDAGAux, hs_nil, List.getLast_singleton]
              exact ⟨by simp, rfl⟩
            · obtain ⟨hds_ne, hds_last⟩ := ih_rec.2.2 hne'
              refine ⟨by simp [inputStepsToDAGAux], ?_⟩
              dsimp only [inputStepsToDAGAux]
              rw [List.getLast_cons hds_ne, hds_last, List.getLast_cons hne']
      | inputResolve v iPrev cIn leftIsPrev c =>
          dsimp only [InputResStep.isValid] at hv
          rcases hgetP : prevIn[iPrev]? with _ | cPrev
          · simp [hgetP] at hv
          · simp only [hgetP, Bool.and_eq_true, decide_eq_true_eq] at hv
            have hiPrev_lt : iPrev < prevIn.length := (List.getElem?_eq_some_iff.mp hgetP).1
            have hcPrev_eq : prevIn.getD iPrev [] = cPrev := by
              rw [List.getD_eq_getElem?_getD, hgetP, Option.getD_some]
            have hcIn : cIn ∈ cnf := hv.1.1
            have hex : (if leftIsPrev then exactResValid cPrev cIn v c else exactResValid cIn cPrev v c) = true :=
              hv.1.2
            let jPrev := idxMap.getD iPrev 0
            have hmPrev := hMapInv iPrev hiPrev_lt
            have hjPrev_lt : jPrev < prevC.length := hmPrev.1
            have hjPrev_cl : prevC.getD jPrev [] = cPrev := by rw [hmPrev.2, hcPrev_eq]
            have hm_drop := list_drop_head_of_eq_cons allPivs (inputStepPivots ss) m v
              (by simpa [inputStepPivots] using hDrop)
            let step := if leftIsPrev then DAGResStep.resolve v jPrev prevC.length c
                        else DAGResStep.resolve v prevC.length jPrev c
            let π := varOrderOfNodupList allPivs hnd
            have hstep_val : step.isValid cnf (prevC ++ [cIn]) = true := by
              let prevC1 := prevC ++ [cIn]
              have hlt1 : jPrev < prevC1.length := by
                simp only [prevC1, List.length_append, List.length_singleton]; omega
              have hlt2 : prevC.length < prevC1.length := by
                simp only [prevC1, List.length_append, List.length_singleton]; omega
              have hg1 : prevC1.getD jPrev [] = cPrev := by
                dsimp only [prevC1]; rw [getD_append_left' prevC [cIn] [] hjPrev_lt, hjPrev_cl]
              have hg2 : prevC1.getD prevC.length [] = cIn := by
                dsimp only [prevC1]; rw [getD_append_self]; rfl
              cases hlp : leftIsPrev
              · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hex
                have hex' : exactResValid (prevC1.getD prevC.length []) (prevC1.getD jPrev []) v c = true := by
                  rw [hg2, hg1]; exact hex
                simpa only [step, hlp, Bool.false_eq_true, ↓reduceIte] using
                  exactResValid_to_dagStep cnf prevC1 v prevC.length jPrev c hlt2 hlt1 hex'
              · simp only [hlp, ↓reduceIte] at hex
                have hex' : exactResValid (prevC1.getD jPrev []) (prevC1.getD prevC.length []) v c = true := by
                  rw [hg1, hg2]; exact hex
                simpa only [step, hlp, ↓reduceIte] using
                  exactResValid_to_dagStep cnf prevC1 v jPrev prevC.length c hlt1 hlt2 hex'
            have hstep_ord : dagStepOrdered π (prevV ++ [[]]) step = true := by
              have hoPrev : ((prevV ++ [[]]).getD jPrev []).all
                  (fun u => decide ((π.toFun u).val < (π.toFun v).val)) = true := by
                rw [getD_append_left' prevV [[]] [] (hVC ▸ hjPrev_lt)]
                refine List.all_eq_true.mpr fun u hu => decide_eq_true ?_
                obtain ⟨r, hrm, hr⟩ := hPivInv jPrev (hVC ▸ hjPrev_lt) u hu
                have hlt_r : r < allPivs.length := Nat.lt_trans hrm hm_drop.1
                have hur : allPivs[r]'hlt_r = u := by
                  have hq := List.getElem?_eq_getElem hlt_r
                  rw [hq] at hr; exact Option.some.inj hr
                have hvm : allPivs[m]'hm_drop.1 = v := by
                  have hq := List.getElem?_eq_getElem hm_drop.1
                  have h2 := hm_drop.2.1
                  rw [hq] at h2; exact Option.some.inj h2
                rw [← hur, ← hvm]
                exact varOrderOfNodupList_lt_iff allPivs hnd hlt_r hm_drop.1 hrm
              have hoAx : ((prevV ++ [[]]).getD prevC.length []).all
                  (fun u => decide ((π.toFun u).val < (π.toFun v).val)) = true := by
                rw [← hVC, getD_append_self]; simp
              cases hlp : leftIsPrev
              · simp only [step, hlp, Bool.false_eq_true, ↓reduceIte, dagStepOrdered, Bool.and_eq_true]
                exact ⟨hoAx, hoPrev⟩
              · simp only [step, hlp, ↓reduceIte, dagStepOrdered, Bool.and_eq_true]
                exact ⟨hoPrev, hoAx⟩
            have hstep_cl : step.clause = c := by cases leftIsPrev <;> rfl
            let nextV1 := prevV ++ [[]]
            let nextV2 := nextV1 ++ [dagStepResolvedVars nextV1 step]
            have ih_rec := ih (idxMap ++ [prevC.length + 1]) (prevIn ++ [c]) (prevC ++ [cIn, step.clause])
              nextV2 (m + 1)
              (by simp [nextV2, nextV1, hVC])
              (by simp [hIdx])
              (fun i hi => by
                simp only [List.length_append, List.length_singleton] at hi
                by_cases hlt : i < prevIn.length
                · rw [getD_append_left' idxMap [prevC.length + 1] 0 (hIdx ▸ hlt),
                    getD_append_left' prevIn [c] [] hlt]
                  have hm := hMapInv i hlt
                  rw [getD_append_left' prevC [cIn, step.clause] [] hm.1]
                  refine ⟨?_, hm.2⟩
                  simp only [List.length_append, List.length_cons, List.length_nil]
                  omega
                · have heq : i = prevIn.length := by omega
                  subst heq
                  have hidx1 : (idxMap ++ [prevC.length + 1]).getD prevIn.length 0 = prevC.length + 1 := by
                    rw [← hIdx, getD_append_self]; rfl
                  have hcin1 : (prevIn ++ [c]).getD prevIn.length [] = c := by
                    rw [getD_append_self]; rfl
                  have hgt : prevC.length + 1 < (prevC ++ [cIn, step.clause]).length := by simp
                  rw [hidx1, hcin1]
                  refine ⟨hgt, ?_⟩
                  rw [getD_append_right' prevC [cIn, step.clause] [] (by omega), Nat.add_sub_cancel_left]
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    Option.getD_some, hstep_cl])
              (fun j hj u hu => by
                simp only [nextV2, nextV1, List.length_append, List.length_singleton] at hj
                by_cases hlt : j < prevV.length
                · have hu' : u ∈ prevV.getD j [] := by
                    dsimp only [nextV2, nextV1] at hu
                    rw [getD_append_left' (prevV ++ [[]]) _ [] (by simp; omega),
                      getD_append_left' prevV [[]] [] hlt] at hu
                    exact hu
                  obtain ⟨r, hrm, hr⟩ := hPivInv j hlt u hu'
                  exact ⟨r, Nat.lt_succ_of_lt hrm, hr⟩
                · by_cases heq1 : j = prevV.length
                  · subst heq1
                    have hgd : nextV2.getD prevV.length [] = [] := by
                      dsimp only [nextV2]
                      rw [getD_append_left' nextV1 [dagStepResolvedVars nextV1 step] []
                        (by simp [nextV1]), getD_append_self]
                      rfl
                    rw [hgd] at hu; cases hu
                  · have heq2 : j = prevV.length + 1 := by omega
                    subst heq2
                    have hlen1 : nextV1.length = prevV.length + 1 := by simp [nextV1]
                    have hgd : nextV2.getD (prevV.length + 1) [] = dagStepResolvedVars nextV1 step := by
                      dsimp only [nextV2]; rw [← hlen1, getD_append_self]; rfl
                    rw [hgd] at hu
                    have hres : u = v ∨ u ∈ nextV1.getD jPrev [] ∨ u ∈ nextV1.getD prevC.length [] := by
                      cases hlp : leftIsPrev
                      · simp only [step, hlp, Bool.false_eq_true, ↓reduceIte, dagStepResolvedVars] at hu
                        rcases List.mem_cons.mp hu with rfl | hlr
                        · exact Or.inl rfl
                        · rcases List.mem_append.mp hlr with hl | hr
                          · exact Or.inr (Or.inr hl)
                          · exact Or.inr (Or.inl hr)
                      · simp only [step, hlp, ↓reduceIte, dagStepResolvedVars] at hu
                        rcases List.mem_cons.mp hu with rfl | hlr
                        · exact Or.inl rfl
                        · rcases List.mem_append.mp hlr with hl | hr
                          · exact Or.inr (Or.inl hl)
                          · exact Or.inr (Or.inr hr)
                    rcases hres with rfl | hmL | hmR
                    · exact ⟨m, Nat.lt_succ_self m, hm_drop.2.1⟩
                    · have hmL' : u ∈ prevV.getD jPrev [] := by
                        dsimp only [nextV1] at hmL
                        rwa [getD_append_left' prevV [[]] [] (hVC ▸ hjPrev_lt)] at hmL
                      obtain ⟨r, hrm, hr⟩ := hPivInv jPrev (hVC ▸ hjPrev_lt) u hmL'
                      exact ⟨r, Nat.lt_succ_of_lt hrm, hr⟩
                    · have hmR' : u ∈ ([] : List (Fin n)) := by
                        dsimp only [nextV1] at hmR
                        rwa [← hVC, getD_append_self] at hmR
                      cases hmR')
              hm_drop.2.2 hv.2
            have hlen2 : (prevC ++ [cIn, step.clause]).length = prevC.length + 2 := by simp
            rw [hlen2] at ih_rec
            have hval_assoc : dagStepsValid cnf ((prevC ++ [cIn]) ++ [step.clause])
                (inputStepsToDAGAux (idxMap ++ [prevC.length + 1]) (prevC.length + 2) ss) = true := by
              simpa only [List.append_assoc, List.singleton_append] using ih_rec.1
            have hord_assoc : dagStepsOrdered π (nextV1 ++ [dagStepResolvedVars nextV1 step])
                (inputStepsToDAGAux (idxMap ++ [prevC.length + 1]) (prevC.length + 2) ss) = true :=
              ih_rec.2.1
            refine ⟨?_, ?_, fun _ => ?_⟩
            · dsimp only [inputStepsToDAGAux]
              simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true]
              exact ⟨decide_eq_true hcIn, hstep_val, hval_assoc⟩
            · dsimp only [inputStepsToDAGAux]
              simp only [dagStepsOrdered, dagStepResolvedVars, Bool.and_eq_true]
              exact ⟨rfl, hstep_ord, hord_assoc⟩
            · rcases hss_cases with hs_nil | hne'
              · simp only [inputStepsToDAGAux, hs_nil, List.getLast_singleton]
                exact ⟨by simp, hstep_cl⟩
              · obtain ⟨hds_ne, hds_last⟩ := ih_rec.2.2 hne'
                refine ⟨by simp [inputStepsToDAGAux], ?_⟩
                dsimp only [inputStepsToDAGAux]
                have hne1 : step :: inputStepsToDAGAux (idxMap ++ [prevC.length + 1])
                    (prevC.length + 2) ss ≠ [] := by simp
                rw [List.getLast_cons hne1, List.getLast_cons hds_ne, hds_last, List.getLast_cons hne']

/-- Any `InputResProof cnf` whose pivot variables are duplicate-free compiles to an
`OrderedResProof π cnf` of size at most `2 * ρ.size`. -/
theorem inputRes_nodupPivots_to_orderedRes {n : Nat} {cnf : CNF n} (ρ : InputResProof cnf)
    (hnd : (inputStepPivots ρ.steps).Nodup) :
    ∃ π : VarOrder n, ∃ σ : OrderedResProof π cnf, σ.size ≤ 2 * ρ.size := by
  let allPivs := inputStepPivots ρ.steps
  let ds := inputStepsToDAGAux [] 0 ρ.steps
  have hspec := inputStepsToDAGAux_spec cnf allPivs hnd ρ.steps [] [] [] [] 0
    rfl rfl (fun _ h => by simp at h) (fun _ h => by simp at h) rfl ρ.valid
  have hspec0 : dagStepsValid cnf [] ds = true ∧
      dagStepsOrdered (varOrderOfNodupList allPivs hnd) [] ds = true ∧
      (∀ (hne : ρ.steps ≠ []), ∃ hds : ds ≠ [],
        (ds.getLast hds).clause = (ρ.steps.getLast hne).clause) := by
    dsimp only [ds]
    simpa only [List.length_nil] using hspec
  obtain ⟨hds_ne, hds_last⟩ := hspec0.2.2 ρ.nonempty
  have hlast_nil : (ds.getLast hds_ne).clause = [] := by
    rw [hds_last]; exact ρ.last_nil
  refine ⟨varOrderOfNodupList allPivs hnd, ⟨⟨ds, hspec0.1, hds_ne, hlast_nil⟩, hspec0.2.1⟩, ?_⟩
  exact inputStepsToDAGAux_length_le [] 0 ρ.steps

/-- **Buresh-Oppenheim–Pitassi (2007) / Unit-to-Ordered Compilation (`UnitRes ≤_p OrderedRes`):**
Every `UnitResProof cnf` compiles constructively to an `OrderedResProof π cnf` of size at most
`2 * π.size`. -/
theorem unitRes_to_orderedRes {n : Nat} {cnf : CNF n} (u : UnitResProof cnf) :
    ∃ π : VarOrder n, ∃ σ : OrderedResProof π cnf, σ.size ≤ 2 * u.size := by
  obtain ⟨ρ, hsz, hnd⟩ := unitRes_to_nodupInputRes u
  obtain ⟨π, σ, hsz2⟩ := inputRes_nodupPivots_to_orderedRes ρ hnd
  exact ⟨π, σ, Nat.le_trans hsz2 (Nat.mul_le_mul_left 2 hsz)⟩

/-- Ordered Resolution polynomially simulates Unit Resolution. -/
theorem orderedRes_p_simulates_unitRes : PSimulates orderedResSystem unitResSystem := by
  refine ⟨2, 1, fun {n cnf} u => ?_⟩
  obtain ⟨π, σ, hsz⟩ := unitRes_to_orderedRes u
  refine ⟨⟨π, σ⟩, ?_⟩
  show σ.size ≤ 2 * (u.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one]
  omega

/-- Ordered Resolution polynomially simulates Input Resolution via Chang's equivalence. -/
theorem orderedRes_p_simulates_inputRes : PSimulates orderedResSystem inputResSystem :=
  PSimulates.trans orderedRes_p_simulates_unitRes unitRes_p_simulates_inputRes

/-! ### Subsection 4.4: Refutational Completeness of `TreeRes` and `OrderedRes` -/

private def dpllTreeVars {n : Nat} : DPLLTree n → List (Fin n)
  | .falsified _ => []
  | .branch v l r => v :: (dpllTreeVars l ++ dpllTreeVars r)

private def dpllTreeOrdered {n : Nat} (τ : VarOrder n) : DPLLTree n → Bool
  | .falsified _ => true
  | .branch v l r =>
      (dpllTreeVars l).all (fun u => decide ((τ.toFun v).val < (τ.toFun u).val)) &&
      (dpllTreeVars r).all (fun u => decide ((τ.toFun v).val < (τ.toFun u).val)) &&
      dpllTreeOrdered τ l && dpllTreeOrdered τ r

private theorem robpQueriedRun_shift' {n : Nat} (pref : List (List (Fin n)))
    (nds : List (ROBPNode n)) :
    ∀ (prev : List (List (Fin n))),
      robpQueriedRun (pref ++ prev) (nds.map (shiftROBPNode pref.length)) =
        pref ++ robpQueriedRun prev nds := by
  induction nds with
  | nil => intro _; rfl
  | cons nd nds ih =>
      intro prev
      have hstep : robpNodeQueriedVars (pref ++ prev) (shiftROBPNode pref.length nd) =
          robpNodeQueriedVars prev nd := by
        cases nd with
        | sink _ => rfl
        | branch v iF iT =>
            dsimp only [shiftROBPNode, robpNodeQueriedVars]
            rw [getD_append_right' pref prev [] (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              getD_append_right' pref prev [] (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [List.map_cons, robpQueriedRun, hstep, List.append_assoc]
      exact ih (prev ++ [robpNodeQueriedVars prev nd])

private theorem robpNodesOrdered_shift {n : Nat} (τ : VarOrder n) (pref : List (List (Fin n)))
    (nds : List (ROBPNode n)) :
    ∀ (prev : List (List (Fin n))),
      robpNodesOrdered τ prev nds = true →
      robpNodesOrdered τ (pref ++ prev) (nds.map (shiftROBPNode pref.length)) = true := by
  induction nds with
  | nil => intro _ _; rfl
  | cons nd nds ih =>
      intro prev ho
      simp only [robpNodesOrdered, Bool.and_eq_true] at ho
      have hno : robpNodeOrdered τ (pref ++ prev) (shiftROBPNode pref.length nd) = true := by
        cases nd with
        | sink _ => exact ho.1
        | branch v iF iT =>
            dsimp only [shiftROBPNode, robpNodeOrdered]
            rw [getD_append_right' pref prev [] (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              getD_append_right' pref prev [] (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact ho.1
      have hq : robpNodeQueriedVars (pref ++ prev) (shiftROBPNode pref.length nd) =
          robpNodeQueriedVars prev nd := by
        cases nd with
        | sink _ => rfl
        | branch v iF iT =>
            dsimp only [shiftROBPNode, robpNodeQueriedVars]
            rw [getD_append_right' pref prev [] (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              getD_append_right' pref prev [] (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [List.map_cons, robpNodesOrdered, Bool.and_eq_true, hno, hq, List.append_assoc]
      exact ⟨trivial, ih (prev ++ [robpNodeQueriedVars prev nd]) ho.2⟩

private theorem dpllToROBPNodes_ordered_spec {n : Nat} (τ : VarOrder n) :
    ∀ (t : DPLLTree n),
      dpllTreeOrdered τ t = true →
      let nds := dpllToROBPNodes t
      robpNodesOrdered τ [] nds = true ∧
      ∀ i < nds.length, ∀ u ∈ robpQueriedAt nds i, u ∈ dpllTreeVars t
  | .falsified _ => fun _ => ⟨rfl, fun i hi u hu => by
      have hi0 : i = 0 := by simp [dpllToROBPNodes] at hi; omega
      subst hi0; cases hu⟩
  | .branch v l r => fun hord => by
      simp only [dpllTreeOrdered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hord
      obtain ⟨⟨⟨hlAll, hrAll⟩, hlOrd⟩, hrOrd⟩ := hord
      obtain ⟨hlROrd, hlVars⟩ := dpllToROBPNodes_ordered_spec τ l hlOrd
      obtain ⟨hrROrd, hrVars⟩ := dpllToROBPNodes_ordered_spec τ r hrOrd
      let nl := dpllToROBPNodes l
      let nr := dpllToROBPNodes r
      have hposL : 0 < nl.length := by
        dsimp only [nl]; rw [dpllToROBPNodes_length]
        exact Nat.lt_of_lt_of_le l.one_le_leaves l.leaves_le_size
      have hposR : 0 < nr.length := by
        dsimp only [nr]; rw [dpllToROBPNodes_length]
        exact Nat.lt_of_lt_of_le r.one_le_leaves r.leaves_le_size
      have hrlenL : (robpQueriedRun [] nl).length = nl.length := by
        rw [robpQueriedRun_length', List.length_nil, Nat.zero_add]
      have hrlenR : (robpQueriedRun [] nr).length = nr.length := by
        rw [robpQueriedRun_length', List.length_nil, Nat.zero_add]
      let pref := nl ++ nr.map (shiftROBPNode nl.length)
      let nds := pref ++ [.branch v (nl.length - 1) (nl.length + nr.length - 1)]
      have hqPref : robpQueriedRun [] pref = robpQueriedRun [] nl ++ robpQueriedRun [] nr := by
        dsimp only [pref]
        rw [robpQueriedRun_append']
        have hsh := robpQueriedRun_shift' (robpQueriedRun [] nl) nr []
        rw [List.append_nil, hrlenL] at hsh
        exact hsh
      have hgetQL : (robpQueriedRun [] pref).getD (nl.length - 1) [] = robpQueriedAt nl (nl.length - 1) := by
        rw [hqPref, getD_append_left' _ _ [] (by rw [hrlenL]; omega)]; rfl
      have hgetQR : (robpQueriedRun [] pref).getD (nl.length + nr.length - 1) [] =
          robpQueriedAt nr (nr.length - 1) := by
        rw [hqPref, getD_append_right' (robpQueriedRun [] nl) (robpQueriedRun [] nr) []
          (by rw [hrlenL]; omega)]
        have hsub : nl.length + nr.length - 1 - (robpQueriedRun [] nl).length = nr.length - 1 := by
          rw [hrlenL]; omega
        rw [hsub]; rfl
      have hoPref : robpNodesOrdered τ [] pref = true := by
        dsimp only [pref]
        rw [robpNodesOrdered_append, hlROrd, Bool.true_and]
        have hsh := robpNodesOrdered_shift τ (robpQueriedRun [] nl) nr [] hrROrd
        rw [List.append_nil, hrlenL] at hsh
        exact hsh
      have hoRoot : robpNodeOrdered τ (robpQueriedRun [] pref)
          (.branch v (nl.length - 1) (nl.length + nr.length - 1)) = true := by
        dsimp only [robpNodeOrdered]
        rw [hgetQL, hgetQR]
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        have hlt_nl : nl.length - 1 < (dpllToROBPNodes l).length := by
          show nl.length - 1 < nl.length; omega
        have hlt_nr : nr.length - 1 < (dpllToROBPNodes r).length := by
          show nr.length - 1 < nr.length; omega
        exact ⟨fun u hu => hlAll u (hlVars (nl.length - 1) hlt_nl u hu),
          fun u hu => hrAll u (hrVars (nr.length - 1) hlt_nr u hu)⟩
      have hoNds : robpNodesOrdered τ [] nds = true := by
        dsimp only [nds]
        rw [robpNodesOrdered_append, hoPref, Bool.true_and]
        simp only [robpNodesOrdered, hoRoot, Bool.and_true]
      refine ⟨hoNds, fun i hi u hu => ?_⟩
      change u ∈ (robpQueriedRun [] nds).getD i [] at hu
      have hqNds : robpQueriedRun [] nds =
          robpQueriedRun [] pref ++ [v :: (robpQueriedAt nl (nl.length - 1) ++
            robpQueriedAt nr (nr.length - 1))] := by
        dsimp only [nds]
        rw [robpQueriedRun_append']
        simp only [robpQueriedRun, robpNodeQueriedVars, hgetQL, hgetQR]
      rw [hqNds] at hu
      have hprefLen : (robpQueriedRun [] pref).length = nl.length + nr.length := by
        rw [hqPref, List.length_append, hrlenL, hrlenR]
      have hndsLen : nds.length = nl.length + nr.length + 1 := by
        simp only [nds, pref, List.length_append, List.length_map, List.length_singleton]
      change i < nds.length at hi
      rw [hndsLen] at hi
      by_cases hltP : i < nl.length + nr.length
      · rw [getD_append_left' _ _ [] (by rw [hprefLen]; exact hltP), hqPref] at hu
        by_cases hltL : i < nl.length
        · rw [getD_append_left' _ _ [] (by rw [hrlenL]; exact hltL)] at hu
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (hlVars i hltL u hu))
        · rw [getD_append_right' (robpQueriedRun [] nl) (robpQueriedRun [] nr) []
            (by rw [hrlenL]; omega), hrlenL] at hu
          have hlt_sub : i - nl.length < (dpllToROBPNodes r).length := by
            show i - nl.length < nr.length; omega
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (hrVars (i - nl.length) hlt_sub u hu))
      · have heq : i = nl.length + nr.length := by omega
        subst heq
        rw [← hprefLen, getD_append_self] at hu
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hu
        dsimp only [dpllTreeVars]
        have hlt_nl : nl.length - 1 < (dpllToROBPNodes l).length := by
          show nl.length - 1 < nl.length; omega
        have hlt_nr : nr.length - 1 < (dpllToROBPNodes r).length := by
          show nr.length - 1 < nr.length; omega
        rcases List.mem_cons.mp hu with rfl | hlr
        · exact List.mem_cons_self
        · rcases List.mem_append.mp hlr with hl | hr
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hlVars (nl.length - 1) hlt_nl u hl))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hrVars (nr.length - 1) hlt_nr u hr))

private def findFalseClause {n : Nat} : CNF n → Assignment n → Clause n
  | [], _ => []
  | c :: cs, a => if !Clause.eval c a then c else findFalseClause cs a

private theorem findFalseClause_spec {n : Nat} :
    ∀ (cnf : CNF n) (a : Assignment n),
      CNF.eval cnf a = false →
      findFalseClause cnf a ∈ cnf ∧ Clause.eval (findFalseClause cnf a) a = false
  | [], _, h => by simp [CNF.eval] at h
  | c :: cs, a, h => by
      dsimp only [findFalseClause]
      cases hce : Clause.eval c a
      · simp only [Bool.not_false, ↓reduceIte]
        exact ⟨List.mem_cons_self, hce⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcs : CNF.eval cs a = false := by
          simpa [CNF.eval, hce] using h
        obtain ⟨hm, he⟩ := findFalseClause_spec cs a hcs
        exact ⟨List.mem_cons_of_mem _ hm, he⟩

private def assignOfPartial {n : Nat} (ρ : PartialAssign n) : Assignment n :=
  fun v => (ρ v).getD false

private def completeDPLLAux {n : Nat} (τ : VarOrder n) (cnf : CNF n) :
    Nat → PartialAssign n → DPLLTree n
  | 0, ρ => .falsified (findFalseClause cnf (assignOfPartial ρ))
  | k + 1, ρ =>
      if h : n - (k + 1) < n then
        let v := τ.invFun ⟨n - (k + 1), h⟩
        .branch v
          (completeDPLLAux τ cnf k (assignSet ρ v false))
          (completeDPLLAux τ cnf k (assignSet ρ v true))
      else
        .falsified []

private theorem completeDPLLAux_spec {n : Nat} (τ : VarOrder n) (cnf : CNF n)
    (hc : cnf.Unsatisfiable) :
    ∀ (k : Nat) (hk : k ≤ n) (ρ : PartialAssign n),
      (∀ i : Nat, (hi : i < n - k) → ρ (τ.invFun ⟨i, by omega⟩) ≠ none) →
      (∀ i : Nat, n - k ≤ i → (hi : i < n) → ρ (τ.invFun ⟨i, hi⟩) = none) →
      let t := completeDPLLAux τ cnf k ρ
      t.isValid cnf ρ = true ∧ t.leaves ≤ 2 ^ k ∧ dpllTreeOrdered τ t = true ∧
      ∀ u ∈ dpllTreeVars t, n - k ≤ (τ.toFun u).val
  | 0, hk, ρ, hset, _ => by
      let a := assignOfPartial ρ
      have hev : CNF.eval cnf a = false := hc a
      obtain ⟨hmem, hfal⟩ := findFalseClause_spec cnf a hev
      have hfb : (findFalseClause cnf a).falsifiedBy ρ = true := by
        refine falsifiedBy_of_forall_eval_false fun a' hext => ?_
        have haeq : a' = a := funext fun u => by
          have hu_lt : (τ.toFun u).val < n - 0 := by rw [Nat.sub_zero]; exact (τ.toFun u).isLt
          have hne := hset (τ.toFun u).val hu_lt
          have hfin : (⟨(τ.toFun u).val, by omega⟩ : Fin n) = τ.toFun u := Fin.ext rfl
          rw [hfin, τ.left_inv] at hne
          cases hru : ρ u with
          | none => exact absurd hru hne
          | some b =>
              have h1 := hext u b hru
              have h2 : a u = b := by simp [a, assignOfPartial, hru]
              rw [h1, h2]
        rw [haeq]; exact hfal
      dsimp only [completeDPLLAux, DPLLTree.isValid, DPLLTree.leaves, dpllTreeOrdered, dpllTreeVars]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hmem, hfb⟩, by simp, trivial, fun _ h => by cases h⟩
  | k + 1, hk, ρ, hset, hnone => by
      have hlt : n - (k + 1) < n := by omega
      let v := τ.invFun ⟨n - (k + 1), hlt⟩
      have hv_none : ρ v = none := hnone (n - (k + 1)) (Nat.le_refl _) hlt
      have hv_rank : (τ.toFun v).val = n - (k + 1) := by
        dsimp only [v]; rw [τ.right_inv]
      have hrec_cond : ∀ b : Bool,
          (∀ i : Nat, (hi : i < n - k) → (assignSet ρ v b) (τ.invFun ⟨i, by omega⟩) ≠ none) ∧
          (∀ i : Nat, n - k ≤ i → (hi : i < n) → (assignSet ρ v b) (τ.invFun ⟨i, hi⟩) = none) := by
        intro b
        refine ⟨fun i hi => ?_, fun i hi1 hi2 => ?_⟩
        · by_cases heq : i = n - (k + 1)
          · have hfe : (⟨i, by omega⟩ : Fin n) = ⟨n - (k + 1), hlt⟩ := Fin.ext heq
            rw [hfe]; dsimp only [v]; rw [assignSet_self]; simp
          · have hne : τ.invFun ⟨i, by omega⟩ ≠ v := fun h => by
              have h1 := congrArg τ.toFun h
              dsimp only [v] at h1
              rw [τ.right_inv, τ.right_inv] at h1
              exact heq (congrArg Fin.val h1)
            rw [assignSet_ne ρ hne]
            exact hset i (by omega)
        · have hne : τ.invFun ⟨i, hi2⟩ ≠ v := fun h => by
            have h1 := congrArg τ.toFun h
            dsimp only [v] at h1
            rw [τ.right_inv, τ.right_inv] at h1
            have h2 := congrArg Fin.val h1
            dsimp only at h2
            omega
          rw [assignSet_ne ρ hne]
          exact hnone i (by omega) hi2
      have ih0 := completeDPLLAux_spec τ cnf hc k (by omega) (assignSet ρ v false)
        (hrec_cond false).1 (hrec_cond false).2
      have ih1 := completeDPLLAux_spec τ cnf hc k (by omega) (assignSet ρ v true)
        (hrec_cond true).1 (hrec_cond true).2
      dsimp only [completeDPLLAux]
      simp only [hlt, ↓reduceDIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
        exact ⟨⟨hv_none, ih0.1⟩, ih1.1⟩
      · simp only [DPLLTree.leaves, Nat.pow_succ]
        have h0 := ih0.2.1; have h1 := ih1.2.1; dsimp only [v] at h0 h1 ⊢; omega
      · simp only [dpllTreeOrdered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨fun u hu => ?_, fun u hu => ?_⟩, ih0.2.2.1⟩, ih1.2.2.1⟩
        · have h0 := ih0.2.2.2 u hu; dsimp only [v] at h0 hv_rank; omega
        · have h1 := ih1.2.2.2 u hu; dsimp only [v] at h1 hv_rank; omega
      · intro u hu
        dsimp only [dpllTreeVars] at hu
        rcases List.mem_cons.mp hu with rfl | hlr
        · exact Nat.le_of_eq hv_rank.symm
        · rcases List.mem_append.mp hlr with hl | hr
          · have h0 := ih0.2.2.2 u hl; omega
          · have h1 := ih1.2.2.2 u hr; omega

private theorem treeResTree_size_plus_one_le {n : Nat} (t : TreeResTree n) :
    t.size + 1 ≤ 2 * t.leaves := by
  induction t with
  | leaf _ => simp [TreeResTree.size, TreeResTree.leaves]
  | resolve _ _ l r ihL ihR => simp only [TreeResTree.size, TreeResTree.leaves] at *; omega

/-- **Refutational Completeness of Tree-like Resolution (`treeRes_complete`):**
Every unsatisfiable `cnf : CNF n` admits a constructive `TreeResProof cnf` of size at most
`2 ^ (n + 1)`. -/
theorem treeRes_complete {n : Nat} {cnf : CNF n} (hc : cnf.Unsatisfiable) :
    ∃ t : TreeResProof cnf, t.tree.size ≤ 2 ^ (n + 1) := by
  let tD := completeDPLLAux (VarOrder.id n) cnf n (emptyAssign n)
  have hsp := completeDPLLAux_spec (VarOrder.id n) cnf hc n (Nat.le_refl n) (emptyAssign n)
    (fun i hi => by rw [Nat.sub_self] at hi; cases hi) (fun _ _ _ => rfl)
  let tr := dpllToTreeRes tD (emptyAssign n)
  have hv := dpllToTreeRes_valid tD (emptyAssign n) hsp.1
  have hnil : tr.rootClause = [] := dpllToTreeRes_root_nil hsp.1
  have hdl : tr.leaves ≤ tD.leaves := dpllToTreeRes_leaves_le tD (emptyAssign n)
  have hts : tr.size + 1 ≤ 2 * tr.leaves := treeResTree_size_plus_one_le tr
  have h2 : tD.leaves ≤ 2 ^ n := hsp.2.1
  refine ⟨⟨tr, hv.1, hnil⟩, ?_⟩
  show tr.size ≤ 2 ^ (n + 1)
  rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- **Fixed-Order Completeness of Ordered Resolution (`orderedRes_complete`):**
For EVERY variable ordering `π : VarOrder n` and every unsatisfiable `cnf : CNF n`, there exists
a valid `OrderedResProof π cnf` of size at most `2 ^ (n + 1)`. -/
theorem orderedRes_complete {n : Nat} (π : VarOrder n) {cnf : CNF n} (hc : cnf.Unsatisfiable) :
    ∃ p : OrderedResProof π cnf, p.size ≤ 2 ^ (n + 1) := by
  let τ := π.reverse
  let tD := completeDPLLAux τ cnf n (emptyAssign n)
  have hsp := completeDPLLAux_spec τ cnf hc n (Nat.le_refl n) (emptyAssign n)
    (fun i hi => by rw [Nat.sub_self] at hi; cases hi) (fun _ _ _ => rfl)
  have hro := (dpllToROBPNodes_ordered_spec τ tD hsp.2.2.1).1
  let B : OrderedSearchROBP τ cnf := ⟨dpllToSearchROBP ⟨tD, hsp.1⟩, hro⟩
  obtain ⟨p0, hp0⟩ := orderedSearchROBP_to_orderedRes B
  let p : OrderedResProof π cnf := OrderedResProof.castOrder π.reverse_reverse_toFun p0
  refine ⟨p, ?_⟩
  have hlen : B.size = tD.size := dpllToROBPNodes_length tD
  have hts : tD.size ≤ 2 * tD.leaves := dpllTree_size_le_two_mul_leaves tD
  have hsz : p.size = p0.size := rfl
  have h2 : tD.leaves ≤ 2 ^ n := hsp.2.1
  rw [Nat.pow_succ, Nat.mul_comm]; omega

/-- Existential refutational completeness of Ordered Resolution (`orderedResSystem`). -/
theorem orderedRes_complete_any {n : Nat} {cnf : CNF n} (hc : cnf.Unsatisfiable) :
    ∃ p : OrderedResAnyProof cnf, p.2.size ≤ 2 ^ (n + 1) :=
  let ⟨p, hp⟩ := orderedRes_complete (VarOrder.id n) hc
  ⟨⟨VarOrder.id n, p⟩, hp⟩

end PNP.SubResolutionHierarchyCore
