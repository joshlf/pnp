/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.Hall.Basic
import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize

/-!
# Autarkies, Lean Clause-Sets, Unique Lean-Kernel Decomposition, & Hall Deficiency

Formalizes the foundational structural theory of autarkies, lean clause-sets, resolution
usability, and clause-variable deficiency for propositional CNF formulas, grounded in:

- Oliver Kullmann (2003), *"Lean clause-sets: generalizations of minimally unsatisfiable
  clause-sets"*, *Discrete Applied Mathematics* 130(2):209–249,
  `doi:10.1016/S0166-218X(02)00406-7`.
- Ron Aharoni and Nathan Linial (1986), *"Minimal non-two-colorable hypergraphs and minimal
  unsatisfiable formulas"*, *Journal of Combinatorial Theory, Series A* 43(2):196–204,
  `doi:10.1016/0097-3165(86)90060-9`.
- Stefan Szeider (2004), *"Minimal unsatisfiable formulas with bounded clause-variable difference
  are fixed-parameter tractable"*, *Journal of Computer and System Sciences* 69(4):656–674,
  `doi:10.1016/j.jcss.2004.04.009`.

## Contents

1. **Partial Assignments, Clause/CNF Restriction, & the Autarky Monoid (`Section 1`):**
   - `PAssign n` (`PartialAssign n`), domain `passignDom`, clause/CNF restriction `reduceClause`
     and `reduceCNF`, extension `passignExtend`, and `IsAutarky F φ`.
   - Constructive satisfiability invariance (`autarky_preserves_sat`), autarky composition
     (`autarky_comp`, `AutarkyMonoid` laws), pure-literal autarkies (`pureLiteral_isAutarky`),
     and total satisfying assignments as total autarkies (`sat_totalPAssign_isAutarky`).
2. **Lean Clause-Sets & Constructive Unique Lean-Kernel Decomposition (`Section 2`):**
   - `IsLean F`, computable lean-kernel extraction `leanKernel F`, `largestAutarky F`, and
     `autarkPart F` yielding the unique disjoint decomposition `F = Lean(F) ⊔ Autark(F)`.
   - Proves `leanKernel_isLean`, `leanKernel_largest`, `leanKernel_unique`,
     `leanKernel_sat_iff`, and `sat_iff_leanKernel_empty` (`Satisfiable F ↔ leanKernel F = []`).
3. **Autarky Projection & Exact Resolution-Usability Characterization (`Section 3`):**
   - Proves that every `TreeResProof F` and every `DAGResProof F` projects onto `reduceCNF φ F`
     (hence onto `leanKernel F`) without increasing size, leaves, or width
     (`treeRes_project_to_leanKernel`, `dagRes_project_to_leanKernel`).
   - Proves Kullmann's exact theorem (`kullmann_leanKernel_iff_resUsable`,
     `kullmann_isLean_iff_all_resUsable`): a clause `c ∈ F` lies in `leanKernel F` if and only
     if `c` is usable as a leaf in a strict (weakening-free) tree resolution refutation of `F`.
4. **Minimally Unsatisfiable Formulas (`IsMU`), Hall's Matching, & Tarsi / Aharoni–Linial
   Theorem (`Section 4`):**
   - `IsMU F`, computable `extractMUCore F`, `isMU_implies_isLean`, `isMU_no_tautology`, and
     `isMU_no_subsumption`.
   - `deficiency F`, `finsetDeficiency S`, and `maxDeficiency F`.
   - `matchedCNF_sat`, `maxDeficiency_zero_implies_matched`, `maxDeficiency_zero_implies_sat`,
     strict proper-subset deficiency drop (`strict_deficiency_subcnf_of_isMU`), Tarsi's Lemma /
     Aharoni–Linial Theorem (`tarsi_aharoni_linial_mu_deficiency_pos`), and
     `maxDeficiency_eq_deficiency_of_isMU`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AutarkyAndLeanKernelCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Partial Assignments, Clause/CNF Restriction, & the Autarky Monoid -/

/-- Satisfiability of a CNF formula: existence of a total Boolean assignment evaluating to `true`. -/
def Satisfiable {n : Nat} (F : CNF n) : Prop :=
  ∃ a : Assignment n, F.eval a = true

/-- A CNF formula is unsatisfiable iff it is not satisfiable (choice-free over `Bool`). -/
theorem unsatisfiable_iff_not_satisfiable {n : Nat} (F : CNF n) :
    F.Unsatisfiable ↔ ¬ Satisfiable F := by
  constructor
  · rintro hunsat ⟨a, ha⟩
    have hf := hunsat a
    rw [hf] at ha
    cases ha
  · intro hnsat a
    cases ha : F.eval a with
    | false => rfl
    | true => exact False.elim (hnsat ⟨a, ha⟩)

/-- Satisfiability is antimonotone under clause-set inclusion. -/
theorem satisfiable_of_subset {n : Nat} {F₁ F₂ : CNF n}
    (hsub : ∀ c ∈ F₁, c ∈ F₂) (hsat : Satisfiable F₂) : Satisfiable F₁ := by
  obtain ⟨a, ha⟩ := hsat
  refine ⟨a, (CNF.eval_eq_true_iff F₁ a).mpr fun c hc => ?_⟩
  exact (CNF.eval_eq_true_iff F₂ a).mp ha c (hsub c hc)

/-- Unsatisfiability is monotone under clause-set inclusion. -/
theorem unsatisfiable_of_subset {n : Nat} {F₁ F₂ : CNF n}
    (hsub : ∀ c ∈ F₁, c ∈ F₂) (hunsat : F₁.Unsatisfiable) : F₂.Unsatisfiable := by
  rw [unsatisfiable_iff_not_satisfiable] at hunsat ⊢
  intro hsat
  exact hunsat (satisfiable_of_subset hsub hsat)

/-- Finite set of variable indices appearing in a clause `c`. -/
def clauseVars {n : Nat} (c : Clause n) : Finset (Fin n) :=
  (c.map Lit.var).toFinset

/-- Membership characterization of `clauseVars c`. -/
theorem mem_clauseVars {n : Nat} {c : Clause n} {v : Fin n} :
    v ∈ clauseVars c ↔ ∃ l ∈ c, l.var = v := by
  simp only [clauseVars, List.mem_toFinset, List.mem_map]

/-- Membership in `clauseVars c` phrased via explicit positive or negative literal occurrence. -/
theorem mem_clauseVars_iff_lit {n : Nat} {c : Clause n} {v : Fin n} :
    v ∈ clauseVars c ↔ ⟨v, true⟩ ∈ c ∨ ⟨v, false⟩ ∈ c := by
  rw [mem_clauseVars]
  constructor
  · rintro ⟨⟨u, b⟩, hl, rfl⟩
    cases b
    · exact Or.inr hl
    · exact Or.inl hl
  · rintro (ht | hf)
    · exact ⟨⟨v, true⟩, ht, rfl⟩
    · exact ⟨⟨v, false⟩, hf, rfl⟩

/-- The empty clause has empty variable set. -/
@[simp] theorem clauseVars_nil {n : Nat} : clauseVars ([] : Clause n) = ∅ := rfl

/-- Finite set of variable indices appearing in a CNF formula `F`. -/
def cnfVars {n : Nat} (F : CNF n) : Finset (Fin n) :=
  F.toFinset.biUnion clauseVars

/-- Membership characterization of `cnfVars F`. -/
theorem mem_cnfVars {n : Nat} {F : CNF n} {v : Fin n} :
    v ∈ cnfVars F ↔ ∃ c ∈ F, v ∈ clauseVars c := by
  simp only [cnfVars, Finset.mem_biUnion, List.mem_toFinset]

/-- The empty CNF has empty variable set. -/
@[simp] theorem cnfVars_nil {n : Nat} : cnfVars ([] : CNF n) = ∅ := by
  simp [cnfVars]

/-- Variable sets are monotone under clause inclusion. -/
theorem cnfVars_mono {n : Nat} {F₁ F₂ : CNF n} (hsub : ∀ c ∈ F₁, c ∈ F₂) :
    cnfVars F₁ ⊆ cnfVars F₂ := by
  intro v hv
  obtain ⟨c, hc, hvc⟩ := mem_cnfVars.mp hv
  exact mem_cnfVars.mpr ⟨c, hsub c hc, hvc⟩

/-- Partial Boolean assignment over `n` variables (alias for `PartialAssign n`). -/
abbrev PAssign (n : Nat) := PartialAssign n

/-- Domain of a partial assignment `φ`: the finite set of variables assigned `some b`. -/
def passignDom {n : Nat} (φ : PAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun v => (φ v).isSome

/-- Membership in `passignDom φ` iff `φ v` is `some b` for some Boolean `b`. -/
theorem mem_passignDom_iff {n : Nat} (φ : PAssign n) (v : Fin n) :
    v ∈ passignDom φ ↔ ∃ b : Bool, φ v = some b := by
  simp only [passignDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]

/-- Test whether partial assignment `φ` satisfies literal `l`. -/
def litSatisfiedBy {n : Nat} (φ : PAssign n) (l : Lit n) : Bool :=
  φ l.var == some l.sign

/-- Characterization of `litSatisfiedBy φ l = true`. -/
theorem litSatisfiedBy_iff {n : Nat} (φ : PAssign n) (l : Lit n) :
    litSatisfiedBy φ l = true ↔ φ l.var = some l.sign := by
  simp only [litSatisfiedBy, beq_iff_eq]

/-- Test whether partial assignment `φ` satisfies at least one literal of clause `c`. -/
def clauseSatisfiedBy {n : Nat} (φ : PAssign n) (c : Clause n) : Bool :=
  c.any fun l => litSatisfiedBy φ l

/-- Characterization of `clauseSatisfiedBy φ c = true`. -/
theorem clauseSatisfiedBy_iff {n : Nat} (φ : PAssign n) (c : Clause n) :
    clauseSatisfiedBy φ c = true ↔ ∃ l ∈ c, φ l.var = some l.sign := by
  simp only [clauseSatisfiedBy, List.any_eq_true, litSatisfiedBy_iff]

/-- The empty clause is never satisfied by any partial assignment. -/
@[simp] theorem clauseSatisfiedBy_nil {n : Nat} (φ : PAssign n) :
    clauseSatisfiedBy φ ([] : Clause n) = false := rfl

/-- Test whether partial assignment `φ` touches (assigns any variable occurring in) clause `c`. -/
def clauseTouches {n : Nat} (φ : PAssign n) (c : Clause n) : Bool :=
  c.any fun l => (φ l.var).isSome

/-- Characterization of `clauseTouches φ c = true`. -/
theorem clauseTouches_iff {n : Nat} (φ : PAssign n) (c : Clause n) :
    clauseTouches φ c = true ↔ ∃ l ∈ c, l.var ∈ passignDom φ := by
  simp only [clauseTouches, List.any_eq_true, passignDom, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- A clause does not touch `φ` iff every literal's variable is unassigned by `φ`. -/
theorem clauseTouches_eq_false_iff {n : Nat} (φ : PAssign n) (c : Clause n) :
    clauseTouches φ c = false ↔ ∀ l ∈ c, φ l.var = none := by
  constructor
  · intro h l hl
    cases hφ : φ l.var with
    | none => rfl
    | some b =>
        exfalso
        have ht : clauseTouches φ c = true :=
          (clauseTouches_iff φ c).mpr ⟨l, hl, (mem_passignDom_iff φ l.var).mpr ⟨b, hφ⟩⟩
        rw [ht] at h
        cases h
  · intro h
    cases ht : clauseTouches φ c with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨l, hl, hdom⟩ := (clauseTouches_iff φ c).mp ht
        obtain ⟨b, hb⟩ := (mem_passignDom_iff φ l.var).mp hdom
        rw [h l hl] at hb
        cases hb

/-- Every clause satisfied by `φ` is touched by `φ`. -/
theorem clauseTouches_of_satisfiedBy {n : Nat} {φ : PAssign n} {c : Clause n}
    (hsat : clauseSatisfiedBy φ c = true) : clauseTouches φ c = true := by
  obtain ⟨l, hl, hφ⟩ := (clauseSatisfiedBy_iff φ c).mp hsat
  exact (clauseTouches_iff φ c).mpr ⟨l, hl, (mem_passignDom_iff φ l.var).mpr ⟨l.sign, hφ⟩⟩

/-- Restrict a single clause under partial assignment `φ`: returns `none` if `c` is satisfied
by `φ`, and otherwise `some c'` where all literals falsified by `φ` have been removed. -/
def reduceClause {n : Nat} (φ : PAssign n) (c : Clause n) : Option (Clause n) :=
  if clauseSatisfiedBy φ c then none
  else some (c.filter fun l => !l.falsifiedBy φ)

/-- Restrict a CNF formula under partial assignment `φ`, dropping satisfied clauses and
shrinking remaining clauses by deleting falsified literals. -/
def reduceCNF {n : Nat} (φ : PAssign n) (F : CNF n) : CNF n :=
  F.filterMap (reduceClause φ)

/-- Extend a partial assignment `φ` to a total assignment using `a` on unassigned variables. -/
def passignExtend {n : Nat} (φ : PAssign n) (a : Assignment n) : Assignment n :=
  fun v => match φ v with
    | some b => b
    | none => a v

/-- If `c` is satisfied by `φ`, then `c` evaluates to `true` under `passignExtend φ a`. -/
theorem eval_extend_of_satisfiedBy {n : Nat} {φ : PAssign n} {c : Clause n}
    (hsat : clauseSatisfiedBy φ c = true) (a : Assignment n) :
    c.eval (passignExtend φ a) = true := by
  obtain ⟨l, hl, hφ⟩ := (clauseSatisfiedBy_iff φ c).mp hsat
  refine (Clause.eval_eq_true_iff c (passignExtend φ a)).mpr ⟨l, hl, ?_⟩
  simp only [Lit.eval, passignExtend, hφ, beq_self_eq_true]

/-- If `c` does not touch `φ`, then `c` evaluates identically under `passignExtend φ a` and `a`. -/
theorem eval_extend_of_not_touches {n : Nat} {φ : PAssign n} {c : Clause n}
    (hnt : clauseTouches φ c = false) (a : Assignment n) :
    c.eval (passignExtend φ a) = c.eval a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      have hall := (clauseTouches_eq_false_iff φ (l :: ls)).mp hnt
      simp only [Clause.eval_cons]
      have hl : l.eval (passignExtend φ a) = l.eval a := by
        simp only [Lit.eval, passignExtend, hall l List.mem_cons_self]
      rw [hl, ih ((clauseTouches_eq_false_iff φ ls).mpr fun l' hl' => hall l' (List.mem_cons_of_mem l hl'))]

/-- When `reduceClause φ c = some c'`, `c'` evaluates under `a` identically to `c` under
`passignExtend φ a`. -/
theorem eval_reduceClause {n : Nat} {φ : PAssign n} {c c' : Clause n}
    (hred : reduceClause φ c = some c') (a : Assignment n) :
    c'.eval a = c.eval (passignExtend φ a) := by
  dsimp only [reduceClause] at hred
  cases hsat : clauseSatisfiedBy φ c with
  | true => simp [hsat] at hred
  | false =>
      simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hred
      subst hred
      cases hev : Clause.eval (c.filter fun l => !l.falsifiedBy φ) a with
      | true =>
          obtain ⟨l, hl, hla⟩ := (Clause.eval_eq_true_iff _ a).mp hev
          obtain ⟨hlc, hnf⟩ := List.mem_filter.mp hl
          have hnone : φ l.var = none := by
            cases hφ : φ l.var with
            | none => rfl
            | some b =>
                exfalso
                by_cases hbs : b = l.sign
                · subst hbs
                  have hs := (clauseSatisfiedBy_iff φ c).mpr ⟨l, hlc, hφ⟩
                  rw [hs] at hsat
                  cases hsat
                · have hbn : b = !l.sign := by
                    cases b <;> cases hs : l.sign <;> simp_all
                  subst hbn
                  simp only [Lit.falsifiedBy, hφ, beq_self_eq_true, Bool.not_true] at hnf
                  cases hnf
          symm
          refine (Clause.eval_eq_true_iff c (passignExtend φ a)).mpr ⟨l, hlc, ?_⟩
          simpa only [Lit.eval, passignExtend, hnone] using hla
      | false =>
          symm
          cases hce : c.eval (passignExtend φ a) with
          | false => rfl
          | true =>
              exfalso
              obtain ⟨l, hlc, hla⟩ := (Clause.eval_eq_true_iff c (passignExtend φ a)).mp hce
              have hnone : φ l.var = none := by
                cases hφ : φ l.var with
                | none => rfl
                | some b =>
                    simp only [Lit.eval, passignExtend, hφ, beq_iff_eq] at hla
                    subst hla
                    have hs := (clauseSatisfiedBy_iff φ c).mpr ⟨l, hlc, hφ⟩
                    rw [hs] at hsat
                    cases hsat
              have hmem : l ∈ c.filter (fun l => !l.falsifiedBy φ) := by
                refine List.mem_filter.mpr ⟨hlc, ?_⟩
                simp [Lit.falsifiedBy, hnone]
              have hlt : l.eval a = true := by
                simpa only [Lit.eval, passignExtend, hnone] using hla
              have htr := (Clause.eval_eq_true_iff _ a).mpr ⟨l, hmem, hlt⟩
              rw [hev] at htr
              cases htr

/-- Exact semantic restriction identity for `reduceCNF`: evaluating `reduceCNF φ F` under `a`
equals evaluating `F` under `passignExtend φ a`. -/
theorem eval_reduceCNF {n : Nat} (φ : PAssign n) (F : CNF n) (a : Assignment n) :
    (reduceCNF φ F).eval a = F.eval (passignExtend φ a) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [reduceCNF, List.filterMap_cons]
      cases hred : reduceClause φ c with
      | none =>
          have hsat : clauseSatisfiedBy φ c = true := by
            dsimp only [reduceClause] at hred
            cases hs : clauseSatisfiedBy φ c <;> simp [hs] at hred ⊢
          simp only [CNF.eval, List.all_cons, eval_extend_of_satisfiedBy hsat a,
            Bool.true_and]
          exact ih
      | some c' =>
          simp only [CNF.eval, List.all_cons]
          rw [eval_reduceClause hred a]
          have ih' : (List.filterMap (reduceClause φ) cs).all (fun d => d.eval a) =
              cs.all (fun d => d.eval (passignExtend φ a)) := ih
          rw [ih']

/-- Satisfiability of `reduceCNF φ F` always implies satisfiability of `F` for any `φ`. -/
theorem satisfiable_of_reduceCNF_satisfiable {n : Nat} {φ : PAssign n} {F : CNF n}
    (hsat : Satisfiable (reduceCNF φ F)) : Satisfiable F := by
  obtain ⟨a, ha⟩ := hsat
  exact ⟨passignExtend φ a, by rwa [← eval_reduceCNF φ F a]⟩

/-- An **autarky** of `F` is a partial assignment `φ` that satisfies every clause of `F`
whose variables it touches (Kullmann 2003, Definition 3.1). -/
def IsAutarky {n : Nat} (F : CNF n) (φ : PAssign n) : Prop :=
  ∀ c ∈ F, clauseTouches φ c = true → clauseSatisfiedBy φ c = true

/-- Computable Boolean checker for `IsAutarky F φ`. -/
def isAutarkyBool {n : Nat} (F : CNF n) (φ : PAssign n) : Bool :=
  F.all fun c => !clauseTouches φ c || clauseSatisfiedBy φ c

/-- `isAutarkyBool F φ = true` iff `IsAutarky F φ`. -/
theorem isAutarkyBool_eq_true_iff {n : Nat} (F : CNF n) (φ : PAssign n) :
    isAutarkyBool F φ = true ↔ IsAutarky F φ := by
  simp only [isAutarkyBool, IsAutarky, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h c hc ht
    rcases h c hc with hf | hs
    · rw [hf] at ht; cases ht
    · exact hs
  · intro h c hc
    cases ht : clauseTouches φ c with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h c hc ht)

/-- Under an autarky `φ` of `F`, any clause `c ∈ F` not satisfied by `φ` is untouched by `φ`
and survives `reduceClause φ` verbatim. -/
theorem reduceClause_of_isAutarky_unsat {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) {c : Clause n} (hc : c ∈ F) (hnsat : clauseSatisfiedBy φ c = false) :
    reduceClause φ c = some c := by
  have hnt : clauseTouches φ c = false := by
    cases ht : clauseTouches φ c with
    | false => rfl
    | true =>
        have hs := haut c hc ht
        rw [hs] at hnsat
        cases hnsat
  have hall := (clauseTouches_eq_false_iff φ c).mp hnt
  dsimp only [reduceClause]
  rw [hnsat]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  refine List.filter_eq_self.mpr fun l hl => ?_
  simp only [Lit.falsifiedBy, hall l hl]
  rfl

/-- Under an autarky `φ` of `F`, `reduceCNF φ F` is simply the sublist of clauses of `F`
not satisfied by `φ`. -/
theorem reduceCNF_eq_filter_of_isAutarky {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) :
    reduceCNF φ F = F.filter fun c => !clauseSatisfiedBy φ c := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      have haut' : IsAutarky cs φ := fun d hd => haut d (List.mem_cons_of_mem c hd)
      simp only [reduceCNF, List.filterMap_cons, List.filter_cons]
      cases hsat : clauseSatisfiedBy φ c with
      | true =>
          have hred : reduceClause φ c = none := by simp [reduceClause, hsat]
          simp only [hred, hsat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih haut'
      | false =>
          have hred : reduceClause φ c = some c :=
            reduceClause_of_isAutarky_unsat haut List.mem_cons_self hsat
          simp only [hred, hsat, Bool.not_false, ↓reduceIte]
          exact congrArg (List.cons c) (ih haut')

/-- Membership in `reduceCNF φ F` when `φ` is an autarky of `F`. -/
theorem mem_reduceCNF_of_isAutarky {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) {c : Clause n} :
    c ∈ reduceCNF φ F ↔ c ∈ F ∧ clauseSatisfiedBy φ c = false := by
  rw [reduceCNF_eq_filter_of_isAutarky haut, List.mem_filter]
  simp

/-- Applying an autarky produces a sub-CNF of `F`. -/
theorem reduceCNF_subset_of_isAutarky {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) : ∀ c ∈ reduceCNF φ F, c ∈ F := fun _ hc =>
  ((mem_reduceCNF_of_isAutarky haut).mp hc).1

/-- Applying an autarky never increases the number of clauses in `F`. -/
theorem reduceCNF_length_le_of_isAutarky {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) : (reduceCNF φ F).length ≤ F.length := by
  rw [reduceCNF_eq_filter_of_isAutarky haut]
  exact List.length_filter_le _ _

/-- An autarky strictly decreases clause count iff it satisfies at least one clause of `F`. -/
theorem reduceCNF_length_lt_iff_exists_sat {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) :
    (reduceCNF φ F).length < F.length ↔ ∃ c ∈ F, clauseSatisfiedBy φ c = true := by
  rw [reduceCNF_eq_filter_of_isAutarky haut]
  constructor
  · intro hlt
    by_contra hnone
    push Not at hnone
    have heq : F.filter (fun c => !clauseSatisfiedBy φ c) = F :=
      List.filter_eq_self.mpr fun c hc => by
        cases hs : clauseSatisfiedBy φ c with
        | false => rfl
        | true => exact False.elim (hnone c hc hs)
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  · rintro ⟨c, hc, hsat⟩
    induction F with
    | nil => cases hc
    | cons d ds ih =>
        have haut' : IsAutarky ds φ := fun e he => haut e (List.mem_cons_of_mem d he)
        rcases List.mem_cons.mp hc with rfl | hds
        · simp only [List.filter_cons, hsat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hle := List.length_filter_le (fun x => !clauseSatisfiedBy φ x) ds
          omega
        · have hlt := ih haut' hds
          simp only [List.filter_cons, List.length_cons]
          cases hd : clauseSatisfiedBy φ d
          · simp only [Bool.not_false, ↓reduceIte, List.length_cons]; omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega

/-- Every autarky of `F` is also an autarky of any sub-CNF `F' ⊆ F`. -/
theorem isAutarky_of_subset {n : Nat} {F' F : CNF n} {φ : PAssign n}
    (hsub : ∀ c ∈ F', c ∈ F) (haut : IsAutarky F φ) : IsAutarky F' φ :=
  fun c hc ht => haut c (hsub c hc) ht

/-- **Satisfiability Invariance under Autarkies (constructive):**
if `φ` is an autarky of `F`, then `F` is satisfiable iff `reduceCNF φ F` is satisfiable. -/
theorem autarky_preserves_sat {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) : Satisfiable F ↔ Satisfiable (reduceCNF φ F) :=
  ⟨satisfiable_of_subset (reduceCNF_subset_of_isAutarky haut),
   satisfiable_of_reduceCNF_satisfiable⟩

/-- **Composition of Partial Assignments:** `compPAssign φ ψ` applies `φ` first and falls back
to `ψ` on variables unassigned by `φ`. -/
def compPAssign {n : Nat} (φ ψ : PAssign n) : PAssign n :=
  fun v => match φ v with
    | some b => some b
    | none => ψ v

/-- Left identity of `compPAssign` with `emptyAssign n`. -/
@[simp] theorem compPAssign_empty_left {n : Nat} (φ : PAssign n) :
    compPAssign (emptyAssign n) φ = φ := rfl

/-- Right identity of `compPAssign` with `emptyAssign n`. -/
@[simp] theorem compPAssign_empty_right {n : Nat} (φ : PAssign n) :
    compPAssign φ (emptyAssign n) = φ := by
  funext v
  dsimp only [compPAssign, emptyAssign]
  cases φ v <;> rfl

/-- Associativity of `compPAssign`. -/
theorem compPAssign_assoc {n : Nat} (φ ψ χ : PAssign n) :
    compPAssign (compPAssign φ ψ) χ = compPAssign φ (compPAssign ψ χ) := by
  funext v
  dsimp only [compPAssign]
  cases φ v <;> rfl

/-- The empty partial assignment is an autarky of every CNF formula. -/
theorem emptyAssign_isAutarky {n : Nat} (F : CNF n) : IsAutarky F (emptyAssign n) := by
  intro c _ ht
  obtain ⟨l, _, hdom⟩ := (clauseTouches_iff (emptyAssign n) c).mp ht
  obtain ⟨b, hb⟩ := (mem_passignDom_iff (emptyAssign n) l.var).mp hdom
  cases hb

/-- **Autarky Composition Law:** composing an autarky `φ` for `F` with an autarky `ψ` for
`reduceCNF φ F` yields an autarky `compPAssign φ ψ` for `F`, and reduction commutes with
composition. -/
theorem autarky_comp {n : Nat} {F : CNF n} {φ ψ : PAssign n}
    (hφ : IsAutarky F φ) (hψ : IsAutarky (reduceCNF φ F) ψ) :
    IsAutarky F (compPAssign φ ψ) ∧
      reduceCNF (compPAssign φ ψ) F = reduceCNF ψ (reduceCNF φ F) := by
  have hcomp : IsAutarky F (compPAssign φ ψ) := by
    intro c hc ht
    cases htφ : clauseTouches φ c with
    | true =>
        obtain ⟨l, hl, hlφ⟩ := (clauseSatisfiedBy_iff φ c).mp (hφ c hc htφ)
        refine (clauseSatisfiedBy_iff (compPAssign φ ψ) c).mpr ⟨l, hl, ?_⟩
        simp only [compPAssign, hlφ]
    | false =>
        have hnsat : clauseSatisfiedBy φ c = false := by
          cases hs : clauseSatisfiedBy φ c with
          | false => rfl
          | true =>
              have := clauseTouches_of_satisfiedBy hs
              rw [this] at htφ; cases htφ
        have hc_red : c ∈ reduceCNF φ F := (mem_reduceCNF_of_isAutarky hφ).mpr ⟨hc, hnsat⟩
        have hall_none := (clauseTouches_eq_false_iff φ c).mp htφ
        have htψ : clauseTouches ψ c = true := by
          obtain ⟨l, hl, hdom⟩ := (clauseTouches_iff (compPAssign φ ψ) c).mp ht
          obtain ⟨b, hb⟩ := (mem_passignDom_iff (compPAssign φ ψ) l.var).mp hdom
          simp only [compPAssign, hall_none l hl] at hb
          exact (clauseTouches_iff ψ c).mpr ⟨l, hl, (mem_passignDom_iff ψ l.var).mpr ⟨b, hb⟩⟩
        obtain ⟨l, hl, hlψ⟩ := (clauseSatisfiedBy_iff ψ c).mp (hψ c hc_red htψ)
        refine (clauseSatisfiedBy_iff (compPAssign φ ψ) c).mpr ⟨l, hl, ?_⟩
        simp only [compPAssign, hall_none l hl, hlψ]
  refine ⟨hcomp, ?_⟩
  rw [reduceCNF_eq_filter_of_isAutarky hcomp, reduceCNF_eq_filter_of_isAutarky hψ,
    reduceCNF_eq_filter_of_isAutarky hφ, List.filter_filter]
  refine List.filter_congr fun c hc => ?_
  cases hsatφ : clauseSatisfiedBy φ c with
  | true =>
      obtain ⟨l, hl, hlφ⟩ := (clauseSatisfiedBy_iff φ c).mp hsatφ
      have hscomp : clauseSatisfiedBy (compPAssign φ ψ) c = true :=
        (clauseSatisfiedBy_iff (compPAssign φ ψ) c).mpr ⟨l, hl, by simp [compPAssign, hlφ]⟩
      simp [hscomp]
  | false =>
      have hntφ : clauseTouches φ c = false := by
        cases htφ : clauseTouches φ c with
        | false => rfl
        | true =>
            have hs := hφ c hc htφ
            rw [hs] at hsatφ; cases hsatφ
      have hall_none := (clauseTouches_eq_false_iff φ c).mp hntφ
      have heq : clauseSatisfiedBy (compPAssign φ ψ) c = clauseSatisfiedBy ψ c := by
        cases h1 : clauseSatisfiedBy (compPAssign φ ψ) c <;> cases h2 : clauseSatisfiedBy ψ c
        · rfl
        · obtain ⟨l, hl, hlψ⟩ := (clauseSatisfiedBy_iff ψ c).mp h2
          have := (clauseSatisfiedBy_iff (compPAssign φ ψ) c).mpr
            ⟨l, hl, by simp [compPAssign, hall_none l hl, hlψ]⟩
          rw [this] at h1; cases h1
        · obtain ⟨l, hl, hlcomp⟩ := (clauseSatisfiedBy_iff (compPAssign φ ψ) c).mp h1
          simp only [compPAssign, hall_none l hl] at hlcomp
          have := (clauseSatisfiedBy_iff ψ c).mpr ⟨l, hl, hlcomp⟩
          rw [this] at h2; cases h2
        · rfl
      simp [heq]

/-- Bundled autarky of a CNF formula `F`, forming the **Autarky Monoid** under `compPAssign`
with identity `emptyAssign n`. -/
structure Autarky {n : Nat} (F : CNF n) where
  assign : PAssign n
  isAutarky : IsAutarky F assign

/-- Identity element of the autarky monoid `Autarky F`. -/
def Autarky.id {n : Nat} (F : CNF n) : Autarky F :=
  ⟨emptyAssign n, emptyAssign_isAutarky F⟩

/-- Binary composition in the autarky monoid `Autarky F`. -/
def Autarky.comp {n : Nat} {F : CNF n} (α β : Autarky F) : Autarky F :=
  ⟨compPAssign α.assign β.assign,
   (autarky_comp α.isAutarky
     (isAutarky_of_subset (reduceCNF_subset_of_isAutarky α.isAutarky) β.isAutarky)).1⟩

/-- Extensionality for `Autarky F`. -/
theorem Autarky.ext {n : Nat} {F : CNF n} {α β : Autarky F}
    (h : α.assign = β.assign) : α = β := by
  cases α; cases β; cases h; rfl

/-- Left identity law in the autarky monoid. -/
theorem Autarky.id_comp {n : Nat} {F : CNF n} (α : Autarky F) :
    (Autarky.id F).comp α = α :=
  Autarky.ext (compPAssign_empty_left α.assign)

/-- Right identity law in the autarky monoid. -/
theorem Autarky.comp_id {n : Nat} {F : CNF n} (α : Autarky F) :
    α.comp (Autarky.id F) = α :=
  Autarky.ext (compPAssign_empty_right α.assign)

/-- Associativity law in the autarky monoid. -/
theorem Autarky.comp_assoc {n : Nat} {F : CNF n} (α β γ : Autarky F) :
    (α.comp β).comp γ = α.comp (β.comp γ) :=
  Autarky.ext (compPAssign_assoc α.assign β.assign γ.assign)

/-- Single-literal partial assignment setting `l.var` to `l.sign`. -/
def unitPAssign {n : Nat} (l : Lit n) : PAssign n :=
  assignSet (emptyAssign n) l.var l.sign

/-- Pure-literal predicate: the negated literal `negLit l` occurs in no clause of `F`. -/
def IsPureLiteral {n : Nat} (F : CNF n) (l : Lit n) : Prop :=
  ∀ c ∈ F, negLit l ∉ c

/-- Every pure literal `l` in `F` induces a 1-variable autarky `unitPAssign l`. -/
theorem pureLiteral_isAutarky {n : Nat} {F : CNF n} {l : Lit n}
    (hpure : IsPureLiteral F l) : IsAutarky F (unitPAssign l) := by
  intro c hc ht
  obtain ⟨lt, hlt, hdom⟩ := (clauseTouches_iff (unitPAssign l) c).mp ht
  obtain ⟨b, hb⟩ := (mem_passignDom_iff (unitPAssign l) lt.var).mp hdom
  have hvar : lt.var = l.var := by
    by_contra hne
    dsimp only [unitPAssign] at hb
    rw [assignSet_ne (emptyAssign n) hne] at hb
    cases hb
  have hsign : lt.sign = l.sign := by
    by_contra hne
    have hlt_eq : lt = negLit l := by
      rcases lt with ⟨v, s⟩
      rcases l with ⟨v', s'⟩
      dsimp only at hvar hne
      subst hvar
      cases s <;> cases s' <;> simp_all [negLit]
    exact hpure c hc (hlt_eq ▸ hlt)
  refine (clauseSatisfiedBy_iff (unitPAssign l) c).mpr ⟨lt, hlt, ?_⟩
  dsimp only [unitPAssign]
  rw [hvar, assignSet_self, hsign]

/-- Lift a total Boolean assignment `a : Assignment n` to a everywhere-defined `PAssign n`. -/
def totalPAssign {n : Nat} (a : Assignment n) : PAssign n :=
  fun v => some (a v)

/-- Every satisfying total assignment `a` of `F` is a total autarky reducing `F` to `[]`. -/
theorem sat_totalPAssign_isAutarky {n : Nat} {F : CNF n} {a : Assignment n}
    (ha : F.eval a = true) :
    IsAutarky F (totalPAssign a) ∧ reduceCNF (totalPAssign a) F = [] := by
  have hsat : ∀ c ∈ F, clauseSatisfiedBy (totalPAssign a) c = true := by
    intro c hc
    obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c a).mp ((CNF.eval_eq_true_iff F a).mp ha c hc)
    refine (clauseSatisfiedBy_iff (totalPAssign a) c).mpr ⟨l, hl, ?_⟩
    simp only [Lit.eval, beq_iff_eq] at hlev
    simp only [totalPAssign, hlev]
  have haut : IsAutarky F (totalPAssign a) := fun c hc _ => hsat c hc
  refine ⟨haut, ?_⟩
  rw [reduceCNF_eq_filter_of_isAutarky haut]
  refine List.filter_eq_nil_iff.mpr fun c hc => ?_
  simp [hsat c hc]

/-! ## Section 2: Lean Clause-Sets & Constructive Unique Lean-Kernel Decomposition -/

/-- A CNF formula `F` is **lean** iff every autarky of `F` leaves `F` completely unchanged
(Kullmann 2003, Definition 3.8). -/
def IsLean {n : Nat} (F : CNF n) : Prop :=
  ∀ φ : PAssign n, IsAutarky F φ → reduceCNF φ F = F

/-- `IsLean F` iff no autarky of `F` satisfies any clause of `F`. -/
theorem isLean_iff_no_satisfied_clause {n : Nat} (F : CNF n) :
    IsLean F ↔ ∀ φ : PAssign n, IsAutarky F φ → ∀ c ∈ F, clauseSatisfiedBy φ c = false := by
  constructor
  · intro hlean φ haut c hc
    have hred := hlean φ haut
    have hlt := reduceCNF_length_lt_iff_exists_sat haut
    cases hs : clauseSatisfiedBy φ c with
    | false => rfl
    | true =>
        exfalso
        have hlen := hlt.mpr ⟨c, hc, hs⟩
        rw [hred] at hlen
        exact Nat.lt_irrefl _ hlen
  · intro h φ haut
    rw [reduceCNF_eq_filter_of_isAutarky haut]
    exact List.filter_eq_self.mpr fun c hc => by simp [h φ haut c hc]

/-- `IsLean F` iff no autarky of `F` touches any clause of `F`. -/
theorem isLean_iff_no_touched_clause {n : Nat} (F : CNF n) :
    IsLean F ↔ ∀ φ : PAssign n, IsAutarky F φ → ∀ c ∈ F, clauseTouches φ c = false := by
  rw [isLean_iff_no_satisfied_clause]
  constructor
  · intro h φ haut c hc
    cases ht : clauseTouches φ c with
    | false => rfl
    | true =>
        have hs := haut c hc ht
        rw [h φ haut c hc] at hs
        cases hs
  · intro h φ haut c hc
    cases hs : clauseSatisfiedBy φ c with
    | false => rfl
    | true =>
        have ht := clauseTouches_of_satisfiedBy hs
        rw [h φ haut c hc] at ht
        cases ht

/-- Computable enumeration of all `3 ^ n` partial assignments over `n` variables. -/
def allPAssigns : (n : Nat) → List (PAssign n)
  | 0 => [fun v => nomatch v]
  | n + 1 =>
      let rest := allPAssigns n
      (rest.map fun φ => Fin.cases none φ) ++
      (rest.map fun φ => Fin.cases (some false) φ) ++
      (rest.map fun φ => Fin.cases (some true) φ)

/-- Completeness of `allPAssigns n`: every `φ : PAssign n` appears in `allPAssigns n`. -/
theorem mem_allPAssigns {n : Nat} (φ : PAssign n) : φ ∈ allPAssigns n := by
  induction n with
  | zero =>
      dsimp only [allPAssigns]
      refine List.mem_singleton.mpr ?_
      funext v
      exact nomatch v
  | succ n ih =>
      dsimp only [allPAssigns]
      let tail : PAssign n := fun i => φ i.succ
      have htail : tail ∈ allPAssigns n := ih tail
      have hrec : Fin.cases (φ 0) tail = φ := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      rw [← hrec]
      cases h0 : φ 0 with
      | none =>
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨tail, htail, rfl⟩))
      | some b =>
          cases b with
          | false =>
              exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨tail, htail, rfl⟩))
          | true =>
              exact List.mem_append_right _ (List.mem_map.mpr ⟨tail, htail, rfl⟩)

/-- Computable search for a nontrivial autarky of `F` (one strictly reducing `F.length`). -/
def findNontrivialAutarky {n : Nat} (F : CNF n) : Option (PAssign n) :=
  (allPAssigns n).find? fun φ =>
    isAutarkyBool F φ && decide ((reduceCNF φ F).length < F.length)

private theorem findNontrivialAutarky_some {n : Nat} {F : CNF n} {φ : PAssign n}
    (h : findNontrivialAutarky F = some φ) :
    IsAutarky F φ ∧ (reduceCNF φ F).length < F.length := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, isAutarkyBool_eq_true_iff, decide_eq_true_eq] at hp
  exact hp

private theorem findNontrivialAutarky_none {n : Nat} {F : CNF n}
    (h : findNontrivialAutarky F = none) : IsLean F := by
  rw [isLean_iff_no_satisfied_clause]
  intro φ haut c hc
  cases hsat : clauseSatisfiedBy φ c with
  | false => rfl
  | true =>
      exfalso
      have hlt : (reduceCNF φ F).length < F.length :=
        (reduceCNF_length_lt_iff_exists_sat haut).mpr ⟨c, hc, hsat⟩
      have hne := List.find?_eq_none.mp h φ (mem_allPAssigns φ)
      have htr : (isAutarkyBool F φ && decide ((reduceCNF φ F).length < F.length)) = true := by
        simp only [Bool.and_eq_true, isAutarkyBool_eq_true_iff, decide_eq_true_eq]
        exact ⟨haut, hlt⟩
      exact hne htr

/-- Fuel-bounded iterative autarky-peeling loop computing `(leanKernel F, largestAutarky F)`. -/
def leanKernelAux {n : Nat} : Nat → CNF n → PAssign n → CNF n × PAssign n
  | 0, F, acc => (F, acc)
  | fuel + 1, F, acc =>
      match findNontrivialAutarky F with
      | none => (F, acc)
      | some φ => leanKernelAux fuel (reduceCNF φ F) (compPAssign acc φ)

private theorem leanKernelAux_spec {n : Nat} (F₀ : CNF n) :
    ∀ (fuel : Nat) (F : CNF n) (acc : PAssign n),
      F.length ≤ fuel →
      IsAutarky F₀ acc →
      F = reduceCNF acc F₀ →
      let res := leanKernelAux fuel F acc
      IsLean res.1 ∧ IsAutarky F₀ res.2 ∧ res.1 = reduceCNF res.2 F₀ := by
  intro fuel
  induction fuel with
  | zero =>
      intro F acc hlen hacc hred
      have hnil : F = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil
      refine ⟨?_, hacc, hred⟩
      rw [isLean_iff_no_satisfied_clause]
      intro _ _ _ hc
      cases hc
  | succ fuel ih =>
      intro F acc hlen hacc hred
      dsimp only [leanKernelAux]
      cases hf : findNontrivialAutarky F with
      | none =>
          exact ⟨findNontrivialAutarky_none hf, hacc, hred⟩
      | some φ =>
          obtain ⟨hφ_aut, hφ_lt⟩ := findNontrivialAutarky_some hf
          have hφ_red : IsAutarky (reduceCNF acc F₀) φ := hred ▸ hφ_aut
          obtain ⟨hcomp_aut, hcomp_red⟩ := autarky_comp hacc hφ_red
          have hlen' : (reduceCNF φ F).length ≤ fuel := by omega
          exact ih (reduceCNF φ F) (compPAssign acc φ) hlen' hcomp_aut
            (by rw [hcomp_red, ← hred])

/-- Constructive **Lean Kernel** `Lean(F)` of a CNF formula `F` (Kullmann 2003, Thm 3.16):
the unique largest lean sub-CNF of `F`. -/
def leanKernel {n : Nat} (F : CNF n) : CNF n :=
  (leanKernelAux F.length F (emptyAssign n)).1

/-- Constructive **Largest Autarky** of `F`, satisfying all clauses of `F \ Lean(F)` and
touching no clause of `Lean(F)`. -/
def largestAutarky {n : Nat} (F : CNF n) : PAssign n :=
  (leanKernelAux F.length F (emptyAssign n)).2

/-- The **Autark Part** `Autark(F) := F \ Lean(F)` consisting of all clauses satisfied by
`largestAutarky F`. -/
def autarkPart {n : Nat} (F : CNF n) : CNF n :=
  F.filter fun c => clauseSatisfiedBy (largestAutarky F) c

private theorem reduceCNF_emptyAssign {n : Nat} (F : CNF n) :
    reduceCNF (emptyAssign n) F = F := by
  rw [reduceCNF_eq_filter_of_isAutarky (emptyAssign_isAutarky F)]
  refine List.filter_eq_self.mpr fun c _ => ?_
  cases h : clauseSatisfiedBy (emptyAssign n) c with
  | false => rfl
  | true =>
      obtain ⟨l, _, hl⟩ := (clauseSatisfiedBy_iff (emptyAssign n) c).mp h
      cases hl

/-- The lean kernel `leanKernel F` is lean. -/
theorem leanKernel_isLean {n : Nat} (F : CNF n) : IsLean (leanKernel F) :=
  (leanKernelAux_spec F F.length F (emptyAssign n) (Nat.le_refl _) (emptyAssign_isAutarky F)
    (reduceCNF_emptyAssign F).symm).1

/-- `largestAutarky F` is an autarky of `F`. -/
theorem largestAutarky_isAutarky {n : Nat} (F : CNF n) : IsAutarky F (largestAutarky F) :=
  (leanKernelAux_spec F F.length F (emptyAssign n) (Nat.le_refl _) (emptyAssign_isAutarky F)
    (reduceCNF_emptyAssign F).symm).2.1

/-- Reducing `F` by `largestAutarky F` yields `leanKernel F`. -/
theorem reduceCNF_largestAutarky {n : Nat} (F : CNF n) :
    reduceCNF (largestAutarky F) F = leanKernel F :=
  (leanKernelAux_spec F F.length F (emptyAssign n) (Nat.le_refl _) (emptyAssign_isAutarky F)
    (reduceCNF_emptyAssign F).symm).2.2.symm

/-- Every clause of `leanKernel F` belongs to `F`. -/
theorem leanKernel_subset {n : Nat} (F : CNF n) : ∀ c ∈ leanKernel F, c ∈ F := by
  rw [← reduceCNF_largestAutarky F]
  exact reduceCNF_subset_of_isAutarky (largestAutarky_isAutarky F)

/-- **Unique Disjoint Partition `F = Lean(F) ⊔ Autark(F)`:** every clause `c ∈ F` belongs to
exactly one of `leanKernel F` or `autarkPart F`. -/
theorem leanKernel_unique_partition {n : Nat} (F : CNF n) :
    (∀ c : Clause n, c ∈ leanKernel F ↔ c ∈ F ∧ clauseSatisfiedBy (largestAutarky F) c = false) ∧
    (∀ c : Clause n, c ∈ autarkPart F ↔ c ∈ F ∧ clauseSatisfiedBy (largestAutarky F) c = true) ∧
    (∀ c ∈ F, c ∈ leanKernel F ∨ c ∈ autarkPart F) ∧
    (∀ c : Clause n, ¬ (c ∈ leanKernel F ∧ c ∈ autarkPart F)) := by
  have h1 : ∀ c : Clause n, c ∈ leanKernel F ↔ c ∈ F ∧ clauseSatisfiedBy (largestAutarky F) c = false :=
    fun c => by
      rw [← reduceCNF_largestAutarky F]
      exact mem_reduceCNF_of_isAutarky (largestAutarky_isAutarky F)
  have h2 : ∀ c : Clause n, c ∈ autarkPart F ↔ c ∈ F ∧ clauseSatisfiedBy (largestAutarky F) c = true :=
    fun c => by simp [autarkPart]
  refine ⟨h1, h2, fun c hc => ?_, fun c ⟨hl, ha⟩ => ?_⟩
  · cases hs : clauseSatisfiedBy (largestAutarky F) c
    · exact Or.inl ((h1 c).mpr ⟨hc, hs⟩)
    · exact Or.inr ((h2 c).mpr ⟨hc, hs⟩)
  · have hf := ((h1 c).mp hl).2
    have ht := ((h2 c).mp ha).2
    rw [hf] at ht
    cases ht

/-- **Maximality of the Lean Kernel (Kullmann 2003, Thm 3.16):** every lean sub-CNF `F' ⊆ F`
is contained in `leanKernel F`. -/
theorem leanKernel_largest {n : Nat} {F F' : CNF n}
    (hsub : ∀ c ∈ F', c ∈ F) (hlean : IsLean F') :
    ∀ c ∈ F', c ∈ leanKernel F := by
  intro c hc
  have haut' : IsAutarky F' (largestAutarky F) :=
    isAutarky_of_subset hsub (largestAutarky_isAutarky F)
  have hnsat : clauseSatisfiedBy (largestAutarky F) c = false :=
    (isLean_iff_no_satisfied_clause F').mp hlean (largestAutarky F) haut' c hc
  exact ((leanKernel_unique_partition F).1 c).mpr ⟨hsub c hc, hnsat⟩

/-- `F` is lean iff `leanKernel F = F`. -/
theorem isLean_iff_leanKernel_eq {n : Nat} (F : CNF n) :
    IsLean F ↔ leanKernel F = F := by
  constructor
  · intro hlean
    rw [← reduceCNF_largestAutarky F]
    exact hlean (largestAutarky F) (largestAutarky_isAutarky F)
  · intro heq
    rw [← heq]
    exact leanKernel_isLean F

/-- **Uniqueness of the Lean Kernel:** any lean sub-CNF `K ⊆ F` containing every lean
sub-CNF of `F` has the exact same clause membership as `leanKernel F`. -/
theorem leanKernel_unique {n : Nat} {F K : CNF n}
    (hsub : ∀ c ∈ K, c ∈ F) (hlean : IsLean K)
    (hmax : ∀ F' : CNF n, (∀ c ∈ F', c ∈ F) → IsLean F' → ∀ c ∈ F', c ∈ K) :
    ∀ c : Clause n, c ∈ K ↔ c ∈ leanKernel F := fun c =>
  ⟨fun hc => leanKernel_largest hsub hlean c hc,
   fun hc => hmax (leanKernel F) (leanKernel_subset F) (leanKernel_isLean F) c hc⟩

/-- Satisfiability equivalence between `F` and its lean kernel `leanKernel F`. -/
theorem leanKernel_sat_iff {n : Nat} (F : CNF n) :
    Satisfiable F ↔ Satisfiable (leanKernel F) := by
  rw [← reduceCNF_largestAutarky F]
  exact autarky_preserves_sat (largestAutarky_isAutarky F)

/-- **Exact Satisfiability Characterization via the Lean Kernel:** a CNF formula `F` is
satisfiable iff its lean kernel is empty (`leanKernel F = []`). -/
theorem sat_iff_leanKernel_empty {n : Nat} (F : CNF n) :
    Satisfiable F ↔ leanKernel F = [] := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨haut, _⟩ := sat_totalPAssign_isAutarky ha
    have hautK : IsAutarky (leanKernel F) (totalPAssign a) :=
      isAutarky_of_subset (leanKernel_subset F) haut
    cases hK : leanKernel F with
    | nil => rfl
    | cons c cs =>
        exfalso
        have hcF : c ∈ F := leanKernel_subset F c (by rw [hK]; exact List.mem_cons_self)
        have hnsat := (isLean_iff_no_satisfied_clause (leanKernel F)).mp (leanKernel_isLean F)
          (totalPAssign a) hautK c (by rw [hK]; exact List.mem_cons_self)
        obtain ⟨l, hl, hlev⟩ :=
          (Clause.eval_eq_true_iff c a).mp ((CNF.eval_eq_true_iff F a).mp ha c hcF)
        simp only [Lit.eval, beq_iff_eq] at hlev
        have hsat := (clauseSatisfiedBy_iff (totalPAssign a) c).mpr
          ⟨l, hl, by simp [totalPAssign, hlev]⟩
        rw [hsat] at hnsat
        cases hnsat
  · intro hempty
    rw [leanKernel_sat_iff, hempty]
    exact ⟨fun _ => false, rfl⟩

/-! ## Section 3: Autarky Projection & Kullmann's Resolution-Usability Equivalence -/

/-- Project a `TreeResTree` valid over `F` onto `reduceCNF φ F` under an autarky `φ` of `F`,
pruning subtrees whose pivot is assigned by `φ`. -/
def projectTreeAutarky {n : Nat} (φ : PAssign n) : TreeResTree n → TreeResTree n
  | .leaf c => .leaf c
  | .resolve v _ l r =>
      match φ v with
      | some true => projectTreeAutarky φ r
      | some false => projectTreeAutarky φ l
      | none =>
          let sL := projectTreeAutarky φ l
          let sR := projectTreeAutarky φ r
          if !decide (⟨v, true⟩ ∈ sL.rootClause) then sL
          else if !decide (⟨v, false⟩ ∈ sR.rootClause) then sR
          else
            let c' := sL.rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
                      sR.rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
            .resolve v c' sL sR

private theorem projectTreeAutarky_spec {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) (t : TreeResTree n)
    (hv : t.isValid F = true) (hnsat : clauseSatisfiedBy φ t.rootClause = false) :
    (projectTreeAutarky φ t).isValid (reduceCNF φ F) = true ∧
    (∀ lt ∈ (projectTreeAutarky φ t).rootClause, lt ∈ t.rootClause ∧ φ lt.var = none) ∧
    (projectTreeAutarky φ t).leaves ≤ t.leaves ∧
    (projectTreeAutarky φ t).size ≤ t.size := by
  induction t with
  | leaf c =>
      change clauseSatisfiedBy φ c = false at hnsat
      have hcF : c ∈ F := of_decide_eq_true hv
      have hcR : c ∈ reduceCNF φ F := (mem_reduceCNF_of_isAutarky haut).mpr ⟨hcF, hnsat⟩
      have hnt : clauseTouches φ c = false := by
        cases ht : clauseTouches φ c with
        | false => rfl
        | true =>
            have hs := haut c hcF ht
            rw [hs] at hnsat; cases hnsat
      have hall := (clauseTouches_eq_false_iff φ c).mp hnt
      exact ⟨decide_eq_true hcR, fun lt hlt => ⟨hlt, hall lt hlt⟩, Nat.le_refl 1, Nat.le_refl 1⟩
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
      change clauseSatisfiedBy φ c = false at hnsat
      have hnsat_of : ∀ {b : Bool} {cs : Clause n},
          (∀ lt ∈ cs, lt = ⟨v, b⟩ ∨ lt ∈ c) →
          φ v ≠ some b → clauseSatisfiedBy φ cs = false := by
        intro b cs hsub hne
        cases hs : clauseSatisfiedBy φ cs with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨lt, hlt, hlφ⟩ := (clauseSatisfiedBy_iff φ cs).mp hs
            rcases hsub lt hlt with rfl | hinc
            · exact hne hlφ
            · have hc_s := (clauseSatisfiedBy_iff φ c).mpr ⟨lt, hinc, hlφ⟩
              rw [hc_s] at hnsat; cases hnsat
      dsimp only [projectTreeAutarky, TreeResTree.leaves, TreeResTree.size]
      cases hφv : φ v with
      | some b =>
          cases b with
          | true =>
              have hnsatR : clauseSatisfiedBy φ r.rootClause = false :=
                hnsat_of hsubR (by rw [hφv]; intro h; cases h)
              obtain ⟨hvr, hsubr, hlr, hsr⟩ := ihR hvR hnsatR
              refine ⟨hvr, fun lt hlt => ?_, Nat.le_trans hlr (Nat.le_add_left _ _),
                Nat.le_trans hsr (by omega)⟩
              obtain ⟨hltR, hnone⟩ := hsubr lt hlt
              rcases hsubR lt hltR with rfl | hinc
              · rw [hφv] at hnone; cases hnone
              · exact ⟨hinc, hnone⟩
          | false =>
              have hnsatL : clauseSatisfiedBy φ l.rootClause = false :=
                hnsat_of hsubL (by rw [hφv]; intro h; cases h)
              obtain ⟨hvl, hsubl, hll, hsl⟩ := ihL hvL hnsatL
              refine ⟨hvl, fun lt hlt => ?_, Nat.le_trans hll (Nat.le_add_right _ _),
                Nat.le_trans hsl (by omega)⟩
              obtain ⟨hltL, hnone⟩ := hsubl lt hlt
              rcases hsubL lt hltL with rfl | hinc
              · rw [hφv] at hnone; cases hnone
              · exact ⟨hinc, hnone⟩
      | none =>
          have hnsatL : clauseSatisfiedBy φ l.rootClause = false :=
            hnsat_of hsubL (by rw [hφv]; intro h; cases h)
          have hnsatR : clauseSatisfiedBy φ r.rootClause = false :=
            hnsat_of hsubR (by rw [hφv]; intro h; cases h)
          obtain ⟨hvl, hsubl, hll, hsl⟩ := ihL hvL hnsatL
          obtain ⟨hvr, hsubr, hlr, hsr⟩ := ihR hvR hnsatR
          by_cases hT : ⟨v, true⟩ ∈ (projectTreeAutarky φ l).rootClause
          · simp only [decide_eq_true hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hF : ⟨v, false⟩ ∈ (projectTreeAutarky φ r).rootClause
            · simp only [decide_eq_true hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              simp only [TreeResTree.isValid, TreeResTree.leaves, TreeResTree.size]
              refine ⟨?_, ?_, by omega, by omega⟩
              · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                refine ⟨⟨⟨⟨⟨hvl, hvr⟩, hT⟩, hF⟩, ?_⟩, ?_⟩
                · intro lt hlt
                  by_cases heq : lt = ⟨v, true⟩
                  · exact Or.inl heq
                  · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
                · intro lt hlt
                  by_cases heq : lt = ⟨v, false⟩
                  · exact Or.inl heq
                  · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
              · intro lt hlt
                dsimp only [TreeResTree.rootClause] at hlt
                rcases List.mem_append.mp hlt with hL | hR
                · obtain ⟨hltL, hne⟩ := List.mem_filter.mp hL
                  obtain ⟨h1, h2⟩ := hsubl lt hltL
                  rcases hsubL lt h1 with rfl | hinc
                  · exact False.elim ((of_decide_eq_true hne) rfl)
                  · exact ⟨hinc, h2⟩
                · obtain ⟨hltR, hne⟩ := List.mem_filter.mp hR
                  obtain ⟨h1, h2⟩ := hsubr lt hltR
                  rcases hsubR lt h1 with rfl | hinc
                  · exact False.elim ((of_decide_eq_true hne) rfl)
                  · exact ⟨hinc, h2⟩
            · simp only [decide_eq_false hF, Bool.not_false, ↓reduceIte]
              refine ⟨hvr, fun lt hlt => ?_, Nat.le_trans hlr (Nat.le_add_left _ _),
                Nat.le_trans hsr (by omega)⟩
              obtain ⟨h1, h2⟩ := hsubr lt hlt
              rcases hsubR lt h1 with rfl | hinc
              · exact False.elim (hF hlt)
              · exact ⟨hinc, h2⟩
          · simp only [decide_eq_false hT, Bool.not_false, ↓reduceIte]
            refine ⟨hvl, fun lt hlt => ?_, Nat.le_trans hll (Nat.le_add_right _ _),
              Nat.le_trans hsl (by omega)⟩
            obtain ⟨h1, h2⟩ := hsubl lt hlt
            rcases hsubL lt h1 with rfl | hinc
            · exact False.elim (hT hlt)
            · exact ⟨hinc, h2⟩

/-- **Tree-Resolution Autarky Projection:** every `TreeResProof F` projects constructively to
a `TreeResProof (reduceCNF φ F)` with `≤` leaves and `≤` size. -/
theorem treeRes_project_autarky {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) (p : TreeResProof F) :
    ∃ p' : TreeResProof (reduceCNF φ F),
      p'.tree.leaves ≤ p.tree.leaves ∧ p'.tree.size ≤ p.tree.size := by
  have hnsat : clauseSatisfiedBy φ p.tree.rootClause = false := by rw [p.root_nil]; rfl
  obtain ⟨hv, hsub, hlv, hsz⟩ := projectTreeAutarky_spec haut p.tree p.valid hnsat
  have hnil : (projectTreeAutarky φ p.tree).rootClause = [] := by
    cases h : (projectTreeAutarky φ p.tree).rootClause with
    | nil => rfl
    | cons lt _ =>
        exfalso
        have hmem := (hsub lt (by rw [h]; exact List.mem_cons_self)).1
        rw [p.root_nil] at hmem
        cases hmem
  exact ⟨⟨projectTreeAutarky φ p.tree, hv, hnil⟩, hlv, hsz⟩

/-- **Tree-Resolution Lean-Kernel Projection:** every `TreeResProof F` projects onto
`leanKernel F` without increasing leaves or size. -/
theorem treeRes_project_to_leanKernel {n : Nat} {F : CNF n} (p : TreeResProof F) :
    ∃ p' : TreeResProof (leanKernel F),
      p'.tree.leaves ≤ p.tree.leaves ∧ p'.tree.size ≤ p.tree.size := by
  rw [← reduceCNF_largestAutarky F]
  exact treeRes_project_autarky (largestAutarky_isAutarky F) p

private def projectDAGStep {n : Nat} (φ : PAssign n)
    (outPrev : List (Clause n)) (idxMap : List (Option Nat)) :
    DAGResStep n → List (DAGResStep n) × Option Nat
  | .axiomClause c =>
      if clauseSatisfiedBy φ c then ([], none)
      else ([.axiomClause c], some outPrev.length)
  | .weaken idx c =>
      if clauseSatisfiedBy φ c then ([], none)
      else ([], idxMap.getD idx none)
  | .resolve v iL iR c =>
      if clauseSatisfiedBy φ c then ([], none)
      else
        match φ v with
        | some true => ([], idxMap.getD iR none)
        | some false => ([], idxMap.getD iL none)
        | none =>
            match idxMap.getD iL none, idxMap.getD iR none with
            | some jL, some jR =>
                let cL := outPrev.getD jL []
                let cR := outPrev.getD jR []
                if !decide ((⟨v, true⟩ : Lit n) ∈ cL) then ([], some jL)
                else if !decide ((⟨v, false⟩ : Lit n) ∈ cR) then ([], some jR)
                else
                  let c' := cL.filter (fun lt => decide (lt ≠ (⟨v, true⟩ : Lit n))) ++
                            cR.filter (fun lt => decide (lt ≠ (⟨v, false⟩ : Lit n)))
                  ([.resolve v jL jR c'], some outPrev.length)
            | _, _ => ([], none)

private def projectDAGStepsAux {n : Nat} (φ : PAssign n) :
    List (Clause n) → List (Option Nat) → List (DAGResStep n) →
    List (DAGResStep n) × List (Clause n) × List (Option Nat)
  | outPrev, idxMap, [] => ([], outPrev, idxMap)
  | outPrev, idxMap, s :: ss =>
      let (emit, optJ) := projectDAGStep φ outPrev idxMap s
      let outPrev' := outPrev ++ emit.map DAGResStep.clause
      let idxMap' := idxMap ++ [optJ]
      let (rest, finalPrev, finalMap) := projectDAGStepsAux φ outPrev' idxMap' ss
      (emit ++ rest, finalPrev, finalMap)

private def ProjectDAGInv {n : Nat} (φ : PAssign n)
    (origPrev outPrev : List (Clause n)) (idxMap : List (Option Nat)) : Prop :=
  idxMap.length = origPrev.length ∧
  ∀ i < origPrev.length,
    clauseSatisfiedBy φ (origPrev.getD i []) = false →
    ∃ j < outPrev.length,
      idxMap.getD i none = some j ∧
      ∀ lt ∈ outPrev.getD j [], lt ∈ origPrev.getD i [] ∧ φ lt.var = none

private theorem getD_eq_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {x d : α}
    (h : xs[i]? = some x) : xs.getD i d = x := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getElem?_eq_some_getD {α : Type} {xs : List α} {i : Nat} {d : α}
    (hi : i < xs.length) : xs[i]? = some (xs.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem dagStepsValid_append_local {n : Nat} {F : CNF n}
    (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)) :
    dagStepsValid F prev (s₁ ++ s₂) =
      (dagStepsValid F prev s₁ &&
        dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, List.map_cons, List.append_assoc,
        List.singleton_append, List.nil_append, ih, Bool.and_assoc]

private theorem projectDAGStep_spec {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) {origPrev outPrev : List (Clause n)}
    {idxMap : List (Option Nat)} {s : DAGResStep n}
    (hinv : ProjectDAGInv φ origPrev outPrev idxMap)
    (hval : s.isValid F origPrev = true) :
    let res := projectDAGStep φ outPrev idxMap s
    dagStepsValid (reduceCNF φ F) outPrev res.1 = true ∧
    res.1.length ≤ 1 ∧
    (∀ st ∈ res.1, clauseWidth st.clause ≤ clauseWidth s.clause) ∧
    ProjectDAGInv φ (origPrev ++ [s.clause])
      (outPrev ++ res.1.map DAGResStep.clause) (idxMap ++ [res.2]) := by
  have hinv_preserve : ∀ (emit : List (DAGResStep n)) (optJ : Option Nat),
      (clauseSatisfiedBy φ s.clause = false →
        ∃ j < (outPrev ++ emit.map DAGResStep.clause).length,
          optJ = some j ∧
          ∀ lt ∈ (outPrev ++ emit.map DAGResStep.clause).getD j [],
            lt ∈ s.clause ∧ φ lt.var = none) →
      ProjectDAGInv φ (origPrev ++ [s.clause])
        (outPrev ++ emit.map DAGResStep.clause) (idxMap ++ [optJ]) := by
    intro emit optJ hnew
    refine ⟨by simp [hinv.1], fun i hi hnsat => ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < origPrev.length
    · have hgetO : (origPrev ++ [s.clause]).getD i [] = origPrev.getD i [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hgetO] at hnsat ⊢
      obtain ⟨j, hj, hmap, hsub⟩ := hinv.2 i hlt hnsat
      have hj' : j < (outPrev ++ emit.map DAGResStep.clause).length := by
        rw [List.length_append]; omega
      have hmap' : (idxMap ++ [optJ]).getD i none = some j := by
        have hltm : i < idxMap.length := hinv.1 ▸ hlt
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hltm]
        simpa [List.getD_eq_getElem?_getD] using hmap
      have hgetOut : (outPrev ++ emit.map DAGResStep.clause).getD j [] = outPrev.getD j [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      exact ⟨j, hj', hmap', by rwa [hgetOut]⟩
    · have heq : i = origPrev.length := by omega
      subst heq
      have hgetO : (origPrev ++ [s.clause]).getD origPrev.length [] = s.clause := by
        simp [List.getD_eq_getElem?_getD]
      rw [hgetO] at hnsat ⊢
      obtain ⟨j, hj, hopt, hsub⟩ := hnew hnsat
      have hmap' : (idxMap ++ [optJ]).getD origPrev.length none = some j := by
        rw [← hinv.1]
        simp [List.getD_eq_getElem?_getD, hopt]
      exact ⟨j, hj, hmap', hsub⟩
  cases s with
  | axiomClause c =>
      have hcF : c ∈ F := of_decide_eq_true hval
      dsimp only [projectDAGStep, DAGResStep.clause]
      cases hsat : clauseSatisfiedBy φ c with
      | true =>
          simp only [↓reduceIte, dagStepsValid, List.length_nil, Nat.zero_le, List.not_mem_nil,
            false_implies, implies_true, true_and]
          exact hinv_preserve [] none (fun h => by dsimp only [DAGResStep.clause] at h; rw [hsat] at h; cases h)
      | false =>
          have hcR : c ∈ reduceCNF φ F := (mem_reduceCNF_of_isAutarky haut).mpr ⟨hcF, hsat⟩
          have hnt : clauseTouches φ c = false := by
            cases ht : clauseTouches φ c with
            | false => rfl
            | true => have := haut c hcF ht; rw [this] at hsat; cases hsat
          have hall := (clauseTouches_eq_false_iff φ c).mp hnt
          simp only [Bool.false_eq_true, ↓reduceIte, dagStepsValid, DAGResStep.isValid,
            decide_eq_true hcR, Bool.and_true, List.length_singleton, Nat.le_refl,
            List.mem_singleton, forall_eq, DAGResStep.clause, true_and]
          refine hinv_preserve [.axiomClause c] (some outPrev.length) (fun _ => ?_)
          refine ⟨outPrev.length, by simp, rfl, fun lt hlt => ?_⟩
          simp only [List.map_cons, List.map_nil, DAGResStep.clause, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some] at hlt
          exact ⟨hlt, hall lt hlt⟩
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hval
      cases hidx : origPrev[idx]? with
      | none => rw [hidx] at hval; cases hval
      | some c₀ =>
          rw [hidx] at hval
          have hlt_idx : idx < origPrev.length := by
            cases Nat.lt_or_ge idx origPrev.length with
            | inl h => exact h
            | inr h => rw [List.getElem?_eq_none h] at hidx; cases hidx
          have hsub0 : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
            of_decide_eq_true (List.all_eq_true.mp hval lt hlt)
          dsimp only [projectDAGStep, DAGResStep.clause]
          cases hsat : clauseSatisfiedBy φ c with
          | true =>
              simp only [↓reduceIte, dagStepsValid, List.length_nil, Nat.zero_le, List.not_mem_nil,
                false_implies, implies_true, true_and]
              exact hinv_preserve [] none (fun h => by dsimp only [DAGResStep.clause] at h; rw [hsat] at h; cases h)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, dagStepsValid, List.length_nil,
                Nat.zero_le, List.not_mem_nil, false_implies, implies_true, true_and]
              refine hinv_preserve [] (idxMap.getD idx none) (fun _ => ?_)
              have hnsat0 : clauseSatisfiedBy φ (origPrev.getD idx []) = false := by
                rw [getD_eq_of_getElem?_some hidx]
                cases hs0 : clauseSatisfiedBy φ c₀ with
                | false => rfl
                | true =>
                    obtain ⟨lt, hlt, hlφ⟩ := (clauseSatisfiedBy_iff φ c₀).mp hs0
                    have := (clauseSatisfiedBy_iff φ c).mpr ⟨lt, hsub0 lt hlt, hlφ⟩
                    rw [this] at hsat; cases hsat
              obtain ⟨j, hj, hmap, hsub⟩ := hinv.2 idx hlt_idx hnsat0
              refine ⟨j, by simpa using hj, hmap, fun lt hlt => ?_⟩
              simp only [List.map_nil, List.append_nil] at hlt
              obtain ⟨h1, h2⟩ := hsub lt hlt
              rw [getD_eq_of_getElem?_some hidx] at h1
              exact ⟨hsub0 lt h1, h2⟩
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hval
      cases hiL : origPrev[iL]? with
      | none => rw [hiL] at hval; cases hval
      | some cL =>
          cases hiR : origPrev[iR]? with
          | none => rw [hiL, hiR] at hval; cases hval
          | some cR =>
              rw [hiL, hiR] at hval
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hval
              obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hval
              have hltL : iL < origPrev.length := by
                cases Nat.lt_or_ge iL origPrev.length with
                | inl h => exact h
                | inr h => rw [List.getElem?_eq_none h] at hiL; cases hiL
              have hltR : iR < origPrev.length := by
                cases Nat.lt_or_ge iR origPrev.length with
                | inl h => exact h
                | inr h => rw [List.getElem?_eq_none h] at hiR; cases hiR
              dsimp only [projectDAGStep, DAGResStep.clause]
              cases hsat : clauseSatisfiedBy φ c with
              | true =>
                  simp only [↓reduceIte, dagStepsValid, List.length_nil, Nat.zero_le,
                    List.not_mem_nil, false_implies, implies_true, true_and]
                  exact hinv_preserve [] none (fun h => by dsimp only [DAGResStep.clause] at h; rw [hsat] at h; cases h)
              | false =>
                  have hnsat_side : ∀ {b : Bool} {cs : Clause n},
                      (∀ lt ∈ cs, lt = ⟨v, b⟩ ∨ lt ∈ c) →
                      φ v ≠ some b → clauseSatisfiedBy φ cs = false := by
                    intro b cs hsub hne
                    cases hs : clauseSatisfiedBy φ cs with
                    | false => rfl
                    | true =>
                        obtain ⟨lt, hlt, hlφ⟩ := (clauseSatisfiedBy_iff φ cs).mp hs
                        rcases hsub lt hlt with rfl | hinc
                        · exact False.elim (hne hlφ)
                        · have := (clauseSatisfiedBy_iff φ c).mpr ⟨lt, hinc, hlφ⟩
                          rw [this] at hsat; cases hsat
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hφv : φ v with
                  | some b =>
                      cases b with
                      | true =>
                          have hnsR : clauseSatisfiedBy φ (origPrev.getD iR []) = false := by
                            rw [getD_eq_of_getElem?_some hiR]
                            exact hnsat_side hsubR (by rw [hφv]; intro h; cases h)
                          obtain ⟨jR, hjR, hmapR, hsubR'⟩ := hinv.2 iR hltR hnsR
                          simp only [dagStepsValid, List.length_nil, Nat.zero_le, List.not_mem_nil,
                            false_implies, implies_true, true_and]
                          refine hinv_preserve [] (idxMap.getD iR none) (fun _ => ?_)
                          refine ⟨jR, by simpa using hjR, hmapR, fun lt hlt => ?_⟩
                          simp only [List.map_nil, List.append_nil] at hlt
                          obtain ⟨h1, h2⟩ := hsubR' lt hlt
                          rw [getD_eq_of_getElem?_some hiR] at h1
                          rcases hsubR lt h1 with rfl | hinc
                          · rw [hφv] at h2; cases h2
                          · exact ⟨hinc, h2⟩
                      | false =>
                          have hnsL : clauseSatisfiedBy φ (origPrev.getD iL []) = false := by
                            rw [getD_eq_of_getElem?_some hiL]
                            exact hnsat_side hsubL (by rw [hφv]; intro h; cases h)
                          obtain ⟨jL, hjL, hmapL, hsubL'⟩ := hinv.2 iL hltL hnsL
                          simp only [dagStepsValid, List.length_nil, Nat.zero_le, List.not_mem_nil,
                            false_implies, implies_true, true_and]
                          refine hinv_preserve [] (idxMap.getD iL none) (fun _ => ?_)
                          refine ⟨jL, by simpa using hjL, hmapL, fun lt hlt => ?_⟩
                          simp only [List.map_nil, List.append_nil] at hlt
                          obtain ⟨h1, h2⟩ := hsubL' lt hlt
                          rw [getD_eq_of_getElem?_some hiL] at h1
                          rcases hsubL lt h1 with rfl | hinc
                          · rw [hφv] at h2; cases h2
                          · exact ⟨hinc, h2⟩
                  | none =>
                      have hnsL : clauseSatisfiedBy φ (origPrev.getD iL []) = false := by
                        rw [getD_eq_of_getElem?_some hiL]
                        exact hnsat_side hsubL (by rw [hφv]; intro h; cases h)
                      have hnsR : clauseSatisfiedBy φ (origPrev.getD iR []) = false := by
                        rw [getD_eq_of_getElem?_some hiR]
                        exact hnsat_side hsubR (by rw [hφv]; intro h; cases h)
                      obtain ⟨jL, hjL, hmapL, hsubL'⟩ := hinv.2 iL hltL hnsL
                      obtain ⟨jR, hjR, hmapR, hsubR'⟩ := hinv.2 iR hltR hnsR
                      rw [hmapL, hmapR]
                      by_cases hT : ⟨v, true⟩ ∈ outPrev.getD jL []
                      · simp only [decide_eq_true hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        by_cases hF : ⟨v, false⟩ ∈ outPrev.getD jR []
                        · simp only [decide_eq_true hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          let c' := (outPrev.getD jL []).filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
                                    (outPrev.getD jR []).filter (fun lt => decide (lt ≠ ⟨v, false⟩))
                          have hc'_sub : ∀ lt ∈ c', lt ∈ c ∧ φ lt.var = none := by
                            intro lt hlt
                            rcases List.mem_append.mp hlt with hL | hR
                            · obtain ⟨hltL', hne⟩ := List.mem_filter.mp hL
                              obtain ⟨h1, h2⟩ := hsubL' lt hltL'
                              rw [getD_eq_of_getElem?_some hiL] at h1
                              rcases hsubL lt h1 with rfl | hinc
                              · exact False.elim ((of_decide_eq_true hne) rfl)
                              · exact ⟨hinc, h2⟩
                            · obtain ⟨hltR', hne⟩ := List.mem_filter.mp hR
                              obtain ⟨h1, h2⟩ := hsubR' lt hltR'
                              rw [getD_eq_of_getElem?_some hiR] at h1
                              rcases hsubR lt h1 with rfl | hinc
                              · exact False.elim ((of_decide_eq_true hne) rfl)
                              · exact ⟨hinc, h2⟩
                          have hval_step : (DAGResStep.resolve v jL jR c').isValid
                              (reduceCNF φ F) outPrev = true := by
                            simp only [DAGResStep.isValid, getElem?_eq_some_getD (d := []) hjL,
                              getElem?_eq_some_getD (d := []) hjR, Bool.and_eq_true, decide_eq_true_eq,
                              List.all_eq_true, Bool.or_eq_true]
                            refine ⟨⟨⟨hT, hF⟩, ?_⟩, ?_⟩
                            · intro lt hlt
                              by_cases heq : lt = ⟨v, true⟩
                              · exact Or.inl heq
                              · exact Or.inr (List.mem_append_left _
                                  (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
                            · intro lt hlt
                              by_cases heq : lt = ⟨v, false⟩
                              · exact Or.inl heq
                              · exact Or.inr (List.mem_append_right _
                                  (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
                          refine ⟨by dsimp only [dagStepsValid]; rw [hval_step]; rfl, Nat.le_refl 1, ?_, ?_⟩
                          · intro st hst
                            rw [List.mem_singleton.mp hst]
                            exact clauseWidth_subset_le (fun lt hlt => (hc'_sub lt hlt).1)
                          · refine hinv_preserve [.resolve v jL jR c'] (some outPrev.length)
                              (fun _ => ?_)
                            refine ⟨outPrev.length, by simp, rfl, fun lt hlt => ?_⟩
                            simp only [List.map_cons, List.map_nil, DAGResStep.clause,
                              List.getD_eq_getElem?_getD,
                              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                              List.getElem?_cons_zero, Option.getD_some] at hlt
                            exact hc'_sub lt hlt
                        · simp only [decide_eq_false hF, Bool.not_false, ↓reduceIte, dagStepsValid,
                            List.length_nil, Nat.zero_le, List.not_mem_nil, false_implies,
                            implies_true, true_and]
                          refine hinv_preserve [] (some jR) (fun _ => ?_)
                          refine ⟨jR, by simpa using hjR, rfl, fun lt hlt => ?_⟩
                          simp only [List.map_nil, List.append_nil] at hlt
                          obtain ⟨h1, h2⟩ := hsubR' lt hlt
                          rw [getD_eq_of_getElem?_some hiR] at h1
                          rcases hsubR lt h1 with rfl | hinc
                          · exact False.elim (hF hlt)
                          · exact ⟨hinc, h2⟩
                      · simp only [decide_eq_false hT, Bool.not_false, ↓reduceIte, dagStepsValid,
                          List.length_nil, Nat.zero_le, List.not_mem_nil, false_implies,
                          implies_true, true_and]
                        refine hinv_preserve [] (some jL) (fun _ => ?_)
                        refine ⟨jL, by simpa using hjL, rfl, fun lt hlt => ?_⟩
                        simp only [List.map_nil, List.append_nil] at hlt
                        obtain ⟨h1, h2⟩ := hsubL' lt hlt
                        rw [getD_eq_of_getElem?_some hiL] at h1
                        rcases hsubL lt h1 with rfl | hinc
                        · exact False.elim (hT hlt)
                        · exact ⟨hinc, h2⟩

private theorem projectDAGStepsAux_spec {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) (steps : List (DAGResStep n)) :
    ∀ (origPrev outPrev : List (Clause n)) (idxMap : List (Option Nat)),
      ProjectDAGInv φ origPrev outPrev idxMap →
      dagStepsValid F origPrev steps = true →
      let res := projectDAGStepsAux φ outPrev idxMap steps
      dagStepsValid (reduceCNF φ F) outPrev res.1 = true ∧
      res.2.1 = outPrev ++ res.1.map DAGResStep.clause ∧
      res.1.length ≤ steps.length ∧
      dagStepsWidth res.1 ≤ dagStepsWidth steps ∧
      ProjectDAGInv φ (origPrev ++ steps.map DAGResStep.clause) res.2.1 res.2.2 := by
  induction steps with
  | nil =>
      intro origPrev outPrev idxMap hinv _
      refine ⟨rfl, by simp [projectDAGStepsAux], Nat.le_refl 0, Nat.le_refl 0, ?_⟩
      dsimp only [projectDAGStepsAux]
      simpa using hinv
  | cons s ss ih =>
      intro origPrev outPrev idxMap hinv hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hvs, hvss⟩ := hval
      obtain ⟨hve, hlen_e, hw_e, hinv'⟩ := projectDAGStep_spec haut hinv hvs
      let stepRes := projectDAGStep φ outPrev idxMap s
      let outPrev' := outPrev ++ stepRes.1.map DAGResStep.clause
      let idxMap' := idxMap ++ [stepRes.2]
      obtain ⟨hvr, hprev_r, hlen_r, hw_r, hinv_r⟩ :=
        ih (origPrev ++ [s.clause]) outPrev' idxMap' hinv' hvss
      dsimp only [projectDAGStepsAux]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [dagStepsValid_append_local]
        exact Bool.and_eq_true _ _ |>.mpr ⟨hve, hvr⟩
      · simp only [List.map_append, ← List.append_assoc]
        exact hprev_r
      · simp only [List.length_append, List.length_cons]
        dsimp only [stepRes, outPrev', idxMap'] at hlen_r
        omega
      · refine dagStepsWidth_le_of_all fun st hst => ?_
        rcases List.mem_append.mp hst with h1 | h2
        · exact Nat.le_trans (hw_e st h1)
            (clauseWidth_le_dagStepsWidth (steps := s :: ss) List.mem_cons_self)
        · exact Nat.le_trans (clauseWidth_le_dagStepsWidth h2)
            (Nat.le_trans hw_r (dagStepsWidth_le_of_all fun st' hst' =>
              clauseWidth_le_dagStepsWidth (List.mem_cons_of_mem s hst')))
      · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hinv_r

/-- **DAG-Resolution Autarky Projection:** every `DAGResProof F` projects constructively to a
`DAGResProof (reduceCNF φ F)` with `size ≤ π.size` and `width ≤ π.width`. -/
theorem dagRes_project_autarky {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) (π : DAGResProof F) :
    ∃ π' : DAGResProof (reduceCNF φ F),
      π'.size ≤ π.size ∧ π'.width ≤ π.width := by
  have hinv0 : ProjectDAGInv φ [] [] [] := ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  obtain ⟨hval, hprev, hlen, hw, hinvF⟩ := projectDAGStepsAux_spec haut π.steps [] [] [] hinv0 π.valid
  let res := projectDAGStepsAux φ [] [] π.steps
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx : π.steps.length - 1 < ([] ++ π.steps.map DAGResStep.clause).length := by
    simp; omega
  have hlast_cl : ([] ++ π.steps.map DAGResStep.clause).getD (π.steps.length - 1) [] = [] := by
    let mapped := π.steps.map DAGResStep.clause
    have hget : mapped[π.steps.length - 1]? =
        some (π.steps.getLast π.nonempty).clause := by
      dsimp only [mapped]; rw [List.getElem?_map, List.getLast_eq_getElem]
      have hlt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
      rw [List.getElem?_eq_getElem hlt]
      rfl
    simpa [mapped, List.nil_append, π.last_nil] using getD_eq_of_getElem?_some (d := []) hget
  obtain ⟨j, hj, _, hsub_j⟩ := hinvF.2 (π.steps.length - 1) hlast_idx (by rw [hlast_cl]; rfl)
  have hj_nil : res.2.1.getD j [] = [] := by
    cases hc : res.2.1.getD j [] with
    | nil => rfl
    | cons lt _ =>
        exfalso
        have hmem := (hsub_j lt (by rw [hc]; exact List.mem_cons_self)).1
        rw [hlast_cl] at hmem
        cases hmem
  have hprev_eq : res.2.1 = res.1.map DAGResStep.clause := by simpa using hprev
  have hj_lt : j < res.1.length := by
    rw [hprev_eq, List.length_map] at hj
    exact hj
  let prefixSteps := res.1.take (j + 1)
  have hpref_ne : prefixSteps ≠ [] := by
    intro hempty
    have hlen0 := congrArg List.length hempty
    simp only [prefixSteps, List.length_take, List.length_nil] at hlen0
    omega
  have hpref_val : dagStepsValid (reduceCNF φ F) [] prefixSteps = true := by
    have hsplit : res.1 = prefixSteps ++ res.1.drop (j + 1) := (List.take_append_drop (j + 1) res.1).symm
    rw [hsplit, dagStepsValid_append_local] at hval
    exact (Bool.and_eq_true _ _).mp hval |>.1
  have hpref_last : (prefixSteps.getLast hpref_ne).clause = [] := by
    have hlen_p : prefixSteps.length = j + 1 := by
      dsimp only [prefixSteps]
      rw [List.length_take]
      omega
    rw [List.getLast_eq_getElem]
    have hidx_eq : prefixSteps.length - 1 = j := by omega
    have hget : prefixSteps[prefixSteps.length - 1] = res.1[j] := by
      have hmin : min (j + 1) res.1.length - 1 = j := by omega
      simp [prefixSteps, hmin]
    rw [hget]
    have hgetD : res.2.1.getD j [] = res.1[j].clause := by
      rw [hprev_eq]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj_lt]
    rw [← hgetD, hj_nil]
  refine ⟨⟨prefixSteps, hpref_val, hpref_ne, hpref_last⟩, ?_, ?_⟩
  · dsimp only [DAGResProof.size, prefixSteps]
    exact Nat.le_trans (by rw [List.length_take]; exact Nat.min_le_right _ _) hlen
  · dsimp only [DAGResProof.width]
    refine Nat.le_trans ?_ hw
    exact dagStepsWidth_le_of_all fun st hst =>
      clauseWidth_le_dagStepsWidth (List.mem_of_mem_take hst)

/-- **DAG-Resolution Lean-Kernel Projection:** every `DAGResProof F` projects onto
`leanKernel F` without increasing size or width. -/
theorem dagRes_project_to_leanKernel {n : Nat} {F : CNF n} (π : DAGResProof F) :
    ∃ π' : DAGResProof (leanKernel F),
      π'.size ≤ π.size ∧ π'.width ≤ π.width := by
  rw [← reduceCNF_largestAutarky F]
  exact dagRes_project_autarky (largestAutarky_isAutarky F) π

/-- Strict (weakening-free) validity of a `TreeResTree` over `F`: every resolved clause
contains only literals inherited from its left/right premises after cancelling the pivot. -/
def treeIsStrictValid {n : Nat} (F : CNF n) : TreeResTree n → Bool
  | .leaf c => decide (c ∈ F)
  | .resolve v c l r =>
      treeIsStrictValid F l && treeIsStrictValid F r &&
      decide (⟨v, true⟩ ∈ l.rootClause) && decide (⟨v, false⟩ ∈ r.rootClause) &&
      l.rootClause.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
      r.rootClause.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c)) &&
      c.all (fun lt =>
        (decide (lt ∈ l.rootClause) && decide (lt ≠ ⟨v, true⟩)) ||
        (decide (lt ∈ r.rootClause) && decide (lt ≠ ⟨v, false⟩)))

/-- Every strict `TreeResTree` is a valid `TreeResTree`. -/
theorem isValid_of_treeIsStrictValid {n : Nat} {F : CNF n} {t : TreeResTree n}
    (h : treeIsStrictValid F t = true) : t.isValid F = true := by
  induction t with
  | leaf c => exact h
  | resolve v c l r ihL ihR =>
      simp only [treeIsStrictValid, Bool.and_eq_true] at h
      simp only [TreeResTree.isValid, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨ihL h.1.1.1.1.1.1, ihR h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩,
        h.1.1.2⟩, h.1.2⟩

/-- List of all axiom leaf clauses occurring in a `TreeResTree`. -/
def treeLeafClauses {n : Nat} : TreeResTree n → List (Clause n)
  | .leaf c => [c]
  | .resolve _ _ l r => treeLeafClauses l ++ treeLeafClauses r

/-- Every `TreeResTree` has at least one leaf clause. -/
theorem treeLeafClauses_ne_nil {n : Nat} (t : TreeResTree n) : treeLeafClauses t ≠ [] := by
  induction t with
  | leaf c => exact List.cons_ne_nil c []
  | resolve _ _ l _ ihL _ => exact List.append_ne_nil_of_left_ne_nil ihL _

/-- Boolean predicate checking whether a `TreeResTree` contains a resolution step on variable `v`. -/
def treeResolvesVar {n : Nat} (v : Fin n) : TreeResTree n → Bool
  | .leaf _ => false
  | .resolve u _ l r => decide (u = v) || treeResolvesVar v l || treeResolvesVar v r

/-- **Resolution Usability (Kullmann 2003, Definition 3.14):** clause `c` is resolution-usable
in `F` if it appears as an axiom leaf of some strict tree-resolution refutation of `F`. -/
def IsResUsable {n : Nat} (F : CNF n) (c : Clause n) : Prop :=
  ∃ t : TreeResTree n, treeIsStrictValid F t = true ∧ t.rootClause = [] ∧ c ∈ treeLeafClauses t

/-- **Kullmann (2003) Lemma 3.15 (Autarky Exclusion for Strict Resolution):** if `φ` is an
autarky of `F` and `t` is a strict `TreeResTree` over `F` whose root clause is not satisfied
by `φ`, then `t.rootClause` does not touch `φ` and every leaf of `t` lies in `reduceCNF φ F`. -/
theorem strictTreeRes_autarky_leaves {n : Nat} {F : CNF n} {φ : PAssign n}
    (haut : IsAutarky F φ) (t : TreeResTree n)
    (hv : treeIsStrictValid F t = true) (hnsat : clauseSatisfiedBy φ t.rootClause = false) :
    clauseTouches φ t.rootClause = false ∧ ∀ d ∈ treeLeafClauses t, d ∈ reduceCNF φ F := by
  induction t with
  | leaf c =>
      change clauseSatisfiedBy φ c = false at hnsat
      have hcF : c ∈ F := of_decide_eq_true hv
      have hnt : clauseTouches φ c = false := by
        cases ht : clauseTouches φ c with
        | false => rfl
        | true => have := haut c hcF ht; rw [this] at hnsat; cases hnsat
      refine ⟨hnt, fun d hd => ?_⟩
      rw [List.mem_singleton.mp hd]
      exact (mem_reduceCNF_of_isAutarky haut).mpr ⟨hcF, hnsat⟩
  | resolve v c l r ihL ihR =>
      simp only [treeIsStrictValid, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨⟨hvL, hvR⟩, hT⟩, hF⟩, hsubL⟩, hsubR⟩, hstrict⟩ := hv
      change clauseSatisfiedBy φ c = false at hnsat
      have hnsat_of : ∀ {b : Bool} {cs : Clause n},
          (∀ lt ∈ cs, lt = ⟨v, b⟩ ∨ lt ∈ c) →
          φ v ≠ some b → clauseSatisfiedBy φ cs = false := by
        intro b cs hsub hne
        cases hs : clauseSatisfiedBy φ cs with
        | false => rfl
        | true =>
            obtain ⟨lt, hlt, hlφ⟩ := (clauseSatisfiedBy_iff φ cs).mp hs
            rcases hsub lt hlt with rfl | hinc
            · exact False.elim (hne hlφ)
            · have := (clauseSatisfiedBy_iff φ c).mpr ⟨lt, hinc, hlφ⟩
              rw [this] at hnsat; cases hnsat
      have hφv : φ v = none := by
        cases hφ : φ v with
        | none => rfl
        | some b =>
            exfalso
            cases b with
            | true =>
                have hnsR := hnsat_of hsubR (by rw [hφ]; intro h; cases h)
                have hntR := (ihR hvR hnsR).1
                have := (clauseTouches_eq_false_iff φ r.rootClause).mp hntR ⟨v, false⟩ hF
                rw [hφ] at this; cases this
            | false =>
                have hnsL := hnsat_of hsubL (by rw [hφ]; intro h; cases h)
                have hntL := (ihL hvL hnsL).1
                have := (clauseTouches_eq_false_iff φ l.rootClause).mp hntL ⟨v, true⟩ hT
                rw [hφ] at this; cases this
      obtain ⟨hntL, hleavesL⟩ := ihL hvL (hnsat_of hsubL (by rw [hφv]; intro h; cases h))
      obtain ⟨hntR, hleavesR⟩ := ihR hvR (hnsat_of hsubR (by rw [hφv]; intro h; cases h))
      refine ⟨(clauseTouches_eq_false_iff φ c).mpr fun lt hlt => ?_, fun d hd => ?_⟩
      · rcases hstrict lt hlt with ⟨hL, _⟩ | ⟨hR, _⟩
        · exact (clauseTouches_eq_false_iff φ l.rootClause).mp hntL lt hL
        · exact (clauseTouches_eq_false_iff φ r.rootClause).mp hntR lt hR
      · rcases List.mem_append.mp hd with hL | hR
        · exact hleavesL d hL
        · exact hleavesR d hR

private theorem strict_resolvesVar_of_leaf_lit {n : Nat} {F : CNF n} {t : TreeResTree n}
    (hv : treeIsStrictValid F t = true) {d : Clause n} (hd : d ∈ treeLeafClauses t)
    {lt : Lit n} (hlt : lt ∈ d) (hnot : lt ∉ t.rootClause) :
    treeResolvesVar lt.var t = true := by
  induction t with
  | leaf c =>
      rw [treeLeafClauses, List.mem_singleton] at hd
      subst hd
      exact False.elim (hnot hlt)
  | resolve v c l r ihL ihR =>
      simp only [treeIsStrictValid, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨⟨hvL, hvR⟩, _⟩, _⟩, hsubL⟩, hsubR⟩, _⟩ := hv
      simp only [treeResolvesVar, Bool.or_eq_true, decide_eq_true_eq]
      rcases List.mem_append.mp hd with hL | hR
      · by_cases hmemL : lt ∈ l.rootClause
        · rcases hsubL lt hmemL with heq | hinc
          · exact Or.inl (Or.inl (by rw [heq]))
          · exact False.elim (hnot hinc)
        · exact Or.inl (Or.inr (ihL hvL hL hmemL))
      · by_cases hmemR : lt ∈ r.rootClause
        · rcases hsubR lt hmemR with heq | hinc
          · exact Or.inl (Or.inl (by rw [heq]))
          · exact False.elim (hnot hinc)
        · exact Or.inr (ihR hvR hR hmemR)

private theorem spliceStrictTree {n : Nat} {F : CNF n} {t s : TreeResTree n} {l : Lit n}
    (ht : treeIsStrictValid F t = true) (hres : treeResolvesVar l.var t = true)
    (hs : treeIsStrictValid F s = true) (hl : l ∈ s.rootClause) :
    ∃ s' : TreeResTree n,
      treeIsStrictValid F s' = true ∧
      (∀ d ∈ treeLeafClauses s, d ∈ treeLeafClauses s') ∧
      ∀ x ∈ s'.rootClause, x ∈ s.rootClause.filter (fun y => decide (y ≠ l)) ∨ x ∈ t.rootClause := by
  induction t with
  | leaf _ => cases hres
  | resolve v c tL tR ihL ihR =>
      simp only [treeIsStrictValid, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨⟨hvL, hvR⟩, hT⟩, hF⟩, hsubL⟩, hsubR⟩, _⟩ := ht
      by_cases hv_eq : v = l.var
      · subst hv_eq
        cases hsign : l.sign with
        | true =>
            have hl_eq : l = ⟨l.var, true⟩ := by rcases l with ⟨lv, ls⟩; dsimp only at hsign; subst hsign; rfl
            let c' := s.rootClause.filter (fun y => decide (y ≠ ⟨l.var, true⟩)) ++
                      tR.rootClause.filter (fun y => decide (y ≠ ⟨l.var, false⟩))
            refine ⟨.resolve l.var c' s tR, ?_, fun d hd => List.mem_append_left _ hd, ?_⟩
            · simp only [treeIsStrictValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨⟨⟨⟨hs, hvR⟩, hl_eq ▸ hl⟩, hF⟩, ?_⟩, ?_⟩, ?_⟩
              · intro x hx
                by_cases h : x = ⟨l.var, true⟩
                · exact Or.inl h
                · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
              · intro x hx
                by_cases h : x = ⟨l.var, false⟩
                · exact Or.inl h
                · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
              · intro x hx
                rcases List.mem_append.mp hx with h1 | h2
                · obtain ⟨h1a, h1b⟩ := List.mem_filter.mp h1
                  exact Or.inl ⟨h1a, of_decide_eq_true h1b⟩
                · obtain ⟨h2a, h2b⟩ := List.mem_filter.mp h2
                  exact Or.inr ⟨h2a, of_decide_eq_true h2b⟩
            · intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact Or.inl (by rw [hl_eq]; exact h1)
              · obtain ⟨hxR, hne⟩ := List.mem_filter.mp h2
                rcases hsubR x hxR with rfl | hinc
                · exact False.elim ((of_decide_eq_true hne) rfl)
                · exact Or.inr hinc
        | false =>
            have hl_eq : l = ⟨l.var, false⟩ := by rcases l with ⟨lv, ls⟩; dsimp only at hsign; subst hsign; rfl
            let c' := tL.rootClause.filter (fun y => decide (y ≠ ⟨l.var, true⟩)) ++
                      s.rootClause.filter (fun y => decide (y ≠ ⟨l.var, false⟩))
            refine ⟨.resolve l.var c' tL s, ?_, fun d hd => List.mem_append_right _ hd, ?_⟩
            · simp only [treeIsStrictValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨⟨⟨⟨hvL, hs⟩, hT⟩, hl_eq ▸ hl⟩, ?_⟩, ?_⟩, ?_⟩
              · intro x hx
                by_cases h : x = ⟨l.var, true⟩
                · exact Or.inl h
                · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
              · intro x hx
                by_cases h : x = ⟨l.var, false⟩
                · exact Or.inl h
                · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
              · intro x hx
                rcases List.mem_append.mp hx with h1 | h2
                · obtain ⟨h1a, h1b⟩ := List.mem_filter.mp h1
                  exact Or.inl ⟨h1a, of_decide_eq_true h1b⟩
                · obtain ⟨h2a, h2b⟩ := List.mem_filter.mp h2
                  exact Or.inr ⟨h2a, of_decide_eq_true h2b⟩
            · intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · obtain ⟨hxL, hne⟩ := List.mem_filter.mp h1
                rcases hsubL x hxL with rfl | hinc
                · exact False.elim ((of_decide_eq_true hne) rfl)
                · exact Or.inr hinc
              · exact Or.inl (by rw [hl_eq]; exact h2)
      · simp only [treeResolvesVar, decide_eq_false hv_eq, Bool.false_or,
          Bool.or_eq_true] at hres
        rcases hres with hresL | hresR
        · obtain ⟨aL', hvaL', hlvL', hsubL'⟩ := ihL hvL hresL
          by_cases hT' : ⟨v, true⟩ ∈ aL'.rootClause
          · let c' := aL'.rootClause.filter (fun y => decide (y ≠ ⟨v, true⟩)) ++
                      tR.rootClause.filter (fun y => decide (y ≠ ⟨v, false⟩))
            refine ⟨.resolve v c' aL' tR, ?_, fun d hd => List.mem_append_left _ (hlvL' d hd), ?_⟩
            · simp only [treeIsStrictValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨⟨⟨⟨hvaL', hvR⟩, hT'⟩, hF⟩, ?_⟩, ?_⟩, ?_⟩
              · intro x hx
                by_cases h : x = ⟨v, true⟩
                · exact Or.inl h
                · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
              · intro x hx
                by_cases h : x = ⟨v, false⟩
                · exact Or.inl h
                · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
              · intro x hx
                rcases List.mem_append.mp hx with h1 | h2
                · obtain ⟨h1a, h1b⟩ := List.mem_filter.mp h1
                  exact Or.inl ⟨h1a, of_decide_eq_true h1b⟩
                · obtain ⟨h2a, h2b⟩ := List.mem_filter.mp h2
                  exact Or.inr ⟨h2a, of_decide_eq_true h2b⟩
            · intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · obtain ⟨hxA, hne⟩ := List.mem_filter.mp h1
                rcases hsubL' x hxA with hsx | htLx
                · exact Or.inl hsx
                · rcases hsubL x htLx with rfl | hinc
                  · exact False.elim ((of_decide_eq_true hne) rfl)
                  · exact Or.inr hinc
              · obtain ⟨hxR, hne⟩ := List.mem_filter.mp h2
                rcases hsubR x hxR with rfl | hinc
                · exact False.elim ((of_decide_eq_true hne) rfl)
                · exact Or.inr hinc
          · refine ⟨aL', hvaL', hlvL', fun x hx => ?_⟩
            rcases hsubL' x hx with hsx | htLx
            · exact Or.inl hsx
            · rcases hsubL x htLx with rfl | hinc
              · exact False.elim (hT' hx)
              · exact Or.inr hinc
        · obtain ⟨aR', hvaR', hlvR', hsubR'⟩ := ihR hvR hresR
          by_cases hF' : ⟨v, false⟩ ∈ aR'.rootClause
          · let c' := tL.rootClause.filter (fun y => decide (y ≠ ⟨v, true⟩)) ++
                      aR'.rootClause.filter (fun y => decide (y ≠ ⟨v, false⟩))
            refine ⟨.resolve v c' tL aR', ?_, fun d hd => List.mem_append_right _ (hlvR' d hd), ?_⟩
            · simp only [treeIsStrictValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨⟨⟨⟨hvL, hvaR'⟩, hT⟩, hF'⟩, ?_⟩, ?_⟩, ?_⟩
              · intro x hx
                by_cases h : x = ⟨v, true⟩
                · exact Or.inl h
                · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
              · intro x hx
                by_cases h : x = ⟨v, false⟩
                · exact Or.inl h
                · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
              · intro x hx
                rcases List.mem_append.mp hx with h1 | h2
                · obtain ⟨h1a, h1b⟩ := List.mem_filter.mp h1
                  exact Or.inl ⟨h1a, of_decide_eq_true h1b⟩
                · obtain ⟨h2a, h2b⟩ := List.mem_filter.mp h2
                  exact Or.inr ⟨h2a, of_decide_eq_true h2b⟩
            · intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · obtain ⟨hxL, hne⟩ := List.mem_filter.mp h1
                rcases hsubL x hxL with rfl | hinc
                · exact False.elim ((of_decide_eq_true hne) rfl)
                · exact Or.inr hinc
              · obtain ⟨hxA, hne⟩ := List.mem_filter.mp h2
                rcases hsubR' x hxA with hsx | htRx
                · exact Or.inl hsx
                · rcases hsubR x htRx with rfl | hinc
                  · exact False.elim ((of_decide_eq_true hne) rfl)
                  · exact Or.inr hinc
          · refine ⟨aR', hvaR', hlvR', fun x hx => ?_⟩
            rcases hsubR' x hx with hsx | htRx
            · exact Or.inl hsx
            · rcases hsubR x htRx with rfl | hinc
              · exact False.elim (hF' hx)
              · exact Or.inr hinc

private theorem dpllToTreeRes_isStrictValid {n : Nat} {F : CNF n} (d : DPLLTree n)
    (ρ : PartialAssign n) (hv : d.isValid F ρ = true) :
    treeIsStrictValid F (dpllToTreeRes d ρ) = true := by
  induction d generalizing ρ with
  | falsified c =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact decide_eq_true hv.1
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨_, hlv⟩, hrv⟩ := hv
      have hsL := ihL (assignSet ρ v false) hlv
      have hsR := ihR (assignSet ρ v true) hrv
      dsimp only [dpllToTreeRes]
      by_cases h0 : ⟨v, true⟩ ∈ (dpllToTreeRes l (assignSet ρ v false)).rootClause
      · simp only [decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ⟨v, false⟩ ∈ (dpllToTreeRes r (assignSet ρ v true)).rootClause
        · simp only [decide_eq_true h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            treeIsStrictValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true]
          refine ⟨⟨⟨⟨⟨⟨hsL, hsR⟩, h0⟩, trivial⟩, ?_⟩, ?_⟩, ?_⟩
          · intro x hx
            by_cases h : x = ⟨v, true⟩
            · exact Or.inl h
            · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
          · intro x hx
            by_cases h : x = ⟨v, false⟩
            · exact Or.inl h
            · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩))
          · intro x hx
            rcases List.mem_append.mp hx with hL | hR
            · obtain ⟨hLa, hLb⟩ := List.mem_filter.mp hL
              exact Or.inl ⟨hLa, of_decide_eq_true hLb⟩
            · obtain ⟨hRa, hRb⟩ := List.mem_filter.mp hR
              exact Or.inr ⟨hRa, of_decide_eq_true hRb⟩
        · simp only [decide_eq_false h1, Bool.not_false, ↓reduceIte]
          exact hsR
      · simp only [decide_eq_false h0, Bool.not_false, ↓reduceIte]
        exact hsL

private def buildFullDPLL {n : Nat} (F : CNF n) : (k : Nat) → PartialAssign n → DPLLTree n
  | 0, ρ =>
      match F.find? (fun c => c.falsifiedBy ρ) with
      | some c => .falsified c
      | none => .falsified []
  | k + 1, ρ =>
      if hk : k < n then
        .branch ⟨k, hk⟩
          (buildFullDPLL F k (assignSet ρ ⟨k, hk⟩ false))
          (buildFullDPLL F k (assignSet ρ ⟨k, hk⟩ true))
      else
        buildFullDPLL F k ρ

private theorem buildFullDPLL_valid {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable) :
    ∀ (k : Nat), k ≤ n → ∀ (ρ : PartialAssign n),
      (∀ i : Fin n, i.val < k → ρ i = none) →
      (∀ i : Fin n, k ≤ i.val → (ρ i).isSome = true) →
      (buildFullDPLL F k ρ).isValid F ρ = true := by
  intro k
  induction k with
  | zero =>
      intro _ ρ _ hall
      dsimp only [buildFullDPLL]
      let a : Assignment n := fun i => (ρ i).getD false
      have hρ_eq : ∀ i : Fin n, ρ i = some (a i) := fun i => by
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall i (Nat.zero_le _))
        simp [a, hb]
      have hfa : F.eval a = false := hunsat a
      have hex : ∃ c ∈ F, c.falsifiedBy ρ = true := by
        by_contra hnone
        push Not at hnone
        have htr : F.eval a = true := by
          refine (CNF.eval_eq_true_iff F a).mpr fun c hc => ?_
          cases hev : c.eval a with
          | true => rfl
          | false =>
              exfalso
              have hf : c.falsifiedBy ρ = true := by
                refine (Clause.falsifiedBy_iff ρ c).mpr fun l hl => ?_
                have hle : l.eval a = false := by
                  cases hl' : l.eval a with
                  | false => rfl
                  | true =>
                      have := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hl'⟩
                      rw [this] at hev; cases hev
                rw [hρ_eq l.var]
                dsimp only [Lit.eval] at hle
                cases ha_l : a l.var <;> cases hs_l : l.sign <;> simp_all
              exact hnone c hc hf
        rw [htr] at hfa; cases hfa
      cases hf : F.find? (fun c => c.falsifiedBy ρ) with
      | none =>
          exfalso
          obtain ⟨c, hc, hcf⟩ := hex
          exact List.find?_eq_none.mp hf c hc hcf
      | some c =>
          simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩
  | succ k ih =>
      intro hk ρ hlt hge
      have hkn : k < n := by omega
      dsimp only [buildFullDPLL]
      simp only [hkn, ↓reduceDIte, DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
      have hnone_k : ρ ⟨k, hkn⟩ = none := hlt ⟨k, hkn⟩ (Nat.lt_succ_self k)
      have hbranch : ∀ b : Bool,
          (buildFullDPLL F k (assignSet ρ ⟨k, hkn⟩ b)).isValid F (assignSet ρ ⟨k, hkn⟩ b) = true := by
        intro b
        refine ih (by omega) (assignSet ρ ⟨k, hkn⟩ b) (fun i hi => ?_) (fun i hi => ?_)
        · have hne : i ≠ ⟨k, hkn⟩ := fun h => by subst h; simp only [Fin.val_mk] at hi; omega
          rw [assignSet_ne ρ hne]
          exact hlt i (by omega)
        · by_cases heq : i = ⟨k, hkn⟩
          · subst heq; simp
          · rw [assignSet_ne ρ heq]
            exact hge i (by
              have : i.val ≠ k := fun hv => heq (Fin.ext hv)
              omega)
      exact ⟨⟨hnone_k, hbranch false⟩, hbranch true⟩

/-- **Completeness of Strict Tree Resolution (constructive):** every unsatisfiable CNF formula
`F` admits a strict (weakening-free) `TreeResTree` refutation deriving `[]`. -/
theorem strict_treeRes_complete {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable) :
    ∃ t : TreeResTree n, treeIsStrictValid F t = true ∧ t.rootClause = [] := by
  let d := buildFullDPLL F n (emptyAssign n)
  have hd : d.isValid F (emptyAssign n) = true :=
    buildFullDPLL_valid hunsat n (Nat.le_refl n) (emptyAssign n)
      (fun _ _ => rfl) (fun i hi => False.elim (Nat.not_lt_of_ge hi i.isLt))
  exact ⟨dpllToTreeRes d (emptyAssign n), dpllToTreeRes_isStrictValid d (emptyAssign n) hd,
    dpllToTreeRes_root_nil hd⟩

private def substTreeLeaves {n : Nat} (fn : Clause n → TreeResTree n) :
    TreeResTree n → TreeResTree n
  | .leaf c => fn c
  | .resolve v c l r => .resolve v c (substTreeLeaves fn l) (substTreeLeaves fn r)

private theorem substTreeLeaves_spec {n : Nat} {F H : CNF n} (fn : Clause n → TreeResTree n)
    (hfn : ∀ d ∈ H, treeIsStrictValid F (fn d) = true ∧ (fn d).rootClause = d)
    (t : TreeResTree n) (ht : treeIsStrictValid H t = true) :
    treeIsStrictValid F (substTreeLeaves fn t) = true ∧
    (substTreeLeaves fn t).rootClause = t.rootClause ∧
    ∀ d ∈ treeLeafClauses t, ∀ c ∈ treeLeafClauses (fn d), c ∈ treeLeafClauses (substTreeLeaves fn t) := by
  induction t with
  | leaf d =>
      have hdH : d ∈ H := of_decide_eq_true ht
      obtain ⟨hv, hr⟩ := hfn d hdH
      refine ⟨hv, hr, fun d' hd' c hc => ?_⟩
      rw [treeLeafClauses, List.mem_singleton] at hd'
      subst hd'
      exact hc
  | resolve v c l r ihL ihR =>
      simp only [treeIsStrictValid, Bool.and_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨⟨hvL, hvR⟩, hT⟩, hF⟩, hsubL⟩, hsubR⟩, hstrict⟩ := ht
      obtain ⟨hL1, hL2, hL3⟩ := ihL hvL
      obtain ⟨hR1, hR2, hR3⟩ := ihR hvR
      refine ⟨?_, rfl, fun d hd c' hc' => ?_⟩
      · simp only [substTreeLeaves, treeIsStrictValid, Bool.and_eq_true, hL2, hR2]
        exact ⟨⟨⟨⟨⟨⟨hL1, hR1⟩, hT⟩, hF⟩, hsubL⟩, hsubR⟩, hstrict⟩
      · rcases List.mem_append.mp hd with hL | hR
        · exact List.mem_append_left _ (hL3 d hL c' hc')
        · exact List.mem_append_right _ (hR3 d hR c' hc')

/-- **Kullmann (2003) Theorem 3.16 (Exact Resolution-Usability Characterization of the Lean
Kernel):** a clause `c` lies in `leanKernel F` if and only if `c` is resolution-usable in `F`
(appears as a leaf in some strict tree-resolution refutation of `F`). -/
theorem kullmann_leanKernel_iff_resUsable {n : Nat} (F : CNF n) (c : Clause n) :
    c ∈ leanKernel F ↔ IsResUsable F c := by
  constructor
  · intro hcK
    classical
    by_contra hnot
    let U : CNF n := F.filter fun d => decide (IsResUsable F d)
    let VU : Finset (Fin n) := cnfVars U
    let G : CNF n := F.filter fun d => !decide (IsResUsable F d)
    have hVU_res : ∀ v ∈ VU, ∃ t : TreeResTree n,
        treeIsStrictValid F t = true ∧ t.rootClause = [] ∧ treeResolvesVar v t = true := by
      intro v hv
      obtain ⟨d, hdU, hvd⟩ := mem_cnfVars.mp hv
      have hdu : IsResUsable F d := of_decide_eq_true (List.mem_filter.mp hdU).2
      obtain ⟨t, ht, hnil, hdt⟩ := hdu
      obtain ⟨l, hld, rfl⟩ := mem_clauseVars.mp hvd
      exact ⟨t, ht, hnil, strict_resolvesVar_of_leaf_lit ht hdt hld (by rw [hnil]; simp)⟩
    have helim : ∀ (d : Clause n), d ∈ F →
        ∃ s : TreeResTree n,
          treeIsStrictValid F s = true ∧
          d ∈ treeLeafClauses s ∧
          ∀ x ∈ s.rootClause, x ∈ d ∧ x.var ∉ VU := by
      intro d hdF
      have hgen : ∀ (k : Nat) (s : TreeResTree n),
          treeIsStrictValid F s = true →
          d ∈ treeLeafClauses s →
          (∀ x ∈ s.rootClause, x ∈ d) →
          (s.rootClause.filter fun x => decide (x.var ∈ VU)).toFinset.card ≤ k →
          ∃ s' : TreeResTree n,
            treeIsStrictValid F s' = true ∧
            d ∈ treeLeafClauses s' ∧
            ∀ x ∈ s'.rootClause, x ∈ d ∧ x.var ∉ VU := by
        intro k
        induction k with
        | zero =>
            intro s hs hds hsub hcard
            refine ⟨s, hs, hds, fun x hx => ⟨hsub x hx, fun hxV => ?_⟩⟩
            have hmem : x ∈ (s.rootClause.filter fun y => decide (y.var ∈ VU)).toFinset := by
              rw [List.mem_toFinset, List.mem_filter]
              exact ⟨hx, decide_eq_true hxV⟩
            have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
            omega
        | succ k ih =>
            intro s hs hds hsub hcard
            set S := (s.rootClause.filter fun x => decide (x.var ∈ VU)).toFinset
            by_cases hS : S.Nonempty
            · obtain ⟨l, hlS⟩ := hS
              have hl_pair := List.mem_filter.mp (List.mem_toFinset.mp hlS)
              have hl_in : l ∈ s.rootClause := hl_pair.1
              have hl_V : l.var ∈ VU := of_decide_eq_true hl_pair.2
              obtain ⟨t, ht, hnil, hres⟩ := hVU_res l.var hl_V
              obtain ⟨s₁, hs₁, hlv₁, hsub₁⟩ := spliceStrictTree ht hres hs hl_in
              have hsub₁' : ∀ x ∈ s₁.rootClause, x ∈ s.rootClause ∧ x ≠ l := by
                intro x hx
                rcases hsub₁ x hx with h1 | h2
                · obtain ⟨h1a, h1b⟩ := List.mem_filter.mp h1
                  exact ⟨h1a, of_decide_eq_true h1b⟩
                · rw [hnil] at h2; cases h2
              have hsub_fin :
                  (s₁.rootClause.filter fun x => decide (x.var ∈ VU)).toFinset ⊆ S.erase l := by
                intro x hx
                have hxp := List.mem_filter.mp (List.mem_toFinset.mp hx)
                obtain ⟨hxs, hne⟩ := hsub₁' x hxp.1
                exact Finset.mem_erase.mpr
                  ⟨hne, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hxs, hxp.2⟩)⟩
              have hcard₁ :
                  (s₁.rootClause.filter fun x => decide (x.var ∈ VU)).toFinset.card ≤ k := by
                have hle1 := Finset.card_le_card hsub_fin
                have hle2 := Finset.card_erase_of_mem hlS
                omega
              exact ih s₁ hs₁ (hlv₁ d hds) (fun x hx => hsub x (hsub₁' x hx).1) hcard₁
            · rw [Finset.not_nonempty_iff_eq_empty] at hS
              refine ⟨s, hs, hds, fun x hx => ⟨hsub x hx, fun hxV => ?_⟩⟩
              have hmem : x ∈ S :=
                List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx, decide_eq_true hxV⟩)
              rw [hS] at hmem
              exact Finset.notMem_empty x hmem
      exact hgen _ (.leaf d) (decide_eq_true hdF) List.mem_cons_self (fun _ hx => hx) (Nat.le_refl _)
    let H : CNF n := G.map fun d => d.filter fun x => decide (x.var ∉ VU)
    have hH_sat : Satisfiable H := by
      by_contra hH_nsat
      have hH_unsat : H.Unsatisfiable := (unsatisfiable_iff_not_satisfiable H).mpr hH_nsat
      have hex_sub : ∀ d ∈ G, ∃ s : TreeResTree n,
          treeIsStrictValid F s = true ∧ d ∈ treeLeafClauses s ∧
          ∀ x ∈ s.rootClause, x ∈ d.filter (fun y => decide (y.var ∉ VU)) := by
        intro d hdG
        obtain ⟨s, hs, hds, hsub⟩ := helim d (List.mem_filter.mp hdG).1
        refine ⟨s, hs, hds, fun x hx => ?_⟩
        obtain ⟨h1, h2⟩ := hsub x hx
        exact List.mem_filter.mpr ⟨h1, decide_eq_true h2⟩
      let pick : Clause n → TreeResTree n := fun d =>
        if hd : d ∈ G then Classical.choose (hex_sub d hd) else .leaf d
      let H' : CNF n := G.map fun d => (pick d).rootClause
      have hH'_unsat : H'.Unsatisfiable := by
        rw [unsatisfiable_iff_not_satisfiable] at hH_unsat ⊢
        rintro ⟨a, ha⟩
        refine hH_unsat ⟨a, (CNF.eval_eq_true_iff H a).mpr fun e he => ?_⟩
        obtain ⟨d, hdG, rfl⟩ := List.mem_map.mp he
        have hmem' : (pick d).rootClause ∈ H' := List.mem_map.mpr ⟨d, hdG, rfl⟩
        have hev' := (CNF.eval_eq_true_iff H' a).mp ha _ hmem'
        obtain ⟨lt, hlt, hlta⟩ := (Clause.eval_eq_true_iff _ a).mp hev'
        have hspec := Classical.choose_spec (hex_sub d hdG)
        have hlt_f : lt ∈ d.filter (fun y => decide (y.var ∉ VU)) := by
          dsimp only [pick] at hlt
          simp only [hdG, ↓reduceDIte] at hlt
          exact hspec.2.2 lt hlt
        exact (Clause.eval_eq_true_iff _ a).mpr ⟨lt, hlt_f, hlta⟩
      obtain ⟨tH, htH_val, htH_nil⟩ := strict_treeRes_complete hH'_unsat
      let fn : Clause n → TreeResTree n := fun cl =>
        match G.find? (fun d => decide ((pick d).rootClause = cl)) with
        | some d => pick d
        | none => .leaf cl
      have hfn_spec : ∀ cl ∈ H',
          treeIsStrictValid F (fn cl) = true ∧ (fn cl).rootClause = cl ∧
          ∃ d ∈ G, d ∈ treeLeafClauses (fn cl) := by
        intro cl hcl
        obtain ⟨d₀, hd₀G, hd₀eq⟩ := List.mem_map.mp hcl
        have hfind : ∃ d, G.find? (fun d => decide ((pick d).rootClause = cl)) = some d := by
          cases hf : G.find? (fun d => decide ((pick d).rootClause = cl)) with
          | some d => exact ⟨d, rfl⟩
          | none =>
              exfalso
              exact List.find?_eq_none.mp hf d₀ hd₀G (decide_eq_true hd₀eq)
        obtain ⟨d, hfd⟩ := hfind
        have hdG : d ∈ G := List.mem_of_find?_eq_some hfd
        have hfs := List.find?_some hfd
        have hreq : (pick d).rootClause = cl := of_decide_eq_true hfs
        have hspec := Classical.choose_spec (hex_sub d hdG)
        dsimp only [fn]
        rw [hfd]
        dsimp only [pick] at hreq ⊢
        simp only [hdG, ↓reduceDIte] at hreq ⊢
        exact ⟨hspec.1, hreq, d, hdG, hspec.2.1⟩
      obtain ⟨hsub_val, hsub_root, hsub_leaves⟩ :=
        substTreeLeaves_spec fn (fun cl hcl => ⟨(hfn_spec cl hcl).1, (hfn_spec cl hcl).2.1⟩)
          tH htH_val
      cases hlc : treeLeafClauses tH with
      | nil => exact treeLeafClauses_ne_nil tH hlc
      | cons cl _ =>
          have hcl_leaf : cl ∈ treeLeafClauses tH := by rw [hlc]; exact List.mem_cons_self
          have hcl_H' : cl ∈ H' := by
            have hall : ∀ t : TreeResTree n, treeIsStrictValid H' t = true →
                ∀ e ∈ treeLeafClauses t, e ∈ H' := by
              intro t'
              induction t' with
              | leaf e =>
                  intro hv' e' he'
                  rw [treeLeafClauses, List.mem_singleton] at he'
                  subst he'; exact of_decide_eq_true hv'
              | resolve _ _ l r iL iR =>
                  intro hv' e' he'
                  simp only [treeIsStrictValid, Bool.and_eq_true] at hv'
                  rcases List.mem_append.mp he' with hL | hR
                  · exact iL hv'.1.1.1.1.1.1 e' hL
                  · exact iR hv'.1.1.1.1.1.2 e' hR
            exact hall tH htH_val cl hcl_leaf
          obtain ⟨d, hdG, hd_leaf⟩ := (hfn_spec cl hcl_H').2.2
          have hd_not_usable : ¬ IsResUsable F d := by
            have hfilt := (List.mem_filter.mp hdG).2
            simp at hfilt
            exact hfilt
          exact hd_not_usable ⟨substTreeLeaves fn tH, hsub_val, hsub_root.trans htH_nil,
            hsub_leaves cl hcl_leaf d hd_leaf⟩
    obtain ⟨α, hα⟩ := hH_sat
    let φ : PAssign n := fun v => if v ∈ VU then none else some (α v)
    have hφ_aut : IsAutarky F φ := by
      intro d hdF ht
      by_cases hdu : IsResUsable F d
      · exfalso
        obtain ⟨lt, hlt, hdom⟩ := (clauseTouches_iff φ d).mp ht
        obtain ⟨b, hb⟩ := (mem_passignDom_iff φ lt.var).mp hdom
        have hdU : d ∈ U := List.mem_filter.mpr ⟨hdF, decide_eq_true hdu⟩
        have hvU : lt.var ∈ VU := mem_cnfVars.mpr ⟨d, hdU, mem_clauseVars.mpr ⟨lt, hlt, rfl⟩⟩
        simp only [φ, hvU, ↓reduceIte] at hb
        cases hb
      · have hdG : d ∈ G := List.mem_filter.mpr ⟨hdF, by simp [hdu]⟩
        have hmemH : d.filter (fun x => decide (x.var ∉ VU)) ∈ H := List.mem_map.mpr ⟨d, hdG, rfl⟩
        have hev := (CNF.eval_eq_true_iff H α).mp hα _ hmemH
        obtain ⟨lt, hlt_f, hlt_a⟩ := (Clause.eval_eq_true_iff _ α).mp hev
        obtain ⟨hlt_d, hnotV⟩ := List.mem_filter.mp hlt_f
        have hnotV' : lt.var ∉ VU := of_decide_eq_true hnotV
        simp only [Lit.eval, beq_iff_eq] at hlt_a
        refine (clauseSatisfiedBy_iff φ d).mpr ⟨lt, hlt_d, ?_⟩
        simp only [φ, hnotV', ↓reduceIte, hlt_a]
    have hcF : c ∈ F := leanKernel_subset F c hcK
    have hcG : c ∈ G := List.mem_filter.mpr ⟨hcF, by simp [hnot]⟩
    have hc_sat : clauseSatisfiedBy φ c = true := by
      have hmemH : c.filter (fun x => decide (x.var ∉ VU)) ∈ H := List.mem_map.mpr ⟨c, hcG, rfl⟩
      have hev := (CNF.eval_eq_true_iff H α).mp hα _ hmemH
      obtain ⟨lt, hlt_f, hlt_a⟩ := (Clause.eval_eq_true_iff _ α).mp hev
      obtain ⟨hlt_c, hnotV⟩ := List.mem_filter.mp hlt_f
      have hnotV' : lt.var ∉ VU := of_decide_eq_true hnotV
      simp only [Lit.eval, beq_iff_eq] at hlt_a
      refine (clauseSatisfiedBy_iff φ c).mpr ⟨lt, hlt_c, ?_⟩
      simp only [φ, hnotV', ↓reduceIte, hlt_a]
    have hautK : IsAutarky (leanKernel F) φ := isAutarky_of_subset (leanKernel_subset F) hφ_aut
    have hnsatK := (isLean_iff_no_satisfied_clause (leanKernel F)).mp (leanKernel_isLean F) φ
      hautK c hcK
    rw [hc_sat] at hnsatK
    cases hnsatK
  · rintro ⟨t, ht, hnil, hct⟩
    have hnsat : clauseSatisfiedBy (largestAutarky F) t.rootClause = false := by rw [hnil]; rfl
    have hcR := (strictTreeRes_autarky_leaves (largestAutarky_isAutarky F) t ht hnsat).2 c hct
    rwa [reduceCNF_largestAutarky F] at hcR

/-- **Kullmann (2003) Theorem 3.16 Corollary:** a CNF formula `F` is lean iff every clause
of `F` is resolution-usable in `F`. -/
theorem kullmann_isLean_iff_all_resUsable {n : Nat} (F : CNF n) :
    IsLean F ↔ ∀ c ∈ F, IsResUsable F c := by
  constructor
  · intro hlean c hc
    have hcK : c ∈ leanKernel F := by rwa [(isLean_iff_leanKernel_eq F).mp hlean]
    exact (kullmann_leanKernel_iff_resUsable F c).mp hcK
  · intro hall
    rw [isLean_iff_no_satisfied_clause]
    intro φ haut c hc
    obtain ⟨t, ht, hnil, hct⟩ := hall c hc
    have hnsat : clauseSatisfiedBy φ t.rootClause = false := by rw [hnil]; rfl
    have hcR := (strictTreeRes_autarky_leaves haut t ht hnsat).2 c hct
    exact ((mem_reduceCNF_of_isAutarky haut).mp hcR).2

/-! ## Section 4: Minimally Unsatisfiable Formulas (`IsMU`), Hall's Matching, & Deficiency -/

/-- A CNF formula `F` is **minimally unsatisfiable (`MU`)** when it is duplicate-free,
unsatisfiable, and deleting any single clause yields a satisfiable formula. -/
def IsMU {n : Nat} (F : CNF n) : Prop :=
  F.Nodup ∧ F.Unsatisfiable ∧ ∀ c ∈ F, Satisfiable (F.erase c)

/-- If `F` is unsatisfiable and every single-clause deletion `F.erase c` is satisfiable, then
`F` is automatically duplicate-free, hence `IsMU F`. -/
theorem isMU_of_unsat_erase_sat {n : Nat} {F : CNF n}
    (hunsat : F.Unsatisfiable) (herase : ∀ c ∈ F, Satisfiable (F.erase c)) : IsMU F := by
  refine ⟨?_, hunsat, herase⟩
  by_contra hnot_nd
  have hex_dup : ∃ c ∈ F, c ∈ F.erase c := by
    have haux : ∀ l : List (Clause n), ¬ l.Nodup → ∃ c ∈ l, c ∈ l.erase c := by
      intro l
      induction l with
      | nil => intro h; exact False.elim (h List.nodup_nil)
      | cons d ds ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          by_cases hd : d ∈ ds
          · exact ⟨d, List.mem_cons_self, by simp [List.erase_cons_head, hd]⟩
          · have hds_nd : ¬ ds.Nodup := fun h => hnd ⟨hd, h⟩
            obtain ⟨c, hc, hce⟩ := ih hds_nd
            refine ⟨c, List.mem_cons_of_mem d hc, ?_⟩
            by_cases hcd : c = d
            · subst hcd; exact False.elim (hd hc)
            · simp [List.erase_cons_tail (a := c) (b := d) (by simp [Ne.symm hcd]), hce]
    exact haux F hnot_nd
  obtain ⟨c, hc, hce⟩ := hex_dup
  have hsub : ∀ d ∈ F, d ∈ F.erase c := fun d hd => by
    by_cases hdc : d = c
    · subst hdc; exact hce
    · exact (List.mem_erase_of_ne hdc).mpr hd
  exact (unsatisfiable_iff_not_satisfiable F).mp hunsat
    (satisfiable_of_subset hsub (herase c hc))

/-- Every minimally unsatisfiable CNF formula is nonempty. -/
theorem isMU_ne_nil {n : Nat} {F : CNF n} (hmu : IsMU F) : F ≠ [] := by
  intro hnil
  subst hnil
  have h := hmu.2.1 (fun _ => false)
  cases h

/-- In a minimally unsatisfiable formula, no clause is a tautology (no clause contains both
`⟨v, true⟩` and `⟨v, false⟩`). -/
theorem isMU_no_tautology {n : Nat} {F : CNF n} (hmu : IsMU F) {c : Clause n} (hc : c ∈ F)
    (v : Fin n) : ¬ (⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c) := by
  rintro ⟨hT, hF⟩
  obtain ⟨a, ha⟩ := hmu.2.2 c hc
  have hca : c.eval a = true := by
    cases hav : a v with
    | true => exact (Clause.eval_eq_true_iff c a).mpr ⟨⟨v, true⟩, hT, by simp [Lit.eval, hav]⟩
    | false => exact (Clause.eval_eq_true_iff c a).mpr ⟨⟨v, false⟩, hF, by simp [Lit.eval, hav]⟩
  have hFa : F.eval a = true := by
    refine (CNF.eval_eq_true_iff F a).mpr fun d hd => ?_
    by_cases hdc : d = c
    · subst hdc; exact hca
    · exact (CNF.eval_eq_true_iff (F.erase c) a).mp ha d ((List.mem_erase_of_ne hdc).mpr hd)
  exact (unsatisfiable_iff_not_satisfiable F).mp hmu.2.1 ⟨a, hFa⟩

/-- In a minimally unsatisfiable formula, no distinct clause subsumes another clause. -/
theorem isMU_no_subsumption {n : Nat} {F : CNF n} (hmu : IsMU F)
    {c₁ c₂ : Clause n} (h1 : c₁ ∈ F) (h2 : c₂ ∈ F) (hne : c₁ ≠ c₂) :
    ¬ (∀ l ∈ c₁, l ∈ c₂) := by
  intro hsub
  obtain ⟨a, ha⟩ := hmu.2.2 c₂ h2
  have hc1_mem : c₁ ∈ F.erase c₂ := (List.mem_erase_of_ne hne).mpr h1
  have hc1_ev : c₁.eval a = true := (CNF.eval_eq_true_iff (F.erase c₂) a).mp ha c₁ hc1_mem
  obtain ⟨l, hl1, hla⟩ := (Clause.eval_eq_true_iff c₁ a).mp hc1_ev
  have hc2_ev : c₂.eval a = true := (Clause.eval_eq_true_iff c₂ a).mpr ⟨l, hsub l hl1, hla⟩
  have hFa : F.eval a = true := by
    refine (CNF.eval_eq_true_iff F a).mpr fun d hd => ?_
    by_cases hdc : d = c₂
    · subst hdc; exact hc2_ev
    · exact (CNF.eval_eq_true_iff (F.erase c₂) a).mp ha d ((List.mem_erase_of_ne hdc).mpr hd)
  exact (unsatisfiable_iff_not_satisfiable F).mp hmu.2.1 ⟨a, hFa⟩

/-- Every minimally unsatisfiable CNF formula is lean (Kullmann 2003). -/
theorem isMU_implies_isLean {n : Nat} {F : CNF n} (hmu : IsMU F) : IsLean F := by
  rw [isLean_iff_no_satisfied_clause]
  intro φ haut c hc
  cases hsat : clauseSatisfiedBy φ c with
  | false => rfl
  | true =>
      exfalso
      have hsub : ∀ d ∈ reduceCNF φ F, d ∈ F.erase c := by
        intro d hd
        obtain ⟨hdF, hdnsat⟩ := (mem_reduceCNF_of_isAutarky haut).mp hd
        have hne : d ≠ c := fun heq => by subst heq; rw [hsat] at hdnsat; cases hdnsat
        exact (List.mem_erase_of_ne hne).mpr hdF
      have hred_sat : Satisfiable (reduceCNF φ F) :=
        satisfiable_of_subset hsub (hmu.2.2 c hc)
      have hF_sat : Satisfiable F := (autarky_preserves_sat haut).mpr hred_sat
      exact (unsatisfiable_iff_not_satisfiable F).mp hmu.2.1 hF_sat

/-- Every clause of a minimally unsatisfiable CNF formula is resolution-usable. -/
theorem isMU_all_resUsable {n : Nat} {F : CNF n} (hmu : IsMU F) :
    ∀ c ∈ F, IsResUsable F c :=
  (kullmann_isLean_iff_all_resUsable F).mp (isMU_implies_isLean hmu)

/-- Computable enumeration of all `2 ^ n` total assignments over `n` variables. -/
def allAssignments : (n : Nat) → List (Assignment n)
  | 0 => [fun v => nomatch v]
  | n + 1 =>
      let rest := allAssignments n
      (rest.map fun a => Fin.cases false a) ++ (rest.map fun a => Fin.cases true a)

/-- Completeness of `allAssignments n`: every `a : Assignment n` appears in `allAssignments n`. -/
theorem mem_allAssignments {n : Nat} (a : Assignment n) : a ∈ allAssignments n := by
  induction n with
  | zero =>
      refine List.mem_singleton.mpr ?_
      funext v; exact nomatch v
  | succ n ih =>
      dsimp only [allAssignments]
      let tail : Assignment n := fun i => a i.succ
      have hrec : Fin.cases (a 0) tail = a := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [← hrec]
      cases a 0 with
      | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨tail, ih tail, rfl⟩)
      | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨tail, ih tail, rfl⟩)

/-- Computable Boolean unsatisfiability checker for `F : CNF n`. -/
def isUnsatBool {n : Nat} (F : CNF n) : Bool :=
  (allAssignments n).all fun a => !F.eval a

/-- `isUnsatBool F = true` iff `F.Unsatisfiable`. -/
theorem isUnsatBool_eq_true_iff {n : Nat} (F : CNF n) :
    isUnsatBool F = true ↔ F.Unsatisfiable := by
  simp only [isUnsatBool, CNF.Unsatisfiable, List.all_eq_true, Bool.not_eq_true']
  exact ⟨fun h a => h a (mem_allAssignments a), fun h a _ => h a⟩

private def extractMUCoreAux {n : Nat} : Nat → CNF n → CNF n
  | 0, F => F
  | fuel + 1, F =>
      match F.find? (fun c => isUnsatBool (F.erase c)) with
      | none => F
      | some c => extractMUCoreAux fuel (F.erase c)

/-- Constructively extract a minimally unsatisfiable core `extractMUCore F ⊆ F` from any
unsatisfiable CNF formula `F`. -/
def extractMUCore {n : Nat} (F : CNF n) : CNF n :=
  let G := dedupLits F
  extractMUCoreAux G.length G

private theorem extractMUCoreAux_spec {n : Nat} :
    ∀ (fuel : Nat) (G : CNF n),
      G.length ≤ fuel →
      G.Nodup →
      G.Unsatisfiable →
      IsMU (extractMUCoreAux fuel G) ∧ ∀ c ∈ extractMUCoreAux fuel G, c ∈ G := by
  intro fuel
  induction fuel with
  | zero =>
      intro G hlen _ hunsat
      have hnil : G = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil
      have h := hunsat (fun _ => false)
      cases h
  | succ fuel ih =>
      intro G hlen hnd hunsat
      dsimp only [extractMUCoreAux]
      cases hf : G.find? (fun c => isUnsatBool (G.erase c)) with
      | none =>
          refine ⟨⟨hnd, hunsat, fun c hc => ?_⟩, fun _ h => h⟩
          by_contra hnsat
          have hu : CNF.Unsatisfiable (G.erase c) :=
            (unsatisfiable_iff_not_satisfiable _).mpr hnsat
          exact List.find?_eq_none.mp hf c hc ((isUnsatBool_eq_true_iff _).mpr hu)
      | some c =>
          have hcG : c ∈ G := List.mem_of_find?_eq_some hf
          have hfs := List.find?_some hf
          have hu : CNF.Unsatisfiable (G.erase c) := (isUnsatBool_eq_true_iff _).mp hfs
          have hlen' : (G.erase c).length ≤ fuel := by
            rw [List.length_erase_of_mem hcG]
            omega
          obtain ⟨hmu, hsub⟩ := ih (G.erase c) hlen' (hnd.erase c) hu
          exact ⟨hmu, fun d hd => List.mem_of_mem_erase (hsub d hd)⟩

/-- Specification of `extractMUCore F`: when `F` is unsatisfiable, `extractMUCore F` is a
minimally unsatisfiable sub-CNF of `F`. -/
theorem extractMUCore_spec {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable) :
    IsMU (extractMUCore F) ∧ ∀ c ∈ extractMUCore F, c ∈ F := by
  have hsub1 : ∀ c ∈ F, c ∈ dedupLits F := fun c hc => mem_dedupLits.mpr hc
  have hunsat1 : CNF.Unsatisfiable (dedupLits F) := unsatisfiable_of_subset hsub1 hunsat
  obtain ⟨hmu, hsub2⟩ :=
    extractMUCoreAux_spec (dedupLits F).length (dedupLits F) (Nat.le_refl _) (nodup_dedupLits F) hunsat1
  exact ⟨hmu, fun c hc => mem_dedupLits.mp (hsub2 c hc)⟩

/-- Signed clause-variable deficiency `δ(S) := |S| - |Var(S)|` of a finite set of clauses `S`. -/
def finsetDeficiency {n : Nat} (S : Finset (Clause n)) : Int :=
  (S.card : Int) - ((S.biUnion clauseVars).card : Int)

/-- Signed clause-variable deficiency `δ(F) := |F.toFinset| - |cnfVars F|` of a CNF formula `F`. -/
def deficiency {n : Nat} (F : CNF n) : Int :=
  finsetDeficiency F.toFinset

/-- Maximum deficiency `δ*(F) := max_{S ⊆ F.toFinset} (|S| - |Var(S)|)` as a natural number
(truncated below at `0`, attained at `∅`). -/
def maxDeficiency {n : Nat} (F : CNF n) : Nat :=
  F.toFinset.powerset.sup fun S => S.card - (S.biUnion clauseVars).card

/-- Every sub-CNF `S ⊆ F.toFinset` has deficiency at most `maxDeficiency F`. -/
theorem finsetDeficiency_le_maxDeficiency {n : Nat} {F : CNF n} {S : Finset (Clause n)}
    (hS : S ⊆ F.toFinset) : finsetDeficiency S ≤ (maxDeficiency F : Int) := by
  have hle : S.card - (S.biUnion clauseVars).card ≤ maxDeficiency F :=
    Finset.le_sup (f := fun T : Finset (Clause n) => T.card - (T.biUnion clauseVars).card)
      (Finset.mem_powerset.mpr hS)
  dsimp only [finsetDeficiency]
  omega

/-- `deficiency F ≤ maxDeficiency F`. -/
theorem deficiency_le_maxDeficiency {n : Nat} (F : CNF n) :
    deficiency F ≤ (maxDeficiency F : Int) :=
  finsetDeficiency_le_maxDeficiency (Finset.Subset.refl _)

/-- `maxDeficiency F ≤ F.toFinset.card`. -/
theorem maxDeficiency_le_card {n : Nat} (F : CNF n) :
    maxDeficiency F ≤ F.toFinset.card := by
  dsimp only [maxDeficiency]
  refine Finset.sup_le fun S hS => ?_
  have hcard := Finset.card_le_card (Finset.mem_powerset.mp hS)
  omega

/-- Monotonicity of `maxDeficiency` under clause-set inclusion. -/
theorem maxDeficiency_mono {n : Nat} {F₁ F₂ : CNF n} (hsub : ∀ c ∈ F₁, c ∈ F₂) :
    maxDeficiency F₁ ≤ maxDeficiency F₂ := by
  dsimp only [maxDeficiency]
  refine Finset.sup_le fun S hS => ?_
  have hS2 : S ⊆ F₂.toFinset := fun c hc =>
    List.mem_toFinset.mpr (hsub c (List.mem_toFinset.mp (Finset.mem_powerset.mp hS hc)))
  exact Finset.le_sup (f := fun T : Finset (Clause n) => T.card - (T.biUnion clauseVars).card)
    (Finset.mem_powerset.mpr hS2)

/-- `maxDeficiency F = 0` iff every subset `S ⊆ F.toFinset` satisfies Hall's condition
`S.card ≤ (S.biUnion clauseVars).card`. -/
theorem maxDeficiency_eq_zero_iff {n : Nat} (F : CNF n) :
    maxDeficiency F = 0 ↔ ∀ S ⊆ F.toFinset, S.card ≤ (S.biUnion clauseVars).card := by
  constructor
  · intro h0 S hS
    have hle := finsetDeficiency_le_maxDeficiency hS
    rw [h0] at hle
    dsimp only [finsetDeficiency] at hle
    omega
  · intro hall
    apply Nat.eq_zero_of_le_zero
    dsimp only [maxDeficiency]
    refine Finset.sup_le fun S hS => ?_
    have := hall S (Finset.mem_powerset.mp hS)
    omega

/-- Existence of a clause-to-variable matching in the incidence bipartite graph of `F`:
an injection `m` assigning each clause `c ∈ F.toFinset` to a variable `m c ∈ clauseVars c`. -/
def HasClauseVarMatching {n : Nat} (F : CNF n) : Prop :=
  ∃ m : { c : Clause n // c ∈ F.toFinset } → Fin n,
    Function.Injective m ∧ ∀ c, m c ∈ clauseVars c.1

/-- **Matched-CNF Satisfiability (Tovey 1984):** any CNF formula admitting an injective
clause-to-variable matching is satisfiable. -/
theorem matchedCNF_sat {n : Nat} {F : CNF n} (hm : HasClauseVarMatching F) : Satisfiable F := by
  classical
  obtain ⟨m, hinj, hmem⟩ := hm
  let pickSign (c : Clause n) (v : Fin n) : Bool :=
    match c.find? (fun l => decide (l.var = v)) with
    | some l => l.sign
    | none => false
  let a : Assignment n := fun v =>
    if h : ∃ c : { c : Clause n // c ∈ F.toFinset }, m c = v then
      pickSign (Classical.choose h).1 v
    else false
  refine ⟨a, (CNF.eval_eq_true_iff F a).mpr fun c hc => ?_⟩
  let c' : { c : Clause n // c ∈ F.toFinset } := ⟨c, List.mem_toFinset.mpr hc⟩
  have hex : ∃ d : { c : Clause n // c ∈ F.toFinset }, m d = m c' := ⟨c', rfl⟩
  have huniq : Classical.choose hex = c' := hinj (Classical.choose_spec hex)
  have hv_mem : m c' ∈ clauseVars c := hmem c'
  obtain ⟨l₀, hl₀, hl₀_var⟩ := mem_clauseVars.mp hv_mem
  cases hf : c.find? (fun l => decide (l.var = m c')) with
  | none =>
      exfalso
      exact List.find?_eq_none.mp hf l₀ hl₀ (decide_eq_true hl₀_var)
  | some l =>
      have hl_in : l ∈ c := List.mem_of_find?_eq_some hf
      have hfs := List.find?_some hf
      have hl_var : l.var = m c' := of_decide_eq_true hfs
      refine (Clause.eval_eq_true_iff c a).mpr ⟨l, hl_in, ?_⟩
      dsimp only [Lit.eval, a]
      simp only [hl_var, hex, ↓reduceDIte, huniq]
      dsimp only [c', pickSign]
      rw [hf]
      exact beq_self_eq_true l.sign

/-- **Hall's Theorem for Clause–Variable Incidence Graphs:** `maxDeficiency F = 0` implies
existence of a clause-to-variable matching. -/
theorem maxDeficiency_zero_implies_matched {n : Nat} {F : CNF n}
    (h0 : maxDeficiency F = 0) : HasClauseVarMatching F := by
  classical
  have hall := (maxDeficiency_eq_zero_iff F).mp h0
  let t : { c : Clause n // c ∈ F.toFinset } → Finset (Fin n) := fun c => clauseVars c.1
  have hcond : ∀ A : Finset { c : Clause n // c ∈ F.toFinset }, A.card ≤ (A.biUnion t).card := by
    intro A
    let S : Finset (Clause n) := A.image Subtype.val
    have hS_sub : S ⊆ F.toFinset := by
      intro c hc
      obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hc
      exact c'.2
    have hcard : S.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hbi : A.biUnion t = S.biUnion clauseVars := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, t, S]
      constructor
      · rintro ⟨c', hc', hv⟩; exact ⟨c'.1, ⟨c', hc', rfl⟩, hv⟩
      · rintro ⟨c, ⟨c', hc', rfl⟩, hv⟩; exact ⟨c', hc', hv⟩
    rw [← hcard, hbi]
    exact hall S hS_sub
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond

/-- **Zero Maximum Deficiency Implies Satisfiability (Tarsi / Aharoni–Linial / Tovey):**
every CNF formula with `maxDeficiency F = 0` is satisfiable. -/
theorem maxDeficiency_zero_implies_sat {n : Nat} {F : CNF n}
    (h0 : maxDeficiency F = 0) : Satisfiable F :=
  matchedCNF_sat (maxDeficiency_zero_implies_matched h0)

/-- Every unsatisfiable CNF formula has `maxDeficiency F ≥ 1`. -/
theorem unsat_implies_maxDeficiency_pos {n : Nat} {F : CNF n}
    (hunsat : F.Unsatisfiable) : 1 ≤ maxDeficiency F := by
  by_contra hlt
  have h0 : maxDeficiency F = 0 := by omega
  exact (unsatisfiable_iff_not_satisfiable F).mp hunsat (maxDeficiency_zero_implies_sat h0)

/-- Every nonempty lean CNF formula has `maxDeficiency F ≥ 1`. -/
theorem isLean_nonempty_implies_maxDeficiency_pos {n : Nat} {F : CNF n}
    (hlean : IsLean F) (hne : F ≠ []) : 1 ≤ maxDeficiency F := by
  by_contra hlt
  have h0 : maxDeficiency F = 0 := by omega
  have hsat : Satisfiable F := maxDeficiency_zero_implies_sat h0
  have hempty : leanKernel F = [] := (sat_iff_leanKernel_empty F).mp hsat
  rw [(isLean_iff_leanKernel_eq F).mp hlean] at hempty
  exact hne hempty

/-- **Hall Matching into a Restricted Variable Set:** if `G` satisfies Hall's condition into
variable set `V_rem`, then there exists a partial assignment `β` supported inside `V_rem`
that satisfies every clause of `G`. -/
theorem hall_matching_disjoint_vars_sat {n : Nat} (G : Finset (Clause n)) (V_rem : Finset (Fin n))
    (hhall : ∀ S ⊆ G, S.card ≤ ((S.biUnion clauseVars) ∩ V_rem).card) :
    ∃ β : PAssign n, passignDom β ⊆ V_rem ∧ ∀ c ∈ G, clauseSatisfiedBy β c = true := by
  classical
  let t : { c : Clause n // c ∈ G } → Finset (Fin n) := fun c => clauseVars c.1 ∩ V_rem
  have hcond : ∀ A : Finset { c : Clause n // c ∈ G }, A.card ≤ (A.biUnion t).card := by
    intro A
    let S : Finset (Clause n) := A.image Subtype.val
    have hS_sub : S ⊆ G := by
      intro c hc
      obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hc
      exact c'.2
    have hcard : S.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hbi : A.biUnion t = (S.biUnion clauseVars) ∩ V_rem := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_image, t, S]
      constructor
      · rintro ⟨c', hc', hv1, hv2⟩; exact ⟨⟨c'.1, ⟨c', hc', rfl⟩, hv1⟩, hv2⟩
      · rintro ⟨⟨c, ⟨c', hc', rfl⟩, hv1⟩, hv2⟩; exact ⟨c', hc', hv1, hv2⟩
    rw [← hcard, hbi]
    exact hhall S hS_sub
  obtain ⟨m, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond
  let pickSign (c : Clause n) (v : Fin n) : Bool :=
    match c.find? (fun l => decide (l.var = v)) with
    | some l => l.sign
    | none => false
  let β : PAssign n := fun v =>
    if h : ∃ c : { c : Clause n // c ∈ G }, m c = v then
      some (pickSign (Classical.choose h).1 v)
    else none
  refine ⟨β, ?_, fun c hc => ?_⟩
  · intro v hv
    obtain ⟨b, hb⟩ := (mem_passignDom_iff β v).mp hv
    dsimp only [β] at hb
    by_cases hex : ∃ c : { c : Clause n // c ∈ G }, m c = v
    · have := (Finset.mem_inter.mp (hmem (Classical.choose hex))).2
      rwa [Classical.choose_spec hex] at this
    · simp only [hex, ↓reduceDIte] at hb; cases hb
  · let c' : { c : Clause n // c ∈ G } := ⟨c, hc⟩
    have hex : ∃ d : { c : Clause n // c ∈ G }, m d = m c' := ⟨c', rfl⟩
    have huniq : Classical.choose hex = c' := hinj (Classical.choose_spec hex)
    have hv_mem : m c' ∈ clauseVars c := (Finset.mem_inter.mp (hmem c')).1
    obtain ⟨l₀, hl₀, hl₀_var⟩ := mem_clauseVars.mp hv_mem
    cases hf : c.find? (fun l => decide (l.var = m c')) with
    | none =>
        exfalso
        exact List.find?_eq_none.mp hf l₀ hl₀ (decide_eq_true hl₀_var)
    | some l =>
        have hl_in : l ∈ c := List.mem_of_find?_eq_some hf
        have hfs := List.find?_some hf
        have hl_var : l.var = m c' := of_decide_eq_true hfs
        refine (clauseSatisfiedBy_iff β c).mpr ⟨l, hl_in, ?_⟩
        dsimp only [β]
        simp only [hl_var, hex, ↓reduceDIte, huniq]
        dsimp only [c', pickSign]
        rw [hf]

/-- **Strict Proper-Subset Deficiency Drop for `MU` Formulas (Aharoni–Linial 1986 / Kullmann
2003):** every proper subset `F₁ ⊊ F.toFinset` of a minimally unsatisfiable formula `F`
satisfies `finsetDeficiency F₁ < deficiency F`. -/
theorem strict_deficiency_subcnf_of_isMU {n : Nat} {F : CNF n} (hmu : IsMU F) :
    ∀ F₁ : Finset (Clause n), F₁ ⊂ F.toFinset → finsetDeficiency F₁ < deficiency F := by
  have hgen : ∀ (k : Nat) (F₁ : Finset (Clause n)),
      F₁ ⊂ F.toFinset → (F.toFinset \ F₁).card ≤ k → finsetDeficiency F₁ < deficiency F := by
    intro k
    induction k with
    | zero =>
        intro F₁ hss hcard
        exfalso
        obtain ⟨c, hcF, hc1⟩ := Finset.exists_of_ssubset hss
        have hpos := Finset.card_pos.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hcF, hc1⟩⟩
        omega
    | succ k ih =>
        intro F₁ hss hcard
        let G : Finset (Clause n) := F.toFinset \ F₁
        let V₁ : Finset (Fin n) := F₁.biUnion clauseVars
        let V_rem : Finset (Fin n) := Finset.univ \ V₁
        have hhall_fail : ¬ ∀ S ⊆ G, S.card ≤ ((S.biUnion clauseVars) ∩ V_rem).card := by
          intro hhall
          obtain ⟨β, hβ_dom, hβ_sat⟩ := hall_matching_disjoint_vars_sat G V_rem hhall
          obtain ⟨c₀, hc₀F, hc₀1⟩ := Finset.exists_of_ssubset hss
          obtain ⟨α, hα⟩ := hmu.2.2 c₀ (List.mem_toFinset.mp hc₀F)
          let a : Assignment n := passignExtend β α
          have ha : F.eval a = true := by
            refine (CNF.eval_eq_true_iff F a).mpr fun c hc => ?_
            by_cases hc1 : c ∈ F₁
            · have hnt : clauseTouches β c = false := by
                refine (clauseTouches_eq_false_iff β c).mpr fun l hl => ?_
                cases hβ : β l.var with
                | none => rfl
                | some b =>
                    exfalso
                    have hv_dom : l.var ∈ passignDom β := (mem_passignDom_iff β l.var).mpr ⟨b, hβ⟩
                    have hv_rem : l.var ∈ V_rem := hβ_dom hv_dom
                    have hv_1 : l.var ∈ V₁ :=
                      Finset.mem_biUnion.mpr ⟨c, hc1, mem_clauseVars.mpr ⟨l, hl, rfl⟩⟩
                    exact (Finset.mem_sdiff.mp hv_rem).2 hv_1
              rw [eval_extend_of_not_touches hnt α]
              have hne : c ≠ c₀ := fun heq => hc₀1 (heq ▸ hc1)
              exact (CNF.eval_eq_true_iff (F.erase c₀) α).mp hα c ((List.mem_erase_of_ne hne).mpr hc)
            · have hcG : c ∈ G := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hc, hc1⟩
              exact eval_extend_of_satisfiedBy (hβ_sat c hcG) α
          exact (unsatisfiable_iff_not_satisfiable F).mp hmu.2.1 ⟨a, ha⟩
        push Not at hhall_fail
        obtain ⟨S, hSG, hS_lt⟩ := hhall_fail
        have hS_ne : S.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          subst hempty
          simp at hS_lt
        have hdisj : Disjoint F₁ S := Finset.disjoint_left.mpr fun c hc1 hcS =>
          (Finset.mem_sdiff.mp (hSG hcS)).2 hc1
        have hU_sub : F₁ ∪ S ⊆ F.toFinset :=
          Finset.union_subset hss.subset (fun c hc => (Finset.mem_sdiff.mp (hSG hc)).1)
        have hcard_U : (F₁ ∪ S).card = F₁.card + S.card := Finset.card_union_of_disjoint hdisj
        have hvars_U : (F₁ ∪ S).biUnion clauseVars ⊆ V₁ ∪ ((S.biUnion clauseVars) ∩ V_rem) := by
          intro v hv
          rw [Finset.union_biUnion] at hv
          rcases Finset.mem_union.mp hv with hv1 | hvS
          · exact Finset.mem_union_left _ hv1
          · by_cases hv1 : v ∈ V₁
            · exact Finset.mem_union_left _ hv1
            · exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨hvS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv1⟩⟩)
        have hvars_card : ((F₁ ∪ S).biUnion clauseVars).card ≤
            V₁.card + ((S.biUnion clauseVars) ∩ V_rem).card :=
          Nat.le_trans (Finset.card_le_card hvars_U) (Finset.card_union_le _ _)
        have hdef_inc : finsetDeficiency F₁ < finsetDeficiency (F₁ ∪ S) := by
          dsimp only [finsetDeficiency, V₁] at *
          omega
        by_cases heq : F₁ ∪ S = F.toFinset
        · rw [heq] at hdef_inc
          exact hdef_inc
        · have hss' : F₁ ∪ S ⊂ F.toFinset := Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, heq⟩
          have hsdiff_sub : F.toFinset \ (F₁ ∪ S) ⊂ G := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro c hc
              obtain ⟨hcF, hcn⟩ := Finset.mem_sdiff.mp hc
              exact Finset.mem_sdiff.mpr ⟨hcF, fun hc1 => hcn (Finset.mem_union_left _ hc1)⟩
            · intro heq_s
              obtain ⟨c, hcS⟩ := hS_ne
              have hcG : c ∈ G := hSG hcS
              rw [← heq_s] at hcG
              exact (Finset.mem_sdiff.mp hcG).2 (Finset.mem_union_right _ hcS)
          have hcard' : (F.toFinset \ (F₁ ∪ S)).card ≤ k := by
            have := Finset.card_lt_card hsdiff_sub
            dsimp only [G] at this
            omega
          exact lt_trans hdef_inc (ih (F₁ ∪ S) hss' hcard')
  intro F₁ hss
  exact hgen (F.toFinset \ F₁).card F₁ hss (Nat.le_refl _)

/-- **Tarsi's Lemma / Aharoni–Linial Theorem (1986):** every minimally unsatisfiable CNF
formula has strictly positive clause-variable deficiency (`1 ≤ deficiency F`). -/
theorem tarsi_aharoni_linial_mu_deficiency_pos {n : Nat} {F : CNF n} (hmu : IsMU F) :
    (1 : Int) ≤ deficiency F := by
  have hne : F.toFinset.Nonempty := by
    cases h : F with
    | nil => exact False.elim (isMU_ne_nil hmu h)
    | cons c cs => exact ⟨c, List.mem_toFinset.mpr List.mem_cons_self⟩
  have hss : (∅ : Finset (Clause n)) ⊂ F.toFinset := Finset.empty_ssubset.mpr hne
  have hlt := strict_deficiency_subcnf_of_isMU hmu ∅ hss
  have h0 : finsetDeficiency (∅ : Finset (Clause n)) = 0 := by simp [finsetDeficiency]
  omega

/-- **Exact Maximum-Deficiency Identity for `MU` Formulas:** for every minimally unsatisfiable
CNF formula `F`, `maxDeficiency F` equals `deficiency F`. -/
theorem maxDeficiency_eq_deficiency_of_isMU {n : Nat} {F : CNF n} (hmu : IsMU F) :
    (maxDeficiency F : Int) = deficiency F := by
  have hge := deficiency_le_maxDeficiency F
  have hpos := tarsi_aharoni_linial_mu_deficiency_pos hmu
  have hle : (maxDeficiency F : Int) ≤ deficiency F := by
    have hnat : maxDeficiency F ≤ (deficiency F).toNat := by
      dsimp only [maxDeficiency]
      refine Finset.sup_le fun S hS => ?_
      have hS_sub : S ⊆ F.toFinset := Finset.mem_powerset.mp hS
      by_cases heq : S = F.toFinset
      · subst heq
        dsimp only [deficiency, finsetDeficiency]
        omega
      · have hlt := strict_deficiency_subcnf_of_isMU hmu S
          (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, heq⟩)
        dsimp only [deficiency, finsetDeficiency] at hlt ⊢
        omega
    omega
  omega

end PNP.AutarkyAndLeanKernelCore
