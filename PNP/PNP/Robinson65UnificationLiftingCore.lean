/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# First-Order Clausal Syntax, Robinson Unification MGU, & Lifting Lemma (Robinson 1965)

Formalizes the syntactic, unification, and lifting foundations of J. A. Robinson,
*"A Machine-Oriented Logic Based on the Resolution Principle"*, *Journal of the ACM*
**12**(1):23–41 (January 1965), `doi:10.1145/321250.321253`:

1. **First-Order Clausal Syntax & Substitutions:**
   - First-order terms `FOTerm` (variables `var v` and function applications `app f args`),
     atoms `FOAtom`, signed literals `FOLit`, clauses `FOClause := List FOLit`, clause sets
     `CNFSet := FOClause → Prop`, general substitutions `FOSubst := Nat → FOTerm`, computable
     finite substitution maps `SubstMap := List (Nat × FOTerm)`, and variable-disjoint renaming
     (`renameClause`, `renameLeft`, `renameRight`).
2. **Computable Robinson Unification Algorithm with Occurs-Check:**
   - Equation-list unification `foUnifyEqs`, term unification `foUnify`, atom unification
     `foUnifyAtom`, and simultaneous multi-term / multi-atom unification `foUnifySet` /
     `foUnifyAtomList`, terminating on the lexicographic measure `((eqsVars eqs).card, eqsSize eqs)`.
   - Proves **Soundness, Completeness, Idempotence, and Strong Most General Unifier (MGU)**
     (`robinson65_unification_mgu`, `foUnifyAtom_spec`, `robinson65_unifySet_mgu`).
3. **Binary Resolution, Factoring, & Robinson's Lifting Lemma:**
   - Binary factoring `FOFactor` (and reflexive-transitive closure `FOFactorStar`), standardized-apart
     binary resolution `FOBinaryResolvent`, and Robinson's simultaneous multi-literal subset
     resolution `FORobinsonSubsetResolvent`.
   - **Flagship Lemma 1 (`robinson65_lifting_lemma`):** Any ground resolvent `R'` of instances
     `σ₁(C₁)` and `σ₂(C₂)` lifts to factored clauses `F₁, F₂` and a first-order binary resolvent
     `R` whose instance under a combined substitution `τ` has the exact same literal set as `R'`
     (together with `robinson65_lifting_lemma_disjoint` for variable-disjoint parent clauses).
-/

namespace PNP.Robinson65UnificationLiftingCore

/-! ## Section 1: First-Order Terms, Atoms, Literals, Clauses, & Variable Sets -/

/-- A first-order term built from variables (`Nat`) and function applications (`Nat` symbol with
an arbitrary finite list of argument terms; constants are `app c []`). -/
inductive FOTerm : Type where
  | var (v : Nat)
  | app (f : Nat) (args : List FOTerm)
deriving Repr

/-- Structural decidable equality on first-order terms. -/
def FOTerm.decEq : (s t : FOTerm) → Decidable (s = t)
  | .var u, .var v =>
    if h : u = v then isTrue (h ▸ rfl)
    else isFalse (fun heq => h (FOTerm.var.inj heq))
  | .var _, .app _ _ => isFalse (fun h => by cases h)
  | .app _ _, .var _ => isFalse (fun h => by cases h)
  | .app f xs, .app g ys =>
    if hf : f = g then
      match decEqList xs ys with
      | isTrue hxy => isTrue (by rw [hf, hxy])
      | isFalse hxy => isFalse (fun h => hxy (FOTerm.app.inj h).2)
    else isFalse (fun h => hf (FOTerm.app.inj h).1)
where
  decEqList : (xs ys : List FOTerm) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | x :: xs, y :: ys =>
      match FOTerm.decEq x y, decEqList xs ys with
      | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
      | isFalse hx, _ => isFalse (fun h => hx (List.cons.inj h).1)
      | _, isFalse hxs => isFalse (fun h => hxs (List.cons.inj h).2)

instance : DecidableEq FOTerm := FOTerm.decEq

/-- A first-order atomic formula `P(t₁, ..., tₖ)` with predicate symbol `pred : Nat`. -/
structure FOAtom where
  pred : Nat
  args : List FOTerm
deriving DecidableEq, Repr

/-- A signed first-order literal (`pos = true` for `A`, `pos = false` for `¬A`). -/
structure FOLit where
  pos : Bool
  atom : FOAtom
deriving DecidableEq, Repr

/-- Polarity negation of a first-order literal. -/
def FOLit.neg (l : FOLit) : FOLit :=
  ⟨!l.pos, l.atom⟩

/-- Double negation of a literal is the identity. -/
@[simp] theorem FOLit.neg_neg (l : FOLit) : l.neg.neg = l := by
  cases l with
  | mk p a => simp [FOLit.neg]

/-- A finite first-order clause represented as a list (disjunction) of signed literals. -/
abbrev FOClause := List FOLit

/-- A (possibly infinite) set of first-order clauses represented as a predicate `FOClause → Prop`. -/
abbrev CNFSet := FOClause → Prop

/-- Two lists have the same underlying set of elements (`∀ x, x ∈ xs ↔ x ∈ ys`). -/
def ListEquiv {α : Type} (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs ↔ x ∈ ys

/-- Reflexivity of `ListEquiv`. -/
theorem ListEquiv.refl {α : Type} (xs : List α) : ListEquiv xs xs :=
  fun _ => Iff.rfl

/-- Symmetry of `ListEquiv`. -/
theorem ListEquiv.symm {α : Type} {xs ys : List α} (h : ListEquiv xs ys) : ListEquiv ys xs :=
  fun x => (h x).symm

/-- Transitivity of `ListEquiv`. -/
theorem ListEquiv.trans {α : Type} {xs ys zs : List α}
    (h₁ : ListEquiv xs ys) (h₂ : ListEquiv ys zs) : ListEquiv xs zs :=
  fun x => (h₁ x).trans (h₂ x)

/-- Structural size of a first-order term (every node contributes `1`). -/
def FOTerm.size : FOTerm → Nat
  | .var _ => 1
  | .app _ args => 1 + argsSize args
where
  argsSize : List FOTerm → Nat
    | [] => 0
    | t :: ts => t.size + argsSize ts

/-- Every term has strictly positive size (`1 ≤ t.size`). -/
theorem FOTerm.one_le_size (t : FOTerm) : 1 ≤ t.size := by
  cases t with
  | var _ => simp [FOTerm.size]
  | app _ args => simp [FOTerm.size]

/-- Finite set of variables occurring in a first-order term. -/
def FOTerm.vars : FOTerm → Finset Nat
  | .var v => {v}
  | .app _ args => argsVars args
where
  argsVars : List FOTerm → Finset Nat
    | [] => ∅
    | t :: ts => t.vars ∪ argsVars ts

/-- Boolean occurs-check: returns `true` iff variable `v` occurs in term `t`. -/
def FOTerm.occurs (v : Nat) : FOTerm → Bool
  | .var w => decide (v = w)
  | .app _ args => argsOccurs v args
where
  argsOccurs (v : Nat) : List FOTerm → Bool
    | [] => false
    | t :: ts => t.occurs v || argsOccurs v ts

/-- `t.occurs v = true` iff `v ∈ t.vars`. -/
theorem FOTerm.occurs_eq_true_iff (v : Nat) :
    ∀ t : FOTerm, t.occurs v = true ↔ v ∈ t.vars := by
  intro t
  induction t using FOTerm.rec (motive_2 := fun args =>
      FOTerm.occurs.argsOccurs v args = true ↔ v ∈ FOTerm.vars.argsVars args) with
  | var w =>
    simp [FOTerm.occurs, FOTerm.vars]
  | app f args ih =>
    exact ih
  | nil =>
    simp [FOTerm.occurs.argsOccurs, FOTerm.vars.argsVars]
  | cons hd tl ihHd ihTl =>
    simp only [FOTerm.occurs.argsOccurs, FOTerm.vars.argsVars, Bool.or_eq_true, Finset.mem_union]
    exact ⟨fun h => h.elim (Or.inl ∘ ihHd.mp) (Or.inr ∘ ihTl.mp),
           fun h => h.elim (Or.inl ∘ ihHd.mpr) (Or.inr ∘ ihTl.mpr)⟩

/-- Helper characterizing `argsVars` via list membership. -/
theorem FOTerm.mem_argsVars_iff (v : Nat) (args : List FOTerm) :
    v ∈ FOTerm.vars.argsVars args ↔ ∃ t ∈ args, v ∈ t.vars := by
  induction args with
  | nil => simp [FOTerm.vars.argsVars]
  | cons hd tl ih =>
    simp only [FOTerm.vars.argsVars, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Finite set of variables occurring in an atomic formula. -/
def FOAtom.vars (a : FOAtom) : Finset Nat :=
  FOTerm.vars.argsVars a.args

/-- Finite set of variables occurring in a clause. -/
def FOClause.vars : FOClause → Finset Nat
  | [] => ∅
  | l :: ls => l.atom.vars ∪ FOClause.vars ls

/-- Membership in `FOClause.vars`. -/
theorem FOClause.mem_vars_iff (v : Nat) (C : FOClause) :
    v ∈ FOClause.vars C ↔ ∃ l ∈ C, v ∈ l.atom.vars := by
  induction C with
  | nil => simp [FOClause.vars]
  | cons l ls ih =>
    simp only [FOClause.vars, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-! ## Section 2: General Substitutions, Computable `SubstMap`, & Variable Renaming -/

/-- A general first-order substitution mapping every variable to a term. -/
abbrev FOSubst := Nat → FOTerm

/-- A computable finite substitution represented as an association list `(var, term)`. -/
abbrev SubstMap := List (Nat × FOTerm)

/-- Look up variable `v` in a finite substitution map (defaulting to `.var v`). -/
def substLookup : SubstMap → Nat → FOTerm
  | [], v => .var v
  | (w, t) :: rest, v => if v = w then t else substLookup rest v

/-- Convert a finite substitution map `SubstMap` into a total `FOSubst`. -/
def SubstMap.toFn (σ : SubstMap) : FOSubst :=
  substLookup σ

/-- Identity general substitution. -/
def idSubst : FOSubst := FOTerm.var

/-- Apply a general substitution `σ : FOSubst` to a first-order term. -/
def applySubst (σ : FOSubst) : FOTerm → FOTerm
  | .var v => σ v
  | .app f args => .app f (applySubstList σ args)
where
  applySubstList (σ : FOSubst) : List FOTerm → List FOTerm
    | [] => []
    | t :: ts => applySubst σ t :: applySubstList σ ts

/-- `applySubstList` agrees with `List.map (applySubst σ)`. -/
theorem applySubstList_eq_map (σ : FOSubst) (args : List FOTerm) :
    applySubst.applySubstList σ args = args.map (applySubst σ) := by
  induction args with
  | nil => rfl
  | cons hd tl ih => simp [applySubst.applySubstList, ih]

/-- Composition of general substitutions: `(compSubstFn τ σ) v = applySubst τ (σ v)`. -/
def compSubstFn (τ σ : FOSubst) : FOSubst :=
  fun v => applySubst τ (σ v)

/-- Applying the identity substitution leaves every term unchanged. -/
@[simp] theorem applySubst_id : ∀ t : FOTerm, applySubst idSubst t = t := by
  intro t
  induction t using FOTerm.rec (motive_2 := fun args =>
      applySubst.applySubstList idSubst args = args) with
  | var v => rfl
  | app f args ih => simp only [applySubst, ih]
  | nil => rfl
  | cons hd tl ihHd ihTl => simp only [applySubst.applySubstList, ihHd, ihTl]

/-- Composition law: `applySubst τ (applySubst σ t) = applySubst (compSubstFn τ σ) t`. -/
theorem applySubst_comp (τ σ : FOSubst) :
    ∀ t : FOTerm, applySubst τ (applySubst σ t) = applySubst (compSubstFn τ σ) t := by
  intro t
  induction t using FOTerm.rec (motive_2 := fun args =>
      applySubst.applySubstList τ (applySubst.applySubstList σ args) =
        applySubst.applySubstList (compSubstFn τ σ) args) with
  | var v => rfl
  | app f args ih => simp only [applySubst, ih]
  | nil => rfl
  | cons hd tl ihHd ihTl => simp only [applySubst.applySubstList, ihHd, ihTl]

/-- Two substitutions agreeing on all variables of `t` produce the same substituted term. -/
theorem applySubst_congr {σ τ : FOSubst} :
    ∀ t : FOTerm, (∀ v ∈ t.vars, σ v = τ v) → applySubst σ t = applySubst τ t := by
  intro t
  induction t using FOTerm.rec (motive_2 := fun args =>
      (∀ v ∈ FOTerm.vars.argsVars args, σ v = τ v) →
        applySubst.applySubstList σ args = applySubst.applySubstList τ args) with
  | var v =>
    intro h
    exact h v (Finset.mem_singleton_self v)
  | app f args ih =>
    intro h
    simp only [applySubst, ih h]
  | nil =>
    rfl
  | cons hd tl ihHd ihTl =>
    rename_i h
    simp only [applySubst.applySubstList, List.cons.injEq]
    refine ⟨ihHd (fun v hv => h v (Finset.mem_union_left _ hv)),
            ihTl (fun v hv => h v (Finset.mem_union_right _ hv))⟩

/-- A single-variable binding `[(v, t)]` acts as identity when `v ∉ u.vars`. -/
theorem applySubst_single_of_not_mem {v : Nat} {t u : FOTerm} (hv : v ∉ u.vars) :
    applySubst (SubstMap.toFn [(v, t)]) u = u := by
  calc
    applySubst (SubstMap.toFn [(v, t)]) u = applySubst idSubst u := by
      apply applySubst_congr
      intro w hw
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      simp [SubstMap.toFn, substLookup, idSubst, hne]
    _ = u := applySubst_id u

/-- Computable composition of finite substitution maps `σ₂ ∘ σ₁`. -/
def compSubst (σ₂ σ₁ : SubstMap) : SubstMap :=
  σ₁.map (fun p => (p.1, applySubst σ₂.toFn p.2)) ++ σ₂

/-- Lookup in `compSubst σ₂ σ₁` equals `compSubstFn σ₂.toFn σ₁.toFn`. -/
theorem compSubst_toFn (σ₂ σ₁ : SubstMap) (v : Nat) :
    (compSubst σ₂ σ₁).toFn v = compSubstFn σ₂.toFn σ₁.toFn v := by
  induction σ₁ with
  | nil =>
    simp [compSubst, SubstMap.toFn, substLookup, compSubstFn, applySubst]
  | cons hd tl ih =>
    rcases hd with ⟨w, t⟩
    simp only [compSubst, List.map_cons, List.cons_append, SubstMap.toFn, substLookup, compSubstFn]
    by_cases hvw : v = w
    · subst hvw; simp
    · simp only [hvw, ↓reduceIte]
      exact ih

/-- Applying `compSubst σ₂ σ₁` equals sequential application. -/
theorem applySubst_compSubst (σ₂ σ₁ : SubstMap) (t : FOTerm) :
    applySubst (compSubst σ₂ σ₁).toFn t = applySubst σ₂.toFn (applySubst σ₁.toFn t) := by
  rw [applySubst_comp]
  apply applySubst_congr
  intro v _
  exact compSubst_toFn σ₂ σ₁ v

/-- Applying a substitution to a term strictly increases size when a variable occurs properly
inside a non-variable term (the key lemma behind occurs-check completeness). -/
theorem size_lt_applySubst_of_occurs (σ : FOSubst) (v : Nat) :
    ∀ t : FOTerm, v ∈ t.vars →
      (t = .var v → (σ v).size ≤ (applySubst σ t).size) ∧
      (∀ f args, t = .app f args → (σ v).size < (applySubst σ t).size) := by
  intro t
  induction t using FOTerm.rec (motive_2 := fun args =>
      v ∈ FOTerm.vars.argsVars args →
        (σ v).size ≤ FOTerm.size.argsSize (applySubst.applySubstList σ args)) with
  | var w =>
    intro hv
    have hvw : v = w := Finset.mem_singleton.mp hv
    subst hvw
    exact ⟨fun _ => Nat.le_refl _, fun _ _ h => by cases h⟩
  | app f args ih =>
    intro hv
    refine ⟨(fun h => by cases h), (fun g bs h => ?_)⟩
    cases h
    have hle : (σ v).size ≤ FOTerm.size.argsSize (applySubst.applySubstList σ args) := ih hv
    simp only [applySubst, FOTerm.size]
    omega
  | nil =>
    rename_i hv
    simp [FOTerm.vars.argsVars] at hv
  | cons hd tl ihHd ihTl =>
    rename_i hv
    simp only [FOTerm.vars.argsVars, Finset.mem_union] at hv
    simp only [applySubst.applySubstList, FOTerm.size.argsSize]
    rcases hv with hhd | htl
    · have h1 := ihHd hhd
      cases hd with
      | var w =>
        have hvw : w = v := (Finset.mem_singleton.mp hhd).symm
        subst hvw
        have hle := h1.1 rfl
        omega
      | app f args =>
        have hlt := h1.2 f args rfl
        omega
    · have hle := ihTl htl
      omega

/-- Occurs-check impossibility: if `v ∈ (app f args).vars`, no substitution unifies `.var v`
with `.app f args`. -/
theorem no_unifier_of_occurs_app (σ : FOSubst) (v f : Nat) (args : List FOTerm)
    (hv : v ∈ (FOTerm.app f args).vars) :
    applySubst σ (.var v) ≠ applySubst σ (.app f args) := by
  intro heq
  have hlt := (size_lt_applySubst_of_occurs σ v (.app f args) hv).2 f args rfl
  simp only [applySubst] at heq
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

/-- Apply a substitution to an atom. -/
def applySubstAtom (σ : FOSubst) (a : FOAtom) : FOAtom :=
  ⟨a.pred, a.args.map (applySubst σ)⟩

/-- Apply a substitution to a literal. -/
def applySubstLit (σ : FOSubst) (l : FOLit) : FOLit :=
  ⟨l.pos, applySubstAtom σ l.atom⟩

/-- Apply a substitution to a clause. -/
def applySubstClause (σ : FOSubst) (C : FOClause) : FOClause :=
  C.map (applySubstLit σ)

/-- Atom composition law. -/
theorem applySubstAtom_comp (τ σ : FOSubst) (a : FOAtom) :
    applySubstAtom τ (applySubstAtom σ a) = applySubstAtom (compSubstFn τ σ) a := by
  cases a with
  | mk p args =>
    simp only [applySubstAtom, List.map_map, FOAtom.mk.injEq, true_and]
    apply List.map_congr_left
    intro t _
    exact applySubst_comp τ σ t

/-- Literal composition law. -/
theorem applySubstLit_comp (τ σ : FOSubst) (l : FOLit) :
    applySubstLit τ (applySubstLit σ l) = applySubstLit (compSubstFn τ σ) l := by
  cases l with
  | mk pos a =>
    simp [applySubstLit, applySubstAtom_comp]

/-- Clause composition law. -/
theorem applySubstClause_comp (τ σ : FOSubst) (C : FOClause) :
    applySubstClause τ (applySubstClause σ C) = applySubstClause (compSubstFn τ σ) C := by
  simp only [applySubstClause, List.map_map]
  apply List.map_congr_left
  intro l _
  exact applySubstLit_comp τ σ l

/-- Atom identity law. -/
@[simp] theorem applySubstAtom_id (a : FOAtom) : applySubstAtom idSubst a = a := by
  cases a with
  | mk p args =>
    simp only [applySubstAtom, FOAtom.mk.injEq, true_and]
    simpa [List.map_id'] using (List.map_congr_left (fun t _ => applySubst_id t))

/-- Literal identity law. -/
@[simp] theorem applySubstLit_id (l : FOLit) : applySubstLit idSubst l = l := by
  cases l; simp [applySubstLit]

/-- Clause identity law. -/
@[simp] theorem applySubstClause_id (C : FOClause) : applySubstClause idSubst C = C := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
    change applySubstLit idSubst l :: applySubstClause idSubst ls = l :: ls
    rw [applySubstLit_id, ih]

/-- Rename all variables in a clause via a variable-renaming map `r : Nat → Nat`. -/
def renameClause (r : Nat → Nat) (C : FOClause) : FOClause :=
  applySubstClause (fun v => .var (r v)) C

/-- Standardize-apart left renaming: maps variable `v` to even index `2 * v`. -/
def renameLeft (C : FOClause) : FOClause :=
  renameClause (fun v => 2 * v) C

/-- Standardize-apart right renaming: maps variable `v` to odd index `2 * v + 1`. -/
def renameRight (C : FOClause) : FOClause :=
  renameClause (fun v => 2 * v + 1) C

/-- Combine two substitutions `σ₁, σ₂` into one substitution matching `renameLeft` and `renameRight`. -/
def combineSubst (σ₁ σ₂ : FOSubst) : FOSubst :=
  fun v => if v % 2 = 0 then σ₁ (v / 2) else σ₂ (v / 2)

/-- `combineSubst σ₁ σ₂` applied after `renameLeft` equals `σ₁`. -/
theorem applySubst_combineSubst_left (σ₁ σ₂ : FOSubst) (C : FOClause) :
    applySubstClause (combineSubst σ₁ σ₂) (renameLeft C) = applySubstClause σ₁ C := by
  rw [renameLeft, renameClause, applySubstClause_comp]
  have hfn : compSubstFn (combineSubst σ₁ σ₂) (fun v => .var (2 * v)) = σ₁ := by
    funext v
    simp [compSubstFn, applySubst, combineSubst]
  rw [hfn]

/-- `combineSubst σ₁ σ₂` applied after `renameRight` equals `σ₂`. -/
theorem applySubst_combineSubst_right (σ₁ σ₂ : FOSubst) (C : FOClause) :
    applySubstClause (combineSubst σ₁ σ₂) (renameRight C) = applySubstClause σ₂ C := by
  rw [renameRight, renameClause, applySubstClause_comp]
  have hfn : compSubstFn (combineSubst σ₁ σ₂) (fun v => .var (2 * v + 1)) = σ₂ := by
    funext v
    have hmod : (2 * v + 1) % 2 = 1 := by omega
    have hdiv : (2 * v + 1) / 2 = v := by omega
    simp [compSubstFn, applySubst, combineSubst, hmod, hdiv]
  rw [hfn]

/-- Every variable occurring in `renameLeft C` is even. -/
theorem renameLeft_vars_even (C : FOClause) :
    ∀ v ∈ FOClause.vars (renameLeft C), v % 2 = 0 := by
  have hterm : ∀ t : FOTerm, ∀ v ∈ (applySubst (fun w => .var (2 * w)) t).vars, v % 2 = 0 := by
    intro t
    induction t using FOTerm.rec (motive_2 := fun args =>
        ∀ v ∈ FOTerm.vars.argsVars (applySubst.applySubstList (fun w => .var (2 * w)) args),
          v % 2 = 0) with
    | var w =>
      intro v hv
      have hvw : v = 2 * w := Finset.mem_singleton.mp hv
      omega
    | app f args ih => exact ih
    | nil => rename_i v hv; simp [applySubst.applySubstList, FOTerm.vars.argsVars] at hv
    | cons hd tl ihHd ihTl =>
      rename_i v hv
      simp only [applySubst.applySubstList, FOTerm.vars.argsVars, Finset.mem_union] at hv
      exact hv.elim (ihHd v) (ihTl v)
  intro v hv
  rw [FOClause.mem_vars_iff] at hv
  rcases hv with ⟨l, hl, hvl⟩
  simp only [renameLeft, renameClause, applySubstClause, List.mem_map] at hl
  rcases hl with ⟨l₀, _, rfl⟩
  simp only [applySubstLit, applySubstAtom, FOAtom.vars, FOTerm.mem_argsVars_iff,
    List.mem_map] at hvl
  rcases hvl with ⟨t, ⟨t₀, _, rfl⟩, hvt⟩
  exact hterm t₀ v hvt

/-- Every variable occurring in `renameRight C` is odd. -/
theorem renameRight_vars_odd (C : FOClause) :
    ∀ v ∈ FOClause.vars (renameRight C), v % 2 = 1 := by
  have hterm : ∀ t : FOTerm,
      ∀ v ∈ (applySubst (fun w => .var (2 * w + 1)) t).vars, v % 2 = 1 := by
    intro t
    induction t using FOTerm.rec (motive_2 := fun args =>
        ∀ v ∈ FOTerm.vars.argsVars (applySubst.applySubstList (fun w => .var (2 * w + 1)) args),
          v % 2 = 1) with
    | var w =>
      intro v hv
      have hvw : v = 2 * w + 1 := Finset.mem_singleton.mp hv
      omega
    | app f args ih => exact ih
    | nil => rename_i v hv; simp [applySubst.applySubstList, FOTerm.vars.argsVars] at hv
    | cons hd tl ihHd ihTl =>
      rename_i v hv
      simp only [applySubst.applySubstList, FOTerm.vars.argsVars, Finset.mem_union] at hv
      exact hv.elim (ihHd v) (ihTl v)
  intro v hv
  rw [FOClause.mem_vars_iff] at hv
  rcases hv with ⟨l, hl, hvl⟩
  simp only [renameRight, renameClause, applySubstClause, List.mem_map] at hl
  rcases hl with ⟨l₀, _, rfl⟩
  simp only [applySubstLit, applySubstAtom, FOAtom.vars, FOTerm.mem_argsVars_iff,
    List.mem_map] at hvl
  rcases hvl with ⟨t, ⟨t₀, _, rfl⟩, hvt⟩
  exact hterm t₀ v hvt

/-- `renameLeft C₁` and `renameRight C₂` are always variable-disjoint. -/
theorem renameLeft_renameRight_disjoint (C₁ C₂ : FOClause) :
    Disjoint (FOClause.vars (renameLeft C₁)) (FOClause.vars (renameRight C₂)) := by
  rw [Finset.disjoint_left]
  intro v h₁ h₂
  have he := renameLeft_vars_even C₁ v h₁
  have ho := renameRight_vars_odd C₂ v h₂
  omega

/-! ## Section 3: Computable Robinson Unification Algorithm (`foUnify`) & MGU Theorem -/

/-- A list of term unification equations `(s, t)`. -/
abbrev EqList := List (FOTerm × FOTerm)

/-- Finite set of all variables occurring in an equation list. -/
def eqsVars : EqList → Finset Nat
  | [] => ∅
  | (s, t) :: rest => s.vars ∪ t.vars ∪ eqsVars rest

/-- Total structural size of all terms in an equation list. -/
def eqsSize : EqList → Nat
  | [] => 0
  | (s, t) :: rest => s.size + t.size + eqsSize rest

/-- Apply a substitution map to every term in an equation list. -/
def applySubstEqs (σ : FOSubst) (eqs : EqList) : EqList :=
  eqs.map (fun p => (applySubst σ p.1, applySubst σ p.2))

/-- A general substitution `τ` unifies an equation list iff it equalizes every pair. -/
def UnifiesEqs (τ : FOSubst) (eqs : EqList) : Prop :=
  ∀ p ∈ eqs, applySubst τ p.1 = applySubst τ p.2

/-- Variables of a term after substituting `v ↦ t` are a subset of `(u.vars.erase v) ∪ t.vars`. -/
theorem vars_applySubst_single_subset (v : Nat) (t : FOTerm) :
    ∀ u : FOTerm, (applySubst (SubstMap.toFn [(v, t)]) u).vars ⊆ u.vars.erase v ∪ t.vars := by
  intro u
  induction u using FOTerm.rec (motive_2 := fun args =>
      FOTerm.vars.argsVars (applySubst.applySubstList (SubstMap.toFn [(v, t)]) args) ⊆
        (FOTerm.vars.argsVars args).erase v ∪ t.vars) with
  | var w =>
    intro x hx
    simp only [applySubst, SubstMap.toFn, substLookup] at hx
    by_cases hvw : w = v
    · subst hvw
      simp only [↓reduceIte] at hx
      exact Finset.mem_union_right _ hx
    · simp only [hvw, ↓reduceIte, FOTerm.vars, Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvw, Finset.mem_singleton_self x⟩)
  | app f args ih =>
    exact ih
  | nil =>
    intro x hx
    simp [applySubst.applySubstList, FOTerm.vars.argsVars] at hx
  | cons hd tl ihHd ihTl =>
    intro x hx
    simp only [applySubst.applySubstList, FOTerm.vars.argsVars, Finset.mem_union] at hx
    rcases hx with hhd | htl
    · have h := ihHd hhd
      simp only [Finset.mem_union, Finset.mem_erase] at h ⊢
      rcases h with ⟨hne, hmem⟩ | ht
      · exact Or.inl ⟨hne, Finset.mem_union_left _ hmem⟩
      · exact Or.inr ht
    · have h := ihTl htl
      simp only [Finset.mem_union, Finset.mem_erase] at h ⊢
      rcases h with ⟨hne, hmem⟩ | ht
      · exact Or.inl ⟨hne, Finset.mem_union_right _ hmem⟩
      · exact Or.inr ht

/-- Variables of `applySubstEqs [(v, t)] rest` are contained in `(eqsVars rest).erase v ∪ t.vars`. -/
theorem eqsVars_applySubst_single_subset (v : Nat) (t : FOTerm) (rest : EqList) :
    eqsVars (applySubstEqs (SubstMap.toFn [(v, t)]) rest) ⊆ (eqsVars rest).erase v ∪ t.vars := by
  induction rest with
  | nil =>
    simp [applySubstEqs, eqsVars]
  | cons p ps ih =>
    rcases p with ⟨s₁, s₂⟩
    intro x hx
    simp only [applySubstEqs, List.map_cons, eqsVars, Finset.mem_union] at hx
    rcases hx with (h₁ | h₂) | hps
    · have h := vars_applySubst_single_subset v t s₁ h₁
      simp only [eqsVars, Finset.mem_union, Finset.mem_erase] at h ⊢
      rcases h with ⟨hne, hmem⟩ | ht
      · exact Or.inl ⟨hne, Or.inl (Or.inl hmem)⟩
      · exact Or.inr ht
    · have h := vars_applySubst_single_subset v t s₂ h₂
      simp only [eqsVars, Finset.mem_union, Finset.mem_erase] at h ⊢
      rcases h with ⟨hne, hmem⟩ | ht
      · exact Or.inl ⟨hne, Or.inl (Or.inr hmem)⟩
      · exact Or.inr ht
    · have h := ih hps
      simp only [eqsVars, Finset.mem_union, Finset.mem_erase] at h ⊢
      rcases h with ⟨hne, hmem⟩ | ht
      · exact Or.inl ⟨hne, Or.inr hmem⟩
      · exact Or.inr ht

/-- Variable-elimination measure drop: when `v ∉ t.vars`, eliminating `(var v, t)` strictly
reduces `(eqsVars eqs).card`. -/
theorem eqsVars_card_lt_of_elim_left (v : Nat) (t : FOTerm) (rest : EqList) (hv : v ∉ t.vars) :
    (eqsVars (applySubstEqs (SubstMap.toFn [(v, t)]) rest)).card <
      (eqsVars ((.var v, t) :: rest)).card := by
  have hsub : eqsVars (applySubstEqs (SubstMap.toFn [(v, t)]) rest) ⊆
      (eqsVars ((.var v, t) :: rest)).erase v := by
    intro x hx
    have h := eqsVars_applySubst_single_subset v t rest hx
    simp only [Finset.mem_union, Finset.mem_erase] at h
    rcases h with ⟨hne, hmem⟩ | ht
    · exact Finset.mem_erase.mpr ⟨hne, by simp [eqsVars, hmem]⟩
    · have hne : x ≠ v := fun heq => hv (heq ▸ ht)
      exact Finset.mem_erase.mpr ⟨hne, by simp [eqsVars, ht]⟩
  have hvmem : v ∈ eqsVars ((.var v, t) :: rest) := by
    simp [eqsVars, FOTerm.vars]
  calc
    (eqsVars (applySubstEqs (SubstMap.toFn [(v, t)]) rest)).card
        ≤ ((eqsVars ((.var v, t) :: rest)).erase v).card := Finset.card_le_card hsub
    _ < (eqsVars ((.var v, t) :: rest)).card := Finset.card_erase_lt_of_mem hvmem

/-- Symmetric variable-elimination measure drop for `(t, var v)`. -/
theorem eqsVars_card_lt_of_elim_right (v : Nat) (t : FOTerm) (rest : EqList) (hv : v ∉ t.vars) :
    (eqsVars (applySubstEqs (SubstMap.toFn [(v, t)]) rest)).card <
      (eqsVars ((t, .var v) :: rest)).card := by
  have heq : eqsVars ((t, .var v) :: rest) = eqsVars ((.var v, t) :: rest) := by
    simp only [eqsVars]
    rw [Finset.union_comm t.vars (FOTerm.var v).vars]
  rw [heq]
  exact eqsVars_card_lt_of_elim_left v t rest hv

/-- `eqsVars` over `List.zip xs ys ++ rest` when `xs.length = ys.length`. -/
theorem eqsVars_zip_append {xs ys : List FOTerm} (hlen : xs.length = ys.length) (rest : EqList) :
    eqsVars (List.zip xs ys ++ rest) =
      FOTerm.vars.argsVars xs ∪ FOTerm.vars.argsVars ys ∪ eqsVars rest := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [FOTerm.vars.argsVars]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.cons_append, eqsVars, FOTerm.vars.argsVars, ih hlen]
      ext v
      simp only [Finset.mem_union]
      tauto

/-- `eqsSize` over `List.zip xs ys ++ rest` when `xs.length = ys.length`. -/
theorem eqsSize_zip_append {xs ys : List FOTerm} (hlen : xs.length = ys.length) (rest : EqList) :
    eqsSize (List.zip xs ys ++ rest) =
      FOTerm.size.argsSize xs + FOTerm.size.argsSize ys + eqsSize rest := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [FOTerm.size.argsSize]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.cons_append, eqsSize, FOTerm.size.argsSize, ih hlen]
      omega

/-- Computable Robinson / Martelli–Montanari unification algorithm on an equation list,
with occurs-check and well-founded termination on `((eqsVars eqs).card, eqsSize eqs)`. -/
def foUnifyEqs : (eqs : EqList) → Option SubstMap
  | [] => some []
  | (.var v, .var w) :: rest =>
    if _hv : v = w then
      foUnifyEqs rest
    else
      let σ₁ : SubstMap := [(v, .var w)]
      (foUnifyEqs (applySubstEqs σ₁.toFn rest)).map (fun σ₂ => compSubst σ₂ σ₁)
  | (.var v, .app f args) :: rest =>
    if _hoc : (FOTerm.app f args).occurs v then
      none
    else
      let σ₁ : SubstMap := [(v, .app f args)]
      (foUnifyEqs (applySubstEqs σ₁.toFn rest)).map (fun σ₂ => compSubst σ₂ σ₁)
  | (.app f args, .var v) :: rest =>
    if _hoc : (FOTerm.app f args).occurs v then
      none
    else
      let σ₁ : SubstMap := [(v, .app f args)]
      (foUnifyEqs (applySubstEqs σ₁.toFn rest)).map (fun σ₂ => compSubst σ₂ σ₁)
  | (.app f xs, .app g ys) :: rest =>
    if _hfg : f = g ∧ xs.length = ys.length then
      foUnifyEqs (List.zip xs ys ++ rest)
    else
      none
termination_by eqs => ((eqsVars eqs).card, eqsSize eqs)
decreasing_by
  · -- var v = var w
    have hsub : eqsVars rest ⊆ eqsVars ((.var v, .var w) :: rest) := by
      intro x hx; simp [eqsVars, hx]
    have hle : (eqsVars rest).card ≤ (eqsVars ((.var v, .var w) :: rest)).card :=
      Finset.card_le_card hsub
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]
      apply Prod.Lex.right
      simp [eqsSize, FOTerm.size]
  · -- var v ≠ var w
    have hvnot : v ∉ (FOTerm.var w).vars := by
      simp [FOTerm.vars, _hv]
    exact Prod.Lex.left _ _ (eqsVars_card_lt_of_elim_left v (.var w) rest hvnot)
  · -- var v, app f args (no occurs)
    have hvnot : v ∉ (FOTerm.app f args).vars := by
      intro hmem
      have htrue := (FOTerm.occurs_eq_true_iff v (.app f args)).mpr hmem
      exact _hoc htrue
    exact Prod.Lex.left _ _ (eqsVars_card_lt_of_elim_left v (.app f args) rest hvnot)
  · -- app f args, var v (no occurs)
    have hvnot : v ∉ (FOTerm.app f args).vars := by
      intro hmem
      have htrue := (FOTerm.occurs_eq_true_iff v (.app f args)).mpr hmem
      exact _hoc htrue
    exact Prod.Lex.left _ _ (eqsVars_card_lt_of_elim_right v (.app f args) rest hvnot)
  · -- app f xs, app g ys (decomposition)
    have hvars : eqsVars (List.zip xs ys ++ rest) = eqsVars ((.app f xs, .app g ys) :: rest) := by
      rw [eqsVars_zip_append _hfg.2 rest]
      simp [eqsVars, FOTerm.vars]
    rw [hvars]
    apply Prod.Lex.right
    rw [eqsSize_zip_append _hfg.2 rest]
    simp only [eqsSize, FOTerm.size]
    omega

/-- Helper: if `τ v = applySubst τ t`, then `τ` absorbs the single binding `[(v, t)]`. -/
theorem applySubst_absorb_single {τ : FOSubst} {v : Nat} {t : FOTerm}
    (h : τ v = applySubst τ t) (u : FOTerm) :
    applySubst τ (applySubst (SubstMap.toFn [(v, t)]) u) = applySubst τ u := by
  rw [applySubst_comp]
  apply applySubst_congr
  intro w _
  simp only [compSubstFn, SubstMap.toFn, substLookup]
  by_cases hvw : w = v
  · subst hvw; simp [h]
  · simp [hvw, applySubst]

/-- Helper: `τ` unifies `rest` iff `τ` unifies `applySubstEqs [(v, t)] rest` when `τ v = applySubst τ t`. -/
theorem unifiesEqs_applySubst_single_iff {τ : FOSubst} {v : Nat} {t : FOTerm}
    (h : τ v = applySubst τ t) (rest : EqList) :
    UnifiesEqs τ (applySubstEqs (SubstMap.toFn [(v, t)]) rest) ↔ UnifiesEqs τ rest := by
  constructor
  · intro hunif p hp
    have hp' := hunif (applySubst (SubstMap.toFn [(v, t)]) p.1,
                       applySubst (SubstMap.toFn [(v, t)]) p.2)
      (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simpa only [applySubst_absorb_single h] using hp'
  · intro hunif p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    simpa only [applySubst_absorb_single h] using hunif q hq

/-- Helper: `τ` unifies `List.zip xs ys` (equal lengths) iff `xs.map (applySubst τ) = ys.map (applySubst τ)`. -/
theorem unifiesEqs_zip_iff (τ : FOSubst) {xs ys : List FOTerm} (hlen : xs.length = ys.length) :
    UnifiesEqs τ (List.zip xs ys) ↔ xs.map (applySubst τ) = ys.map (applySubst τ) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [UnifiesEqs]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, UnifiesEqs, List.mem_cons, forall_eq_or_imp,
        List.map_cons, List.cons.injEq]
      exact ⟨fun ⟨hxy, hrest⟩ => ⟨hxy, (ih hlen).mp hrest⟩,
             fun ⟨hxy, hrest⟩ => ⟨hxy, (ih hlen).mpr hrest⟩⟩

/-- **Master Correctness Theorem for `foUnifyEqs`:**
1. **Soundness:** if `foUnifyEqs eqs = some σ`, then `σ.toFn` unifies `eqs`.
2. **Completeness & Strong MGU:** if any general substitution `τ` unifies `eqs`, then
   `foUnifyEqs eqs = some σ` for some `σ` satisfying `∀ u, applySubst τ (applySubst σ.toFn u) = applySubst τ u`. -/
theorem foUnifyEqs_spec (eqs : EqList) :
    (∀ σ, foUnifyEqs eqs = some σ → UnifiesEqs σ.toFn eqs) ∧
    (∀ τ : FOSubst, UnifiesEqs τ eqs →
      ∃ σ, foUnifyEqs eqs = some σ ∧
        ∀ u : FOTerm, applySubst τ (applySubst σ.toFn u) = applySubst τ u) := by
  -- Well-founded induction on the lexicographic measure of `eqs`.
  let meas : EqList → Nat × Nat := fun e => ((eqsVars e).card, eqsSize e)
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) meas) :=
    InvImage.wf meas (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  induction eqs using hwf.induction with
  | h eqs ih =>
    match eqs with
    | [] =>
      refine ⟨fun σ hσ => ?_, fun τ _ => ?_⟩
      · simp [UnifiesEqs]
      · refine ⟨[], by simp [foUnifyEqs], fun u => ?_⟩
        have hid : SubstMap.toFn [] = idSubst := rfl
        rw [hid, applySubst_id]
    | (.var v, .var w) :: rest =>
      by_cases hvw : v = w
      · subst hvw
        have hlt : Prod.Lex (· < ·) (· < ·) (meas rest) (meas ((.var v, .var v) :: rest)) := by
          have hsub : eqsVars rest ⊆ eqsVars ((.var v, .var v) :: rest) := by
            intro x hx; simp [eqsVars, hx]
          have hle := Finset.card_le_card hsub
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact Prod.Lex.left _ _ hlt
          · change Prod.Lex _ _ ((eqsVars rest).card, eqsSize rest) _
            rw [heq]
            exact Prod.Lex.right _ (by simp [eqsSize, FOTerm.size])
        have ⟨hsound, hcomp⟩ := ih rest hlt
        refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
        · simp only [foUnifyEqs, ↓reduceDIte] at hσ
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hrest
          · rfl
          · exact hsound σ hσ p hrest
        · have hrest : UnifiesEqs τ rest := fun p hp => hτ p (List.mem_cons_of_mem _ hp)
          rcases hcomp τ hrest with ⟨σ, hσ, hmgu⟩
          exact ⟨σ, by simp only [foUnifyEqs, ↓reduceDIte]; exact hσ, hmgu⟩
      · have hvnot : v ∉ (FOTerm.var w).vars := by simp [FOTerm.vars, hvw]
        let σ₁ : SubstMap := [(v, .var w)]
        let rest' := applySubstEqs σ₁.toFn rest
        have hlt : Prod.Lex (· < ·) (· < ·) (meas rest') (meas ((.var v, .var w) :: rest)) :=
          Prod.Lex.left _ _ (eqsVars_card_lt_of_elim_left v (.var w) rest hvnot)
        have ⟨hsound, hcomp⟩ := ih rest' hlt
        refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
        · simp only [foUnifyEqs, hvw, ↓reduceDIte] at hσ
          rcases Option.map_eq_some_iff.mp hσ with ⟨σ₂, hσ₂, rfl⟩
          have hrest' := hsound σ₂ hσ₂
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · rw [applySubst_compSubst, applySubst_compSubst]
            simp [applySubst, SubstMap.toFn, substLookup, Ne.symm hvw]
          · have hq := hrest' (applySubst σ₁.toFn p.1, applySubst σ₁.toFn p.2)
              (List.mem_map.mpr ⟨p, hp', rfl⟩)
            simpa only [applySubst_compSubst] using hq
        · have hvwτ : τ v = applySubst τ (.var w) :=
            hτ (.var v, .var w) List.mem_cons_self
          have hrest : UnifiesEqs τ rest := fun p hp => hτ p (List.mem_cons_of_mem _ hp)
          have hrest' : UnifiesEqs τ rest' :=
            (unifiesEqs_applySubst_single_iff hvwτ rest).mpr hrest
          rcases hcomp τ hrest' with ⟨σ₂, hσ₂, hmgu⟩
          refine ⟨compSubst σ₂ σ₁, ?_, fun u => ?_⟩
          · simp only [foUnifyEqs, hvw, ↓reduceDIte]
            exact Option.map_eq_some_iff.mpr ⟨σ₂, hσ₂, rfl⟩
          · rw [applySubst_compSubst, hmgu, applySubst_absorb_single hvwτ]
    | (.var v, .app f args) :: rest =>
      by_cases hoc : (FOTerm.app f args).occurs v = true
      · have hmem : v ∈ (FOTerm.app f args).vars :=
          (FOTerm.occurs_eq_true_iff v (.app f args)).mp hoc
        refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
        · simp only [foUnifyEqs, hoc] at hσ; cases hσ
        · exfalso
          exact no_unifier_of_occurs_app τ v f args hmem (hτ _ List.mem_cons_self)
      · have hvnot : v ∉ (FOTerm.app f args).vars := fun hmem =>
          hoc ((FOTerm.occurs_eq_true_iff v (.app f args)).mpr hmem)
        let σ₁ : SubstMap := [(v, .app f args)]
        let rest' := applySubstEqs σ₁.toFn rest
        have hlt : Prod.Lex (· < ·) (· < ·) (meas rest')
            (meas ((.var v, .app f args) :: rest)) :=
          Prod.Lex.left _ _ (eqsVars_card_lt_of_elim_left v (.app f args) rest hvnot)
        have ⟨hsound, hcomp⟩ := ih rest' hlt
        refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
        · simp only [foUnifyEqs, hoc] at hσ
          rcases Option.map_eq_some_iff.mp hσ with ⟨σ₂, hσ₂, rfl⟩
          have hrest' := hsound σ₂ hσ₂
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · rw [applySubst_compSubst, applySubst_compSubst]
            have hfix : applySubst σ₁.toFn (.app f args) = .app f args :=
              applySubst_single_of_not_mem hvnot
            rw [hfix]
            simp [applySubst, SubstMap.toFn, substLookup]
          · have hq := hrest' (applySubst σ₁.toFn p.1, applySubst σ₁.toFn p.2)
              (List.mem_map.mpr ⟨p, hp', rfl⟩)
            simpa only [applySubst_compSubst] using hq
        · have hvτ : τ v = applySubst τ (.app f args) :=
            hτ (.var v, .app f args) List.mem_cons_self
          have hrest : UnifiesEqs τ rest := fun p hp => hτ p (List.mem_cons_of_mem _ hp)
          have hrest' : UnifiesEqs τ rest' :=
            (unifiesEqs_applySubst_single_iff hvτ rest).mpr hrest
          rcases hcomp τ hrest' with ⟨σ₂, hσ₂, hmgu⟩
          refine ⟨compSubst σ₂ σ₁, ?_, fun u => ?_⟩
          · simp only [foUnifyEqs, hoc]
            exact Option.map_eq_some_iff.mpr ⟨σ₂, hσ₂, rfl⟩
          · rw [applySubst_compSubst, hmgu, applySubst_absorb_single hvτ]
    | (.app f args, .var v) :: rest =>
      by_cases hoc : (FOTerm.app f args).occurs v = true
      · have hmem : v ∈ (FOTerm.app f args).vars :=
          (FOTerm.occurs_eq_true_iff v (.app f args)).mp hoc
        refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
        · simp only [foUnifyEqs, hoc] at hσ; cases hσ
        · exfalso
          exact no_unifier_of_occurs_app τ v f args hmem (hτ _ List.mem_cons_self).symm
      · have hvnot : v ∉ (FOTerm.app f args).vars := fun hmem =>
          hoc ((FOTerm.occurs_eq_true_iff v (.app f args)).mpr hmem)
        let σ₁ : SubstMap := [(v, .app f args)]
        let rest' := applySubstEqs σ₁.toFn rest
        have hlt : Prod.Lex (· < ·) (· < ·) (meas rest')
            (meas ((.app f args, .var v) :: rest)) :=
          Prod.Lex.left _ _ (eqsVars_card_lt_of_elim_right v (.app f args) rest hvnot)
        have ⟨hsound, hcomp⟩ := ih rest' hlt
        refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
        · simp only [foUnifyEqs, hoc] at hσ
          rcases Option.map_eq_some_iff.mp hσ with ⟨σ₂, hσ₂, rfl⟩
          have hrest' := hsound σ₂ hσ₂
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · rw [applySubst_compSubst, applySubst_compSubst]
            have hfix : applySubst σ₁.toFn (.app f args) = .app f args :=
              applySubst_single_of_not_mem hvnot
            rw [hfix]
            simp [applySubst, SubstMap.toFn, substLookup]
          · have hq := hrest' (applySubst σ₁.toFn p.1, applySubst σ₁.toFn p.2)
              (List.mem_map.mpr ⟨p, hp', rfl⟩)
            simpa only [applySubst_compSubst] using hq
        · have hvτ : τ v = applySubst τ (.app f args) :=
            (hτ (.app f args, .var v) List.mem_cons_self).symm
          have hrest : UnifiesEqs τ rest := fun p hp => hτ p (List.mem_cons_of_mem _ hp)
          have hrest' : UnifiesEqs τ rest' :=
            (unifiesEqs_applySubst_single_iff hvτ rest).mpr hrest
          rcases hcomp τ hrest' with ⟨σ₂, hσ₂, hmgu⟩
          refine ⟨compSubst σ₂ σ₁, ?_, fun u => ?_⟩
          · simp only [foUnifyEqs, hoc]
            exact Option.map_eq_some_iff.mpr ⟨σ₂, hσ₂, rfl⟩
          · rw [applySubst_compSubst, hmgu, applySubst_absorb_single hvτ]
    | (.app f xs, .app g ys) :: rest =>
      by_cases hfg : f = g ∧ xs.length = ys.length
      · have hvars : eqsVars (List.zip xs ys ++ rest) =
            eqsVars ((.app f xs, .app g ys) :: rest) := by
          rw [eqsVars_zip_append hfg.2 rest]; simp [eqsVars, FOTerm.vars]
        have hlt : Prod.Lex (· < ·) (· < ·) (meas (List.zip xs ys ++ rest))
            (meas ((.app f xs, .app g ys) :: rest)) := by
          change Prod.Lex _ _ ((eqsVars (List.zip xs ys ++ rest)).card, _) _
          rw [hvars]
          apply Prod.Lex.right
          rw [eqsSize_zip_append hfg.2 rest]
          simp only [eqsSize, FOTerm.size]
          omega
        have ⟨hsound, hcomp⟩ := ih (List.zip xs ys ++ rest) hlt
        refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
        · simp only [foUnifyEqs, hfg, and_self, ↓reduceDIte] at hσ
          have hall := hsound σ hσ
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · have hzip : UnifiesEqs σ.toFn (List.zip xs ys) :=
              fun q hq => hall q (List.mem_append_left rest hq)
            have hmap := (unifiesEqs_zip_iff σ.toFn hfg.2).mp hzip
            simp only [applySubst, applySubstList_eq_map, hfg.1, hmap]
          · exact hall p (List.mem_append_right _ hp')
        · have hhead : applySubst τ (.app f xs) = applySubst τ (.app g ys) :=
            hτ _ List.mem_cons_self
          simp only [applySubst, applySubstList_eq_map, FOTerm.app.injEq] at hhead
          have hzip : UnifiesEqs τ (List.zip xs ys) :=
            (unifiesEqs_zip_iff τ hfg.2).mpr hhead.2
          have hall : UnifiesEqs τ (List.zip xs ys ++ rest) := by
            intro q hq
            rcases List.mem_append.mp hq with hq₁ | hq₂
            · exact hzip q hq₁
            · exact hτ q (List.mem_cons_of_mem _ hq₂)
          rcases hcomp τ hall with ⟨σ, hσ, hmgu⟩
          exact ⟨σ, by simp only [foUnifyEqs, hfg, and_self, ↓reduceDIte]; exact hσ, hmgu⟩
      · refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
        · simp only [foUnifyEqs, hfg, ↓reduceDIte] at hσ; cases hσ
        · exfalso
          have hhead : applySubst τ (.app f xs) = applySubst τ (.app g ys) :=
            hτ _ List.mem_cons_self
          simp only [applySubst, applySubstList_eq_map, FOTerm.app.injEq] at hhead
          have hlen : xs.length = ys.length := by
            have := congrArg List.length hhead.2
            simpa using this
          exact hfg ⟨hhead.1, hlen⟩

/-- Computable Robinson unification of two first-order terms. -/
def foUnify (s t : FOTerm) : Option SubstMap :=
  foUnifyEqs [(s, t)]

/-- Predicate asserting that `σ` is an idempotent substitution (`σ ∘ σ = σ`). -/
def IsIdempotent (σ : FOSubst) : Prop :=
  ∀ u : FOTerm, applySubst σ (applySubst σ u) = applySubst σ u

/-- Predicate asserting that `σ` is a Most General Unifier (MGU) of `s` and `t`. -/
def IsMGU (σ : FOSubst) (s t : FOTerm) : Prop :=
  applySubst σ s = applySubst σ t ∧
  ∀ τ : FOSubst, applySubst τ s = applySubst τ t →
    ∃ δ : FOSubst, ∀ u : FOTerm, applySubst τ u = applySubst δ (applySubst σ u)

/-- **Robinson's Unification Theorem (`robinson65_unification_mgu`):**
`foUnify s t` succeeds iff `s` and `t` are unifiable, and whenever `foUnify s t = some σ`,
`σ.toFn` is an idempotent strong Most General Unifier (`τ ∘ σ = τ` for every unifier `τ`). -/
theorem robinson65_unification_mgu (s t : FOTerm) :
    ((∃ σ, foUnify s t = some σ) ↔ (∃ τ : FOSubst, applySubst τ s = applySubst τ t)) ∧
    (∀ σ, foUnify s t = some σ →
      IsMGU σ.toFn s t ∧
      IsIdempotent σ.toFn ∧
      ∀ τ : FOSubst, applySubst τ s = applySubst τ t →
        ∀ u : FOTerm, applySubst τ (applySubst σ.toFn u) = applySubst τ u) := by
  have ⟨hsound, hcomp⟩ := foUnifyEqs_spec [(s, t)]
  constructor
  · constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ.toFn, hsound σ hσ (s, t) List.mem_cons_self⟩
    · rintro ⟨τ, hτ⟩
      have hunif : UnifiesEqs τ [(s, t)] := by
        intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact hτ
      rcases hcomp τ hunif with ⟨σ, hσ, _⟩
      exact ⟨σ, hσ⟩
  · intro σ hσ
    have hσunif : applySubst σ.toFn s = applySubst σ.toFn t :=
      hsound σ hσ (s, t) List.mem_cons_self
    have hstrong : ∀ τ : FOSubst, applySubst τ s = applySubst τ t →
        ∀ u : FOTerm, applySubst τ (applySubst σ.toFn u) = applySubst τ u := by
      intro τ hτ
      have hunif : UnifiesEqs τ [(s, t)] := by
        intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact hτ
      rcases hcomp τ hunif with ⟨σ', hσ', hmgu⟩
      have heq : σ' = σ := Option.some.inj (hσ'.symm.trans hσ)
      subst heq
      exact hmgu
    refine ⟨⟨hσunif, fun τ hτ => ⟨τ, fun u => (hstrong τ hτ u).symm⟩⟩,
            hstrong σ.toFn hσunif,
            hstrong⟩

/-- Computable unification of two first-order atoms. -/
def foUnifyAtom (a₁ a₂ : FOAtom) : Option SubstMap :=
  if a₁.pred = a₂.pred ∧ a₁.args.length = a₂.args.length then
    foUnifyEqs (List.zip a₁.args a₂.args)
  else
    none

/-- **Atom Unification Specification (`foUnifyAtom_spec`):**
Soundness, completeness, idempotence, and strong MGU for `foUnifyAtom`. -/
theorem foUnifyAtom_spec (a₁ a₂ : FOAtom) :
    ((∃ σ, foUnifyAtom a₁ a₂ = some σ) ↔
      (∃ τ : FOSubst, applySubstAtom τ a₁ = applySubstAtom τ a₂)) ∧
    (∀ σ, foUnifyAtom a₁ a₂ = some σ →
      applySubstAtom σ.toFn a₁ = applySubstAtom σ.toFn a₂ ∧
      IsIdempotent σ.toFn ∧
      ∀ τ : FOSubst, applySubstAtom τ a₁ = applySubstAtom τ a₂ →
        ∀ u : FOTerm, applySubst τ (applySubst σ.toFn u) = applySubst τ u) := by
  by_cases hpa : a₁.pred = a₂.pred ∧ a₁.args.length = a₂.args.length
  · have ⟨hsound, hcomp⟩ := foUnifyEqs_spec (List.zip a₁.args a₂.args)
    have hfun : foUnifyAtom a₁ a₂ = foUnifyEqs (List.zip a₁.args a₂.args) := by
      simp [foUnifyAtom, hpa]
    rw [hfun]
    have hiff : ∀ τ : FOSubst, UnifiesEqs τ (List.zip a₁.args a₂.args) ↔
        applySubstAtom τ a₁ = applySubstAtom τ a₂ := by
      intro τ
      rw [unifiesEqs_zip_iff τ hpa.2]
      cases a₁; cases a₂
      simp only [applySubstAtom, FOAtom.mk.injEq]
      exact ⟨fun h => ⟨hpa.1, h⟩, fun h => h.2⟩
    constructor
    · constructor
      · rintro ⟨σ, hσ⟩
        exact ⟨σ.toFn, (hiff σ.toFn).mp (hsound σ hσ)⟩
      · rintro ⟨τ, hτ⟩
        rcases hcomp τ ((hiff τ).mpr hτ) with ⟨σ, hσ, _⟩
        exact ⟨σ, hσ⟩
    · intro σ hσ
      have hσa : applySubstAtom σ.toFn a₁ = applySubstAtom σ.toFn a₂ :=
        (hiff σ.toFn).mp (hsound σ hσ)
      have hstrong : ∀ τ : FOSubst, applySubstAtom τ a₁ = applySubstAtom τ a₂ →
          ∀ u, applySubst τ (applySubst σ.toFn u) = applySubst τ u := by
        intro τ hτ
        rcases hcomp τ ((hiff τ).mpr hτ) with ⟨σ', hσ', hmgu⟩
        have heq : σ' = σ := Option.some.inj (hσ'.symm.trans hσ)
        subst heq
        exact hmgu
      exact ⟨hσa, hstrong σ.toFn hσa, hstrong⟩
  · have hnone : foUnifyAtom a₁ a₂ = none := by simp [foUnifyAtom, hpa]
    rw [hnone]
    have hno : ¬ ∃ τ : FOSubst, applySubstAtom τ a₁ = applySubstAtom τ a₂ := by
      rintro ⟨τ, hτ⟩
      cases a₁ with | mk p₁ xs =>
      cases a₂ with | mk p₂ ys =>
      simp only [applySubstAtom, FOAtom.mk.injEq] at hτ
      have hlen : xs.length = ys.length := by
        have := congrArg List.length hτ.2
        simpa using this
      exact hpa ⟨hτ.1, hlen⟩
    exact ⟨⟨(fun ⟨_, h⟩ => by cases h), (fun h => False.elim (hno h))⟩,
           (fun _ h => by cases h)⟩

/-- Fuel-bounded structurally recursive mirror of `foUnifyEqs`, enabling kernel-reducible
`rfl` / `decide` evaluation on concrete unification instances (`none` denotes out-of-fuel;
`some res` certifies the exact output `res : Option SubstMap` of `foUnifyEqs`). -/
def foUnifyEqsFuel : Nat → EqList → Option (Option SubstMap)
  | 0, _ => none
  | _ + 1, [] => some (some [])
  | n + 1, (.var v, .var w) :: rest =>
    if v = w then
      foUnifyEqsFuel n rest
    else
      let σ₁ : SubstMap := [(v, .var w)]
      (foUnifyEqsFuel n (applySubstEqs σ₁.toFn rest)).map
        (fun opt => opt.map (fun σ₂ => compSubst σ₂ σ₁))
  | n + 1, (.var v, .app f args) :: rest =>
    if (FOTerm.app f args).occurs v then
      some none
    else
      let σ₁ : SubstMap := [(v, .app f args)]
      (foUnifyEqsFuel n (applySubstEqs σ₁.toFn rest)).map
        (fun opt => opt.map (fun σ₂ => compSubst σ₂ σ₁))
  | n + 1, (.app f args, .var v) :: rest =>
    if (FOTerm.app f args).occurs v then
      some none
    else
      let σ₁ : SubstMap := [(v, .app f args)]
      (foUnifyEqsFuel n (applySubstEqs σ₁.toFn rest)).map
        (fun opt => opt.map (fun σ₂ => compSubst σ₂ σ₁))
  | n + 1, (.app f xs, .app g ys) :: rest =>
    if f = g ∧ xs.length = ys.length then
      foUnifyEqsFuel n (List.zip xs ys ++ rest)
    else
      some none

/-- Whenever `foUnifyEqsFuel n eqs = some res`, the fuel-free `foUnifyEqs eqs` equals `res`. -/
theorem foUnifyEqsFuel_eq :
    ∀ (n : Nat) (eqs : EqList) (res : Option SubstMap),
      foUnifyEqsFuel n eqs = some res → foUnifyEqs eqs = res
  | 0, _, _, h => by cases h
  | _ + 1, [], res, h => by
    simp only [foUnifyEqsFuel, Option.some.injEq] at h
    rw [← h, foUnifyEqs]
  | n + 1, (.var v, .var w) :: rest, res, h => by
    by_cases hvw : v = w
    · simp only [foUnifyEqsFuel, hvw, ↓reduceIte] at h
      simp only [foUnifyEqs, hvw, ↓reduceDIte]
      exact foUnifyEqsFuel_eq n rest res h
    · simp only [foUnifyEqsFuel, hvw, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨opt, hopt, rfl⟩
      simp only [foUnifyEqs, hvw, ↓reduceDIte]
      rw [foUnifyEqsFuel_eq n _ opt hopt]
  | n + 1, (.var v, .app f args) :: rest, res, h => by
    by_cases hoc : (FOTerm.app f args).occurs v = true
    · simp only [foUnifyEqsFuel, hoc, ↓reduceIte, Option.some.injEq] at h
      simp only [foUnifyEqs, hoc, ↓reduceDIte, h]
    · simp only [foUnifyEqsFuel, hoc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨opt, hopt, rfl⟩
      simp only [foUnifyEqs, hoc, Bool.false_eq_true, ↓reduceDIte]
      rw [foUnifyEqsFuel_eq n _ opt hopt]
  | n + 1, (.app f args, .var v) :: rest, res, h => by
    by_cases hoc : (FOTerm.app f args).occurs v = true
    · simp only [foUnifyEqsFuel, hoc, ↓reduceIte, Option.some.injEq] at h
      simp only [foUnifyEqs, hoc, ↓reduceDIte, h]
    · simp only [foUnifyEqsFuel, hoc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨opt, hopt, rfl⟩
      simp only [foUnifyEqs, hoc, Bool.false_eq_true, ↓reduceDIte]
      rw [foUnifyEqsFuel_eq n _ opt hopt]
  | n + 1, (.app f xs, .app g ys) :: rest, res, h => by
    by_cases hfg : f = g ∧ xs.length = ys.length
    · simp only [foUnifyEqsFuel, hfg, and_self, ↓reduceIte] at h
      simp only [foUnifyEqs, hfg, and_self, ↓reduceDIte]
      exact foUnifyEqsFuel_eq n (List.zip xs ys ++ rest) res h
    · simp only [foUnifyEqsFuel, hfg, ↓reduceIte, Option.some.injEq] at h
      simp only [foUnifyEqs, hfg, ↓reduceDIte, h]

/-- Fuel-bounded kernel-reducible mirror of `foUnify`. -/
def foUnifyFuel (n : Nat) (s t : FOTerm) : Option (Option SubstMap) :=
  foUnifyEqsFuel n [(s, t)]

/-- Exact agreement of `foUnifyFuel` with `foUnify` whenever fuel suffices. -/
theorem foUnifyFuel_eq {n : Nat} {s t : FOTerm} {res : Option SubstMap}
    (h : foUnifyFuel n s t = some res) : foUnify s t = res :=
  foUnifyEqsFuel_eq n [(s, t)] res h

/-- Fuel-bounded kernel-reducible mirror of `foUnifyAtom`. -/
def foUnifyAtomFuel (n : Nat) (a₁ a₂ : FOAtom) : Option (Option SubstMap) :=
  if a₁.pred = a₂.pred ∧ a₁.args.length = a₂.args.length then
    foUnifyEqsFuel n (List.zip a₁.args a₂.args)
  else
    some none

/-- Exact agreement of `foUnifyAtomFuel` with `foUnifyAtom` whenever fuel suffices. -/
theorem foUnifyAtomFuel_eq {n : Nat} {a₁ a₂ : FOAtom} {res : Option SubstMap}
    (h : foUnifyAtomFuel n a₁ a₂ = some res) : foUnifyAtom a₁ a₂ = res := by
  by_cases hpa : a₁.pred = a₂.pred ∧ a₁.args.length = a₂.args.length
  · simp only [foUnifyAtomFuel, hpa, and_self, ↓reduceIte] at h
    simp only [foUnifyAtom, hpa, and_self, ↓reduceIte]
    exact foUnifyEqsFuel_eq n _ res h
  · simp only [foUnifyAtomFuel, hpa, ↓reduceIte, Option.some.injEq] at h
    simp only [foUnifyAtom, hpa, ↓reduceIte, h]

/-- Adjacent equation pairs generated from a non-empty list of terms for simultaneous unification. -/
def adjacentPairs : List FOTerm → EqList
  | [] => []
  | [_] => []
  | t₁ :: t₂ :: rest => (t₁, t₂) :: adjacentPairs (t₂ :: rest)

/-- `τ` unifies `adjacentPairs ts` iff `τ` makes all terms in `ts` pairwise equal. -/
theorem unifiesEqs_adjacentPairs_iff (τ : FOSubst) :
    ∀ ts : List FOTerm,
      UnifiesEqs τ (adjacentPairs ts) ↔
        ∀ s ∈ ts, ∀ t ∈ ts, applySubst τ s = applySubst τ t := by
  intro ts
  induction ts with
  | nil => simp [adjacentPairs, UnifiesEqs]
  | cons t₁ rest ih =>
    cases rest with
    | nil => simp [adjacentPairs, UnifiesEqs]
    | cons t₂ tl =>
      constructor
      · intro h s hs t ht
        have h12 : applySubst τ t₁ = applySubst τ t₂ := h (t₁, t₂) List.mem_cons_self
        have htl : ∀ a ∈ t₂ :: tl, ∀ b ∈ t₂ :: tl, applySubst τ a = applySubst τ b :=
          ih.mp (fun p hp => h p (List.mem_cons_of_mem _ hp))
        rcases List.mem_cons.mp hs with rfl | hs' <;>
        rcases List.mem_cons.mp ht with rfl | ht'
        · rfl
        · exact h12.trans (htl t₂ List.mem_cons_self t ht')
        · exact (h12.trans (htl t₂ List.mem_cons_self s hs')).symm
        · exact htl s hs' t ht'
      · intro h p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact h t₁ List.mem_cons_self t₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact ih.mpr (fun a ha b hb =>
            h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) p hp'

/-- Computable simultaneous multi-term unification (`foUnifySet`): computes an idempotent MGU
collapsing every term in `ts` to a single common term. -/
def foUnifySet (ts : List FOTerm) : Option SubstMap :=
  foUnifyEqs (adjacentPairs ts)

/-- **Simultaneous Multi-Term Unification Theorem (`robinson65_unifySet_mgu`):**
`foUnifySet ts` succeeds iff there exists a substitution collapsing all terms in `ts` to a single
term, and any output `σ` is an idempotent strong MGU of the entire set `ts`. -/
theorem robinson65_unifySet_mgu (ts : List FOTerm) :
    ((∃ σ, foUnifySet ts = some σ) ↔
      (∃ τ : FOSubst, ∀ s ∈ ts, ∀ t ∈ ts, applySubst τ s = applySubst τ t)) ∧
    (∀ σ, foUnifySet ts = some σ →
      (∀ s ∈ ts, ∀ t ∈ ts, applySubst σ.toFn s = applySubst σ.toFn t) ∧
      IsIdempotent σ.toFn ∧
      ∀ τ : FOSubst, (∀ s ∈ ts, ∀ t ∈ ts, applySubst τ s = applySubst τ t) →
        ∀ u : FOTerm, applySubst τ (applySubst σ.toFn u) = applySubst τ u) := by
  have ⟨hsound, hcomp⟩ := foUnifyEqs_spec (adjacentPairs ts)
  constructor
  · constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ.toFn, (unifiesEqs_adjacentPairs_iff σ.toFn ts).mp (hsound σ hσ)⟩
    · rintro ⟨τ, hτ⟩
      rcases hcomp τ ((unifiesEqs_adjacentPairs_iff τ ts).mpr hτ) with ⟨σ, hσ, _⟩
      exact ⟨σ, hσ⟩
  · intro σ hσ
    have hσall := (unifiesEqs_adjacentPairs_iff σ.toFn ts).mp (hsound σ hσ)
    have hstrong : ∀ τ : FOSubst,
        (∀ s ∈ ts, ∀ t ∈ ts, applySubst τ s = applySubst τ t) →
        ∀ u, applySubst τ (applySubst σ.toFn u) = applySubst τ u := by
      intro τ hτ
      rcases hcomp τ ((unifiesEqs_adjacentPairs_iff τ ts).mpr hτ) with ⟨σ', hσ', hmgu⟩
      have heq : σ' = σ := Option.some.inj (hσ'.symm.trans hσ)
      subst heq
      exact hmgu
    exact ⟨hσall, hstrong σ.toFn hσall, hstrong⟩

/-- Computable simultaneous multi-atom unification (`foUnifyAtomList`): unifies a list of atoms
by encoding each atom `⟨p, args⟩` as term `.app p args` and invoking `foUnifySet`. -/
def foUnifyAtomList (as : List FOAtom) : Option SubstMap :=
  foUnifySet (as.map fun a => .app a.pred a.args)

/-- Simultaneous multi-atom unification specification (`foUnifyAtomList_spec`). -/
theorem foUnifyAtomList_spec (as : List FOAtom) :
    ((∃ σ, foUnifyAtomList as = some σ) ↔
      (∃ τ : FOSubst, ∀ a₁ ∈ as, ∀ a₂ ∈ as, applySubstAtom τ a₁ = applySubstAtom τ a₂)) ∧
    (∀ σ, foUnifyAtomList as = some σ →
      (∀ a₁ ∈ as, ∀ a₂ ∈ as, applySubstAtom σ.toFn a₁ = applySubstAtom σ.toFn a₂) ∧
      IsIdempotent σ.toFn ∧
      ∀ τ : FOSubst,
        (∀ a₁ ∈ as, ∀ a₂ ∈ as, applySubstAtom τ a₁ = applySubstAtom τ a₂) →
        ∀ u : FOTerm, applySubst τ (applySubst σ.toFn u) = applySubst τ u) := by
  have hiff : ∀ τ : FOSubst,
      (∀ s ∈ as.map (fun a => FOTerm.app a.pred a.args),
        ∀ t ∈ as.map (fun a => FOTerm.app a.pred a.args),
          applySubst τ s = applySubst τ t) ↔
      (∀ a₁ ∈ as, ∀ a₂ ∈ as, applySubstAtom τ a₁ = applySubstAtom τ a₂) := by
    intro τ
    constructor
    · intro h a₁ ha₁ a₂ ha₂
      have heq := h (.app a₁.pred a₁.args) (List.mem_map.mpr ⟨a₁, ha₁, rfl⟩)
                    (.app a₂.pred a₂.args) (List.mem_map.mpr ⟨a₂, ha₂, rfl⟩)
      cases a₁; cases a₂
      simpa [applySubst, applySubstList_eq_map, applySubstAtom] using heq
    · intro h s hs t ht
      rcases List.mem_map.mp hs with ⟨a₁, ha₁, rfl⟩
      rcases List.mem_map.mp ht with ⟨a₂, ha₂, rfl⟩
      have heq := h a₁ ha₁ a₂ ha₂
      cases a₁; cases a₂
      simpa [applySubst, applySubstList_eq_map, applySubstAtom] using heq
  have ⟨hex, hall⟩ := robinson65_unifySet_mgu (as.map fun a => .app a.pred a.args)
  refine ⟨hex.trans ⟨fun ⟨τ, h⟩ => ⟨τ, (hiff τ).mp h⟩, fun ⟨τ, h⟩ => ⟨τ, (hiff τ).mpr h⟩⟩,
          fun σ hσ => ?_⟩
  have ⟨h1, h2, h3⟩ := hall σ hσ
  exact ⟨(hiff σ.toFn).mp h1, h2, fun τ hτ => h3 τ ((hiff τ).mpr hτ)⟩

/-! ## Section 4: Binary Factoring, Binary Resolution, & Simultaneous Subset Resolution -/

/-- One-step binary factoring: unify two same-polarity literals at distinct indices `i < j` of `C`
via MGU `σ`, delete the second index `j`, and apply `σ`. -/
def FOFactor (C C' : FOClause) : Prop :=
  ∃ (i j : Nat) (hi : i < C.length) (hj : j < C.length) (_ : i < j) (σ : SubstMap),
    C[i].pos = C[j].pos ∧
    foUnifyAtom C[i].atom C[j].atom = some σ ∧
    C' = applySubstClause σ.toFn (C.eraseIdx j)

/-- Zero-or-more binary factoring steps from `C` to `F`. -/
inductive FOFactorStar : FOClause → FOClause → Prop where
  | refl (C : FOClause) : FOFactorStar C C
  | step {C₁ C₂ C₃ : FOClause} (h₁ : FOFactor C₁ C₂) (h₂ : FOFactorStar C₂ C₃) :
      FOFactorStar C₁ C₃

/-- One-step standardized-apart first-order binary resolution of `C₁` and `C₂` yielding `R`. -/
def FOBinaryResolvent (C₁ C₂ R : FOClause) : Prop :=
  let C₁' := renameLeft C₁
  let C₂' := renameRight C₂
  ∃ (i j : Nat) (hi : i < C₁'.length) (hj : j < C₂'.length) (σ : SubstMap),
    C₁'[i].pos = !C₂'[j].pos ∧
    foUnifyAtom C₁'[i].atom C₂'[j].atom = some σ ∧
    R = applySubstClause σ.toFn (C₁'.eraseIdx i ++ C₂'.eraseIdx j)

/-- A first-order resolvent (with factoring) of `C₁` and `C₂`: factor `C₁` to `F₁`, factor `C₂`
to `F₂`, and apply one standardized-apart binary resolution step to obtain `R`. -/
def FOResolventWithFactoring (C₁ C₂ R : FOClause) : Prop :=
  ∃ F₁ F₂ : FOClause, FOFactorStar C₁ F₁ ∧ FOFactorStar C₂ F₂ ∧ FOBinaryResolvent F₁ F₂ R

/-- Robinson's 1965 simultaneous multi-literal subset resolution rule: standardize `C₁, C₂` apart,
choose non-empty subsets `L₁ ⊆ C₁'` (all polarity `b`) and `L₂ ⊆ C₂'` (all polarity `!b`),
simultaneously unify all atoms in `L₁ ++ L₂` via `foUnifyAtomList`, and apply the resulting MGU
to the remaining literals `(C₁' \ L₁) ++ (C₂' \ L₂)`. -/
def FORobinsonSubsetResolvent (C₁ C₂ R : FOClause) : Prop :=
  let C₁' := renameLeft C₁
  let C₂' := renameRight C₂
  ∃ (b : Bool) (L₁ L₂ : FOClause) (σ : SubstMap),
    L₁ ≠ [] ∧ L₂ ≠ [] ∧
    (∀ l ∈ L₁, l ∈ C₁' ∧ l.pos = b) ∧
    (∀ l ∈ L₂, l ∈ C₂' ∧ l.pos = !b) ∧
    foUnifyAtomList ((L₁ ++ L₂).map FOLit.atom) = some σ ∧
    R = applySubstClause σ.toFn
          (C₁'.filter (fun l => decide (l ∉ L₁)) ++ C₂'.filter (fun l => decide (l ∉ L₂)))

/-! ## Section 5: Flagship Lemma 1 — Robinson's Lifting Lemma (1965) -/

/-- Helper: membership in `xs.eraseIdx j` when `j < xs.length`. -/
theorem mem_eraseIdx_iff {α : Type} (xs : List α) (j : Nat) (hj : j < xs.length) (x : α) :
    x ∈ xs.eraseIdx j ↔ ∃ (k : Nat) (hk : k < xs.length), k ≠ j ∧ xs[k] = x := by
  induction xs generalizing j with
  | nil => cases hj
  | cons hd tl ih =>
    cases j with
    | zero =>
      simp only [List.eraseIdx_zero, List.tail_cons]
      constructor
      · intro hx
        rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
        exact ⟨k + 1, Nat.succ_lt_succ hk, Nat.succ_ne_zero k, rfl⟩
      · rintro ⟨k, hk, hne, rfl⟩
        cases k with
        | zero => exact absurd rfl hne
        | succ k' => exact List.getElem_mem (Nat.lt_of_succ_lt_succ hk)
    | succ j' =>
      have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
      simp only [List.eraseIdx_cons_succ, List.mem_cons]
      constructor
      · rintro (rfl | htl)
        · exact ⟨0, Nat.zero_lt_succ _, (Nat.succ_ne_zero j').symm, rfl⟩
        · rcases (ih j' hj').mp htl with ⟨k, hk, hne, rfl⟩
          exact ⟨k + 1, Nat.succ_lt_succ hk, fun h => hne (Nat.succ.inj h), rfl⟩
      · rintro ⟨k, hk, hne, rfl⟩
        cases k with
        | zero => exact Or.inl rfl
        | succ k' =>
          exact Or.inr ((ih j' hj').mpr
            ⟨k', Nat.lt_of_succ_lt_succ hk, fun h => hne (congrArg Nat.succ h), rfl⟩)

/-- Helper: if two distinct indices `i < j` of `C` map to the same literal under `τ`, then
`applySubstClause τ (C.eraseIdx j)` has the exact same literal set as `applySubstClause τ C`. -/
theorem listEquiv_applySubst_eraseIdx {τ : FOSubst} {C : FOClause}
    {i j : Nat} (hi : i < C.length) (hj : j < C.length) (hlt : i < j)
    (heq : applySubstLit τ C[i] = applySubstLit τ C[j]) :
    ListEquiv (applySubstClause τ (C.eraseIdx j)) (applySubstClause τ C) := by
  intro g
  simp only [applySubstClause, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rcases (mem_eraseIdx_iff C j hj l).mp hl with ⟨k, hk, _, rfl⟩
    exact ⟨C[k], List.getElem_mem hk, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    rcases List.getElem_of_mem hl with ⟨k, hk, rfl⟩
    by_cases hkj : k = j
    · subst hkj
      exact ⟨C[i], (mem_eraseIdx_iff C k hk C[i]).mpr ⟨i, hi, Nat.ne_of_lt hlt, rfl⟩, heq⟩
    · exact ⟨C[k], (mem_eraseIdx_iff C j hj C[k]).mpr ⟨k, hk, hkj, rfl⟩, rfl⟩

/-- **Factoring Collapse Lemma (`factor_collapse_literal`):**
Given a clause `C`, substitution `τ`, and literal `g`, repeated binary factoring produces a
factor `F` (`FOFactorStar C F`) such that:
1. `ListEquiv (applySubstClause τ F) (applySubstClause τ C)`, and
2. at most one index of `F` maps to `g` under `τ`. -/
theorem factor_collapse_literal (τ : FOSubst) (g : FOLit) (C : FOClause) :
    ∃ F : FOClause,
      FOFactorStar C F ∧
      ListEquiv (applySubstClause τ F) (applySubstClause τ C) ∧
      ∀ (i j : Nat) (hi : i < F.length) (hj : j < F.length),
        applySubstLit τ F[i] = g → applySubstLit τ F[j] = g → i = j := by
  induction hn : C.length using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases hdup : ∃ (i j : Nat) (hi : i < C.length) (hj : j < C.length),
        i < j ∧ applySubstLit τ C[i] = g ∧ applySubstLit τ C[j] = g
    · rcases hdup with ⟨i, j, hi, hj, hlt, hgi, hgj⟩
      have hlitEq : applySubstLit τ C[i] = applySubstLit τ C[j] := hgi.trans hgj.symm
      have hposEq : C[i].pos = C[j].pos := by
        simpa [applySubstLit] using congrArg FOLit.pos hlitEq
      have hatomEq : applySubstAtom τ C[i].atom = applySubstAtom τ C[j].atom :=
        congrArg FOLit.atom hlitEq
      have ⟨hex, hspec⟩ := foUnifyAtom_spec C[i].atom C[j].atom
      rcases hex.mpr ⟨τ, hatomEq⟩ with ⟨σ, hσ⟩
      have habsorb := (hspec σ hσ).2.2 τ hatomEq
      let C₁ := applySubstClause σ.toFn (C.eraseIdx j)
      have hfac : FOFactor C C₁ := ⟨i, j, hi, hj, hlt, σ, hposEq, hσ, rfl⟩
      have hlen : C₁.length < n := by
        simp only [C₁, applySubstClause, List.length_map, List.length_eraseIdx, hj, ↓reduceIte]
        omega
      have hτC₁ : applySubstClause τ C₁ = applySubstClause τ (C.eraseIdx j) := by
        simp only [C₁, applySubstClause_comp]
        apply List.map_congr_left
        intro l _
        cases l with | mk pos a =>
        cases a with | mk p args =>
        simp only [applySubstLit, applySubstAtom, FOLit.mk.injEq, FOAtom.mk.injEq, true_and]
        apply List.map_congr_left
        intro u _
        rw [← applySubst_comp]
        exact habsorb u
      have hequiv₁ : ListEquiv (applySubstClause τ C₁) (applySubstClause τ C) := by
        rw [hτC₁]
        exact listEquiv_applySubst_eraseIdx hi hj hlt hlitEq
      rcases ih C₁.length hlen C₁ rfl with ⟨F, hstar, hequiv₂, huniq⟩
      exact ⟨F, FOFactorStar.step hfac hstar, hequiv₂.trans hequiv₁, huniq⟩
    · refine ⟨C, FOFactorStar.refl C, ListEquiv.refl _, fun i j hi hj hgi hgj => ?_⟩
      rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact False.elim (hdup ⟨i, j, hi, hj, hlt, hgi, hgj⟩)
      · exact heq
      · exact False.elim (hdup ⟨j, i, hj, hi, hgt, hgj, hgi⟩)

/-- Helper: when index `i₀` is the unique index of `F` mapping to `g` under `τ`,
`applySubstClause τ (F.eraseIdx i₀)` has the exact same literal set as
`(applySubstClause τ F).filter (· != g)`. -/
theorem listEquiv_eraseIdx_filter {τ : FOSubst} {F : FOClause} {g : FOLit}
    {i₀ : Nat} (hi₀ : i₀ < F.length) (hg : applySubstLit τ F[i₀] = g)
    (huniq : ∀ (i j : Nat) (hi : i < F.length) (hj : j < F.length),
      applySubstLit τ F[i] = g → applySubstLit τ F[j] = g → i = j) :
    ListEquiv (applySubstClause τ (F.eraseIdx i₀))
      ((applySubstClause τ F).filter (fun l => l != g)) := by
  intro x
  simp only [applySubstClause, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rcases (mem_eraseIdx_iff F i₀ hi₀ l).mp hl with ⟨k, hk, hne, rfl⟩
    refine ⟨⟨F[k], List.getElem_mem hk, rfl⟩, fun heq => hne (huniq k i₀ hk hi₀ heq hg)⟩
  · rintro ⟨⟨l, hl, rfl⟩, hne⟩
    rcases List.getElem_of_mem hl with ⟨k, hk, rfl⟩
    have hki : k ≠ i₀ := fun heq => hne (heq ▸ hg)
    exact ⟨F[k], (mem_eraseIdx_iff F i₀ hi₀ F[k]).mpr ⟨k, hk, hki, rfl⟩, rfl⟩

/-- **Flagship Lemma 1 — Robinson's Lifting Lemma (1965) (`robinson65_lifting_lemma`):**
Let `C₁, C₂` be any first-order clauses, let `σ₁, σ₂ : FOSubst` yield instances `C₁' = σ₁(C₁)`
and `C₂' = σ₂(C₂)`, and suppose `R' = (C₁'.filter (· != ⟨true, A⟩)) ++ (C₂'.filter (· != ⟨false, A⟩))`
is a resolvent on atom `A` (with `⟨true, A⟩ ∈ C₁'` and `⟨false, A⟩ ∈ C₂'`).
Then there exists a first-order resolvent (with factoring) `R` of `C₁` and `C₂`
(`FOResolventWithFactoring C₁ C₂ R`) such that `applySubstClause (combineSubst σ₁ σ₂) R`
has the exact same literal set as `R'`! -/
theorem robinson65_lifting_lemma (C₁ C₂ : FOClause) (σ₁ σ₂ : FOSubst) (A : FOAtom)
    (hpos : ⟨true, A⟩ ∈ applySubstClause σ₁ C₁)
    (hneg : ⟨false, A⟩ ∈ applySubstClause σ₂ C₂) :
    ∃ R : FOClause,
      FOResolventWithFactoring C₁ C₂ R ∧
      ListEquiv (applySubstClause (combineSubst σ₁ σ₂) R)
        ((applySubstClause σ₁ C₁).filter (fun l => l != ⟨true, A⟩) ++
         (applySubstClause σ₂ C₂).filter (fun l => l != ⟨false, A⟩)) := by
  -- Step 1: Collapse all `+A` preimages in `C₁` and all `-A` preimages in `C₂` via factoring.
  rcases factor_collapse_literal σ₁ ⟨true, A⟩ C₁ with ⟨F₁, hstar₁, hequiv₁, huniq₁⟩
  rcases factor_collapse_literal σ₂ ⟨false, A⟩ C₂ with ⟨F₂, hstar₂, hequiv₂, huniq₂⟩
  -- Step 2: Locate the unique indices `i₀ < F₁.length` and `j₀ < F₂.length`.
  have hposF₁ : ⟨true, A⟩ ∈ applySubstClause σ₁ F₁ := (hequiv₁ _).mpr hpos
  have hnegF₂ : ⟨false, A⟩ ∈ applySubstClause σ₂ F₂ := (hequiv₂ _).mpr hneg
  rcases List.mem_map.mp hposF₁ with ⟨l₁, hl₁, hgl₁⟩
  rcases List.getElem_of_mem hl₁ with ⟨i₀, hi₀, rfl⟩
  rcases List.mem_map.mp hnegF₂ with ⟨l₂, hl₂, hgl₂⟩
  rcases List.getElem_of_mem hl₂ with ⟨j₀, hj₀, rfl⟩
  -- Step 3: Standardize `F₁, F₂` apart and combine `σ₁, σ₂` into `τ`.
  let F₁' := renameLeft F₁
  let F₂' := renameRight F₂
  let τ := combineSubst σ₁ σ₂
  have hi₀' : i₀ < F₁'.length := by simp [F₁', renameLeft, renameClause, applySubstClause, hi₀]
  have hj₀' : j₀ < F₂'.length := by simp [F₂', renameRight, renameClause, applySubstClause, hj₀]
  have hτl₁ : applySubstLit τ F₁'[i₀] = ⟨true, A⟩ := by
    have h := congrArg (fun xs => xs[i₀]?) (applySubst_combineSubst_left σ₁ σ₂ F₁)
    simp only [applySubstClause, List.getElem?_map, List.getElem?_eq_getElem hi₀,
      Option.map_some] at h
    have h' : some (applySubstLit τ F₁'[i₀]) = some (applySubstLit σ₁ F₁[i₀]) := by
      simpa [F₁', List.getElem?_eq_getElem hi₀'] using h
    exact (Option.some.inj h').trans hgl₁
  have hτl₂ : applySubstLit τ F₂'[j₀] = ⟨false, A⟩ := by
    have h := congrArg (fun xs => xs[j₀]?) (applySubst_combineSubst_right σ₁ σ₂ F₂)
    simp only [applySubstClause, List.getElem?_map, List.getElem?_eq_getElem hj₀,
      Option.map_some] at h
    have h' : some (applySubstLit τ F₂'[j₀]) = some (applySubstLit σ₂ F₂[j₀]) := by
      simpa [F₂', List.getElem?_eq_getElem hj₀'] using h
    exact (Option.some.inj h').trans hgl₂
  have hposCompl : F₁'[i₀].pos = !F₂'[j₀].pos := by
    have hp₁ : F₁'[i₀].pos = true := congrArg FOLit.pos hτl₁
    have hp₂ : F₂'[j₀].pos = false := congrArg FOLit.pos hτl₂
    rw [hp₁, hp₂]; rfl
  have hatomEq : applySubstAtom τ F₁'[i₀].atom = applySubstAtom τ F₂'[j₀].atom :=
    (congrArg FOLit.atom hτl₁).trans (congrArg FOLit.atom hτl₂).symm
  -- Step 4: Obtain the MGU `μ` of `F₁'[i₀].atom` and `F₂'[j₀].atom` and form binary resolvent `R`.
  have ⟨hex, hspec⟩ := foUnifyAtom_spec F₁'[i₀].atom F₂'[j₀].atom
  rcases hex.mpr ⟨τ, hatomEq⟩ with ⟨μ, hμ⟩
  have habsorb := (hspec μ hμ).2.2 τ hatomEq
  let R := applySubstClause μ.toFn (F₁'.eraseIdx i₀ ++ F₂'.eraseIdx j₀)
  have hres : FOBinaryResolvent F₁ F₂ R :=
    ⟨i₀, j₀, hi₀', hj₀', μ, hposCompl, hμ, rfl⟩
  -- Step 5: Verify `applySubstClause τ R` equals `applySubstClause τ (F₁'.eraseIdx i₀ ++ F₂'.eraseIdx j₀)`.
  have hτR : applySubstClause τ R = applySubstClause τ (F₁'.eraseIdx i₀ ++ F₂'.eraseIdx j₀) := by
    simp only [R, applySubstClause_comp]
    apply List.map_congr_left
    intro l _
    cases l with | mk pos a =>
    cases a with | mk p args =>
    simp only [applySubstLit, applySubstAtom, FOLit.mk.injEq, FOAtom.mk.injEq, true_and]
    apply List.map_congr_left
    intro u _
    rw [← applySubst_comp]
    exact habsorb u
  -- Step 6: Relate `F₁'.eraseIdx i₀` and `F₂'.eraseIdx j₀` to the filtered ground clauses.
  have herase₁ : applySubstClause τ (F₁'.eraseIdx i₀) = applySubstClause σ₁ (F₁.eraseIdx i₀) := by
    have hmap : F₁'.eraseIdx i₀ = renameLeft (F₁.eraseIdx i₀) := by
      simp [F₁', renameLeft, renameClause, applySubstClause, List.eraseIdx_map]
    rw [hmap, applySubst_combineSubst_left]
  have herase₂ : applySubstClause τ (F₂'.eraseIdx j₀) = applySubstClause σ₂ (F₂.eraseIdx j₀) := by
    have hmap : F₂'.eraseIdx j₀ = renameRight (F₂.eraseIdx j₀) := by
      simp [F₂', renameRight, renameClause, applySubstClause, List.eraseIdx_map]
    rw [hmap, applySubst_combineSubst_right]
  have hfilt₁ : ListEquiv (applySubstClause σ₁ (F₁.eraseIdx i₀))
      ((applySubstClause σ₁ C₁).filter (fun l => l != ⟨true, A⟩)) := by
    intro g
    rw [listEquiv_eraseIdx_filter hi₀ hgl₁ huniq₁]
    simp only [List.mem_filter]
    exact ⟨fun ⟨hm, hf⟩ => ⟨(hequiv₁ g).mp hm, hf⟩, fun ⟨hm, hf⟩ => ⟨(hequiv₁ g).mpr hm, hf⟩⟩
  have hfilt₂ : ListEquiv (applySubstClause σ₂ (F₂.eraseIdx j₀))
      ((applySubstClause σ₂ C₂).filter (fun l => l != ⟨false, A⟩)) := by
    intro g
    rw [listEquiv_eraseIdx_filter hj₀ hgl₂ huniq₂]
    simp only [List.mem_filter]
    exact ⟨fun ⟨hm, hf⟩ => ⟨(hequiv₂ g).mp hm, hf⟩, fun ⟨hm, hf⟩ => ⟨(hequiv₂ g).mpr hm, hf⟩⟩
  refine ⟨R, ⟨F₁, F₂, hstar₁, hstar₂, hres⟩, fun g => ?_⟩
  rw [hτR, applySubstClause, List.map_append]
  change g ∈ applySubstClause τ (F₁'.eraseIdx i₀) ++ applySubstClause τ (F₂'.eraseIdx j₀) ↔ _
  rw [herase₁, herase₂, List.mem_append, List.mem_append, hfilt₁ g, hfilt₂ g]

/-- **Corollary (Variable-Disjoint Lifting Lemma, `robinson65_lifting_lemma_disjoint`):**
When `C₁` and `C₂` are already variable-disjoint and share a common ground substitution `σ`
(so `σ(C₁)` and `σ(C₂)` are instances under the same `σ`), the Lifting Lemma yields a
first-order resolvent (with factoring) `R` and substitution `τ` with
`ListEquiv (applySubstClause τ R) ((σ(C₁) \ {+A}) ++ (σ(C₂) \ {-A}))`. -/
theorem robinson65_lifting_lemma_disjoint (C₁ C₂ : FOClause) (σ : FOSubst) (A : FOAtom)
    (_hdisj : Disjoint (FOClause.vars C₁) (FOClause.vars C₂))
    (hpos : ⟨true, A⟩ ∈ applySubstClause σ C₁)
    (hneg : ⟨false, A⟩ ∈ applySubstClause σ C₂) :
    ∃ (R : FOClause) (τ : FOSubst),
      FOResolventWithFactoring C₁ C₂ R ∧
      ListEquiv (applySubstClause τ R)
        ((applySubstClause σ C₁).filter (fun l => l != ⟨true, A⟩) ++
         (applySubstClause σ C₂).filter (fun l => l != ⟨false, A⟩)) := by
  rcases robinson65_lifting_lemma C₁ C₂ σ σ A hpos hneg with ⟨R, hres, hequiv⟩
  exact ⟨R, combineSubst σ σ, hres, hequiv⟩

/-- **Simultaneous Subset Lifting Lemma (`robinson65_subset_lifting_lemma`):**
Every resolvent of `σ₁(C₁)` and `σ₂(C₂)` on atom `A` ALSO lifts directly in a single step
of Robinson's original simultaneous multi-literal subset resolution (`FORobinsonSubsetResolvent`)! -/
theorem robinson65_subset_lifting_lemma (C₁ C₂ : FOClause) (σ₁ σ₂ : FOSubst) (A : FOAtom)
    (hpos : ⟨true, A⟩ ∈ applySubstClause σ₁ C₁)
    (hneg : ⟨false, A⟩ ∈ applySubstClause σ₂ C₂) :
    ∃ R : FOClause,
      FORobinsonSubsetResolvent C₁ C₂ R ∧
      ListEquiv (applySubstClause (combineSubst σ₁ σ₂) R)
        ((applySubstClause σ₁ C₁).filter (fun l => l != ⟨true, A⟩) ++
         (applySubstClause σ₂ C₂).filter (fun l => l != ⟨false, A⟩)) := by
  let C₁' := renameLeft C₁
  let C₂' := renameRight C₂
  let τ := combineSubst σ₁ σ₂
  let L₁ := C₁'.filter (fun l => decide (applySubstLit τ l = ⟨true, A⟩))
  let L₂ := C₂'.filter (fun l => decide (applySubstLit τ l = ⟨false, A⟩))
  have hτC₁ : applySubstClause τ C₁' = applySubstClause σ₁ C₁ :=
    applySubst_combineSubst_left σ₁ σ₂ C₁
  have hτC₂ : applySubstClause τ C₂' = applySubstClause σ₂ C₂ :=
    applySubst_combineSubst_right σ₁ σ₂ C₂
  have hL₁ne : L₁ ≠ [] := by
    rw [← hτC₁, applySubstClause, List.mem_map] at hpos
    rcases hpos with ⟨l, hl, hle⟩
    intro hemp
    have hmem : l ∈ L₁ := List.mem_filter.mpr ⟨hl, decide_eq_true hle⟩
    rw [hemp] at hmem
    cases hmem
  have hL₂ne : L₂ ≠ [] := by
    rw [← hτC₂, applySubstClause, List.mem_map] at hneg
    rcases hneg with ⟨l, hl, hle⟩
    intro hemp
    have hmem : l ∈ L₂ := List.mem_filter.mpr ⟨hl, decide_eq_true hle⟩
    rw [hemp] at hmem
    cases hmem
  have hL₁spec : ∀ l ∈ L₁, l ∈ C₁' ∧ l.pos = true ∧ applySubstAtom τ l.atom = A := by
    intro l hl
    rcases List.mem_filter.mp hl with ⟨hm, hd⟩
    have heq := of_decide_eq_true hd
    exact ⟨hm, congrArg FOLit.pos heq, congrArg FOLit.atom heq⟩
  have hL₂spec : ∀ l ∈ L₂, l ∈ C₂' ∧ l.pos = false ∧ applySubstAtom τ l.atom = A := by
    intro l hl
    rcases List.mem_filter.mp hl with ⟨hm, hd⟩
    have heq := of_decide_eq_true hd
    exact ⟨hm, congrArg FOLit.pos heq, congrArg FOLit.atom heq⟩
  have hallUnif : ∀ a₁ ∈ (L₁ ++ L₂).map FOLit.atom, ∀ a₂ ∈ (L₁ ++ L₂).map FOLit.atom,
      applySubstAtom τ a₁ = applySubstAtom τ a₂ := by
    intro a₁ ha₁ a₂ ha₂
    rcases List.mem_map.mp ha₁ with ⟨l₁, hl₁, rfl⟩
    rcases List.mem_map.mp ha₂ with ⟨l₂, hl₂, rfl⟩
    have h₁ : applySubstAtom τ l₁.atom = A := by
      rcases List.mem_append.mp hl₁ with h | h
      · exact (hL₁spec l₁ h).2.2
      · exact (hL₂spec l₁ h).2.2
    have h₂ : applySubstAtom τ l₂.atom = A := by
      rcases List.mem_append.mp hl₂ with h | h
      · exact (hL₁spec l₂ h).2.2
      · exact (hL₂spec l₂ h).2.2
    exact h₁.trans h₂.symm
  have ⟨hex, hspec⟩ := foUnifyAtomList_spec ((L₁ ++ L₂).map FOLit.atom)
  rcases hex.mpr ⟨τ, hallUnif⟩ with ⟨μ, hμ⟩
  have habsorb := (hspec μ hμ).2.2 τ hallUnif
  let rest₁ := C₁'.filter (fun l => decide (l ∉ L₁))
  let rest₂ := C₂'.filter (fun l => decide (l ∉ L₂))
  let R := applySubstClause μ.toFn (rest₁ ++ rest₂)
  have hres : FORobinsonSubsetResolvent C₁ C₂ R :=
    ⟨true, L₁, L₂, μ, hL₁ne, hL₂ne,
     fun l hl => ⟨(hL₁spec l hl).1, (hL₁spec l hl).2.1⟩,
     fun l hl => ⟨(hL₂spec l hl).1, (hL₂spec l hl).2.1⟩,
     hμ, rfl⟩
  have hτR : applySubstClause τ R = applySubstClause τ (rest₁ ++ rest₂) := by
    simp only [R, applySubstClause_comp]
    apply List.map_congr_left
    intro l _
    cases l with | mk pos a =>
    cases a with | mk p args =>
    simp only [applySubstLit, applySubstAtom, FOLit.mk.injEq, FOAtom.mk.injEq, true_and]
    apply List.map_congr_left
    intro u _
    rw [← applySubst_comp]
    exact habsorb u
  refine ⟨R, hres, fun g => ?_⟩
  rw [hτR, ← hτC₁, ← hτC₂]
  simp only [rest₁, rest₂, L₁, L₂, applySubstClause, List.map_append, List.mem_append,
    List.mem_map, List.mem_filter, decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro (⟨l, ⟨hlC, hnot⟩, rfl⟩ | ⟨l, ⟨hlC, hnot⟩, rfl⟩)
    · exact Or.inl ⟨⟨l, hlC, rfl⟩, fun heq => hnot ⟨hlC, heq⟩⟩
    · exact Or.inr ⟨⟨l, hlC, rfl⟩, fun heq => hnot ⟨hlC, heq⟩⟩
  · rintro (⟨⟨l, hlC, rfl⟩, hne⟩ | ⟨⟨l, hlC, rfl⟩, hne⟩)
    · exact Or.inl ⟨l, ⟨hlC, fun ⟨_, heq⟩ => hne heq⟩, rfl⟩
    · exact Or.inr ⟨l, ⟨hlC, fun ⟨_, heq⟩ => hne heq⟩, rfl⟩

end PNP.Robinson65UnificationLiftingCore
