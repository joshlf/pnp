/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import PNP.Huet80AbstractRewritingCore

/-!
# Huet (1980) First-Order Terms, Constructive Unification MGU, and Critical Pairs

This module formalizes the first-order term algebra, constructive Robinson / Martelli–Montanari
unification with occurs-check, term rewriting systems (TRSs), and critical pairs following
J. A. Robinson (*A Machine-Oriented Logic Based on the Resolution Principle*, *JACM* 1965),
D. E. Knuth & P. B. Bendix (1970), and G. Huet (*Confluent Reductions: Abstract Properties and
Applications to Term Rewriting Systems*, *JACM* **27**(4):797–821, 1980,
`doi:10.1145/322217.322230`).

## Contents

1. **First-Order Terms (`Term F V`):**
   - Nested inductive terms (`Term.var`, `Term.app`), computable `DecidableEq`, custom structural
     induction (`Term.ind`), `Term.size`, variable occurrence list `Term.varList`, variable set
     `Term.vars`, and linearity predicate `Term.IsLinear` (`varList.Nodup`).
2. **Substitutions, Variable Renaming, and Splitting (`Subst`, `applySubst`, `mapVars`, `VarSplit`):**
   - Composition, associativity, identity laws, variable-support extensionality, matching
     uniqueness (`eq_on_vars_of_applySubst_eq`), and strict size increase under occurs-check
     (`size_lt_size_applySubst_of_ne_var`).
   - Computable variable-disjoint renaming `VarSplit` with canonical instance on `Nat`.
3. **Positions & Subterm Replacement (`Pos`, `atPos`, `replaceAt`, `PosDisjoint`):**
   - Computable `positions` and `nonVarPositions` with exact membership characterizations.
   - Position trichotomy (`pos_trichotomy`), nested replacement (`replaceAt_append`), disjoint
     commutation (`replaceAt_comm_of_disjoint`), substitution commutation, and variable-position
     decomposition (`atPos_applySubst_cases`).
4. **Constructive First-Order Unification (`unifyEqs`, `unify`, `huet80_mgu_theorem`):**
   - Martelli–Montanari equation solver terminating on the lexicographic measure
     `((varsEqs eqs).card, sizeEqs eqs)` with occurs-check.
   - Soundness, completeness, strong MGU (`compSubst τ σ = τ`), and idempotence (`compSubst σ σ = σ`).
5. **Term Rewriting Systems, Matching, and Critical Pairs (`Rule`, `TRS`, `TRSStep`, `IsCriticalPair`):**
   - Well-formed rewrite rules (`l` non-variable, `vars r ⊆ vars l`), context/substitution closure
     of `TRSStep` and `RedStar (TRSStep R)`.
   - Constructive one-sided pattern matching (`matchTerm`) and generic computable `trsStepFinder R`.
   - Computable `computeCriticalPairs R`, equivalence `mem_computeCriticalPairs_iff`, and
     divergence peak witness `trsStep_of_criticalPair`.
-/

namespace PNP.Huet80TermUnificationCriticalPairCore

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: First-Order Terms, Equality, Size, Variables, and Linearity -/

/-- First-order terms over function symbols `F` and variables `V`. -/
inductive Term (F : Type) (V : Type) : Type where
  | var : V → Term F V
  | app : F → List (Term F V) → Term F V

mutual
/-- Mutual computable equality test on first-order terms. -/
def decEqTerm {F V : Type} [DecidableEq F] [DecidableEq V] :
    (s t : Term F V) → Decidable (s = t)
  | .var v, .var w =>
    if h : v = w then isTrue (by subst h; rfl)
    else isFalse (by intro heq; injection heq with hvw; exact h hvw)
  | .var _, .app _ _ => isFalse (by intro h; cases h)
  | .app _ _, .var _ => isFalse (by intro h; cases h)
  | .app f ss, .app g ts =>
    if hf : f = g then
      match decEqTermList ss ts with
      | isTrue hts => isTrue (by subst hf; subst hts; rfl)
      | isFalse hts => isFalse (by intro h; injection h with _ h2; exact hts h2)
    else
      isFalse (by intro h; injection h with h1 _; exact hf h1)

/-- Mutual computable equality test on lists of first-order terms. -/
def decEqTermList {F V : Type} [DecidableEq F] [DecidableEq V] :
    (ss ts : List (Term F V)) → Decidable (ss = ts)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | s :: ss, t :: ts =>
    match decEqTerm s t with
    | isFalse hst => isFalse (by intro h; injection h with h1 _; exact hst h1)
    | isTrue hst =>
      match decEqTermList ss ts with
      | isFalse hrest => isFalse (by intro h; injection h with _ h2; exact hrest h2)
      | isTrue hrest => isTrue (by subst hst; subst hrest; rfl)
end

instance instDecidableEqTerm {F V : Type} [DecidableEq F] [DecidableEq V] :
    DecidableEq (Term F V) :=
  decEqTerm

/-- Structural induction principle for `Term F V` over `List (Term F V)`. -/
theorem Term.ind {F V : Type} {P : Term F V → Prop}
    (hvar : ∀ v, P (.var v))
    (happ : ∀ f args, (∀ t ∈ args, P t) → P (.app f args)) :
    ∀ t, P t
  | .var v => hvar v
  | .app f args =>
    happ f args (fun u hu =>
      have : sizeOf u < sizeOf (Term.app f args) := by
        have h1 : sizeOf u < sizeOf args := List.sizeOf_lt_of_mem hu
        simp only [Term.app.sizeOf_spec]
        omega
      Term.ind hvar happ u)
termination_by t => sizeOf t

/-- Predicate returning `true` iff a term is a bare variable. -/
def Term.isVar {F V : Type} : Term F V → Bool
  | .var _ => true
  | .app _ _ => false

mutual
/-- Syntactic node count (size) of a term; always at least `1`. -/
def Term.size {F V : Type} : Term F V → Nat
  | .var _ => 1
  | .app _ args => 1 + Term.sizeList args

/-- Sum of syntactic sizes across a list of terms. -/
def Term.sizeList {F V : Type} : List (Term F V) → Nat
  | [] => 0
  | t :: ts => t.size + Term.sizeList ts
end

/-- Every term has syntactic size at least `1`. -/
theorem Term.size_pos {F V : Type} (t : Term F V) : 1 ≤ t.size := by
  cases t with
  | var _ => simp [Term.size]
  | app _ _ => simp [Term.size]

/-- `Term.sizeList` is additive over list concatenation. -/
theorem Term.sizeList_append {F V : Type} (l₁ l₂ : List (Term F V)) :
    Term.sizeList (l₁ ++ l₂) = Term.sizeList l₁ + Term.sizeList l₂ := by
  induction l₁ with
  | nil => simp [Term.sizeList]
  | cons t ts ih => simp [Term.sizeList, ih, Nat.add_assoc]

/-- Each element of a list has size at most the list's total `sizeList`. -/
theorem Term.size_le_sizeList_of_mem {F V : Type} {t : Term F V} {args : List (Term F V)}
    (h : t ∈ args) : t.size ≤ Term.sizeList args := by
  induction args with
  | nil => cases h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · simp only [Term.sizeList]; omega
    · have := ih hmem; simp only [Term.sizeList]; omega

/-- Each immediate argument of `Term.app f args` is strictly smaller than `Term.app f args`. -/
theorem Term.size_lt_app_of_mem {F V : Type} {f : F} {t : Term F V} {args : List (Term F V)}
    (h : t ∈ args) : t.size < (Term.app f args).size := by
  have := Term.size_le_sizeList_of_mem h
  simp only [Term.size]
  omega

mutual
/-- Preorder list of variable occurrences in a term (preserving multiplicity). -/
def Term.varList {F V : Type} : Term F V → List V
  | .var v => [v]
  | .app _ args => Term.varListList args

/-- Concatenated variable occurrence lists across a list of terms. -/
def Term.varListList {F V : Type} : List (Term F V) → List V
  | [] => []
  | t :: ts => t.varList ++ Term.varListList ts
end

/-- Membership in `Term.varListList` holds iff the variable occurs in some list element. -/
theorem Term.mem_varListList_iff {F V : Type} {v : V} {args : List (Term F V)} :
    v ∈ Term.varListList args ↔ ∃ t ∈ args, v ∈ t.varList := by
  induction args with
  | nil => simp [Term.varListList]
  | cons a as ih =>
    simp only [Term.varListList, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨t, ht, hv⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨t, Or.inr ht, hv⟩
    · rintro ⟨t, rfl | ht, hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨t, ht, hv⟩

/-- `Term.varListList` distributes over list concatenation. -/
theorem Term.varListList_append {F V : Type} (l₁ l₂ : List (Term F V)) :
    Term.varListList (l₁ ++ l₂) = Term.varListList l₁ ++ Term.varListList l₂ := by
  induction l₁ with
  | nil => simp [Term.varListList]
  | cons a as ih => simp [Term.varListList, ih, List.append_assoc]

/-- Finite set of variables occurring in a term. -/
def Term.vars {F V : Type} [DecidableEq V] (t : Term F V) : Finset V :=
  t.varList.toFinset

/-- Membership in `t.vars` is equivalent to membership in `t.varList`. -/
theorem Term.mem_vars_iff {F V : Type} [DecidableEq V] {v : V} {t : Term F V} :
    v ∈ t.vars ↔ v ∈ t.varList :=
  List.mem_toFinset

/-- The variable set of `Term.var v` is the singleton `{v}`. -/
theorem Term.vars_var {F V : Type} [DecidableEq V] (v : V) :
    (Term.var (F := F) v).vars = {v} := by
  ext w; simp [Term.vars, Term.varList]

/-- Membership in `(Term.app f args).vars` holds iff the variable occurs in some argument. -/
theorem Term.mem_vars_app_iff {F V : Type} [DecidableEq V] {v : V} {f : F}
    {args : List (Term F V)} :
    v ∈ (Term.app f args).vars ↔ ∃ t ∈ args, v ∈ t.vars := by
  simp only [Term.mem_vars_iff, Term.varList, Term.mem_varListList_iff]

/-- A term is linear if no variable occurs more than once in its preorder traversal. -/
def Term.IsLinear {F V : Type} (t : Term F V) : Prop :=
  t.varList.Nodup

/-- Every child of a linear application term is linear. -/
theorem Term.isLinear_app_child {F V : Type} {f : F} {args : List (Term F V)}
    (hlin : (Term.app f args).IsLinear) {t : Term F V} (ht : t ∈ args) : t.IsLinear := by
  unfold Term.IsLinear at hlin ⊢
  simp only [Term.varList] at hlin
  induction args with
  | nil => cases ht
  | cons a as ih =>
    simp only [Term.varListList, List.nodup_append] at hlin
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hmem
    · exact hlin.1
    · exact ih hlin.2.1 hmem

/-- Distinct children of a linear application term have disjoint variable occurrences. -/
theorem Term.isLinear_app_disjoint {F V : Type} {f : F} {args : List (Term F V)}
    (hlin : (Term.app f args).IsLinear)
    {i j : Nat} (hi : i < args.length) (hj : j < args.length) (hne : i ≠ j)
    {v : V} (hvi : v ∈ args[i].varList) : v ∉ args[j].varList := by
  unfold Term.IsLinear at hlin
  simp only [Term.varList] at hlin
  induction args generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    simp only [Term.varListList, List.nodup_append] at hlin
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' =>
        simp only [List.getElem_cons_zero] at hvi
        simp only [List.getElem_cons_succ]
        intro hvj
        have hj' : j' < as.length := by simpa using hj
        have hmem : v ∈ Term.varListList as :=
          Term.mem_varListList_iff.mpr ⟨as[j']'hj', List.getElem_mem hj', hvj⟩
        exact hlin.2.2 v hvi v hmem rfl
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ] at hvi
        simp only [List.getElem_cons_zero]
        intro hvj
        have hi' : i' < as.length := by simpa using hi
        have hmem : v ∈ Term.varListList as :=
          Term.mem_varListList_iff.mpr ⟨as[i']'hi', List.getElem_mem hi', hvi⟩
        exact hlin.2.2 v hvj v hmem rfl
      | succ j' =>
        simp only [List.getElem_cons_succ] at hvi ⊢
        exact ih hlin.2.1 (by simpa using hi) (by simpa using hj) (by omega) hvi

/-! ## Section 2: Substitutions, Variable Renaming, and Variable Splitting -/

/-- A first-order substitution maps each variable to a term. -/
abbrev Subst (F V : Type) : Type := V → Term F V

/-- The identity substitution `v ↦ var v`. -/
def idSubst {F V : Type} : Subst F V := Term.var

/-- Single-variable substitution `[x ↦ u]`. -/
def singleSubst {F V : Type} [DecidableEq V] (x : V) (u : Term F V) : Subst F V :=
  fun v => if v = x then u else .var v

mutual
/-- Apply a substitution `σ` homomorphically to a term. -/
def applySubst {F V : Type} (σ : Subst F V) : Term F V → Term F V
  | .var v => σ v
  | .app f args => .app f (applySubstList σ args)

/-- Apply a substitution `σ` elementwise to a list of terms. -/
def applySubstList {F V : Type} (σ : Subst F V) : List (Term F V) → List (Term F V)
  | [] => []
  | t :: ts => applySubst σ t :: applySubstList σ ts
end

/-- `applySubstList` equals `List.map (applySubst σ)`. -/
theorem applySubstList_eq_map {F V : Type} (σ : Subst F V) (args : List (Term F V)) :
    applySubstList σ args = args.map (applySubst σ) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [applySubstList, ih]

/-- Simplification rule for applying a substitution to a variable. -/
@[simp] theorem applySubst_var {F V : Type} (σ : Subst F V) (v : V) :
    applySubst σ (.var v) = σ v := rfl

/-- Simplification rule for applying a substitution to an application term. -/
@[simp] theorem applySubst_app {F V : Type} (σ : Subst F V) (f : F) (args : List (Term F V)) :
    applySubst σ (.app f args) = .app f (args.map (applySubst σ)) := by
  simp [applySubst, applySubstList_eq_map]

/-- Composition of substitutions: `(compSubst σ τ) v = applySubst σ (τ v)`. -/
def compSubst {F V : Type} (σ τ : Subst F V) : Subst F V :=
  fun v => applySubst σ (τ v)

/-- Applying the identity substitution leaves every term unchanged. -/
@[simp] theorem applySubst_id {F V : Type} (t : Term F V) :
    applySubst (idSubst (F := F) (V := V)) t = t := by
  induction t using Term.ind with
  | hvar v => rfl
  | happ f args ih =>
    simp only [applySubst_app]
    congr 1
    exact (List.map_congr_left ih).trans (List.map_id args)

/-- Substitution application respects substitution composition. -/
theorem applySubst_comp {F V : Type} (σ τ : Subst F V) (t : Term F V) :
    applySubst σ (applySubst τ t) = applySubst (compSubst σ τ) t := by
  induction t using Term.ind with
  | hvar v => rfl
  | happ f args ih =>
    simp only [applySubst_app, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    exact ih u hu

/-- Substitution composition is associative. -/
theorem compSubst_assoc {F V : Type} (σ τ θ : Subst F V) :
    compSubst (compSubst σ τ) θ = compSubst σ (compSubst τ θ) := by
  funext v
  simp [compSubst, applySubst_comp]

/-- Left identity for substitution composition. -/
@[simp] theorem compSubst_id_left {F V : Type} (σ : Subst F V) :
    compSubst idSubst σ = σ := by
  funext v
  simp [compSubst, applySubst_id]

/-- Right identity for substitution composition. -/
@[simp] theorem compSubst_id_right {F V : Type} (σ : Subst F V) :
    compSubst σ idSubst = σ := by
  funext v
  rfl

/-- Two substitutions agreeing on every variable of `t` yield equal instances of `t`. -/
theorem applySubst_eq_of_eq_on_vars {F V : Type} [DecidableEq V]
    {σ τ : Subst F V} {t : Term F V}
    (h : ∀ v ∈ t.vars, σ v = τ v) : applySubst σ t = applySubst τ t := by
  induction t using Term.ind with
  | hvar v =>
    exact h v (by simp [Term.vars_var])
  | happ f args ih =>
    simp only [applySubst_app]
    congr 1
    apply List.map_congr_left
    intro u hu
    exact ih u hu (fun v hv => h v (Term.mem_vars_app_iff.mpr ⟨u, hu, hv⟩))

/-- Matching uniqueness: if `applySubst σ t = applySubst τ t`, then `σ` and `τ` agree on
all variables occurring in `t`. -/
theorem eq_on_vars_of_applySubst_eq {F V : Type} [DecidableEq V]
    {σ τ : Subst F V} {t : Term F V}
    (heq : applySubst σ t = applySubst τ t) : ∀ v ∈ t.vars, σ v = τ v := by
  induction t using Term.ind with
  | hvar v =>
    intro w hw
    simp only [Term.vars_var, Finset.mem_singleton] at hw
    subst hw
    exact heq
  | happ f args ih =>
    simp only [applySubst_app] at heq
    injection heq with _ hmap
    intro w hw
    rcases Term.mem_vars_app_iff.mp hw with ⟨u, hu, hwu⟩
    have hu_eq : applySubst σ u = applySubst τ u := by
      have hlist : ∀ l : List (Term F V), l.map (applySubst σ) = l.map (applySubst τ) →
          ∀ x ∈ l, applySubst σ x = applySubst τ x := by
        intro l
        induction l with
        | nil => intro _ x hx; cases hx
        | cons a as ihl =>
          intro hcons x hx
          simp only [List.map_cons] at hcons
          injection hcons with hhd htl
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact hhd
          · exact ihl htl x hmem
      exact hlist args hmap u hu
    exact ih u hu hu_eq w hwu

/-- Variable occurrences in `applySubst σ t` are precisely those occurring in `σ v` for some
variable `v ∈ t.vars`. -/
theorem mem_vars_applySubst_iff {F V : Type} [DecidableEq V]
    {σ : Subst F V} {t : Term F V} {w : V} :
    w ∈ (applySubst σ t).vars ↔ ∃ v ∈ t.vars, w ∈ (σ v).vars := by
  induction t using Term.ind with
  | hvar v =>
    simp [Term.vars_var]
  | happ f args ih =>
    simp only [applySubst_app, Term.mem_vars_app_iff, List.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hw⟩
      rcases (ih u hu).mp hw with ⟨v, hv, hvw⟩
      exact ⟨v, ⟨u, hu, hv⟩, hvw⟩
    · rintro ⟨v, ⟨u, hu, hv⟩, hvw⟩
      exact ⟨applySubst σ u, ⟨u, hu, rfl⟩, (ih u hu).mpr ⟨v, hv, hvw⟩⟩

/-- Applying `[x ↦ u]` to a term not containing `x` leaves it unchanged. -/
theorem applySubst_singleSubst_not_mem {F V : Type} [DecidableEq V]
    {x : V} {u t : Term F V} (hx : x ∉ t.vars) :
    applySubst (singleSubst x u) t = t := by
  have h : applySubst (singleSubst x u) t = applySubst idSubst t := by
    apply applySubst_eq_of_eq_on_vars
    intro v hv
    have hne : v ≠ x := fun h => hx (h ▸ hv)
    simp [singleSubst, idSubst, hne]
  rw [h, applySubst_id]

/-- For every variable `v ∈ t.vars`, `(σ v).size ≤ (applySubst σ t).size`. -/
theorem size_le_size_applySubst {F V : Type} [DecidableEq V]
    {σ : Subst F V} {t : Term F V} {v : V} (hv : v ∈ t.vars) :
    (σ v).size ≤ (applySubst σ t).size := by
  induction t using Term.ind with
  | hvar w =>
    simp only [Term.vars_var, Finset.mem_singleton] at hv
    subst hv
    exact Nat.le_refl _
  | happ f args ih =>
    rcases Term.mem_vars_app_iff.mp hv with ⟨u, hu, hvu⟩
    have h1 : (σ v).size ≤ (applySubst σ u).size := ih u hu hvu
    have h2 : (applySubst σ u).size < (Term.app f (args.map (applySubst σ))).size :=
      Term.size_lt_app_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
    simp only [applySubst_app]
    omega

/-- **Occurs-Check Strict Size Inequality:** If `v ∈ t.vars` and `t ≠ Term.var v`, then for
every substitution `σ`, `(σ v).size < (applySubst σ t).size` (hence `σ v ≠ applySubst σ t`). -/
theorem size_lt_size_applySubst_of_ne_var {F V : Type} [DecidableEq V]
    {σ : Subst F V} {t : Term F V} {v : V}
    (hv : v ∈ t.vars) (hne : t ≠ .var v) :
    (σ v).size < (applySubst σ t).size := by
  cases t with
  | var w =>
    simp only [Term.vars_var, Finset.mem_singleton] at hv
    subst hv
    exact False.elim (hne rfl)
  | app f args =>
    rcases Term.mem_vars_app_iff.mp hv with ⟨u, hu, hvu⟩
    have h1 : (σ v).size ≤ (applySubst σ u).size := size_le_size_applySubst hvu
    have h2 : (applySubst σ u).size < (Term.app f (args.map (applySubst σ))).size :=
      Term.size_lt_app_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
    simp only [applySubst_app]
    omega

mutual
/-- Rename every variable in a term via `ρ : V → W`. -/
def mapVars {F V W : Type} (ρ : V → W) : Term F V → Term F W
  | .var v => .var (ρ v)
  | .app f args => .app f (mapVarsList ρ args)

/-- Rename variables across a list of terms. -/
def mapVarsList {F V W : Type} (ρ : V → W) : List (Term F V) → List (Term F W)
  | [] => []
  | t :: ts => mapVars ρ t :: mapVarsList ρ ts
end

/-- `mapVarsList` equals `List.map (mapVars ρ)`. -/
theorem mapVarsList_eq_map {F V W : Type} (ρ : V → W) (args : List (Term F V)) :
    mapVarsList ρ args = args.map (mapVars ρ) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [mapVarsList, ih]

/-- Simplification rule for `mapVars` on a variable. -/
@[simp] theorem mapVars_var {F V W : Type} (ρ : V → W) (v : V) :
    mapVars (F := F) ρ (.var v) = .var (ρ v) := rfl

/-- Simplification rule for `mapVars` on an application. -/
@[simp] theorem mapVars_app {F V W : Type} (ρ : V → W) (f : F) (args : List (Term F V)) :
    mapVars ρ (.app f args) = .app f (args.map (mapVars ρ)) := by
  simp [mapVars, mapVarsList_eq_map]

/-- Applying `σ` after renaming variables via `ρ` equals applying `σ ∘ ρ`. -/
theorem applySubst_mapVars {F V : Type} (σ : Subst F V) (ρ : V → V) (t : Term F V) :
    applySubst σ (mapVars ρ t) = applySubst (fun v => σ (ρ v)) t := by
  induction t using Term.ind with
  | hvar v => rfl
  | happ f args ih =>
    simp only [mapVars_app, applySubst_app, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    exact ih u hu

/-- Variable membership in `mapVars ρ t` is the image of `t.vars` under `ρ`. -/
theorem mem_vars_mapVars_iff {F V W : Type} [DecidableEq V] [DecidableEq W]
    {ρ : V → W} {t : Term F V} {w : W} :
    w ∈ (mapVars ρ t).vars ↔ ∃ v ∈ t.vars, ρ v = w := by
  induction t using Term.ind with
  | hvar v =>
    simp [Term.vars_var, eq_comm]
  | happ f args ih =>
    simp only [mapVars_app, Term.mem_vars_app_iff, List.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hw⟩
      rcases (ih u hu).mp hw with ⟨v, hv, rfl⟩
      exact ⟨v, ⟨u, hu, hv⟩, rfl⟩
    · rintro ⟨v, ⟨u, hu, hv⟩, rfl⟩
      exact ⟨mapVars ρ u, ⟨u, hu, rfl⟩, (ih u hu).mpr ⟨v, hv, rfl⟩⟩

/-- Disjoint variable-namespace splitting for standardizing two rewrite rules apart when
computing critical pairs. -/
class VarSplit (V : Type) where
  -- Injection for the left (outer) rule's variables.
  toLeft : V → V
  -- Injection for the right (inner) rule's variables.
  toRight : V → V
  -- Left-inverse classifier separating left and right namespaces.
  unsplit : V → V ⊕ V
  -- Left namespace projects back to `Sum.inl`.
  unsplit_left : ∀ v, unsplit (toLeft v) = Sum.inl v
  -- Right namespace projects back to `Sum.inr`.
  unsplit_right : ∀ v, unsplit (toRight v) = Sum.inr v

/-- Canonical computable `VarSplit` instance on `Nat` using even/odd variable indices. -/
instance instVarSplitNat : VarSplit Nat where
  toLeft n := 2 * n
  toRight n := 2 * n + 1
  unsplit n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  unsplit_left n := by
    have h2 : (2 * n) / 2 = n := by omega
    simp [h2]
  unsplit_right n := by
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [h2]

/-- Combine two substitutions `(σ₁, σ₂)` into one substitution over the split namespaces. -/
def VarSplit.combine {F V : Type} [VarSplit V] (σ₁ σ₂ : Subst F V) : Subst F V :=
  fun v =>
    match VarSplit.unsplit v with
    | Sum.inl w => σ₁ w
    | Sum.inr w => σ₂ w

/-- Combined substitution acts as `σ₁` on left-renamed terms. -/
theorem applySubst_combine_left {F V : Type} [VarSplit V]
    (σ₁ σ₂ : Subst F V) (t : Term F V) :
    applySubst (VarSplit.combine σ₁ σ₂) (mapVars VarSplit.toLeft t) = applySubst σ₁ t := by
  rw [applySubst_mapVars]
  have hf : (fun v => VarSplit.combine σ₁ σ₂ (VarSplit.toLeft v)) = σ₁ := by
    funext v
    simp [VarSplit.combine, VarSplit.unsplit_left]
  rw [hf]

/-- Combined substitution acts as `σ₂` on right-renamed terms. -/
theorem applySubst_combine_right {F V : Type} [VarSplit V]
    (σ₁ σ₂ : Subst F V) (t : Term F V) :
    applySubst (VarSplit.combine σ₁ σ₂) (mapVars VarSplit.toRight t) = applySubst σ₂ t := by
  rw [applySubst_mapVars]
  have hf : (fun v => VarSplit.combine σ₁ σ₂ (VarSplit.toRight v)) = σ₂ := by
    funext v
    simp [VarSplit.combine, VarSplit.unsplit_right]
  rw [hf]

/-! ## Section 3: Positions, Subterm Lookup, Replacement, and Position Geometry -/

/-- A tree position in a term is a path of 0-based argument indices from the root. -/
abbrev Pos : Type := List Nat

/-- Look up the subterm at position `p` in `t`, returning `none` if `p` is out of bounds. -/
def Term.atPos {F V : Type} : Term F V → Pos → Option (Term F V)
  | t, [] => some t
  | .var _, _ :: _ => none
  | .app _ args, i :: p =>
    match args[i]? with
    | none => none
    | some u => u.atPos p

mutual
/-- Replace the subterm of `t` at position `p` with `r` (leaving `t` unchanged if `p` is
invalid). -/
def Term.replaceAt {F V : Type} : Term F V → Pos → Term F V → Term F V
  | _, [], r => r
  | .var v, _ :: _, _ => .var v
  | .app f args, i :: p, r => .app f (Term.replaceAtList args i p r)

/-- Replace at index `i` and sub-position `p` inside an argument list. -/
def Term.replaceAtList {F V : Type} :
    List (Term F V) → Nat → Pos → Term F V → List (Term F V)
  | [], _, _, _ => []
  | t :: ts, 0, p, r => t.replaceAt p r :: ts
  | t :: ts, i + 1, p, r => t :: Term.replaceAtList ts i p r
end

/-- Simplification rule for replacing at the root position `[]`. -/
@[simp] theorem Term.replaceAt_nil {F V : Type} (s r : Term F V) :
    s.replaceAt [] r = r := by
  cases s <;> rfl

/-- Simplification rule for replacing inside an application term. -/
@[simp] theorem Term.replaceAt_app_cons {F V : Type} (f : F) (args : List (Term F V))
    (i : Nat) (p : Pos) (r : Term F V) :
    (Term.app f args).replaceAt (i :: p) r = .app f (Term.replaceAtList args i p r) := rfl

/-- `replaceAtList` preserves list length. -/
@[simp] theorem Term.replaceAtList_length {F V : Type}
    (args : List (Term F V)) (i : Nat) (p : Pos) (r : Term F V) :
    (Term.replaceAtList args i p r).length = args.length := by
  induction args generalizing i with
  | nil => simp [Term.replaceAtList]
  | cons a as ih =>
    cases i with
    | zero => simp [Term.replaceAtList]
    | succ i' => simp [Term.replaceAtList, ih]

/-- Looking up index `i` after `replaceAtList` at index `i` maps `replaceAt · p r`. -/
theorem Term.getElem?_replaceAtList_eq {F V : Type}
    (args : List (Term F V)) (i : Nat) (p : Pos) (r : Term F V) :
    (Term.replaceAtList args i p r)[i]? = args[i]?.map (fun u => u.replaceAt p r) := by
  induction args generalizing i with
  | nil => simp [Term.replaceAtList]
  | cons a as ih =>
    cases i with
    | zero => simp [Term.replaceAtList]
    | succ i' => simp [Term.replaceAtList, ih]

/-- Looking up index `j ≠ i` after `replaceAtList` at index `i` is unchanged. -/
theorem Term.getElem?_replaceAtList_ne {F V : Type}
    (args : List (Term F V)) {i j : Nat} (hne : i ≠ j) (p : Pos) (r : Term F V) :
    (Term.replaceAtList args i p r)[j]? = args[j]? := by
  induction args generalizing i j with
  | nil => simp [Term.replaceAtList]
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' => simp [Term.replaceAtList]
    | succ i' =>
      cases j with
      | zero => simp [Term.replaceAtList]
      | succ j' =>
        simp only [Term.replaceAtList, List.getElem?_cons_succ]
        exact ih (by omega)

/-- `replaceAtList` at distinct indices `i ≠ j` commutes. -/
theorem Term.replaceAtList_comm_ne {F V : Type}
    (args : List (Term F V)) {i j : Nat} (hne : i ≠ j)
    (p₁ p₂ : Pos) (r₁ r₂ : Term F V) :
    Term.replaceAtList (Term.replaceAtList args i p₁ r₁) j p₂ r₂ =
    Term.replaceAtList (Term.replaceAtList args j p₂ r₂) i p₁ r₁ := by
  induction args generalizing i j with
  | nil => simp [Term.replaceAtList]
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' => simp [Term.replaceAtList]
    | succ i' =>
      cases j with
      | zero => simp [Term.replaceAtList]
      | succ j' =>
        simp only [Term.replaceAtList]
        rw [ih (by omega)]

/-- Looking up a concatenated position `p ++ q` composes `atPos` sequentially. -/
theorem Term.atPos_append {F V : Type} (s : Term F V) (p q : Pos) :
    s.atPos (p ++ q) = (s.atPos p).bind (fun u => u.atPos q) := by
  induction p generalizing s with
  | nil => rfl
  | cons i p' ih =>
    cases s with
    | var v => rfl
    | app f args =>
      simp only [List.cons_append, Term.atPos]
      cases args[i]? with
      | none => rfl
      | some u => exact ih u

/-- Replacing at a nested position `p ++ q` equals replacing at `p` with the updated subterm. -/
theorem Term.replaceAt_append {F V : Type} {s u r : Term F V} {p q : Pos}
    (hat : s.atPos p = some u) :
    s.replaceAt (p ++ q) r = s.replaceAt p (u.replaceAt q r) := by
  induction p generalizing s with
  | nil =>
    simp only [Term.atPos, Option.some.injEq] at hat
    subst hat
    simp
  | cons i p' ih =>
    cases s with
    | var v => simp [Term.atPos] at hat
    | app f args =>
      simp only [Term.atPos] at hat
      simp only [List.cons_append, Term.replaceAt_app_cons]
      congr 1
      have hlist : ∀ (l : List (Term F V)) (k : Nat),
          (match l[k]? with | none => none | some x => x.atPos p') = some u →
          Term.replaceAtList l k (p' ++ q) r =
          Term.replaceAtList l k p' (u.replaceAt q r) := by
        intro l
        induction l with
        | nil => intro k hk; simp at hk
        | cons a as ihl =>
          intro k hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero] at hk
            simp only [Term.replaceAtList, ih hk]
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            simp only [Term.replaceAtList, ihl k' hk]
      exact hlist args i hat

/-- Looking up position `p` after replacing at valid position `p` returns the replacement `r`. -/
theorem Term.atPos_replaceAt_self {F V : Type} {s u r : Term F V} {p : Pos}
    (hat : s.atPos p = some u) :
    (s.replaceAt p r).atPos p = some r := by
  induction p generalizing s with
  | nil => simp [Term.atPos]
  | cons i p' ih =>
    cases s with
    | var v => simp [Term.atPos] at hat
    | app f args =>
      simp only [Term.atPos] at hat
      simp only [Term.replaceAt_app_cons, Term.atPos]
      rw [Term.getElem?_replaceAtList_eq]
      cases hget : args[i]? with
      | none => simp [hget] at hat
      | some a =>
        simp only [hget] at hat
        simp only [Option.map_some]
        exact ih hat

/-- Replacing twice at the same position `p` keeps only the second replacement. -/
theorem Term.replaceAt_replaceAt_self {F V : Type} (s r₁ r₂ : Term F V) (p : Pos) :
    (s.replaceAt p r₁).replaceAt p r₂ = s.replaceAt p r₂ := by
  induction p generalizing s with
  | nil => simp
  | cons i p' ih =>
    cases s with
    | var v => rfl
    | app f args =>
      simp only [Term.replaceAt_app_cons]
      congr 1
      have hlist : ∀ (l : List (Term F V)) (k : Nat),
          Term.replaceAtList (Term.replaceAtList l k p' r₁) k p' r₂ =
          Term.replaceAtList l k p' r₂ := by
        intro l
        induction l with
        | nil => intro k; simp [Term.replaceAtList]
        | cons a as ihl =>
          intro k
          cases k with
          | zero => simp [Term.replaceAtList, ih]
          | succ k' => simp [Term.replaceAtList, ihl]
      exact hlist args i

/-- Replacing a subterm with itself leaves the enclosing term unchanged. -/
theorem Term.replaceAt_atPos_self {F V : Type} {s u : Term F V} {p : Pos}
    (hat : s.atPos p = some u) :
    s.replaceAt p u = s := by
  induction p generalizing s with
  | nil =>
    simp only [Term.atPos, Option.some.injEq] at hat
    subst hat
    simp
  | cons i p' ih =>
    cases s with
    | var v => simp [Term.atPos] at hat
    | app f args =>
      simp only [Term.atPos] at hat
      simp only [Term.replaceAt]
      congr 1
      have hlist : ∀ (l : List (Term F V)) (k : Nat),
          (match l[k]? with | none => none | some x => x.atPos p') = some u →
          Term.replaceAtList l k p' u = l := by
        intro l
        induction l with
        | nil => intro k hk; simp at hk
        | cons a as ihl =>
          intro k hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero] at hk
            simp only [Term.replaceAtList, ih hk]
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            simp only [Term.replaceAtList, ihl k' hk]
      exact hlist args i hat

/-- Position `p₁` is a prefix of position `p₂` (`p₁ ≤ p₂`). -/
def PosPrefix (p₁ p₂ : Pos) : Prop :=
  ∃ q, p₂ = p₁ ++ q

/-- Positions `p₁` and `p₂` are disjoint (parallel / incomparable: neither is a prefix of
the other). -/
def PosDisjoint (p₁ p₂ : Pos) : Prop :=
  ¬ PosPrefix p₁ p₂ ∧ ¬ PosPrefix p₂ p₁

/-- Symmetry of `PosDisjoint`. -/
theorem PosDisjoint.symm {p₁ p₂ : Pos} (h : PosDisjoint p₁ p₂) : PosDisjoint p₂ p₁ :=
  ⟨h.2, h.1⟩

/-- Position trichotomy: any two positions are prefix-comparable or disjoint. -/
theorem pos_trichotomy (p₁ p₂ : Pos) :
    PosPrefix p₁ p₂ ∨ PosPrefix p₂ p₁ ∨ PosDisjoint p₁ p₂ := by
  by_cases h1 : PosPrefix p₁ p₂
  · exact Or.inl h1
  · by_cases h2 : PosPrefix p₂ p₁
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Replacing at `p₁` does not affect the subterm at a disjoint position `p₂`. -/
theorem Term.atPos_replaceAt_of_disjoint {F V : Type}
    (s r : Term F V) {p₁ p₂ : Pos} (hdisj : PosDisjoint p₁ p₂) :
    (s.replaceAt p₁ r).atPos p₂ = s.atPos p₂ := by
  induction p₁ generalizing s p₂ with
  | nil =>
    exact False.elim (hdisj.1 ⟨p₂, rfl⟩)
  | cons i p₁' ih =>
    cases p₂ with
    | nil =>
      exact False.elim (hdisj.2 ⟨i :: p₁', rfl⟩)
    | cons j p₂' =>
      cases s with
      | var v => rfl
      | app f args =>
        simp only [Term.replaceAt, Term.atPos]
        by_cases hij : i = j
        · subst hij
          rw [Term.getElem?_replaceAtList_eq]
          cases args[i]? with
          | none => rfl
          | some a =>
            simp only [Option.map_some]
            apply ih
            constructor
            · rintro ⟨q, hq⟩; exact hdisj.1 ⟨q, by simp [hq]⟩
            · rintro ⟨q, hq⟩; exact hdisj.2 ⟨q, by simp [hq]⟩
        · rw [Term.getElem?_replaceAtList_ne args hij]

/-- Replacements at disjoint positions commute. -/
theorem Term.replaceAt_comm_of_disjoint {F V : Type}
    (s r₁ r₂ : Term F V) {p₁ p₂ : Pos} (hdisj : PosDisjoint p₁ p₂) :
    (s.replaceAt p₁ r₁).replaceAt p₂ r₂ = (s.replaceAt p₂ r₂).replaceAt p₁ r₁ := by
  induction p₁ generalizing s p₂ with
  | nil =>
    exact False.elim (hdisj.1 ⟨p₂, rfl⟩)
  | cons i p₁' ih =>
    cases p₂ with
    | nil =>
      exact False.elim (hdisj.2 ⟨i :: p₁', rfl⟩)
    | cons j p₂' =>
      cases s with
      | var v => rfl
      | app f args =>
        simp only [Term.replaceAt]
        congr 1
        by_cases hij : i = j
        · subst hij
          have hdisj' : PosDisjoint p₁' p₂' := by
            constructor
            · rintro ⟨q, hq⟩; exact hdisj.1 ⟨q, by simp [hq]⟩
            · rintro ⟨q, hq⟩; exact hdisj.2 ⟨q, by simp [hq]⟩
          have hlist : ∀ (l : List (Term F V)) (k : Nat),
              Term.replaceAtList (Term.replaceAtList l k p₁' r₁) k p₂' r₂ =
              Term.replaceAtList (Term.replaceAtList l k p₂' r₂) k p₁' r₁ := by
            intro l
            induction l with
            | nil => intro k; simp [Term.replaceAtList]
            | cons a as ihl =>
              intro k
              cases k with
              | zero => simp [Term.replaceAtList, ih a hdisj']
              | succ k' => simp [Term.replaceAtList, ihl]
          exact hlist args i
        · exact Term.replaceAtList_comm_ne args hij p₁' p₂' r₁ r₂

/-- Subterm lookup commutes with substitution at every valid position of the pattern. -/
theorem Term.atPos_applySubst_of_atPos {F V : Type} {σ : Subst F V} {t u : Term F V} {p : Pos}
    (hat : t.atPos p = some u) :
    (applySubst σ t).atPos p = some (applySubst σ u) := by
  induction p generalizing t with
  | nil =>
    simp only [Term.atPos, Option.some.injEq] at hat
    subst hat
    rfl
  | cons i p' ih =>
    cases t with
    | var v => simp [Term.atPos] at hat
    | app f args =>
      simp only [Term.atPos] at hat
      simp only [applySubst_app, Term.atPos, List.getElem?_map]
      cases hget : args[i]? with
      | none => simp [hget] at hat
      | some a =>
        simp only [hget] at hat
        simp only [Option.map_some]
        exact ih hat

/-- Subterm replacement commutes with substitution at every valid position of the pattern. -/
theorem Term.replaceAt_applySubst_of_atPos {F V : Type} {σ : Subst F V}
    {t u r : Term F V} {p : Pos} (hat : t.atPos p = some u) :
    (applySubst σ t).replaceAt p (applySubst σ r) = applySubst σ (t.replaceAt p r) := by
  induction p generalizing t with
  | nil => simp
  | cons i p' ih =>
    cases t with
    | var v => simp [Term.atPos] at hat
    | app f args =>
      simp only [Term.atPos] at hat
      simp only [applySubst_app, Term.replaceAt]
      congr 1
      have hlist : ∀ (l : List (Term F V)) (k : Nat),
          (match l[k]? with | none => none | some x => x.atPos p') = some u →
          Term.replaceAtList (l.map (applySubst σ)) k p' (applySubst σ r) =
          (Term.replaceAtList l k p' r).map (applySubst σ) := by
        intro l
        induction l with
        | nil => intro k hk; simp at hk
        | cons a as ihl =>
          intro k hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero] at hk
            simp only [List.map_cons, Term.replaceAtList, ih hk]
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            simp only [List.map_cons, Term.replaceAtList, ihl k' hk]
      exact hlist args i hat

/-- Subterm lookup commutes with variable renaming `mapVars`. -/
theorem Term.atPos_mapVars {F V W : Type} (ρ : V → W) (t : Term F V) (p : Pos) :
    (mapVars ρ t).atPos p = (t.atPos p).map (mapVars ρ) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p' ih =>
    cases t with
    | var v => rfl
    | app f args =>
      simp only [mapVars_app, Term.atPos, List.getElem?_map]
      cases args[i]? with
      | none => rfl
      | some a => exact ih a

/-- Subterm replacement commutes with variable renaming `mapVars`. -/
theorem Term.replaceAt_mapVars {F V W : Type} (ρ : V → W) (t r : Term F V) (p : Pos) :
    (mapVars ρ t).replaceAt p (mapVars ρ r) = mapVars ρ (t.replaceAt p r) := by
  induction p generalizing t with
  | nil => simp
  | cons i p' ih =>
    cases t with
    | var v => rfl
    | app f args =>
      simp only [mapVars_app, Term.replaceAt]
      congr 1
      have hlist : ∀ (l : List (Term F V)) (k : Nat),
          Term.replaceAtList (l.map (mapVars ρ)) k p' (mapVars ρ r) =
          (Term.replaceAtList l k p' r).map (mapVars ρ) := by
        intro l
        induction l with
        | nil => intro k; simp [Term.replaceAtList]
        | cons a as ihl =>
          intro k
          cases k with
          | zero => simp [Term.replaceAtList, ih]
          | succ k' => simp [Term.replaceAtList, ihl]
      exact hlist args i

/-- **Variable-vs-Non-Variable Position Decomposition:**
Any valid position `p` in an instantiated term `applySubst σ t` lands either at a non-variable
position of `t` itself, or at-or-below a variable position `p₁` of `t` (with suffix `p₂`
inside `σ v`). -/
theorem Term.atPos_applySubst_cases {F V : Type} {σ : Subst F V} {t w : Term F V} {p : Pos}
    (hat : (applySubst σ t).atPos p = some w) :
    (∃ f args, t.atPos p = some (.app f args) ∧ w = applySubst σ (.app f args)) ∨
    (∃ p₁ p₂ v, p = p₁ ++ p₂ ∧ t.atPos p₁ = some (.var v) ∧ (σ v).atPos p₂ = some w) := by
  induction p generalizing t with
  | nil =>
    cases t with
    | var v =>
      exact Or.inr ⟨[], [], v, rfl, rfl, hat⟩
    | app f args =>
      simp only [Term.atPos, Option.some.injEq] at hat
      exact Or.inl ⟨f, args, rfl, hat.symm⟩
  | cons i p' ih =>
    cases t with
    | var v =>
      exact Or.inr ⟨[], i :: p', v, rfl, rfl, hat⟩
    | app f args =>
      simp only [applySubst_app, Term.atPos, List.getElem?_map] at hat
      cases hget : args[i]? with
      | none => simp [hget] at hat
      | some a =>
        simp only [hget, Option.map_some] at hat
        rcases ih hat with ⟨g, bs, hpos, heq⟩ | ⟨p₁, p₂, v, hp, hpos, hsub⟩
        · exact Or.inl ⟨g, bs, by simp [Term.atPos, hget, hpos], heq⟩
        · exact Or.inr ⟨i :: p₁, p₂, v, by simp [hp], by simp [Term.atPos, hget, hpos], hsub⟩

mutual
/-- Enumerate all valid positions of a term. -/
def Term.positions {F V : Type} : Term F V → List Pos
  | .var _ => [[]]
  | .app _ args => [] :: Term.positionsList 0 args

/-- Enumerate valid positions across an argument list starting at index `idx`. -/
def Term.positionsList {F V : Type} (idx : Nat) : List (Term F V) → List Pos
  | [] => []
  | t :: ts => t.positions.map (idx :: ·) ++ Term.positionsList (idx + 1) ts
end

/-- Membership characterization for `Term.positionsList`. -/
theorem Term.mem_positionsList_iff {F V : Type} {idx : Nat} {args : List (Term F V)} {p : Pos} :
    p ∈ Term.positionsList idx args ↔
    ∃ i q u, p = (idx + i) :: q ∧ args[i]? = some u ∧ q ∈ u.positions := by
  induction args generalizing idx with
  | nil =>
    simp [Term.positionsList]
  | cons a as ih =>
    simp only [Term.positionsList, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨i, q, u, rfl, hget, hq⟩)
      · exact ⟨0, q, a, by simp, rfl, hq⟩
      · exact ⟨i + 1, q, u, by congr 1; omega, hget, hq⟩
    · rintro ⟨i, q, u, rfl, hget, hq⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact Or.inl ⟨q, hq, by simp⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hget
        exact Or.inr ⟨i', q, u, by congr 1; omega, hget, hq⟩

/-- Exact membership characterization for `Term.positions`. -/
theorem Term.mem_positions_iff {F V : Type} {t : Term F V} {p : Pos} :
    p ∈ t.positions ↔ (t.atPos p).isSome := by
  induction t using Term.ind generalizing p with
  | hvar v =>
    cases p <;> simp [Term.positions, Term.atPos]
  | happ f args ih =>
    cases p with
    | nil => simp [Term.positions, Term.atPos]
    | cons i q =>
      simp only [Term.positions, List.mem_cons, reduceCtorEq, false_or,
        Term.mem_positionsList_iff, Nat.zero_add, Term.atPos]
      constructor
      · rintro ⟨j, q', u, hcons, hget, hq⟩
        injection hcons with hij hqq
        subst hij; subst hqq
        rw [hget]
        have hu_mem : u ∈ args := List.mem_of_getElem? hget
        exact (ih u hu_mem).mp hq
      · intro hsome
        cases hget : args[i]? with
        | none => simp [hget] at hsome
        | some u =>
          simp only [hget] at hsome
          have hu_mem : u ∈ args := List.mem_of_getElem? hget
          exact ⟨i, q, u, rfl, hget, (ih u hu_mem).mpr hsome⟩

mutual
/-- Enumerate all non-variable positions of a term. -/
def Term.nonVarPositions {F V : Type} : Term F V → List Pos
  | .var _ => []
  | .app _ args => [] :: Term.nonVarPositionsList 0 args

/-- Enumerate non-variable positions across an argument list starting at index `idx`. -/
def Term.nonVarPositionsList {F V : Type} (idx : Nat) : List (Term F V) → List Pos
  | [] => []
  | t :: ts => t.nonVarPositions.map (idx :: ·) ++ Term.nonVarPositionsList (idx + 1) ts
end

/-- Membership characterization for `Term.nonVarPositionsList`. -/
theorem Term.mem_nonVarPositionsList_iff {F V : Type} {idx : Nat}
    {args : List (Term F V)} {p : Pos} :
    p ∈ Term.nonVarPositionsList idx args ↔
    ∃ i q u, p = (idx + i) :: q ∧ args[i]? = some u ∧ q ∈ u.nonVarPositions := by
  induction args generalizing idx with
  | nil =>
    simp [Term.nonVarPositionsList]
  | cons a as ih =>
    simp only [Term.nonVarPositionsList, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨i, q, u, rfl, hget, hq⟩)
      · exact ⟨0, q, a, by simp, rfl, hq⟩
      · exact ⟨i + 1, q, u, by congr 1; omega, hget, hq⟩
    · rintro ⟨i, q, u, rfl, hget, hq⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact Or.inl ⟨q, hq, by simp⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hget
        exact Or.inr ⟨i', q, u, by congr 1; omega, hget, hq⟩

/-- Exact membership characterization for `Term.nonVarPositions`. -/
theorem Term.mem_nonVarPositions_iff {F V : Type} {t : Term F V} {p : Pos} :
    p ∈ t.nonVarPositions ↔ ∃ f args, t.atPos p = some (.app f args) := by
  induction t using Term.ind generalizing p with
  | hvar v =>
    cases p <;> simp [Term.nonVarPositions, Term.atPos]
  | happ f args ih =>
    cases p with
    | nil =>
      simp [Term.nonVarPositions, Term.atPos]
    | cons i q =>
      simp only [Term.nonVarPositions, List.mem_cons, reduceCtorEq, false_or,
        Term.mem_nonVarPositionsList_iff, Nat.zero_add, Term.atPos]
      constructor
      · rintro ⟨j, q', u, hcons, hget, hq⟩
        injection hcons with hij hqq
        subst hij; subst hqq
        rw [hget]
        exact (ih u (List.mem_of_getElem? hget)).mp hq
      · rintro ⟨g, bs, hat⟩
        cases hget : args[i]? with
        | none => simp [hget] at hat
        | some u =>
          simp only [hget] at hat
          exact ⟨i, q, u, rfl, hget, (ih u (List.mem_of_getElem? hget)).mpr ⟨g, bs, hat⟩⟩

/-! ## Section 4: Constructive First-Order Unification (Martelli–Montanari) & MGU Theorem -/

/-- A finite list of term equations to unify. -/
abbrev EqSystem (F V : Type) : Type := List (Term F V × Term F V)

/-- Substitution `σ` unifies an equation system `eqs` if it equalizes every pair in `eqs`. -/
def Unifies {F V : Type} (σ : Subst F V) (eqs : EqSystem F V) : Prop :=
  ∀ e ∈ eqs, applySubst σ e.1 = applySubst σ e.2

/-- `σ` is a Most General Unifier (MGU) of `s` and `t`. -/
def IsMGU {F V : Type} (σ : Subst F V) (s t : Term F V) : Prop :=
  applySubst σ s = applySubst σ t ∧
  ∀ τ : Subst F V, applySubst τ s = applySubst τ t → ∃ δ : Subst F V, compSubst δ σ = τ

/-- Substitution `σ` is idempotent iff `σ ∘ σ = σ`. -/
def IsIdempotent {F V : Type} (σ : Subst F V) : Prop :=
  compSubst σ σ = σ

/-- Finite set of all variables occurring in an equation system. -/
def varsEqs {F V : Type} [DecidableEq V] : EqSystem F V → Finset V
  | [] => ∅
  | (s, t) :: rest => s.vars ∪ t.vars ∪ varsEqs rest

/-- Total syntactic size of an equation system. -/
def sizeEqs {F V : Type} : EqSystem F V → Nat
  | [] => 0
  | (s, t) :: rest => s.size + t.size + sizeEqs rest

/-- Apply a substitution to both sides of every equation in `eqs`. -/
def applySubstEqs {F V : Type} (σ : Subst F V) (eqs : EqSystem F V) : EqSystem F V :=
  eqs.map (fun e => (applySubst σ e.1, applySubst σ e.2))

/-- Membership characterization for `varsEqs`. -/
theorem mem_varsEqs_iff {F V : Type} [DecidableEq V] {v : V} {eqs : EqSystem F V} :
    v ∈ varsEqs eqs ↔ ∃ e ∈ eqs, v ∈ e.1.vars ∨ v ∈ e.2.vars := by
  induction eqs with
  | nil => simp [varsEqs]
  | cons e rest ih =>
    rcases e with ⟨s, t⟩
    simp only [varsEqs, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro ((hs | ht) | ⟨e', he', hv⟩)
      · exact ⟨(s, t), Or.inl rfl, Or.inl hs⟩
      · exact ⟨(s, t), Or.inl rfl, Or.inr ht⟩
      · exact ⟨e', Or.inr he', hv⟩
    · rintro ⟨e', rfl | he', hv⟩
      · rcases hv with hs | ht
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ht)
      · exact Or.inr ⟨e', he', hv⟩

/-- `varsEqs` distributes over list append. -/
theorem varsEqs_append {F V : Type} [DecidableEq V] (e₁ e₂ : EqSystem F V) :
    varsEqs (e₁ ++ e₂) = varsEqs e₁ ∪ varsEqs e₂ := by
  ext v
  simp only [mem_varsEqs_iff, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨e, h1 | h2, hv⟩
    · exact Or.inl ⟨e, h1, hv⟩
    · exact Or.inr ⟨e, h2, hv⟩
  · rintro (⟨e, h1, hv⟩ | ⟨e, h2, hv⟩)
    · exact ⟨e, Or.inl h1, hv⟩
    · exact ⟨e, Or.inr h2, hv⟩

/-- `sizeEqs` distributes over list append. -/
theorem sizeEqs_append {F V : Type} (e₁ e₂ : EqSystem F V) :
    sizeEqs (e₁ ++ e₂) = sizeEqs e₁ + sizeEqs e₂ := by
  induction e₁ with
  | nil => simp [sizeEqs]
  | cons e rest ih =>
    rcases e with ⟨s, t⟩
    simp [sizeEqs, ih, Nat.add_assoc]

/-- Eliminating `x ↦ u` (with `x ∉ u.vars`) strictly decreases `(varsEqs eqs).card`. -/
theorem varsEqs_elim_left_card_lt {F V : Type} [DecidableEq V]
    {x : V} {u : Term F V} {rest : EqSystem F V} (hx : x ∉ u.vars) :
    (varsEqs (applySubstEqs (singleSubst x u) rest)).card <
    (varsEqs ((.var x, u) :: rest)).card := by
  have hsub : varsEqs (applySubstEqs (singleSubst x u) rest) ⊆
      (varsEqs ((.var x, u) :: rest)).erase x := by
    intro w hw
    rw [Finset.mem_erase]
    rcases mem_varsEqs_iff.mp hw with ⟨e, he, hwe⟩
    simp only [applySubstEqs, List.mem_map] at he
    rcases he with ⟨⟨a, b⟩, hab, rfl⟩
    have hcases : ∃ v ∈ a.vars ∪ b.vars, w ∈ (singleSubst x u v).vars := by
      rcases hwe with hwa | hwb
      · rcases mem_vars_applySubst_iff.mp hwa with ⟨v, hv, hvw⟩
        exact ⟨v, Finset.mem_union_left _ hv, hvw⟩
      · rcases mem_vars_applySubst_iff.mp hwb with ⟨v, hv, hvw⟩
        exact ⟨v, Finset.mem_union_right _ hv, hvw⟩
    rcases hcases with ⟨v, hv, hvw⟩
    by_cases hvx : v = x
    · rw [hvx] at hvw
      simp only [singleSubst, ↓reduceIte] at hvw
      have hwx : w ≠ x := fun h => hx (h ▸ hvw)
      refine ⟨hwx, ?_⟩
      simp only [varsEqs, Finset.mem_union]
      exact Or.inl (Or.inr hvw)
    · simp only [singleSubst, hvx, ↓reduceIte, Term.vars_var, Finset.mem_singleton] at hvw
      subst hvw
      refine ⟨hvx, ?_⟩
      simp only [varsEqs, Finset.mem_union]
      refine Or.inr (mem_varsEqs_iff.mpr ⟨(a, b), hab, ?_⟩)
      exact Finset.mem_union.mp hv
  have hxmem : x ∈ varsEqs ((.var x, u) :: rest) := by
    simp [varsEqs, Term.vars_var]
  exact Nat.lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hxmem)

/-- Symmetric variable-elimination cardinality drop for `(u, .var x) :: rest`. -/
theorem varsEqs_elim_right_card_lt {F V : Type} [DecidableEq V]
    {x : V} {u : Term F V} {rest : EqSystem F V} (hx : x ∉ u.vars) :
    (varsEqs (applySubstEqs (singleSubst x u) rest)).card <
    (varsEqs ((u, .var x) :: rest)).card := by
  have heq : varsEqs ((u, .var x) :: rest) = varsEqs ((.var x, u) :: rest) := by
    simp [varsEqs, Finset.union_comm]
  rw [heq]
  exact varsEqs_elim_left_card_lt hx

/-- Variable set of `ss.zip ts` is contained in the union of variables of `ss` and `ts`. -/
theorem varsEqs_zip_subset {F V : Type} [DecidableEq V]
    (f g : F) (ss ts : List (Term F V)) :
    varsEqs (ss.zip ts) ⊆ (Term.app f ss).vars ∪ (Term.app g ts).vars := by
  intro v hv
  rcases mem_varsEqs_iff.mp hv with ⟨⟨a, b⟩, hab, hve⟩
  have hmem := List.of_mem_zip hab
  rw [Finset.mem_union]
  rcases hve with hva | hvb
  · exact Or.inl (Term.mem_vars_app_iff.mpr ⟨a, hmem.1, hva⟩)
  · exact Or.inr (Term.mem_vars_app_iff.mpr ⟨b, hmem.2, hvb⟩)

/-- Decomposing `(app f ss, app g ts)` does not increase `(varsEqs eqs).card`. -/
theorem varsEqs_decompose_card_le {F V : Type} [DecidableEq V]
    (f g : F) (ss ts : List (Term F V)) (rest : EqSystem F V) :
    (varsEqs (ss.zip ts ++ rest)).card ≤ (varsEqs ((.app f ss, .app g ts) :: rest)).card := by
  apply Finset.card_le_card
  rw [varsEqs_append]
  simp only [varsEqs]
  exact Finset.union_subset_union_left (varsEqs_zip_subset f g ss ts)

/-- Total size of `ss.zip ts` is bounded by `sizeList ss + sizeList ts`. -/
theorem sizeEqs_zip_le {F V : Type} (ss ts : List (Term F V)) :
    sizeEqs (ss.zip ts) ≤ Term.sizeList ss + Term.sizeList ts := by
  induction ss generalizing ts with
  | nil => simp [List.zip, sizeEqs, Term.sizeList]
  | cons s ss ih =>
    cases ts with
    | nil => simp [List.zip, sizeEqs, Term.sizeList]
    | cons t ts =>
      simp only [List.zip_cons_cons, sizeEqs, Term.sizeList]
      have := ih ts
      omega

/-- Decomposing `(app f ss, app g ts)` strictly decreases `sizeEqs`. -/
theorem sizeEqs_decompose_lt {F V : Type}
    (f g : F) (ss ts : List (Term F V)) (rest : EqSystem F V) :
    sizeEqs (ss.zip ts ++ rest) < sizeEqs ((.app f ss, .app g ts) :: rest) := by
  rw [sizeEqs_append]
  simp only [sizeEqs, Term.size]
  have := sizeEqs_zip_le ss ts
  omega

/-- Deleting a trivial equation does not increase `(varsEqs eqs).card`. -/
theorem varsEqs_tail_card_le {F V : Type} [DecidableEq V]
    (e : Term F V × Term F V) (rest : EqSystem F V) :
    (varsEqs rest).card ≤ (varsEqs (e :: rest)).card := by
  rcases e with ⟨s, t⟩
  exact Finset.card_le_card Finset.subset_union_right

/-- Deleting any equation strictly decreases `sizeEqs`. -/
theorem sizeEqs_tail_lt {F V : Type}
    (e : Term F V × Term F V) (rest : EqSystem F V) :
    sizeEqs rest < sizeEqs (e :: rest) := by
  rcases e with ⟨s, t⟩
  have h1 := Term.size_pos s
  have h2 := Term.size_pos t
  simp only [sizeEqs]
  omega

/-- Helper predicate comparing lexicographic `(varsCard, size)` measures of equation systems. -/
theorem eqs_measure_lt_of_card_le_size_lt {a b c d : Nat}
    (hle : a ≤ c) (hlt : b < d) : Prod.Lex (· < ·) (· < ·) (a, b) (c, d) := by
  by_cases heq : a = c
  · subst heq; exact Prod.Lex.right _ hlt
  · exact Prod.Lex.left _ _ (Nat.lt_of_le_of_ne hle heq)

/-- **Constructive Martelli–Montanari First-Order Unification Algorithm with Occurs-Check:**
Computes an idempotent Most General Unifier for a finite equation system, or returns `none`
when no unifier exists. -/
def unifyEqs {F V : Type} [DecidableEq F] [DecidableEq V] :
    EqSystem F V → Option (Subst F V)
  | [] => some idSubst
  | (.var x, .var y) :: rest =>
    if _hxy : x = y then
      unifyEqs rest
    else
      let σ₀ := singleSubst x (.var y)
      match unifyEqs (applySubstEqs σ₀ rest) with
      | none => none
      | some σ => some (compSubst σ σ₀)
  | (.var x, .app f ts) :: rest =>
    if _hocc : x ∈ (Term.app f ts).vars then
      none
    else
      let σ₀ := singleSubst x (.app f ts)
      match unifyEqs (applySubstEqs σ₀ rest) with
      | none => none
      | some σ => some (compSubst σ σ₀)
  | (.app f ts, .var x) :: rest =>
    if _hocc : x ∈ (Term.app f ts).vars then
      none
    else
      let σ₀ := singleSubst x (.app f ts)
      match unifyEqs (applySubstEqs σ₀ rest) with
      | none => none
      | some σ => some (compSubst σ σ₀)
  | (.app f ss, .app g ts) :: rest =>
    if _hfg : f = g ∧ ss.length = ts.length then
      unifyEqs (ss.zip ts ++ rest)
    else
      none
termination_by eqs => ((varsEqs eqs).card, sizeEqs eqs)
decreasing_by
  · exact eqs_measure_lt_of_card_le_size_lt (varsEqs_tail_card_le _ _) (sizeEqs_tail_lt _ _)
  · exact Prod.Lex.left _ _ (varsEqs_elim_left_card_lt (by
      simp [Term.vars_var, _hxy]))
  · exact Prod.Lex.left _ _ (varsEqs_elim_left_card_lt _hocc)
  · exact Prod.Lex.left _ _ (varsEqs_elim_right_card_lt _hocc)
  · exact eqs_measure_lt_of_card_le_size_lt (varsEqs_decompose_card_le f g ss ts rest)
      (sizeEqs_decompose_lt f g ss ts rest)

/-- Constructive first-order unification of two terms `s` and `t`. -/
def unify {F V : Type} [DecidableEq F] [DecidableEq V] (s t : Term F V) : Option (Subst F V) :=
  unifyEqs [(s, t)]

/-- Helper: if `τ x = applySubst τ u`, then `compSubst τ (singleSubst x u) = τ`. -/
theorem compSubst_singleSubst_eq_self {F V : Type} [DecidableEq V]
    {τ : Subst F V} {x : V} {u : Term F V} (h : τ x = applySubst τ u) :
    compSubst τ (singleSubst x u) = τ := by
  funext v
  by_cases hv : v = x
  · subst hv; simp [compSubst, singleSubst, h]
  · simp [compSubst, singleSubst, hv]

/-- Helper: lifting unification across `applySubstEqs σ₀`. -/
theorem unifies_applySubstEqs_iff {F V : Type} {σ σ₀ : Subst F V} {eqs : EqSystem F V} :
    Unifies σ (applySubstEqs σ₀ eqs) ↔ Unifies (compSubst σ σ₀) eqs := by
  constructor
  · intro h e he
    have hmem : (applySubst σ₀ e.1, applySubst σ₀ e.2) ∈ applySubstEqs σ₀ eqs :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    have := h _ hmem
    simpa [applySubst_comp] using this
  · intro h e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    have := h e' he'
    simpa [applySubst_comp] using this

/-- Helper: equality of argument lists of equal length is equivalent to unifying `ss.zip ts`. -/
theorem map_eq_iff_unifies_zip {F V : Type} {σ : Subst F V}
    {ss ts : List (Term F V)} (hlen : ss.length = ts.length) :
    ss.map (applySubst σ) = ts.map (applySubst σ) ↔ Unifies σ (ss.zip ts) := by
  induction ss generalizing ts with
  | nil =>
    cases ts with
    | nil => simp [Unifies]
    | cons _ _ => simp at hlen
  | cons s ss ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, Unifies, List.mem_cons]
      constructor
      · rintro ⟨hst, hrest⟩ e (rfl | he)
        · exact hst
        · exact (ih hlen).mp hrest e he
      · intro h
        refine ⟨h (s, t) (Or.inl rfl), (ih hlen).mpr (fun e he => h e (Or.inr he))⟩

/-- **Unification Soundness:** Every substitution returned by `unifyEqs` unifies the input
equation system. -/
theorem unifyEqs_sound {F V : Type} [DecidableEq F] [DecidableEq V] :
    ∀ (eqs : EqSystem F V) (σ : Subst F V), unifyEqs eqs = some σ → Unifies σ eqs
  | [], σ, h => by
    simp only [unifyEqs, Option.some.injEq] at h
    intro e he; cases he
  | (.var x, .var y) :: rest, σ, h => by
    simp only [unifyEqs] at h
    split at h
    · rename_i hxy
      subst hxy
      have hrest := unifyEqs_sound rest σ h
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · rfl
      · exact hrest e hmem
    · rename_i hxy
      cases hrec : unifyEqs (applySubstEqs (singleSubst x (.var y)) rest) with
      | none => simp [hrec] at h
      | some σ₁ =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have hrest := unifyEqs_sound _ σ₁ hrec
        have hcomp := unifies_applySubstEqs_iff.mp hrest
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · simp [compSubst, singleSubst]
        · exact hcomp e hmem
  | (.var x, .app f ts) :: rest, σ, h => by
    simp only [unifyEqs] at h
    split at h
    · cases h
    · rename_i hocc
      cases hrec : unifyEqs (applySubstEqs (singleSubst x (.app f ts)) rest) with
      | none => simp [hrec] at h
      | some σ₁ =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have hrest := unifyEqs_sound _ σ₁ hrec
        have hcomp := unifies_applySubstEqs_iff.mp hrest
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · simp only [applySubst_var, compSubst, singleSubst, ↓reduceIte]
          rw [← applySubst_comp, applySubst_singleSubst_not_mem hocc]
        · exact hcomp e hmem
  | (.app f ts, .var x) :: rest, σ, h => by
    simp only [unifyEqs] at h
    split at h
    · cases h
    · rename_i hocc
      cases hrec : unifyEqs (applySubstEqs (singleSubst x (.app f ts)) rest) with
      | none => simp [hrec] at h
      | some σ₁ =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have hrest := unifyEqs_sound _ σ₁ hrec
        have hcomp := unifies_applySubstEqs_iff.mp hrest
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · simp only [applySubst_var, compSubst, singleSubst, ↓reduceIte]
          rw [← applySubst_comp, applySubst_singleSubst_not_mem hocc]
        · exact hcomp e hmem
  | (.app f ss, .app g ts) :: rest, σ, h => by
    simp only [unifyEqs] at h
    split at h
    · rename_i hfg
      rcases hfg with ⟨rfl, hlen⟩
      have hall := unifyEqs_sound (ss.zip ts ++ rest) σ h
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · simp only [applySubst_app]
        congr 1
        exact (map_eq_iff_unifies_zip hlen).mpr (fun e' he' => hall e' (List.mem_append_left _ he'))
      · exact hall e (List.mem_append_right _ hmem)
    · cases h
termination_by eqs _ _ => ((varsEqs eqs).card, sizeEqs eqs)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.left _ _ (varsEqs_elim_left_card_lt (by assumption))
    | exact Prod.Lex.left _ _ (varsEqs_elim_right_card_lt (by assumption))
    | exact Prod.Lex.left _ _ (varsEqs_elim_left_card_lt (by simp [Term.vars_var, *]))
    | exact eqs_measure_lt_of_card_le_size_lt (varsEqs_decompose_card_le _ _ _ _ _)
        (sizeEqs_decompose_lt _ _ _ _ _)
    | exact eqs_measure_lt_of_card_le_size_lt (varsEqs_tail_card_le _ _) (sizeEqs_tail_lt _ _)

/-- **Strong Most General Unifier Property:** Every unifier `τ` of `eqs` fixes the returned
MGU `σ` via `compSubst τ σ = τ`. -/
theorem unifyEqs_strong_mgu {F V : Type} [DecidableEq F] [DecidableEq V] :
    ∀ (eqs : EqSystem F V) (σ τ : Subst F V),
      unifyEqs eqs = some σ → Unifies τ eqs → compSubst τ σ = τ
  | [], σ, τ, h, _ => by
    simp only [unifyEqs, Option.some.injEq] at h
    subst h
    exact compSubst_id_right τ
  | (.var x, .var y) :: rest, σ, τ, h, hτ => by
    simp only [unifyEqs] at h
    split at h
    · rename_i hxy
      exact unifyEqs_strong_mgu rest σ τ h (fun e he => hτ e (List.mem_cons_of_mem _ he))
    · rename_i hxy
      cases hrec : unifyEqs (applySubstEqs (singleSubst x (.var y)) rest) with
      | none => simp [hrec] at h
      | some σ₁ =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have hτx : τ x = applySubst τ (.var y) := hτ (.var x, .var y) (List.mem_cons_self ..)
        have hfix : compSubst τ (singleSubst x (.var y)) = τ :=
          compSubst_singleSubst_eq_self hτx
        have hτrest : Unifies τ (applySubstEqs (singleSubst x (.var y)) rest) := by
          rw [unifies_applySubstEqs_iff, hfix]
          exact fun e he => hτ e (List.mem_cons_of_mem _ he)
        have ih := unifyEqs_strong_mgu _ σ₁ τ hrec hτrest
        rw [← compSubst_assoc, ih, hfix]
  | (.var x, .app f ts) :: rest, σ, τ, h, hτ => by
    simp only [unifyEqs] at h
    split at h
    · cases h
    · rename_i hocc
      cases hrec : unifyEqs (applySubstEqs (singleSubst x (.app f ts)) rest) with
      | none => simp [hrec] at h
      | some σ₁ =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have hτx : τ x = applySubst τ (.app f ts) :=
          hτ (.var x, .app f ts) (List.mem_cons_self ..)
        have hfix : compSubst τ (singleSubst x (.app f ts)) = τ :=
          compSubst_singleSubst_eq_self hτx
        have hτrest : Unifies τ (applySubstEqs (singleSubst x (.app f ts)) rest) := by
          rw [unifies_applySubstEqs_iff, hfix]
          exact fun e he => hτ e (List.mem_cons_of_mem _ he)
        have ih := unifyEqs_strong_mgu _ σ₁ τ hrec hτrest
        rw [← compSubst_assoc, ih, hfix]
  | (.app f ts, .var x) :: rest, σ, τ, h, hτ => by
    simp only [unifyEqs] at h
    split at h
    · cases h
    · rename_i hocc
      cases hrec : unifyEqs (applySubstEqs (singleSubst x (.app f ts)) rest) with
      | none => simp [hrec] at h
      | some σ₁ =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have hτx : τ x = applySubst τ (.app f ts) :=
          (hτ (.app f ts, .var x) (List.mem_cons_self ..)).symm
        have hfix : compSubst τ (singleSubst x (.app f ts)) = τ :=
          compSubst_singleSubst_eq_self hτx
        have hτrest : Unifies τ (applySubstEqs (singleSubst x (.app f ts)) rest) := by
          rw [unifies_applySubstEqs_iff, hfix]
          exact fun e he => hτ e (List.mem_cons_of_mem _ he)
        have ih := unifyEqs_strong_mgu _ σ₁ τ hrec hτrest
        rw [← compSubst_assoc, ih, hfix]
  | (.app f ss, .app g ts) :: rest, σ, τ, h, hτ => by
    simp only [unifyEqs] at h
    split at h
    · rename_i hfg
      rcases hfg with ⟨rfl, hlen⟩
      have happ := hτ (.app f ss, .app f ts) (List.mem_cons_self ..)
      simp only [applySubst_app] at happ
      injection happ with _ hmap
      have hzip : Unifies τ (ss.zip ts) := (map_eq_iff_unifies_zip hlen).mp hmap
      have hall : Unifies τ (ss.zip ts ++ rest) := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hzip e h1
        · exact hτ e (List.mem_cons_of_mem _ h2)
      exact unifyEqs_strong_mgu (ss.zip ts ++ rest) σ τ h hall
    · cases h
termination_by eqs _ _ => ((varsEqs eqs).card, sizeEqs eqs)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.left _ _ (varsEqs_elim_left_card_lt (by assumption))
    | exact Prod.Lex.left _ _ (varsEqs_elim_right_card_lt (by assumption))
    | exact Prod.Lex.left _ _ (varsEqs_elim_left_card_lt (by simp [Term.vars_var, *]))
    | exact eqs_measure_lt_of_card_le_size_lt (varsEqs_decompose_card_le _ _ _ _ _)
        (sizeEqs_decompose_lt _ _ _ _ _)
    | exact eqs_measure_lt_of_card_le_size_lt (varsEqs_tail_card_le _ _) (sizeEqs_tail_lt _ _)

/-- **Unification Completeness:** Whenever an equation system admits any unifier `τ`,
`unifyEqs` succeeds and returns `some σ`. -/
theorem unifyEqs_complete {F V : Type} [DecidableEq F] [DecidableEq V] :
    ∀ (eqs : EqSystem F V) (τ : Subst F V), Unifies τ eqs → ∃ σ, unifyEqs eqs = some σ
  | [], _, _ => ⟨idSubst, by rw [unifyEqs]⟩
  | (.var x, .var y) :: rest, τ, hτ => by
    rw [unifyEqs]
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceDIte]
      exact unifyEqs_complete rest τ (fun e he => hτ e (List.mem_cons_of_mem _ he))
    · simp only [hxy, ↓reduceDIte]
      have hτx : τ x = applySubst τ (.var y) := hτ (.var x, .var y) (List.mem_cons_self ..)
      have hfix : compSubst τ (singleSubst x (.var y)) = τ :=
        compSubst_singleSubst_eq_self hτx
      have hτrest : Unifies τ (applySubstEqs (singleSubst x (.var y)) rest) := by
        rw [unifies_applySubstEqs_iff, hfix]
        exact fun e he => hτ e (List.mem_cons_of_mem _ he)
      rcases unifyEqs_complete _ τ hτrest with ⟨σ₁, hσ₁⟩
      exact ⟨compSubst σ₁ (singleSubst x (.var y)), by simp [hσ₁]⟩
  | (.var x, .app f ts) :: rest, τ, hτ => by
    rw [unifyEqs]
    have hτx : τ x = applySubst τ (.app f ts) := hτ (.var x, .app f ts) (List.mem_cons_self ..)
    have hocc : x ∉ (Term.app f ts).vars := by
      intro hx
      have hlt := size_lt_size_applySubst_of_ne_var (σ := τ) hx (by intro h; cases h)
      rw [← hτx] at hlt
      exact Nat.lt_irrefl _ hlt
    simp only [hocc, ↓reduceDIte]
    have hfix : compSubst τ (singleSubst x (.app f ts)) = τ :=
      compSubst_singleSubst_eq_self hτx
    have hτrest : Unifies τ (applySubstEqs (singleSubst x (.app f ts)) rest) := by
      rw [unifies_applySubstEqs_iff, hfix]
      exact fun e he => hτ e (List.mem_cons_of_mem _ he)
    rcases unifyEqs_complete _ τ hτrest with ⟨σ₁, hσ₁⟩
    exact ⟨compSubst σ₁ (singleSubst x (.app f ts)), by simp [hσ₁]⟩
  | (.app f ts, .var x) :: rest, τ, hτ => by
    rw [unifyEqs]
    have hτx : τ x = applySubst τ (.app f ts) :=
      (hτ (.app f ts, .var x) (List.mem_cons_self ..)).symm
    have hocc : x ∉ (Term.app f ts).vars := by
      intro hx
      have hlt := size_lt_size_applySubst_of_ne_var (σ := τ) hx (by intro h; cases h)
      rw [← hτx] at hlt
      exact Nat.lt_irrefl _ hlt
    simp only [hocc, ↓reduceDIte]
    have hfix : compSubst τ (singleSubst x (.app f ts)) = τ :=
      compSubst_singleSubst_eq_self hτx
    have hτrest : Unifies τ (applySubstEqs (singleSubst x (.app f ts)) rest) := by
      rw [unifies_applySubstEqs_iff, hfix]
      exact fun e he => hτ e (List.mem_cons_of_mem _ he)
    rcases unifyEqs_complete _ τ hτrest with ⟨σ₁, hσ₁⟩
    exact ⟨compSubst σ₁ (singleSubst x (.app f ts)), by simp [hσ₁]⟩
  | (.app f ss, .app g ts) :: rest, τ, hτ => by
    rw [unifyEqs]
    have happ := hτ (.app f ss, .app g ts) (List.mem_cons_self ..)
    simp only [applySubst_app] at happ
    injection happ with hfg hmap
    subst hfg
    have hlen : ss.length = ts.length := by
      have h := congrArg List.length hmap
      simpa using h
    have hcond : f = f ∧ ss.length = ts.length := ⟨rfl, hlen⟩
    simp only [hcond]
    have hzip : Unifies τ (ss.zip ts) := (map_eq_iff_unifies_zip hlen).mp hmap
    have hall : Unifies τ (ss.zip ts ++ rest) := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hzip e h1
      · exact hτ e (List.mem_cons_of_mem _ h2)
    exact unifyEqs_complete (ss.zip ts ++ rest) τ hall
termination_by eqs _ _ => ((varsEqs eqs).card, sizeEqs eqs)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.left _ _ (varsEqs_elim_left_card_lt (by assumption))
    | exact Prod.Lex.left _ _ (varsEqs_elim_right_card_lt (by assumption))
    | exact Prod.Lex.left _ _ (varsEqs_elim_left_card_lt (by simp [Term.vars_var, *]))
    | exact eqs_measure_lt_of_card_le_size_lt (varsEqs_decompose_card_le _ _ _ _ _)
        (sizeEqs_decompose_lt _ _ _ _ _)
    | exact eqs_measure_lt_of_card_le_size_lt (varsEqs_tail_card_le _ _) (sizeEqs_tail_lt _ _)

/-- Every unifier produced by `unifyEqs` is idempotent (`compSubst σ σ = σ`). -/
theorem unifyEqs_idempotent {F V : Type} [DecidableEq F] [DecidableEq V]
    {eqs : EqSystem F V} {σ : Subst F V} (h : unifyEqs eqs = some σ) :
    IsIdempotent σ :=
  unifyEqs_strong_mgu eqs σ σ h (unifyEqs_sound eqs σ h)

/-- **First-Order Unification MGU Theorem (Robinson 1965; Martelli–Montanari; Huet 1980 §3):**
`unify s t` succeeds if and only if `s` and `t` are unifiable, and whenever `unify s t = some σ`,
`σ` is an idempotent Most General Unifier satisfying `compSubst τ σ = τ` for every unifier `τ`. -/
theorem huet80_mgu_theorem {F V : Type} [DecidableEq F] [DecidableEq V] (s t : Term F V) :
    ((∃ σ, unify s t = some σ) ↔ (∃ τ, applySubst τ s = applySubst τ t)) ∧
    (∀ σ, unify s t = some σ →
      IsMGU σ s t ∧ IsIdempotent σ ∧
      ∀ τ, applySubst τ s = applySubst τ t → compSubst τ σ = τ) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, unifyEqs_sound [(s, t)] σ hσ (s, t) (List.mem_cons_self ..)⟩
    · rintro ⟨τ, hτ⟩
      exact unifyEqs_complete [(s, t)] τ (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact hτ)
  · intro σ hσ
    have hsound : applySubst σ s = applySubst σ t :=
      unifyEqs_sound [(s, t)] σ hσ (s, t) (List.mem_cons_self ..)
    have hstrong : ∀ τ, applySubst τ s = applySubst τ t → compSubst τ σ = τ := by
      intro τ hτ
      exact unifyEqs_strong_mgu [(s, t)] σ τ hσ (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact hτ)
    refine ⟨⟨hsound, fun τ hτ => ⟨τ, hstrong τ hτ⟩⟩, unifyEqs_idempotent hσ, hstrong⟩

/-! ## Section 5: Term Rewriting Systems, Matching, and Critical Pairs -/

/-- A well-formed rewrite rule `lhs → rhs`: `lhs` is non-variable and every variable occurring
on `rhs` already occurs on `lhs`. -/
structure Rule (F V : Type) [DecidableEq V] where
  -- Left-hand side pattern.
  lhs : Term F V
  -- Right-hand side replacement template.
  rhs : Term F V
  -- Standard TRS condition 1: left-hand side is not a bare variable.
  lhs_not_var : lhs.isVar = false
  -- Standard TRS condition 2: no fresh variables are introduced on the right-hand side.
  vars_subset : rhs.vars ⊆ lhs.vars

/-- Extensionality for `Rule`. -/
theorem Rule.ext {F V : Type} [DecidableEq V] {ρ₁ ρ₂ : Rule F V}
    (hl : ρ₁.lhs = ρ₂.lhs) (hr : ρ₁.rhs = ρ₂.rhs) : ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; cases hl; cases hr; rfl

/-- Computable `DecidableEq` for `Rule`. -/
instance instDecidableEqRule {F V : Type} [DecidableEq F] [DecidableEq V] :
    DecidableEq (Rule F V) := fun ρ₁ ρ₂ =>
  if hl : ρ₁.lhs = ρ₂.lhs then
    if hr : ρ₁.rhs = ρ₂.rhs then isTrue (Rule.ext hl hr)
    else isFalse (fun h => hr (congrArg Rule.rhs h))
  else isFalse (fun h => hl (congrArg Rule.lhs h))

/-- A finite Term Rewriting System (TRS) is a finite list of well-formed rewrite rules. -/
abbrev TRS (F V : Type) [DecidableEq V] : Type := List (Rule F V)

/-- One-step term rewriting relation `s →_R t`: there exists a rule `ρ ∈ R`, a position `p`
of `s`, and a substitution `σ` such that `s|_p = σ(ρ.lhs)` and `t = s[σ(ρ.rhs)]_p`. -/
inductive TRSStep {F V : Type} [DecidableEq V] (R : TRS F V) : ARS (Term F V) where
  | mk (ρ : Rule F V) (hρ : ρ ∈ R) (p : Pos) (σ : Subst F V)
      (s : Term F V) (hat : s.atPos p = some (applySubst σ ρ.lhs)) :
      TRSStep R s (s.replaceAt p (applySubst σ ρ.rhs))

/-- One-step rewriting at the root position `[]`. -/
theorem TRSStep.root {F V : Type} [DecidableEq V] {R : TRS F V}
    {ρ : Rule F V} (hρ : ρ ∈ R) (σ : Subst F V) :
    TRSStep R (applySubst σ ρ.lhs) (applySubst σ ρ.rhs) := by
  simpa using TRSStep.mk ρ hρ [] σ (applySubst σ ρ.lhs) rfl

/-- `TRSStep R` is closed under substitution (`s →_R t ⇒ σ(s) →_R σ(t)`). -/
theorem trsStep_subst {F V : Type} [DecidableEq V] {R : TRS F V}
    {s t : Term F V} (σ : Subst F V) (h : TRSStep R s t) :
    TRSStep R (applySubst σ s) (applySubst σ t) := by
  cases h with
  | mk ρ hρ p τ s hat =>
    have hat' : (applySubst σ s).atPos p = some (applySubst (compSubst σ τ) ρ.lhs) := by
      rw [Term.atPos_applySubst_of_atPos hat, applySubst_comp]
    have hrep : applySubst σ (s.replaceAt p (applySubst τ ρ.rhs)) =
        (applySubst σ s).replaceAt p (applySubst (compSubst σ τ) ρ.rhs) := by
      rw [← Term.replaceAt_applySubst_of_atPos hat, applySubst_comp]
    rw [hrep]
    exact TRSStep.mk ρ hρ p (compSubst σ τ) (applySubst σ s) hat'

/-- `TRSStep R` is closed under context (`u →_R v ⇒ s[u]_p →_R s[v]_p`). -/
theorem trsStep_context {F V : Type} [DecidableEq V] {R : TRS F V}
    {s u v : Term F V} {p : Pos}
    (hat : s.atPos p = some u) (h : TRSStep R u v) :
    TRSStep R s (s.replaceAt p v) := by
  cases h with
  | mk ρ hρ q σ u hq =>
    have hpq : s.atPos (p ++ q) = some (applySubst σ ρ.lhs) := by
      rw [Term.atPos_append, hat]; exact hq
    have hrep : s.replaceAt p (u.replaceAt q (applySubst σ ρ.rhs)) =
        s.replaceAt (p ++ q) (applySubst σ ρ.rhs) :=
      (Term.replaceAt_append hat).symm
    rw [hrep]
    exact TRSStep.mk ρ hρ (p ++ q) σ s hpq

/-- Multi-step rewriting `RedStar (TRSStep R)` is closed under substitution. -/
theorem redStar_trsStep_subst {F V : Type} [DecidableEq V] {R : TRS F V}
    {s t : Term F V} (σ : Subst F V) (h : RedStar (TRSStep R) s t) :
    RedStar (TRSStep R) (applySubst σ s) (applySubst σ t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (trsStep_subst σ hstep)

/-- Multi-step rewriting `RedStar (TRSStep R)` is closed under context. -/
theorem redStar_trsStep_context {F V : Type} [DecidableEq V] {R : TRS F V}
    {s u v : Term F V} {p : Pos}
    (hat : s.atPos p = some u) (h : RedStar (TRSStep R) u v) :
    RedStar (TRSStep R) s (s.replaceAt p v) := by
  induction h with
  | refl =>
    rw [Term.replaceAt_atPos_self hat]
    exact RedStar.refl s
  | @tail y z _ hstep ih =>
    have haty : (s.replaceAt p y).atPos p = some y := Term.atPos_replaceAt_self hat
    have hstep' : TRSStep R (s.replaceAt p y) ((s.replaceAt p y).replaceAt p z) :=
      trsStep_context haty hstep
    rw [Term.replaceAt_replaceAt_self] at hstep'
    exact RedStar.tail ih hstep'

/-- Multi-step rewriting lifts across an argument list when each argument reduces. -/
theorem redStar_trsStep_app_args {F V : Type} [DecidableEq V] {R : TRS F V}
    (f : F) : ∀ (ss ts : List (Term F V)), ss.length = ts.length →
      (∀ i (h1 : i < ss.length) (h2 : i < ts.length), RedStar (TRSStep R) ss[i] ts[i]) →
      RedStar (TRSStep R) (.app f ss) (.app f ts) := by
  intro ss ts hlen hargs
  suffices ∀ (k : Nat) (hk : k ≤ ss.length),
      RedStar (TRSStep R) (.app f ss) (.app f (ts.take k ++ ss.drop k)) by
    have h := this ss.length (Nat.le_refl _)
    rw [List.drop_length, List.append_nil, hlen, List.take_length] at h
    exact h
  intro k hk
  induction k with
  | zero =>
    simp [RedStar.refl]
  | succ k' ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have hk's : k' < ss.length := Nat.lt_of_succ_le hk
    have hk't : k' < ts.length := hlen ▸ hk's
    let cur := ts.take k' ++ ss.drop k'
    have hlen_take : (ts.take k').length = k' := List.length_take_of_le (Nat.le_of_lt hk't)
    have hget : cur[k']? = some ss[k'] := by
      dsimp only [cur]
      rw [List.getElem?_append_right (by omega), hlen_take, Nat.sub_self, List.getElem?_drop,
        Nat.add_zero, List.getElem?_eq_getElem hk's]
    have hat : (Term.app f cur).atPos [k'] = some ss[k'] := by
      simp [Term.atPos, hget]
    have hstep := redStar_trsStep_context hat (hargs k' hk's hk't)
    have hrep_eq : (Term.app f cur).replaceAt [k'] ts[k'] =
        Term.app f (ts.take (k' + 1) ++ ss.drop (k' + 1)) := by
      simp only [Term.replaceAt_app_cons]
      congr 1
      apply List.ext_getElem?
      intro j
      by_cases hj : j = k'
      · rw [hj, Term.getElem?_replaceAtList_eq, hget]
        simp only [Option.map_some, Term.replaceAt_nil]
        have hlen1 : (ts.take (k' + 1)).length = k' + 1 :=
          List.length_take_of_le (Nat.succ_le_of_lt hk't)
        rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem hk't]
      · rw [Term.getElem?_replaceAtList_ne _ (Ne.symm hj)]
        by_cases hlt : j < k'
        · have h1 : j < (ts.take k').length := by omega
          have h2 : j < (ts.take (k' + 1)).length := by
            rw [List.length_take_of_le (Nat.succ_le_of_lt hk't)]; omega
          simp only [cur, List.getElem?_append_left h1, List.getElem?_append_left h2,
            List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt (Nat.lt_succ_of_lt hlt)]
        · have hgt : k' + 1 ≤ j := by omega
          have hlen1 : (ts.take (k' + 1)).length = k' + 1 :=
            List.length_take_of_le (Nat.succ_le_of_lt hk't)
          simp only [cur, List.getElem?_append_right (by omega : (ts.take k').length ≤ j),
            List.getElem?_append_right (by omega : (ts.take (k' + 1)).length ≤ j),
            hlen_take, hlen1, List.getElem?_drop]
          congr 1; omega
    rw [hrep_eq] at hstep
    exact RedStar.trans hprev hstep

/-- Pointwise substitution reduction: if `σ v →*_R τ v` for every `v ∈ t.vars`, then
`applySubst σ t →*_R applySubst τ t`. -/
theorem redStar_trsStep_subst_pointwise {F V : Type} [DecidableEq V] {R : TRS F V}
    {σ τ : Subst F V} {t : Term F V}
    (h : ∀ v ∈ t.vars, RedStar (TRSStep R) (σ v) (τ v)) :
    RedStar (TRSStep R) (applySubst σ t) (applySubst τ t) := by
  induction t using Term.ind with
  | hvar v =>
    exact h v (by simp [Term.vars_var])
  | happ f args ih =>
    simp only [applySubst_app]
    apply redStar_trsStep_app_args f _ _ (by simp)
    intro i h1 h2
    simp only [List.length_map] at h1
    simp only [List.getElem_map]
    exact ih args[i] (List.getElem_mem h1)
      (fun v hv => h v (Term.mem_vars_app_iff.mpr ⟨args[i], List.getElem_mem h1, hv⟩))

/-- Joinability under `TRSStep R` is closed under substitution. -/
theorem joinable_trsStep_subst {F V : Type} [DecidableEq V] {R : TRS F V}
    {s t : Term F V} (σ : Subst F V) (h : Joinable (TRSStep R) s t) :
    Joinable (TRSStep R) (applySubst σ s) (applySubst σ t) :=
  let ⟨w, hs, ht⟩ := h
  ⟨applySubst σ w, redStar_trsStep_subst σ hs, redStar_trsStep_subst σ ht⟩

/-- Joinability under `TRSStep R` is closed under context. -/
theorem joinable_trsStep_context {F V : Type} [DecidableEq V] {R : TRS F V}
    {s u v : Term F V} {p : Pos}
    (hs : (s.atPos p).isSome) (h : Joinable (TRSStep R) u v) :
    Joinable (TRSStep R) (s.replaceAt p u) (s.replaceAt p v) := by
  rcases Option.isSome_iff_exists.mp hs with ⟨a, ha⟩
  rcases h with ⟨w, hu, hv⟩
  refine ⟨s.replaceAt p w, ?_, ?_⟩
  · have h1 := redStar_trsStep_context (Term.atPos_replaceAt_self (r := u) ha) hu
    rwa [Term.replaceAt_replaceAt_self] at h1
  · have h2 := redStar_trsStep_context (Term.atPos_replaceAt_self (r := v) ha) hv
    rwa [Term.replaceAt_replaceAt_self] at h2

/-! ### Computable One-Sided Pattern Matching and Generic TRS StepFinder -/

/-- Total LHS syntactic size of a matching equation list (strictly decreases in `matchEqs`). -/
def sizeLHS {F V : Type} : EqSystem F V → Nat
  | [] => 0
  | (p, _) :: rest => p.size + sizeLHS rest

/-- `sizeLHS` distributes over list append. -/
theorem sizeLHS_append {F V : Type} (e₁ e₂ : EqSystem F V) :
    sizeLHS (e₁ ++ e₂) = sizeLHS e₁ + sizeLHS e₂ := by
  induction e₁ with
  | nil => simp [sizeLHS]
  | cons e rest ih =>
    rcases e with ⟨p, _⟩
    simp [sizeLHS, ih, Nat.add_assoc]

/-- `sizeLHS (ps.zip us) ≤ Term.sizeList ps`. -/
theorem sizeLHS_zip_le {F V : Type} (ps us : List (Term F V)) :
    sizeLHS (ps.zip us) ≤ Term.sizeList ps := by
  induction ps generalizing us with
  | nil => simp [List.zip, sizeLHS, Term.sizeList]
  | cons p ps ih =>
    cases us with
    | nil => simp [List.zip, sizeLHS, Term.sizeList]
    | cons u us =>
      simp only [List.zip_cons_cons, sizeLHS, Term.sizeList]
      have := ih us
      omega

/-- Convert a finite variable-binding association list into a total substitution. -/
def envToSubst {F V : Type} [DecidableEq V] (env : List (V × Term F V)) : Subst F V :=
  fun v => (env.lookup v).getD (.var v)

/-- Predicate stating that substitution `σ` agrees with all bindings in `env`. -/
def EnvAgrees {F V : Type} [DecidableEq V] (env : List (V × Term F V)) (σ : Subst F V) : Prop :=
  ∀ v u, env.lookup v = some u → σ v = u

/-- Constructive one-sided pattern matching over an equation list and partial binding environment. -/
def matchEqs {F V : Type} [DecidableEq F] [DecidableEq V] :
    EqSystem F V → List (V × Term F V) → Option (List (V × Term F V))
  | [], env => some env
  | (.var v, u) :: rest, env =>
    match env.lookup v with
    | none => matchEqs rest ((v, u) :: env)
    | some u' => if u' = u then matchEqs rest env else none
  | (.app f ps, .app g us) :: rest, env =>
    if f = g ∧ ps.length = us.length then
      matchEqs (ps.zip us ++ rest) env
    else
      none
  | (.app _ _, .var _) :: _, _ => none
termination_by eqs _ => sizeLHS eqs
decreasing_by
  · simp only [sizeLHS, Term.size]; omega
  · simp only [sizeLHS, Term.size]; omega
  · rw [sizeLHS_append]
    simp only [sizeLHS, Term.size]
    have := sizeLHS_zip_le ps us
    omega

/-- Soundness of `matchEqs`: the resulting environment agrees with its `envToSubst`, preserves
prior bindings, and matches every equation. -/
theorem matchEqs_sound {F V : Type} [DecidableEq F] [DecidableEq V] :
    ∀ (eqs : EqSystem F V) (env env' : List (V × Term F V)),
      matchEqs eqs env = some env' →
      EnvAgrees env (envToSubst env') ∧
      ∀ e ∈ eqs, applySubst (envToSubst env') e.1 = e.2
  | [], env, env', h => by
    simp only [matchEqs, Option.some.injEq] at h
    subst h
    refine ⟨fun v u hlu => by simp [envToSubst, hlu], fun _ he => by cases he⟩
  | (.var v, u) :: rest, env, env', h => by
    simp only [matchEqs] at h
    cases hlu : env.lookup v with
    | none =>
      simp only [hlu] at h
      rcases matchEqs_sound rest ((v, u) :: env) env' h with ⟨hag, hrest⟩
      refine ⟨?_, ?_⟩
      · intro w x hlw
        have hne : w ≠ v := fun heq => by rw [heq, hlu] at hlw; cases hlw
        apply hag w x
        have hbeq : (w == v) = false := beq_eq_false_iff_ne.mpr hne
        simp [List.lookup, hbeq, hlw]
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hag v u (by simp [List.lookup])
        · exact hrest e hmem
    | some u' =>
      simp only [hlu] at h
      split at h
      · rename_i hu'
        subst hu'
        rcases matchEqs_sound rest env env' h with ⟨hag, hrest⟩
        refine ⟨hag, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hag v u' hlu
        · exact hrest e hmem
      · cases h
  | (.app f ps, .app g us) :: rest, env, env', h => by
    simp only [matchEqs] at h
    split at h
    · rename_i hfg
      rcases hfg with ⟨rfl, hlen⟩
      rcases matchEqs_sound (ps.zip us ++ rest) env env' h with ⟨hag, hall⟩
      refine ⟨hag, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · simp only [applySubst_app]
        congr 1
        have hzip : ∀ (l₁ l₂ : List (Term F V)), l₁.length = l₂.length →
            (∀ p ∈ l₁.zip l₂, applySubst (envToSubst env') p.1 = p.2) →
            l₁.map (applySubst (envToSubst env')) = l₂ := by
          intro l₁
          induction l₁ with
          | nil =>
            intro l₂ hl _; cases l₂ <;> simp_all
          | cons a as ihl =>
            intro l₂ hl hz
            cases l₂ with
            | nil => simp at hl
            | cons b bs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
              simp only [List.map_cons, List.cons.injEq]
              exact ⟨hz (a, b) (List.mem_cons_self ..),
                ihl bs hl (fun p hp => hz p (List.mem_cons_of_mem _ hp))⟩
        exact hzip ps us hlen (fun p hp => hall p (List.mem_append_left _ hp))
      · exact hall e (List.mem_append_right _ hmem)
    · cases h
  | (.app _ _, .var _) :: _, _, _, h => by simp [matchEqs] at h
termination_by eqs _ _ _ => sizeLHS eqs
decreasing_by
  · simp only [sizeLHS, Term.size]; omega
  · simp only [sizeLHS, Term.size]; omega
  · rw [sizeLHS_append]; simp only [sizeLHS, Term.size]
    have := sizeLHS_zip_le ps us; omega

/-- Completeness of `matchEqs`: if some substitution `σ` agrees with `env` and matches every
equation in `eqs`, then `matchEqs eqs env` succeeds. -/
theorem matchEqs_complete {F V : Type} [DecidableEq F] [DecidableEq V] :
    ∀ (eqs : EqSystem F V) (env : List (V × Term F V)) (σ : Subst F V),
      EnvAgrees env σ → (∀ e ∈ eqs, applySubst σ e.1 = e.2) →
      ∃ env', matchEqs eqs env = some env'
  | [], env, _, _, _ => ⟨env, by rw [matchEqs]⟩
  | (.var v, u) :: rest, env, σ, hag, hmatch => by
    have hv : σ v = u := hmatch (.var v, u) (List.mem_cons_self ..)
    rw [matchEqs]
    cases hlu : env.lookup v with
    | none =>
      have hag' : EnvAgrees ((v, u) :: env) σ := by
        intro w x hlw
        simp only [List.lookup] at hlw
        by_cases hwv : w = v
        · subst hwv
          simp only [beq_self_eq_true, Option.some.injEq] at hlw
          subst hlw; exact hv
        · have hbeq : (w == v) = false := beq_eq_false_iff_ne.mpr hwv
          simp only [hbeq] at hlw
          exact hag w x hlw
      exact matchEqs_complete rest ((v, u) :: env) σ hag'
        (fun e he => hmatch e (List.mem_cons_of_mem _ he))
    | some u' =>
      have hu' : u' = u := (hag v u' hlu).symm.trans hv
      simp only [hu', ↓reduceIte]
      exact matchEqs_complete rest env σ hag
        (fun e he => hmatch e (List.mem_cons_of_mem _ he))
  | (.app f ps, .app g us) :: rest, env, σ, hag, hmatch => by
    have happ := hmatch (.app f ps, .app g us) (List.mem_cons_self ..)
    simp only [applySubst_app] at happ
    injection happ with hfg hmap
    subst hfg
    have hlen : ps.length = us.length := by
      have h := congrArg List.length hmap; simpa using h
    simp only [matchEqs, hlen, and_self, ↓reduceIte]
    have hzip : ∀ (l₁ l₂ : List (Term F V)), l₁.map (applySubst σ) = l₂ →
        ∀ p ∈ l₁.zip l₂, applySubst σ p.1 = p.2 := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ _ p hp; cases hp
      | cons a as ihl =>
        intro l₂ hm p hp
        cases l₂ with
        | nil => simp at hm
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hm
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact hm.1
          · exact ihl bs hm.2 p hmem
    have hall : ∀ e ∈ ps.zip us ++ rest, applySubst σ e.1 = e.2 := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hzip ps us hmap e h1
      · exact hmatch e (List.mem_cons_of_mem _ h2)
    exact matchEqs_complete (ps.zip us ++ rest) env σ hag hall
  | (.app f ps, .var v) :: _, _, σ, _, hmatch => by
    have h := hmatch (.app f ps, .var v) (List.mem_cons_self ..)
    simp only [applySubst_app] at h
    cases h
termination_by eqs _ _ _ _ => sizeLHS eqs
decreasing_by
  · simp only [sizeLHS, Term.size]; omega
  · simp only [sizeLHS, Term.size]; omega
  · rw [sizeLHS_append]; simp only [sizeLHS, Term.size]
    have := sizeLHS_zip_le ps us; omega

/-- Constructive one-sided pattern matching `matchTerm pat subj`: returns `some σ` with
`applySubst σ pat = subj` iff `subj` is an instance of `pat`. -/
def matchTerm {F V : Type} [DecidableEq F] [DecidableEq V]
    (pat subj : Term F V) : Option (Subst F V) :=
  (matchEqs [(pat, subj)] []).map envToSubst

/-- Soundness of `matchTerm`. -/
theorem matchTerm_sound {F V : Type} [DecidableEq F] [DecidableEq V]
    {pat subj : Term F V} {σ : Subst F V} (h : matchTerm pat subj = some σ) :
    applySubst σ pat = subj := by
  unfold matchTerm at h
  cases hrec : matchEqs [(pat, subj)] [] with
  | none => simp [hrec] at h
  | some env =>
    simp only [hrec, Option.map_some, Option.some.injEq] at h
    subst h
    exact (matchEqs_sound [(pat, subj)] [] env hrec).2 (pat, subj) (List.mem_cons_self ..)

/-- Completeness of `matchTerm`. -/
theorem matchTerm_complete {F V : Type} [DecidableEq F] [DecidableEq V]
    {pat subj : Term F V} {σ : Subst F V} (h : applySubst σ pat = subj) :
    ∃ τ, matchTerm pat subj = some τ := by
  have ⟨env, henv⟩ := matchEqs_complete [(pat, subj)] [] σ
    (fun _ _ hlu => by simp at hlu)
    (fun e he => by simp only [List.mem_singleton] at he; subst he; exact h)
  exact ⟨envToSubst env, by simp [matchTerm, henv]⟩

/-- Try applying any rule in `rules` at position `p` of term `s`. -/
def trsStepAtPos {F V : Type} [DecidableEq F] [DecidableEq V]
    (s : Term F V) (p : Pos) : List (Rule F V) → Option (Term F V)
  | [] => none
  | ρ :: rs =>
    match s.atPos p with
    | none => none
    | some sub =>
      match matchTerm ρ.lhs sub with
      | some σ => some (s.replaceAt p (applySubst σ ρ.rhs))
      | none => trsStepAtPos s p rs

/-- Soundness of `trsStepAtPos`. -/
theorem trsStepAtPos_sound {F V : Type} [DecidableEq F] [DecidableEq V]
    {R : TRS F V} {s t : Term F V} {p : Pos} :
    ∀ {rs : List (Rule F V)}, (∀ ρ ∈ rs, ρ ∈ R) →
      trsStepAtPos s p rs = some t → TRSStep R s t
  | [], _, h => by simp [trsStepAtPos] at h
  | ρ :: rs, hsub, h => by
    simp only [trsStepAtPos] at h
    cases hat : s.atPos p with
    | none => simp [hat] at h
    | some sub =>
      simp only [hat] at h
      cases hm : matchTerm ρ.lhs sub with
      | some σ =>
        simp only [hm, Option.some.injEq] at h
        subst h
        have hEq := matchTerm_sound hm
        rw [← hEq] at hat
        exact TRSStep.mk ρ (hsub ρ (List.mem_cons_self ..)) p σ s hat
      | none =>
        simp only [hm] at h
        exact trsStepAtPos_sound (fun r hr => hsub r (List.mem_cons_of_mem _ hr)) h

/-- Completeness of `trsStepAtPos`: returning `none` rules out every rule in `rs` at `p`. -/
theorem trsStepAtPos_none {F V : Type} [DecidableEq F] [DecidableEq V]
    {s : Term F V} {p : Pos} :
    ∀ {rs : List (Rule F V)}, trsStepAtPos s p rs = none →
      ∀ ρ ∈ rs, ∀ σ, s.atPos p ≠ some (applySubst σ ρ.lhs)
  | [], _, _, hmem, _, _ => by cases hmem
  | ρ :: rs, h, ρ', hmem, σ, hat => by
    simp only [trsStepAtPos, hat] at h
    rcases List.mem_cons.mp hmem with hEq | htail
    · subst hEq
      rcases matchTerm_complete (σ := σ) (pat := ρ'.lhs) (subj := applySubst σ ρ'.lhs) rfl with
        ⟨τ, hτ⟩
      simp [hτ] at h
    · cases hm : matchTerm ρ.lhs (applySubst σ ρ'.lhs) with
      | some _ => simp [hm] at h
      | none =>
        simp only [hm] at h
        exact trsStepAtPos_none h ρ' htail σ hat

/-- Search a list of positions for any applicable `R`-redex in `s`. -/
def trsStepOverPositions {F V : Type} [DecidableEq F] [DecidableEq V]
    (R : TRS F V) (s : Term F V) : List Pos → Option (Term F V)
  | [] => none
  | p :: ps =>
    match trsStepAtPos s p R with
    | some t => some t
    | none => trsStepOverPositions R s ps

/-- Soundness of `trsStepOverPositions`. -/
theorem trsStepOverPositions_sound {F V : Type} [DecidableEq F] [DecidableEq V]
    {R : TRS F V} {s t : Term F V} :
    ∀ {ps : List Pos}, trsStepOverPositions R s ps = some t → TRSStep R s t
  | [], h => by simp [trsStepOverPositions] at h
  | p :: ps, h => by
    simp only [trsStepOverPositions] at h
    cases hp : trsStepAtPos s p R with
    | some t' =>
      simp only [hp, Option.some.injEq] at h
      subst h
      exact trsStepAtPos_sound (fun _ hr => hr) hp
    | none =>
      simp only [hp] at h
      exact trsStepOverPositions_sound h

/-- Completeness of `trsStepOverPositions`: returning `none` certifies no redex at any `p ∈ ps`. -/
theorem trsStepOverPositions_none {F V : Type} [DecidableEq F] [DecidableEq V]
    {R : TRS F V} {s : Term F V} :
    ∀ {ps : List Pos}, trsStepOverPositions R s ps = none →
      ∀ p ∈ ps, ∀ ρ ∈ R, ∀ σ, s.atPos p ≠ some (applySubst σ ρ.lhs)
  | [], _, _, hmem, _, _, _, _ => by cases hmem
  | p :: ps, h, p', hmem, ρ, hρ, σ, hat => by
    simp only [trsStepOverPositions] at h
    cases hp : trsStepAtPos s p R with
    | some _ => simp [hp] at h
    | none =>
      simp only [hp] at h
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact trsStepAtPos_none hp ρ hρ σ hat
      · exact trsStepOverPositions_none h p' htail ρ hρ σ hat

/-- Generic computable one-step redex finder for ANY finite TRS `R`. -/
def trsStepFinder {F V : Type} [DecidableEq F] [DecidableEq V]
    (R : TRS F V) : StepFinder (TRSStep R) where
  step s := trsStepOverPositions R s s.positions
  step_sound _ _ h := trsStepOverPositions_sound h
  step_complete s h t hstep := by
    cases hstep with
    | mk ρ hρ p σ _ hat =>
      have hp : p ∈ s.positions := Term.mem_positions_iff.mpr (by simp [hat])
      exact trsStepOverPositions_none h p hp ρ hρ σ hat

/-! ### Concrete Overlaps and Critical Pairs -/

/-- Semantic definition of a critical pair `(cp₁, cp₂)` of a TRS `R`: arises from a nontrivial
non-variable overlap between rule `R[i]` (renamed left) at position `q ∈ R[i].lhs.nonVarPositions`
and rule `R[j]` (renamed right) via MGU `μ`. -/
def IsCriticalPair {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    (R : TRS F V) (cp₁ cp₂ : Term F V) : Prop :=
  ∃ (i j : Nat) (hi : i < R.length) (hj : j < R.length) (q : Pos) (sub : Term F V)
    (μ : Subst F V),
    (i ≠ j ∨ q ≠ []) ∧
    q ∈ R[i].lhs.nonVarPositions ∧
    R[i].lhs.atPos q = some sub ∧
    unify (mapVars VarSplit.toLeft sub) (mapVars VarSplit.toRight R[j].lhs) = some μ ∧
    cp₁ = applySubst μ ((mapVars VarSplit.toLeft R[i].lhs).replaceAt q
      (mapVars VarSplit.toRight R[j].rhs)) ∧
    cp₂ = applySubst μ (mapVars VarSplit.toLeft R[i].rhs)

/-- Structured witness record for a critical pair of a TRS `R`. -/
structure CriticalPair {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    (R : TRS F V) where
  -- Index of the outer rule in `R`.
  outerIdx : Nat
  -- Index of the inner rule in `R`.
  innerIdx : Nat
  -- Bounds proof for `outerIdx`.
  hOuter : outerIdx < R.length
  -- Bounds proof for `innerIdx`.
  hInner : innerIdx < R.length
  -- Non-variable overlap position inside `R[outerIdx].lhs`.
  pos : Pos
  -- Nontriviality: excludes root self-overlap.
  nontrivial : outerIdx ≠ innerIdx ∨ pos ≠ []
  -- `pos` is a non-variable position of the outer LHS.
  hPos : pos ∈ R[outerIdx].lhs.nonVarPositions
  -- Subterm at `pos` inside the outer LHS.
  sub : Term F V
  -- Witness that `R[outerIdx].lhs.atPos pos = some sub`.
  hSub : R[outerIdx].lhs.atPos pos = some sub
  -- MGU unifying renamed `sub` and renamed inner LHS.
  mgu : Subst F V
  -- Unification equation certifying `mgu`.
  hMgu : unify (mapVars VarSplit.toLeft sub) (mapVars VarSplit.toRight R[innerIdx].lhs) = some mgu

/-- Left (inner-overlap) term of a `CriticalPair` witness. -/
def CriticalPair.left {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    {R : TRS F V} (cp : CriticalPair R) : Term F V :=
  applySubst cp.mgu
    ((mapVars VarSplit.toLeft (R[cp.outerIdx]'cp.hOuter).lhs).replaceAt cp.pos
      (mapVars VarSplit.toRight (R[cp.innerIdx]'cp.hInner).rhs))

/-- Right (outer-rule) term of a `CriticalPair` witness. -/
def CriticalPair.right {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    {R : TRS F V} (cp : CriticalPair R) : Term F V :=
  applySubst cp.mgu (mapVars VarSplit.toLeft (R[cp.outerIdx]'cp.hOuter).rhs)

/-- Computable finite enumeration of all critical pairs of a finite TRS `R`. -/
def computeCriticalPairs {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    (R : TRS F V) : List (Term F V × Term F V) :=
  (List.finRange R.length).flatMap fun i =>
    let ρ₁ := R[i.1]
    (List.finRange R.length).flatMap fun j =>
      let ρ₂ := R[j.1]
      ρ₁.lhs.nonVarPositions.flatMap fun q =>
        if i.1 = j.1 ∧ q = [] then
          []
        else
          match ρ₁.lhs.atPos q with
          | none => []
          | some sub =>
            match unify (mapVars VarSplit.toLeft sub) (mapVars VarSplit.toRight ρ₂.lhs) with
            | none => []
            | some μ =>
              [(applySubst μ ((mapVars VarSplit.toLeft ρ₁.lhs).replaceAt q
                  (mapVars VarSplit.toRight ρ₂.rhs)),
                applySubst μ (mapVars VarSplit.toLeft ρ₁.rhs))]

/-- Exact membership characterization: `computeCriticalPairs R` enumerates precisely all
critical pairs satisfying `IsCriticalPair R`. -/
theorem mem_computeCriticalPairs_iff {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    {R : TRS F V} {cp₁ cp₂ : Term F V} :
    (cp₁, cp₂) ∈ computeCriticalPairs R ↔ IsCriticalPair R cp₁ cp₂ := by
  unfold computeCriticalPairs IsCriticalPair
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, q, hq, hmem⟩
    split at hmem
    · cases hmem
    · rename_i hnt
      have hnt' : i.1 ≠ j.1 ∨ q ≠ [] := by
        by_cases hij : i.1 = j.1
        · exact Or.inr (fun hq0 => hnt ⟨hij, hq0⟩)
        · exact Or.inl hij
      cases hat : R[i.1].lhs.atPos q with
      | none => simp [hat] at hmem
      | some sub =>
        simp only [hat] at hmem
        cases hu : unify (mapVars VarSplit.toLeft sub) (mapVars VarSplit.toRight R[j.1].lhs) with
        | none => simp [hu] at hmem
        | some μ =>
          simp only [hu, List.mem_singleton, Prod.mk.injEq] at hmem
          exact ⟨i.1, j.1, i.2, j.2, q, sub, μ, hnt', hq, hat, hu, hmem.1, hmem.2⟩
  · rintro ⟨i, j, hi, hj, q, sub, μ, hnt, hq, hat, hu, rfl, rfl⟩
    refine ⟨⟨i, hi⟩, ⟨j, hj⟩, q, hq, ?_⟩
    have hnot : ¬ (i = j ∧ q = []) := by
      rintro ⟨rfl, rfl⟩
      rcases hnt with hne | hne <;> exact hne rfl
    simp [hnot, hat, hu]

/-- Every critical pair `(cp₁, cp₂)` is a genuine one-step divergence peak from the unified
overlap term `applySubst μ (mapVars VarSplit.toLeft R[i].lhs)`. -/
theorem trsStep_of_criticalPair {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
    {R : TRS F V} {cp₁ cp₂ : Term F V} (hcp : IsCriticalPair R cp₁ cp₂) :
    ∃ s, TRSStep R s cp₁ ∧ TRSStep R s cp₂ := by
  rcases hcp with ⟨i, j, hi, hj, q, sub, μ, _, _, hat, hu, rfl, rfl⟩
  let s := applySubst μ (mapVars VarSplit.toLeft R[i].lhs)
  refine ⟨s, ?_, ?_⟩
  · have hmgu : applySubst μ (mapVars VarSplit.toLeft sub) =
        applySubst μ (mapVars VarSplit.toRight R[j].lhs) :=
      ((huet80_mgu_theorem _ _).2 μ hu).1.1
    have hat_l : (mapVars VarSplit.toLeft R[i].lhs).atPos q =
        some (mapVars VarSplit.toLeft sub) := by
      rw [Term.atPos_mapVars, hat]; rfl
    have hat_s : s.atPos q = some (applySubst (fun v => μ (VarSplit.toRight v)) R[j].lhs) := by
      dsimp only [s]
      rw [Term.atPos_applySubst_of_atPos hat_l, hmgu, applySubst_mapVars]
    have hrep : s.replaceAt q (applySubst (fun v => μ (VarSplit.toRight v)) R[j].rhs) =
        applySubst μ ((mapVars VarSplit.toLeft R[i].lhs).replaceAt q
          (mapVars VarSplit.toRight R[j].rhs)) := by
      dsimp only [s]
      rw [← applySubst_mapVars μ VarSplit.toRight R[j].rhs,
        Term.replaceAt_applySubst_of_atPos hat_l]
    rw [← hrep]
    exact TRSStep.mk R[j] (List.getElem_mem hj) q (fun v => μ (VarSplit.toRight v)) s hat_s
  · have hs_eq : s = applySubst (fun v => μ (VarSplit.toLeft v)) R[i].lhs := by
      dsimp only [s]; rw [applySubst_mapVars]
    have hr_eq : applySubst μ (mapVars VarSplit.toLeft R[i].rhs) =
        applySubst (fun v => μ (VarSplit.toLeft v)) R[i].rhs :=
      applySubst_mapVars μ VarSplit.toLeft R[i].rhs
    rw [hs_eq, hr_eq]
    exact TRSStep.root (List.getElem_mem hi) (fun v => μ (VarSplit.toLeft v))

end PNP.Huet80TermUnificationCriticalPairCore
