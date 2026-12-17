/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore

/-!
# Saito–Hirokawa (FSCD 2024) Module 1: First-Order Terms, Algebras, and Semantic Labeling

This module builds the zero-Mathlib term-rewriting and semantic-labeling core of Teppei Saito and
Nao Hirokawa, *"Simulating Dependency Pairs by Semantic Labeling"* (*9th International Conference
on Formal Structures for Computation and Deduction (FSCD 2024)*, LIPIcs Vol. 299, Art. 13,
pp. 13:1–13:20, `doi:10.4230/LIPIcs.FSCD.2024.13`), over `PNP.Huet80AbstractRewritingCore`:

1. **List Relations & Permutation Splits:** Pointwise `ListRel`, four-way multiset splitting
   (`perm_four_way_split`), and witness-list extraction (`exists_pairList_of_forall_exists`).
2. **First-Order Terms, Contexts, Substitutions, & Arity Discipline (§2):** `Term F V`, `Ctx F V`,
   `Subst F V`, `Term.WellArity`, `Term.HasFun`, `Subterm`, and `StrictSubterm`.
3. **Term Rewrite Systems, Relative Termination, & Proposition 3 (§2):** `Rule`, `TRS`, `Step`,
   `StepWF`, `RelStep`, `RelStepWF`, `TerminatingWF`, `RelTerminatingWF`, Geser's union lemma
   (`noetherian_union_iff`), `OrderPair`, `ReductionPair`, `MonotoneReductionPair`,
   `MonotoneReductionPairWF`, and **Proposition 3** (`proposition3_relTerminating_iff`,
   `proposition3_relTerminatingWF_iff`).
4. **Ordered Algebras (§2):** Weakly monotone ordered algebras (`OrderedAlgebra`), term evaluation
   `eval`, induced relations `(algGe, algGt)`, and `orderedAlgebra_reductionPair`.
5. **Semantic Labeling for Relative Termination (§3 & Appendix A):** `Labeling`, `LabSym`,
   `labTerm`, `unlabTerm`, `labelTRS`, repaired decreasing-rule TRS `decRulesRel` (`Dec'(≳)`,
   restricting decreasing rules to symbols with `|L_f| > 1` so constructor self-loops are excluded)
   plus literal `decRulesLiteral`, **Lemma 50** (`lemma50_lab_subst`), **Lemma 51**
   (`lemma51_lab_step_R`), **Lemma 52** (`lemma52_lab_step_S`), and **Theorem 7**
   (`theorem7_geser_semantic_labeling`).
-/

set_option autoImplicit false

namespace PNP.SaitoHirokawa24TermsAndSemLabCore

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: List Relations and Permutation Splitting -/

/-- Pointwise lifting of a binary relation `R : α → β → Prop` to lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- Reflexivity of `ListRel R` when `R` is reflexive. -/
theorem ListRel.refl {α : Type} {R : α → α → Prop} (hrefl : ∀ x, R x x) :
    ∀ xs : List α, ListRel R xs xs
  | [] => .nil
  | x :: xs => .cons (hrefl x) (ListRel.refl hrefl xs)

/-- Append preserves `ListRel`. -/
theorem ListRel.append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : ListRel R xs₁ ys₁) (h2 : ListRel R xs₂ ys₂) :
    ListRel R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

/-- `ListRel` for a single changed element inside a list context. -/
theorem ListRel.of_middle {α : Type} {R : α → α → Prop} (hrefl : ∀ x, R x x)
    (l r : List α) {a b : α} (hab : R a b) :
    ListRel R (l ++ a :: r) (l ++ b :: r) :=
  ListRel.append (ListRel.refl hrefl l) (.cons hab (ListRel.refl hrefl r))

/-- Related lists have equal lengths. -/
theorem ListRel.length_eq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Extracting an element `a ∈ xs` yields a permutation `xs.Perm (a :: xs')`. -/
theorem perm_cons_of_mem {α : Type} {a : α} {xs : List α} (h : a ∈ xs) :
    ∃ xs', xs.Perm (a :: xs') := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact ⟨xs, List.Perm.refl _⟩
    | tail _ hmem =>
      rcases ih hmem with ⟨xs', hperm⟩
      exact ⟨x :: xs', (hperm.cons x).trans (List.Perm.swap a x xs')⟩

/-- Four-way list splitting across `(ps₁.map snd ++ ys₁).Perm (ps₂.map fst ++ xs₂)`. -/
theorem perm_four_way_split {α β γ : Type}
    (ps₁ : List (α × β)) (ys₁ : List β) (ps₂ : List (β × γ)) (xs₂ : List β)
    (hperm : (ps₁.map Prod.snd ++ ys₁).Perm (ps₂.map Prod.fst ++ xs₂)) :
    ∃ (ps₁₂ : List (α × β × γ)) (ps₁B : List (α × β)) (ps₂B : List (β × γ)) (ys₁B : List β),
      ps₁.Perm (ps₁₂.map (fun t => (t.1, t.2.1)) ++ ps₁B) ∧
      ps₂.Perm (ps₁₂.map (fun t => (t.2.1, t.2.2)) ++ ps₂B) ∧
      ys₁.Perm (ps₂B.map Prod.fst ++ ys₁B) ∧
      xs₂.Perm (ps₁B.map Prod.snd ++ ys₁B) := by
  induction ps₁ generalizing ps₂ xs₂ with
  | nil =>
    exact ⟨[], [], ps₂, xs₂, .refl _, .refl _, hperm, .refl _⟩
  | cons ab ps₁' ih =>
    rcases ab with ⟨a, b⟩
    have hb_mem : b ∈ ps₂.map Prod.fst ++ xs₂ := hperm.mem_iff.mp (by simp)
    rw [List.mem_append] at hb_mem
    rcases hb_mem with hb_ps₂ | hb_xs₂
    · rw [List.mem_map] at hb_ps₂
      rcases hb_ps₂ with ⟨⟨b', c⟩, hbc_mem, hbb'⟩
      dsimp at hbb'
      cases hbb'
      rcases perm_cons_of_mem hbc_mem with ⟨ps₂', hps₂_perm⟩
      have hperm' : (b :: (ps₁'.map Prod.snd ++ ys₁)).Perm
          (b :: (ps₂'.map Prod.fst ++ xs₂)) := by
        refine hperm.trans ?_
        have hm := (hps₂_perm.map Prod.fst).append (List.Perm.refl xs₂)
        simpa using hm
      rcases ih ps₂' xs₂ hperm'.cons_inv with ⟨ps₁₂, ps₁B, ps₂B, ys₁B, h1, h2, h3, h4⟩
      refine ⟨(a, b, c) :: ps₁₂, ps₁B, ps₂B, ys₁B, ?_, ?_, h3, h4⟩
      · simpa using h1.cons (a, b)
      · exact hps₂_perm.trans (by simpa using h2.cons (b, c))
    · rcases perm_cons_of_mem hb_xs₂ with ⟨xs₂', hxs₂_perm⟩
      have hperm' : (b :: (ps₁'.map Prod.snd ++ ys₁)).Perm
          (b :: (ps₂.map Prod.fst ++ xs₂')) := by
        refine hperm.trans ?_
        exact ((List.Perm.refl (ps₂.map Prod.fst)).append hxs₂_perm).trans List.perm_middle
      rcases ih ps₂ xs₂' hperm'.cons_inv with ⟨ps₁₂, ps₁B, ps₂B, ys₁B, h1, h2, h3, h4⟩
      refine ⟨ps₁₂, (a, b) :: ps₁B, ps₂B, ys₁B, ?_, h2, h3, ?_⟩
      · exact (h1.cons (a, b)).trans List.perm_middle.symm
      · exact hxs₂_perm.trans (by simpa using h4.cons b)

/-- A non-empty list cannot be a permutation of the empty list. -/
theorem ne_nil_of_perm_append_right {α : Type} {xs l r : List α}
    (h : xs.Perm (l ++ r)) (hr : r ≠ []) : xs ≠ [] := by
  intro hnil; subst hnil
  have hlen := h.length_eq
  simp only [List.length_nil, List.length_append] at hlen
  exact hr (List.eq_nil_of_length_eq_zero (by omega))

/-- Witness-list extraction from a pointwise existential over a list. -/
theorem exists_pairList_of_forall_exists {α β : Type} {P : α → β → Prop} {ys : List β}
    (h : ∀ y ∈ ys, ∃ x, P x y) :
    ∃ ds : List (α × β), ds.map Prod.snd = ys ∧ ∀ q ∈ ds, P q.1 q.2 := by
  induction ys with
  | nil => exact ⟨[], rfl, fun _ hq => by cases hq⟩
  | cons y ys ih =>
    rcases h y (by simp) with ⟨x, hxy⟩
    rcases ih (fun z hz => h z (by simp [hz])) with ⟨ds, hmap, hds⟩
    refine ⟨(x, y) :: ds, by simp [hmap], fun q hq => ?_⟩
    cases hq with | head => exact hxy | tail _ hm => exact hds q hm

/-! ## Section 2: First-Order Terms, Contexts, Substitutions, and Arity Discipline -/

/-- First-order terms over function signature `F` and variable type `V`. -/
inductive Term (F V : Type) : Type where
  | var : V → Term F V
  | app : F → List (Term F V) → Term F V

/-- Structural induction principle for `Term F V`. -/
theorem Term.ind {F V : Type} {P : Term F V → Prop}
    (hvar : ∀ x, P (.var x))
    (happ : ∀ f ts, (∀ t ∈ ts, P t) → P (.app f ts)) :
    ∀ t, P t
  | .var x => hvar x
  | .app f ts => happ f ts (fun t ht =>
      have : sizeOf t < sizeOf (Term.app f ts) := by
        have h1 := List.sizeOf_lt_of_mem ht; simp only [Term.app.sizeOf_spec]; omega
      Term.ind hvar happ t)
termination_by t => sizeOf t

/-- Computable equality decision on `Term F V` when `F` and `V` have `DecidableEq`. -/
def Term.decEq {F V : Type} [DecidableEq F] [DecidableEq V] :
    (s t : Term F V) → Decidable (s = t)
  | .var x, .var y =>
      match inferInstanceAs (Decidable (x = y)) with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (fun heq => h (Term.var.inj heq))
  | .var _, .app _ _ => isFalse (fun h => nomatch h)
  | .app _ _, .var _ => isFalse (fun h => nomatch h)
  | .app f ss, .app g ts =>
      match inferInstanceAs (Decidable (f = g)) with
      | isFalse hfg => isFalse (fun heq => hfg (Term.app.inj heq).1)
      | isTrue hfg =>
          match decEqList ss ts with
          | isTrue hts => isTrue (by rw [hfg, hts])
          | isFalse hts => isFalse (fun heq => hts (Term.app.inj heq).2)
where
  decEqList : (ss ts : List (Term F V)) → Decidable (ss = ts)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => nomatch h)
    | _ :: _, [] => isFalse (fun h => nomatch h)
    | s :: ss, t :: ts =>
        match Term.decEq s t with
        | isFalse hst => isFalse (fun h => hst (List.cons.inj h).1)
        | isTrue hst =>
            match decEqList ss ts with
            | isTrue hrest => isTrue (by rw [hst, hrest])
            | isFalse hrest => isFalse (fun h => hrest (List.cons.inj h).2)

instance {F V : Type} [DecidableEq F] [DecidableEq V] : DecidableEq (Term F V) := Term.decEq

/-- Whether a term is a variable. -/
def Term.isVar {F V : Type} : Term F V → Bool
  | .var _ => true
  | .app _ _ => false

/-- Optional root function symbol (`none` for variables). -/
def Term.root? {F V : Type} : Term F V → Option F
  | .var _ => none
  | .app f _ => some f

/-- Number of symbols occurring in a term. -/
def Term.size {F V : Type} : Term F V → Nat
  | .var _ => 1
  | .app _ ts => 1 + (ts.map Term.size).sum

/-- Every term has positive size. -/
theorem Term.size_pos {F V : Type} (t : Term F V) : 1 ≤ t.size := by
  cases t <;> simp [Term.size]

/-- Every direct child of `app f ts` has strictly smaller `Term.size`. -/
theorem Term.size_lt_app {F V : Type} {f : F} {ts : List (Term F V)} {t : Term F V}
    (h : t ∈ ts) : t.size < (Term.app f ts).size := by
  simp only [Term.size]
  have hle : t.size ≤ (ts.map Term.size).sum := by
    induction ts with
    | nil => cases h
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons]
      cases h with | head => omega | tail _ hm => have := ih hm; omega
  omega

/-- List of all variable occurrences in a term (with multiplicity). -/
def Term.varList {F V : Type} : Term F V → List V
  | .var x => [x]
  | .app _ ts => ts.flatMap Term.varList

/-- Simplification equation for `Term.varList` on variables. -/
@[simp] theorem Term.varList_var {F V : Type} (x : V) :
    (Term.var (F := F) x).varList = [x] := by simp [Term.varList]

/-- Simplification equation for `Term.varList` on applications. -/
@[simp] theorem Term.varList_app {F V : Type} (f : F) (ts : List (Term F V)) :
    (Term.app f ts).varList = ts.flatMap Term.varList := by simp [Term.varList]

/-- Predicate stating that variable `x` occurs in term `t`. -/
def Term.hasVar {F V : Type} (x : V) (t : Term F V) : Prop := x ∈ t.varList

/-- Multiplicity `|t|_x` of variable `x` in term `t`. -/
def Term.varCount {F V : Type} [BEq V] (x : V) (t : Term F V) : Nat := t.varList.count x

/-- A term is ground if it contains no variables. -/
def Term.Ground {F V : Type} (t : Term F V) : Prop := t.varList = []

/-- Inductive predicate stating that function symbol `f` occurs in term `t`. -/
inductive Term.HasFun {F V : Type} (f : F) : Term F V → Prop where
  | root (ts : List (Term F V)) : Term.HasFun f (.app f ts)
  | arg {g : F} {ts : List (Term F V)} {t : Term F V} :
      t ∈ ts → Term.HasFun f t → Term.HasFun f (.app g ts)

/-- Inductive arity well-formedness: every application `f(t_1,...,t_n)` satisfies `n = ar f`. -/
inductive Term.WellArity {F V : Type} (ar : F → Nat) : Term F V → Prop where
  | var (x : V) : Term.WellArity ar (.var x)
  | app {f : F} {ts : List (Term F V)} :
      ts.length = ar f → (∀ t ∈ ts, Term.WellArity ar t) → Term.WellArity ar (.app f ts)

/-- Variable-list helper `[var 0, ..., var (n - 1)]`. -/
def varTermList {F : Type} (n : Nat) : List (Term F Nat) := (List.range n).map Term.var

/-- Length of `varTermList n` is `n`. -/
theorem varTermList_length {F : Type} (n : Nat) : (varTermList (F := F) n).length = n := by
  simp [varTermList]

/-- Every element of `varTermList n` is well-arity. -/
theorem varTermList_wellArity {F : Type} (ar : F → Nat) (n : Nat) :
    ∀ t ∈ varTermList (F := F) n, t.WellArity ar := by
  intro t ht; simp only [varTermList, List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩; exact .var i

/-- A substitution maps variables to terms. -/
abbrev Subst (F V : Type) : Type := V → Term F V

/-- Substitution application `tσ`. -/
def Term.subst {F V : Type} (σ : Subst F V) : Term F V → Term F V
  | .var x => σ x
  | .app f ts => .app f (ts.map (Term.subst σ))

/-- Simplification equation for `Term.subst` on variables. -/
@[simp] theorem Term.subst_var {F V : Type} (σ : Subst F V) (x : V) :
    (Term.var x).subst σ = σ x := by simp [Term.subst]

/-- Simplification equation for `Term.subst` on applications. -/
@[simp] theorem Term.subst_app {F V : Type} (σ : Subst F V) (f : F) (ts : List (Term F V)) :
    (Term.app f ts).subst σ = .app f (ts.map (Term.subst σ)) := by simp [Term.subst]

/-- Identity substitution leaves every term unchanged. -/
theorem Term.subst_id {F V : Type} (t : Term F V) : t.subst Term.var = t := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [Term.subst_app]
    rw [List.map_congr_left (fun u hu => ih u hu), List.map_id']

/-- Composition of substitutions `(tσ)τ = t(fun x => (σ x)τ)`. -/
theorem Term.subst_comp {F V : Type} (σ τ : Subst F V) (t : Term F V) :
    (t.subst σ).subst τ = t.subst (fun x => (σ x).subst τ) := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [Term.subst_app, List.map_map]
    exact congrArg (Term.app f) (List.map_congr_left (fun u hu => ih u hu))

/-- Substitution depends only on variables occurring in `t`. -/
theorem Term.subst_congr {F V : Type} {σ τ : Subst F V} {t : Term F V}
    (h : ∀ x, t.hasVar x → σ x = τ x) : t.subst σ = t.subst τ := by
  induction t using Term.ind with
  | hvar x => simp [h x (by simp [Term.hasVar])]
  | happ f ts ih =>
    simp only [Term.subst_app]
    refine congrArg (Term.app f) (List.map_congr_left (fun u hu => ih u hu (fun x hx => h x ?_)))
    simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]; exact ⟨u, hu, hx⟩

/-- Substitution preserves `WellArity` when every occurring variable maps to a well-arity term. -/
theorem Term.subst_wellArity {F V : Type} {ar : F → Nat} {σ : Subst F V} {t : Term F V}
    (ht : t.WellArity ar) (hσ : ∀ x, t.hasVar x → (σ x).WellArity ar) :
    (t.subst σ).WellArity ar := by
  induction t using Term.ind with
  | hvar x => simpa using hσ x (by simp [Term.hasVar])
  | happ f ts ih =>
    cases ht with
    | app hlen hts =>
      simp only [Term.subst_app]
      refine .app (by simp [hlen]) (fun u hu => ?_)
      rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
      exact ih v hv (hts v hv) (fun x hx => hσ x (by
        simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]; exact ⟨v, hv, hx⟩))

/-- If `t.subst σ` is well-arity, then `σ x` is well-arity for every variable `x` in `t`. -/
theorem Term.wellArity_of_subst {F V : Type} {ar : F → Nat} {σ : Subst F V} {t : Term F V}
    (h : (t.subst σ).WellArity ar) : ∀ x, t.hasVar x → (σ x).WellArity ar := by
  induction t using Term.ind with
  | hvar y =>
    intro x hx; simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx
    subst hx; simpa using h
  | happ f ts ih =>
    intro x hx; simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
    rcases hx with ⟨u, hu, hxu⟩; simp only [Term.subst_app] at h
    cases h with | app _ hts => exact ih u hu (hts (u.subst σ) (List.mem_map_of_mem hu)) x hxu

/-- `varList` of `t.subst σ` is `t.varList.flatMap (fun x => (σ x).varList)`. -/
theorem Term.varList_subst {F V : Type} (σ : Subst F V) (t : Term F V) :
    (t.subst σ).varList = t.varList.flatMap (fun x => (σ x).varList) := by
  induction t using Term.ind with
  | hvar x => simp only [Term.subst_var, Term.varList_var, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  | happ f ts ih =>
    simp only [Term.subst_app, Term.varList_app, List.flatMap_map, List.flatMap_assoc]
    induction ts with
    | nil => rfl
    | cons u us ihu =>
      simp only [List.flatMap_cons]
      rw [ih u (by simp), ihu (fun v hv => ih v (by simp [hv]))]

/-- Grounding substitution produces ground terms. -/
theorem Term.ground_subst {F V : Type} {σ : Subst F V} {t : Term F V}
    (h : ∀ x, t.hasVar x → (σ x).Ground) : (t.subst σ).Ground := by
  unfold Term.Ground; rw [Term.varList_subst, List.flatMap_eq_nil_iff]; exact h

/-- If `t.subst σ` is ground, then `σ x` is ground for every occurring variable `x`. -/
theorem Term.ground_of_subst {F V : Type} {σ : Subst F V} {t : Term F V}
    (h : (t.subst σ).Ground) : ∀ x, t.hasVar x → (σ x).Ground := by
  unfold Term.Ground at h; rw [Term.varList_subst, List.flatMap_eq_nil_iff] at h; exact h

/-- Substitution mapping `varTermList ts.length` back to `ts` via `List.getD`. -/
def listSubst {F : Type} (ts : List (Term F Nat)) : Subst F Nat := fun i => ts.getD i (.var i)

/-- Applying `listSubst ts` to `varTermList ts.length` yields `ts`. -/
theorem map_subst_varTermList {F : Type} (ts : List (Term F Nat)) :
    (varTermList ts.length).map (Term.subst (listSubst ts)) = ts := by
  apply List.ext_getElem
  · simp [varTermList]
  · intro i _ hi2
    simp only [varTermList, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, Term.subst_var, listSubst, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]

/-- One-hole term contexts over signature `F` and variable type `V`. -/
inductive Ctx (F V : Type) : Type where
  | hole : Ctx F V
  | app : F → List (Term F V) → Ctx F V → List (Term F V) → Ctx F V

/-- Plugging term `t` into context `C` (`C[t]`). -/
def Ctx.fill {F V : Type} : Ctx F V → Term F V → Term F V
  | .hole, t => t
  | .app f l c r, t => .app f (l ++ c.fill t :: r)

/-- Composition of contexts `(C₁ ∘ C₂)[t] = C₁[C₂[t]]`. -/
def Ctx.comp {F V : Type} : Ctx F V → Ctx F V → Ctx F V
  | .hole, c₂ => c₂
  | .app f l c₁ r, c₂ => .app f l (c₁.comp c₂) r

/-- Filling a composed context equals nested filling. -/
theorem Ctx.fill_comp {F V : Type} (c₁ c₂ : Ctx F V) (t : Term F V) :
    (c₁.comp c₂).fill t = c₁.fill (c₂.fill t) := by
  induction c₁ with | hole => rfl | app f l c r ih => simp [Ctx.comp, Ctx.fill, ih]

/-- Applying a substitution to a context. -/
def Ctx.subst {F V : Type} (σ : Subst F V) : Ctx F V → Ctx F V
  | .hole => .hole
  | .app f l c r => .app f (l.map (Term.subst σ)) (c.subst σ) (r.map (Term.subst σ))

/-- Substitution distributes over context filling: `(C[t])σ = (Cσ)[tσ]`. -/
theorem Ctx.subst_fill {F V : Type} (σ : Subst F V) (c : Ctx F V) (t : Term F V) :
    (c.fill t).subst σ = (c.subst σ).fill (t.subst σ) := by
  induction c with | hole => rfl | app f l c r ih => simp [Ctx.fill, Ctx.subst, List.map_append, ih]

/-- Inductive arity well-formedness for contexts. -/
inductive Ctx.WellArity {F V : Type} (ar : F → Nat) : Ctx F V → Prop where
  | hole : Ctx.WellArity ar .hole
  | app {f : F} {l r : List (Term F V)} {c : Ctx F V} :
      l.length + 1 + r.length = ar f →
      (∀ u ∈ l, u.WellArity ar) → c.WellArity ar → (∀ u ∈ r, u.WellArity ar) →
      Ctx.WellArity ar (.app f l c r)

/-- Filling a well-arity context with a well-arity term produces a well-arity term. -/
theorem Ctx.fill_wellArity {F V : Type} {ar : F → Nat} {c : Ctx F V} {t : Term F V}
    (hc : c.WellArity ar) (ht : t.WellArity ar) : (c.fill t).WellArity ar := by
  induction hc with
  | hole => exact ht
  | app hlen hl _ hr ih =>
    refine .app (by simp [List.length_append]; omega) (fun u hu => ?_)
    rw [List.mem_append, List.mem_cons] at hu
    rcases hu with hul | rfl | hur
    · exact hl u hul
    · exact ih
    · exact hr u hur

/-- If `C[t]` is well-arity, then both `C` and `t` are well-arity. -/
theorem Ctx.wellArity_of_fill {F V : Type} {ar : F → Nat} {c : Ctx F V} {t : Term F V}
    (h : (c.fill t).WellArity ar) : c.WellArity ar ∧ t.WellArity ar := by
  induction c with
  | hole => exact ⟨.hole, h⟩
  | app f l c r ih =>
    cases h with
    | app hlen hargs =>
      rcases ih (hargs _ (by simp)) with ⟨hc', ht⟩
      refine ⟨.app (by simp [List.length_append] at hlen; omega)
        (fun u hu => hargs u (by simp [hu])) hc' (fun u hu => hargs u (by simp [hu])), ht⟩

/-- Subterm relation `s ▷= t` (`∃ C, s = C[t]`). -/
def Subterm {F V : Type} (s t : Term F V) : Prop := ∃ c : Ctx F V, s = c.fill t

/-- Strict subterm relation `s ▷ t` (`∃ C ≠ □, s = C[t]`). -/
def StrictSubterm {F V : Type} (s t : Term F V) : Prop := ∃ c : Ctx F V, c ≠ .hole ∧ s = c.fill t

/-- Reflexivity of `Subterm`. -/
theorem Subterm.refl {F V : Type} (t : Term F V) : Subterm t t := ⟨.hole, rfl⟩

/-- Transitivity of `Subterm`. -/
theorem Subterm.trans {F V : Type} {s t u : Term F V}
    (h1 : Subterm s t) (h2 : Subterm t u) : Subterm s u := by
  rcases h1 with ⟨c₁, rfl⟩; rcases h2 with ⟨c₂, rfl⟩
  exact ⟨c₁.comp c₂, (Ctx.fill_comp c₁ c₂ u).symm⟩

/-- Every strict subterm is a subterm. -/
theorem StrictSubterm.toSubterm {F V : Type} {s t : Term F V} (h : StrictSubterm s t) :
    Subterm s t := let ⟨c, _, eq⟩ := h; ⟨c, eq⟩

/-- Strict subterms have strictly smaller `Term.size`. -/
theorem StrictSubterm.size_lt {F V : Type} {s t : Term F V} (h : StrictSubterm s t) :
    t.size < s.size := by
  rcases h with ⟨c, hne, rfl⟩
  cases c with
  | hole => exact False.elim (hne rfl)
  | app f l c' r =>
    have hsub : t.size ≤ (c'.fill t).size := by
      clear f l r hne
      induction c' with
      | hole => exact Nat.le_refl _
      | app g l' c'' r' ih => exact Nat.le_trans ih (Nat.le_of_lt (Term.size_lt_app (by simp)))
    exact Nat.lt_of_le_of_lt hsub (Term.size_lt_app (by simp))

/-- Characterization of `Subterm` as `s = t ∨ StrictSubterm s t`. -/
theorem subterm_iff_eq_or_strict {F V : Type} {s t : Term F V} :
    Subterm s t ↔ s = t ∨ StrictSubterm s t := by
  constructor
  · rintro ⟨c, rfl⟩
    cases c with
    | hole => exact Or.inl rfl
    | app f l c' r => exact Or.inr ⟨.app f l c' r, (fun h => by cases h), rfl⟩
  · rintro (rfl | h); · exact Subterm.refl _
    · exact h.toSubterm

/-- Characterization of `StrictSubterm` from a function application. -/
theorem strictSubterm_app_iff {F V : Type} {f : F} {ss : List (Term F V)} {t : Term F V} :
    StrictSubterm (.app f ss) t ↔ ∃ s ∈ ss, Subterm s t := by
  constructor
  · rintro ⟨c, hne, heq⟩
    cases c with
    | hole => exact False.elim (hne rfl)
    | app g l c' r => cases heq; exact ⟨c'.fill t, by simp, ⟨c', rfl⟩⟩
  · rintro ⟨s, hs, ⟨c', rfl⟩⟩
    rcases List.append_of_mem hs with ⟨l, r, rfl⟩
    exact ⟨.app f l c' r, (fun h => by cases h), rfl⟩

/-- No term is a strict subterm of a variable. -/
theorem not_strictSubterm_var {F V : Type} (x : V) (t : Term F V) : ¬ StrictSubterm (.var x) t := by
  rintro ⟨c, hne, heq⟩; cases c with | hole => exact hne rfl | app _ _ _ _ => cases heq

/-- Every variable occurring in a term is a subterm of it. -/
theorem subterm_var_of_hasVar {F V : Type} {t : Term F V} {x : V} (hx : t.hasVar x) :
    Subterm t (.var x) := by
  induction t using Term.ind with
  | hvar y =>
    simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx; subst hx; exact Subterm.refl _
  | happ g ts ih =>
    simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
    rcases hx with ⟨u, hu, hxu⟩; rcases List.append_of_mem hu with ⟨l, r, rfl⟩
    rcases ih u hu hxu with ⟨c, rfl⟩; exact ⟨.app g l c r, rfl⟩

/-- Every variable occurring in a non-variable term is a strict subterm of it. -/
theorem strictSubterm_var_of_hasVar {F V : Type} {f : F} {ss : List (Term F V)} {x : V}
    (hx : (Term.app f ss).hasVar x) : StrictSubterm (.app f ss) (.var x) := by
  simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
  rcases hx with ⟨u, hu, hxu⟩; exact strictSubterm_app_iff.mpr ⟨u, hu, subterm_var_of_hasVar hxu⟩

/-- Substitutions preserve `Subterm`. -/
theorem Subterm.subst {F V : Type} {s t : Term F V} (σ : Subst F V) (h : Subterm s t) :
    Subterm (s.subst σ) (t.subst σ) := by
  rcases h with ⟨c, rfl⟩; exact ⟨c.subst σ, Ctx.subst_fill σ c t⟩

/-- Substitutions preserve `StrictSubterm`. -/
theorem StrictSubterm.subst {F V : Type} {s t : Term F V} (σ : Subst F V) (h : StrictSubterm s t) :
    StrictSubterm (s.subst σ) (t.subst σ) := by
  rcases h with ⟨c, hne, rfl⟩
  refine ⟨c.subst σ, ?_, Ctx.subst_fill σ c t⟩
  cases c with | hole => exact False.elim (hne rfl) | app _ _ _ _ => intro hc; cases hc

/-- Subterm of a well-arity term is well-arity. -/
theorem Subterm.wellArity {F V : Type} {ar : F → Nat} {s t : Term F V}
    (hs : s.WellArity ar) (hsub : Subterm s t) : t.WellArity ar := by
  rcases hsub with ⟨c, rfl⟩; exact (Ctx.wellArity_of_fill hs).2

/-- Subterm of a ground term is ground. -/
theorem Subterm.ground {F V : Type} {s t : Term F V} (hs : s.Ground) (hsub : Subterm s t) :
    t.Ground := by
  rcases hsub with ⟨c, rfl⟩
  induction c with
  | hole => exact hs
  | app f l c' r ih =>
    apply ih; unfold Term.Ground at hs ⊢
    simp only [Ctx.fill, Term.varList_app, List.flatMap_append, List.flatMap_cons] at hs
    rw [List.append_eq_nil_iff, List.append_eq_nil_iff] at hs; exact hs.2.1

/-! ## Section 3: Term Rewrite Systems, Relative Termination, and Proposition 3 -/

/-- A rewrite rule `lhs → rhs`. -/
structure Rule (F V : Type) where
  -- Left-hand side term.
  lhs : Term F V
  -- Right-hand side term.
  rhs : Term F V

/-- Validity of a rewrite rule (§2): `lhs` is not a variable and `Var(rhs) ⊆ Var(lhs)`. -/
def Rule.IsValid {F V : Type} (rl : Rule F V) : Prop :=
  rl.lhs.isVar = false ∧ ∀ x, rl.rhs.hasVar x → rl.lhs.hasVar x

/-- Arity well-formedness of a rewrite rule. -/
def Rule.WellArity {F V : Type} (ar : F → Nat) (rl : Rule F V) : Prop :=
  rl.lhs.WellArity ar ∧ rl.rhs.WellArity ar

/-- A term rewrite system (TRS) is a predicate on rewrite rules. -/
abbrev TRS (F V : Type) : Type := Rule F V → Prop

/-- Union of two TRSs. -/
def trsUnion {F V : Type} (R S : TRS F V) : TRS F V := fun rl => R rl ∨ S rl

/-- Empty TRS. -/
def trsEmpty {F V : Type} : TRS F V := fun _ => False

/-- A TRS is valid if all its rules are valid. -/
def TRS.IsValid {F V : Type} (R : TRS F V) : Prop := ∀ rl, R rl → rl.IsValid

/-- A TRS is well-arity if all its rules are well-arity. -/
def TRS.WellArity {F V : Type} (ar : F → Nat) (R : TRS F V) : Prop :=
  ∀ rl, R rl → rl.WellArity ar

/-- One-step term rewriting `s →_R t`. -/
def Step {F V : Type} (R : TRS F V) : ARS (Term F V) :=
  fun s t => ∃ (rl : Rule F V) (c : Ctx F V) (σ : Subst F V),
    R rl ∧ s = c.fill (rl.lhs.subst σ) ∧ t = c.fill (rl.rhs.subst σ)

/-- Root-step rewriting `s →^ε_R t`. -/
def RootStep {F V : Type} (R : TRS F V) : ARS (Term F V) :=
  fun s t => ∃ (rl : Rule F V) (σ : Subst F V), R rl ∧ s = rl.lhs.subst σ ∧ t = rl.rhs.subst σ

/-- Well-arity one-step rewriting restricted to well-arity source terms. -/
def StepWF {F V : Type} (ar : F → Nat) (R : TRS F V) : ARS (Term F V) :=
  fun s t => s.WellArity ar ∧ Step R s t

/-- A valid well-arity TRS preserves `WellArity` across one step. -/
theorem Step.preserves_wellArity {F V : Type} {ar : F → Nat} {R : TRS F V}
    (hval : R.IsValid) (hwar : R.WellArity ar) {s t : Term F V}
    (hs : s.WellArity ar) (hstep : Step R s t) : t.WellArity ar := by
  rcases hstep with ⟨rl, c, σ, hrl, rfl, rfl⟩
  rcases Ctx.wellArity_of_fill hs with ⟨hc, hlhs⟩
  exact Ctx.fill_wellArity hc
    (Term.subst_wellArity (hwar rl hrl).2
      (fun x hx => Term.wellArity_of_subst hlhs x ((hval rl hrl).2 x hx)))

/-- Context closure of `Step R`. -/
theorem Step.ctx {F V : Type} {R : TRS F V} (c : Ctx F V) {s t : Term F V}
    (h : Step R s t) : Step R (c.fill s) (c.fill t) := by
  rcases h with ⟨rl, c', σ, hrl, rfl, rfl⟩
  exact ⟨rl, c.comp c', σ, hrl, (Ctx.fill_comp c c' _).symm, (Ctx.fill_comp c c' _).symm⟩

/-- Substitution closure of `Step R`. -/
theorem Step.subst {F V : Type} {R : TRS F V} (τ : Subst F V) {s t : Term F V}
    (h : Step R s t) : Step R (s.subst τ) (t.subst τ) := by
  rcases h with ⟨rl, c, σ, hrl, rfl, rfl⟩
  exact ⟨rl, c.subst τ, fun x => (σ x).subst τ, hrl,
    by rw [Ctx.subst_fill, Term.subst_comp], by rw [Ctx.subst_fill, Term.subst_comp]⟩

/-- Context closure of `RedStar (Step R)`. -/
theorem RedStar.step_ctx {F V : Type} {R : TRS F V} (c : Ctx F V) {s t : Term F V}
    (h : RedStar (Step R) s t) : RedStar (Step R) (c.fill s) (c.fill t) := by
  induction h with | refl => exact RedStar.refl _ | tail _ hs ih => exact RedStar.tail ih (Step.ctx c hs)

/-- Substitution closure of `RedStar (Step R)`. -/
theorem RedStar.step_subst {F V : Type} {R : TRS F V} (τ : Subst F V) {s t : Term F V}
    (h : RedStar (Step R) s t) : RedStar (Step R) (s.subst τ) (t.subst τ) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.tail ih (Step.subst τ hs)

/-- Context closure of `StepWF ar R`. -/
theorem StepWF.ctx {F V : Type} {ar : F → Nat} {R : TRS F V} {c : Ctx F V}
    (hc : c.WellArity ar) {s t : Term F V} (h : StepWF ar R s t) :
    StepWF ar R (c.fill s) (c.fill t) := ⟨Ctx.fill_wellArity hc h.1, Step.ctx c h.2⟩

/-- Context closure of `RedStar (StepWF ar R)`. -/
theorem RedStar.stepWF_ctx {F V : Type} {ar : F → Nat} {R : TRS F V} {c : Ctx F V}
    (hc : c.WellArity ar) {s t : Term F V} (h : RedStar (StepWF ar R) s t) :
    RedStar (StepWF ar R) (c.fill s) (c.fill t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.tail ih (StepWF.ctx hc hs)

/-- Monotonicity of `StepWF` under TRS inclusion. -/
theorem stepWF_mono {F V : Type} {ar : F → Nat} {R₁ R₂ : TRS F V}
    (hsub : ∀ rl, R₁ rl → R₂ rl) {s t : Term F V} (h : StepWF ar R₁ s t) :
    StepWF ar R₂ s t := by
  rcases h with ⟨hwf, ⟨rl, c, σ, hrl, hs, ht⟩⟩; exact ⟨hwf, ⟨rl, c, σ, hsub rl hrl, hs, ht⟩⟩

/-- Abstract relative step `R / S := S* · R · S*` for ARSs. -/
def ArsRel {α : Type} (R S : ARS α) : ARS α :=
  fun x y => ∃ x' y', RedStar S x x' ∧ R x' y' ∧ RedStar S y' y

/-- Relative rewriting `→_{R/S}` (unrestricted). -/
abbrev RelStep {F V : Type} (R S : TRS F V) : ARS (Term F V) := ArsRel (Step R) (Step S)

/-- Well-arity relative rewriting `→_{R/S}`. -/
abbrev RelStepWF {F V : Type} (ar : F → Nat) (R S : TRS F V) : ARS (Term F V) :=
  ArsRel (StepWF ar R) (StepWF ar S)

/-- Termination of a TRS `R` (`Noetherian (Step R)`). -/
def Terminating {F V : Type} (R : TRS F V) : Prop := Noetherian (Step R)

/-- Well-arity termination of a TRS `R` (`Noetherian (StepWF ar R)`). -/
def TerminatingWF {F V : Type} (ar : F → Nat) (R : TRS F V) : Prop := Noetherian (StepWF ar R)

/-- Relative termination of `R / S` (unrestricted). -/
def RelTerminating {F V : Type} (R S : TRS F V) : Prop := Noetherian (RelStep R S)

/-- Well-arity relative termination of `R / S`. -/
def RelTerminatingWF {F V : Type} (ar : F → Nat) (R S : TRS F V) : Prop :=
  Noetherian (RelStepWF ar R S)

/-- Context closure of `RelStep R S`. -/
theorem RelStep.ctx {F V : Type} {R S : TRS F V} (c : Ctx F V) {s t : Term F V}
    (h : RelStep R S s t) : RelStep R S (c.fill s) (c.fill t) := by
  rcases h with ⟨s', t', h1, h2, h3⟩
  exact ⟨c.fill s', c.fill t', RedStar.step_ctx c h1, Step.ctx c h2, RedStar.step_ctx c h3⟩

/-- Context closure of `RelStepWF ar R S`. -/
theorem RelStepWF.ctx {F V : Type} {ar : F → Nat} {R S : TRS F V} {c : Ctx F V}
    (hc : c.WellArity ar) {s t : Term F V} (h : RelStepWF ar R S s t) :
    RelStepWF ar R S (c.fill s) (c.fill t) := by
  rcases h with ⟨s', t', h1, h2, h3⟩
  exact ⟨c.fill s', c.fill t', RedStar.stepWF_ctx hc h1, StepWF.ctx hc h2, RedStar.stepWF_ctx hc h3⟩

/-- Substitution closure of `RelStep R S`. -/
theorem RelStep.subst {F V : Type} {R S : TRS F V} (σ : Subst F V) {s t : Term F V}
    (h : RelStep R S s t) : RelStep R S (s.subst σ) (t.subst σ) := by
  rcases h with ⟨s', t', h1, h2, h3⟩
  exact ⟨s'.subst σ, t'.subst σ, RedStar.step_subst σ h1, Step.subst σ h2, RedStar.step_subst σ h3⟩

/-- `RedPlus` head decomposition: `RedPlus R x z ↔ ∃ y, R x y ∧ RedStar R y z`. -/
theorem redPlus_cases_head {α : Type} {R : ARS α} {x z : α} (h : RedPlus R x z) :
    ∃ y, R x y ∧ RedStar R y z := by
  induction h with
  | single hr => exact ⟨_, hr, RedStar.refl _⟩
  | tail _ hr ih => rcases ih with ⟨y, hxy, hyw⟩; exact ⟨y, hxy, RedStar.tail hyw hr⟩

/-- `Noetherian R` implies `Noetherian (RedPlus R)`. -/
theorem noetherian_redPlus {α : Type} {R : ARS α} (h : Noetherian R) : Noetherian (RedPlus R) := by
  refine ⟨fun x => WellFounded.induction (C := fun a => Acc (fun y x => RedPlus R x y) a) h x ?_⟩
  intro a ih
  refine Acc.intro a (fun b hab => ?_)
  rcases redPlus_cases_head hab with ⟨y, hay, hyb⟩
  rcases redStar_iff_eq_or_redPlus.mp hyb with rfl | hp
  · exact ih y hay
  · exact (ih y hay).inv hp

/-- Geser's relative-union lemma: `R ∪ S` is Noetherian iff `R / S` and `S` are Noetherian. -/
theorem noetherian_union_iff {α : Type} (R S : ARS α) :
    Noetherian (fun x y => R x y ∨ S x y) ↔ Noetherian (ArsRel R S) ∧ Noetherian S := by
  constructor
  · intro hU
    refine ⟨?_, Subrelation.wf (r := fun y x => R x y ∨ S x y) (fun hs => Or.inr hs) hU⟩
    refine Subrelation.wf (r := fun y x => RedPlus (fun u v => R u v ∨ S u v) x y) ?_
      (noetherian_redPlus hU)
    intro y x ⟨x', y', h1, h2, h3⟩
    exact RedPlus.of_redPlus_trans_redStar
      (RedPlus.of_redStar_trans_redPlus (RedStar.mono (fun _ _ => Or.inr) h1)
        (RedPlus.single (Or.inl h2))) (RedStar.mono (fun _ _ => Or.inr) h3)
  · rintro ⟨hRS, hS⟩
    refine ⟨fun x => WellFounded.induction
      (C := fun a => Acc (fun y x => R x y ∨ S x y) a) hRS x ?_⟩
    intro a ihRS
    refine WellFounded.induction
      (C := fun b => (∀ z, ArsRel R S b z → Acc (fun y x => R x y ∨ S x y) z) →
        Acc (fun y x => R x y ∨ S x y) b) hS a ?_ ihRS
    intro b ihS hbRS
    refine Acc.intro b (fun c hbc => ?_)
    rcases hbc with hr | hs
    · exact hbRS c ⟨b, c, RedStar.refl b, hr, RedStar.refl c⟩
    · exact ihS c hs (fun z ⟨z1, z2, h1, h2, h3⟩ => hbRS z ⟨z1, z2, RedStar.head hs h1, h2, h3⟩)

/-- An order pair `(≳, >)` on carrier `α` (§2). -/
structure OrderPair (α : Type) where
  -- Weak preorder `≳`.
  ge : α → α → Prop
  -- Strict order `>`.
  gt : α → α → Prop
  -- Reflexivity of `≳`.
  ge_refl : ∀ x, ge x x
  -- Transitivity of `≳`.
  ge_trans : ∀ {x y z}, ge x y → ge y z → ge x z
  -- Irreflexivity of `>`.
  gt_irrefl : ∀ x, ¬ gt x x
  -- Transitivity of `>`.
  gt_trans : ∀ {x y z}, gt x y → gt y z → gt x z
  -- Left compatibility `≳ · > ⊆ >`.
  ge_gt_trans : ∀ {x y z}, ge x y → gt y z → gt x z
  -- Right compatibility `> · ≳ ⊆ >`.
  gt_ge_trans : ∀ {x y z}, gt x y → ge y z → gt x z

/-- Well-foundedness of an order pair (`>` is well-founded). -/
def OrderPair.WellFounded {α : Type} (O : OrderPair α) : Prop :=
  _root_.WellFounded (fun y x => O.gt x y)

/-- Abstract order pair `(→*_{R ∪ S}, →+_{R / S})` constructed from any Noetherian `ArsRel R S`. -/
abbrev arsRelOrderPair {α : Type} {R S : ARS α} (hTerm : Noetherian (ArsRel R S)) :
    OrderPair α where
  ge := RedStar (fun x y => R x y ∨ S x y)
  gt := RedPlus (ArsRel R S)
  ge_refl := RedStar.refl
  ge_trans := RedStar.trans
  gt_irrefl := fun x => WellFounded.induction
    (C := fun a => ¬ RedPlus (ArsRel R S) a a) (noetherian_redPlus hTerm) x
    (fun a ih haa => ih a haa haa)
  gt_trans := RedPlus.trans
  ge_gt_trans := fun {x y z} hxy hyz => by
    refine RedStar.induction_head
      (P := fun a b => RedPlus (ArsRel R S) b z → RedPlus (ArsRel R S) a z)
      (fun _ h => h) ?_ hxy hyz
    intro a b _ hab _ ih hbz
    rcases hab with hr | hs
    · exact RedPlus.head ⟨a, b, RedStar.refl a, hr, RedStar.refl b⟩ (ih hbz)
    · rcases redPlus_cases_head (ih hbz) with ⟨w, ⟨s', t', h1, h2, h3⟩, hwz⟩
      rcases redStar_iff_eq_or_redPlus.mp hwz with rfl | hp
      · exact RedPlus.single ⟨s', t', RedStar.head hs h1, h2, h3⟩
      · exact RedPlus.head ⟨s', t', RedStar.head hs h1, h2, h3⟩ hp
  gt_ge_trans := fun {x y z} hxy hyz => by
    induction hyz with
    | refl => exact hxy
    | tail _ hstep ih =>
      rcases hstep with hr | hs
      · exact RedPlus.tail ih ⟨_, _, RedStar.refl _, hr, RedStar.refl _⟩
      · cases ih with
        | single hrel =>
          rcases hrel with ⟨s', t', h1, h2, h3⟩
          exact RedPlus.single ⟨s', t', h1, h2, RedStar.tail h3 hs⟩
        | tail hp hrel =>
          rcases hrel with ⟨s', t', h1, h2, h3⟩
          exact RedPlus.tail hp ⟨s', t', h1, h2, RedStar.tail h3 hs⟩

/-- A reduction pair `(≳, >)` on `Term F V`. -/
structure ReductionPair (F V : Type) where
  -- Underlying order pair on terms.
  ord : OrderPair (Term F V)
  -- Well-foundedness of `>`.
  wf : ord.WellFounded
  -- Closure of `≳` under contexts.
  ge_ctx : ∀ (c : Ctx F V) {s t}, ord.ge s t → ord.ge (c.fill s) (c.fill t)
  -- Closure of `≳` under substitutions.
  ge_subst : ∀ (σ : Subst F V) {s t}, ord.ge s t → ord.ge (s.subst σ) (t.subst σ)
  -- Closure of `>` under substitutions.
  gt_subst : ∀ (σ : Subst F V) {s t}, ord.gt s t → ord.gt (s.subst σ) (t.subst σ)

/-- A monotone reduction pair `(≳, >)` on `Term F V`. -/
structure MonotoneReductionPair (F V : Type) extends ReductionPair F V where
  -- Closure of `>` under contexts.
  gt_ctx : ∀ (c : Ctx F V) {s t}, ord.gt s t → ord.gt (c.fill s) (c.fill t)

/-- A well-arity monotone reduction pair on `Term F V`. -/
structure MonotoneReductionPairWF {F : Type} (ar : F → Nat) (V : Type) where
  -- Underlying order pair on terms.
  ord : OrderPair (Term F V)
  -- Well-foundedness of `>`.
  wf : ord.WellFounded
  -- Closure of `≳` under well-arity contexts.
  ge_ctx : ∀ {c : Ctx F V} {s t}, c.WellArity ar → s.WellArity ar →
    ord.ge s t → ord.ge (c.fill s) (c.fill t)
  -- Closure of `>` under well-arity contexts.
  gt_ctx : ∀ {c : Ctx F V} {s t}, c.WellArity ar → s.WellArity ar →
    ord.gt s t → ord.gt (c.fill s) (c.fill t)
  -- Closure of `≳` under well-arity substitutions.
  ge_subst : ∀ {σ : Subst F V} {s t}, s.WellArity ar → (∀ x, s.hasVar x → (σ x).WellArity ar) →
    ord.ge s t → ord.ge (s.subst σ) (t.subst σ)
  -- Closure of `>` under well-arity substitutions.
  gt_subst : ∀ {σ : Subst F V} {s t}, s.WellArity ar → (∀ x, s.hasVar x → (σ x).WellArity ar) →
    ord.gt s t → ord.gt (s.subst σ) (t.subst σ)

/-- Every `MonotoneReductionPair` induces a `MonotoneReductionPairWF ar`. -/
def MonotoneReductionPair.toWF {F V : Type} (ar : F → Nat)
    (M : MonotoneReductionPair F V) : MonotoneReductionPairWF ar V where
  ord := M.ord; wf := M.wf
  ge_ctx := fun _ _ h => M.ge_ctx _ h; gt_ctx := fun _ _ h => M.gt_ctx _ h
  ge_subst := fun _ _ h => M.ge_subst _ h; gt_subst := fun _ _ h => M.gt_subst _ h

/-- Rule inclusion `R ⊆ rel`. -/
def TRSOrients {F V : Type} (R : TRS F V) (rel : Term F V → Term F V → Prop) : Prop :=
  ∀ rl, R rl → rel rl.lhs rl.rhs

/-- **Proposition 3 (Saito–Hirokawa 2024, §2):** `R / S` is relatively terminating iff there exists
a monotone reduction pair `(≳, >)` with `S ⊆ ≳` and `R ⊆ >`. -/
theorem proposition3_relTerminating_iff {F V : Type} (R S : TRS F V) :
    RelTerminating R S ↔
      ∃ M : MonotoneReductionPair F V, TRSOrients S M.ord.ge ∧ TRSOrients R M.ord.gt := by
  constructor
  · intro hTerm
    refine ⟨{
      ord := arsRelOrderPair hTerm
      wf := noetherian_redPlus hTerm
      ge_ctx := fun c _ _ h => by
        induction h with
        | refl => exact RedStar.refl _
        | tail _ hs ih =>
          exact RedStar.tail ih (hs.elim (fun hr => Or.inl (Step.ctx c hr))
            (fun hs' => Or.inr (Step.ctx c hs')))
      gt_ctx := fun c _ _ h => by
        induction h with
        | single hr => exact RedPlus.single (RelStep.ctx c hr)
        | tail _ hr ih => exact RedPlus.tail ih (RelStep.ctx c hr)
      ge_subst := fun σ _ _ h => by
        induction h with
        | refl => exact RedStar.refl _
        | tail _ hs ih =>
          exact RedStar.tail ih (hs.elim (fun hr => Or.inl (Step.subst σ hr))
            (fun hs' => Or.inr (Step.subst σ hs')))
      gt_subst := fun σ _ _ h => by
        induction h with
        | single hr => exact RedPlus.single (RelStep.subst σ hr)
        | tail _ hr ih => exact RedPlus.tail ih (RelStep.subst σ hr)
    }, ?_, ?_⟩
    · intro rl hrl
      exact RedStar.single (Or.inr ⟨rl, .hole, Term.var, hrl,
        by simp [Ctx.fill, Term.subst_id], by simp [Ctx.fill, Term.subst_id]⟩)
    · intro rl hrl
      exact RedPlus.single ⟨rl.lhs, rl.rhs, RedStar.refl _,
        ⟨rl, .hole, Term.var, hrl,
          by simp [Ctx.fill, Term.subst_id], by simp [Ctx.fill, Term.subst_id]⟩, RedStar.refl _⟩
  · rintro ⟨M, hS, hR⟩
    have hstarS : ∀ {s t}, RedStar (Step S) s t → M.ord.ge s t := by
      intro s t h; induction h with
      | refl => exact M.ord.ge_refl _
      | tail _ hstep ih =>
        rcases hstep with ⟨rl, c, σ, hrl, h1, h2⟩
        rw [h1] at ih; rw [h2]
        exact M.ord.ge_trans ih (M.ge_ctx c (M.ge_subst σ (hS rl hrl)))
    refine Subrelation.wf (r := fun y x => M.ord.gt x y) ?_ M.wf
    intro y x ⟨s', t', h1, ⟨rl, c, σ, hrl, hs', ht'⟩, h3⟩
    rw [hs'] at h1; rw [ht'] at h3
    exact M.ord.gt_ge_trans (M.ord.ge_gt_trans (hstarS h1) (M.gt_ctx c (M.gt_subst σ (hR rl hrl))))
      (hstarS h3)

/-- Well-arity version of **Proposition 3 (Saito–Hirokawa 2024, §2)**. -/
theorem proposition3_relTerminatingWF_iff {F V : Type} {ar : F → Nat} {R S : TRS F V}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar) :
    RelTerminatingWF ar R S ↔
      ∃ M : MonotoneReductionPairWF ar V, TRSOrients S M.ord.ge ∧ TRSOrients R M.ord.gt := by
  constructor
  · intro hTerm
    have hvar_step : ∀ {T : TRS F V}, T.IsValid → ∀ {s t}, Step T s t →
        ∀ x, t.hasVar x → s.hasVar x := by
      rintro T hTval s t ⟨rl, c, σ, hrl, rfl, rfl⟩ x hx
      induction c with
      | hole =>
        simp only [Ctx.fill, Term.hasVar, Term.varList_subst, List.mem_flatMap] at hx ⊢
        rcases hx with ⟨y, hy, hxy⟩; exact ⟨y, (hTval rl hrl).2 y hy, hxy⟩
      | app f l c' r ih =>
        simp only [Ctx.fill, Term.hasVar, Term.varList_app, List.flatMap_append, List.flatMap_cons,
          List.mem_append] at hx ⊢
        rcases hx with hl | hc | hr
        · exact Or.inl hl
        · exact Or.inr (Or.inl (ih hc))
        · exact Or.inr (Or.inr hr)
    have hvar_star : ∀ {T : TRS F V}, T.IsValid → ∀ {a b}, RedStar (StepWF ar T) a b →
        ∀ x, b.hasVar x → a.hasVar x := by
      intro T hTval a b hst; induction hst with
      | refl => intro _ hx; exact hx
      | tail _ hstep ih => intro x hx; exact ih x (hvar_step hTval hstep.2 x hx)
    have hstar_subst : ∀ {T : TRS F V}, T.IsValid → T.WellArity ar →
        ∀ {σ : Subst F V} {s t}, s.WellArity ar → (∀ x, s.hasVar x → (σ x).WellArity ar) →
        RedStar (StepWF ar T) s t → RedStar (StepWF ar T) (s.subst σ) (t.subst σ) := by
      intro T hTval hTwar σ s t hs hσ hstar
      refine RedStar.induction_head
        (P := fun a b => a.WellArity ar → (∀ x, a.hasVar x → (σ x).WellArity ar) →
          RedStar (StepWF ar T) (a.subst σ) (b.subst σ)) (fun _ _ _ => RedStar.refl _) ?_ hstar hs hσ
      intro a b _ hab _ ih ha hσa
      exact RedStar.head ⟨Term.subst_wellArity ha hσa, Step.subst σ hab.2⟩
        (ih (Step.preserves_wellArity hTval hTwar ha hab.2)
          (fun x hx => hσa x (hvar_step hTval hab.2 x hx)))
    have hrel_props : ∀ {σ : Subst F V} {s t}, s.WellArity ar →
        (∀ x, s.hasVar x → (σ x).WellArity ar) → RelStepWF ar R S s t →
        RelStepWF ar R S (s.subst σ) (t.subst σ) ∧
        t.WellArity ar ∧ (∀ x, t.hasVar x → (σ x).WellArity ar) := by
      intro σ s t hs hσ ⟨s', t', h1, h2, h3⟩
      have hσs' : ∀ x, s'.hasVar x → (σ x).WellArity ar := fun x hx => hσ x (hvar_star hSval h1 x hx)
      have ht' := Step.preserves_wellArity hRval hRwar h2.1 h2.2
      have hσt' : ∀ x, t'.hasVar x → (σ x).WellArity ar :=
        fun x hx => hσs' x (hvar_step hRval h2.2 x hx)
      have ht : t.WellArity ar := by
        induction h3 with
        | refl => exact ht'
        | tail _ hstep ih => exact Step.preserves_wellArity hSval hSwar ih hstep.2
      exact ⟨⟨s'.subst σ, t'.subst σ, hstar_subst hSval hSwar hs hσ h1,
        ⟨Term.subst_wellArity h2.1 hσs', Step.subst σ h2.2⟩,
        hstar_subst hSval hSwar ht' hσt' h3⟩, ht, fun x hx => hσt' x (hvar_star hSval h3 x hx)⟩
    refine ⟨{
      ord := arsRelOrderPair hTerm
      wf := noetherian_redPlus hTerm
      ge_ctx := fun hc _ h => by
        induction h with
        | refl => exact RedStar.refl _
        | tail _ hs ih =>
          exact RedStar.tail ih (hs.elim (fun hr => Or.inl (StepWF.ctx hc hr))
            (fun hs' => Or.inr (StepWF.ctx hc hs')))
      gt_ctx := fun hc _ h => by
        induction h with
        | single hr => exact RedPlus.single (RelStepWF.ctx hc hr)
        | tail _ hr ih => exact RedPlus.tail ih (RelStepWF.ctx hc hr)
      ge_subst := fun {σ s t} hs hσ h => by
        refine RedStar.induction_head
          (P := fun a b => a.WellArity ar → (∀ x, a.hasVar x → (σ x).WellArity ar) →
            RedStar (fun u v => StepWF ar R u v ∨ StepWF ar S u v) (a.subst σ) (b.subst σ))
          (fun _ _ _ => RedStar.refl _) ?_ h hs hσ
        intro a b _ hab _ ih ha hσa
        rcases hab with hr | hs'
        · exact RedStar.head (Or.inl ⟨Term.subst_wellArity ha hσa, Step.subst σ hr.2⟩)
            (ih (Step.preserves_wellArity hRval hRwar ha hr.2)
              (fun x hx => hσa x (hvar_step hRval hr.2 x hx)))
        · exact RedStar.head (Or.inr ⟨Term.subst_wellArity ha hσa, Step.subst σ hs'.2⟩)
            (ih (Step.preserves_wellArity hSval hSwar ha hs'.2)
              (fun x hx => hσa x (hvar_step hSval hs'.2 x hx)))
      gt_subst := fun {σ s t} hs hσ h => by
        have haux : ∀ {a b}, RedPlus (RelStepWF ar R S) a b →
            a.WellArity ar → (∀ x, a.hasVar x → (σ x).WellArity ar) →
            RedPlus (RelStepWF ar R S) (a.subst σ) (b.subst σ) ∧
            b.WellArity ar ∧ (∀ x, b.hasVar x → (σ x).WellArity ar) := by
          intro a b hp; induction hp with
          | single hr =>
            intro ha hσa; rcases hrel_props ha hσa hr with ⟨hr', hb, hσb⟩
            exact ⟨RedPlus.single hr', hb, hσb⟩
          | tail _ hr ih =>
            intro ha hσa; rcases ih ha hσa with ⟨hp', hb, hσb⟩
            rcases hrel_props hb hσb hr with ⟨hr', hc, hσc⟩
            exact ⟨RedPlus.tail hp' hr', hc, hσc⟩
        exact (haux h hs hσ).1
    }, ?_, ?_⟩
    · intro rl hrl
      exact RedStar.single (Or.inr ⟨(hSwar rl hrl).1, ⟨rl, .hole, Term.var, hrl,
        by simp [Ctx.fill, Term.subst_id], by simp [Ctx.fill, Term.subst_id]⟩⟩)
    · intro rl hrl
      exact RedPlus.single ⟨rl.lhs, rl.rhs, RedStar.refl _,
        ⟨(hRwar rl hrl).1, ⟨rl, .hole, Term.var, hrl,
          by simp [Ctx.fill, Term.subst_id], by simp [Ctx.fill, Term.subst_id]⟩⟩, RedStar.refl _⟩
  · rintro ⟨M, hS, hR⟩
    have hstarS : ∀ {s t}, RedStar (StepWF ar S) s t → M.ord.ge s t := by
      intro s t h; induction h with
      | refl => exact M.ord.ge_refl _
      | tail _ hstep ih =>
        rcases hstep with ⟨hs, ⟨rl, c, σ, hrl, h1, h2⟩⟩
        rw [h1] at hs ih; rw [h2]
        rcases Ctx.wellArity_of_fill hs with ⟨hc, hlhs⟩
        exact M.ord.ge_trans ih
          (M.ge_ctx hc hlhs (M.ge_subst (hSwar rl hrl).1 (Term.wellArity_of_subst hlhs) (hS rl hrl)))
    refine Subrelation.wf (r := fun y x => M.ord.gt x y) ?_ M.wf
    intro y x ⟨s', t', h1, ⟨hs, ⟨rl, c, σ, hrl, hs', ht'⟩⟩, h3⟩
    rw [hs'] at hs h1; rw [ht'] at h3
    rcases Ctx.wellArity_of_fill hs with ⟨hc, hlhs⟩
    exact M.ord.gt_ge_trans (M.ord.ge_gt_trans (hstarS h1)
      (M.gt_ctx hc hlhs (M.gt_subst (hRwar rl hrl).1 (Term.wellArity_of_subst hlhs) (hR rl hrl))))
      (hstarS h3)

/-! ## Section 4: Ordered Algebras (§2) -/

/-- A weakly monotone ordered `F`-algebra `(A, {f_A}, ≳, >)` with non-empty carrier `A`. -/
structure OrderedAlgebra (F A : Type) where
  -- Witness of non-emptiness of `A`.
  default : A
  -- Interpretation `f_A` for each `f ∈ F`.
  interp : F → List A → A
  -- Order pair `(≳, >)` on `A`.
  ord : OrderPair A
  -- Weak monotonicity of every `f_A` w.r.t. `≳`.
  weakMono : ∀ (f : F) {xs ys : List A}, ListRel ord.ge xs ys → ord.ge (interp f xs) (interp f ys)

/-- Term evaluation `[α]_A(t)` under assignment `α : V → A`. -/
def eval {F V A : Type} (alg : OrderedAlgebra F A) (α : V → A) : Term F V → A
  | .var x => α x
  | .app f ts => alg.interp f (ts.map (eval alg α))

/-- Simplification equation for `eval` on variables. -/
@[simp] theorem eval_var {F V A : Type} (alg : OrderedAlgebra F A) (α : V → A) (x : V) :
    eval alg α (.var x) = α x := by simp [eval]

/-- Simplification equation for `eval` on applications. -/
@[simp] theorem eval_app {F V A : Type} (alg : OrderedAlgebra F A) (α : V → A)
    (f : F) (ts : List (Term F V)) :
    eval alg α (.app f ts) = alg.interp f (ts.map (eval alg α)) := by simp [eval]

/-- Induced weak algebra order `s ≳_A t`. -/
def algGe {F V A : Type} (alg : OrderedAlgebra F A) (s t : Term F V) : Prop :=
  ∀ α : V → A, alg.ord.ge (eval alg α s) (eval alg α t)

/-- Induced strict algebra order `s >_A t`. -/
def algGt {F V A : Type} (alg : OrderedAlgebra F A) (s t : Term F V) : Prop :=
  ∀ α : V → A, alg.ord.gt (eval alg α s) (eval alg α t)

/-- Substitution lemma for algebra evaluation: `[α]_A(tσ) = [fun x => [α]_A(σ x)]_A(t)`. -/
theorem eval_subst {F V A : Type} (alg : OrderedAlgebra F A) (α : V → A)
    (σ : Subst F V) (t : Term F V) :
    eval alg α (t.subst σ) = eval alg (fun x => eval alg α (σ x)) t := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [Term.subst_app, eval_app, List.map_map]
    exact congrArg (alg.interp f) (List.map_congr_left (fun u hu => ih u hu))

/-- Evaluation under context filling is weakly monotone. -/
theorem eval_ctx_ge {F V A : Type} (alg : OrderedAlgebra F A) (α : V → A)
    (c : Ctx F V) {s t : Term F V} (h : alg.ord.ge (eval alg α s) (eval alg α t)) :
    alg.ord.ge (eval alg α (c.fill s)) (eval alg α (c.fill t)) := by
  induction c with
  | hole => exact h
  | app f l c' r ih =>
    simp only [Ctx.fill, eval_app, List.map_append, List.map_cons]
    exact alg.weakMono f (ListRel.of_middle alg.ord.ge_refl _ _ ih)

/-- Every weakly monotone well-founded ordered algebra induces a `ReductionPair`. -/
def orderedAlgebra_reductionPair {F V A : Type} (alg : OrderedAlgebra F A)
    (hWF : alg.ord.WellFounded) : ReductionPair F V where
  ord := {
    ge := algGe alg
    gt := algGt alg
    ge_refl := fun _ _ => alg.ord.ge_refl _
    ge_trans := fun h1 h2 α => alg.ord.ge_trans (h1 α) (h2 α)
    gt_irrefl := fun x h => alg.ord.gt_irrefl _ (h (fun _ => alg.default))
    gt_trans := fun h1 h2 α => alg.ord.gt_trans (h1 α) (h2 α)
    ge_gt_trans := fun h1 h2 α => alg.ord.ge_gt_trans (h1 α) (h2 α)
    gt_ge_trans := fun h1 h2 α => alg.ord.gt_ge_trans (h1 α) (h2 α)
  }
  wf := Subrelation.wf (r := InvImage (fun y x => alg.ord.gt x y)
    (eval alg (fun _ => alg.default))) (fun hxy => hxy _) (InvImage.wf _ hWF)
  ge_ctx := fun c _ _ h α => eval_ctx_ge alg α c (h α)
  ge_subst := fun σ _ _ h α => by rw [eval_subst, eval_subst]; exact h _
  gt_subst := fun σ _ _ h α => by rw [eval_subst, eval_subst]; exact h _

/-- If `R ⊆ ≳_A`, then every rewrite step `s →_R t` satisfies `s ≳_A t`. -/
theorem algGe_of_step {F V A : Type} (alg : OrderedAlgebra F A) {R : TRS F V}
    (hR : TRSOrients R (algGe alg)) {s t : Term F V} (hstep : Step R s t) : algGe alg s t := by
  rcases hstep with ⟨rl, c, σ, hrl, rfl, rfl⟩
  intro α; apply eval_ctx_ge alg α c; rw [eval_subst, eval_subst]; exact hR rl hrl _

/-! ## Section 5: Semantic Labeling for Relative Termination (§3 & Appendix A) -/

/-- A weakly monotone labeling `L = ({L_f}, {lab_f})` for an ordered algebra `(A, ≳)`. -/
structure Labeling {F A : Type} (alg : OrderedAlgebra F A) where
  -- Allowed label set `L_f ⊆ A` for each function symbol `f ∈ F`.
  labels : F → A → Prop
  -- Labeling map `lab_f : A^n → L_f`.
  labFn : F → List A → A
  -- Every computed label lies in `L_f`.
  labFn_mem : ∀ f as, labels f (labFn f as)
  -- Weak monotonicity of `lab_f` w.r.t. `alg.ord.ge`.
  weakMono : ∀ (f : F) {xs ys : List A}, ListRel alg.ord.ge xs ys →
    alg.ord.ge (labFn f xs) (labFn f ys)

/-- A label set `L_f` is non-trivial (`|L_f| > 1`) if it contains two distinct labels. -/
def NontrivialLabel {A : Type} (Lf : A → Prop) : Prop := ∃ a b, Lf a ∧ Lf b ∧ a ≠ b

/-- Labeled signature `F_lab = { f_a | f ∈ F, a ∈ L_f }`. -/
structure LabSym {F A : Type} {alg : OrderedAlgebra F A} (L : Labeling alg) where
  -- Underlying function symbol `f ∈ F`.
  sym : F
  -- Attached label `a ∈ L_f`.
  label : A
  -- Membership proof `a ∈ L_f`.
  mem : L.labels sym label

/-- Extensionality for `LabSym`. -/
theorem LabSym.ext {F A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    {x y : LabSym L} (hs : x.sym = y.sym) (hl : x.label = y.label) : x = y := by
  cases x; cases y; dsimp at hs hl; subst hs; subst hl; rfl

/-- Arity function on `F_lab`. -/
def labArity {F A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    (ar : F → Nat) (ls : LabSym L) : Nat := ar ls.sym

/-- Semantic labeling of a term `lab(t, α)` (§3). -/
def labTerm {F V A : Type} (alg : OrderedAlgebra F A) (L : Labeling alg)
    (α : V → A) : Term F V → Term (LabSym L) V
  | .var x => .var x
  | .app f ts =>
      .app ⟨f, L.labFn f (ts.map (eval alg α)), L.labFn_mem f _⟩ (ts.map (labTerm alg L α))

/-- Simplification equation for `labTerm` on variables. -/
@[simp] theorem labTerm_var {F V A : Type} (alg : OrderedAlgebra F A) (L : Labeling alg)
    (α : V → A) (x : V) : labTerm alg L α (.var x) = .var x := by simp [labTerm]

/-- Simplification equation for `labTerm` on applications. -/
@[simp] theorem labTerm_app {F V A : Type} (alg : OrderedAlgebra F A) (L : Labeling alg)
    (α : V → A) (f : F) (ts : List (Term F V)) :
    labTerm alg L α (.app f ts) =
      .app ⟨f, L.labFn f (ts.map (eval alg α)), L.labFn_mem f _⟩ (ts.map (labTerm alg L α)) := by
  simp [labTerm]

/-- Unlabeling map stripping labels from `T(F_lab, V)` back to `T(F, V)`. -/
def unlabTerm {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg} :
    Term (LabSym L) V → Term F V
  | .var x => .var x
  | .app ls ts => .app ls.sym (ts.map unlabTerm)

/-- Simplification equation for `unlabTerm` on variables. -/
@[simp] theorem unlabTerm_var {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg} (x : V) :
    unlabTerm (L := L) (.var x) = .var x := by simp [unlabTerm]

/-- Simplification equation for `unlabTerm` on applications. -/
@[simp] theorem unlabTerm_app {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    (ls : LabSym L) (ts : List (Term (LabSym L) V)) :
    unlabTerm (.app ls ts) = .app ls.sym (ts.map unlabTerm) := by simp [unlabTerm]

/-- Unlabeling map on contexts. -/
def unlabCtx {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg} :
    Ctx (LabSym L) V → Ctx F V
  | .hole => .hole
  | .app ls l c r => .app ls.sym (l.map unlabTerm) (unlabCtx c) (r.map unlabTerm)

/-- Unlabeling inverts `labTerm`: `unlabTerm (labTerm alg L α t) = t`. -/
theorem unlabTerm_labTerm {F V A : Type} (alg : OrderedAlgebra F A) (L : Labeling alg)
    (α : V → A) (t : Term F V) : unlabTerm (labTerm alg L α t) = t := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [labTerm_app, unlabTerm_app, List.map_map]
    rw [List.map_congr_left (fun u hu => by simpa [Function.comp_apply] using ih u hu), List.map_id']

/-- Unlabeling commutes with context filling. -/
theorem unlabTerm_fill {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    (c : Ctx (LabSym L) V) (t : Term (LabSym L) V) :
    unlabTerm (c.fill t) = (unlabCtx c).fill (unlabTerm t) := by
  induction c with | hole => rfl | app ls l c' r ih => simp [Ctx.fill, unlabCtx, List.map_append, ih]

/-- Unlabeling commutes with substitution. -/
theorem unlabTerm_subst {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    (σ : Subst (LabSym L) V) (t : Term (LabSym L) V) :
    unlabTerm (t.subst σ) = (unlabTerm t).subst (fun x => unlabTerm (σ x)) := by
  induction t using Term.ind with
  | hvar x => simp
  | happ ls ts ih =>
    simp only [Term.subst_app, unlabTerm_app, List.map_map]
    exact congrArg (Term.app ls.sym) (List.map_congr_left (fun u hu => ih u hu))

/-- `labTerm` preserves `WellArity`. -/
theorem labTerm_wellArity {F V A : Type} {ar : F → Nat} (alg : OrderedAlgebra F A)
    (L : Labeling alg) (α : V → A) {t : Term F V} (ht : t.WellArity ar) :
    (labTerm alg L α t).WellArity (labArity ar) := by
  induction t using Term.ind with
  | hvar x => simp; exact .var x
  | happ f ts ih =>
    cases ht with
    | app hlen hts =>
      simp only [labTerm_app]
      refine .app (by simp [labArity, hlen]) (fun u hu => ?_)
      rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩; exact ih v hv (hts v hv)

/-- `unlabTerm` preserves `WellArity`. -/
theorem unlabTerm_wellArity {F V A : Type} {ar : F → Nat} {alg : OrderedAlgebra F A}
    {L : Labeling alg} {t : Term (LabSym L) V} (ht : t.WellArity (labArity ar)) :
    (unlabTerm t).WellArity ar := by
  induction t using Term.ind with
  | hvar x => simp; exact .var x
  | happ ls ts ih =>
    cases ht with
    | app hlen hts =>
      simp only [unlabTerm_app]
      refine .app (by simpa [labArity] using hlen) (fun u hu => ?_)
      rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩; exact ih v hv (hts v hv)

/-- `labTerm` preserves variable lists verbatim. -/
theorem labTerm_varList {F V A : Type} (alg : OrderedAlgebra F A) (L : Labeling alg)
    (α : V → A) (t : Term F V) : (labTerm alg L α t).varList = t.varList := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [labTerm_app, Term.varList_app, List.flatMap_map]
    induction ts with
    | nil => rfl
    | cons u us ihu =>
      simp only [List.flatMap_cons]
      rw [ih u (by simp), ihu (fun v hv => ih v (by simp [hv]))]

/-- Labeled TRS `R_lab = { lab(ℓ, α) → lab(r, α) | ℓ → r ∈ R, α : V → A }` (§3). -/
def labelTRS {F V A : Type} (alg : OrderedAlgebra F A) (L : Labeling alg)
    (R : TRS F V) : TRS (LabSym L) V :=
  fun rl' => ∃ (rl : Rule F V) (α : V → A),
    R rl ∧ rl' = ⟨labTerm alg L α rl.lhs, labTerm alg L α rl.rhs⟩

/-- Repaired decreasing-rule TRS `Dec'(rel)` restricted to symbols with `|L_f| > 1`. -/
def decRulesRel {F A : Type} {alg : OrderedAlgebra F A} (ar : F → Nat) (L : Labeling alg)
    (rel : A → A → Prop) : TRS (LabSym L) Nat :=
  fun rl => ∃ (f : F) (a b : A) (ha : L.labels f a) (hb : L.labels f b),
    NontrivialLabel (L.labels f) ∧ rel a b ∧
    rl = ⟨.app ⟨f, a, ha⟩ (varTermList (ar f)), .app ⟨f, b, hb⟩ (varTermList (ar f))⟩

/-- Literal decreasing-rule TRS `Dec(rel)` without the `|L_f| > 1` guard (for comparison). -/
def decRulesLiteral {F A : Type} {alg : OrderedAlgebra F A} (ar : F → Nat) (L : Labeling alg)
    (rel : A → A → Prop) : TRS (LabSym L) Nat :=
  fun rl => ∃ (f : F) (a b : A) (ha : L.labels f a) (hb : L.labels f b),
    rel a b ∧
    rl = ⟨.app ⟨f, a, ha⟩ (varTermList (ar f)), .app ⟨f, b, hb⟩ (varTermList (ar f))⟩

/-- Validity of `labelTRS`. -/
theorem labelTRS_isValid {F V A : Type} (alg : OrderedAlgebra F A) (L : Labeling alg)
    {R : TRS F V} (hval : R.IsValid) : (labelTRS alg L R).IsValid := by
  rintro rl' ⟨rl, α, hrl, rfl⟩
  rcases hval rl hrl with ⟨hnotvar, hvars⟩
  refine ⟨?_, fun x hx => ?_⟩
  · cases hl : rl.lhs with
    | var _ => simp [hl, Term.isVar] at hnotvar
    | app _ _ => simp [Term.isVar]
  · simp only [Term.hasVar, labTerm_varList] at hx ⊢; exact hvars x hx

/-- Arity well-formedness of `labelTRS`. -/
theorem labelTRS_wellArity {F V A : Type} {ar : F → Nat} (alg : OrderedAlgebra F A)
    (L : Labeling alg) {R : TRS F V} (hwar : R.WellArity ar) :
    (labelTRS alg L R).WellArity (labArity ar) := by
  rintro rl' ⟨rl, α, hrl, rfl⟩
  exact ⟨labTerm_wellArity alg L α (hwar rl hrl).1, labTerm_wellArity alg L α (hwar rl hrl).2⟩

/-- Validity of `decRulesRel`. -/
theorem decRulesRel_isValid {F A : Type} {alg : OrderedAlgebra F A} (ar : F → Nat)
    (L : Labeling alg) (rel : A → A → Prop) : (decRulesRel ar L rel).IsValid := by
  rintro rl ⟨f, a, b, ha, hb, _, _, rfl⟩
  exact ⟨rfl, fun x hx => by simpa [Term.hasVar] using hx⟩

/-- Arity well-formedness of `decRulesRel`. -/
theorem decRulesRel_wellArity {F A : Type} {alg : OrderedAlgebra F A} (ar : F → Nat)
    (L : Labeling alg) (rel : A → A → Prop) : (decRulesRel ar L rel).WellArity (labArity ar) := by
  rintro rl ⟨f, a, b, ha, hb, _, _, rfl⟩
  exact ⟨.app (varTermList_length (ar f)) (varTermList_wellArity (labArity ar) (ar f)),
    .app (varTermList_length (ar f)) (varTermList_wellArity (labArity ar) (ar f))⟩

/-- **Lemma 50 (Appendix A; Terese Lemma 6.5.31):**
`lab(tσ, α) = lab(t, β)τ` where `β(x) = [α]_A(xσ)` and `τ(x) = lab(xσ, α)`. -/
theorem lemma50_lab_subst {F V A : Type} (alg : OrderedAlgebra F A) (L : Labeling alg)
    (t : Term F V) (σ : Subst F V) (α : V → A) :
    labTerm alg L α (t.subst σ) =
      (labTerm alg L (fun x => eval alg α (σ x)) t).subst (fun x => labTerm alg L α (σ x)) := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [Term.subst_app, labTerm_app, List.map_map]
    have hlab : L.labFn f (ts.map (eval alg α ∘ Term.subst σ)) =
        L.labFn f (ts.map (eval alg (fun x => eval alg α (σ x)))) :=
      congrArg (L.labFn f) (List.map_congr_left (fun u _ => eval_subst alg α σ u))
    have hargs : ts.map (labTerm alg L α ∘ Term.subst σ) =
        ts.map (Term.subst (fun x => labTerm alg L α (σ x)) ∘
          labTerm alg L (fun x => eval alg α (σ x))) :=
      List.map_congr_left (fun u hu => ih u hu)
    rw [hargs]
    exact congrArg (fun ls => Term.app ls _) (LabSym.ext rfl hlab)

/-- **Lemma 51 (Appendix A; Geser 1994, Theorem 2) with repaired `Dec'(≳)`:**
If `R ⊆ ≳_A` and `s →_R t` (well-arity), then `lab(s, α) →_{R_lab / Dec'(≳)} lab(t, α)`. -/
theorem lemma51_lab_step_R {F A : Type} {ar : F → Nat} (alg : OrderedAlgebra F A)
    (L : Labeling alg) {R : TRS F Nat} (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hR : TRSOrients R (algGe alg))
    {s t : Term F Nat} (hstep : StepWF ar R s t) (α : Nat → A) :
    RelStepWF (labArity ar) (labelTRS alg L R) (decRulesRel ar L alg.ord.ge)
      (labTerm alg L α s) (labTerm alg L α t) := by
  rcases hstep with ⟨hs_wf, ⟨rl, c, σ, hrl, rfl, rfl⟩⟩
  induction c with
  | hole =>
    simp only [Ctx.fill] at hs_wf ⊢
    let β : Nat → A := fun x => eval alg α (σ x)
    let τ : Subst (LabSym L) Nat := fun x => labTerm alg L α (σ x)
    have hstep_lab : StepWF (labArity ar) (labelTRS alg L R)
        (labTerm alg L α (rl.lhs.subst σ)) (labTerm alg L α (rl.rhs.subst σ)) :=
      ⟨labTerm_wellArity alg L α hs_wf,
        ⟨⟨labTerm alg L β rl.lhs, labTerm alg L β rl.rhs⟩, .hole, τ, ⟨rl, β, hrl, rfl⟩,
          lemma50_lab_subst alg L rl.lhs σ α, lemma50_lab_subst alg L rl.rhs σ α⟩⟩
    exact ⟨_, _, RedStar.refl _, hstep_lab, RedStar.refl _⟩
  | app f l c' r ih =>
    simp only [Ctx.fill] at hs_wf ⊢
    cases hs_wf with
    | app hlen hargs =>
      have hc_wf : (c'.fill (rl.lhs.subst σ)).WellArity ar := hargs _ (by simp)
      have hrel_sub := ih hc_wf
      have hc_rhs_wf : (c'.fill (rl.rhs.subst σ)).WellArity ar :=
        Step.preserves_wellArity hRval hRwar hc_wf ⟨rl, c', σ, hrl, rfl, rfl⟩
      let a := L.labFn f ((l ++ c'.fill (rl.lhs.subst σ) :: r).map (eval alg α))
      let b := L.labFn f ((l ++ c'.fill (rl.rhs.subst σ) :: r).map (eval alg α))
      let fa : LabSym L := ⟨f, a, L.labFn_mem f _⟩
      let fb : LabSym L := ⟨f, b, L.labFn_mem f _⟩
      have houter_ctx_wf : (Ctx.app fa (l.map (labTerm alg L α)) .hole
          (r.map (labTerm alg L α))).WellArity (labArity ar) :=
        .app (by simp [labArity, fa, List.length_append] at hlen ⊢; omega)
          (fun u hu => by
            rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
            exact labTerm_wellArity alg L α (hargs v (by simp [hv])))
          .hole
          (fun u hu => by
            rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
            exact labTerm_wellArity alg L α (hargs v (by simp [hv])))
      have hrel_lift := RelStepWF.ctx houter_ctx_wf hrel_sub
      simp only [Ctx.fill] at hrel_lift
      have hs_eq : labTerm alg L α (.app f (l ++ c'.fill (rl.lhs.subst σ) :: r)) =
          .app fa (l.map (labTerm alg L α) ++
            labTerm alg L α (c'.fill (rl.lhs.subst σ)) :: r.map (labTerm alg L α)) := by
        simp [List.map_append, fa, a]
      have ht_eq : labTerm alg L α (.app f (l ++ c'.fill (rl.rhs.subst σ) :: r)) =
          .app fb (l.map (labTerm alg L α) ++
            labTerm alg L α (c'.fill (rl.rhs.subst σ)) :: r.map (labTerm alg L α)) := by
        simp [List.map_append, fb, b]
      rw [hs_eq, ht_eq]
      by_cases hab : a = b
      · rw [← LabSym.ext (x := fa) (y := fb) rfl hab]; exact hrel_lift
      · have hnt : NontrivialLabel (L.labels f) := ⟨a, b, fa.mem, fb.mem, hab⟩
        have hge_ab : alg.ord.ge a b := L.weakMono f (by
          simp only [List.map_append, List.map_cons]
          exact ListRel.of_middle alg.ord.ge_refl _ _
            (algGe_of_step alg hR ⟨rl, c', σ, hrl, rfl, rfl⟩ α))
        let args' := l.map (labTerm alg L α) ++
          labTerm alg L α (c'.fill (rl.rhs.subst σ)) :: r.map (labTerm alg L α)
        have hargs'_len : args'.length = ar f := by
          simp [args', List.length_append] at hlen ⊢; omega
        have hmid_wf : (Term.app fa args').WellArity (labArity ar) :=
          .app (by simpa [labArity] using hargs'_len) (fun u hu => by
            simp only [args', List.mem_append, List.mem_cons] at hu
            rcases hu with hul | rfl | hur
            · rw [List.mem_map] at hul; rcases hul with ⟨v, hv, rfl⟩
              exact labTerm_wellArity alg L α (hargs v (by simp [hv]))
            · exact labTerm_wellArity alg L α hc_rhs_wf
            · rw [List.mem_map] at hur; rcases hur with ⟨v, hv, rfl⟩
              exact labTerm_wellArity alg L α (hargs v (by simp [hv])))
        have hdec_step : StepWF (labArity ar) (decRulesRel ar L alg.ord.ge)
            (.app fa args') (.app fb args') :=
          ⟨hmid_wf, ⟨⟨.app fa (varTermList (ar f)), .app fb (varTermList (ar f))⟩,
            .hole, listSubst args', ⟨f, a, b, fa.mem, fb.mem, hnt, hge_ab, rfl⟩,
            by simp only [Ctx.fill, Term.subst_app, ← hargs'_len, map_subst_varTermList],
            by simp only [Ctx.fill, Term.subst_app, ← hargs'_len, map_subst_varTermList]⟩⟩
        rcases hrel_lift with ⟨u1, u2, h1, h2, h3⟩
        exact ⟨u1, u2, h1, h2, RedStar.tail h3 hdec_step⟩

/-- **Lemma 52 (Appendix A):** If `S ⊆ ≳_A` and `s →_S t` (well-arity), then
`lab(s, α) →_{S_lab / Dec'(≳)} lab(t, α)`. -/
theorem lemma52_lab_step_S {F A : Type} {ar : F → Nat} (alg : OrderedAlgebra F A)
    (L : Labeling alg) {S : TRS F Nat} (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hS : TRSOrients S (algGe alg))
    {s t : Term F Nat} (hstep : StepWF ar S s t) (α : Nat → A) :
    RelStepWF (labArity ar) (labelTRS alg L S) (decRulesRel ar L alg.ord.ge)
      (labTerm alg L α s) (labTerm alg L α t) :=
  lemma51_lab_step_R alg L hSval hSwar hS hstep α

/-- Unlabeling maps `StepWF` in `R_lab` to `StepWF` in `R`. -/
theorem unlab_stepWF_labelTRS {F A : Type} {ar : F → Nat} {alg : OrderedAlgebra F A}
    {L : Labeling alg} {R : TRS F Nat} {u v : Term (LabSym L) Nat}
    (h : StepWF (labArity ar) (labelTRS alg L R) u v) :
    StepWF ar R (unlabTerm u) (unlabTerm v) := by
  rcases h with ⟨hu_wf, ⟨rl', c, σ, ⟨rl, β, hrl, rfl⟩, rfl, rfl⟩⟩
  exact ⟨unlabTerm_wellArity hu_wf, ⟨rl, unlabCtx c, fun x => unlabTerm (σ x), hrl,
    by rw [unlabTerm_fill, unlabTerm_subst, unlabTerm_labTerm],
    by rw [unlabTerm_fill, unlabTerm_subst, unlabTerm_labTerm]⟩⟩

/-- Unlabeling erases every `Dec'(rel)` step (`unlabTerm u = unlabTerm v`). -/
theorem unlab_stepWF_decRulesRel {F A : Type} {ar : F → Nat} {alg : OrderedAlgebra F A}
    {L : Labeling alg} {rel : A → A → Prop} {u v : Term (LabSym L) Nat}
    (h : StepWF (labArity ar) (decRulesRel ar L rel) u v) : unlabTerm u = unlabTerm v := by
  rcases h with ⟨_, ⟨rl, c, σ, ⟨f, a, b, ha, hb, _, _, rfl⟩, rfl, rfl⟩⟩
  simp [unlabTerm_fill]

/-- **Theorem 7 (Saito–Hirokawa 2024, §3; Geser's Semantic Labeling for Relative Termination):**
For valid well-arity TRSs `R, S`, weakly monotone `(A, ≳)` with `R ∪ S ⊆ ≳_A`, and weakly monotone
labeling `L`, `R / S` is relatively terminating if and only if `R_lab / (S_lab ∪ Dec'(≳))` is
relatively terminating. -/
theorem theorem7_geser_semantic_labeling {F A : Type} {ar : F → Nat}
    (alg : OrderedAlgebra F A) (L : Labeling alg) {R S : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hR : TRSOrients R (algGe alg)) (hS : TRSOrients S (algGe alg)) :
    RelTerminatingWF ar R S ↔
      RelTerminatingWF (labArity ar) (labelTRS alg L R)
        (trsUnion (labelTRS alg L S) (decRulesRel ar L alg.ord.ge)) := by
  let S' := trsUnion (labelTRS alg L S) (decRulesRel ar L alg.ord.ge)
  constructor
  · intro hTerm
    have hunlab_S' : ∀ {u v}, RedStar (StepWF (labArity ar) S') u v →
        RedStar (StepWF ar S) (unlabTerm u) (unlabTerm v) := by
      intro u v hstar; induction hstar with
      | refl => exact RedStar.refl _
      | tail _ hstep ih =>
        rcases hstep with ⟨hwf, ⟨rl, c, σ, hs | hd, rfl, rfl⟩⟩
        · exact RedStar.tail ih (unlab_stepWF_labelTRS ⟨hwf, ⟨rl, c, σ, hs, rfl, rfl⟩⟩)
        · rw [← unlab_stepWF_decRulesRel ⟨hwf, ⟨rl, c, σ, hd, rfl, rfl⟩⟩]; exact ih
    refine Subrelation.wf (r := InvImage (fun y x => RelStepWF ar R S x y) unlabTerm) ?_
      (InvImage.wf unlabTerm hTerm)
    intro v u ⟨u', v', h1, h2, h3⟩
    exact ⟨unlabTerm u', unlabTerm v', hunlab_S' h1, unlab_stepWF_labelTRS h2, hunlab_S' h3⟩
  · intro hTermLab
    let α₀ : Nat → A := fun _ => alg.default
    have hstarS : ∀ {s t}, RedStar (StepWF ar S) s t →
        RedStar (StepWF (labArity ar) S') (labTerm alg L α₀ s) (labTerm alg L α₀ t) := by
      intro s t hstar; induction hstar with
      | refl => exact RedStar.refl _
      | tail _ hstep ih =>
        rcases lemma52_lab_step_S alg L hSval hSwar hS hstep α₀ with ⟨u1, u2, h1, h2, h3⟩
        exact RedStar.trans ih (RedStar.trans
          (RedStar.mono (fun _ _ h => stepWF_mono (fun _ => Or.inr) h) h1)
          (RedStar.trans (RedStar.single (stepWF_mono (fun _ => Or.inl) h2))
            (RedStar.mono (fun _ _ h => stepWF_mono (fun _ => Or.inr) h) h3)))
    refine Subrelation.wf
      (r := InvImage (fun y x => RelStepWF (labArity ar) (labelTRS alg L R) S' x y)
        (labTerm alg L α₀)) ?_ (InvImage.wf (labTerm alg L α₀) hTermLab)
    intro t s ⟨s', t', h1, h2, h3⟩
    rcases lemma51_lab_step_R alg L hRval hRwar hR h2 α₀ with ⟨u1, u2, hu1, hu2, hu3⟩
    exact ⟨u1, u2,
      RedStar.trans (hstarS h1) (RedStar.mono (fun _ _ h => stepWF_mono (fun _ => Or.inr) h) hu1),
      hu2,
      RedStar.trans (RedStar.mono (fun _ _ h => stepWF_mono (fun _ => Or.inr) h) hu3) (hstarS h3)⟩

end PNP.SaitoHirokawa24TermsAndSemLabCore
