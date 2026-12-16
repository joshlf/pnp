/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore

/-!
# Colnet (SAT 2024) Top-Down Compilation to Decision-DNNF Core

This module formalizes the foundational definitions, graph-separator machinery, tree-decomposition
theory, `DecisionDNNF` circuit model, and top-down compilation semantics of Alexis de Colnet,
*"On the Relative Efficiency of Dynamic and Static Top-Down Compilation to Decision-DNNF"*
(*LIPIcs* Vol. 305, SAT 2024, pp. 11:1–11:21, `https://doi.org/10.4230/LIPIcs.SAT.2024.11`).

## Main Components

1. **CNF Conditioning, Essentiality, Backbone, and Primal Graphs (Section 2):**
   - Partial assignments `PartialAssign n`, syntactic CNF conditioning `conditionCNF` with exact
     evaluation semantics (`evalCNF_conditionCNF`) and sequential composition (`conditionCNF_extend`),
     primal graphs `primalGraph`, connected components `connectedComps`, CNF component splitting
     `cnfCompSubformula`, and pure-`ℕ` `(p/q)`-balanced separators (`IsBalancedSep`,
     `minBalancedSepSize`, and the component-union lemma `exists_balanced_comp_union`).
2. **Rooted Trees, Tree Decompositions, Centroid Separator, and `Lemma 2` (Sections 2.1, 4):**
   - Acyclic parent-indexed rooted trees `RootedTree m` and tree decompositions `TreeDecomp G V`
     with unique highest variable bags `topNode`, bag restriction `TreeDecomp.restrict`,
     fundamental subtree/child separator theorems, the self-contained pure-`ℕ` centroid
     `1/2`-balanced separator theorem (`treeDecomp_exists_half_balanced_sep`), `Lemma 2`
     (`exists_unique_highest_bag`), and the explicit maximality identity
     `topNode_eq_highestBag_of_mem`.
3. **`DecisionDNNF` Circuits, Linear `DM02.IsDDNNF` Embedding, and `Lemma 7` (Sections 2.2, 4):**
   - Topologically ordered DAGs `DecisionDNNF n` with sinks, read-once decision nodes, and
     non-empty decomposable `∧`-nodes (`DecWellFormed`), a linear-size (`5 * C.size`)
     semantics-preserving embedding `DecisionDNNF.toNNF` landing in `DM02.IsDDNNF`
     (`toNNF_isDDNNF`), `T`-organization (`Definition 1`, `IsOrganizedBy`), and single-pass
     size-preserving circuit conditioning `conditionDecDNNF` proving `Lemma 7`
     (`conditionDecDNNF_organizedBy`).
4. **Top-Down Compiler Relational Semantics and `Lemmas 3, 5, 6` (Sections 3, 4):**
   - Relational big-step semantics `CompileRun` modeling Algorithm 1 (`Compile_d,eps` and
     `Compile_s`) with configurable caching (`none` / `syntactic` / `semantic`) and inprocessing
     (`none` / `backbone`), together with unified proofs of `Lemma 3`, `Lemma 5`, and `Lemma 6`
     (soundness, well-formedness, and `T`-organization of `Compile_s[smc, bb](F, T)`).
-/

set_option autoImplicit false

namespace PNP.Colnet24TopDownDecisionDNNFCore

open PNP.DM02KnowledgeCompilationMapCore

/-! ## Section 0: Small Pure-`ℕ` Finset Extremum Helpers -/

/-- Any non-empty `Finset α` contains an element maximizing `f : α → Nat`. -/
theorem finset_exists_max {α : Type} (s : Finset α) (f : α → Nat) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f b ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert x t _ ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨a, ha, hmax⟩
      by_cases hxa : f x ≤ f a
      · exact ⟨a, Finset.mem_insert_of_mem ha, fun b hb => (Finset.mem_insert.1 hb).elim (· ▸ hxa) (hmax b)⟩
      · exact ⟨x, Finset.mem_insert_self x t, fun b hb =>
          (Finset.mem_insert.1 hb).elim (fun h => h ▸ Nat.le_refl _)
            (fun h => le_trans (hmax b h) (Nat.le_of_not_ge hxa))⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      exact ⟨x, Finset.mem_singleton_self x, fun b hb => by rw [Finset.mem_singleton.1 hb]⟩

/-- Any non-empty `Finset α` contains an element minimizing `f : α → Nat`. -/
theorem finset_exists_min {α : Type} (s : Finset α) (f : α → Nat) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert x t _ ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨a, ha, hmin⟩
      by_cases hxa : f a ≤ f x
      · exact ⟨a, Finset.mem_insert_of_mem ha, fun b hb => (Finset.mem_insert.1 hb).elim (· ▸ hxa) (hmin b)⟩
      · exact ⟨x, Finset.mem_insert_self x t, fun b hb =>
          (Finset.mem_insert.1 hb).elim (fun h => h ▸ Nat.le_refl _)
            (fun h => le_trans (Nat.le_of_not_ge hxa) (hmin b h))⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      exact ⟨x, Finset.mem_singleton_self x, fun b hb => by rw [Finset.mem_singleton.1 hb]⟩

/-! ## Section 1: Partial Assignments, CNF Conditioning, and Backbone -/

/-- A partial Boolean assignment to `n` variables, mapping each variable to `some b` or `none`. -/
abbrev PartialAssign (n : Nat) := Fin n → Option Bool

/-- The empty partial assignment assigning no variables. -/
def PartialAssign.empty (n : Nat) : PartialAssign n := fun _ => none

/-- A single-variable partial assignment mapping `v` to `b`. -/
def PartialAssign.single {n : Nat} (v : Fin n) (b : Bool) : PartialAssign n :=
  fun w => if w = v then some b else none

/-- Extends partial assignment `α` by setting variable `v` to `b`. -/
def PartialAssign.extend {n : Nat} (α : PartialAssign n) (v : Fin n) (b : Bool) :
    PartialAssign n :=
  fun w => if w = v then some b else α w

/-- Finite domain of variables assigned by a partial assignment `α`. -/
def PartialAssign.dom {n : Nat} (α : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun v => (α v).isSome

/-- Applies partial assignment `α` on top of total assignment `x`. -/
def PartialAssign.apply {n : Nat} (α : PartialAssign n) (x : Fin n → Bool) : Fin n → Bool :=
  fun v => (α v).getD (x v)

/-- Extension order: `α` is a sub-assignment of `β` when every binding in `α` agrees with `β`. -/
def PartialAssign.SubAssign {n : Nat} (α β : PartialAssign n) : Prop :=
  ∀ v b, α v = some b → β v = some b

/-- Consistency of a total assignment `x` with a partial assignment `α`. -/
def PartialAssign.Consistent {n : Nat} (α : PartialAssign n) (x : Fin n → Bool) : Prop :=
  ∀ v b, α v = some b → x v = b

/-- Membership in `PartialAssign.dom` characterizes assigned variables. -/
@[simp] theorem PartialAssign.mem_dom {n : Nat} (α : PartialAssign n) (v : Fin n) :
    v ∈ α.dom ↔ (α v).isSome = true := by simp [PartialAssign.dom]

/-- Domain of the empty partial assignment is empty. -/
@[simp] theorem PartialAssign.dom_empty (n : Nat) : (PartialAssign.empty n).dom = ∅ := by
  ext v; simp [PartialAssign.empty]

/-- Domain of a single-variable partial assignment is the singleton `{v}`. -/
@[simp] theorem PartialAssign.dom_single {n : Nat} (v : Fin n) (b : Bool) :
    (PartialAssign.single v b).dom = {v} := by
  ext w; by_cases h : w = v <;> simp [PartialAssign.single, h]

/-- Domain of an extended partial assignment inserts `v`. -/
@[simp] theorem PartialAssign.dom_extend {n : Nat} (α : PartialAssign n) (v : Fin n) (b : Bool) :
    (α.extend v b).dom = insert v α.dom := by
  ext w; by_cases h : w = v <;> simp [PartialAssign.extend, h]

/-- Applying the empty partial assignment leaves `x` unchanged. -/
@[simp] theorem PartialAssign.apply_empty {n : Nat} (x : Fin n → Bool) :
    (PartialAssign.empty n).apply x = x := rfl

/-- Applying a single-variable assignment equals `Function.update`. -/
theorem PartialAssign.apply_single {n : Nat} (v : Fin n) (b : Bool) (x : Fin n → Bool) :
    (PartialAssign.single v b).apply x = Function.update x v b := by
  funext w; by_cases h : w = v <;> simp [PartialAssign.apply, PartialAssign.single, h]

/-- Applying `α` to `β.apply x` equals `β.apply x` whenever `α.SubAssign β`. -/
theorem PartialAssign.apply_apply_of_sub {n : Nat} {α β : PartialAssign n}
    (hsub : α.SubAssign β) (x : Fin n → Bool) :
    α.apply (β.apply x) = β.apply x := by
  funext v
  cases hα : α v with
  | none => simp [PartialAssign.apply, hα]
  | some b => simp [PartialAssign.apply, hα, hsub v b hα]

/-- Applying `α` to a consistent total assignment `x` leaves `x` unchanged. -/
theorem PartialAssign.apply_eq_self_of_consistent {n : Nat} {α : PartialAssign n}
    {x : Fin n → Bool} (hc : α.Consistent x) : α.apply x = x := by
  funext v
  cases hα : α v with
  | none => simp [PartialAssign.apply, hα]
  | some b => simp [PartialAssign.apply, hα, hc v b hα]

/-- Every total assignment `α.apply x` is consistent with `α`. -/
theorem PartialAssign.consistent_apply {n : Nat} (α : PartialAssign n) (x : Fin n → Bool) :
    α.Consistent (α.apply x) := fun v b h => by simp [PartialAssign.apply, h]

/-- Converts a term (list of literals) into a partial assignment (head wins). -/
def assignOfTerm {n : Nat} : Term n → PartialAssign n
  | [] => PartialAssign.empty n
  | (v, b) :: rest => (assignOfTerm rest).extend v b

/-- Syntactic variable set of a clause. -/
def varsClause {n : Nat} (c : Clause n) : Finset (Fin n) := (c.map Prod.fst).toFinset

/-- Syntactic variable set of a term. -/
def varsTerm {n : Nat} (τ : Term n) : Finset (Fin n) := (τ.map Prod.fst).toFinset

/-- Syntactic variable set of a CNF formula. -/
def varsCNF {n : Nat} (F : CNF n) : Finset (Fin n) :=
  F.foldr (fun c acc => varsClause c ∪ acc) ∅

/-- Membership in `varsClause`. -/
@[simp] theorem mem_varsClause {n : Nat} (c : Clause n) (v : Fin n) :
    v ∈ varsClause c ↔ ∃ b : Bool, (v, b) ∈ c := by simp [varsClause]

/-- Membership in `varsTerm`. -/
@[simp] theorem mem_varsTerm {n : Nat} (τ : Term n) (v : Fin n) :
    v ∈ varsTerm τ ↔ ∃ b : Bool, (v, b) ∈ τ := by simp [varsTerm]

/-- Membership in `varsCNF`. -/
theorem mem_varsCNF {n : Nat} (F : CNF n) (v : Fin n) :
    v ∈ varsCNF F ↔ ∃ c ∈ F, v ∈ varsClause c := by
  induction F with
  | nil => simp [varsCNF]
  | cons c rest ih =>
    change v ∈ varsClause c ∪ varsCNF rest ↔ ∃ d ∈ c :: rest, v ∈ varsClause d
    rw [Finset.mem_union, ih]; simp

/-- `varsCNF` of the empty CNF is empty. -/
@[simp] theorem varsCNF_nil (n : Nat) : varsCNF ([] : CNF n) = ∅ := rfl

/-- `varsCNF` of the canonical contradiction `[[]]` is empty. -/
@[simp] theorem varsCNF_false (n : Nat) : varsCNF ([[]] : CNF n) = ∅ := by
  ext v; simp [mem_varsCNF]

/-- Variable locality for clause evaluation. -/
theorem evalClause_eq_of_agree_on_vars {n : Nat} (c : Clause n) (x y : Fin n → Bool)
    (h : ∀ v ∈ varsClause c, x v = y v) : evalClause c x = evalClause c y := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    simp only [evalClause, List.any_cons]
    have hl : evalLit l x = evalLit l y := by
      have hv : l.1 ∈ varsClause (l :: rest) :=
        (mem_varsClause _ _).2 ⟨l.2, List.mem_cons_self ..⟩
      simp [evalLit, h l.1 hv]
    have hrest : evalClause rest x = evalClause rest y := ih fun v hv =>
      h v (by rw [mem_varsClause] at hv ⊢; rcases hv with ⟨b, hb⟩; exact ⟨b, List.mem_cons_of_mem _ hb⟩)
    rw [hl]; exact congrArg (evalLit l y || ·) hrest

/-- Variable locality for CNF evaluation. -/
theorem evalCNF_eq_of_agree_on_vars {n : Nat} (F : CNF n) (x y : Fin n → Bool)
    (h : ∀ v ∈ varsCNF F, x v = y v) : evalCNF F x = evalCNF F y := by
  induction F with
  | nil => rfl
  | cons c rest ih =>
    simp only [evalCNF, List.all_cons]
    have hc : evalClause c x = evalClause c y := evalClause_eq_of_agree_on_vars c x y fun v hv =>
      h v ((mem_varsCNF (c :: rest) v).2 ⟨c, List.mem_cons_self .., hv⟩)
    have hrest : evalCNF rest x = evalCNF rest y := ih fun v hv =>
      h v (by rw [mem_varsCNF] at hv ⊢; rcases hv with ⟨d, hd, hvd⟩
              exact ⟨d, List.mem_cons_of_mem _ hd, hvd⟩)
    rw [hc]; exact congrArg (evalClause c y && ·) hrest

/-- Tests whether partial assignment `α` satisfies literal `l`. -/
def litSatBy {n : Nat} (α : PartialAssign n) (l : Lit n) : Bool :=
  match α l.1 with | some b => b == l.2 | none => false

/-- Restricts a single clause by partial assignment `α`: returns `none` if satisfied, otherwise
removes all literals falsified by `α`. -/
def restrictClause {n : Nat} (c : Clause n) (α : PartialAssign n) : Option (Clause n) :=
  if c.any (litSatBy α) then none else some (c.filter fun l => (α l.1).isNone)

/-- Canonicalizes any CNF containing an empty clause to `[[]]` (constant `0`). -/
def simplifyCNF {n : Nat} (F : CNF n) : CNF n :=
  if [] ∈ F then [[]] else F

/-- Syntactic conditioning `F | α` (Section 2 of Colnet 2024). -/
def conditionCNF {n : Nat} (F : CNF n) (α : PartialAssign n) : CNF n :=
  simplifyCNF (F.filterMap (fun c => restrictClause c α))

/-- Evaluation semantics of `simplifyCNF`. -/
theorem evalCNF_simplifyCNF {n : Nat} (F : CNF n) (x : Fin n → Bool) :
    evalCNF (simplifyCNF F) x = evalCNF F x := by
  unfold simplifyCNF
  split_ifs with h
  · symm
    have hfalse : evalCNF F x = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [evalCNF, List.all_eq_true] at ht
      have hnil := ht [] h; simp [evalClause] at hnil
    rw [hfalse]; rfl
  · rfl

/-- Evaluation of a restricted clause matches evaluating the original clause under `α.apply x`. -/
theorem evalClause_restrictClause {n : Nat} (c : Clause n) (α : PartialAssign n)
    (x : Fin n → Bool) :
    (match restrictClause c α with | none => true | some c' => evalClause c' x) =
      evalClause c (α.apply x) := by
  unfold restrictClause
  split_ifs with hsat
  · simp only [List.any_eq_true] at hsat
    rcases hsat with ⟨l, hl, hmatch⟩; symm; simp only [evalClause, List.any_eq_true]; refine ⟨l, hl, ?_⟩
    unfold litSatBy at hmatch
    cases hα : α l.1 with
    | none => simp [hα] at hmatch
    | some b =>
      simp only [hα, beq_iff_eq] at hmatch; subst hmatch
      cases l.2 <;> simp [evalLit, PartialAssign.apply, hα]
  · simp only [List.any_eq_true, not_exists, not_and] at hsat; symm
    change evalClause c (α.apply x) = evalClause (c.filter fun l => (α l.1).isNone) x
    induction c with
    | nil => rfl
    | cons l rest ih =>
      have hrest := ih (fun m hm => hsat m (List.mem_cons_of_mem _ hm))
      simp only [evalClause, List.any_cons, List.filter_cons] at hrest ⊢
      cases hα : α l.1 with
      | none =>
        have hl : evalLit l (α.apply x) = evalLit l x := by
          cases l.2 <;> simp [evalLit, PartialAssign.apply, hα]
        simp only [Option.isNone_none, ↓reduceIte, List.any_cons, hl, hrest]
      | some b =>
        have hne : b ≠ l.2 := by have hm := hsat l (List.mem_cons_self ..); simp [litSatBy, hα] at hm; exact hm
        have hl : evalLit l (α.apply x) = false := by
          cases hb : b <;> cases hl2 : l.2 <;> simp [evalLit, PartialAssign.apply, hα, hb, hl2] at hne ⊢
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hl, Bool.false_or, hrest]

/-- Exact evaluation semantics of syntactic CNF conditioning `conditionCNF`. -/
theorem evalCNF_conditionCNF {n : Nat} (F : CNF n) (α : PartialAssign n) (x : Fin n → Bool) :
    evalCNF (conditionCNF F α) x = evalCNF F (α.apply x) := by
  unfold conditionCNF; rw [evalCNF_simplifyCNF]
  induction F with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.filterMap_cons, evalCNF, List.all_cons]; have hc := evalClause_restrictClause c α x
    cases hrc : restrictClause c α with
    | none => rw [hrc] at hc; simp only at hc; rw [← hc, Bool.true_and]; exact ih
    | some c' => rw [hrc] at hc; simp only at hc; simp only [List.all_cons, hc]; exact congrArg (_ && ·) ih

/-- Variables of `conditionCNF F α` are contained in `varsCNF F \ α.dom`. -/
theorem varsCNF_conditionCNF_subset {n : Nat} (F : CNF n) (α : PartialAssign n) :
    varsCNF (conditionCNF F α) ⊆ varsCNF F \ α.dom := by
  intro v hv; unfold conditionCNF simplifyCNF at hv
  by_cases hemp : [] ∈ F.filterMap (fun c => restrictClause c α)
  · simp [hemp] at hv
  · simp only [hemp, ↓reduceIte] at hv; rw [mem_varsCNF] at hv
    rcases hv with ⟨c', hc', hvc'⟩; rw [List.mem_filterMap] at hc'; rcases hc' with ⟨c, hc, hrc⟩
    unfold restrictClause at hrc
    by_cases hsat : c.any (litSatBy α) = true
    · simp [hsat] at hrc
    · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrc
      subst hrc; rw [mem_varsClause] at hvc'; rcases hvc' with ⟨b, hb⟩; rw [List.mem_filter] at hb
      rw [Finset.mem_sdiff, mem_varsCNF, PartialAssign.mem_dom]
      refine ⟨⟨c, hc, (mem_varsClause c v).2 ⟨b, hb.1⟩⟩, ?_⟩
      cases hα : α v with | none => simp | some _ => simp [hα] at hb

/-- Sequential composition of `restrictClause` when extending at an unassigned variable. -/
theorem restrictClause_extend {n : Nat} (c : Clause n) (α : PartialAssign n)
    (v : Fin n) (b : Bool) (hnone : α v = none) :
    (restrictClause c α).bind (fun c' => restrictClause c' (PartialAssign.single v b)) =
      restrictClause c (α.extend v b) := by
  have hsat_iff : c.any (litSatBy (α.extend v b)) = true ↔
      c.any (litSatBy α) = true ∨
      (c.filter fun l => (α l.1).isNone).any (litSatBy (PartialAssign.single v b)) = true := by
    simp only [List.any_eq_true, List.mem_filter]
    constructor
    · rintro ⟨l, hl, hlm⟩
      by_cases hlv : l.1 = v
      · right; refine ⟨l, ⟨hl, by rw [hlv, hnone]; rfl⟩, ?_⟩
        simpa [litSatBy, PartialAssign.single, PartialAssign.extend, hlv] using hlm
      · left; refine ⟨l, hl, ?_⟩
        simpa [litSatBy, PartialAssign.extend, hlv] using hlm
    · rintro (⟨l, hl, hlm⟩ | ⟨l, ⟨hl, _⟩, hlm⟩)
      · refine ⟨l, hl, ?_⟩
        cases hα : α l.1 with
        | none => simp [litSatBy, hα] at hlm
        | some b' =>
          have hne : l.1 ≠ v := fun heq => by rw [heq, hnone] at hα; cases hα
          simpa [litSatBy, PartialAssign.extend, hne, hα] using hlm
      · refine ⟨l, hl, ?_⟩
        by_cases hlv : l.1 = v
        · simpa [litSatBy, PartialAssign.single, PartialAssign.extend, hlv] using hlm
        · simp [litSatBy, PartialAssign.single, hlv] at hlm
  unfold restrictClause
  by_cases h1 : c.any (litSatBy α) = true
  · have h3 : c.any (litSatBy (α.extend v b)) = true := hsat_iff.2 (Or.inl h1)
    simp [h1, h3]
  · have h1f : c.any (litSatBy α) = false := Bool.eq_false_iff.2 h1
    by_cases h2 : (c.filter fun l => (α l.1).isNone).any (litSatBy (PartialAssign.single v b)) = true
    · have h3 : c.any (litSatBy (α.extend v b)) = true := hsat_iff.2 (Or.inr h2)
      simp only [h1f, Bool.false_eq_true, ↓reduceIte, Option.bind_some, h2, h3]
    · have h2f : (c.filter fun l => (α l.1).isNone).any (litSatBy (PartialAssign.single v b)) = false :=
        Bool.eq_false_iff.2 h2
      have h3f : c.any (litSatBy (α.extend v b)) = false :=
        Bool.eq_false_iff.2 (fun h => (hsat_iff.1 h).elim h1 h2)
      simp only [h1f, h2f, h3f, Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.some.injEq]
      rw [List.filter_filter]
      refine List.filter_congr fun l _ => ?_
      by_cases hlv : l.1 = v
      · subst hlv; simp [PartialAssign.single, PartialAssign.extend, hnone]
      · simp [PartialAssign.single, PartialAssign.extend, hlv]

/-- Syntactic sequential composition of `conditionCNF` when extending at an unassigned variable. -/
theorem conditionCNF_extend {n : Nat} (F : CNF n) (α : PartialAssign n)
    (v : Fin n) (b : Bool) (hnone : α v = none) :
    conditionCNF (conditionCNF F α) (PartialAssign.single v b) =
      conditionCNF F (α.extend v b) := by
  unfold conditionCNF simplifyCNF
  have hcomp :
      (F.filterMap (fun c => restrictClause c α)).filterMap
          (fun c' => restrictClause c' (PartialAssign.single v b)) =
        F.filterMap (fun c => restrictClause c (α.extend v b)) := by
    induction F with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.filterMap_cons]
      have hrc := restrictClause_extend c α v b hnone
      cases h1 : restrictClause c α with
      | none =>
        rw [h1] at hrc; simp only [Option.bind_none] at hrc
        rw [← hrc]; exact ih
      | some c' =>
        rw [h1] at hrc; simp only [Option.bind_some] at hrc
        simp only [List.filterMap_cons, hrc]
        cases restrictClause c (α.extend v b) <;> simp [ih]
  by_cases h1 : [] ∈ F.filterMap (fun c => restrictClause c α)
  · have h3 : [] ∈ F.filterMap (fun c => restrictClause c (α.extend v b)) := by
      rw [List.mem_filterMap] at h1 ⊢
      rcases h1 with ⟨c, hc, hrc⟩
      have hrc2 := restrictClause_extend c α v b hnone
      rw [hrc] at hrc2
      simp only [Option.bind_some, restrictClause, List.any_nil, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil] at hrc2
      exact ⟨c, hc, hrc2.symm⟩
    have hnil_mem : [] ∈ (([[]] : CNF n).filterMap
        (fun c => restrictClause c (PartialAssign.single v b))) := by
      simp [restrictClause]
    simp [h1, h3, hnil_mem]
  · simp only [h1, ↓reduceIte, hcomp]

/-- Semantic equivalence of two CNF formulas over `n` variables. -/
def SemEquiv {n : Nat} (F₁ F₂ : CNF n) : Prop :=
  ∀ x : Fin n → Bool, evalCNF F₁ x = evalCNF F₂ x

/-- Reflexivity of `SemEquiv`. -/
theorem SemEquiv.refl {n : Nat} (F : CNF n) : SemEquiv F F := fun _ => rfl

/-- Symmetry of `SemEquiv`. -/
theorem SemEquiv.symm {n : Nat} {F₁ F₂ : CNF n} (h : SemEquiv F₁ F₂) : SemEquiv F₂ F₁ :=
  fun x => (h x).symm

/-- Transitivity of `SemEquiv`. -/
theorem SemEquiv.trans {n : Nat} {F₁ F₂ F₃ : CNF n} (h₁ : SemEquiv F₁ F₂)
    (h₂ : SemEquiv F₂ F₃) : SemEquiv F₁ F₃ :=
  fun x => (h₁ x).trans (h₂ x)

/-- Conditioning preserves `SemEquiv`. -/
theorem SemEquiv.condition {n : Nat} {F₁ F₂ : CNF n} (h : SemEquiv F₁ F₂)
    (α : PartialAssign n) : SemEquiv (conditionCNF F₁ α) (conditionCNF F₂ α) :=
  fun x => by rw [evalCNF_conditionCNF, evalCNF_conditionCNF, h]

/-- Satisfiability of a CNF formula. -/
def IsSat {n : Nat} (F : CNF n) : Prop := ∃ x : Fin n → Bool, evalCNF F x = true

/-- Semantic entailment of a literal `l` by a CNF formula `F` (`F |= l`). -/
def EntailsLit {n : Nat} (F : CNF n) (l : Lit n) : Prop :=
  ∀ x : Fin n → Bool, evalCNF F x = true → evalLit l x = true

/-- Empty backbone predicate: `F` is satisfiable and entails no literal over its variables. -/
def EmptyBackbone {n : Nat} (F : CNF n) : Prop :=
  IsSat F ∧ ∀ v ∈ varsCNF F, ∀ b : Bool, ¬ EntailsLit F (v, b)

/-- A term `τ` is the exact backbone of a satisfiable CNF `F`. -/
def IsBackboneTerm {n : Nat} (F : CNF n) (τ : Term n) : Prop :=
  IsSat F ∧
  (τ.map Prod.fst).Nodup ∧
  (∀ l ∈ τ, l.1 ∈ varsCNF F ∧ EntailsLit F l) ∧
  (∀ v ∈ varsCNF F, ∀ b : Bool, EntailsLit F (v, b) → (v, b) ∈ τ)

/-- Exact evaluation of `assignOfTerm` when `τ` has pairwise distinct variables. -/
theorem assignOfTerm_eq_some_iff {n : Nat} {τ : Term n} (hnodup : (τ.map Prod.fst).Nodup)
    (v : Fin n) (b : Bool) :
    assignOfTerm τ v = some b ↔ (v, b) ∈ τ := by
  induction τ with
  | nil => simp [assignOfTerm, PartialAssign.empty]
  | cons l rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    have hrest := ih hnodup.2
    simp only [assignOfTerm, PartialAssign.extend]
    by_cases hv : v = l.1
    · subst hv
      simp only [↓reduceIte, Option.some.injEq, List.mem_cons]
      constructor
      · intro hb; left; cases l; simp_all
      · rintro (heq | hmem)
        · cases l; simp_all
        · exact False.elim (hnodup.1 ⟨(l.1, b), hmem, rfl⟩)
    · simp only [hv, ↓reduceIte, hrest, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun heq => False.elim (hv (congrArg Prod.fst heq))) id⟩

/-- Domain of `assignOfTerm τ` equals `varsTerm τ`. -/
theorem dom_assignOfTerm {n : Nat} (τ : Term n) : (assignOfTerm τ).dom = varsTerm τ := by
  induction τ with
  | nil => ext v; simp [assignOfTerm, varsTerm]
  | cons l rest ih =>
    simp only [assignOfTerm, PartialAssign.dom_extend, ih, varsTerm, List.map_cons,
      List.toFinset_cons]

/-- Backbone conditioning identity: if `τ` is the backbone of `F`, then
`evalCNF F x = (evalTerm τ x && evalCNF (conditionCNF F (assignOfTerm τ)) x)`. -/
theorem evalCNF_eq_backbone_and_cond {n : Nat} {F : CNF n} {τ : Term n}
    (hbb : IsBackboneTerm F τ) (x : Fin n → Bool) :
    evalCNF F x = (evalTerm τ x && evalCNF (conditionCNF F (assignOfTerm τ)) x) := by
  rw [evalCNF_conditionCNF]
  by_cases ht : evalTerm τ x = true
  · simp only [ht, Bool.true_and]
    have hcons : (assignOfTerm τ).Consistent x := by
      intro v b hv
      have hmem : (v, b) ∈ τ := (assignOfTerm_eq_some_iff hbb.2.1 v b).1 hv
      simp only [evalTerm, List.all_eq_true] at ht
      have hl := ht (v, b) hmem
      cases b <;> simp [evalLit] at hl ⊢ <;> exact hl
    rw [PartialAssign.apply_eq_self_of_consistent hcons]
  · simp only [Bool.not_eq_true] at ht
    simp only [ht, Bool.false_and]
    cases hFx : evalCNF F x with
    | false => rfl
    | true =>
      exfalso
      have htrue : evalTerm τ x = true := by
        simp only [evalTerm, List.all_eq_true]
        intro l hl; exact (hbb.2.2.1 l hl).2 x hFx
      rw [htrue] at ht; cases ht

/-- An empty backbone forces `τ = []`. -/
theorem isBackboneTerm_nil_of_empty {n : Nat} {F : CNF n} (he : EmptyBackbone F) :
    ∀ τ, IsBackboneTerm F τ → τ = [] := by
  intro τ hbb
  cases τ with
  | nil => rfl
  | cons l _ =>
    have hl := hbb.2.2.1 l (List.mem_cons_self ..)
    exact False.elim (he.2 l.1 hl.1 l.2 hl.2)

/-- `[]` is a valid backbone term whenever `EmptyBackbone F` holds. -/
theorem emptyBackbone_isBackboneTerm_nil {n : Nat} {F : CNF n} (he : EmptyBackbone F) :
    IsBackboneTerm F [] :=
  ⟨he.1, List.nodup_nil, by simp, fun v hv b hent => False.elim (he.2 v hv b hent)⟩

/-! ## Section 2: Finite Undirected Graphs, Connected Components, and Balanced Separators -/

/-- A decidable simple undirected graph on vertex set `Fin n`. -/
structure UFiniteGraph (n : Nat) where
  /- Symmetric irreflexive adjacency predicate. -/
  adj : Fin n → Fin n → Bool
  /- Symmetry of adjacency. -/
  symm : ∀ u v : Fin n, adj u v = adj v u
  /- Irreflexivity (no self-loops). -/
  loopless : ∀ u : Fin n, adj u u = false

/-- Primal graph `G_F` of a CNF formula `F`. -/
def primalGraph {n : Nat} (F : CNF n) : UFiniteGraph n where
  adj u v := decide (u ≠ v ∧ ∃ c ∈ F, (∃ b, (u, b) ∈ c) ∧ (∃ b, (v, b) ∈ c))
  symm u v := by
    apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]
    constructor <;> rintro ⟨hne, c, hc, hu, hv⟩ <;> exact ⟨hne.symm, c, hc, hv, hu⟩
  loopless u := by simp

/-- Adjacency characterization in `primalGraph`. -/
theorem primalGraph_adj_iff {n : Nat} (F : CNF n) (u v : Fin n) :
    (primalGraph F).adj u v = true ↔
      u ≠ v ∧ ∃ c ∈ F, v ∈ varsClause c ∧ u ∈ varsClause c := by
  simp only [primalGraph, decide_eq_true_eq, mem_varsClause]
  exact ⟨fun ⟨hne, c, hc, hu, hv⟩ => ⟨hne, c, hc, hv, hu⟩,
         fun ⟨hne, c, hc, hv, hu⟩ => ⟨hne, c, hc, hu, hv⟩⟩

/-- Conditioning a CNF yields a subgraph of its original primal graph. -/
theorem primalGraph_conditionCNF_le {n : Nat} (F : CNF n) (α : PartialAssign n)
    (u v : Fin n) (h : (primalGraph (conditionCNF F α)).adj u v = true) :
    (primalGraph F).adj u v = true := by
  rw [primalGraph_adj_iff] at h ⊢
  rcases h with ⟨hne, c', hc', hv, hu⟩
  unfold conditionCNF simplifyCNF at hc'
  by_cases hemp : [] ∈ F.filterMap (fun c => restrictClause c α)
  · simp [hemp] at hc'; subst hc'; simp at hv
  · simp only [hemp, ↓reduceIte, List.mem_filterMap] at hc'
    rcases hc' with ⟨c, hc, hrc⟩
    unfold restrictClause at hrc
    by_cases hsat : c.any (litSatBy α) = true
    · simp [hsat] at hrc
    · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrc
      subst hrc; rw [mem_varsClause] at hv hu
      rcases hv with ⟨bv, hbv⟩; rcases hu with ⟨bu, hbu⟩
      rw [List.mem_filter] at hbv hbu
      exact ⟨hne, c, hc, (mem_varsClause c v).2 ⟨bv, hbv.1⟩, (mem_varsClause c u).2 ⟨bu, hbu.1⟩⟩

/-- Reachability inside the induced subgraph `G[U]`. -/
inductive ReachIn {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) :
    Fin n → Fin n → Prop where
  /- Reflexivity on vertices in `U`. -/
  | refl {v : Fin n} (hv : v ∈ U) : ReachIn G U v v
  /- One edge step inside `U`. -/
  | step {u v w : Fin n} (hu : u ∈ U) (hadj : G.adj u v = true)
      (hvw : ReachIn G U v w) : ReachIn G U u w

/-- Left endpoint of `ReachIn` lies in `U`. -/
theorem ReachIn.mem_left {n : Nat} {G : UFiniteGraph n} {U : Finset (Fin n)} {u v : Fin n}
    (h : ReachIn G U u v) : u ∈ U := by cases h with | refl hv => exact hv | step hu _ _ => exact hu

/-- Right endpoint of `ReachIn` lies in `U`. -/
theorem ReachIn.mem_right {n : Nat} {G : UFiniteGraph n} {U : Finset (Fin n)} {u v : Fin n}
    (h : ReachIn G U u v) : v ∈ U := by
  induction h with | refl hv => exact hv | step _ _ _ ih => exact ih

/-- Transitivity of `ReachIn`. -/
theorem ReachIn.trans {n : Nat} {G : UFiniteGraph n} {U : Finset (Fin n)} {u v w : Fin n}
    (h₁ : ReachIn G U u v) (h₂ : ReachIn G U v w) : ReachIn G U u w := by
  induction h₁ with | refl _ => exact h₂ | step hu hadj _ ih => exact ReachIn.step hu hadj (ih h₂)

/-- Symmetry of `ReachIn`. -/
theorem ReachIn.symm {n : Nat} {G : UFiniteGraph n} {U : Finset (Fin n)} {u v : Fin n}
    (h : ReachIn G U u v) : ReachIn G U v u := by
  induction h with
  | refl hv => exact ReachIn.refl hv
  | step hu hadj hvw ih =>
    exact ih.trans (ReachIn.step hvw.mem_left (by rw [G.symm]; exact hadj) (ReachIn.refl hu))

/-- Monotonicity of `ReachIn` under vertex-set inclusion. -/
theorem ReachIn.mono {n : Nat} {G : UFiniteGraph n} {U U' : Finset (Fin n)}
    (hsub : U ⊆ U') {u v : Fin n} (h : ReachIn G U u v) : ReachIn G U' u v := by
  induction h with
  | refl hv => exact ReachIn.refl (hsub hv)
  | step hu hadj _ ih => exact ReachIn.step (hsub hu) hadj ih

/-- Monotonicity of `ReachIn` under graph inclusion. -/
theorem ReachIn.mono_graph {n : Nat} {G₁ G₂ : UFiniteGraph n}
    (hsub : ∀ a b, G₁.adj a b = true → G₂.adj a b = true) {U : Finset (Fin n)}
    {u v : Fin n} (h : ReachIn G₁ U u v) : ReachIn G₂ U u v := by
  induction h with
  | refl hv => exact ReachIn.refl hv
  | step hu hadj _ ih => exact ReachIn.step hu (hsub _ _ hadj) ih

/-- Connectedness of the induced subgraph `G[U]`. -/
def IsConnectedIn {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ReachIn G U u v

/-- Connected component of vertex `v` in `G[U]`. -/
noncomputable def compOf {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) :=
  U.filter fun w => @decide (ReachIn G U v w) (Classical.propDecidable _)

/-- Set of all connected components of `G[U]`. -/
noncomputable def connectedComps {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  U.image (compOf G U)

/-- Membership characterization for `compOf`. -/
theorem mem_compOf {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) (v w : Fin n) :
    w ∈ compOf G U v ↔ w ∈ U ∧ ReachIn G U v w := by simp [compOf]

/-- Every vertex in `U` belongs to its own component. -/
theorem self_mem_compOf {n : Nat} (G : UFiniteGraph n) {U : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ U) : v ∈ compOf G U v :=
  (mem_compOf G U v v).2 ⟨hv, ReachIn.refl hv⟩

/-- Every component of `G[U]` is a subset of `U`. -/
theorem compOf_subset {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) (v : Fin n) :
    compOf G U v ⊆ U := Finset.filter_subset _ U

/-- Reachable vertices share the exact same connected component. -/
theorem compOf_eq_of_reach {n : Nat} {G : UFiniteGraph n} {U : Finset (Fin n)} {u v : Fin n}
    (h : ReachIn G U u v) : compOf G U u = compOf G U v := by
  ext w; simp only [mem_compOf]
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, h.symm.trans huw⟩, fun ⟨hw, hvw⟩ => ⟨hw, h.trans hvw⟩⟩

/-- Distinct connected components of `G[U]` are pairwise disjoint. -/
theorem connectedComps_pairwiseDisjoint {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) :
    Set.PairwiseDisjoint (connectedComps G U : Set (Finset (Fin n))) id := by
  intro C₁ hC₁ C₂ hC₂ hne
  simp only [Finset.mem_coe, connectedComps, Finset.mem_image] at hC₁ hC₂
  rcases hC₁ with ⟨u, _, rfl⟩; rcases hC₂ with ⟨v, _, rfl⟩
  show Disjoint (compOf G U u) (compOf G U v)
  rw [Finset.disjoint_left]; intro w hw₁ hw₂
  rw [mem_compOf] at hw₁ hw₂
  exact hne (compOf_eq_of_reach (hw₁.2.trans hw₂.2.symm))

/-- The connected components of `G[U]` partition `U`. -/
theorem biUnion_connectedComps {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) :
    (connectedComps G U).biUnion id = U := by
  ext w
  simp only [Finset.mem_biUnion, connectedComps, Finset.mem_image, id_eq]
  exact ⟨fun ⟨_, ⟨u, _, rfl⟩, hw⟩ => compOf_subset G U u hw,
         fun hw => ⟨compOf G U w, ⟨w, hw, rfl⟩, self_mem_compOf G hw⟩⟩

/-- Sum of component cardinalities equals `U.card`. -/
theorem sum_card_connectedComps {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) :
    ∑ C ∈ connectedComps G U, C.card = U.card := by
  have h := Finset.card_biUnion (connectedComps_pairwiseDisjoint G U)
  change ((connectedComps G U).biUnion id).card = _ at h
  rw [biUnion_connectedComps] at h; exact h.symm

/-- Every component in `connectedComps G U` is non-empty, connected, and edge-closed in `U`. -/
theorem mem_connectedComps_spec {n : Nat} {G : UFiniteGraph n} {U C : Finset (Fin n)}
    (hC : C ∈ connectedComps G U) :
    C.Nonempty ∧ C ⊆ U ∧ IsConnectedIn G C ∧
      (∀ u ∈ C, ∀ v ∈ U, G.adj u v = true → v ∈ C) := by
  simp only [connectedComps, Finset.mem_image] at hC
  rcases hC with ⟨v₀, hv₀, rfl⟩
  refine ⟨⟨v₀, self_mem_compOf G hv₀⟩, compOf_subset G U v₀, ?_, ?_⟩
  · intro u hu w hw
    rw [mem_compOf] at hu hw
    have hlift : ∀ a b, ReachIn G U a b → a ∈ compOf G U v₀ →
        ReachIn G (compOf G U v₀) a b := by
      intro a b hab
      induction hab with
      | refl _ => intro ha; exact ReachIn.refl ha
      | @step a b c ha hadj hbc ih =>
        intro hac
        have hbc' : b ∈ compOf G U v₀ := by
          rw [mem_compOf] at hac ⊢
          exact ⟨hbc.mem_left, hac.2.trans (ReachIn.step ha hadj (ReachIn.refl hbc.mem_left))⟩
        exact ReachIn.step hac hadj (ih hbc')
    exact hlift u w (hu.2.symm.trans hw.2) ((mem_compOf G U v₀ u).2 hu)
  · intro u hu w hw hadj
    rw [mem_compOf] at hu ⊢
    exact ⟨hw, hu.2.trans (ReachIn.step hu.1 hadj (ReachIn.refl hw))⟩

/-- `G[U]` is connected iff it has at most one connected component. -/
theorem connectedComps_card_le_one_iff {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) :
    (connectedComps G U).card ≤ 1 ↔ IsConnectedIn G U := by
  rw [Finset.card_le_one]
  constructor
  · intro h u hu v hv
    have heq : compOf G U u = compOf G U v :=
      h (compOf G U u) (Finset.mem_image_of_mem _ hu) (compOf G U v) (Finset.mem_image_of_mem _ hv)
    exact ((mem_compOf G U u v).1 (heq ▸ self_mem_compOf G hv)).2
  · intro h C₁ hC₁ C₂ hC₂
    simp only [connectedComps, Finset.mem_image] at hC₁ hC₂
    rcases hC₁ with ⟨u, hu, rfl⟩; rcases hC₂ with ⟨v, hv, rfl⟩
    exact compOf_eq_of_reach (h u hu v hv)

/-- Every connected subset `C ⊆ U` is contained in a single component of `G[U]`. -/
theorem connected_subset_compOf {n : Nat} {G : UFiniteGraph n} {U C : Finset (Fin n)}
    (hsub : C ⊆ U) (hconn : IsConnectedIn G C) {v : Fin n} (hv : v ∈ C) :
    C ⊆ compOf G U v := fun w hw => (mem_compOf G U v w).2 ⟨hsub hw, (hconn v hv w hw).mono hsub⟩

/-- The subformula of `F` restricted to connected component `C` of `primalGraph F`. -/
def cnfCompSubformula {n : Nat} (F : CNF n) (C : Finset (Fin n)) : CNF n :=
  F.filter fun c => decide (∃ v ∈ varsClause c, v ∈ C)

/-- All variables of a clause `c ∈ F` lie inside a single connected component of `primalGraph F`. -/
theorem varsClause_subset_compOf {n : Nat} {F : CNF n} {c : Clause n} (hc : c ∈ F)
    {v : Fin n} (hv : v ∈ varsClause c) :
    varsClause c ⊆ compOf (primalGraph F) (varsCNF F) v := by
  intro w hw
  rw [mem_compOf]
  have hvU : v ∈ varsCNF F := (mem_varsCNF F v).2 ⟨c, hc, hv⟩
  have hwU : w ∈ varsCNF F := (mem_varsCNF F w).2 ⟨c, hc, hw⟩
  refine ⟨hwU, ?_⟩
  by_cases heq : v = w
  · subst heq; exact ReachIn.refl hvU
  · exact ReachIn.step hvU ((primalGraph_adj_iff F v w).2 ⟨heq, c, hc, hw, hv⟩) (ReachIn.refl hwU)

/-- For every connected component `C` of `primalGraph F` on `varsCNF F`,
`varsCNF (cnfCompSubformula F C) = C`. -/
theorem varsCNF_cnfCompSubformula {n : Nat} {F : CNF n} {C : Finset (Fin n)}
    (hC : C ∈ connectedComps (primalGraph F) (varsCNF F)) :
    varsCNF (cnfCompSubformula F C) = C := by
  have hspec := mem_connectedComps_spec hC
  ext w; rw [mem_varsCNF]
  constructor
  · rintro ⟨c, hc, hwc⟩
    simp only [cnfCompSubformula, List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with ⟨hcF, v, hvc, hvC⟩
    have hsub := varsClause_subset_compOf hcF hvc
    have hcomp : compOf (primalGraph F) (varsCNF F) v = C := by
      simp only [connectedComps, Finset.mem_image] at hC
      rcases hC with ⟨v₀, _, rfl⟩
      exact compOf_eq_of_reach ((mem_compOf _ _ _ _).1 hvC).2.symm
    rw [hcomp] at hsub; exact hsub hwc
  · intro hwC
    have hwU := (mem_varsCNF F w).1 (hspec.2.1 hwC)
    rcases hwU with ⟨c, hcF, hwc⟩
    exact ⟨c, List.mem_filter.2 ⟨hcF, decide_eq_true ⟨w, hwc, hwC⟩⟩, hwc⟩

/-- If `[] ∉ F`, then `F` evaluates identically to the conjunction of its component subformulas. -/
theorem evalCNF_eq_all_comps {n : Nat} {F : CNF n} (hne : [] ∉ F)
    {comps : List (Finset (Fin n))}
    (hcomps : ∀ C, C ∈ comps ↔ C ∈ connectedComps (primalGraph F) (varsCNF F))
    (x : Fin n → Bool) :
    evalCNF F x = comps.all (fun C => evalCNF (cnfCompSubformula F C) x) := by
  apply Bool.eq_iff_iff.2
  simp only [evalCNF, List.all_eq_true]
  constructor
  · intro h C _ c hc; simp only [cnfCompSubformula, List.mem_filter] at hc; exact h c hc.1
  · intro h c hcF
    cases c with
    | nil => exact False.elim (hne hcF)
    | cons l rest =>
      have hl : l.1 ∈ varsClause (l :: rest) :=
        (mem_varsClause _ _).2 ⟨l.2, List.mem_cons_self ..⟩
      have hlU : l.1 ∈ varsCNF F := (mem_varsCNF F l.1).2 ⟨l :: rest, hcF, hl⟩
      let C := compOf (primalGraph F) (varsCNF F) l.1
      have hCmem : C ∈ comps := (hcomps C).2 (Finset.mem_image_of_mem _ hlU)
      have hcSub : l :: rest ∈ cnfCompSubformula F C := by
        simp only [cnfCompSubformula, List.mem_filter, decide_eq_true_eq]
        exact ⟨hcF, l.1, hl, self_mem_compOf _ hlU⟩
      exact h C hCmem (l :: rest) hcSub

/-- A `(p/q)`-balanced separator `S ⊆ U` of `G[U]`: every connected component `C` of `G[U \ S]`
satisfies `q * |C| ≤ p * |U|`. -/
def IsBalancedSep {n : Nat} (G : UFiniteGraph n) (U S : Finset (Fin n)) (p q : Nat) : Prop :=
  S ⊆ U ∧ ∀ C ∈ connectedComps G (U \ S), q * C.card ≤ p * U.card

/-- `U` itself is always a `(p/q)`-balanced separator of `G[U]`. -/
theorem isBalancedSep_self {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) (p q : Nat) :
    IsBalancedSep G U U p q :=
  ⟨Finset.Subset.refl _, fun C hC => by simp [connectedComps] at hC⟩

/-- Minimum cardinality `s_{p/q}(G[U])` of a `(p/q)`-balanced separator of `G[U]`. -/
noncomputable def minBalancedSepSize {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n))
    (p q : Nat) : Nat :=
  @Nat.find (fun k => ∃ S : Finset (Fin n), S.card = k ∧ IsBalancedSep G U S p q)
    (Classical.decPred _) ⟨U.card, U, rfl, isBalancedSep_self G U p q⟩

/-- Every `(p/q)`-balanced separator has size at least `minBalancedSepSize`. -/
theorem minBalancedSepSize_le {n : Nat} {G : UFiniteGraph n} {U S : Finset (Fin n)} {p q : Nat}
    (h : IsBalancedSep G U S p q) : minBalancedSepSize G U p q ≤ S.card := by
  classical exact Nat.find_min' _ ⟨S, rfl, h⟩

/-- There exists a `(p/q)`-balanced separator attaining `minBalancedSepSize`. -/
theorem exists_minBalancedSep {n : Nat} (G : UFiniteGraph n) (U : Finset (Fin n)) (p q : Nat) :
    ∃ S : Finset (Fin n), S.card = minBalancedSepSize G U p q ∧ IsBalancedSep G U S p q := by
  classical
  exact Nat.find_spec (⟨U.card, U, rfl, isBalancedSep_self G U p q⟩ :
    ∃ k, ∃ S, S.card = k ∧ IsBalancedSep G U S p q)

/-- Monotonicity of `IsBalancedSep` in the balance ratio `p/q`. -/
theorem IsBalancedSep.mono_ratio {n : Nat} {G : UFiniteGraph n} {U S : Finset (Fin n)}
    {p₁ q₁ p₂ q₂ : Nat} (hq₁ : 0 < q₁) (h : IsBalancedSep G U S p₁ q₁)
    (hratio : p₁ * q₂ ≤ p₂ * q₁) : IsBalancedSep G U S p₂ q₂ := by
  refine ⟨h.1, fun C hC => ?_⟩
  have h1 := h.2 C hC
  have h2 : q₁ * (q₂ * C.card) ≤ q₁ * (p₂ * U.card) := by
    calc q₁ * (q₂ * C.card) = q₂ * (q₁ * C.card) := by ring
      _ ≤ q₂ * (p₁ * U.card) := Nat.mul_le_mul_left q₂ h1
      _ = (p₁ * q₂) * U.card := by ring
      _ ≤ (p₂ * q₁) * U.card := Nat.mul_le_mul_right U.card hratio
      _ = q₁ * (p₂ * U.card) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hq₁

/-- Helper: greedy prefix of a list of pairwise disjoint sets capping union cardinality at `B/2`. -/
private theorem exists_greedy_prefix_union {α : Type} [DecidableEq α]
    (L : List (Finset α)) (B M : Nat) (hB : M ≤ B)
    (hsmall : ∀ C ∈ L, 4 * C.card < M) :
    ∀ acc : Finset α, 2 * acc.card ≤ B →
      (∀ C ∈ L, Disjoint C acc) → L.Pairwise Disjoint →
      (acc.card + (L.map Finset.card).sum = M) →
      ∃ sub : List (Finset α), (∀ C ∈ sub, C ∈ L) ∧
        let V' := acc ∪ sub.foldr (· ∪ ·) ∅
        2 * V'.card ≤ B ∧ M ≤ 4 * V'.card := by
  induction L with
  | nil =>
    intro acc hle _ _ hsum
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsum
    exact ⟨[], by simp, by simpa using hle, by simp [hsum]; omega⟩
  | cons C rest ih =>
    intro acc hle hdisj hpw hsum
    simp only [List.pairwise_cons] at hpw
    by_cases hfit : 2 * (acc ∪ C).card ≤ B
    · have hCdisj : Disjoint acc C := (hdisj C (List.mem_cons_self ..)).symm
      have hcard_u : (acc ∪ C).card = acc.card + C.card := Finset.card_union_of_disjoint hCdisj
      have hdisj' : ∀ D ∈ rest, Disjoint D (acc ∪ C) := fun D hD =>
        Finset.disjoint_union_right.2
          ⟨hdisj D (List.mem_cons_of_mem _ hD), (hpw.1 D hD).symm⟩
      have hsum' : (acc ∪ C).card + (rest.map Finset.card).sum = M := by
        simp only [List.map_cons, List.sum_cons] at hsum; omega
      rcases ih (fun D hD => hsmall D (List.mem_cons_of_mem _ hD)) (acc ∪ C) hfit hdisj' hpw.2 hsum'
        with ⟨sub, hsub, hVle, hVge⟩
      refine ⟨C :: sub, fun D hD => by
        rcases List.mem_cons.1 hD with rfl | hDs
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub D hDs), ?_, ?_⟩
      · simpa [List.foldr_cons, Finset.union_assoc] using hVle
      · simpa [List.foldr_cons, Finset.union_assoc] using hVge
    · have hCdisj : Disjoint acc C := (hdisj C (List.mem_cons_self ..)).symm
      have hcard_u : (acc ∪ C).card = acc.card + C.card := Finset.card_union_of_disjoint hCdisj
      have hCsmall : 4 * C.card < M := hsmall C (List.mem_cons_self ..)
      refine ⟨[], by simp, by simpa using hle, ?_⟩
      simp only [List.foldr_nil, Finset.union_empty]
      omega

/-- Helper: membership in `foldr (· ∪ ·) ∅`. -/
private theorem mem_foldr_union {α : Type} [DecidableEq α] (sub : List (Finset α)) (x : α) :
    x ∈ sub.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ sub, x ∈ C := by
  induction sub with
  | nil => simp
  | cons A r ihr =>
    change x ∈ A ∪ r.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ A :: r, x ∈ C
    rw [Finset.mem_union, ihr]; simp

/-- Pure-`ℕ` component-union lemma for `(p/q)`-balanced separators (used in `Lemma 9`):
any `(p/q)`-balanced separator `S` of `G[U]` (`p < q`, `q ≥ 1`) yields a union `V'` of components
of `G[U \ S]` with `2 * |V'| ≤ |U|`, `(q - p) * |U| ≤ q * |V'| + q * |S|` (in the large-component
case) or `|U| ≤ 4 * |V'| + |S|` (hence unconditionally `(q - p) * |U| ≤ 4 * q * |V'| + 4 * q * |S|`,
and for `3/4`-balanced separators directly `|U| ≤ 4 * |V'| + 4 * |S|`). -/
theorem exists_balanced_comp_union {n : Nat} {G : UFiniteGraph n} {U S : Finset (Fin n)}
    {p q : Nat} (hpq : p < q) (hsep : IsBalancedSep G U S p q) :
    ∃ V' : Finset (Fin n),
      V' ⊆ U \ S ∧
      (∀ u ∈ V', ∀ v ∈ U \ S, G.adj u v = true → v ∈ V') ∧
      2 * V'.card ≤ U.card ∧
      ((q - p) * U.card ≤ q * V'.card + q * S.card ∨ U.card ≤ 4 * V'.card + S.card) := by
  classical
  have hSsub : S ⊆ U := hsep.1
  have hcardUS : (U \ S).card + S.card = U.card := Finset.card_sdiff_add_card_eq_card hSsub
  by_cases hbig : ∃ C ∈ connectedComps G (U \ S), U.card < 2 * C.card
  · rcases hbig with ⟨C, hC, hCbig⟩
    have hspec := mem_connectedComps_spec hC
    have hCbnd : q * C.card ≤ p * U.card := hsep.2 C hC
    have hcardC : ((U \ S) \ C).card + C.card = (U \ S).card :=
      Finset.card_sdiff_add_card_eq_card hspec.2.1
    refine ⟨(U \ S) \ C, Finset.sdiff_subset, ?_, by omega, Or.inl ?_⟩
    · intro u hu v hv hadj
      rw [Finset.mem_sdiff] at hu ⊢
      exact ⟨hv, fun hvC => hu.2 (hspec.2.2.2 v hvC u hu.1 (by rw [G.symm]; exact hadj))⟩
    · have h1 : q * ((U \ S) \ C).card + q * C.card + q * S.card = q * U.card := by
        calc q * ((U \ S) \ C).card + q * C.card + q * S.card
            = q * (((U \ S) \ C).card + C.card + S.card) := by ring
          _ = q * U.card := by rw [hcardC, hcardUS]
      have hsub : (q - p) * U.card + p * U.card = q * U.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
      linarith
  · push Not at hbig
    by_cases hmed : ∃ C ∈ connectedComps G (U \ S), (U \ S).card ≤ 4 * C.card
    · rcases hmed with ⟨C, hC, hCmed⟩
      have hspec := mem_connectedComps_spec hC
      exact ⟨C, hspec.2.1, hspec.2.2.2, hbig C hC, Or.inr (by omega)⟩
    · push Not at hmed
      let L := (connectedComps G (U \ S)).toList
      have hnodup : L.Nodup := Finset.nodup_toList _
      have hpw : L.Pairwise Disjoint :=
        (List.pairwise_iff_getElem.2 fun i j hi hj hij => by
          have hiC : L[i] ∈ connectedComps G (U \ S) := Finset.mem_toList.1 (List.getElem_mem hi)
          have hjC : L[j] ∈ connectedComps G (U \ S) := Finset.mem_toList.1 (List.getElem_mem hj)
          have hne : L[i] ≠ L[j] := fun heq => by
            have := (List.nodup_iff_injective_getElem.1 hnodup)
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
            simp at this; omega
          exact connectedComps_pairwiseDisjoint G (U \ S) hiC hjC hne)
      have hsumL : (L.map Finset.card).sum = (U \ S).card := by
        rw [← sum_card_connectedComps G (U \ S)]
        have hfin : L.toFinset = connectedComps G (U \ S) := by ext C; simp [L]
        rw [← hfin]
        suffices ∀ l : List (Finset (Fin n)), l.Nodup → (l.map Finset.card).sum = ∑ C ∈ l.toFinset, C.card from
          this L hnodup
        intro l hl
        induction l with
        | nil => simp
        | cons A r ihr =>
          rw [List.nodup_cons] at hl
          rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), ihr hl.2]
      rcases exists_greedy_prefix_union L U.card (U \ S).card (by omega)
          (fun C hC => hmed C (Finset.mem_toList.1 hC)) ∅ (by simp) (by simp) hpw
          (by simp [hsumL]) with ⟨sub, hsub, hVle, hVge⟩
      let V' := sub.foldr (· ∪ ·) ∅
      have hVge' : (U \ S).card ≤ 4 * V'.card := by
        simpa [V'] using hVge
      refine ⟨V', ?_, ?_, by simpa [V'] using hVle, Or.inr (by omega)⟩
      · intro u hu; rcases (mem_foldr_union sub u).1 hu with ⟨C, hCs, huC⟩
        exact (mem_connectedComps_spec (Finset.mem_toList.1 (hsub C hCs))).2.1 huC
      · intro u hu v hv hadj
        rcases (mem_foldr_union sub u).1 hu with ⟨C, hCs, huC⟩
        exact (mem_foldr_union sub v).2 ⟨C, hCs,
          (mem_connectedComps_spec (Finset.mem_toList.1 (hsub C hCs))).2.2.2 u huC v hv hadj⟩

/-- Sharp `3/4`-balanced corollary of `exists_balanced_comp_union`. -/
theorem exists_three_fourths_comp_union {n : Nat} {G : UFiniteGraph n} {U S : Finset (Fin n)}
    (hsep : IsBalancedSep G U S 3 4) :
    ∃ V' : Finset (Fin n),
      V' ⊆ U \ S ∧
      (∀ u ∈ V', ∀ v ∈ U \ S, G.adj u v = true → v ∈ V') ∧
      2 * V'.card ≤ U.card ∧
      U.card ≤ 4 * V'.card + 4 * S.card := by
  rcases exists_balanced_comp_union (by omega : 3 < 4) hsep with ⟨V', h1, h2, h3, h4 | h4⟩
  · exact ⟨V', h1, h2, h3, by omega⟩
  · exact ⟨V', h1, h2, h3, by omega⟩

/-! ## Section 3: Rooted Trees, Tree Decompositions, Centroid Separator, and `Lemma 2` -/

/-- A finite rooted tree on `Fin m` (`m > 0`) indexed in topological preorder: node `0` is the
root, and every non-root node `t` has a parent `p` with `p.val < t.val`. -/
structure RootedTree (m : Nat) where
  /- Strictly positive node count. -/
  pos : 0 < m
  /- Parent pointer (`none` strictly at the root `0`). -/
  parent : Fin m → Option (Fin m)
  /- The root node `0` has no parent. -/
  root_none : parent ⟨0, pos⟩ = none
  /- Every non-root node has a parent with strictly smaller index. -/
  nonroot_parent : ∀ t : Fin m, t.val ≠ 0 → ∃ p : Fin m, parent t = some p ∧ p.val < t.val

/-- The designated root node `0` of a `RootedTree`. -/
def RootedTree.root {m : Nat} (T : RootedTree m) : Fin m := ⟨0, T.pos⟩

/-- Parent index is strictly smaller than child index. -/
theorem RootedTree.parent_lt {m : Nat} (T : RootedTree m) {t p : Fin m}
    (hp : T.parent t = some p) : p.val < t.val := by
  by_cases h0 : t.val = 0
  · have ht : t = ⟨0, T.pos⟩ := Fin.ext h0
    rw [ht, T.root_none] at hp; cases hp
  · rcases T.nonroot_parent t h0 with ⟨p', hp', hlt⟩
    rw [hp] at hp'; cases hp'; exact hlt

/-- Descendant preorder `u ≤_T v` (`v` is an ancestor of `u`, or `u = v`), matching Section 2.1. -/
inductive RootedTree.IsDescendantOf {m : Nat} (T : RootedTree m) : Fin m → Fin m → Prop where
  /- Reflexivity: `u ≤_T u`. -/
  | refl (u : Fin m) : T.IsDescendantOf u u
  /- Step upward to parent: if `parent u = some p` and `p ≤_T v` then `u ≤_T v`. -/
  | step {u p v : Fin m} (hp : T.parent u = some p) (h : T.IsDescendantOf p v) :
      T.IsDescendantOf u v

/-- Strict descendant relation `u <_T v`. -/
def RootedTree.IsStrictDescendantOf {m : Nat} (T : RootedTree m) (u v : Fin m) : Prop :=
  T.IsDescendantOf u v ∧ u ≠ v

/-- Ancestors have smaller-or-equal indices (`u ≤_T v → v.val ≤ u.val`). -/
theorem RootedTree.IsDescendantOf.val_le {m : Nat} {T : RootedTree m} {u v : Fin m}
    (h : T.IsDescendantOf u v) : v.val ≤ u.val := by
  induction h with | refl _ => exact Nat.le_refl _ | step hp _ ih => exact le_trans ih (Nat.le_of_lt (T.parent_lt hp))

/-- Transitivity of `IsDescendantOf`. -/
theorem RootedTree.IsDescendantOf.trans {m : Nat} {T : RootedTree m} {u v w : Fin m}
    (h₁ : T.IsDescendantOf u v) (h₂ : T.IsDescendantOf v w) : T.IsDescendantOf u w := by
  induction h₁ with | refl _ => exact h₂ | step hp _ ih => exact .step hp (ih h₂)

/-- Antisymmetry of `IsDescendantOf`. -/
theorem RootedTree.IsDescendantOf.antisymm {m : Nat} {T : RootedTree m} {u v : Fin m}
    (h₁ : T.IsDescendantOf u v) (h₂ : T.IsDescendantOf v u) : u = v :=
  Fin.ext (Nat.le_antisymm h₂.val_le h₁.val_le)

/-- Strict descendant implies strict index inequality `v.val < u.val`. -/
theorem RootedTree.IsStrictDescendantOf.val_lt {m : Nat} {T : RootedTree m} {u v : Fin m}
    (h : T.IsStrictDescendantOf u v) : v.val < u.val :=
  Nat.lt_of_le_of_ne h.1.val_le (fun heq => h.2 (Fin.ext heq.symm))

/-- Every node is a descendant of the root `T.root`. -/
theorem RootedTree.isDescendantOf_root {m : Nat} (T : RootedTree m) (u : Fin m) :
    T.IsDescendantOf u T.root := by
  suffices ∀ k (u : Fin m), u.val = k → T.IsDescendantOf u T.root from this u.val u rfl
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu; by_cases h0 : u.val = 0
    · have : u = T.root := Fin.ext h0; rw [this]; exact .refl _
    · rcases T.nonroot_parent u h0 with ⟨p, hp, hlt⟩; exact .step hp (ih p.val (hu ▸ hlt) p rfl)

/-- Ancestors of any node `u` are linearly ordered by `IsDescendantOf`. -/
theorem RootedTree.ancestors_linear {m : Nat} {T : RootedTree m} {u v₁ v₂ : Fin m}
    (h₁ : T.IsDescendantOf u v₁) (h₂ : T.IsDescendantOf u v₂) :
    T.IsDescendantOf v₁ v₂ ∨ T.IsDescendantOf v₂ v₁ := by
  induction h₁ with
  | refl _ => exact Or.inl h₂
  | step hp h1 ih =>
    cases h₂ with | refl _ => exact Or.inr (.step hp h1) | step hp2 h2 => rw [hp] at hp2; cases hp2; exact ih h2

/-- If `u <_T v`, there is a unique child `c` of `v` with `u ≤_T c`. -/
theorem RootedTree.exists_child_of_strict {m : Nat} {T : RootedTree m} {u v : Fin m}
    (h : T.IsStrictDescendantOf u v) : ∃ c : Fin m, T.parent c = some v ∧ T.IsDescendantOf u c := by
  rcases h with ⟨hdesc, hne⟩
  induction hdesc with
  | refl _ => exact False.elim (hne rfl)
  | @step u₀ p₀ v₀ hp _ ih =>
    by_cases hpv : p₀ = v₀
    · subst hpv; exact ⟨u₀, hp, .refl _⟩
    · rcases ih hpv with ⟨c, hpc, huc⟩; exact ⟨c, hpc, .step hp huc⟩

/-- If `u ≤_T v` and `u ≠ v`, then `parent u = some p` satisfies `p ≤_T v`. -/
theorem RootedTree.parent_isDescendantOf {m : Nat} {T : RootedTree m} {u p v : Fin m}
    (h : T.IsDescendantOf u v) (hne : u ≠ v) (hp : T.parent u = some p) : T.IsDescendantOf p v := by
  cases h with | refl _ => exact False.elim (hne rfl) | step hp' hrest => rw [hp] at hp'; cases hp'; exact hrest

/-- Path from `T.root` down to node `t` (inclusive of both endpoints). -/
def RootedTree.pathFromRoot {m : Nat} (T : RootedTree m) (t : Fin m) : List (Fin m) :=
  match hp : T.parent t with
  | none => [t]
  | some p =>
    have : p.val < t.val := T.parent_lt hp
    T.pathFromRoot p ++ [t]
termination_by t.val

/-- Every node on `pathFromRoot t` is an ancestor of `t`. -/
theorem RootedTree.mem_pathFromRoot_iff {m : Nat} (T : RootedTree m) (t s : Fin m) :
    s ∈ T.pathFromRoot t ↔ T.IsDescendantOf t s := by
  suffices ∀ k (t : Fin m), t.val = k → (s ∈ T.pathFromRoot t ↔ T.IsDescendantOf t s) from
    this t.val t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t ht
    rw [RootedTree.pathFromRoot]
    split
    · next hp =>
      simp only [List.mem_singleton]
      exact ⟨fun h => h ▸ RootedTree.IsDescendantOf.refl _,
        fun h => by cases h with | refl _ => rfl | step hp' _ => rw [hp] at hp'; cases hp'⟩
    · next p hp =>
      have hlt : p.val < t.val := T.parent_lt hp
      rw [List.mem_append, List.mem_singleton, ih p.val (ht ▸ hlt) p rfl]
      exact ⟨fun h => h.elim (RootedTree.IsDescendantOf.step hp) (fun h => h ▸ .refl _),
        fun h => by cases h with
          | refl _ => exact Or.inr rfl
          | step hp' hr => rw [hp] at hp'; cases hp'; exact Or.inl hr⟩

/-- Subtree rooted at `t`: all nodes `s` with `s ≤_T t`. -/
noncomputable def RootedTree.subtree {m : Nat} (T : RootedTree m) (t : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun s => @decide (T.IsDescendantOf s t) (Classical.propDecidable _)

/-- Membership in `RootedTree.subtree`. -/
theorem RootedTree.mem_subtree {m : Nat} (T : RootedTree m) (t s : Fin m) :
    s ∈ T.subtree t ↔ T.IsDescendantOf s t := by simp [RootedTree.subtree]

/-- A tree decomposition `T = (T, b)` of induced subgraph `G[V]` (Section 2.1 of Colnet 2024),
storing each vertex's unique highest bag `topNode v` (`t_v`). -/
structure TreeDecomp {n : Nat} (G : UFiniteGraph n) (V : Finset (Fin n)) where
  /- Number of tree nodes. -/
  numNodes : Nat
  /- Underlying rooted tree. -/
  tree : RootedTree numNodes
  /- Bag function mapping each tree node to a subset of `V`. -/
  bag : Fin numNodes → Finset (Fin n)
  /- Every bag is contained in `V`. -/
  bag_subset : ∀ t, bag t ⊆ V
  /- Highest tree node `t_v` whose bag contains `v`. -/
  topNode : Fin n → Fin numNodes
  /- Every vertex `v ∈ V` belongs to its highest bag `bag (topNode v)`. -/
  topNode_mem : ∀ v ∈ V, v ∈ bag (topNode v)
  /- Every bag containing `v ∈ V` is a descendant of `topNode v`. -/
  mem_bag_le_topNode : ∀ v ∈ V, ∀ t, v ∈ bag t → tree.IsDescendantOf t (topNode v)
  /- Running-intersection upward closure: every bag `t ≠ topNode v` containing `v` passes `v`
  to its parent. -/
  mem_bag_parent : ∀ v ∈ V, ∀ t p, v ∈ bag t → t ≠ topNode v →
    tree.parent t = some p → v ∈ bag p
  /- Edge coverage: every edge of `G[V]` is contained in at least one bag. -/
  cover_edges : ∀ u ∈ V, ∀ v ∈ V, G.adj u v = true → ∃ t, u ∈ bag t ∧ v ∈ bag t

/-- Running-intersection path property: if `v ∈ bag s` and `s ≤_T t ≤_T topNode v`, then
`v ∈ bag t`. -/
theorem TreeDecomp.mem_bag_of_between {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {v : Fin n} (hv : v ∈ V) {s t : Fin TD.numNodes}
    (hs : v ∈ TD.bag s) (hst : TD.tree.IsDescendantOf s t)
    (ht : TD.tree.IsDescendantOf t (TD.topNode v)) : v ∈ TD.bag t := by
  induction hst with
  | refl _ => exact hs
  | step hp hrest ih =>
    rename_i s₀ p₀ t₀
    by_cases hstop : s₀ = TD.topNode v
    · subst hstop
      have heq : TD.topNode v = t₀ := (RootedTree.IsDescendantOf.step hp hrest).antisymm ht
      rw [← heq]; exact hs
    · exact ih (TD.mem_bag_parent v hv s₀ p₀ hs hstop hp) ht

/-- Uniqueness of `topNode v`. -/
theorem TreeDecomp.topNode_unique {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {v : Fin n} (hv : v ∈ V) {t : Fin TD.numNodes}
    (ht : v ∈ TD.bag t) (hmax : ∀ s, v ∈ TD.bag s → TD.tree.IsDescendantOf s t) :
    t = TD.topNode v :=
  (TD.mem_bag_le_topNode v hv t ht).antisymm (hmax (TD.topNode v) (TD.topNode_mem v hv))

/-- Union `b↓(t)` of all bags in the subtree rooted at `t`. -/
noncomputable def TreeDecomp.subBag {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (t : Fin TD.numNodes) : Finset (Fin n) :=
  (TD.tree.subtree t).biUnion TD.bag

/-- Membership in `TreeDecomp.subBag`. -/
theorem TreeDecomp.mem_subBag {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (t : Fin TD.numNodes) (v : Fin n) :
    v ∈ TD.subBag t ↔ ∃ s, TD.tree.IsDescendantOf s t ∧ v ∈ TD.bag s := by
  simp [TreeDecomp.subBag, RootedTree.mem_subtree]

/-- Every `subBag t` is contained in `V`. -/
theorem TreeDecomp.subBag_subset {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (t : Fin TD.numNodes) : TD.subBag t ⊆ V := fun v hv => by
  rcases (TD.mem_subBag t v).1 hv with ⟨s, _, hvs⟩; exact TD.bag_subset s hvs

/-- The root's `subBag` equals all of `V`. -/
theorem TreeDecomp.subBag_root {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) : TD.subBag TD.tree.root = V := by
  ext v; rw [TD.mem_subBag]
  exact ⟨fun ⟨s, _, hvs⟩ => TD.bag_subset s hvs,
         fun hv => ⟨TD.topNode v, TD.tree.isDescendantOf_root _, TD.topNode_mem v hv⟩⟩

/-- Width of a tree decomposition: `max_t |b(t)|` (`tw = min width - 1`). -/
def TreeDecomp.width {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) : Nat :=
  Finset.univ.sup fun t => (TD.bag t).card

/-- Every bag has size at most `TD.width`. -/
theorem TreeDecomp.card_bag_le_width {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (t : Fin TD.numNodes) : (TD.bag t).card ≤ TD.width :=
  Finset.le_sup (f := fun s => (TD.bag s).card) (Finset.mem_univ t)

/-- Restricting a tree decomposition of `G[V]` to a subset `U ⊆ V` (`T - S` in Lemma 7 and
`(T, V ∩ b)` in Lemma 15), preserving the exact tree and `topNode` map. -/
def TreeDecomp.restrict {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (U : Finset (Fin n)) (hU : U ⊆ V) : TreeDecomp G U where
  numNodes := TD.numNodes
  tree := TD.tree
  bag t := TD.bag t ∩ U
  bag_subset _ := Finset.inter_subset_right
  topNode := TD.topNode
  topNode_mem v hv := Finset.mem_inter.2 ⟨TD.topNode_mem v (hU hv), hv⟩
  mem_bag_le_topNode v hv t hvt := TD.mem_bag_le_topNode v (hU hv) t (Finset.mem_inter.1 hvt).1
  mem_bag_parent v hv t p hvt hne hp :=
    Finset.mem_inter.2 ⟨TD.mem_bag_parent v (hU hv) t p (Finset.mem_inter.1 hvt).1 hne hp, hv⟩
  cover_edges u hu v hv hadj := by
    rcases TD.cover_edges u (hU hu) v (hU hv) hadj with ⟨t, hut, hvt⟩
    exact ⟨t, Finset.mem_inter.2 ⟨hut, hu⟩, Finset.mem_inter.2 ⟨hvt, hv⟩⟩

/-- Restricting a tree decomposition never increases width. -/
theorem TreeDecomp.width_restrict_le {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (U : Finset (Fin n)) (hU : U ⊆ V) :
    (TD.restrict U hU).width ≤ TD.width :=
  Finset.sup_le fun t _ => le_trans (Finset.card_le_card Finset.inter_subset_left) (TD.card_bag_le_width t)

/-- A tree decomposition of a supergraph `G₂` is also a tree decomposition of any subgraph `G₁`. -/
def TreeDecomp.ofSubgraph {n : Nat} {G₁ G₂ : UFiniteGraph n} {V : Finset (Fin n)}
    (hsub : ∀ u v, G₁.adj u v = true → G₂.adj u v = true)
    (TD : TreeDecomp G₂ V) : TreeDecomp G₁ V where
  numNodes := TD.numNodes
  tree := TD.tree
  bag := TD.bag
  bag_subset := TD.bag_subset
  topNode := TD.topNode
  topNode_mem := TD.topNode_mem
  mem_bag_le_topNode := TD.mem_bag_le_topNode
  mem_bag_parent := TD.mem_bag_parent
  cover_edges u hu v hv hadj := TD.cover_edges u hu v hv (hsub u v hadj)

/-- If vertex `v` appears in both `subBag t` and some bag outside `subtree t`, then `v ∈ bag t`. -/
theorem TreeDecomp.mem_bag_of_in_and_out_subtree {n : Nat} {G : UFiniteGraph n}
    {V : Finset (Fin n)} (TD : TreeDecomp G V) {t s₁ s₂ : Fin TD.numNodes} {v : Fin n}
    (hs₁ : TD.tree.IsDescendantOf s₁ t) (hv₁ : v ∈ TD.bag s₁)
    (hs₂ : ¬ TD.tree.IsDescendantOf s₂ t) (hv₂ : v ∈ TD.bag s₂) :
    v ∈ TD.bag t := by
  have hvV := TD.bag_subset s₁ hv₁
  have h1 := TD.mem_bag_le_topNode v hvV s₁ hv₁
  have h2 := TD.mem_bag_le_topNode v hvV s₂ hv₂
  rcases TD.tree.ancestors_linear hs₁ h1 with ht_le | htop_le
  · exact TD.mem_bag_of_between hvV hv₁ hs₁ ht_le
  · exact False.elim (hs₂ (h2.trans htop_le))

/-- If vertex `v` appears in both `subBag c` (for child `c` of `t`) and outside `subtree c`,
then `v ∈ bag t`. -/
theorem TreeDecomp.mem_bag_of_in_and_out_child {n : Nat} {G : UFiniteGraph n}
    {V : Finset (Fin n)} (TD : TreeDecomp G V) {t c s₁ s₂ : Fin TD.numNodes} {v : Fin n}
    (hpc : TD.tree.parent c = some t)
    (hs₁ : TD.tree.IsDescendantOf s₁ c) (hv₁ : v ∈ TD.bag s₁)
    (hs₂ : ¬ TD.tree.IsDescendantOf s₂ c) (hv₂ : v ∈ TD.bag s₂) :
    v ∈ TD.bag t := by
  have hvV := TD.bag_subset s₁ hv₁
  have h1 := TD.mem_bag_le_topNode v hvV s₁ hv₁
  have h2 := TD.mem_bag_le_topNode v hvV s₂ hv₂
  rcases TD.tree.ancestors_linear hs₁ h1 with hc_le | htop_le
  · have hcne : c ≠ TD.topNode v := fun heq => hs₂ (heq ▸ h2)
    have ht_le := TD.tree.parent_isDescendantOf hc_le hcne hpc
    exact TD.mem_bag_of_between hvV hv₁ (hs₁.trans (.step hpc (.refl t))) ht_le
  · exact False.elim (hs₂ (h2.trans htop_le))

/-- Fundamental subtree separator property: no edge connects `subBag t \ bag t` to `V \ subBag t`. -/
theorem TreeDecomp.no_edge_across_subtree {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (t : Fin TD.numNodes) {u w : Fin n}
    (hu_in : u ∈ TD.subBag t) (hu_not : u ∉ TD.bag t)
    (hwV : w ∈ V) (hw_out : w ∉ TD.subBag t) : G.adj u w = false := by
  by_contra h; simp only [Bool.not_eq_false] at h
  rcases TD.cover_edges u (TD.subBag_subset t hu_in) w hwV h with ⟨s, hus, hws⟩
  by_cases hst : TD.tree.IsDescendantOf s t
  · exact hw_out ((TD.mem_subBag t w).2 ⟨s, hst, hws⟩)
  · rcases (TD.mem_subBag t u).1 hu_in with ⟨s₁, hs₁, hus₁⟩
    exact hu_not (TD.mem_bag_of_in_and_out_subtree hs₁ hus₁ hst hus)

/-- Fundamental child separator property: for `parent c = some t`, no edge connects
`subBag c \ bag t` to `V \ subBag c`. -/
theorem TreeDecomp.no_edge_across_child {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {t c : Fin TD.numNodes} (hpc : TD.tree.parent c = some t)
    {u w : Fin n} (hu_in : u ∈ TD.subBag c) (hu_not : u ∉ TD.bag t)
    (hwV : w ∈ V) (hw_out : w ∉ TD.subBag c) : G.adj u w = false := by
  by_contra h; simp only [Bool.not_eq_false] at h
  rcases TD.cover_edges u (TD.subBag_subset c hu_in) w hwV h with ⟨s, hus, hws⟩
  by_cases hsc : TD.tree.IsDescendantOf s c
  · exact hw_out ((TD.mem_subBag c w).2 ⟨s, hsc, hws⟩)
  · rcases (TD.mem_subBag c u).1 hu_in with ⟨s₁, hs₁, hus₁⟩
    exact hu_not (TD.mem_bag_of_in_and_out_child hpc hs₁ hus₁ hsc hus)

/-- No path in `G[V \ bag t]` crosses between `subBag t` and `V \ subBag t`. -/
theorem TreeDecomp.not_reach_across_subtree {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (t : Fin TD.numNodes) {u w : Fin n}
    (hreach : ReachIn G (V \ TD.bag t) u w) (hu_in : u ∈ TD.subBag t) :
    w ∈ TD.subBag t := by
  induction hreach with
  | refl _ => exact hu_in
  | @step a b _ hu hadj hvw ih =>
    have hb_in : b ∈ TD.subBag t := by
      by_contra hb_out
      have hf := TD.no_edge_across_subtree t hu_in (Finset.mem_sdiff.1 hu).2
        (Finset.mem_sdiff.1 hvw.mem_left).1 hb_out
      rw [hadj] at hf; cases hf
    exact ih hb_in

/-- No path in `G[V \ bag t]` crosses between `subBag c` and `V \ subBag c` for `parent c = some t`. -/
theorem TreeDecomp.not_reach_across_child {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {t c : Fin TD.numNodes} (hpc : TD.tree.parent c = some t)
    {u w : Fin n} (hreach : ReachIn G (V \ TD.bag t) u w) (hu_in : u ∈ TD.subBag c) :
    w ∈ TD.subBag c := by
  induction hreach with
  | refl _ => exact hu_in
  | @step a b _ hu hadj hvw ih =>
    have hb_in : b ∈ TD.subBag c := by
      by_contra hb_out
      have hf := TD.no_edge_across_child hpc hu_in (Finset.mem_sdiff.1 hu).2
        (Finset.mem_sdiff.1 hvw.mem_left).1 hb_out
      rw [hadj] at hf; cases hf
    exact ih hb_in

/-- **Tree-Decomposition Centroid Separator Theorem (`[Colnet24-E5]`):**
Every tree decomposition `TD` of `G[V]` has a centroid node `t` whose bag `TD.bag t` is a
`1/2`-balanced separator of `G[V]`. Pure `ℕ`, zero external graph-minor black boxes. -/
theorem treeDecomp_exists_half_balanced_sep {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) :
    ∃ t : Fin TD.numNodes, IsBalancedSep G V (TD.bag t) 1 2 := by
  classical
  by_cases hV : V.card = 0
  · refine ⟨TD.tree.root, TD.bag_subset _, fun C hC => ?_⟩
    have hVe : V = ∅ := Finset.card_eq_zero.1 hV; subst hVe; simp [connectedComps] at hC
  · let heavy := Finset.univ.filter fun t : Fin TD.numNodes => V.card < 2 * (TD.subBag t).card
    have hroot : TD.tree.root ∈ heavy := by
      simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, TD.subBag_root]; omega
    rcases finset_exists_max heavy (fun s => s.val) ⟨_, hroot⟩ with ⟨t, ht_mem, ht_max⟩
    simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
    refine ⟨t, TD.bag_subset t, fun C hC => ?_⟩
    have hspec := mem_connectedComps_spec hC
    rcases hspec.1 with ⟨v₀, hv₀C⟩
    have hv₀_sd := Finset.mem_sdiff.1 (hspec.2.1 hv₀C)
    by_cases hv₀_in : v₀ ∈ TD.subBag t
    · rcases (TD.mem_subBag t v₀).1 hv₀_in with ⟨s, hst, hv₀s⟩
      have hsne : s ≠ t := fun heq => hv₀_sd.2 (heq ▸ hv₀s)
      rcases TD.tree.exists_child_of_strict ⟨hst, hsne⟩ with ⟨c, hpc, hsc⟩
      have hv₀_c : v₀ ∈ TD.subBag c := (TD.mem_subBag c v₀).2 ⟨s, hsc, hv₀s⟩
      have hC_sub_c : C ⊆ TD.subBag c := fun w hwC =>
        TD.not_reach_across_child hpc ((hspec.2.2.1 v₀ hv₀C w hwC).mono hspec.2.1) hv₀_c
      have hc_not : ¬ c ∈ heavy := fun hcm => by
        have hle := ht_max c hcm; have hlt := TD.tree.parent_lt hpc; omega
      simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc_not
      have hle := Finset.card_le_card hC_sub_c; omega
    · have hC_sub_out : C ⊆ V \ TD.subBag t := fun w hwC =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 (hspec.2.1 hwC)).1, fun hw_in =>
          hv₀_in (TD.not_reach_across_subtree t ((hspec.2.2.1 w hwC v₀ hv₀C).mono hspec.2.1) hw_in)⟩
      have hcard_out : (V \ TD.subBag t).card + (TD.subBag t).card = V.card :=
        Finset.card_sdiff_add_card_eq_card (TD.subBag_subset t)
      have hle := Finset.card_le_card hC_sub_out; omega

/-- Every tree decomposition has width at least `s_{1/2}(G[V])` and at least `s_{3/4}(G[V])`. -/
theorem minBalancedSepSize_le_treeDecomp_width {n : Nat} {G : UFiniteGraph n}
    {V : Finset (Fin n)} (TD : TreeDecomp G V) :
    minBalancedSepSize G V 1 2 ≤ TD.width ∧ minBalancedSepSize G V 3 4 ≤ TD.width := by
  rcases treeDecomp_exists_half_balanced_sep TD with ⟨t, ht⟩
  exact ⟨le_trans (minBalancedSepSize_le ht) (TD.card_bag_le_width t),
    le_trans (minBalancedSepSize_le (ht.mono_ratio (by omega) (by omega))) (TD.card_bag_le_width t)⟩

/-- **`Lemma 2` (Colnet 2024):** For any non-empty connected vertex subset `R ⊆ V` of `G[V]` and
tree decomposition `TD`, there is a unique highest node `tR` whose bag intersects `R`, and every
bag intersecting `R` is a descendant of `tR`. -/
theorem exists_unique_highest_bag {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {R : Finset (Fin n)} (hne : R.Nonempty) (hRsub : R ⊆ V)
    (hconn : IsConnectedIn G R) :
    ∃! tR : Fin TD.numNodes,
      (TD.bag tR ∩ R).Nonempty ∧
      ∀ t : Fin TD.numNodes, (TD.bag t ∩ R).Nonempty → TD.tree.IsDescendantOf t tR := by
  classical
  let hit := Finset.univ.filter fun t : Fin TD.numNodes => (TD.bag t ∩ R).Nonempty
  have hhit_ne : hit.Nonempty := by
    rcases hne with ⟨v₀, hv₀⟩
    exact ⟨TD.topNode v₀, by
      simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v₀, Finset.mem_inter.2 ⟨TD.topNode_mem v₀ (hRsub hv₀), hv₀⟩⟩⟩
  rcases finset_exists_min hit (fun s => s.val) hhit_ne with ⟨tR, htR_mem, htR_min⟩
  simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at htR_mem
  have htop : ∀ t : Fin TD.numNodes, (TD.bag t ∩ R).Nonempty → TD.tree.IsDescendantOf t tR := by
    intro t ht; by_contra hnot
    let common := Finset.univ.filter fun s : Fin TD.numNodes =>
      TD.tree.IsDescendantOf tR s ∧ TD.tree.IsDescendantOf t s
    have hcommon_ne : common.Nonempty := ⟨TD.tree.root, by
      simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨TD.tree.isDescendantOf_root tR, TD.tree.isDescendantOf_root t⟩⟩
    rcases finset_exists_max common (fun s => s.val) hcommon_ne with ⟨a, ha_mem, ha_max⟩
    simp only [common, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
    have ha_ne_tR : tR ≠ a := fun heq => hnot (heq ▸ ha_mem.2)
    have ha_lt : a.val < tR.val := RootedTree.IsStrictDescendantOf.val_lt ⟨ha_mem.1, ha_ne_tR⟩
    have ha_empty : ¬ (TD.bag a ∩ R).Nonempty := fun hahit => by
      have hle := htR_min a (by simpa [hit] using hahit); omega
    rcases TD.tree.exists_child_of_strict ⟨ha_mem.1, ha_ne_tR⟩ with ⟨c, hpc, htR_c⟩
    have ht_not_c : ¬ TD.tree.IsDescendantOf t c := fun htc => by
      have hle := ha_max c (by simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
                               exact ⟨htR_c, htc⟩)
      have hlt := TD.tree.parent_lt hpc; omega
    rcases htR_mem with ⟨u, hu⟩; rcases Finset.mem_inter.1 hu with ⟨hu_bag, huR⟩
    rcases ht with ⟨v, hv⟩; rcases Finset.mem_inter.1 hv with ⟨hv_bag, hvR⟩
    have hu_subc : u ∈ TD.subBag c := (TD.mem_subBag c u).2 ⟨tR, htR_c, hu_bag⟩
    have hv_not_subc : v ∉ TD.subBag c := fun hv_subc => by
      rcases (TD.mem_subBag c v).1 hv_subc with ⟨s₁, hs₁c, hvs₁⟩
      exact ha_empty ⟨v, Finset.mem_inter.2
        ⟨TD.mem_bag_of_in_and_out_child hpc hs₁c hvs₁ ht_not_c hv_bag, hvR⟩⟩
    have hR_sub_sd : R ⊆ V \ TD.bag a := fun w hwR =>
      Finset.mem_sdiff.2 ⟨hRsub hwR, fun hwa => ha_empty ⟨w, Finset.mem_inter.2 ⟨hwa, hwR⟩⟩⟩
    exact hv_not_subc (TD.not_reach_across_child hpc ((hconn u huR v hvR).mono hR_sub_sd) hu_subc)
  exact ⟨tR, ⟨htR_mem, htop⟩, fun t' ⟨ht'ne, ht'top⟩ => (htop t' ht'ne).antisymm (ht'top tR htR_mem)⟩

/-- **`[Colnet24-E4]` Maximality Identity (`Lemma 6` clarification):**
If `tR` is the unique highest bag intersecting `R ⊆ V` and `y ∈ TD.bag tR ∩ R`, then
`TD.topNode y = tR`. -/
theorem topNode_eq_highestBag_of_mem {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {R : Finset (Fin n)} (hRsub : R ⊆ V) {tR : Fin TD.numNodes}
    (htop : ∀ t : Fin TD.numNodes, (TD.bag t ∩ R).Nonempty → TD.tree.IsDescendantOf t tR)
    {y : Fin n} (hy_bag : y ∈ TD.bag tR) (hy_R : y ∈ R) : TD.topNode y = tR :=
  (htop (TD.topNode y) ⟨y, Finset.mem_inter.2 ⟨TD.topNode_mem y (hRsub hy_R), hy_R⟩⟩).antisymm
    (TD.mem_bag_le_topNode y (hRsub hy_R) tR hy_bag)

/-- Every variable `x ∈ R` has `topNode x ≤_T tR`. -/
theorem topNode_le_highestBag_of_mem {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {R : Finset (Fin n)} (hRsub : R ⊆ V) {tR : Fin TD.numNodes}
    (htop : ∀ t : Fin TD.numNodes, (TD.bag t ∩ R).Nonempty → TD.tree.IsDescendantOf t tR)
    {x : Fin n} (hx_R : x ∈ R) : TD.tree.IsDescendantOf (TD.topNode x) tR :=
  htop (TD.topNode x) ⟨x, Finset.mem_inter.2 ⟨TD.topNode_mem x (hRsub hx_R), hx_R⟩⟩

/-! ## Section 4: `DecisionDNNF` Circuits, `DM02.IsDDNNF` Embedding, and `Lemma 7` -/

/-- A single vertex in a `DecisionDNNF` DAG (Section 2.2 of Colnet 2024). -/
inductive DecDNNFNode (n : Nat) where
  /- Constant sink (`0`-sink or `1`-sink). -/
  | sink (b : Bool)
  /- Decision node on variable `v` with `0`-child `lo` and `1`-child `hi`. -/
  | dec (v : Fin n) (lo hi : Nat)
  /- Decomposable conjunction node with children `kids`. -/
  | andNode (kids : List Nat)
  deriving DecidableEq, Repr

/-- Outgoing child indices of a `DecDNNFNode`. -/
def DecDNNFNode.children {n : Nat} : DecDNNFNode n → List Nat
  | .sink _ => []
  | .dec _ lo hi => [lo, hi]
  | .andNode kids => kids

/-- A topologically ordered `DecisionDNNF` DAG over `n` Boolean variables. -/
structure DecisionDNNF (n : Nat) where
  /- Bottom-up node table (children of index `i` satisfy `c < i`). -/
  nodes : List (DecDNNFNode n)
  /- Root (source) node index. -/
  root : Nat
  deriving DecidableEq, Repr

/-- Vertex count (size) of a `DecisionDNNF` DAG. -/
def DecisionDNNF.size {n : Nat} (C : DecisionDNNF n) : Nat := C.nodes.length

/-- Evaluates vertex `i` of a `DecisionDNNF` table under assignment `x`. -/
def decEvalAt {n : Nat} (nodes : List (DecDNNFNode n)) (x : Fin n → Bool) (i : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.sink b) => b
  | some (.dec v lo hi) =>
      if x v then (if _h : hi < i then decEvalAt nodes x hi else false)
      else (if _h : lo < i then decEvalAt nodes x lo else false)
  | some (.andNode kids) =>
      kids.all fun c => if _h : c < i then decEvalAt nodes x c else false
termination_by i

/-- Root evaluation of a `DecisionDNNF` circuit. -/
def evalDecDNNF {n : Nat} (C : DecisionDNNF n) (x : Fin n → Bool) : Bool :=
  decEvalAt C.nodes x C.root

/-- Syntactic variable support `var(i)` of vertex `i` in a `DecisionDNNF` table. -/
def decVarsAt {n : Nat} (nodes : List (DecDNNFNode n)) (i : Nat) : Finset (Fin n) :=
  match nodes[i]? with
  | none => ∅
  | some (.sink _) => ∅
  | some (.dec v lo hi) =>
      insert v ((if _h : lo < i then decVarsAt nodes lo else ∅) ∪
        (if _h : hi < i then decVarsAt nodes hi else ∅))
  | some (.andNode kids) =>
      unionFinsets kids fun c => if _h : c < i then decVarsAt nodes c else ∅
termination_by i

/-- Local well-formedness of a node table `nodes`. -/
def DecTableWF {n : Nat} (nodes : List (DecDNNFNode n)) : Prop :=
  (∀ (i : Nat) (nd : DecDNNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i) ∧
  (∀ (i : Nat) (v : Fin n) (lo hi : Nat), nodes[i]? = some (DecDNNFNode.dec v lo hi) →
    v ∉ decVarsAt nodes lo ∧ v ∉ decVarsAt nodes hi) ∧
  (∀ (i : Nat) (kids : List Nat), nodes[i]? = some (DecDNNFNode.andNode kids) →
    kids ≠ [] ∧
    ∀ p q : Fin kids.length, p.val < q.val →
      Disjoint (decVarsAt nodes kids[p]) (decVarsAt nodes kids[q]))

/-- Full well-formedness of a `DecisionDNNF` DAG. -/
def DecWellFormed {n : Nat} (C : DecisionDNNF n) : Prop :=
  C.root < C.nodes.length ∧ DecTableWF C.nodes

/-- Exact `decEvalAt` equation for a `sink` node. -/
theorem decEvalAt_sink {n : Nat} (nodes : List (DecDNNFNode n)) (x : Fin n → Bool)
    {i : Nat} {b : Bool} (h : nodes[i]? = some (.sink b)) : decEvalAt nodes x i = b := by
  rw [decEvalAt, h]

/-- Exact `decEvalAt` equation for a `dec` node with valid children. -/
theorem decEvalAt_dec {n : Nat} {nodes : List (DecDNNFNode n)} (x : Fin n → Bool)
    {i : Nat} {v : Fin n} {lo hi : Nat} (h : nodes[i]? = some (.dec v lo hi))
    (hlo : lo < i) (hhi : hi < i) :
    decEvalAt nodes x i = if x v then decEvalAt nodes x hi else decEvalAt nodes x lo := by
  rw [decEvalAt, h]; simp [hlo, hhi]

/-- Exact `decEvalAt` equation for an `andNode` with valid children. -/
theorem decEvalAt_andNode {n : Nat} {nodes : List (DecDNNFNode n)} (x : Fin n → Bool)
    {i : Nat} {kids : List Nat} (h : nodes[i]? = some (.andNode kids))
    (hlt : ∀ c ∈ kids, c < i) : decEvalAt nodes x i = kids.all (decEvalAt nodes x) := by
  rw [decEvalAt, h]; dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.all_eq_true]
  exact ⟨fun hf c hc => by have := hf c hc; simp [hlt c hc] at this; exact this,
         fun hf c hc => by simp [hlt c hc, hf c hc]⟩

/-- Exact `decVarsAt` equation for a `sink` node. -/
theorem decVarsAt_sink {n : Nat} (nodes : List (DecDNNFNode n)) {i : Nat} {b : Bool}
    (h : nodes[i]? = some (.sink b)) : decVarsAt nodes i = ∅ := by rw [decVarsAt, h]

/-- Exact `decVarsAt` equation for a `dec` node with valid children. -/
theorem decVarsAt_dec {n : Nat} {nodes : List (DecDNNFNode n)} {i : Nat} {v : Fin n}
    {lo hi : Nat} (h : nodes[i]? = some (.dec v lo hi)) (hlo : lo < i) (hhi : hi < i) :
    decVarsAt nodes i = insert v (decVarsAt nodes lo ∪ decVarsAt nodes hi) := by
  rw [decVarsAt, h]; simp [hlo, hhi]

/-- Exact `decVarsAt` equation for an `andNode` with valid children. -/
theorem decVarsAt_andNode {n : Nat} {nodes : List (DecDNNFNode n)} {i : Nat} {kids : List Nat}
    (h : nodes[i]? = some (.andNode kids)) (hlt : ∀ c ∈ kids, c < i) :
    decVarsAt nodes i = unionFinsets kids (decVarsAt nodes) := by
  rw [decVarsAt, h]; exact unionFinsets_congr fun c hc => by simp [hlt c hc]

/-- Variable locality for `decEvalAt`. -/
theorem decEvalAt_eq_of_agree_on_vars {n : Nat} (nodes : List (DecDNNFNode n)) (i : Nat)
    (x y : Fin n → Bool) (hagree : ∀ v ∈ decVarsAt nodes i, x v = y v) :
    decEvalAt nodes x i = decEvalAt nodes y i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [decEvalAt, decEvalAt]
    cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | sink _ => rfl
      | dec v lo hi =>
        dsimp only
        rw [hagree v (by rw [decVarsAt, hnd]; exact Finset.mem_insert_self v _)]
        cases y v
        · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hlo
          · exact ih lo hlo fun w hw => hagree w (by
              rw [decVarsAt, hnd]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [hlo, hw])))
          · rfl
        · simp only [↓reduceIte]; split_ifs with hhi
          · exact ih hi hhi fun w hw => hagree w (by
              rw [decVarsAt, hnd]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [hhi, hw])))
          · rfl
      | andNode kids =>
        dsimp only; apply Bool.eq_iff_iff.2; simp only [List.all_eq_true]
        have hs : ∀ c ∈ kids, (if _h : c < i then decEvalAt nodes x c else false) =
            (if _h : c < i then decEvalAt nodes y c else false) := fun c hc => by
          split_ifs with hci
          · exact ih c hci fun w hw => hagree w (by
              rw [decVarsAt, hnd, mem_unionFinsets]; exact ⟨c, hc, by simp [hci, hw]⟩)
          · rfl
        exact ⟨fun hf c hc => by rw [← hs c hc]; exact hf c hc, fun hf c hc => by rw [hs c hc]; exact hf c hc⟩

/-- Prefix invariance of `decEvalAt` when appending new nodes to a table. -/
theorem decEvalAt_append {n : Nat} (nodes extra : List (DecDNNFNode n)) (x : Fin n → Bool)
    {i : Nat} (hi : i < nodes.length) :
    decEvalAt (nodes ++ extra) x i = decEvalAt nodes x i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [decEvalAt, decEvalAt, List.getElem?_append_left hi]
    cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | sink _ => rfl
      | dec v lo hi' =>
        dsimp only
        cases x v <;> (simp only [Bool.false_eq_true, ↓reduceIte]
                       split_ifs with hc; exact ih _ hc (Nat.lt_trans hc hi); rfl)
      | andNode kids =>
        dsimp only; apply Bool.eq_iff_iff.2; simp only [List.all_eq_true]
        have hs : ∀ c, (if _h : c < i then decEvalAt (nodes ++ extra) x c else false) =
            (if _h : c < i then decEvalAt nodes x c else false) := fun c => by
          split_ifs with hci; exact ih c hci (Nat.lt_trans hci hi); rfl
        exact ⟨fun hf c hc => by rw [← hs c]; exact hf c hc, fun hf c hc => by rw [hs c]; exact hf c hc⟩

/-- Prefix invariance of `decVarsAt` when appending new nodes to a table. -/
theorem decVarsAt_append {n : Nat} (nodes extra : List (DecDNNFNode n))
    {i : Nat} (hi : i < nodes.length) :
    decVarsAt (nodes ++ extra) i = decVarsAt nodes i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [decVarsAt, decVarsAt, List.getElem?_append_left hi]
    cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | sink _ => rfl
      | dec v lo hi' =>
        dsimp only; congr 1; congr 1 <;> (split_ifs with hc; exact ih _ hc (Nat.lt_trans hc hi); rfl)
      | andNode kids =>
        dsimp only; refine unionFinsets_congr fun c _ => ?_
        split_ifs with hci; exact ih c hci (Nat.lt_trans hci hi); rfl

/-- Prefix projection of `DecTableWF`: any prefix of a well-formed node table is well-formed. -/
theorem decTableWF_of_append {n : Nat} {nodes extra : List (DecDNNFNode n)}
    (hwf : DecTableWF (nodes ++ extra)) : DecTableWF nodes := by
  have hlt : ∀ {i nd}, nodes[i]? = some nd → i < nodes.length := fun h => by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine ⟨fun i nd hnd c hc => hwf.1 i nd (by rw [List.getElem?_append_left (hlt hnd)]; exact hnd) c hc,
    fun i v lo hi' hnd => ?_, fun i kids hnd => ?_⟩
  · have hi := hlt hnd
    have hnd' : (nodes ++ extra)[i]? = some (.dec v lo hi') := by rw [List.getElem?_append_left hi]; exact hnd
    have hro := hwf.2.1 i v lo hi' hnd'
    rw [decVarsAt_append nodes extra (Nat.lt_trans (hwf.1 i _ hnd' lo (by simp [DecDNNFNode.children])) hi),
        decVarsAt_append nodes extra (Nat.lt_trans (hwf.1 i _ hnd' hi' (by simp [DecDNNFNode.children])) hi)] at hro
    exact hro
  · have hi := hlt hnd
    have hnd' : (nodes ++ extra)[i]? = some (.andNode kids) := by rw [List.getElem?_append_left hi]; exact hnd
    have hb := hwf.2.2 i kids hnd'
    refine ⟨hb.1, fun p q hpq => ?_⟩
    have hd := hb.2 p q hpq
    rw [decVarsAt_append nodes extra (Nat.lt_trans (hwf.1 i _ hnd' kids[p] (by simp [DecDNNFNode.children])) hi),
        decVarsAt_append nodes extra (Nat.lt_trans (hwf.1 i _ hnd' kids[q] (by simp [DecDNNFNode.children])) hi)] at hd
    exact hd

/-! ### Linear-Size Semantics-Preserving Embedding into `DM02.IsDDNNF` (`[Colnet24-AST-1]`) -/

/-- Translates one `DecDNNFNode` at index `i` into a 5-node block of `DM02.NNFNode` vertices
whose designated output sits at index `5 * i + 4`. -/
def decNodeToNNFBlock {n : Nat} (i : Nat) : DecDNNFNode n → List (NNFNode n)
  | .sink b => [.const b, .const b, .const b, .const b, .const b]
  | .dec v lo hi =>
      [.lit v false, .lit v true,
       .andNode [5 * i, 5 * lo + 4],
       .andNode [5 * i + 1, 5 * hi + 4],
       .orNode [5 * i + 2, 5 * i + 3]]
  | .andNode kids =>
      [.const true, .const true, .const true, .const true,
       .andNode (kids.map fun c => 5 * c + 4)]

/-- Linear-size (`5 * C.size`) semantics-preserving embedding of a `DecisionDNNF` into
`DM02KnowledgeCompilationMapCore.NNF` (`[Colnet24-AST-1]`). -/
def DecisionDNNF.toNNF {n : Nat} (C : DecisionDNNF n) : NNF n where
  nodes := (List.range C.nodes.length).flatMap fun i =>
    match C.nodes[i]? with | some nd => decNodeToNNFBlock i nd | none => []
  root := 5 * C.root + 4

/-- Each `decNodeToNNFBlock` has exact length `5`. -/
@[simp] theorem decNodeToNNFBlock_length {n : Nat} (i : Nat) (nd : DecDNNFNode n) :
    (decNodeToNNFBlock i nd).length = 5 := by cases nd <;> rfl

/-- Helper: length of a uniform-5 `flatMap` over `List.range m`. -/
private theorem length_range_flatMap_five {α : Type} (m : Nat) (f : Nat → List α)
    (hlen : ∀ i < m, (f i).length = 5) : ((List.range m).flatMap f).length = 5 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi)), hlen m (Nat.lt_succ_self m)]; omega

/-- Exact length of the translated `NNF` table (`5 * C.size`). -/
theorem toNNF_size {n : Nat} (C : DecisionDNNF n) : C.toNNF.size = 5 * C.size :=
  length_range_flatMap_five C.nodes.length _ fun j hj => by simp [List.getElem?_eq_getElem hj]

/-- Helper for indexing into a uniform-width `flatMap` over `List.range m`. -/
private theorem getElem?_range_flatMap_five {α : Type} (m : Nat) (f : Nat → List α)
    (hlen : ∀ i < m, (f i).length = 5) (k : Nat) (hk : k < 5 * m) :
    ((List.range m).flatMap f)[k]? = (f (k / 5))[k % 5]? := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpre := length_range_flatMap_five m f (fun i hi => hlen i (Nat.lt_succ_of_lt hi))
    by_cases hlt : k < 5 * m
    · rw [List.getElem?_append_left (by omega)]
      exact ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi)) k hlt
    · rw [List.getElem?_append_right (by omega), hpre]
      have hq : k / 5 = m := by omega
      have hr : k % 5 = k - 5 * m := by omega
      rw [hq, hr]

/-- Exact node lookup in `(DecisionDNNF.toNNF C).nodes` at index `5 * i + r` (`r < 5`). -/
theorem toNNF_getElem? {n : Nat} (C : DecisionDNNF n) {i r : Nat}
    (hi : i < C.nodes.length) (hr : r < 5) {nd : DecDNNFNode n}
    (hnd : C.nodes[i]? = some nd) :
    C.toNNF.nodes[5 * i + r]? = (decNodeToNNFBlock i nd)[r]? := by
  unfold DecisionDNNF.toNNF
  rw [getElem?_range_flatMap_five C.nodes.length _ (fun j hj => by simp [List.getElem?_eq_getElem hj])
    (5 * i + r) (by omega)]
  have hdiv : (5 * i + r) / 5 = i := by omega
  have hmod : (5 * i + r) % 5 = r := by omega
  rw [hdiv, hmod, hnd]

/-- Unpacks an arbitrary `C.toNNF.nodes[k]? = some nd` into its block `(i, r, orig)`. -/
private theorem toNNF_lookup_unpack {n : Nat} (C : DecisionDNNF n) {k : Nat} {nd : NNFNode n}
    (hk : C.toNNF.nodes[k]? = some nd) :
    ∃ (i r : Nat) (orig : DecDNNFNode n),
      i < C.nodes.length ∧ r < 5 ∧ k = 5 * i + r ∧ C.nodes[i]? = some orig ∧
      (decNodeToNNFBlock i orig)[r]? = some nd := by
  have hklt : k < 5 * C.nodes.length := by
    have hlen : C.toNNF.nodes.length = 5 * C.nodes.length := toNNF_size C
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
  let i := k / 5; let r := k % 5
  have hi : i < C.nodes.length := by omega
  have hr : r < 5 := by omega
  have hkir : k = 5 * i + r := by omega
  have horig : C.nodes[i]? = some C.nodes[i] := List.getElem?_eq_getElem hi
  refine ⟨i, r, C.nodes[i], hi, hr, hkir, horig, ?_⟩
  rw [hkir, toNNF_getElem? C hi hr horig] at hk; exact hk

/-- `DecisionDNNF.toNNF` produces a `DM02.WellFormed` `NNF` DAG. -/
theorem toNNF_wellFormed {n : Nat} {C : DecisionDNNF n} (hwf : DecWellFormed C) :
    WellFormed C.toNNF := by
  refine ⟨by change 5 * C.root + 4 < C.toNNF.size; rw [toNNF_size]; unfold DecisionDNNF.size; have := hwf.1; omega, ?_⟩
  intro k nd hk c hc
  rcases toNNF_lookup_unpack C hk with ⟨i, r, orig, _, hr, rfl, horig, hblk⟩
  have hch := hwf.2.1 i orig horig
  cases orig with
  | sink b =>
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      (simp [decNodeToNNFBlock] at hblk; subst hblk; simp [NNFNode.children] at hc)
  | dec v lo hi' =>
    have hlo : lo < i := hch lo (by simp [DecDNNFNode.children])
    have hhi : hi' < i := hch hi' (by simp [DecDNNFNode.children])
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      (simp [decNodeToNNFBlock] at hblk; subst hblk; simp [NNFNode.children] at hc)
    all_goals rcases hc with rfl | rfl <;> omega
  | andNode kids =>
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      (simp [decNodeToNNFBlock] at hblk; subst hblk; simp [NNFNode.children] at hc)
    rcases hc with ⟨d, hd, rfl⟩
    have hdi : d < i := hch d (by simpa [DecDNNFNode.children] using hd); omega

/-- Exact variable support preservation under `DecisionDNNF.toNNF`. -/
theorem toNNF_varsAt {n : Nat} {C : DecisionDNNF n} (hwf : DecWellFormed C)
    {i : Nat} (hi : i < C.nodes.length) :
    varsAt C.toNNF.nodes (5 * i + 4) = decVarsAt C.nodes i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have horig : C.nodes[i]? = some C.nodes[i] := List.getElem?_eq_getElem hi
    have hch := hwf.2.1 i C.nodes[i] horig
    cases hnd : C.nodes[i] with
    | sink b =>
      rw [hnd] at horig
      have h4 := toNNF_getElem? C hi (by omega : 4 < 5) horig
      simp only [decNodeToNNFBlock] at h4
      rw [varsAt_const _ h4, decVarsAt_sink _ horig]
    | dec v lo hi' =>
      rw [hnd] at horig hch
      have hlo : lo < i := hch lo (by simp [DecDNNFNode.children])
      have hhi : hi' < i := hch hi' (by simp [DecDNNFNode.children])
      have h0 := toNNF_getElem? C hi (by omega : 0 < 5) horig
      have h1 := toNNF_getElem? C hi (by omega : 1 < 5) horig
      have h2 := toNNF_getElem? C hi (by omega : 2 < 5) horig
      have h3 := toNNF_getElem? C hi (by omega : 3 < 5) horig
      have h4 := toNNF_getElem? C hi (by omega : 4 < 5) horig
      simp only [decNodeToNNFBlock] at h0 h1 h2 h3 h4
      rw [varsAt_orNode h4 (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega),
          decVarsAt_dec horig hlo hhi]
      have hv0 : varsAt C.toNNF.nodes (5 * i) = {v} := varsAt_lit _ (by simpa using h0)
      have hv1 : varsAt C.toNNF.nodes (5 * i + 1) = {v} := varsAt_lit _ h1
      have hv2 : varsAt C.toNNF.nodes (5 * i + 2) = {v} ∪ decVarsAt C.nodes lo := by
        rw [varsAt_andNode h2 (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega)]
        ext w; simp [mem_unionFinsets, hv0, ih lo hlo (Nat.lt_trans hlo hi)]
      have hv3 : varsAt C.toNNF.nodes (5 * i + 3) = {v} ∪ decVarsAt C.nodes hi' := by
        rw [varsAt_andNode h3 (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega)]
        ext w; simp [mem_unionFinsets, hv1, ih hi' hhi (Nat.lt_trans hhi hi)]
      ext w; simp [mem_unionFinsets, hv2, hv3, or_left_comm, or_assoc]
    | andNode kids =>
      rw [hnd] at horig hch
      have h4 := toNNF_getElem? C hi (by omega : 4 < 5) horig
      simp only [decNodeToNNFBlock] at h4
      have hkids_lt : ∀ c ∈ kids, c < i := fun c hc => hch c (by simpa [DecDNNFNode.children] using hc)
      rw [varsAt_andNode h4 (by
            intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨d, hd, rfl⟩
            have := hkids_lt d hd; omega),
          decVarsAt_andNode horig hkids_lt]
      ext w; simp only [mem_unionFinsets, List.mem_map]
      exact ⟨fun ⟨_, ⟨d, hd, rfl⟩, hw⟩ =>
          ⟨d, hd, by rw [← ih d (hkids_lt d hd) (Nat.lt_trans (hkids_lt d hd) hi)]; exact hw⟩,
        fun ⟨d, hd, hw⟩ =>
          ⟨5 * d + 4, ⟨d, hd, rfl⟩, by rw [ih d (hkids_lt d hd) (Nat.lt_trans (hkids_lt d hd) hi)]; exact hw⟩⟩

/-- Exact nodewise evaluation preservation under `DecisionDNNF.toNNF`. -/
theorem toNNF_evalAt {n : Nat} {C : DecisionDNNF n} (hwf : DecWellFormed C)
    (x : Fin n → Bool) {i : Nat} (hi : i < C.nodes.length) :
    evalAt C.toNNF.nodes x (5 * i + 4) = decEvalAt C.nodes x i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have horig : C.nodes[i]? = some C.nodes[i] := List.getElem?_eq_getElem hi
    have hch := hwf.2.1 i C.nodes[i] horig
    cases hnd : C.nodes[i] with
    | sink b =>
      rw [hnd] at horig
      have h4 := toNNF_getElem? C hi (by omega : 4 < 5) horig
      simp only [decNodeToNNFBlock] at h4
      rw [evalAt_const _ _ h4, decEvalAt_sink _ _ horig]
    | dec v lo hi' =>
      rw [hnd] at horig hch
      have hlo : lo < i := hch lo (by simp [DecDNNFNode.children])
      have hhi : hi' < i := hch hi' (by simp [DecDNNFNode.children])
      have h0 := toNNF_getElem? C hi (by omega : 0 < 5) horig
      have h1 := toNNF_getElem? C hi (by omega : 1 < 5) horig
      have h2 := toNNF_getElem? C hi (by omega : 2 < 5) horig
      have h3 := toNNF_getElem? C hi (by omega : 3 < 5) horig
      have h4 := toNNF_getElem? C hi (by omega : 4 < 5) horig
      simp only [decNodeToNNFBlock] at h0 h1 h2 h3 h4
      rw [evalAt_orNode h4 (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega),
          decEvalAt_dec x horig hlo hhi]
      have h0' : C.toNNF.nodes[5 * i]? = some (.lit v false) := by simpa using h0
      have he0 : evalAt C.toNNF.nodes x (5 * i) = !x v := by simpa using evalAt_lit _ x h0'
      have he1 : evalAt C.toNNF.nodes x (5 * i + 1) = x v := by simpa using evalAt_lit _ x h1
      have he2 : evalAt C.toNNF.nodes x (5 * i + 2) = (!x v && decEvalAt C.nodes x lo) := by
        rw [evalAt_andNode h2 (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega)]
        simp [he0, ih lo hlo (Nat.lt_trans hlo hi)]
      have he3 : evalAt C.toNNF.nodes x (5 * i + 3) = (x v && decEvalAt C.nodes x hi') := by
        rw [evalAt_andNode h3 (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega)]
        simp [he1, ih hi' hhi (Nat.lt_trans hhi hi)]
      simp only [List.any_cons, List.any_nil, Bool.or_false, he2, he3]; cases x v <;> simp
    | andNode kids =>
      rw [hnd] at horig hch
      have h4 := toNNF_getElem? C hi (by omega : 4 < 5) horig
      simp only [decNodeToNNFBlock] at h4
      have hkids_lt : ∀ c ∈ kids, c < i := fun c hc => hch c (by simpa [DecDNNFNode.children] using hc)
      rw [evalAt_andNode h4 (by
            intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨d, hd, rfl⟩
            have := hkids_lt d hd; omega),
          decEvalAt_andNode x horig hkids_lt, List.all_map]
      apply Bool.eq_iff_iff.2; simp only [List.all_eq_true, Function.comp_apply]
      exact ⟨fun hf d hd => by rw [← ih d (hkids_lt d hd) (Nat.lt_trans (hkids_lt d hd) hi)]; exact hf d hd,
             fun hf d hd => by rw [ih d (hkids_lt d hd) (Nat.lt_trans (hkids_lt d hd) hi)]; exact hf d hd⟩

/-- Root-level semantics preservation of `DecisionDNNF.toNNF`. -/
theorem toNNF_eval {n : Nat} {C : DecisionDNNF n} (hwf : DecWellFormed C) (x : Fin n → Bool) :
    evalNNF C.toNNF x = evalDecDNNF C x := toNNF_evalAt hwf x hwf.1

/-- `DecisionDNNF.toNNF` lands in `DM02KnowledgeCompilationMapCore.IsDDNNF` (`[Colnet24-AST-1]`)
with linear size `5 * C.size` and exact Boolean semantics. -/
theorem toNNF_isDDNNF {n : Nat} {C : DecisionDNNF n} (hwf : DecWellFormed C) :
    IsDDNNF C.toNNF := by
  refine ⟨toNNF_wellFormed hwf, ?_, ?_⟩
  · intro k kids hk p q hpq
    rcases toNNF_lookup_unpack C hk with ⟨i, r, orig, hi, hr, _, horig, hblk⟩
    have hch := hwf.2.1 i orig horig
    cases orig with
    | sink b =>
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [decNodeToNNFBlock] at hblk
    | dec v lo hi' =>
      have hlo : lo < i := hch lo (by simp [DecDNNFNode.children])
      have hhi : hi' < i := hch hi' (by simp [DecDNNFNode.children])
      have hro := hwf.2.2.1 i v lo hi' horig
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [decNodeToNNFBlock] at hblk
      · subst hblk
        have hp := p.isLt; have hq := q.isLt; simp only [List.length_cons, List.length_nil] at hp hq
        have hp0 : p.val = 0 := by omega
        have hq1 : q.val = 1 := by omega
        simp only [Fin.getElem_fin, hp0, hq1, List.getElem_cons_zero, List.getElem_cons_succ]
        have h0' : C.toNNF.nodes[5 * i]? = some (.lit v false) := by
          simpa [decNodeToNNFBlock] using toNNF_getElem? C hi (by omega : 0 < 5) horig
        rw [varsAt_lit _ h0', toNNF_varsAt hwf (Nat.lt_trans hlo hi)]
        exact Finset.disjoint_singleton_left.2 hro.1
      · subst hblk
        have hp := p.isLt; have hq := q.isLt; simp only [List.length_cons, List.length_nil] at hp hq
        have hp0 : p.val = 0 := by omega
        have hq1 : q.val = 1 := by omega
        simp only [Fin.getElem_fin, hp0, hq1, List.getElem_cons_zero, List.getElem_cons_succ]
        have h1 := toNNF_getElem? C hi (by omega : 1 < 5) horig
        simp only [decNodeToNNFBlock] at h1
        rw [varsAt_lit _ h1, toNNF_varsAt hwf (Nat.lt_trans hhi hi)]
        exact Finset.disjoint_singleton_left.2 hro.2
    | andNode kids' =>
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [decNodeToNNFBlock] at hblk
      subst hblk
      have hp' : p.val < kids'.length := by simpa using p.isLt
      have hq' : q.val < kids'.length := by simpa using q.isLt
      have hdp : kids'[p.val] < i := hch kids'[p.val] (by simp [DecDNNFNode.children])
      have hdq : kids'[q.val] < i := hch kids'[q.val] (by simp [DecDNNFNode.children])
      simp only [Fin.getElem_fin, List.getElem_map]
      rw [toNNF_varsAt hwf (Nat.lt_trans hdp hi), toNNF_varsAt hwf (Nat.lt_trans hdq hi)]
      exact (hwf.2.2.2 i kids' horig).2 ⟨p.val, hp'⟩ ⟨q.val, hq'⟩ hpq
  · intro k kids hk p q hpq x
    rcases toNNF_lookup_unpack C hk with ⟨i, r, orig, hi, hr, _, horig, hblk⟩
    have hch := hwf.2.1 i orig horig
    cases orig with
    | sink _ | andNode _ =>
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [decNodeToNNFBlock] at hblk
    | dec v lo hi' =>
      have hlo : lo < i := hch lo (by simp [DecDNNFNode.children])
      have hhi : hi' < i := hch hi' (by simp [DecDNNFNode.children])
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [decNodeToNNFBlock] at hblk
      subst hblk
      have hp := p.isLt; have hq := q.isLt; simp only [List.length_cons, List.length_nil] at hp hq
      have hp0 : p.val = 0 := by omega
      have hq1 : q.val = 1 := by omega
      simp only [Fin.getElem_fin, hp0, hq1, List.getElem_cons_zero, List.getElem_cons_succ]
      have h0' : C.toNNF.nodes[5 * i]? = some (.lit v false) := by
        simpa [decNodeToNNFBlock] using toNNF_getElem? C hi (by omega : 0 < 5) horig
      have h1 := toNNF_getElem? C hi (by omega : 1 < 5) horig
      have h2 := toNNF_getElem? C hi (by omega : 2 < 5) horig
      have h3 := toNNF_getElem? C hi (by omega : 3 < 5) horig
      simp only [decNodeToNNFBlock] at h1 h2 h3
      rw [evalAt_andNode h2 (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega),
          evalAt_andNode h3 (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega)]
      have he0 : evalAt C.toNNF.nodes x (5 * i) = !x v := by simpa using evalAt_lit _ x h0'
      have he1 : evalAt C.toNNF.nodes x (5 * i + 1) = x v := by simpa using evalAt_lit _ x h1
      simp only [List.all_cons, List.all_nil, Bool.and_true, he0, he1]; cases x v <;> simp

/-! ### Paths, `T`-Organization (`Definition 1`), and Circuit Conditioning (`Lemma 7`) -/

/-- A directed child edge `u → v` in a `DecisionDNNF` node table. -/
def DecEdge {n : Nat} (nodes : List (DecDNNFNode n)) (u v : Nat) : Prop :=
  ∃ nd, nodes[u]? = some nd ∧ v ∈ nd.children

/-- A valid directed path in `nodes`. -/
inductive IsDecPath {n : Nat} (nodes : List (DecDNNFNode n)) : List Nat → Prop where
  /- Single-vertex path. -/
  | single (u : Nat) (hu : u < nodes.length) : IsDecPath nodes [u]
  /- Prepending a directed edge `u → v`. -/
  | cons {u v : Nat} {rest : List Nat} (hedge : DecEdge nodes u v)
      (hrest : IsDecPath nodes (v :: rest)) : IsDecPath nodes (u :: v :: rest)

/-- Variable `v` is decided at node `u` in `nodes`. -/
def DecVarAt {n : Nat} (nodes : List (DecDNNFNode n)) (u : Nat) (v : Fin n) : Prop :=
  ∃ lo hi, nodes[u]? = some (.dec v lo hi)

/-- **`Definition 1` (Colnet 2024):** A path `p` is organized by tree decomposition `TD` when
every earlier decision variable `x` and later decision variable `y` along `p` satisfy
`t_y ≤_T t_x`. -/
def PathOrganizedBy {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (nodes : List (DecDNNFNode n)) (p : List Nat) : Prop :=
  ∀ (a b : Fin p.length), a.val < b.val →
    ∀ x y : Fin n, DecVarAt nodes p[a] x → DecVarAt nodes p[b] y →
      TD.tree.IsDescendantOf (TD.topNode y) (TD.topNode x)

/-- Node `i` of `nodes` is `TD`-organized when every directed path starting at `i` is organized
by `TD`. -/
def OrganizedAt {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (nodes : List (DecDNNFNode n)) (i : Nat) : Prop :=
  ∀ p : List Nat, IsDecPath nodes (i :: p) → PathOrganizedBy TD nodes (i :: p)

/-- A `DecisionDNNF` circuit `C` is organized by `TD` when its root is `TD`-organized. -/
def IsOrganizedBy {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) (C : DecisionDNNF n) : Prop :=
  OrganizedAt TD C.nodes C.root

/-- Any variable decided along a path starting at `i` belongs to `decVarsAt nodes i`. -/
theorem mem_decVarsAt_of_path {n : Nat} {nodes : List (DecDNNFNode n)}
    (hwf : DecTableWF nodes) {i : Nat} {p : List Nat} (hp : IsDecPath nodes (i :: p)) :
    ∀ u ∈ i :: p, ∀ y : Fin n, DecVarAt nodes u y → y ∈ decVarsAt nodes i := by
  suffices ∀ l, IsDecPath nodes l → ∀ i p, l = i :: p →
      ∀ u ∈ i :: p, ∀ y : Fin n, DecVarAt nodes u y → y ∈ decVarsAt nodes i from
    this (i :: p) hp i p rfl
  intro l hl
  induction hl with
  | single u hu =>
    intro i p heq w hw y hy; cases heq
    simp only [List.mem_singleton] at hw; subst hw
    rcases hy with ⟨lo, hi, hnd⟩
    have hch := hwf.1 w _ hnd
    rw [decVarsAt_dec hnd (hch lo (by simp [DecDNNFNode.children]))
      (hch hi (by simp [DecDNNFNode.children]))]
    exact Finset.mem_insert_self y _
  | cons hedge hrest ih =>
    rename_i u v rest
    intro i p heq w hw y hy; cases heq
    rcases hedge with ⟨nd, hnd, hv⟩
    have hch := hwf.1 u nd hnd
    have hsub : decVarsAt nodes v ⊆ decVarsAt nodes u := by
      cases nd with
      | sink _ => simp [DecDNNFNode.children] at hv
      | dec x lo hi =>
        rw [decVarsAt_dec hnd (hch lo (by simp [DecDNNFNode.children]))
          (hch hi (by simp [DecDNNFNode.children]))]
        simp [DecDNNFNode.children] at hv
        rcases hv with rfl | rfl
        · exact fun z hz => Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
        · exact fun z hz => Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)
      | andNode kids =>
        rw [decVarsAt_andNode hnd (fun c hc => hch c (by simpa [DecDNNFNode.children] using hc))]
        exact fun z hz => (mem_unionFinsets kids (decVarsAt nodes) z).2 ⟨v, hv, hz⟩
    rcases List.mem_cons.1 hw with rfl | hw'
    · rcases hy with ⟨lo, hi, hdec⟩; rw [hnd] at hdec; cases hdec
      rw [decVarsAt_dec hnd (hch lo (by simp [DecDNNFNode.children]))
        (hch hi (by simp [DecDNNFNode.children]))]
      exact Finset.mem_insert_self y _
    · exact hsub (ih v rest rfl w hw' y hy)

/-- Converse: every variable in `decVarsAt nodes i` is decided along some path starting at `i`. -/
theorem exists_path_decVar_of_mem_decVarsAt {n : Nat} {nodes : List (DecDNNFNode n)}
    (hwf : DecTableWF nodes) {i : Nat} (hi : i < nodes.length) {y : Fin n}
    (hy : y ∈ decVarsAt nodes i) :
    ∃ p : List Nat, IsDecPath nodes (i :: p) ∧ ∃ u ∈ i :: p, DecVarAt nodes u y := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hnd : nodes[i]? = some nodes[i] := List.getElem?_eq_getElem hi
    have hch := hwf.1 i nodes[i] hnd
    cases hcase : nodes[i] with
    | sink _ => rw [hcase] at hnd; rw [decVarsAt_sink _ hnd] at hy; simp at hy
    | dec x lo hi' =>
      rw [hcase] at hnd hch
      have hlo := hch lo (by simp [DecDNNFNode.children])
      have hhi := hch hi' (by simp [DecDNNFNode.children])
      rw [decVarsAt_dec hnd hlo hhi, Finset.mem_insert, Finset.mem_union] at hy
      rcases hy with rfl | hyl | hyh
      · exact ⟨[], IsDecPath.single i hi, i, List.mem_cons_self .., lo, hi', hnd⟩
      · rcases ih lo hlo (Nat.lt_trans hlo hi) hyl with ⟨p, hp, u, hu, hdec⟩
        exact ⟨lo :: p, .cons ⟨_, hnd, by simp [DecDNNFNode.children]⟩ hp,
          u, List.mem_cons_of_mem _ hu, hdec⟩
      · rcases ih hi' hhi (Nat.lt_trans hhi hi) hyh with ⟨p, hp, u, hu, hdec⟩
        exact ⟨hi' :: p, .cons ⟨_, hnd, by simp [DecDNNFNode.children]⟩ hp,
          u, List.mem_cons_of_mem _ hu, hdec⟩
    | andNode kids =>
      rw [hcase] at hnd hch
      have hkids : ∀ c ∈ kids, c < i := fun c hc => hch c (by simpa [DecDNNFNode.children] using hc)
      rw [decVarsAt_andNode hnd hkids, mem_unionFinsets] at hy
      rcases hy with ⟨c, hc, hyc⟩
      rcases ih c (hkids c hc) (Nat.lt_trans (hkids c hc) hi) hyc with ⟨p, hp, u, hu, hdec⟩
      exact ⟨c :: p, .cons ⟨_, hnd, by simpa [DecDNNFNode.children] using hc⟩ hp,
        u, List.mem_cons_of_mem _ hu, hdec⟩

/-- Any sink node is `TD`-organized. -/
theorem organizedAt_sink {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {nodes : List (DecDNNFNode n)} {i : Nat} {b : Bool}
    (h : nodes[i]? = some (.sink b)) : OrganizedAt TD nodes i := by
  intro p hp
  cases hp with
  | single _ _ => intro a b hab; have ha := a.isLt; have hb := b.isLt; simp only [List.length_singleton] at ha hb; omega
  | cons hedge _ =>
    rcases hedge with ⟨nd, hnd, hmem⟩; rw [h] at hnd; cases hnd; simp [DecDNNFNode.children] at hmem

/-- An `andNode` is `TD`-organized whenever all its children are `TD`-organized. -/
theorem organizedAt_andNode {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {nodes : List (DecDNNFNode n)} {i : Nat} {kids : List Nat}
    (h : nodes[i]? = some (.andNode kids))
    (hkids : ∀ c ∈ kids, OrganizedAt TD nodes c) : OrganizedAt TD nodes i := by
  intro p hp
  cases hp with
  | single _ _ => intro a b hab; have ha := a.isLt; have hb := b.isLt; simp only [List.length_singleton] at ha hb; omega
  | cons hedge hrest =>
    rename_i c rest
    rcases hedge with ⟨nd, hnd, hc⟩; rw [h] at hnd; cases hnd
    have horg := hkids c hc rest hrest
    intro a b hab x y hx hy
    have haLt := a.isLt; have hbLt := b.isLt
    cases ha : a.val with
    | zero =>
      simp only [Fin.getElem_fin, ha, List.getElem_cons_zero] at hx
      rcases hx with ⟨_, _, hdec⟩; rw [h] at hdec; cases hdec
    | succ a' =>
      cases hb : b.val with
      | zero => omega
      | succ b' =>
        have ha' : a' < (c :: rest).length := by simp only [List.length_cons] at haLt ⊢; omega
        have hb' : b' < (c :: rest).length := by simp only [List.length_cons] at hbLt ⊢; omega
        simp only [Fin.getElem_fin, ha, hb, List.getElem_cons_succ] at hx hy
        exact horg ⟨a', ha'⟩ ⟨b', hb'⟩ (by show a' < b'; omega) x y hx hy

/-- A `dec` node on `x` is `TD`-organized when both children are `TD`-organized and every variable
in both children satisfies `t_y ≤_T t_x` (key composition lemma for `Lemmas 3, 5, 6`). -/
theorem organizedAt_dec {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {nodes : List (DecDNNFNode n)} (hwf : DecTableWF nodes)
    {i : Nat} {x : Fin n} {lo hi : Nat} (h : nodes[i]? = some (.dec x lo hi))
    (hlo : OrganizedAt TD nodes lo) (hhi : OrganizedAt TD nodes hi)
    (hdom : ∀ y ∈ decVarsAt nodes lo ∪ decVarsAt nodes hi,
      TD.tree.IsDescendantOf (TD.topNode y) (TD.topNode x)) :
    OrganizedAt TD nodes i := by
  intro p hp
  cases hp with
  | single _ _ => intro a b hab; have ha := a.isLt; have hb := b.isLt; simp only [List.length_singleton] at ha hb; omega
  | cons hedge hrest =>
    rename_i c rest
    rcases hedge with ⟨nd, hnd, hc⟩; rw [h] at hnd; cases hnd
    simp only [DecDNNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    have horg_c : PathOrganizedBy TD nodes (c :: rest) := by
      rcases hc with heq | heq
      · subst heq; exact hlo rest hrest
      · subst heq; exact hhi rest hrest
    intro a b hab u y hu hy
    have haLt := a.isLt; have hbLt := b.isLt; simp only [List.length_cons] at haLt hbLt
    cases ha : a.val with
    | zero =>
      simp only [Fin.getElem_fin, ha, List.getElem_cons_zero] at hu
      rcases hu with ⟨_, _, hdec⟩; rw [h] at hdec; cases hdec
      cases hb : b.val with
      | zero => omega
      | succ b' =>
        have hb' : b' < (c :: rest).length := by simp only [List.length_cons]; omega
        simp only [Fin.getElem_fin, hb, List.getElem_cons_succ] at hy
        have hmem_c : y ∈ decVarsAt nodes c :=
          mem_decVarsAt_of_path hwf hrest (c :: rest)[b'] (List.getElem_mem hb') y hy
        rcases hc with heq | heq
        · rw [heq] at hmem_c; exact hdom y (Finset.mem_union_left _ hmem_c)
        · rw [heq] at hmem_c; exact hdom y (Finset.mem_union_right _ hmem_c)
    | succ a' =>
      cases hb : b.val with
      | zero => omega
      | succ b' =>
        have ha' : a' < (c :: rest).length := by simp only [List.length_cons] at haLt ⊢; omega
        have hb' : b' < (c :: rest).length := by simp only [List.length_cons] at hbLt ⊢; omega
        simp only [Fin.getElem_fin, ha, hb, List.getElem_cons_succ] at hu hy
        exact horg_c ⟨a', ha'⟩ ⟨b', hb'⟩ (by show a' < b'; omega) u y hu hy

/-- Prefix invariance of `OrganizedAt` when appending new nodes to a well-formed table. -/
theorem organizedAt_append {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {nodes extra : List (DecDNNFNode n)}
    (hwf : DecTableWF nodes) {i : Nat} (hi : i < nodes.length)
    (horg : OrganizedAt TD nodes i) : OrganizedAt TD (nodes ++ extra) i := by
  have hpath_back : ∀ p u, u < nodes.length → IsDecPath (nodes ++ extra) (u :: p) →
      IsDecPath nodes (u :: p) ∧ ∀ w ∈ u :: p, w < nodes.length := by
    intro p
    induction p with
    | nil => intro u hu _; exact ⟨IsDecPath.single u hu, by simp [hu]⟩
    | cons v rest ih =>
      intro u hu hp
      cases hp with
      | cons hedge hrest =>
        rcases hedge with ⟨nd, hnd, hv⟩
        rw [List.getElem?_append_left hu] at hnd
        have hvlen := Nat.lt_trans (hwf.1 u nd hnd v hv) hu
        rcases ih v hvlen hrest with ⟨hrest', hall⟩
        refine ⟨.cons ⟨nd, hnd, hv⟩ hrest', fun w hw => ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hu
        · exact hall w hw'
  intro p hp
  rcases hpath_back p i hi hp with ⟨hp', hall⟩
  have hbase := horg p hp'
  intro a b hab x y hx hy
  have ha_lt : (i :: p)[a.val] < nodes.length := hall _ (List.getElem_mem a.isLt)
  have hb_lt : (i :: p)[b.val] < nodes.length := hall _ (List.getElem_mem b.isLt)
  have hx' : DecVarAt nodes (i :: p)[a] x := by
    rcases hx with ⟨lo, hi', hnd⟩
    simp only [Fin.getElem_fin] at hnd ⊢
    rw [List.getElem?_append_left ha_lt] at hnd; exact ⟨lo, hi', hnd⟩
  have hy' : DecVarAt nodes (i :: p)[b] y := by
    rcases hy with ⟨lo, hi', hnd⟩
    simp only [Fin.getElem_fin] at hnd ⊢
    rw [List.getElem?_append_left hb_lt] at hnd; exact ⟨lo, hi', hnd⟩
  exact hbase a b hab x y hx' hy'

/-- Single-pass node rewrite for circuit conditioning `C | α`: every decision node on `v ∈ dom(α)`
is replaced by a 1-child `andNode [branch]`, preserving exact DAG size and indices. -/
def conditionDecNode {n : Nat} (α : PartialAssign n) : DecDNNFNode n → DecDNNFNode n
  | .sink b => .sink b
  | .dec v lo hi =>
      match α v with
      | some true => .andNode [hi]
      | some false => .andNode [lo]
      | none => .dec v lo hi
  | .andNode kids => .andNode kids

/-- Conditioning a `DecisionDNNF` circuit `C` by partial assignment `α` (`C | α`). -/
def conditionDecDNNF {n : Nat} (C : DecisionDNNF n) (α : PartialAssign n) : DecisionDNNF n :=
  ⟨C.nodes.map (conditionDecNode α), C.root⟩

/-- Conditioning preserves exact `DecisionDNNF` size. -/
@[simp] theorem conditionDecDNNF_size {n : Nat} (C : DecisionDNNF n) (α : PartialAssign n) :
    (conditionDecDNNF C α).size = C.size := by simp [conditionDecDNNF, DecisionDNNF.size]

/-- Children of a conditioned node form a subset of the original children. -/
theorem conditionDecNode_children_subset {n : Nat} (α : PartialAssign n) (nd : DecDNNFNode n)
    {c : Nat} (hc : c ∈ (conditionDecNode α nd).children) : c ∈ nd.children := by
  cases nd with
  | sink _ | andNode _ => exact hc
  | dec v lo hi =>
    unfold conditionDecNode at hc
    cases hα : α v with
    | none => simpa [hα] using hc
    | some b => cases b <;> simp [hα, DecDNNFNode.children] at hc ⊢ <;> simp [hc]

/-- Conditioning shrinks syntactic variable support to `decVarsAt \ α.dom`. -/
theorem decVarsAt_conditionDecDNNF_subset {n : Nat} (nodes : List (DecDNNFNode n))
    (α : PartialAssign n) (i : Nat) :
    decVarsAt (nodes.map (conditionDecNode α)) i ⊆ decVarsAt nodes i \ α.dom := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro w hw; rw [decVarsAt, List.getElem?_map] at hw
    cases hnd : nodes[i]? with
    | none => simp [hnd] at hw
    | some nd =>
      simp only [hnd, Option.map_some] at hw
      cases nd with
      | sink _ => simp [conditionDecNode] at hw
      | dec v lo hi =>
        unfold conditionDecNode at hw
        cases hα : α v with
        | none =>
          simp only [hα] at hw; rw [Finset.mem_insert, Finset.mem_union] at hw
          rw [Finset.mem_sdiff, decVarsAt, hnd, PartialAssign.mem_dom]
          rcases hw with rfl | hwl | hwh
          · exact ⟨Finset.mem_insert_self w _, by simp [hα]⟩
          · by_cases hlo : lo < i
            · simp only [hlo, ↓reduceDIte] at hwl; have hs := Finset.mem_sdiff.1 (ih lo hlo hwl)
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [hlo, hs.1])),
                by simpa [PartialAssign.mem_dom] using hs.2⟩
            · simp [hlo] at hwl
          · by_cases hhi : hi < i
            · simp only [hhi, ↓reduceDIte] at hwh; have hs := Finset.mem_sdiff.1 (ih hi hhi hwh)
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [hhi, hs.1])),
                by simpa [PartialAssign.mem_dom] using hs.2⟩
            · simp [hhi] at hwh
        | some b =>
          cases b with
          | false =>
            simp only [hα, mem_unionFinsets, List.mem_singleton] at hw; rcases hw with ⟨c, rfl, hwc⟩
            by_cases hc : c < i
            · simp only [hc, ↓reduceDIte] at hwc; have hs := Finset.mem_sdiff.1 (ih c hc hwc)
              rw [Finset.mem_sdiff, decVarsAt, hnd]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [hc, hs.1])), hs.2⟩
            · simp [hc] at hwc
          | true =>
            simp only [hα, mem_unionFinsets, List.mem_singleton] at hw; rcases hw with ⟨c, rfl, hwc⟩
            by_cases hc : c < i
            · simp only [hc, ↓reduceDIte] at hwc; have hs := Finset.mem_sdiff.1 (ih c hc hwc)
              rw [Finset.mem_sdiff, decVarsAt, hnd]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [hc, hs.1])), hs.2⟩
            · simp [hc] at hwc
      | andNode kids =>
        simp only [conditionDecNode, mem_unionFinsets] at hw; rcases hw with ⟨c, hc, hwc⟩
        by_cases hci : c < i
        · simp only [hci, ↓reduceDIte] at hwc; have hs := Finset.mem_sdiff.1 (ih c hci hwc)
          rw [Finset.mem_sdiff, decVarsAt, hnd, mem_unionFinsets]; exact ⟨⟨c, hc, by simp [hci, hs.1]⟩, hs.2⟩
        · simp [hci] at hwc

/-- Conditioning preserves `DecWellFormed`. -/
theorem conditionDecDNNF_wellFormed {n : Nat} {C : DecisionDNNF n} (hwf : DecWellFormed C)
    (α : PartialAssign n) : DecWellFormed (conditionDecDNNF C α) := by
  refine ⟨by simpa [conditionDecDNNF] using hwf.1, ?_, ?_, ?_⟩
  · intro i nd hnd c hc; simp only [conditionDecDNNF, List.getElem?_map] at hnd
    cases horig : C.nodes[i]? with
    | none => simp [horig] at hnd
    | some orig =>
      simp only [horig, Option.map_some, Option.some.injEq] at hnd; subst hnd
      exact hwf.2.1 i orig horig c (conditionDecNode_children_subset α orig hc)
  · intro i v lo hi hnd; simp only [conditionDecDNNF, List.getElem?_map] at hnd
    cases horig : C.nodes[i]? with
    | none => simp [horig] at hnd
    | some orig =>
      cases orig with
      | sink _ | andNode _ => simp [horig, conditionDecNode] at hnd
      | dec w lo' hi' =>
        simp only [horig, Option.map_some, conditionDecNode] at hnd
        cases hα : α w with
        | some b => cases b <;> simp [hα] at hnd
        | none =>
          simp only [hα, Option.some.injEq, DecDNNFNode.dec.injEq] at hnd; rcases hnd with ⟨rfl, rfl, rfl⟩
          have hro := hwf.2.2.1 i w lo' hi' horig
          exact ⟨fun h => hro.1 (Finset.mem_sdiff.1 (decVarsAt_conditionDecDNNF_subset C.nodes α lo' h)).1,
            fun h => hro.2 (Finset.mem_sdiff.1 (decVarsAt_conditionDecDNNF_subset C.nodes α hi' h)).1⟩
  · intro i kids hnd; simp only [conditionDecDNNF, List.getElem?_map] at hnd
    cases horig : C.nodes[i]? with
    | none => simp [horig] at hnd
    | some orig =>
      cases orig with
      | sink _ => simp [horig, conditionDecNode] at hnd
      | dec w lo hi =>
        simp only [horig, Option.map_some, conditionDecNode] at hnd
        cases hα : α w with
        | none => simp [hα] at hnd
        | some b =>
          cases b <;> (simp only [hα, Option.some.injEq, DecDNNFNode.andNode.injEq] at hnd; subst hnd
                       refine ⟨by simp, fun p q hpq => ?_⟩
                       have hp := p.isLt; have hq := q.isLt; simp only [List.length_singleton] at hp hq; omega)
      | andNode kids' =>
        simp only [horig, Option.map_some, conditionDecNode, Option.some.injEq, DecDNNFNode.andNode.injEq] at hnd
        subst hnd; have hdec := hwf.2.2.2 i kids' horig
        exact ⟨hdec.1, fun p q hpq => (hdec.2 p q hpq).mono
          (Finset.Subset.trans (decVarsAt_conditionDecDNNF_subset C.nodes α _) Finset.sdiff_subset)
          (Finset.Subset.trans (decVarsAt_conditionDecDNNF_subset C.nodes α _) Finset.sdiff_subset)⟩

/-- Exact evaluation semantics of `conditionDecDNNF`. -/
theorem decEvalAt_conditionDecDNNF {n : Nat} (nodes : List (DecDNNFNode n))
    (α : PartialAssign n) (x : Fin n → Bool) (i : Nat) :
    decEvalAt (nodes.map (conditionDecNode α)) x i = decEvalAt nodes (α.apply x) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [decEvalAt, decEvalAt, List.getElem?_map]
    cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      simp only [Option.map_some]
      cases nd with
      | sink _ => rfl
      | dec v lo hi =>
        unfold conditionDecNode
        cases hα : α v with
        | none =>
          simp only [PartialAssign.apply, hα, Option.getD_none]
          cases x v <;> (simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hc; exact ih _ hc; rfl)
        | some b =>
          cases b <;> (simp only [PartialAssign.apply, hα, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
            List.all_cons, List.all_nil, Bool.and_true]; split_ifs with hc; exact ih _ hc; rfl)
      | andNode kids =>
        dsimp only [conditionDecNode]; apply Bool.eq_iff_iff.2; simp only [List.all_eq_true]
        have hs : ∀ c, (if _h : c < i then decEvalAt (nodes.map (conditionDecNode α)) x c else false) =
            (if _h : c < i then decEvalAt nodes (α.apply x) c else false) := fun c => by
          split_ifs with hci; exact ih c hci; rfl
        exact ⟨fun hf c hc => by rw [← hs c]; exact hf c hc, fun hf c hc => by rw [hs c]; exact hf c hc⟩

/-- Root-level exact evaluation of `conditionDecDNNF`. -/
theorem evalDecDNNF_conditionDecDNNF {n : Nat} (C : DecisionDNNF n) (α : PartialAssign n)
    (x : Fin n → Bool) :
    evalDecDNNF (conditionDecDNNF C α) x = evalDecDNNF C (α.apply x) :=
  decEvalAt_conditionDecDNNF C.nodes α x C.root

/-- **`Lemma 7` (Colnet 2024):** If a `DecisionDNNF` circuit `C` is organized by tree
decomposition `TD` of `G[V]`, then for any partial assignment `α`, `C | α` is organized by
`TD.restrict (V \ α.dom)` (`T - var(α)`). -/
theorem conditionDecDNNF_organizedBy {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)}
    (TD : TreeDecomp G V) {C : DecisionDNNF n} (horg : IsOrganizedBy TD C)
    (α : PartialAssign n) :
    IsOrganizedBy (TD.restrict (V \ α.dom) Finset.sdiff_subset) (conditionDecDNNF C α) := by
  have hpath_orig : ∀ l, IsDecPath (C.nodes.map (conditionDecNode α)) l → IsDecPath C.nodes l := by
    intro l hl
    induction hl with
    | single u hu => exact IsDecPath.single u (by simpa using hu)
    | @cons u v _ hedge _ ih =>
      rcases hedge with ⟨nd, hnd, hv⟩
      rw [List.getElem?_map] at hnd
      cases horig : C.nodes[u]? with
      | none => rw [horig] at hnd; cases hnd
      | some orig =>
        rw [horig] at hnd; simp only [Option.map_some, Option.some.injEq] at hnd; subst hnd
        exact .cons ⟨orig, horig, conditionDecNode_children_subset α orig hv⟩ ih
  have hdec_orig : ∀ u x, DecVarAt (C.nodes.map (conditionDecNode α)) u x →
      DecVarAt C.nodes u x := by
    intro u x ⟨lo, hi, hnd⟩
    rw [List.getElem?_map] at hnd
    cases horig : C.nodes[u]? with
    | none => simp [horig] at hnd
    | some orig =>
      cases orig with
      | sink _ | andNode _ => simp [horig, conditionDecNode] at hnd
      | dec w lo' hi' =>
        simp only [horig, Option.map_some, conditionDecNode] at hnd
        cases hα : α w with
        | some b => cases b <;> simp [hα] at hnd
        | none =>
          simp only [hα, Option.some.injEq, DecDNNFNode.dec.injEq] at hnd
          rcases hnd with ⟨rfl, rfl, rfl⟩
          exact ⟨lo', hi', horig⟩
  intro p hp
  have hbase := horg p (hpath_orig (C.root :: p) hp)
  intro a b hab x y hx hy
  exact hbase a b hab x y (hdec_orig _ x hx) (hdec_orig _ y hy)

/-! ## Section 5: Top-Down Compilation Semantics (`Algorithm 1`) and `Lemmas 3, 5, 6` -/

/-- Cutset selection strategy in Algorithm 1. -/
inductive CutsetPolicy (n : Nat) where
  /- Dynamic `(1 + epsNum/epsDen)`-approximate `(p/q)`-balanced separator policy (`Compile_{d,ε}`). -/
  | dynamic (p q epsNum epsDen : Nat)
  /- Static tree-decomposition policy (`Compile_s`): fixed tree decomposition `TD` of `G[V]`. -/
  | static (V : Finset (Fin n)) (G : UFiniteGraph n) (TD : TreeDecomp G V)

/-- Caching mode of Algorithm 1. -/
inductive CacheMode where
  /- No caching. -/
  | none
  /- Syntactic formula caching (`Compile`). -/
  | syntactic
  /- Semantic caching (`Compile[smc]`): reuses cached `F'` with `SemEquiv F' F` and
  `varsCNF F' ⊆ varsCNF F`. -/
  | semantic
  deriving DecidableEq, Repr

/-- Inprocessing mode of Algorithm 1. -/
inductive ProcessMode where
  /- No inprocessing (`process(F) = (F, ∅)`). -/
  | none
  /- Full backbone identification (`Compile[bb]`). -/
  | backbone
  deriving DecidableEq, Repr

/-- Complete configuration of Algorithm 1. -/
structure CompileConfig (n : Nat) where
  /- Cutset selection policy. -/
  policy : CutsetPolicy n
  /- Caching strategy. -/
  cacheMode : CacheMode
  /- Inprocessing strategy. -/
  procMode : ProcessMode

/-- Mutable DAG and cache state threaded across recursive calls of Algorithm 1. -/
structure CompilerState (n : Nat) where
  /- Bottom-up DAG node table (indices `0` and `1` hold `sink false` and `sink true`). -/
  nodes : List (DecDNNFNode n)
  /- Cache mapping previously compiled CNF formulas to their DAG node indices. -/
  cache : List (CNF n × Nat)
  deriving DecidableEq, Repr

/-- Initial compiler state containing the canonical `0`-sink (index `0`) and `1`-sink (index `1`). -/
def CompilerState.init (n : Nat) : CompilerState n := ⟨[.sink false, .sink true], []⟩

/-- Appends one node to `st.nodes`, returning its fresh index and updated state. -/
def CompilerState.pushNode {n : Nat} (st : CompilerState n) (nd : DecDNNFNode n) :
    Nat × CompilerState n :=
  (st.nodes.length, ⟨st.nodes ++ [nd], st.cache⟩)

/-- Inserts `(F, idx)` into `st.cache`. -/
def CompilerState.addCache {n : Nat} (st : CompilerState n) (F : CNF n) (idx : Nat) :
    CompilerState n :=
  ⟨st.nodes, (F, idx) :: st.cache⟩

/-- Appends decision nodes implementing the literals of `τ` and returns their indices. -/
def appendTermLits {n : Nat} : List (DecDNNFNode n) → Term n → List Nat × List (DecDNNFNode n)
  | nodes, [] => ([], nodes)
  | nodes, (v, pos) :: rest =>
      let nd : DecDNNFNode n := if pos then .dec v 0 1 else .dec v 1 0
      let r := appendTermLits (nodes ++ [nd]) rest
      (nodes.length :: r.1, r.2)

/-- Wraps node index `idx` with backbone term `τ` via a decomposable `∧`-node (no-op if `τ = []`). -/
def wrapBackbone {n : Nat} (st : CompilerState n) (τ : Term n) (idx : Nat) :
    Nat × CompilerState n :=
  match τ with
  | [] => (idx, st)
  | _ :: _ =>
      let r := appendTermLits st.nodes τ
      (r.2.length, ⟨r.2 ++ [.andNode (r.1 ++ [idx])], st.cache⟩)

/-- Helper computing the final `(outIdx, stOut)` of a cache-miss node push, backbone wrap, and
cache update. -/
def finalizeNode {n : Nat} (st : CompilerState n) (nd : DecDNNFNode n) (τ : Term n)
    (F' : CNF n) : Nat × CompilerState n :=
  let p := st.pushNode nd
  let w := wrapBackbone p.2 τ p.1
  (w.1, w.2.addCache F' p.1)

/-- Admissible `process(F) = (F', τ)` step under `ProcessMode`. -/
def ValidProcess {n : Nat} (pm : ProcessMode) (F F' : CNF n) (τ : Term n) : Prop :=
  match pm with
  | .none => F' = F ∧ τ = []
  | .backbone =>
      (¬ IsSat F ∧ F' = [[]] ∧ τ = []) ∨
      (IsBackboneTerm F τ ∧ F' = conditionCNF F (assignOfTerm τ))

/-- Admissible cache lookup for `F'` in `st.cache` under `CacheMode`. -/
def CacheHit {n : Nat} (cm : CacheMode) (cache : List (CNF n × Nat)) (F' : CNF n)
    (idx : Nat) : Prop :=
  match cm with
  | .none => False
  | .syntactic => (F', idx) ∈ cache
  | .semantic => ∃ F'', (F'', idx) ∈ cache ∧ SemEquiv F'' F' ∧ varsCNF F'' ⊆ varsCNF F'

/-- Admissible `selectCutset(F')` output `S` under `CutsetPolicy`. -/
def ValidCutset {n : Nat} (pol : CutsetPolicy n) (F' : CNF n) (S : Finset (Fin n)) : Prop :=
  match pol with
  | .dynamic p q epsNum epsDen =>
      S.Nonempty ∧ IsBalancedSep (primalGraph F') (varsCNF F') S p q ∧
      epsDen * S.card ≤ (epsDen + epsNum) * minBalancedSepSize (primalGraph F') (varsCNF F') p q
  | .static V G TD =>
      (∀ u v, (primalGraph F').adj u v = true → G.adj u v = true) ∧
      varsCNF F' ⊆ V ∧
      ∃ tR : Fin TD.numNodes,
        (TD.bag tR ∩ varsCNF F').Nonempty ∧
        (∀ t, (TD.bag t ∩ varsCNF F').Nonempty → TD.tree.IsDescendantOf t tR) ∧
        S = TD.bag tR ∩ varsCNF F'

mutual
  /-- Big-step relational semantics of Algorithm 1 (`Compile(F, S)`) threading `CompilerState`. -/
  inductive CompileRun {n : Nat} (cfg : CompileConfig n) :
      CNF n → Finset (Fin n) → CompilerState n → Nat → CompilerState n → Prop where
    /- Line 4 (`F' = 0`): contradiction collapses immediately to the `0`-sink (index `0`). -/
    | base_false {F F' : CNF n} {S : Finset (Fin n)} {τ : Term n} {st : CompilerState n}
        (hproc : ValidProcess cfg.procMode F F' τ) (hunsat : [] ∈ F') :
        CompileRun cfg F S st 0 st
    /- Line 4 (`F' = 1`): empty formula returns the `1`-sink (index `1`), wrapped with `τ`. -/
    | base_true {F : CNF n} {S : Finset (Fin n)} {τ : Term n} {st : CompilerState n}
        (hproc : ValidProcess cfg.procMode F [] τ) :
        CompileRun cfg F S st (wrapBackbone st τ 1).1 (wrapBackbone st τ 1).2
    /- Line 5 (cache hit): reuses a matching cached node index `idx`, wrapped with `τ`. -/
    | cache_hit {F F' : CNF n} {S : Finset (Fin n)} {τ : Term n} {st : CompilerState n}
        {idx : Nat}
        (hproc : ValidProcess cfg.procMode F F' τ)
        (hnoempty : [] ∉ F') (hne : F' ≠ [])
        (hhit : CacheHit cfg.cacheMode st.cache F' idx) :
        CompileRun cfg F S st (wrapBackbone st τ idx).1 (wrapBackbone st τ idx).2
    /- Lines 6–7 (component split): compiles `≥ 2` connected components independently with
    reset cutset `∅`, joins them in a decomposable `∧`-node, wraps with `τ`, and caches `F'`. -/
    | split_comps {F F' : CNF n} {S : Finset (Fin n)} {τ : Term n}
        {st stMid : CompilerState n}
        {comps : List (Finset (Fin n))} {kidIdxs : List Nat}
        (hproc : ValidProcess cfg.procMode F F' τ)
        (hnoempty : [] ∉ F') (hne : F' ≠ [])
        (hmiss : ∀ idx, ¬ CacheHit cfg.cacheMode st.cache F' idx)
        (hcomps_nodup : comps.Nodup)
        (hcomps_iff : ∀ C, C ∈ comps ↔ C ∈ connectedComps (primalGraph F') (varsCNF F'))
        (hmulti : 2 ≤ comps.length)
        (hsub : CompileRunList cfg (comps.map (cnfCompSubformula F')) st kidIdxs stMid) :
        CompileRun cfg F S st
          (finalizeNode stMid (.andNode kidIdxs) τ F').1
          (finalizeNode stMid (.andNode kidIdxs) τ F').2
    /- Lines 8–11 (variable branching): selects `x` from the remaining or fresh cutset,
    recurses on `F'|x=true` and `F'|x=false`, builds `dec x lo hi`, wraps with `τ`, and caches. -/
    | branch_dec {F F' : CNF n} {S S_eff : Finset (Fin n)} {τ : Term n}
        {st stHi stLo : CompilerState n} {x : Fin n} {hiIdx loIdx : Nat}
        (hproc : ValidProcess cfg.procMode F F' τ)
        (hnoempty : [] ∉ F') (hne : F' ≠ [])
        (hmiss : ∀ idx, ¬ CacheHit cfg.cacheMode st.cache F' idx)
        (hconn : IsConnectedIn (primalGraph F') (varsCNF F'))
        (hcut : ((S \ varsTerm τ) ∩ varsCNF F').Nonempty ∧
                  S_eff = (S \ varsTerm τ) ∩ varsCNF F' ∨
                (S \ varsTerm τ) ∩ varsCNF F' = ∅ ∧ ValidCutset cfg.policy F' S_eff)
        (hx : x ∈ S_eff)
        (hhi : CompileRun cfg (conditionCNF F' (PartialAssign.single x true))
          (S_eff.erase x) st hiIdx stHi)
        (hlo : CompileRun cfg (conditionCNF F' (PartialAssign.single x false))
          (S_eff.erase x) stHi loIdx stLo) :
        CompileRun cfg F S st
          (finalizeNode stLo (.dec x loIdx hiIdx) τ F').1
          (finalizeNode stLo (.dec x loIdx hiIdx) τ F').2

  /-- Sequential execution of `CompileRun` across a list of component subformulas with `S = ∅`. -/
  inductive CompileRunList {n : Nat} (cfg : CompileConfig n) :
      List (CNF n) → CompilerState n → List Nat → CompilerState n → Prop where
    /- Base case: empty component list. -/
    | nil (st : CompilerState n) : CompileRunList cfg [] st [] st
    /- Step: compile head component with `S = ∅`, then thread state into remaining components. -/
    | cons {H : CNF n} {Hs : List (CNF n)} {st st1 st2 : CompilerState n}
        {idx : Nat} {idxs : List Nat}
        (hhead : CompileRun cfg H ∅ st idx st1)
        (htail : CompileRunList cfg Hs st1 idxs st2) :
        CompileRunList cfg (H :: Hs) st (idx :: idxs) st2
end

/-- `C` is a valid `DecisionDNNF` circuit output by `cfg` on formula `F`. -/
def CompileOutput {n : Nat} (cfg : CompileConfig n) (F : CNF n) (C : DecisionDNNF n) : Prop :=
  ∃ stOut : CompilerState n,
    CompileRun cfg F ∅ (CompilerState.init n) C.root stOut ∧ C.nodes = stOut.nodes

/-- Bare `Compile_s(F, TD)` (syntactic caching, no `[bb]`). -/
def cfgStaticBare {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) : CompileConfig n := ⟨.static V G TD, .syntactic, .none⟩

/-- `Compile_s[smc](F, TD)` (semantic caching, no `[bb]`). -/
def cfgStaticSMC {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) : CompileConfig n := ⟨.static V G TD, .semantic, .none⟩

/-- `Compile_s[smc, bb](F, TD)` (semantic caching + backbone identification). -/
def cfgStaticSMCBB {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) : CompileConfig n := ⟨.static V G TD, .semantic, .backbone⟩

/-- Bare `Compile_d(F)` (`2/3`-balanced, `ε = 0`, syntactic cache, no `[bb]`). -/
def cfgDynamicBare (n : Nat) : CompileConfig n := ⟨.dynamic 2 3 0 1, .syntactic, .none⟩

/-- `Compile_{d,eps}[smc, bb](F)` (`2/3`-balanced, factor `1 + epsNum/epsDen`, `[smc, bb]`). -/
def cfgDynamicSMCBB (n epsNum epsDen : Nat) : CompileConfig n :=
  ⟨.dynamic 2 3 epsNum epsDen, .semantic, .backbone⟩

/-- State soundness invariant preserved by `CompileRun`. -/
def StateSound {n : Nat} (st : CompilerState n) : Prop :=
  2 ≤ st.nodes.length ∧
  st.nodes[0]? = some (.sink false) ∧
  st.nodes[1]? = some (.sink true) ∧
  DecTableWF st.nodes ∧
  ∀ F' idx, (F', idx) ∈ st.cache →
    idx < st.nodes.length ∧
    (∀ x, decEvalAt st.nodes x idx = evalCNF F' x) ∧
    decVarsAt st.nodes idx ⊆ varsCNF F'

/-- Static organization invariant extending `StateSound`: every cached node is `TD`-organized. -/
def StaticStateInv {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) (st : CompilerState n) : Prop :=
  StateSound st ∧ ∀ F' idx, (F', idx) ∈ st.cache → OrganizedAt TD st.nodes idx

/-- `CompilerState.init` satisfies `StateSound`. -/
theorem stateSound_init (n : Nat) : StateSound (CompilerState.init n) := by
  refine ⟨by simp [CompilerState.init], rfl, rfl, ⟨?_, ?_, ?_⟩, by simp [CompilerState.init]⟩
  · intro i nd hnd c hc
    cases i with
    | zero => simp [CompilerState.init] at hnd; subst hnd; simp [DecDNNFNode.children] at hc
    | succ i =>
      cases i with
      | zero => simp [CompilerState.init] at hnd; subst hnd; simp [DecDNNFNode.children] at hc
      | succ _ => simp [CompilerState.init] at hnd
  · intro i v lo hi hnd
    cases i with
    | zero => simp [CompilerState.init] at hnd
    | succ i => cases i <;> simp [CompilerState.init] at hnd
  · intro i kids hnd
    cases i with
    | zero => simp [CompilerState.init] at hnd
    | succ i => cases i <;> simp [CompilerState.init] at hnd

/-- Helper: appending any single locally-valid node preserves `DecTableWF`. -/
private theorem decTableWF_push_node {n : Nat} {nodes : List (DecDNNFNode n)}
    (hwf : DecTableWF nodes) (nd : DecDNNFNode n)
    (hlt : ∀ c ∈ nd.children, c < nodes.length)
    (hdec : ∀ v lo hi, nd = .dec v lo hi → v ∉ decVarsAt nodes lo ∧ v ∉ decVarsAt nodes hi)
    (hand : ∀ kids, nd = .andNode kids → kids ≠ [] ∧
      ∀ p q : Fin kids.length, p.val < q.val →
        Disjoint (decVarsAt nodes kids[p]) (decVarsAt nodes kids[q])) :
    DecTableWF (nodes ++ [nd]) := by
  have hlast : ∀ i (d : DecDNNFNode n), (nodes ++ [nd])[i]? = some d →
      (i < nodes.length ∧ nodes[i]? = some d) ∨ (i = nodes.length ∧ d = nd) := by
    intro i d hd
    by_cases hi : i < nodes.length
    · rw [List.getElem?_append_left hi] at hd; exact Or.inl ⟨hi, hd⟩
    · have heq : i = nodes.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hd; cases hd
      subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hd
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hd
      exact Or.inr ⟨rfl, hd.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i d hd c hc
    rcases hlast i d hd with ⟨_, horig⟩ | ⟨rfl, rfl⟩
    · exact hwf.1 i d horig c hc
    · exact hlt c hc
  · intro i v lo hi hd
    rcases hlast i _ hd with ⟨hlti, horig⟩ | ⟨rfl, heq⟩
    · have hlo := Nat.lt_trans (hwf.1 i _ horig lo (by simp [DecDNNFNode.children])) hlti
      have hhi := Nat.lt_trans (hwf.1 i _ horig hi (by simp [DecDNNFNode.children])) hlti
      rw [decVarsAt_append nodes _ hlo, decVarsAt_append nodes _ hhi]; exact hwf.2.1 i v lo hi horig
    · have hlo := hlt lo (by rw [← heq]; simp [DecDNNFNode.children])
      have hhi := hlt hi (by rw [← heq]; simp [DecDNNFNode.children])
      rw [decVarsAt_append nodes _ hlo, decVarsAt_append nodes _ hhi]; exact hdec v lo hi heq.symm
  · intro i kids hd
    rcases hlast i _ hd with ⟨hlti, horig⟩ | ⟨rfl, heq⟩
    · have hb := hwf.2.2 i kids horig
      refine ⟨hb.1, fun p q hpq => ?_⟩
      have hp := Nat.lt_trans (hwf.1 i _ horig kids[p] (by simp [DecDNNFNode.children])) hlti
      have hq := Nat.lt_trans (hwf.1 i _ horig kids[q] (by simp [DecDNNFNode.children])) hlti
      rw [decVarsAt_append nodes _ hp, decVarsAt_append nodes _ hq]; exact hb.2 p q hpq
    · have hb := hand kids heq.symm
      refine ⟨hb.1, fun p q hpq => ?_⟩
      have hp := hlt kids[p] (by rw [← heq]; simp [DecDNNFNode.children])
      have hq := hlt kids[q] (by rw [← heq]; simp [DecDNNFNode.children])
      rw [decVarsAt_append nodes _ hp, decVarsAt_append nodes _ hq]; exact hb.2 p q hpq

/-- Helper: pushing a well-formed node preserves `StateSound`. -/
private theorem stateSound_pushNode {n : Nat} {st : CompilerState n} (hs : StateSound st)
    (nd : DecDNNFNode n) (hwf : DecTableWF (st.nodes ++ [nd])) :
    StateSound (st.pushNode nd).2 := by
  refine ⟨by simp [CompilerState.pushNode]; have := hs.1; omega,
    by simp only [CompilerState.pushNode]; rw [List.getElem?_append_left (by have := hs.1; omega)]; exact hs.2.1,
    by simp only [CompilerState.pushNode]; rw [List.getElem?_append_left (by have := hs.1; omega)]; exact hs.2.2.1,
    hwf, fun G' j hj => ?_⟩
  rcases hs.2.2.2.2 G' j hj with ⟨hjlt, hjev, hjv⟩
  exact ⟨by simp [CompilerState.pushNode]; omega,
    fun x => by simp only [CompilerState.pushNode]; rw [decEvalAt_append _ _ x hjlt]; exact hjev x,
    by simp only [CompilerState.pushNode]; rw [decVarsAt_append _ _ hjlt]; exact hjv⟩

/-- Specification of `appendTermLits`. -/
private theorem appendTermLits_spec {n : Nat} (nodes : List (DecDNNFNode n)) (τ : Term n)
    (h2 : 2 ≤ nodes.length) (h0 : nodes[0]? = some (.sink false))
    (h1 : nodes[1]? = some (.sink true)) (hwf : DecTableWF nodes) :
    let res := appendTermLits nodes τ
    (∃ extra, res.2 = nodes ++ extra) ∧
    DecTableWF res.2 ∧
    res.1.length = τ.length ∧
    (∀ (k : Nat) (hk : k < τ.length) (idx : Nat), res.1[k]? = some idx →
      idx < res.2.length ∧
      (∀ x, decEvalAt res.2 x idx = evalLit τ[k] x) ∧
      decVarsAt res.2 idx = {τ[k].1} ∧
      ∀ (G : UFiniteGraph n) (V : Finset (Fin n)) (TD : TreeDecomp G V),
        OrganizedAt TD res.2 idx) := by
  induction τ generalizing nodes with
  | nil => exact ⟨⟨[], by simp [appendTermLits]⟩, hwf, rfl, fun _ hk => by simp at hk⟩
  | cons l rest ih =>
    rcases l with ⟨v, pos⟩
    let nd : DecDNNFNode n := if pos then .dec v 0 1 else .dec v 1 0
    have hwf1 : DecTableWF (nodes ++ [nd]) := decTableWF_push_node hwf nd
      (fun c hc => by
        cases pos
        · simp [nd, DecDNNFNode.children] at hc; rcases hc with rfl | rfl <;> omega
        · simp [nd, DecDNNFNode.children] at hc; rcases hc with rfl | rfl <;> omega)
      (fun w lo hi heq => by
        cases pos
        · simp only [nd, Bool.false_eq_true, ↓reduceIte, DecDNNFNode.dec.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩; rw [decVarsAt_sink _ h0, decVarsAt_sink _ h1]; simp
        · simp only [nd, ↓reduceIte, DecDNNFNode.dec.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩; rw [decVarsAt_sink _ h0, decVarsAt_sink _ h1]; simp)
      (fun kids heq => by cases pos <;> simp [nd] at heq)
    have h0' : (nodes ++ [nd])[0]? = some (.sink false) := by
      rw [List.getElem?_append_left (by omega)]; exact h0
    have h1' : (nodes ++ [nd])[1]? = some (.sink true) := by
      rw [List.getElem?_append_left (by omega)]; exact h1
    rcases ih (nodes ++ [nd]) (by simp; omega) h0' h1' hwf1 with ⟨⟨ex, hex⟩, hwf2, hlen2, hsp2⟩
    refine ⟨⟨nd :: ex, by simpa [appendTermLits, List.append_assoc] using hex⟩, hwf2,
      by simp only [appendTermLits, List.length_cons]; exact congrArg Nat.succ hlen2, fun k hk idx hidx => ?_⟩
    cases k with
    | zero =>
      simp only [appendTermLits, List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
      simp only [List.getElem_cons_zero]
      have hlt1 : nodes.length < (nodes ++ [nd]).length := by simp
      have hnd_at : (nodes ++ [nd])[nodes.length]? = some nd := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      refine ⟨by change nodes.length < (appendTermLits (nodes ++ [nd]) rest).2.length;
                 rw [hex, List.length_append]; omega, ?_, ?_, ?_⟩
      · intro x; change decEvalAt (appendTermLits (nodes ++ [nd]) rest).2 x nodes.length = _
        rw [hex, decEvalAt_append (nodes ++ [nd]) ex x hlt1]
        cases pos
        · simp only [nd, Bool.false_eq_true, ↓reduceIte] at hnd_at h0' h1' ⊢
          rw [decEvalAt_dec x hnd_at (by omega) (by omega), decEvalAt_sink _ _ h1',
            decEvalAt_sink _ _ h0']; cases hx : x v <;> simp [evalLit, hx]
        · simp only [nd, ↓reduceIte] at hnd_at h0' h1' ⊢
          rw [decEvalAt_dec x hnd_at (by omega) (by omega), decEvalAt_sink _ _ h0',
            decEvalAt_sink _ _ h1']; cases hx : x v <;> simp [evalLit, hx]
      · change decVarsAt (appendTermLits (nodes ++ [nd]) rest).2 nodes.length = _
        rw [hex, decVarsAt_append (nodes ++ [nd]) ex hlt1]
        cases pos
        · simp only [nd, Bool.false_eq_true, ↓reduceIte] at hnd_at h0' h1' ⊢
          rw [decVarsAt_dec hnd_at (by omega) (by omega), decVarsAt_sink _ h1',
            decVarsAt_sink _ h0']; simp
        · simp only [nd, ↓reduceIte] at hnd_at h0' h1' ⊢
          rw [decVarsAt_dec hnd_at (by omega) (by omega), decVarsAt_sink _ h0',
            decVarsAt_sink _ h1']; simp
      · intro G V TD; change OrganizedAt TD (appendTermLits (nodes ++ [nd]) rest).2 nodes.length
        rw [hex]; refine organizedAt_append TD hwf1 hlt1 ?_
        cases pos
        · simp only [nd, Bool.false_eq_true, ↓reduceIte] at hnd_at h0' h1' hwf1 ⊢
          exact organizedAt_dec TD hwf1 hnd_at (organizedAt_sink TD h1') (organizedAt_sink TD h0')
            (by rw [decVarsAt_sink _ h1', decVarsAt_sink _ h0']; simp)
        · simp only [nd, ↓reduceIte] at hnd_at h0' h1' hwf1 ⊢
          exact organizedAt_dec TD hwf1 hnd_at (organizedAt_sink TD h0') (organizedAt_sink TD h1')
            (by rw [decVarsAt_sink _ h0', decVarsAt_sink _ h1']; simp)
    | succ k' =>
      simp only [appendTermLits, List.getElem?_cons_succ] at hidx
      exact hsp2 k' (by simp at hk; omega) idx hidx

/-- Specification of `wrapBackbone`. -/
private theorem wrapBackbone_spec {n : Nat} {st : CompilerState n} (hs : StateSound st)
    {τ : Term n} {idx : Nat} (hidx : idx < st.nodes.length)
    (hnodup : (τ.map Prod.fst).Nodup)
    (hdisj : Disjoint (varsTerm τ) (decVarsAt st.nodes idx)) :
    let w := wrapBackbone st τ idx
    (∃ extra, w.2.nodes = st.nodes ++ extra) ∧
    w.2.cache = st.cache ∧
    w.1 < w.2.nodes.length ∧
    StateSound w.2 ∧
    (∀ x, decEvalAt w.2.nodes x w.1 = (evalTerm τ x && decEvalAt st.nodes x idx)) ∧
    decVarsAt w.2.nodes w.1 = varsTerm τ ∪ decVarsAt st.nodes idx ∧
    (∀ (G : UFiniteGraph n) (V : Finset (Fin n)) (TD : TreeDecomp G V),
      OrganizedAt TD st.nodes idx →
      (∀ F' j, (F', j) ∈ st.cache → OrganizedAt TD st.nodes j) →
      OrganizedAt TD w.2.nodes w.1 ∧
      ∀ F' j, (F', j) ∈ w.2.cache → OrganizedAt TD w.2.nodes j) := by
  cases τ with
  | nil =>
    dsimp only [wrapBackbone]
    refine ⟨⟨[], by simp⟩, rfl, hidx, hs, fun _ => by simp [evalTerm],
      by simp [varsTerm], fun _ _ _ ho hc => ⟨ho, hc⟩⟩
  | cons l rest =>
    dsimp only [wrapBackbone]
    let τ' := l :: rest
    rcases appendTermLits_spec st.nodes τ' hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 with
      ⟨⟨extra₁, hextra₁⟩, hwf₁, hlen₁, hspec₁⟩
    let litIdxs := (appendTermLits st.nodes τ').1
    let nodes₁ := (appendTermLits st.nodes τ').2
    let kids := litIdxs ++ [idx]
    have hlen_lit : litIdxs.length = τ'.length := hlen₁
    have hidx₁ : idx < nodes₁.length := by
      show idx < (appendTermLits st.nodes τ').2.length
      rw [hextra₁, List.length_append]; omega
    have hlit_sp : ∀ (k : Nat) (hk : k < τ'.length) (hk' : k < litIdxs.length),
        litIdxs[k] < nodes₁.length ∧
        (∀ x, decEvalAt nodes₁ x litIdxs[k] = evalLit τ'[k] x) ∧
        decVarsAt nodes₁ litIdxs[k] = {τ'[k].1} ∧
        ∀ (G : UFiniteGraph n) (V : Finset (Fin n)) (TD : TreeDecomp G V),
          OrganizedAt TD nodes₁ litIdxs[k] := fun k hk hk' =>
      hspec₁ k hk litIdxs[k] (List.getElem?_eq_getElem hk')
    have hkids_lt : ∀ c ∈ kids, c < nodes₁.length := by
      intro c hc; rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · rcases List.mem_iff_getElem.1 hc with ⟨k, hk, rfl⟩
        exact (hlit_sp k (by omega) hk).1
      · exact hidx₁
    have hkids_disj : ∀ p q : Fin kids.length, p.val < q.val →
        Disjoint (decVarsAt nodes₁ kids[p]) (decVarsAt nodes₁ kids[q]) := by
      intro p q hpq
      have hlen_k : kids.length = τ'.length + 1 := by simp [kids, litIdxs, hlen₁]
      have hpLt := p.isLt; have hqLt := q.isLt
      by_cases hq_last : q.val = τ'.length
      · have hp_lt : p.val < litIdxs.length := by omega
        have hp_eq : kids[p] = litIdxs[p.val] := List.getElem_append_left hp_lt
        have hq_eq : kids[q] = idx := by
          change (litIdxs ++ [idx])[q.val] = idx
          rw [List.getElem_append_right (by omega)]
          have : q.val - litIdxs.length = 0 := by omega
          simp [this]
        rw [hp_eq, hq_eq, (hlit_sp p.val (by omega) hp_lt).2.2.1]
        show Disjoint {τ'[p.val].1} (decVarsAt (appendTermLits st.nodes τ').2 idx)
        rw [hextra₁, decVarsAt_append st.nodes extra₁ hidx, Finset.disjoint_singleton_left]
        exact fun hmem => Finset.disjoint_left.1 hdisj
          ((mem_varsTerm τ' _).2 ⟨τ'[p.val].2, List.getElem_mem (by omega)⟩) hmem
      · have hp_lt : p.val < litIdxs.length := by omega
        have hq_lt : q.val < litIdxs.length := by omega
        have hp_eq : kids[p] = litIdxs[p.val] := List.getElem_append_left hp_lt
        have hq_eq : kids[q] = litIdxs[q.val] := List.getElem_append_left hq_lt
        rw [hp_eq, hq_eq, (hlit_sp p.val (by omega) hp_lt).2.2.1,
          (hlit_sp q.val (by omega) hq_lt).2.2.1, Finset.disjoint_singleton]
        intro heq
        have hp_τ : p.val < (l :: rest).length := by show p.val < τ'.length; omega
        have hq_τ : q.val < (l :: rest).length := by show q.val < τ'.length; omega
        have := (List.nodup_iff_injective_getElem.1 hnodup)
          (a₁ := ⟨p.val, by simpa using hp_τ⟩) (a₂ := ⟨q.val, by simpa using hq_τ⟩)
          (by dsimp only; rw [List.getElem_map, List.getElem_map]; exact heq)
        simp at this; omega
    have hwf₂ : DecTableWF (nodes₁ ++ [.andNode kids]) :=
      decTableWF_push_node hwf₁ (.andNode kids) hkids_lt (by simp)
        (fun ks h => by cases h; exact ⟨by simp [kids], hkids_disj⟩)
    have hex_all : nodes₁ ++ [.andNode kids] = st.nodes ++ (extra₁ ++ [.andNode kids]) := by
      show (appendTermLits st.nodes τ').2 ++ [.andNode kids] = _; rw [hextra₁, List.append_assoc]
    have hout_at : (nodes₁ ++ [.andNode kids])[nodes₁.length]? = some (.andNode kids) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    refine ⟨⟨extra₁ ++ [.andNode kids], hex_all⟩, rfl, by simp, ?_, ?_, ?_, ?_⟩
    · refine ⟨by
          show 2 ≤ (nodes₁ ++ [DecDNNFNode.andNode kids]).length; rw [hex_all, List.length_append]
          have := hs.1; omega,
        by
          show (nodes₁ ++ [DecDNNFNode.andNode kids])[0]? = some (.sink false)
          rw [hex_all, List.getElem?_append_left (by have := hs.1; omega)]; exact hs.2.1,
        by
          show (nodes₁ ++ [DecDNNFNode.andNode kids])[1]? = some (.sink true)
          rw [hex_all, List.getElem?_append_left (by have := hs.1; omega)]; exact hs.2.2.1,
        hwf₂, fun F' j hj => ?_⟩
      rcases hs.2.2.2.2 F' j hj with ⟨hjlt, hjev, hjv⟩
      exact ⟨by
          show j < (nodes₁ ++ [DecDNNFNode.andNode kids]).length; rw [hex_all, List.length_append]; omega,
        fun x => by
          show decEvalAt (nodes₁ ++ [DecDNNFNode.andNode kids]) x j = evalCNF F' x
          rw [hex_all, decEvalAt_append st.nodes _ x hjlt]; exact hjev x,
        by
          show decVarsAt (nodes₁ ++ [DecDNNFNode.andNode kids]) j ⊆ varsCNF F'
          rw [hex_all, decVarsAt_append st.nodes _ hjlt]; exact hjv⟩
    · intro x
      change decEvalAt (nodes₁ ++ [.andNode kids]) x nodes₁.length = (evalTerm τ' x && decEvalAt st.nodes x idx)
      rw [decEvalAt_andNode x hout_at hkids_lt]
      simp only [kids, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      have hidx_ev : decEvalAt (nodes₁ ++ [.andNode kids]) x idx = decEvalAt st.nodes x idx := by
        rw [hex_all, decEvalAt_append st.nodes _ x hidx]
      have hterm_ev : litIdxs.all (decEvalAt (nodes₁ ++ [.andNode kids]) x) = evalTerm τ' x := by
        apply Bool.eq_iff_iff.2; simp only [evalTerm, List.all_eq_true]
        constructor
        · intro hall l' hl'
          rcases List.mem_iff_getElem.1 hl' with ⟨k, hk, rfl⟩
          have hk' : k < litIdxs.length := by omega
          have hmem := hall litIdxs[k] (List.getElem_mem hk')
          rw [decEvalAt_append nodes₁ _ x (hlit_sp k hk hk').1, (hlit_sp k hk hk').2.1 x] at hmem
          exact hmem
        · intro hall c hc
          rcases List.mem_iff_getElem.1 hc with ⟨k, hk, rfl⟩
          have hk' : k < τ'.length := by omega
          rw [decEvalAt_append nodes₁ _ x (hlit_sp k hk' hk).1, (hlit_sp k hk' hk).2.1 x]
          exact hall τ'[k] (List.getElem_mem hk')
      rw [hidx_ev, hterm_ev]
    · change decVarsAt (nodes₁ ++ [.andNode kids]) nodes₁.length = varsTerm τ' ∪ decVarsAt st.nodes idx
      rw [decVarsAt_andNode hout_at hkids_lt]
      ext w; simp only [mem_unionFinsets, kids, List.mem_append, List.mem_singleton, Finset.mem_union]
      constructor
      · rintro ⟨c, hc | rfl, hw⟩
        · rcases List.mem_iff_getElem.1 hc with ⟨k, hk, rfl⟩
          have hk' : k < τ'.length := by omega
          rw [decVarsAt_append nodes₁ _ (hlit_sp k hk' hk).1, (hlit_sp k hk' hk).2.2.1,
            Finset.mem_singleton] at hw
          subst hw; exact Or.inl ((mem_varsTerm τ' _).2 ⟨τ'[k].2, List.getElem_mem hk'⟩)
        · rw [hex_all, decVarsAt_append st.nodes _ hidx] at hw; exact Or.inr hw
      · rintro (hw | hw)
        · rcases (mem_varsTerm τ' w).1 hw with ⟨b, hb⟩
          rcases List.mem_iff_getElem.1 hb with ⟨k, hk, hget⟩
          have hk' : k < litIdxs.length := by omega
          refine ⟨litIdxs[k], Or.inl (List.getElem_mem hk'), ?_⟩
          rw [decVarsAt_append nodes₁ _ (hlit_sp k hk hk').1, (hlit_sp k hk hk').2.2.1,
            Finset.mem_singleton, hget]
        · exact ⟨idx, Or.inr rfl, by rw [hex_all, decVarsAt_append st.nodes _ hidx]; exact hw⟩
    · intro G V TD hidx_org hcache_org
      refine ⟨?_, fun F' j hj => ?_⟩
      · change OrganizedAt TD (nodes₁ ++ [.andNode kids]) nodes₁.length
        refine organizedAt_andNode TD hout_at fun c hc => ?_
        rw [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · rcases List.mem_iff_getElem.1 hc with ⟨k, hk, rfl⟩
          have hk' : k < τ'.length := by omega
          exact organizedAt_append TD hwf₁ (hlit_sp k hk' hk).1 ((hlit_sp k hk' hk).2.2.2 G V TD)
        · rw [hex_all]; exact organizedAt_append TD hs.2.2.2.1 hidx hidx_org
      · show OrganizedAt TD (nodes₁ ++ [.andNode kids]) j
        rw [hex_all]; exact organizedAt_append TD hs.2.2.2.1 (hs.2.2.2.2 F' j hj).1 (hcache_org F' j hj)

/-- Helper extracting soundness properties of a `ValidProcess` step. -/
private theorem validProcess_props {n : Nat} {pm : ProcessMode} {F F' : CNF n} {τ : Term n}
    (hproc : ValidProcess pm F F' τ) :
    (τ.map Prod.fst).Nodup ∧
    varsTerm τ ⊆ varsCNF F ∧
    varsCNF F' ⊆ varsCNF F \ varsTerm τ ∧
    ([] ∈ F' → ∀ x, evalCNF F x = false) ∧
    ([] ∉ F' → ∀ x, evalCNF F x = (evalTerm τ x && evalCNF F' x)) := by
  cases pm with
  | none =>
    rcases hproc with ⟨rfl, rfl⟩
    refine ⟨List.nodup_nil, by simp [varsTerm], by simp [varsTerm], ?_, fun _ _ => by simp [evalTerm]⟩
    intro hemp x; rw [Bool.eq_false_iff]; intro ht
    simp only [evalCNF, List.all_eq_true] at ht; have h0 := ht [] hemp; simp [evalClause] at h0
  | backbone =>
    rcases hproc with ⟨hunsat, rfl, rfl⟩ | ⟨hbb, rfl⟩
    · refine ⟨List.nodup_nil, by simp [varsTerm], by simp [varsTerm], ?_,
        fun hno => False.elim (hno (List.mem_cons_self ..))⟩
      intro _ x
      cases hFx : evalCNF F x with | false => rfl | true => exact False.elim (hunsat ⟨x, hFx⟩)
    · refine ⟨hbb.2.1,
        fun v hv => by rcases (mem_varsTerm τ v).1 hv with ⟨b, hb⟩; exact (hbb.2.2.1 (v, b) hb).1,
        by simpa [dom_assignOfTerm] using varsCNF_conditionCNF_subset F (assignOfTerm τ),
        ?_, fun _ x => evalCNF_eq_backbone_and_cond hbb x⟩
      intro hemp x; rw [evalCNF_eq_backbone_and_cond hbb x]
      have hf : evalCNF (conditionCNF F (assignOfTerm τ)) x = false := by
        rw [Bool.eq_false_iff]; intro ht; simp only [evalCNF, List.all_eq_true] at ht
        have h0 := ht [] hemp; simp [evalClause] at h0
      rw [hf, Bool.and_false]

/-- Helper: `wrapBackbone` always appends nodes without modifying the prefix. -/
private theorem wrapBackbone_nodes_append {n : Nat} (st : CompilerState n) (τ : Term n) (idx : Nat) :
    ∃ ex, (wrapBackbone st τ idx).2.nodes = st.nodes ++ ex := by
  cases τ with
  | nil => exact ⟨[], by simp [wrapBackbone]⟩
  | cons l rest =>
    suffices ∀ (ns : List (DecDNNFNode n)) (t : Term n), ∃ e, (appendTermLits ns t).2 = ns ++ e by
      rcases this st.nodes (l :: rest) with ⟨e, he⟩
      exact ⟨e ++ [.andNode ((appendTermLits st.nodes (l :: rest)).1 ++ [idx])], by
        simp [wrapBackbone, he, List.append_assoc]⟩
    intro ns t
    induction t generalizing ns with
    | nil => exact ⟨[], by simp [appendTermLits]⟩
    | cons a r ihr =>
      rcases a with ⟨v, pos⟩
      rcases ihr (ns ++ [if pos then .dec v 0 1 else .dec v 1 0]) with ⟨e, he⟩
      exact ⟨(if pos then .dec v 0 1 else .dec v 1 0) :: e, by simpa [appendTermLits, List.append_assoc] using he⟩

/-- Shared soundness helper for `finalizeNode`. -/
private theorem finalizeNode_sound {n : Nat} {st : CompilerState n} {nd : DecDNNFNode n}
    {τ : Term n} {F F' : CNF n} {pm : ProcessMode}
    (hs : StateSound st) (hproc : ValidProcess pm F F' τ) (hnoempty : [] ∉ F')
    (hwf_p : DecTableWF (st.nodes ++ [nd]))
    (hp_eval : ∀ x, decEvalAt (st.nodes ++ [nd]) x st.nodes.length = evalCNF F' x)
    (hp_vars : decVarsAt (st.nodes ++ [nd]) st.nodes.length ⊆ varsCNF F') :
    let res := finalizeNode st nd τ F'
    (∃ ex, res.2.nodes = st.nodes ++ ex) ∧ res.1 < res.2.nodes.length ∧ StateSound res.2 ∧
    (∀ x, decEvalAt res.2.nodes x res.1 = evalCNF F x) ∧ decVarsAt res.2.nodes res.1 ⊆ varsCNF F := by
  have hp := validProcess_props hproc
  let p := st.pushNode nd
  have hsP : StateSound p.2 := stateSound_pushNode hs nd hwf_p
  have hdisj_τ : Disjoint (varsTerm τ) (decVarsAt p.2.nodes p.1) :=
    Finset.disjoint_left.2 fun v hvτ hvp => (Finset.mem_sdiff.1 (hp.2.2.1 (hp_vars hvp))).2 hvτ
  have hw := wrapBackbone_spec hsP (by simp [p, CompilerState.pushNode]) hp.1 hdisj_τ
  rcases hw.1 with ⟨exW, hexW⟩
  refine ⟨⟨nd :: exW, by simp only [finalizeNode, CompilerState.addCache]; rw [hexW]; simp [p, CompilerState.pushNode]⟩,
    hw.2.2.1, ?_, fun x => by
      simp only [finalizeNode, CompilerState.addCache]
      rw [hw.2.2.2.2.1 x]; simp only [p, CompilerState.pushNode]; rw [hp_eval x, hp.2.2.2.2 hnoempty x],
    by
      simp only [finalizeNode, CompilerState.addCache]; rw [hw.2.2.2.2.2.1]
      exact Finset.union_subset hp.2.1
        (Finset.Subset.trans hp_vars (Finset.Subset.trans hp.2.2.1 Finset.sdiff_subset))⟩
  have hsW := hw.2.2.2.1
  refine ⟨hsW.1, hsW.2.1, hsW.2.2.1, hsW.2.2.2.1, fun G' j hj => ?_⟩
  simp only [finalizeNode, CompilerState.addCache, List.mem_cons] at hj
  rcases hj with ⟨rfl, rfl⟩ | hj'
  · have hplt : p.1 < p.2.nodes.length := by simp [p, CompilerState.pushNode]
    exact ⟨by show p.1 < (wrapBackbone p.2 τ p.1).2.nodes.length; rw [hexW, List.length_append]; omega,
      fun x => by show decEvalAt (wrapBackbone p.2 τ p.1).2.nodes x p.1 = evalCNF F' x
                  rw [hexW, decEvalAt_append _ _ x hplt]; exact hp_eval x,
      by show decVarsAt (wrapBackbone p.2 τ p.1).2.nodes p.1 ⊆ varsCNF F'
         rw [hexW, decVarsAt_append _ _ hplt]; exact hp_vars⟩
  · exact hsW.2.2.2.2 G' j hj'

/-- Shared `TD`-organization helper for `finalizeNode`. -/
private theorem finalizeNode_organized {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) {st : CompilerState n} {nd : DecDNNFNode n}
    {τ : Term n} {F F' : CNF n} {pm : ProcessMode}
    (hinv : StaticStateInv TD st) (hproc : ValidProcess pm F F' τ)
    (hsFull : StateSound (finalizeNode st nd τ F').2)
    (hp_org : OrganizedAt TD (st.nodes ++ [nd]) st.nodes.length) :
    StaticStateInv TD (finalizeNode st nd τ F').2 ∧
    OrganizedAt TD (finalizeNode st nd τ F').2.nodes (finalizeNode st nd τ F').1 := by
  have hp := validProcess_props hproc
  let p := st.pushNode nd
  rcases wrapBackbone_nodes_append p.2 τ p.1 with ⟨exW0, hexW0⟩
  have hwf_p : DecTableWF p.2.nodes := by
    have hall : DecTableWF (wrapBackbone p.2 τ p.1).2.nodes := hsFull.2.2.2.1
    rw [hexW0] at hall; exact decTableWF_of_append hall
  have hsP : StateSound p.2 := stateSound_pushNode hinv.1 nd hwf_p
  have hp_cache_org : ∀ G' j, (G', j) ∈ p.2.cache → OrganizedAt TD p.2.nodes j := fun G' j hj =>
    organizedAt_append TD hinv.1.2.2.2.1 (hinv.1.2.2.2.2 G' j hj).1 (hinv.2 G' j hj)
  have hdisj_τ : Disjoint (varsTerm τ) (decVarsAt p.2.nodes p.1) := by
    have hvars_p := (hsFull.2.2.2.2 F' p.1 (List.mem_cons_self ..)).2.2
    change decVarsAt (wrapBackbone p.2 τ p.1).2.nodes p.1 ⊆ varsCNF F' at hvars_p
    rw [hexW0, decVarsAt_append p.2.nodes exW0 (by simp [p, CompilerState.pushNode])] at hvars_p
    exact Finset.disjoint_left.2 fun v hvτ hvp => (Finset.mem_sdiff.1 (hp.2.2.1 (hvars_p hvp))).2 hvτ
  have hw := wrapBackbone_spec hsP (by simp [p, CompilerState.pushNode]) hp.1 hdisj_τ
  have horgW := hw.2.2.2.2.2.2 G V TD hp_org hp_cache_org
  rcases hw.1 with ⟨exW, hexW⟩
  refine ⟨⟨hsFull, fun G' j hj => ?_⟩, horgW.1⟩
  simp only [finalizeNode, CompilerState.addCache, List.mem_cons] at hj
  rcases hj with ⟨rfl, rfl⟩ | hj'
  · change OrganizedAt TD (wrapBackbone p.2 τ p.1).2.nodes p.1
    rw [hexW]; exact organizedAt_append TD hsP.2.2.2.1 (by simp [p, CompilerState.pushNode]) hp_org
  · exact horgW.2 G' j hj'

/-- Soundness of `CompileRun`: monotonically extends `nodes`, preserves `StateSound`, outputs a
well-formed node computing `evalCNF F`, and uses only variables in `varsCNF F`. -/
theorem compileRun_sound {n : Nat} {cfg : CompileConfig n} {F : CNF n} {S : Finset (Fin n)}
    {st stOut : CompilerState n} {out : Nat}
    (hrun : CompileRun cfg F S st out stOut) (hs : StateSound st) :
    (∃ extra, stOut.nodes = st.nodes ++ extra) ∧
    out < stOut.nodes.length ∧
    StateSound stOut ∧
    (∀ x, decEvalAt stOut.nodes x out = evalCNF F x) ∧
    decVarsAt stOut.nodes out ⊆ varsCNF F := by
  exact (@CompileRun.rec n cfg
    (fun F _ st out stOut _ =>
      StateSound st →
      (∃ extra, stOut.nodes = st.nodes ++ extra) ∧ out < stOut.nodes.length ∧ StateSound stOut ∧
      (∀ x, decEvalAt stOut.nodes x out = evalCNF F x) ∧ decVarsAt stOut.nodes out ⊆ varsCNF F)
    (fun Hs st idxs stOut _ =>
      StateSound st →
      (∃ extra, stOut.nodes = st.nodes ++ extra) ∧ idxs.length = Hs.length ∧ StateSound stOut ∧
      ∀ (k : Nat) (hk : k < Hs.length) (idx : Nat), idxs[k]? = some idx →
        idx < stOut.nodes.length ∧ (∀ x, decEvalAt stOut.nodes x idx = evalCNF Hs[k] x) ∧
        decVarsAt stOut.nodes idx ⊆ varsCNF Hs[k])
    (by -- base_false
      intro F F' S τ st hproc hunsat hs
      have hp := validProcess_props hproc
      exact ⟨⟨[], by simp⟩, by have := hs.1; omega, hs,
        fun x => by rw [decEvalAt_sink _ _ hs.2.1, hp.2.2.2.1 hunsat x],
        by rw [decVarsAt_sink _ hs.2.1]; exact Finset.empty_subset _⟩)
    (by -- base_true
      intro F S τ st hproc hs
      have hp := validProcess_props hproc
      have hw := wrapBackbone_spec hs (by have := hs.1; omega : 1 < st.nodes.length) hp.1
        (by rw [decVarsAt_sink _ hs.2.2.1]; exact Finset.disjoint_empty_right _)
      refine ⟨hw.1, hw.2.2.1, hw.2.2.2.1, ?_, ?_⟩
      · intro x; rw [hw.2.2.2.2.1 x, decEvalAt_sink _ _ hs.2.2.1, Bool.and_true]
        simpa [evalCNF] using (hp.2.2.2.2 (by simp) x).symm
      · rw [hw.2.2.2.2.2.1, decVarsAt_sink _ hs.2.2.1, Finset.union_empty]; exact hp.2.1)
    (by -- cache_hit
      intro F F' S τ st idx hproc hnoempty _ hhit hs
      have hp := validProcess_props hproc
      have hi : idx < st.nodes.length ∧ (∀ x, decEvalAt st.nodes x idx = evalCNF F' x) ∧
          decVarsAt st.nodes idx ⊆ varsCNF F' := by
        cases hcm : cfg.cacheMode with
        | none => rw [hcm] at hhit; exact False.elim hhit
        | syntactic => rw [hcm] at hhit; exact hs.2.2.2.2 F' idx hhit
        | semantic =>
          rw [hcm] at hhit; rcases hhit with ⟨F'', hmem, heq, hsub⟩
          rcases hs.2.2.2.2 F'' idx hmem with ⟨hlt, hev, hvars⟩
          exact ⟨hlt, fun x => (hev x).trans (heq x), Finset.Subset.trans hvars hsub⟩
      have hdisj : Disjoint (varsTerm τ) (decVarsAt st.nodes idx) :=
        Finset.disjoint_left.2 fun v hvτ hvidx =>
          (Finset.mem_sdiff.1 (hp.2.2.1 (hi.2.2 hvidx))).2 hvτ
      have hw := wrapBackbone_spec hs hi.1 hp.1 hdisj
      exact ⟨hw.1, hw.2.2.1, hw.2.2.2.1,
        fun x => by rw [hw.2.2.2.2.1 x, hi.2.1 x, hp.2.2.2.2 hnoempty x],
        by rw [hw.2.2.2.2.2.1]
           exact Finset.union_subset hp.2.1
             (Finset.Subset.trans hi.2.2 (Finset.Subset.trans hp.2.2.1 Finset.sdiff_subset))⟩)
    (by -- split_comps
      intro F F' S τ st stMid comps kidIdxs hproc hnoempty _ _ hnodup hiff hmulti _ ih hs
      have hp := validProcess_props hproc
      rcases ih hs with ⟨⟨ex1, hex1⟩, hlen_k, hsMid, hsp_k⟩
      have hlen_c : kidIdxs.length = comps.length := by simpa using hlen_k
      have hne_k : kidIdxs ≠ [] := fun he => by rw [he] at hlen_c; simp at hlen_c; omega
      have hsp_j : ∀ (j : Nat) (hj : j < comps.length) (hj' : j < kidIdxs.length),
          kidIdxs[j] < stMid.nodes.length ∧
          (∀ x, decEvalAt stMid.nodes x kidIdxs[j] = evalCNF (cnfCompSubformula F' comps[j]) x) ∧
          decVarsAt stMid.nodes kidIdxs[j] ⊆ varsCNF (cnfCompSubformula F' comps[j]) := fun j hj hj' => by
        have h0 := hsp_k j (by simpa using hj) kidIdxs[j] (List.getElem?_eq_getElem hj')
        simp only [List.getElem_map] at h0; exact h0
      have hlt_k : ∀ c ∈ kidIdxs, c < stMid.nodes.length := fun c hc => by
        rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩; exact (hsp_j j (by omega) hj).1
      have hdisj_k : ∀ p q : Fin kidIdxs.length, p.val < q.val →
          Disjoint (decVarsAt stMid.nodes kidIdxs[p]) (decVarsAt stMid.nodes kidIdxs[q]) := by
        intro p q hpq
        have hp_lt : p.val < comps.length := by have := p.isLt; omega
        have hq_lt : q.val < comps.length := by have := q.isLt; omega
        have hvp := (hsp_j p.val hp_lt p.isLt).2.2
        have hvq := (hsp_j q.val hq_lt q.isLt).2.2
        have hCp := (hiff _).1 (List.getElem_mem hp_lt)
        have hCq := (hiff _).1 (List.getElem_mem hq_lt)
        rw [varsCNF_cnfCompSubformula hCp] at hvp; rw [varsCNF_cnfCompSubformula hCq] at hvq
        have hne_c : comps[p.val] ≠ comps[q.val] := fun heq => by
          have := (List.nodup_iff_injective_getElem.1 hnodup)
            (a₁ := ⟨p.val, hp_lt⟩) (a₂ := ⟨q.val, hq_lt⟩) heq
          simp at this; omega
        exact (connectedComps_pairwiseDisjoint _ _ hCp hCq hne_c).mono hvp hvq
      have hwf_p : DecTableWF (stMid.nodes ++ [.andNode kidIdxs]) :=
        decTableWF_push_node hsMid.2.2.2.1 (.andNode kidIdxs) hlt_k (by simp)
          (fun ks h => by cases h; exact ⟨hne_k, hdisj_k⟩)
      have hp_at : (stMid.nodes ++ [.andNode kidIdxs])[stMid.nodes.length]? = some (.andNode kidIdxs) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have hp_eval : ∀ x, decEvalAt (stMid.nodes ++ [.andNode kidIdxs]) x stMid.nodes.length = evalCNF F' x := by
        intro x; rw [decEvalAt_andNode x hp_at hlt_k, evalCNF_eq_all_comps hnoempty hiff x]
        apply Bool.eq_iff_iff.2; simp only [List.all_eq_true]
        constructor
        · intro hall C hC; rcases List.mem_iff_getElem.1 hC with ⟨j, hj, rfl⟩
          have hj' : j < kidIdxs.length := by omega
          have hmem := hall kidIdxs[j] (List.getElem_mem hj')
          rw [decEvalAt_append _ _ x (hlt_k _ (List.getElem_mem hj')), (hsp_j j hj hj').2.1 x] at hmem
          exact hmem
        · intro hall c hc; rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩
          have hj' : j < comps.length := by omega
          rw [decEvalAt_append _ _ x (hlt_k _ (List.getElem_mem hj)), (hsp_j j hj' hj).2.1 x]
          exact hall comps[j] (List.getElem_mem hj')
      have hp_vars : decVarsAt (stMid.nodes ++ [.andNode kidIdxs]) stMid.nodes.length ⊆ varsCNF F' := by
        intro v hv; rw [decVarsAt_andNode hp_at hlt_k, mem_unionFinsets] at hv
        rcases hv with ⟨c, hc, hvc⟩; rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩
        rw [decVarsAt_append _ _ (hlt_k _ (List.getElem_mem hj))] at hvc
        have hj' : j < comps.length := by omega
        have hsub := (hsp_j j hj' hj).2.2 hvc
        have hCj := (hiff _).1 (List.getElem_mem hj')
        rw [varsCNF_cnfCompSubformula hCj] at hsub; exact (mem_connectedComps_spec hCj).2.1 hsub
      rcases finalizeNode_sound hsMid hproc hnoempty hwf_p hp_eval hp_vars with ⟨⟨ex2, hex2⟩, hres⟩
      exact ⟨⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩, hres⟩)
    (by -- branch_dec
      intro F F' S S_eff τ st stHi stLo x hiIdx loIdx hproc hnoempty _ _ _ hcut hx _ _ ihHi ihLo hs
      rcases ihHi hs with ⟨⟨exHi, hexHi⟩, hhi_lt, hsHi, hhi_ev, hhi_v⟩
      rcases ihLo hsHi with ⟨⟨exLo, hexLo⟩, hlo_lt, hsLo, hlo_ev, hlo_v⟩
      have hx_in : x ∈ varsCNF F' := by
        rcases hcut with ⟨_, rfl⟩ | ⟨_, hvc⟩
        · exact (Finset.mem_inter.1 hx).2
        · cases hpol : cfg.policy with
          | dynamic _ _ _ _ => rw [hpol] at hvc; exact hvc.2.1.1 hx
          | static _ _ _ =>
            rw [hpol] at hvc; rcases hvc.2.2 with ⟨_, _, _, rfl⟩; exact (Finset.mem_inter.1 hx).2
      have hhi_lo : hiIdx < stLo.nodes.length := by rw [hexLo, List.length_append]; omega
      have hhi_v' : decVarsAt stLo.nodes hiIdx ⊆ varsCNF F' \ {x} := by
        rw [hexLo, decVarsAt_append _ _ hhi_lt]
        exact Finset.Subset.trans hhi_v
          (by simpa [PartialAssign.dom_single] using
            varsCNF_conditionCNF_subset F' (PartialAssign.single x true))
      have hlo_v' : decVarsAt stLo.nodes loIdx ⊆ varsCNF F' \ {x} :=
        Finset.Subset.trans hlo_v
          (by simpa [PartialAssign.dom_single] using
            varsCNF_conditionCNF_subset F' (PartialAssign.single x false))
      have hwf_p : DecTableWF (stLo.nodes ++ [.dec x loIdx hiIdx]) :=
        decTableWF_push_node hsLo.2.2.2.1 (.dec x loIdx hiIdx)
          (fun c hc => by simp [DecDNNFNode.children] at hc; rcases hc with rfl | rfl <;> assumption)
          (fun w lo hi heq => by
            cases heq
            exact ⟨fun h => (Finset.mem_sdiff.1 (hlo_v' h)).2 (Finset.mem_singleton_self x),
              fun h => (Finset.mem_sdiff.1 (hhi_v' h)).2 (Finset.mem_singleton_self x)⟩)
          (by simp)
      have hp_at : (stLo.nodes ++ [.dec x loIdx hiIdx])[stLo.nodes.length]? = some (.dec x loIdx hiIdx) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have hp_eval : ∀ y, decEvalAt (stLo.nodes ++ [.dec x loIdx hiIdx]) y stLo.nodes.length = evalCNF F' y := by
        intro y
        have hhi_ev_lo : decEvalAt stLo.nodes y hiIdx =
            evalCNF (conditionCNF F' (PartialAssign.single x true)) y := by
          rw [hexLo, decEvalAt_append stHi.nodes exLo y hhi_lt]; exact hhi_ev y
        rw [decEvalAt_dec y hp_at hlo_lt hhi_lo,
          decEvalAt_append stLo.nodes _ y hhi_lo, decEvalAt_append stLo.nodes _ y hlo_lt,
          hhi_ev_lo, hlo_ev y, evalCNF_conditionCNF, evalCNF_conditionCNF,
          PartialAssign.apply_single, PartialAssign.apply_single]
        cases hy : y x
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Function.update_eq_self_iff.2 hy.symm]
        · simp only [↓reduceIte]; rw [Function.update_eq_self_iff.2 hy.symm]
      have hp_vars : decVarsAt (stLo.nodes ++ [.dec x loIdx hiIdx]) stLo.nodes.length ⊆ varsCNF F' := by
        intro v hv
        rw [decVarsAt_dec hp_at hlo_lt hhi_lo,
          decVarsAt_append _ _ hlo_lt, decVarsAt_append _ _ hhi_lo,
          Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hvl | hvh
        · exact hx_in
        · exact (Finset.mem_sdiff.1 (hlo_v' hvl)).1
        · exact (Finset.mem_sdiff.1 (hhi_v' hvh)).1
      rcases finalizeNode_sound hsLo hproc hnoempty hwf_p hp_eval hp_vars with ⟨⟨ex2, hex2⟩, hres⟩
      exact ⟨⟨exHi ++ exLo ++ ex2, by simp only [hex2, hexLo, hexHi, List.append_assoc]⟩, hres⟩)
    (by intro st hs; exact ⟨⟨[], by simp⟩, rfl, hs, fun _ hk => by simp at hk⟩)
    (by
      intro H Hs st st1 st2 idx idxs _ _ ihH ihHs hs
      rcases ihH hs with ⟨⟨ex1, hex1⟩, hlt1, hs1, hev1, hv1⟩
      rcases ihHs hs1 with ⟨⟨ex2, hex2⟩, hlen2, hs2, hsp2⟩
      refine ⟨⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩, by simp [hlen2], hs2,
        fun k hk j hj => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        simp only [List.getElem_cons_zero]
        exact ⟨by rw [hex2, List.length_append]; omega,
          fun x => by rw [hex2, decEvalAt_append _ _ x hlt1]; exact hev1 x,
          by rw [hex2, decVarsAt_append _ _ hlt1]; exact hv1⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hj
        exact hsp2 k' (by simp at hk; omega) j hj)
    F S st out stOut hrun) hs

/-- Soundness of `CompileRunList`. -/
theorem compileRunList_sound {n : Nat} {cfg : CompileConfig n} {Hs : List (CNF n)}
    {st stOut : CompilerState n} {idxs : List Nat}
    (hrun : CompileRunList cfg Hs st idxs stOut) (hs : StateSound st) :
    (∃ extra, stOut.nodes = st.nodes ++ extra) ∧
    idxs.length = Hs.length ∧
    StateSound stOut ∧
    ∀ (k : Nat) (hk : k < Hs.length) (idx : Nat), idxs[k]? = some idx →
      idx < stOut.nodes.length ∧
      (∀ x, decEvalAt stOut.nodes x idx = evalCNF Hs[k] x) ∧
      decVarsAt stOut.nodes idx ⊆ varsCNF Hs[k] := by
  induction Hs generalizing st idxs stOut with
  | nil =>
    cases hrun
    exact ⟨⟨[], by simp⟩, rfl, hs, fun _ hk => by simp at hk⟩
  | cons H rest ih =>
    cases hrun with
    | cons hh hrest =>
      rcases compileRun_sound hh hs with ⟨⟨e1, he1⟩, hlt1, hs1, hev1, hv1⟩
      rcases ih hrest hs1 with ⟨⟨e2, he2⟩, hlen2, hs2, hsp2⟩
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, by simp [hlen2], hs2,
        fun k hk j hj => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        simp only [List.getElem_cons_zero]
        exact ⟨by rw [he2, List.length_append]; omega,
          fun x => by rw [he2, decEvalAt_append _ _ x hlt1]; exact hev1 x,
          by rw [he2, decVarsAt_append _ _ hlt1]; exact hv1⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hj
        exact hsp2 k' (by simp at hk; omega) j hj

/-- Unified `TD`-organization theorem for static top-down compilation (`Compile_s`, `Compile_s[smc]`,
and `Compile_s[smc, bb]`, covering **`Lemmas 3, 5, 6`** and **`[Colnet24-E4]`**). -/
theorem compileRun_static_organized {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) (cm : CacheMode) (pm : ProcessMode)
    {F : CNF n} {S : Finset (Fin n)} {st stOut : CompilerState n} {out : Nat}
    (hrun : CompileRun ⟨.static V G TD, cm, pm⟩ F S st out stOut)
    (hsubV : varsCNF F ⊆ V)
    (hS : ∀ y ∈ S ∩ varsCNF F, ∀ w ∈ varsCNF F,
      TD.tree.IsDescendantOf (TD.topNode w) (TD.topNode y))
    (hinv : StaticStateInv TD st) :
    StaticStateInv TD stOut ∧ OrganizedAt TD stOut.nodes out := by
  let cfg : CompileConfig n := ⟨.static V G TD, cm, pm⟩
  have hmain := @CompileRun.rec n cfg
    (fun F S st out stOut _ =>
      varsCNF F ⊆ V →
      (∀ y ∈ S ∩ varsCNF F, ∀ w ∈ varsCNF F,
        TD.tree.IsDescendantOf (TD.topNode w) (TD.topNode y)) →
      StaticStateInv TD st → StaticStateInv TD stOut ∧ OrganizedAt TD stOut.nodes out)
    (fun Hs st idxs stOut _ =>
      (∀ H ∈ Hs, varsCNF H ⊆ V) → StaticStateInv TD st →
      StaticStateInv TD stOut ∧ ∀ c ∈ idxs, OrganizedAt TD stOut.nodes c)
    (by intro _ _ _ _ _ _ _ _ _ hinv; exact ⟨hinv, organizedAt_sink TD hinv.1.2.1⟩)
    (by
      intro F S τ st hproc _ _ hinv
      have hp := validProcess_props hproc
      have hw := wrapBackbone_spec hinv.1 (by have := hinv.1.1; omega : 1 < st.nodes.length) hp.1
        (by rw [decVarsAt_sink _ hinv.1.2.2.1]; exact Finset.disjoint_empty_right _)
      have horg := hw.2.2.2.2.2.2 G V TD (organizedAt_sink TD hinv.1.2.2.1) hinv.2
      exact ⟨⟨hw.2.2.2.1, horg.2⟩, horg.1⟩)
    (by
      intro F F' S τ st idx hproc _ _ hhit _ _ hinv
      have hp := validProcess_props hproc
      have hi : idx < st.nodes.length ∧ decVarsAt st.nodes idx ⊆ varsCNF F' ∧
          OrganizedAt TD st.nodes idx := by
        cases hcm : cfg.cacheMode with
        | none => rw [hcm] at hhit; exact False.elim hhit
        | syntactic =>
          rw [hcm] at hhit
          exact ⟨(hinv.1.2.2.2.2 F' idx hhit).1, (hinv.1.2.2.2.2 F' idx hhit).2.2, hinv.2 F' idx hhit⟩
        | semantic =>
          rw [hcm] at hhit; rcases hhit with ⟨F'', hm, _, hsub⟩
          exact ⟨(hinv.1.2.2.2.2 F'' idx hm).1,
            Finset.Subset.trans (hinv.1.2.2.2.2 F'' idx hm).2.2 hsub, hinv.2 F'' idx hm⟩
      have hdisj : Disjoint (varsTerm τ) (decVarsAt st.nodes idx) :=
        Finset.disjoint_left.2 fun v hvτ hvidx => (Finset.mem_sdiff.1 (hp.2.2.1 (hi.2.1 hvidx))).2 hvτ
      have hw := wrapBackbone_spec hinv.1 hi.1 hp.1 hdisj
      have horg := hw.2.2.2.2.2.2 G V TD hi.2.2 hinv.2
      exact ⟨⟨hw.2.2.2.1, horg.2⟩, horg.1⟩)
    (by -- split_comps
      intro F F' S τ st stMid comps kidIdxs hproc hnoempty hne hmiss hnodup hiff hmulti hsub ih
        hsubV _ hinv
      have hp := validProcess_props hproc
      have hsFull := compileRun_sound (.split_comps (S := S) hproc hnoempty hne hmiss hnodup hiff hmulti hsub) hinv.1
      have hsub_comps : ∀ H ∈ comps.map (cnfCompSubformula F'), varsCNF H ⊆ V := by
        intro H hH; rw [List.mem_map] at hH; rcases hH with ⟨C, hC, rfl⟩
        have hCm := (hiff C).1 hC; rw [varsCNF_cnfCompSubformula hCm]
        exact Finset.Subset.trans (mem_connectedComps_spec hCm).2.1
          (Finset.Subset.trans hp.2.2.1 (Finset.Subset.trans Finset.sdiff_subset hsubV))
      rcases ih hsub_comps hinv with ⟨hinvMid, hkids_org⟩
      rcases compileRunList_sound hsub hinv.1 with ⟨_, hlenL, _, hspL⟩
      have hlt_k : ∀ c ∈ kidIdxs, c < stMid.nodes.length := fun c hc => by
        rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩
        exact (hspL j (by omega) kidIdxs[j] (List.getElem?_eq_getElem hj)).1
      have hp_at : (stMid.nodes ++ [.andNode kidIdxs])[stMid.nodes.length]? = some (.andNode kidIdxs) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have hp_org : OrganizedAt TD (stMid.nodes ++ [.andNode kidIdxs]) stMid.nodes.length :=
        organizedAt_andNode TD hp_at fun c hc => organizedAt_append TD hinvMid.1.2.2.2.1 (hlt_k c hc) (hkids_org c hc)
      exact finalizeNode_organized TD hinvMid hproc hsFull.2.2.1 hp_org)
    (by -- branch_dec
      intro F F' S S_eff τ st stHi stLo x hiIdx loIdx hproc hnoempty hne hmiss hconn hcut hx
        hhi hlo ihHi ihLo hsubV hS hinv
      have hp := validProcess_props hproc
      have hsubV' : varsCNF F' ⊆ V :=
        Finset.Subset.trans hp.2.2.1 (Finset.Subset.trans Finset.sdiff_subset hsubV)
      have hS_eff_dom : ∀ y ∈ S_eff, ∀ w ∈ varsCNF F',
          TD.tree.IsDescendantOf (TD.topNode w) (TD.topNode y) := by
        rcases hcut with ⟨_, rfl⟩ | ⟨_, hvc⟩
        · intro y hy w hw
          rcases Finset.mem_inter.1 hy with ⟨hys, hyF'⟩
          exact hS y (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hys).1, (Finset.mem_sdiff.1 (hp.2.2.1 hyF')).1⟩)
            w (Finset.mem_sdiff.1 (hp.2.2.1 hw)).1
        · rcases hvc.2.2 with ⟨tR, _, htop, rfl⟩
          intro y hy w hw; rcases Finset.mem_inter.1 hy with ⟨hy_bag, hy_F'⟩
          rw [topNode_eq_highestBag_of_mem TD hsubV' htop hy_bag hy_F']
          exact topNode_le_highestBag_of_mem TD hsubV' htop hw
      have hdom_child : ∀ (b : Bool),
          let Fc := conditionCNF F' (PartialAssign.single x b)
          varsCNF Fc ⊆ V ∧ ∀ y ∈ S_eff.erase x ∩ varsCNF Fc, ∀ w ∈ varsCNF Fc,
            TD.tree.IsDescendantOf (TD.topNode w) (TD.topNode y) := fun b => by
        have hsub_c : varsCNF (conditionCNF F' (PartialAssign.single x b)) ⊆ varsCNF F' :=
          Finset.Subset.trans (varsCNF_conditionCNF_subset F' _) Finset.sdiff_subset
        exact ⟨Finset.Subset.trans hsub_c hsubV',
          fun y hy w hw => hS_eff_dom y (Finset.mem_erase.1 (Finset.mem_inter.1 hy).1).2 w (hsub_c hw)⟩
      rcases ihHi (hdom_child true).1 (hdom_child true).2 hinv with ⟨hinvHi, horgHi⟩
      rcases ihLo (hdom_child false).1 (hdom_child false).2 hinvHi with ⟨hinvLo, horgLo⟩
      have hsHi := compileRun_sound hhi hinv.1
      have hsLo := compileRun_sound hlo hsHi.2.2.1
      have hsFull := compileRun_sound (.branch_dec hproc hnoempty hne hmiss hconn hcut hx hhi hlo) hinv.1
      rcases hsLo.1 with ⟨exLo, hexLo⟩
      have hhi_lo : hiIdx < stLo.nodes.length := by rw [hexLo, List.length_append]; have := hsHi.2.1; omega
      have horgHi_lo : OrganizedAt TD stLo.nodes hiIdx := by
        rw [hexLo]; exact organizedAt_append TD hinvHi.1.2.2.2.1 hsHi.2.1 horgHi
      have hp_at : (stLo.nodes ++ [.dec x loIdx hiIdx])[stLo.nodes.length]? = some (.dec x loIdx hiIdx) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have hlo_v : decVarsAt stLo.nodes loIdx ⊆ varsCNF F' \ {x} :=
        Finset.Subset.trans hsLo.2.2.2.2
          (by simpa [PartialAssign.dom_single] using
            varsCNF_conditionCNF_subset F' (PartialAssign.single x false))
      have hhi_v : decVarsAt stLo.nodes hiIdx ⊆ varsCNF F' \ {x} := by
        rw [hexLo, decVarsAt_append _ _ hsHi.2.1]
        exact Finset.Subset.trans hsHi.2.2.2.2
          (by simpa [PartialAssign.dom_single] using
            varsCNF_conditionCNF_subset F' (PartialAssign.single x true))
      rcases wrapBackbone_nodes_append (stLo.pushNode (.dec x loIdx hiIdx)).2 τ stLo.nodes.length with ⟨exW0, hexW0⟩
      have hwf_p : DecTableWF (stLo.nodes ++ [.dec x loIdx hiIdx]) := by
        have hall : DecTableWF (wrapBackbone (stLo.pushNode (.dec x loIdx hiIdx)).2 τ stLo.nodes.length).2.nodes :=
          hsFull.2.2.1.2.2.2.1
        rw [hexW0] at hall; exact decTableWF_of_append hall
      have hp_org : OrganizedAt TD (stLo.nodes ++ [.dec x loIdx hiIdx]) stLo.nodes.length := by
        refine organizedAt_dec TD hwf_p hp_at
          (organizedAt_append TD hinvLo.1.2.2.2.1 hsLo.2.1 horgLo)
          (organizedAt_append TD hinvLo.1.2.2.2.1 hhi_lo horgHi_lo) ?_
        intro y hy
        rw [decVarsAt_append _ _ hsLo.2.1, decVarsAt_append _ _ hhi_lo, Finset.mem_union] at hy
        rcases hy with hyl | hyh
        · exact hS_eff_dom x hx y (Finset.mem_sdiff.1 (hlo_v hyl)).1
        · exact hS_eff_dom x hx y (Finset.mem_sdiff.1 (hhi_v hyh)).1
      exact finalizeNode_organized TD hinvLo hproc hsFull.2.2.1 hp_org)
    (by intro _ _ hinv; exact ⟨hinv, by simp⟩)
    (by
      intro H Hs st st1 st2 idx idxs hH hHs ihH ihHs hsubHs hinv
      rcases ihH (hsubHs H (List.mem_cons_self ..)) (by intro y hy; simp at hy) hinv with ⟨hinv1, horg1⟩
      rcases ihHs (fun G' hG' => hsubHs G' (List.mem_cons_of_mem _ hG')) hinv1 with ⟨hinv2, horg2⟩
      have hs1 := compileRun_sound hH hinv.1
      rcases (compileRunList_sound hHs hinv1.1).1 with ⟨e2, he2⟩
      refine ⟨hinv2, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc'
      · rw [he2]; exact organizedAt_append TD hinv1.1.2.2.2.1 hs1.2.1 horg1
      · exact horg2 c hc')
    F S st out stOut hrun
  exact hmain hsubV hS hinv

/-- Shared helper for `Lemmas 3, 5, 6`. -/
private theorem compileS_organized_aux {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) (cm : CacheMode) (pm : ProcessMode)
    {F : CNF n} {C : DecisionDNNF n} (hsubV : varsCNF F ⊆ V)
    (hout : CompileOutput ⟨.static V G TD, cm, pm⟩ F C) :
    DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C := by
  rcases hout with ⟨stOut, hrun, hnodes⟩
  have hs := compileRun_sound hrun (stateSound_init n)
  have horg := compileRun_static_organized TD cm pm hrun hsubV
    (by intro y hy; simp at hy) ⟨stateSound_init n, by simp [CompilerState.init]⟩
  exact ⟨⟨by rw [hnodes]; exact hs.2.1, by rw [hnodes]; exact hs.2.2.1.2.2.2.1⟩,
    fun x => by unfold evalDecDNNF; rw [hnodes]; exact hs.2.2.2.1 x,
    by unfold IsOrganizedBy; rw [hnodes]; exact horg.2⟩

/-- **`Lemma 3` (Colnet 2024):** Bare `Compile_s(F, TD)` returns a well-formed `DecisionDNNF`
circuit representing `F` and organized by `TD`. -/
theorem lemma3_compileS_organized {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) {F : CNF n} {C : DecisionDNNF n}
    (hsubV : varsCNF F ⊆ V) (hout : CompileOutput (cfgStaticBare TD) F C) :
    DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C :=
  compileS_organized_aux TD .syntactic .none hsubV hout

/-- **`Lemma 5` (Colnet 2024):** `Compile_s[smc](F, TD)` returns a well-formed `DecisionDNNF`
circuit representing `F` and organized by `TD`. -/
theorem lemma5_compileS_smc_organized {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) {F : CNF n} {C : DecisionDNNF n}
    (hsubV : varsCNF F ⊆ V) (hout : CompileOutput (cfgStaticSMC TD) F C) :
    DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C :=
  compileS_organized_aux TD .semantic .none hsubV hout

/-- **`Lemma 6` (Colnet 2024, with `[Colnet24-E4]`):** `Compile_s[smc, bb](F, TD)` returns a
well-formed `DecisionDNNF` circuit representing `F` and organized by `TD`. -/
theorem lemma6_compileS_smc_bb_organized {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) {F : CNF n} {C : DecisionDNNF n}
    (hsubV : varsCNF F ⊆ V) (hout : CompileOutput (cfgStaticSMCBB TD) F C) :
    DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C :=
  compileS_organized_aux TD .semantic .backbone hsubV hout

end PNP.Colnet24TopDownDecisionDNNFCore
