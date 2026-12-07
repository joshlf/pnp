/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-!
# Earley (1970) Chart Items, Fixed-Point Closure, and Soundness Invariant

This module formalizes the core data structures, inference rules, executable chart builder,
Aycock–Horspool nullable closure, and two-sided soundness invariant for Jay Earley,
*"An efficient context-free parsing algorithm"*, *Communications of the ACM* 13(2):94–102
(February 1970, `doi:10.1145/362007.362035`):

1. **Arbitrary Context-Free Grammars (`EarleyCFG`):** Supports arbitrary finite production lists
   including `ε`-productions, unit rules, left recursion, mutual recursion, and ambiguous grammars
   with zero Chomsky Normal Form preprocessing.
2. **Derivations & Concrete Parse Trees (`Step`, `Derives`, `ParseTree`, `ValidTree`):** Standard
   one-step rewriting, reflexive-transitive closure `Derives`, concrete derivation trees with
   exact yield and internal-node size, and the equivalence `derives_iff_validForest`.
3. **Dotted Earley Items & Executable Chart Closure (`EarleyItem`, `earleyCol`, `earleyChart`,
   `earleyAccepts`):** Dotted items `(A → α • β, origin i)` at column `j`, computable fixed-point
   closure under **Predictor**, **Scanner**, and **Completer** (including same-column `i = j`
   completions so `ε`-rules and arbitrary nullable chains never cause silent misses), plus
   computable nullable nonterminal fixed-point detection (`isNullable_iff_derives_nil`) and the
   Aycock–Horspool (2002) nullable-advance closure theorem (`earleyCol_nullable_advance`).
4. **Two-Sided Item Soundness Invariant (`ItemSound`, `earleyCol_sound`, `earleyAccepts_sound`):**
   Every item `(A → α • β, i) ∈ Chart[j]` satisfies BOTH bottom-up derivation soundness
   `α ⇒* w[i..j)` AND top-down reachability `S ⇒* w[0..i) A γ`.
-/

namespace PNP.Earley70ChartItemsCore

/-! ## Section 1: List Slices and Basic Algebra -/

/-- Sublist `w[i..j)` extracted as `(w.drop i).take (j - i)`. -/
def slice {T : Type} (w : List T) (i j : Nat) : List T :=
  (w.drop i).take (j - i)

/-- Length of `slice w i j` when `i ≤ j ≤ w.length`. -/
theorem slice_length {T : Type} (w : List T) {i j : Nat} (hij : i ≤ j) (hjw : j ≤ w.length) :
    (slice w i j).length = j - i := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- An empty range `slice w i i` is `[]`. -/
@[simp] theorem slice_self {T : Type} (w : List T) (i : Nat) : slice w i i = [] := by
  simp [slice]

/-- The full slice `slice w 0 w.length` equals `w`. -/
@[simp] theorem slice_full {T : Type} (w : List T) : slice w 0 w.length = w := by
  simp [slice]

/-- Concatenating adjacent slices `w[i..m) ++ w[m..j)` equals `w[i..j)` when `i ≤ m ≤ j`. -/
theorem slice_append {T : Type} (w : List T) {i m j : Nat} (him : i ≤ m) (hmj : m ≤ j) :
    slice w i m ++ slice w m j = slice w i j := by
  unfold slice
  have hdrop : w.drop m = (w.drop i).drop (m - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdrop]
  have h1 : j - i = (m - i) + (j - m) := by omega
  rw [h1, List.take_add]

/-- Prefix `w.take i` followed by `slice w i j` equals `w.take j` when `i ≤ j`. -/
theorem take_append_slice {T : Type} (w : List T) {i j : Nat} (hij : i ≤ j) :
    w.take i ++ slice w i j = w.take j := by
  have h := slice_append w (Nat.zero_le i) hij
  simpa [slice] using h

/-- Extending a slice by one valid character at index `j` appends that character. -/
theorem slice_succ {T : Type} (w : List T) {i j : Nat} {a : T}
    (hij : i ≤ j) (hj : w[j]? = some a) :
    slice w i (j + 1) = slice w i j ++ [a] := by
  have hlt : j < w.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj
    cases hj
  have h1 : slice w j (j + 1) = [a] := by
    unfold slice
    have hsub : j + 1 - j = 1 := by omega
    rw [hsub]
    have hdrop : w.drop j = a :: w.drop (j + 1) := by
      have hget : w[j] = a := by
        rw [List.getElem?_eq_getElem hlt] at hj
        exact Option.some.inj hj
      rw [← hget]
      exact List.drop_eq_getElem_cons hlt
    rw [hdrop]
    rfl
  rw [← slice_append w hij (Nat.le_succ j), h1]

/-- A slice `slice w i j` with `i ≤ j ≤ w.length` is empty iff `i = j`. -/
theorem slice_eq_nil_iff {T : Type} (w : List T) {i j : Nat} (hij : i ≤ j) (hjw : j ≤ w.length) :
    slice w i j = [] ↔ i = j := by
  constructor
  · intro h
    have hlen := slice_length w hij hjw
    rw [h, List.length_nil] at hlen
    omega
  · rintro rfl
    exact slice_self w i

/-- If `slice w i j = [a]` with `i ≤ j ≤ w.length`, then `j = i + 1` and `w[i]? = some a`. -/
theorem slice_eq_singleton_elim {T : Type} (w : List T) {i j : Nat} {a : T}
    (hij : i ≤ j) (hjw : j ≤ w.length) (h : slice w i j = [a]) :
    j = i + 1 ∧ w[i]? = some a := by
  have hlen := slice_length w hij hjw
  rw [h, List.length_singleton] at hlen
  have hj : j = i + 1 := by omega
  have hilt : i < w.length := by omega
  have hget : slice w i (i + 1) = [w[i]] := by
    have := slice_succ w (Nat.le_refl i) (List.getElem?_eq_getElem hilt)
    simpa using this
  rw [hj] at h
  rw [hget] at h
  have ha : w[i] = a := List.cons.inj h |>.1
  exact ⟨hj, by rw [List.getElem?_eq_getElem hilt, ha]⟩

/-- Splitting a slice `slice w i j = u ++ v` yields an exact midpoint `m = i + u.length`. -/
theorem slice_split_append {T : Type} (w : List T) {i j : Nat} {u v : List T}
    (hij : i ≤ j) (hjw : j ≤ w.length) (h : slice w i j = u ++ v) :
    i ≤ i + u.length ∧ i + u.length ≤ j ∧
    slice w i (i + u.length) = u ∧ slice w (i + u.length) j = v := by
  have hlen : j - i = u.length + v.length := by
    have h1 := slice_length w hij hjw
    rw [h, List.length_append] at h1
    exact h1.symm
  have hm1 : i ≤ i + u.length := Nat.le_add_right i u.length
  have hm2 : i + u.length ≤ j := by omega
  have happ := slice_append w hm1 hm2
  rw [h] at happ
  have hlen1 : (slice w i (i + u.length)).length = u.length := by
    rw [slice_length w hm1 (Nat.le_trans hm2 hjw)]
    omega
  have hu : slice w i (i + u.length) = u := by
    have := congrArg (List.take u.length) happ
    rw [List.take_left' hlen1, List.take_left] at this
    exact this
  have hv : slice w (i + u.length) j = v := by
    rw [hu] at happ
    exact List.append_cancel_left happ
  exact ⟨hm1, hm2, hu, hv⟩

/-! ## Section 2: Arbitrary Context-Free Grammars, Derivations, and Parse Trees -/

/-- Grammar symbol: either a nonterminal `nt A` or a terminal `term a`. -/
inductive Symbol (N T : Type) where
  | nt (A : N) : Symbol N T
  | term (a : T) : Symbol N T
  deriving DecidableEq, Repr

/-- A single context-free production rule `lhs → rhs`. -/
structure ProdRule (N T : Type) where
  -- Left-hand side nonterminal.
  lhs : N
  -- Right-hand side sequence of symbols (possibly empty for `ε`-productions).
  rhs : List (Symbol N T)
  deriving DecidableEq, Repr

/-- An arbitrary finite context-free grammar with no normal-form restriction. -/
structure EarleyCFG (N T : Type) where
  -- Distinguished start nonterminal.
  start : N
  -- Finite list of productions (allowing `ε`-rules, unit rules, left recursion, ambiguity).
  rules : List (ProdRule N T)
  deriving DecidableEq, Repr

namespace EarleyCFG

variable {N T : Type}

/-- Single context-free rewriting step `u A v ⇒ u α v` using a rule `A → α ∈ G.rules`. -/
inductive Step (G : EarleyCFG N T) : List (Symbol N T) → List (Symbol N T) → Prop where
  | mk {u v : List (Symbol N T)} {r : ProdRule N T} (hr : r ∈ G.rules) :
      Step G (u ++ [Symbol.nt r.lhs] ++ v) (u ++ r.rhs ++ v)

/-- Multi-step context-free derivation `⇒*`, the reflexive-transitive closure of `G.Step`. -/
def Derives (G : EarleyCFG N T) : List (Symbol N T) → List (Symbol N T) → Prop :=
  Relation.ReflTransGen G.Step

/-- Reflexivity of `G.Derives`. -/
theorem Derives.refl (G : EarleyCFG N T) (s : List (Symbol N T)) : G.Derives s s :=
  Relation.ReflTransGen.refl

/-- Transitivity of `G.Derives`. -/
theorem Derives.trans {G : EarleyCFG N T} {s₁ s₂ s₃ : List (Symbol N T)}
    (h₁ : G.Derives s₁ s₂) (h₂ : G.Derives s₂ s₃) : G.Derives s₁ s₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A single rewriting step is a derivation. -/
theorem Derives.single {G : EarleyCFG N T} {s₁ s₂ : List (Symbol N T)}
    (h : G.Step s₁ s₂) : G.Derives s₁ s₂ :=
  Relation.ReflTransGen.single h

/-- Applying a rule `r ∈ G.rules` yields `G.Derives [Symbol.nt r.lhs] r.rhs`. -/
theorem Derives.of_rule {G : EarleyCFG N T} {r : ProdRule N T} (hr : r ∈ G.rules) :
    G.Derives [Symbol.nt r.lhs] r.rhs := by
  have h := Step.mk (u := []) (v := []) hr
  simpa using Derives.single h

/-- Prepending a fixed prefix `p` preserves `G.Step`. -/
theorem Step.append_left {G : EarleyCFG N T} {s₁ s₂ : List (Symbol N T)}
    (p : List (Symbol N T)) (h : G.Step s₁ s₂) : G.Step (p ++ s₁) (p ++ s₂) := by
  cases h with
  | @mk u v r hr =>
      simpa [List.append_assoc] using Step.mk (u := p ++ u) (v := v) hr

/-- Appending a fixed suffix `q` preserves `G.Step`. -/
theorem Step.append_right {G : EarleyCFG N T} {s₁ s₂ : List (Symbol N T)}
    (q : List (Symbol N T)) (h : G.Step s₁ s₂) : G.Step (s₁ ++ q) (s₂ ++ q) := by
  cases h with
  | @mk u v r hr =>
      simpa [List.append_assoc] using Step.mk (u := u) (v := v ++ q) hr

/-- Prepending a fixed prefix `p` preserves `G.Derives`. -/
theorem Derives.append_left {G : EarleyCFG N T} {s₁ s₂ : List (Symbol N T)}
    (p : List (Symbol N T)) (h : G.Derives s₁ s₂) : G.Derives (p ++ s₁) (p ++ s₂) := by
  induction h with
  | refl => exact Derives.refl G _
  | tail _ hstep ih => exact ih.trans (Derives.single (hstep.append_left p))

/-- Appending a fixed suffix `q` preserves `G.Derives`. -/
theorem Derives.append_right {G : EarleyCFG N T} {s₁ s₂ : List (Symbol N T)}
    (q : List (Symbol N T)) (h : G.Derives s₁ s₂) : G.Derives (s₁ ++ q) (s₂ ++ q) := by
  induction h with
  | refl => exact Derives.refl G _
  | tail _ hstep ih => exact ih.trans (Derives.single (hstep.append_right q))

/-- Concatenation congruence for `G.Derives`. -/
theorem Derives.append {G : EarleyCFG N T} {s₁ s₂ t₁ t₂ : List (Symbol N T)}
    (h₁ : G.Derives s₁ s₂) (h₂ : G.Derives t₁ t₂) : G.Derives (s₁ ++ t₁) (s₂ ++ t₂) :=
  (h₁.append_right t₁).trans (h₂.append_left s₂)

/-- A pure terminal string `u.map Symbol.term` cannot take a `Step`. -/
theorem not_step_map_term {G : EarleyCFG N T} {u : List T} {s : List (Symbol N T)}
    (h : G.Step (u.map Symbol.term) s) : False := by
  generalize heq : u.map Symbol.term = lhs at h
  cases h with
  | @mk p q r _ =>
      have hmem : Symbol.nt r.lhs ∈ p ++ [Symbol.nt r.lhs] ++ q := by simp
      rw [← heq, List.mem_map] at hmem
      obtain ⟨_, _, hc⟩ := hmem
      cases hc

/-- A pure terminal string derives only itself. -/
theorem derives_map_term_eq {G : EarleyCFG N T} {u : List T} {s : List (Symbol N T)}
    (h : G.Derives (u.map Symbol.term) s) : s = u.map Symbol.term := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq.symm
  | inr hstep =>
      obtain ⟨_, hst, _⟩ := hstep
      exact False.elim (not_step_map_term hst)

/-- Clean proof that `[]` cannot take a `Step`, hence `G.Derives [] s → s = []`. -/
theorem derives_nil_eq_nil {G : EarleyCFG N T} {s : List (Symbol N T)}
    (h : G.Derives [] s) : s = [] := by
  simpa using derives_map_term_eq (u := []) h

/-- The empty sentential form `[]` derives only itself. -/
theorem Derives.nil_left_iff {G : EarleyCFG N T} {s : List (Symbol N T)} :
    G.Derives [] s ↔ s = [] :=
  ⟨derives_nil_eq_nil, fun h => h ▸ Derives.refl G []⟩

end EarleyCFG

/-! ## Section 3: Concrete Parse Trees and Equivalence with `Derives` -/

/-- Concrete derivation (parse) tree for a context-free grammar. -/
inductive ParseTree (N T : Type) where
  | leaf (a : T) : ParseTree N T
  | node (rule : ProdRule N T) (children : List (ParseTree N T)) : ParseTree N T
  deriving Repr

mutual
/-- Terminal yield of a single parse tree, mutually defined with `forestYield`. -/
def ParseTree.yield {N T : Type} : ParseTree N T → List T
  | .leaf a => [a]
  | .node _ cs => forestYield cs

/-- Terminal yield of a forest (list of parse trees). -/
def forestYield {N T : Type} : List (ParseTree N T) → List T
  | [] => []
  | c :: cs => c.yield ++ forestYield cs
end

/-- Equation unfolding `ParseTree.yield` on `leaf`. -/
@[simp] theorem ParseTree.yield_leaf {N T : Type} (a : T) :
    (ParseTree.leaf a : ParseTree N T).yield = [a] := rfl

/-- Equation unfolding `ParseTree.yield` on `node` in terms of `forestYield`. -/
@[simp] theorem ParseTree.yield_node {N T : Type} (r : ProdRule N T) (cs : List (ParseTree N T)) :
    (ParseTree.node r cs).yield = forestYield cs := rfl

/-- `forestYield` of `[]` is `[]`. -/
@[simp] theorem forestYield_nil {N T : Type} : forestYield ([] : List (ParseTree N T)) = [] := rfl

/-- `forestYield` on `c :: cs`. -/
@[simp] theorem forestYield_cons {N T : Type} (c : ParseTree N T) (cs : List (ParseTree N T)) :
    forestYield (c :: cs) = c.yield ++ forestYield cs := rfl

/-- `forestYield` on `cs₁ ++ cs₂`. -/
@[simp] theorem forestYield_append {N T : Type} (cs₁ cs₂ : List (ParseTree N T)) :
    forestYield (cs₁ ++ cs₂) = forestYield cs₁ ++ forestYield cs₂ := by
  induction cs₁ with
  | nil => rfl
  | cons c cs ih => simp [forestYield_cons, ih, List.append_assoc]

mutual
/-- Number of internal production-rule nodes in a parse tree (leaves have size `0`). -/
def ParseTree.size {N T : Type} : ParseTree N T → Nat
  | .leaf _ => 0
  | .node _ cs => 1 + forestSize cs

/-- Total number of internal production-rule nodes in a forest. -/
def forestSize {N T : Type} : List (ParseTree N T) → Nat
  | [] => 0
  | c :: cs => c.size + forestSize cs
end

/-- Size of a leaf is `0`. -/
@[simp] theorem ParseTree.size_leaf {N T : Type} (a : T) :
    (ParseTree.leaf a : ParseTree N T).size = 0 := rfl

/-- Size of an internal node is `1 + forestSize cs`. -/
@[simp] theorem ParseTree.size_node {N T : Type} (r : ProdRule N T) (cs : List (ParseTree N T)) :
    (ParseTree.node r cs).size = 1 + forestSize cs := rfl

/-- `forestSize` of `[]` is `0`. -/
@[simp] theorem forestSize_nil {N T : Type} : forestSize ([] : List (ParseTree N T)) = 0 := rfl

/-- `forestSize` on `c :: cs`. -/
@[simp] theorem forestSize_cons {N T : Type} (c : ParseTree N T) (cs : List (ParseTree N T)) :
    forestSize (c :: cs) = c.size + forestSize cs := rfl

/-- `forestSize` distributes over `++`. -/
@[simp] theorem forestSize_append {N T : Type} (cs₁ cs₂ : List (ParseTree N T)) :
    forestSize (cs₁ ++ cs₂) = forestSize cs₁ + forestSize cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs ih => simp [forestSize_cons, ih, Nat.add_assoc]

/-- Structural validity of a parse tree against a grammar `G` and root symbol `sym`. -/
inductive ValidTree {N T : Type} (G : EarleyCFG N T) : ParseTree N T → Symbol N T → Prop where
  | leaf (a : T) : ValidTree G (.leaf a) (.term a)
  | node {r : ProdRule N T} {cs : List (ParseTree N T)} (hr : r ∈ G.rules)
      (hcs : List.Forall₂ (ValidTree G) cs r.rhs) :
      ValidTree G (.node r cs) (.nt r.lhs)

/-- Structural validity of a forest against a sentential form `syms`. -/
abbrev ValidForest {N T : Type} (G : EarleyCFG N T)
    (cs : List (ParseTree N T)) (syms : List (Symbol N T)) : Prop :=
  List.Forall₂ (ValidTree G) cs syms

/-- Every valid parse tree for `sym` yields a valid derivation `[sym] ⇒* yield(t)`. -/
theorem validTree_derives {N T : Type} {G : EarleyCFG N T} :
    ∀ {t : ParseTree N T} {sym : Symbol N T},
      ValidTree G t sym → G.Derives [sym] (t.yield.map Symbol.term)
  | .leaf a, .term _, .leaf _ => EarleyCFG.Derives.refl G [Symbol.term a]
  | .node r cs, .nt _, .node hr hcs => by
      rw [ParseTree.yield_node]
      have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (Symbol N T)},
          List.Forall₂ (ValidTree G) xs syms →
          (∀ x ∈ xs, ∀ s, ValidTree G x s → G.Derives [s] (x.yield.map Symbol.term)) →
          G.Derives syms ((forestYield xs).map Symbol.term) := by
        intro xs syms hfl ih
        induction hfl with
        | nil => exact EarleyCFG.Derives.refl G []
        | @cons x s xs' syms' hxs _ ih' =>
            have h1 := ih x (List.mem_cons_self ..) s hxs
            have h2 := ih' (fun y hy => ih y (List.mem_cons_of_mem x hy))
            simpa [forestYield_cons, List.map_append] using h1.append h2
      have hsub := hfor hcs (fun x _ s hxs => validTree_derives hxs)
      exact (EarleyCFG.Derives.of_rule hr).trans hsub

/-- Every valid forest for `syms` yields a derivation `syms ⇒* (forestYield cs).map term`. -/
theorem validForest_derives {N T : Type} {G : EarleyCFG N T}
    {cs : List (ParseTree N T)} {syms : List (Symbol N T)}
    (h : ValidForest G cs syms) : G.Derives syms ((forestYield cs).map Symbol.term) := by
  induction h with
  | nil => exact EarleyCFG.Derives.refl G []
  | @cons c s cs' syms' hc _ ih =>
      simpa [forestYield_cons, List.map_append] using (validTree_derives hc).append ih

private theorem forall₂_split_append {α β : Type} {R : α → β → Prop}
    {xs : List α} {p q : List β} (h : List.Forall₂ R xs (p ++ q)) :
    ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ List.Forall₂ R xs₁ p ∧ List.Forall₂ R xs₂ q := by
  induction p generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons b p' ih =>
      cases h with
      | cons hab hrest =>
          obtain ⟨xs₁, xs₂, rfl, h1, h2⟩ := ih hrest
          exact ⟨_ :: xs₁, xs₂, rfl, .cons hab h1, h2⟩

/-- Splitting a valid forest along `syms₁ ++ syms₂`. -/
theorem validForest_split_append {N T : Type} {G : EarleyCFG N T}
    {cs : List (ParseTree N T)} {s₁ s₂ : List (Symbol N T)}
    (h : ValidForest G cs (s₁ ++ s₂)) :
    ∃ cs₁ cs₂, cs = cs₁ ++ cs₂ ∧ ValidForest G cs₁ s₁ ∧ ValidForest G cs₂ s₂ :=
  forall₂_split_append h

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

/-- Every derivation `syms ⇒* u.map term` is witnessed by a concrete valid forest yielding `u`. -/
theorem derives_to_validForest {N T : Type} {G : EarleyCFG N T}
    {syms : List (Symbol N T)} {u : List T}
    (h : G.Derives syms (u.map Symbol.term)) :
    ∃ cs : List (ParseTree N T), ValidForest G cs syms ∧ forestYield cs = u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      refine ⟨u.map ParseTree.leaf, ?_, ?_⟩
      · induction u with
        | nil => exact .nil
        | cons a u' ih => exact .cons (.leaf a) ih
      · induction u with
        | nil => rfl
        | cons a u' ih => simp [forestYield_cons, ih]
  | @head s₁ s₂ hstep _ ih =>
      obtain ⟨cs₂, hval₂, hyield₂⟩ := ih
      cases hstep with
      | @mk p q r hr =>
          rw [List.append_assoc] at hval₂
          obtain ⟨cs_p, cs_rq, rfl, hp, hrq⟩ := validForest_split_append hval₂
          obtain ⟨cs_r, cs_q, rfl, hr', hq⟩ := validForest_split_append hrq
          refine ⟨cs_p ++ [ParseTree.node r cs_r] ++ cs_q, ?_, ?_⟩
          · rw [List.append_assoc, List.append_assoc]
            exact forall₂_append hp (List.Forall₂.cons (.node hr hr') hq)
          · rw [← hyield₂]
            simp [forestYield_append, ParseTree.yield_node, List.append_assoc]

/-- Exact equivalence between `G.Derives syms (u.map term)` and existence of a valid forest. -/
theorem derives_iff_validForest {N T : Type} {G : EarleyCFG N T}
    {syms : List (Symbol N T)} {u : List T} :
    G.Derives syms (u.map Symbol.term) ↔
      ∃ cs : List (ParseTree N T), ValidForest G cs syms ∧ forestYield cs = u :=
  ⟨derives_to_validForest, fun ⟨_, hval, hy⟩ => hy ▸ validForest_derives hval⟩

/-- Exact equivalence between `G.Derives [sym] (u.map term)` and existence of a valid parse tree. -/
theorem derives_single_iff_validTree {N T : Type} {G : EarleyCFG N T}
    {sym : Symbol N T} {u : List T} :
    G.Derives [sym] (u.map Symbol.term) ↔
      ∃ t : ParseTree N T, ValidTree G t sym ∧ t.yield = u := by
  rw [derives_iff_validForest]
  constructor
  · rintro ⟨cs, hval, hy⟩
    cases hval with
    | cons ht hnil =>
        cases hnil
        exact ⟨_, ht, by simpa [forestYield_cons] using hy⟩
  · rintro ⟨t, ht, hy⟩
    exact ⟨[t], .cons ht .nil, by simpa [forestYield_cons] using hy⟩

/-! ## Section 4: Earley Dotted Items and Column Universe -/

/-- An Earley dotted item `(rule.lhs → α • β, origin)` where `α = rule.rhs.take dot`
and `β = rule.rhs.drop dot`. -/
structure EarleyItem (N T : Type) where
  -- Grammar production rule `A → α β`.
  rule : ProdRule N T
  -- Dot position `0 ≤ dot ≤ rule.rhs.length`.
  dot : Nat
  -- Origin column index `i` where recognition of `rule.lhs` began.
  origin : Nat
  deriving DecidableEq, Repr

namespace EarleyItem

variable {N T : Type}

/-- Symbols to the left of the dot (`α`). -/
def beforeDot (it : EarleyItem N T) : List (Symbol N T) :=
  it.rule.rhs.take it.dot

/-- Symbols to the right of the dot (`β`). -/
def afterDot (it : EarleyItem N T) : List (Symbol N T) :=
  it.rule.rhs.drop it.dot

/-- The symbol immediately after the dot, if the dot is not at the end. -/
def nextSym (it : EarleyItem N T) : Option (Symbol N T) :=
  it.rule.rhs[it.dot]?

/-- Boolean test checking whether the dot has reached the end of `it.rule.rhs`. -/
def isComplete (it : EarleyItem N T) : Bool :=
  decide (it.dot = it.rule.rhs.length)

/-- Advances the dot by one position while keeping `rule` and `origin` fixed. -/
def advance (it : EarleyItem N T) : EarleyItem N T :=
  { it with dot := it.dot + 1 }

/-- If `it.nextSym = some sym`, then `it.dot < it.rule.rhs.length`. -/
theorem dot_lt_of_nextSym {it : EarleyItem N T} {sym : Symbol N T}
    (h : it.nextSym = some sym) : it.dot < it.rule.rhs.length := by
  unfold nextSym at h
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  cases h

/-- Advancing across `it.nextSym = some sym` appends `sym` to `beforeDot`. -/
theorem beforeDot_advance {it : EarleyItem N T} {sym : Symbol N T}
    (h : it.nextSym = some sym) :
    it.advance.beforeDot = it.beforeDot ++ [sym] := by
  have hlt := dot_lt_of_nextSym h
  unfold beforeDot advance nextSym at *
  have hget : it.rule.rhs[it.dot] = sym := by
    rw [List.getElem?_eq_getElem hlt] at h
    exact Option.some.inj h
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, hget]
  simp

/-- Reconstructing `it.rule.rhs` around `it.nextSym = some sym`. -/
theorem rhs_eq_beforeDot_nextSym_drop {it : EarleyItem N T} {sym : Symbol N T}
    (h : it.nextSym = some sym) :
    it.rule.rhs = it.beforeDot ++ [sym] ++ it.rule.rhs.drop (it.dot + 1) := by
  have htake : it.rule.rhs.take (it.dot + 1) = it.beforeDot ++ [sym] := by
    simpa [advance, beforeDot] using beforeDot_advance h
  conv_lhs => rw [← List.take_append_drop (it.dot + 1) it.rule.rhs, htake]

/-- A complete item has `beforeDot = rule.rhs`. -/
theorem beforeDot_of_isComplete {it : EarleyItem N T} (h : it.isComplete = true) :
    it.beforeDot = it.rule.rhs := by
  simp only [isComplete, decide_eq_true_eq] at h
  simp [beforeDot, h]

end EarleyItem

/-- All valid `(rule, dot)` templates of `G` with `rule ∈ G.rules` and `dot ≤ rule.rhs.length`. -/
def itemTemplates {N T : Type} (G : EarleyCFG N T) : List (ProdRule N T × Nat) :=
  G.rules.flatMap fun r => (List.range (r.rhs.length + 1)).map fun d => (r, d)

/-- Number of `(rule, dot)` item templates of `G`: `∑_{r ∈ G.rules} (|r.rhs| + 1)`. -/
def templateCount {N T : Type} (G : EarleyCFG N T) : Nat :=
  (itemTemplates G).length

/-- Explicit finite enumeration of every syntactically valid item at column `j`. -/
def columnUniverse {N T : Type} (G : EarleyCFG N T) (j : Nat) : List (EarleyItem N T) :=
  (itemTemplates G).flatMap fun p =>
    (List.range (j + 1)).map fun i => ⟨p.1, p.2, i⟩

/-- Exact length of `columnUniverse G j`: `templateCount G * (j + 1)`. -/
theorem columnUniverse_length {N T : Type} (G : EarleyCFG N T) (j : Nat) :
    (columnUniverse G j).length = templateCount G * (j + 1) := by
  unfold columnUniverse templateCount
  induction itemTemplates G with
  | nil => simp
  | cons p tl ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range,
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Syntactic validity of an item at column `j`. -/
def ValidColItem {N T : Type} (G : EarleyCFG N T) (j : Nat) (it : EarleyItem N T) : Prop :=
  it.rule ∈ G.rules ∧ it.dot ≤ it.rule.rhs.length ∧ it.origin ≤ j

/-- Every syntactically valid item at column `j` lies in `columnUniverse G j`. -/
theorem mem_columnUniverse {N T : Type} {G : EarleyCFG N T} {j : Nat} {it : EarleyItem N T}
    (h : ValidColItem G j it) : it ∈ columnUniverse G j := by
  obtain ⟨hr, hd, ho⟩ := h
  unfold columnUniverse itemTemplates
  rw [List.mem_flatMap]
  refine ⟨(it.rule, it.dot), ?_, ?_⟩
  · rw [List.mem_flatMap]
    refine ⟨it.rule, hr, ?_⟩
    rw [List.mem_map]
    exact ⟨it.dot, List.mem_range.mpr (Nat.lt_succ_of_le hd), rfl⟩
  · rw [List.mem_map]
    exact ⟨it.origin, List.mem_range.mpr (Nat.lt_succ_of_le ho), rfl⟩

/-! ## Section 5: Deduplicated List Operations and Computable Earley Chart -/

section ChartConstruction

variable {N T : Type} [DecidableEq N] [DecidableEq T]

/-- Inserts `x` into a deduplicated list `xs` only if `x ∉ xs`. -/
def dedupInsert {α : Type} [DecidableEq α] (xs : List α) (x : α) : List α :=
  if x ∈ xs then xs else x :: xs

/-- Appends all elements of `ys` into `xs` while preserving duplicate-freedom. -/
def dedupAppend {α : Type} [DecidableEq α] (xs ys : List α) : List α :=
  ys.foldl dedupInsert xs

/-- Membership in `dedupInsert xs x`. -/
theorem mem_dedupInsert {α : Type} [DecidableEq α] {xs : List α} {x y : α} :
    y ∈ dedupInsert xs x ↔ y = x ∨ y ∈ xs := by
  unfold dedupInsert
  by_cases hx : x ∈ xs
  · simp only [hx, ↓reduceIte]
    exact ⟨Or.inr, fun h => h.elim (fun hy => hy ▸ hx) id⟩
  · simp [hx]

/-- `dedupInsert` preserves `List.Nodup`. -/
theorem nodup_dedupInsert {α : Type} [DecidableEq α] {xs : List α} (h : xs.Nodup) (x : α) :
    (dedupInsert xs x).Nodup := by
  unfold dedupInsert
  by_cases hx : x ∈ xs
  · simpa [hx] using h
  · simp [hx, h]

/-- Membership in `dedupAppend xs ys` is the union of memberships in `xs` and `ys`. -/
theorem mem_dedupAppend {α : Type} [DecidableEq α] {xs ys : List α} {z : α} :
    z ∈ dedupAppend xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  unfold dedupAppend
  induction ys generalizing xs with
  | nil => simp
  | cons y ys' ih =>
      rw [List.foldl_cons, ih, mem_dedupInsert, List.mem_cons]
      tauto

/-- `dedupAppend` preserves `List.Nodup`. -/
theorem nodup_dedupAppend {α : Type} [DecidableEq α] {xs ys : List α} (h : xs.Nodup) :
    (dedupAppend xs ys).Nodup := by
  unfold dedupAppend
  induction ys generalizing xs with
  | nil => exact h
  | cons y ys' ih =>
      rw [List.foldl_cons]
      exact ih (nodup_dedupInsert h y)

/-- Initial items seeded at column `0`: all rules `S → • rhs` with origin `0`. -/
def initItems (G : EarleyCFG N T) : List (EarleyItem N T) :=
  dedupAppend [] ((G.rules.filter fun r => decide (r.lhs = G.start)).map fun r => ⟨r, 0, 0⟩)

/-- Scanner step advancing every item in `col` expecting `w[j]? = some a` into column `j + 1`. -/
def scanCol (col : List (EarleyItem N T)) (sym? : Option T) : List (EarleyItem N T) :=
  match sym? with
  | none => []
  | some a =>
      dedupAppend [] ((col.filter fun it => decide (it.nextSym = some (Symbol.term a))).map
        EarleyItem.advance)

/-- One Predictor pass over `cur` at column `j`: for each `(B → γ • A δ, k) ∈ cur` and each rule
`A → α ∈ G.rules`, emits `(A → • α, j)`. -/
def predictStep (G : EarleyCFG N T) (j : Nat) (cur : List (EarleyItem N T)) :
    List (EarleyItem N T) :=
  cur.flatMap fun it =>
    match it.nextSym with
    | some (Symbol.nt A) =>
        (G.rules.filter fun r => decide (r.lhs = A)).map fun r => ⟨r, 0, j⟩
    | _ => []

/-- One Completer pass over `cur` at column `j` (with prior columns `prev` for `i < j`, and `cur`
itself for same-column `i = j` nullable completions). -/
def completeStep (prev : List (List (EarleyItem N T))) (j : Nat) (cur : List (EarleyItem N T)) :
    List (EarleyItem N T) :=
  cur.flatMap fun comp =>
    if comp.isComplete && decide (comp.origin ≤ j) then
      let colI := if comp.origin < j then prev.getD comp.origin [] else cur
      (colI.filter fun wait => decide (wait.nextSym = some (Symbol.nt comp.rule.lhs))).map
        EarleyItem.advance
    else []

/-- Single combined Predictor + Completer closure step at column `j`. -/
def closeStep (G : EarleyCFG N T) (prev : List (List (EarleyItem N T))) (j : Nat)
    (cur : List (EarleyItem N T)) : List (EarleyItem N T) :=
  dedupAppend cur (predictStep G j cur ++ completeStep prev j cur)

/-- Bounded fixed-point loop iterating `closeStep` until `next.length == cur.length` or `fuel`
reaches `0`. -/
def closeLoop : Nat → EarleyCFG N T → List (List (EarleyItem N T)) → Nat →
    List (EarleyItem N T) → List (EarleyItem N T)
  | 0, _, _, _, cur => cur
  | fuel + 1, G, prev, j, cur =>
      let next := closeStep G prev j cur
      if next.length == cur.length then cur
      else closeLoop fuel G prev j next

/-- Full fixed-point Predictor + Completer closure of column `j` starting from `seed`. -/
def closeCol (G : EarleyCFG N T) (prev : List (List (EarleyItem N T))) (j : Nat)
    (seed : List (EarleyItem N T)) : List (EarleyItem N T) :=
  closeLoop (templateCount G * (j + 1) + 1) G prev j seed

/-- Iteratively constructs the list of Earley columns `[Col[0], ..., Col[j]]` (length `j + 1`). -/
def earleyTableUpTo (G : EarleyCFG N T) (w : List T) : Nat → List (List (EarleyItem N T))
  | 0 => [closeCol G [] 0 (initItems G)]
  | j + 1 =>
      let prev := earleyTableUpTo G w j
      let seed := scanCol (prev.getD j []) w[j]?
      prev ++ [closeCol G prev (j + 1) seed]

/-- The `j`-th Earley chart column as a duplicate-free executable list. -/
def earleyCol (G : EarleyCFG N T) (w : List T) (j : Nat) : List (EarleyItem N T) :=
  (earleyTableUpTo G w j).getD j []

/-- The `j`-th Earley chart column as a `Finset`. -/
def earleyChart (G : EarleyCFG N T) (w : List T) (j : Nat) : Finset (EarleyItem N T) :=
  (earleyCol G w j).toFinset

/-- Executable Earley acceptance predicate: `Chart[|w|]` contains a completed start item
`(S → α •, 0)`. -/
def earleyAccepts (G : EarleyCFG N T) (w : List T) : Bool :=
  (earleyCol G w w.length).any fun it =>
    decide (it.rule.lhs = G.start) && it.isComplete && decide (it.origin = 0)

/-! ## Section 6: Structural Properties and Fixed-Point Closure Laws -/

/-- `earleyTableUpTo G w j` always has length `j + 1`. -/
theorem earleyTableUpTo_length (G : EarleyCFG N T) (w : List T) (j : Nat) :
    (earleyTableUpTo G w j).length = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [earleyTableUpTo, ih]

/-- Looking up any column `i ≤ j` in `earleyTableUpTo G w j` returns `earleyCol G w i`. -/
theorem earleyTableUpTo_getD (G : EarleyCFG N T) (w : List T) {i j : Nat} (hij : i ≤ j) :
    (earleyTableUpTo G w j).getD i [] = earleyCol G w i := by
  induction j with
  | zero =>
      have hi : i = 0 := Nat.le_zero.mp hij
      subst hi; rfl
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · rfl
      · have hle : i ≤ j := Nat.lt_succ_iff.mp hlt
        have hlen : i < (earleyTableUpTo G w j).length := by
          rw [earleyTableUpTo_length]; omega
        simp only [earleyTableUpTo, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlen]
        simpa [List.getD_eq_getElem?_getD] using ih hle

/-- Unfolding `earleyCol G w 0`. -/
theorem earleyCol_zero (G : EarleyCFG N T) (w : List T) :
    earleyCol G w 0 = closeCol G [] 0 (initItems G) := rfl

/-- Unfolding `earleyCol G w (j + 1)`. -/
theorem earleyCol_succ (G : EarleyCFG N T) (w : List T) (j : Nat) :
    earleyCol G w (j + 1) =
      closeCol G (earleyTableUpTo G w j) (j + 1) (scanCol (earleyCol G w j) w[j]?) := by
  unfold earleyCol
  have hlen : (earleyTableUpTo G w j).length = j + 1 := earleyTableUpTo_length G w j
  have hle : (earleyTableUpTo G w j).length ≤ j + 1 := Nat.le_of_eq hlen
  simp only [earleyTableUpTo, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hle, hlen, Nat.sub_self]
  rfl

/-- Any item in `cur` remains in `closeLoop fuel G prev j cur`. -/
theorem subset_closeLoop (fuel : Nat) (G : EarleyCFG N T) (prev : List (List (EarleyItem N T)))
    (j : Nat) (cur : List (EarleyItem N T)) {it : EarleyItem N T} (h : it ∈ cur) :
    it ∈ closeLoop fuel G prev j cur := by
  induction fuel generalizing cur with
  | zero => exact h
  | succ fuel ih =>
      unfold closeLoop
      by_cases hlen : (closeStep G prev j cur).length == cur.length
      · simp [hlen, h]
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        exact ih (closeStep G prev j cur) (mem_dedupAppend.mpr (Or.inl h))

/-- `closeLoop` preserves `List.Nodup`. -/
theorem nodup_closeLoop (fuel : Nat) (G : EarleyCFG N T) (prev : List (List (EarleyItem N T)))
    (j : Nat) {cur : List (EarleyItem N T)} (h : cur.Nodup) :
    (closeLoop fuel G prev j cur).Nodup := by
  induction fuel generalizing cur with
  | zero => exact h
  | succ fuel ih =>
      unfold closeLoop
      by_cases hlen : (closeStep G prev j cur).length == cur.length
      · simp [hlen, h]
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        exact ih (nodup_dedupAppend h)

/-- `initItems G` is duplicate-free. -/
theorem nodup_initItems (G : EarleyCFG N T) : (initItems G).Nodup :=
  nodup_dedupAppend List.nodup_nil

/-- `scanCol col sym?` is duplicate-free. -/
theorem nodup_scanCol (col : List (EarleyItem N T)) (sym? : Option T) :
    (scanCol col sym?).Nodup := by
  cases sym? with
  | none => exact List.nodup_nil
  | some _ => exact nodup_dedupAppend List.nodup_nil

/-- Every Earley column `earleyCol G w j` is duplicate-free. -/
theorem earleyCol_nodup (G : EarleyCFG N T) (w : List T) (j : Nat) :
    (earleyCol G w j).Nodup := by
  cases j with
  | zero =>
      rw [earleyCol_zero]
      exact nodup_closeLoop _ G [] 0 (nodup_initItems G)
  | succ j =>
      rw [earleyCol_succ]
      exact nodup_closeLoop _ G _ (j + 1) (nodup_scanCol _ _)

/-- Membership in `earleyChart G w j` coincides with membership in `earleyCol G w j`. -/
@[simp] theorem mem_earleyChart {G : EarleyCFG N T} {w : List T} {j : Nat} {it : EarleyItem N T} :
    it ∈ earleyChart G w j ↔ it ∈ earleyCol G w j :=
  List.mem_toFinset

/-- Cardinality of `earleyChart G w j` equals `(earleyCol G w j).length`. -/
theorem earleyChart_card_eq_length (G : EarleyCFG N T) (w : List T) (j : Nat) :
    (earleyChart G w j).card = (earleyCol G w j).length :=
  List.toFinset_card_of_nodup (earleyCol_nodup G w j)

/-- A duplicate-free list of syntactically valid column-`j` items has length at most
`templateCount G * (j + 1)`. -/
theorem nodup_validColItem_length_le (G : EarleyCFG N T) (j : Nat)
    {xs : List (EarleyItem N T)} (hnd : xs.Nodup)
    (hval : ∀ it ∈ xs, ValidColItem G j it) :
    xs.length ≤ templateCount G * (j + 1) := by
  have hsub : xs.toFinset ⊆ (columnUniverse G j).toFinset := by
    intro it hit
    exact List.mem_toFinset.mpr (mem_columnUniverse (hval it (List.mem_toFinset.mp hit)))
  calc xs.length
      = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (columnUniverse G j).toFinset.card := Finset.card_le_card hsub
    _ ≤ (columnUniverse G j).length := List.toFinset_card_le _
    _ = templateCount G * (j + 1) := columnUniverse_length G j

/-- `closeStep` preserves syntactic validity when all prior columns in `prev` are valid. -/
theorem closeStep_validColItem (G : EarleyCFG N T) (prev : List (List (EarleyItem N T))) (j : Nat)
    (hprev : ∀ i < j, ∀ it ∈ prev.getD i [], ValidColItem G i it)
    {cur : List (EarleyItem N T)} (hcur : ∀ it ∈ cur, ValidColItem G j it) :
    ∀ it ∈ closeStep G prev j cur, ValidColItem G j it := by
  intro it hit
  rcases mem_dedupAppend.mp hit with h | h
  · exact hcur it h
  · rcases List.mem_append.mp h with hp | hc
    · unfold predictStep at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨src, _, hsrc⟩ := hp
      cases hns : src.nextSym with
      | none => simp [hns] at hsrc
      | some sym =>
          cases sym with
          | term _ => simp [hns] at hsrc
          | nt A =>
              simp only [hns, List.mem_map, List.mem_filter, decide_eq_true_eq] at hsrc
              obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hsrc
              exact ⟨hr, Nat.zero_le _, Nat.le_refl j⟩
    · unfold completeStep at hc
      rw [List.mem_flatMap] at hc
      obtain ⟨comp, _, hcomp⟩ := hc
      by_cases hcond : (comp.isComplete && decide (comp.origin ≤ j)) = true
      · simp only [hcond, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq] at hcomp
        obtain ⟨wait, ⟨hwait_mem, hwait_ns⟩, rfl⟩ := hcomp
        have hwait_val : ValidColItem G j wait := by
          by_cases hlt : comp.origin < j
          · simp only [hlt, ↓reduceIte] at hwait_mem
            obtain ⟨hr, hd, ho⟩ := hprev comp.origin hlt wait hwait_mem
            exact ⟨hr, hd, Nat.le_trans ho (Nat.le_of_lt hlt)⟩
          · simp only [hlt, ↓reduceIte] at hwait_mem
            exact hcur wait hwait_mem
        obtain ⟨hr, _, ho⟩ := hwait_val
        have hdlt := EarleyItem.dot_lt_of_nextSym hwait_ns
        exact ⟨hr, hdlt, ho⟩
      · simp [hcond] at hcomp

/-- `closeLoop` preserves syntactic validity. -/
theorem closeLoop_validColItem (fuel : Nat) (G : EarleyCFG N T)
    (prev : List (List (EarleyItem N T))) (j : Nat)
    (hprev : ∀ i < j, ∀ it ∈ prev.getD i [], ValidColItem G i it)
    {cur : List (EarleyItem N T)} (hcur : ∀ it ∈ cur, ValidColItem G j it) :
    ∀ it ∈ closeLoop fuel G prev j cur, ValidColItem G j it := by
  induction fuel generalizing cur with
  | zero => exact hcur
  | succ fuel ih =>
      unfold closeLoop
      by_cases hlen : (closeStep G prev j cur).length == cur.length
      · simp only [hlen, ↓reduceIte]; exact hcur
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        exact ih (closeStep_validColItem G prev j hprev hcur)

/-- Every item in `earleyCol G w j` is syntactically valid at column `j`. -/
theorem earleyCol_validColItem (G : EarleyCFG N T) (w : List T) :
    ∀ j it, it ∈ earleyCol G w j → ValidColItem G j it := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      cases j with
      | zero =>
          intro it hit
          rw [earleyCol_zero] at hit
          refine closeLoop_validColItem _ G [] 0 (fun _ h => absurd h (Nat.not_lt_zero _))
            ?_ it hit
          intro x hx
          unfold initItems at hx
          rcases mem_dedupAppend.mp hx with hnil | hmap
          · cases hnil
          · rw [List.mem_map] at hmap
            obtain ⟨r, hr, rfl⟩ := hmap
            rw [List.mem_filter] at hr
            exact ⟨hr.1, Nat.zero_le _, Nat.le_refl 0⟩
      | succ j =>
          intro it hit
          rw [earleyCol_succ] at hit
          have hprev : ∀ i < j + 1, ∀ x ∈ (earleyTableUpTo G w j).getD i [],
              ValidColItem G i x := by
            intro i hi x hx
            rw [earleyTableUpTo_getD G w (Nat.lt_succ_iff.mp hi)] at hx
            exact ih i hi x hx
          refine closeLoop_validColItem _ G _ (j + 1) hprev ?_ it hit
          intro x hx
          unfold scanCol at hx
          cases hw : w[j]? with
          | none => simp [hw] at hx
          | some a =>
              simp only [hw] at hx
              rcases mem_dedupAppend.mp hx with hnil | hmap
              · cases hnil
              · rw [List.mem_map] at hmap
                obtain ⟨src, hsrc, rfl⟩ := hmap
                rw [List.mem_filter, decide_eq_true_eq] at hsrc
                obtain ⟨hr, _, ho⟩ := ih j (Nat.lt_succ_self j) src hsrc.1
                exact ⟨hr, EarleyItem.dot_lt_of_nextSym hsrc.2, Nat.le_trans ho (Nat.le_succ j)⟩

/-- Whenever `cur ⊆ next` with both duplicate-free and `next.length = cur.length`, they contain
the exact same elements. -/
private theorem mem_of_subset_length_eq {α : Type} [DecidableEq α]
    {cur next : List α} (hcur : cur.Nodup) (hnext : next.Nodup)
    (hsub : ∀ x ∈ cur, x ∈ next) (hlen : next.length = cur.length) :
    ∀ x ∈ next, x ∈ cur := by
  have hfs : cur.toFinset ⊆ next.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hcard : next.toFinset.card ≤ cur.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnext, List.toFinset_card_of_nodup hcur, hlen]
  have heq := Finset.eq_of_subset_of_card_le hfs hcard
  intro x hx
  have : x ∈ cur.toFinset := heq ▸ List.mem_toFinset.mpr hx
  exact List.mem_toFinset.mp this

/-- When `cur.length + fuel > templateCount G * (j + 1)`, `closeLoop` is guaranteed to reach a
true fixed point `closeStep G prev j S ⊆ S`. -/
theorem closeLoop_fixed_point (fuel : Nat) (G : EarleyCFG N T)
    (prev : List (List (EarleyItem N T))) (j : Nat)
    (hprev : ∀ i < j, ∀ it ∈ prev.getD i [], ValidColItem G i it)
    {cur : List (EarleyItem N T)} (hnd : cur.Nodup)
    (hval : ∀ it ∈ cur, ValidColItem G j it)
    (hfuel : templateCount G * (j + 1) < cur.length + fuel) :
    let S := closeLoop fuel G prev j cur
    ∀ it ∈ closeStep G prev j S, it ∈ S := by
  induction fuel generalizing cur with
  | zero =>
      have hle := nodup_validColItem_length_le G j hnd hval
      omega
  | succ fuel ih =>
      unfold closeLoop
      set next := closeStep G prev j cur
      have hnd_next : next.Nodup := nodup_dedupAppend hnd
      have hsub : ∀ x ∈ cur, x ∈ next := fun x hx => mem_dedupAppend.mpr (Or.inl hx)
      by_cases hlen : next.length == cur.length
      · simp only [hlen, ↓reduceIte]
        have heq : next.length = cur.length := beq_iff_eq.mp hlen
        exact mem_of_subset_length_eq hnd hnd_next hsub heq
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        have hne : next.length ≠ cur.length := fun h => hlen (beq_iff_eq.mpr h)
        have hle_len : cur.length ≤ next.length := by
          have hfs : cur.toFinset ⊆ next.toFinset := fun x hx =>
            List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
          rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hnd_next]
          exact Finset.card_le_card hfs
        have hgt : cur.length < next.length := Nat.lt_of_le_of_ne hle_len hne.symm
        exact ih hnd_next (closeStep_validColItem G prev j hprev hval) (by omega)

/-- Every column `earleyCol G w j` is a fixed point of `closeStep`. -/
theorem earleyCol_fixed_point (G : EarleyCFG N T) (w : List T) (j : Nat) :
    ∀ it ∈ closeStep G (if j = 0 then [] else earleyTableUpTo G w (j - 1)) j (earleyCol G w j),
      it ∈ earleyCol G w j := by
  cases j with
  | zero =>
      simp only [↓reduceIte]
      rw [earleyCol_zero]
      exact closeLoop_fixed_point (templateCount G * 1 + 1) G [] 0
        (fun _ h => absurd h (Nat.not_lt_zero _)) (nodup_initItems G)
        (fun x hx => by
          unfold initItems at hx
          rcases mem_dedupAppend.mp hx with hnil | hmap
          · cases hnil
          · rw [List.mem_map] at hmap
            obtain ⟨r, hr, rfl⟩ := hmap
            rw [List.mem_filter] at hr
            exact ⟨hr.1, Nat.zero_le _, Nat.le_refl 0⟩)
        (by omega)
  | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [earleyCol_succ]
      have hprev : ∀ i < j + 1, ∀ x ∈ (earleyTableUpTo G w j).getD i [],
          ValidColItem G i x := by
        intro i hi x hx
        rw [earleyTableUpTo_getD G w (Nat.lt_succ_iff.mp hi)] at hx
        exact earleyCol_validColItem G w i x hx
      have hseed : ∀ x ∈ scanCol (earleyCol G w j) w[j]?, ValidColItem G (j + 1) x := by
        intro x hx
        unfold scanCol at hx
        cases hw : w[j]? with
        | none => simp [hw] at hx
        | some a =>
            simp only [hw] at hx
            rcases mem_dedupAppend.mp hx with hnil | hmap
            · cases hnil
            · rw [List.mem_map] at hmap
              obtain ⟨src, hsrc, rfl⟩ := hmap
              rw [List.mem_filter, decide_eq_true_eq] at hsrc
              obtain ⟨hr, _, ho⟩ := earleyCol_validColItem G w j src hsrc.1
              exact ⟨hr, EarleyItem.dot_lt_of_nextSym hsrc.2, Nat.le_trans ho (Nat.le_succ j)⟩
      exact closeLoop_fixed_point (templateCount G * (j + 1 + 1) + 1) G
        (earleyTableUpTo G w j) (j + 1) hprev (nodup_scanCol _ _) hseed (by omega)

/-- **Init Rule:** Every start rule `r ∈ G.rules` with `r.lhs = G.start` seeds `⟨r, 0, 0⟩`
into column `0`. -/
theorem earleyCol_init (G : EarleyCFG N T) (w : List T) {r : ProdRule N T}
    (hr : r ∈ G.rules) (hlhs : r.lhs = G.start) :
    ⟨r, 0, 0⟩ ∈ earleyCol G w 0 := by
  rw [earleyCol_zero]
  apply subset_closeLoop
  unfold initItems
  rw [mem_dedupAppend]
  right
  rw [List.mem_map]
  exact ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hlhs⟩, rfl⟩

/-- **Scanner Rule:** If `it ∈ earleyCol G w j`, `it.nextSym = some (term a)`, and `w[j]? = some a`,
then `it.advance ∈ earleyCol G w (j + 1)`. -/
theorem earleyCol_scan (G : EarleyCFG N T) (w : List T) {j : Nat} {it : EarleyItem N T} {a : T}
    (hit : it ∈ earleyCol G w j) (hns : it.nextSym = some (Symbol.term a))
    (hw : w[j]? = some a) :
    it.advance ∈ earleyCol G w (j + 1) := by
  rw [earleyCol_succ]
  apply subset_closeLoop
  unfold scanCol
  rw [hw, mem_dedupAppend]
  right
  rw [List.mem_map]
  exact ⟨it, List.mem_filter.mpr ⟨hit, decide_eq_true hns⟩, rfl⟩

/-- **Predictor Closure:** If `it ∈ earleyCol G w j` expects `nt A` and `r ∈ G.rules` has
`r.lhs = A`, then `⟨r, 0, j⟩ ∈ earleyCol G w j`. -/
theorem earleyCol_predict (G : EarleyCFG N T) (w : List T) {j : Nat} {it : EarleyItem N T}
    {A : N} {r : ProdRule N T}
    (hit : it ∈ earleyCol G w j) (hns : it.nextSym = some (Symbol.nt A))
    (hr : r ∈ G.rules) (hlhs : r.lhs = A) :
    ⟨r, 0, j⟩ ∈ earleyCol G w j := by
  apply earleyCol_fixed_point G w j
  unfold closeStep
  rw [mem_dedupAppend]
  right
  rw [List.mem_append]
  left
  unfold predictStep
  rw [List.mem_flatMap]
  refine ⟨it, hit, ?_⟩
  rw [hns, List.mem_map]
  exact ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hlhs⟩, rfl⟩

/-- **Completer Closure (including same-column `i = j` nullable completions):**
If `comp ∈ earleyCol G w j` is complete with `comp.origin ≤ j` and `wait ∈ earleyCol G w comp.origin`
expects `nt comp.rule.lhs`, then `wait.advance ∈ earleyCol G w j`. -/
theorem earleyCol_complete (G : EarleyCFG N T) (w : List T) {j : Nat}
    {comp wait : EarleyItem N T}
    (hcomp : comp ∈ earleyCol G w j) (hdone : comp.isComplete = true)
    (horig : comp.origin ≤ j) (hwait : wait ∈ earleyCol G w comp.origin)
    (hns : wait.nextSym = some (Symbol.nt comp.rule.lhs)) :
    wait.advance ∈ earleyCol G w j := by
  apply earleyCol_fixed_point G w j
  unfold closeStep
  rw [mem_dedupAppend]
  right
  rw [List.mem_append]
  right
  unfold completeStep
  rw [List.mem_flatMap]
  refine ⟨comp, hcomp, ?_⟩
  have hcond : (comp.isComplete && decide (comp.origin ≤ j)) = true := by
    simp [hdone, horig]
  simp only [hcond, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine ⟨wait, ⟨?_, hns⟩, rfl⟩
  by_cases hlt : comp.origin < j
  · simp only [hlt, ↓reduceIte]
    cases j with
    | zero => omega
    | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [earleyTableUpTo_getD G w (Nat.lt_succ_iff.mp hlt)]
        exact hwait
  · simp only [hlt, ↓reduceIte]
    have heq : comp.origin = j := by omega
    rw [← heq]
    exact hwait

/-! ## Section 7: Computable Nullability & Aycock–Horspool (2002) Nullable Advance -/

/-- One fixed-point expansion step for the set of nullable nonterminals of `G`. -/
def nullableStep (G : EarleyCFG N T) (cur : List N) : List N :=
  dedupAppend cur ((G.rules.filter fun r =>
    r.rhs.all fun sym =>
      match sym with
      | Symbol.nt B => decide (B ∈ cur)
      | Symbol.term _ => false).map ProdRule.lhs)

/-- Bounded iteration computing the exact set of nullable nonterminals of `G`. -/
def nullableLoop : Nat → EarleyCFG N T → List N → List N
  | 0, _, cur => cur
  | fuel + 1, G, cur =>
      let next := nullableStep G cur
      if next.length == cur.length then cur
      else nullableLoop fuel G next

/-- The duplicate-free list of all nullable nonterminals of `G`. -/
def nullableList (G : EarleyCFG N T) : List N :=
  nullableLoop (G.rules.length + 1) G []

/-- Executable Boolean predicate testing whether nonterminal `A` derives `ε` (`[]`). -/
def isNullable (G : EarleyCFG N T) (A : N) : Bool :=
  decide (A ∈ nullableList G)

omit [DecidableEq T] in
private theorem nodup_nullableLoop (fuel : Nat) (G : EarleyCFG N T) {cur : List N}
    (h : cur.Nodup) : (nullableLoop fuel G cur).Nodup := by
  induction fuel generalizing cur with
  | zero => exact h
  | succ fuel ih =>
      unfold nullableLoop
      by_cases hlen : (nullableStep G cur).length == cur.length
      · simp [hlen, h]
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        exact ih (nodup_dedupAppend h)

omit [DecidableEq T] in
private theorem nullableStep_subset_lhs (G : EarleyCFG N T) {cur : List N}
    (h : ∀ A ∈ cur, A ∈ G.rules.map ProdRule.lhs) :
    ∀ A ∈ nullableStep G cur, A ∈ G.rules.map ProdRule.lhs := by
  intro A hA
  rcases mem_dedupAppend.mp hA with h1 | h2
  · exact h A h1
  · rw [List.mem_map] at h2
    obtain ⟨r, hr, rfl⟩ := h2
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, rfl⟩

omit [DecidableEq T] in
private theorem nullableLoop_sound (fuel : Nat) (G : EarleyCFG N T) {cur : List N}
    (hcur : ∀ A ∈ cur, G.Derives [Symbol.nt A] []) :
    ∀ A ∈ nullableLoop fuel G cur, G.Derives [Symbol.nt A] [] := by
  induction fuel generalizing cur with
  | zero => exact hcur
  | succ fuel ih =>
      unfold nullableLoop
      by_cases hlen : (nullableStep G cur).length == cur.length
      · simp only [hlen, ↓reduceIte]; exact hcur
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        apply ih
        intro A hA
        rcases mem_dedupAppend.mp hA with h1 | h2
        · exact hcur A h1
        · rw [List.mem_map] at h2
          obtain ⟨r, hr, rfl⟩ := h2
          rw [List.mem_filter] at hr
          have hall : ∀ sym ∈ r.rhs, G.Derives [sym] [] := by
            intro sym hsym
            have hpred := List.all_eq_true.mp hr.2 sym hsym
            cases sym with
            | term _ => simp at hpred
            | nt B => exact hcur B (of_decide_eq_true hpred)
          have hrhs : G.Derives r.rhs [] := by
            generalize hxs : r.rhs = xs at hall
            clear hr hxs
            induction xs with
            | nil => exact EarleyCFG.Derives.refl G []
            | cons s ss ihs =>
                have h1 := hall s (List.mem_cons_self ..)
                have h2 := ihs (fun y hy => hall y (List.mem_cons_of_mem s hy))
                simpa using h1.append h2
          exact (EarleyCFG.Derives.of_rule hr.1).trans hrhs

omit [DecidableEq T] in
private theorem nullableLoop_fixed_point (fuel : Nat) (G : EarleyCFG N T) {cur : List N}
    (hnd : cur.Nodup) (hsub : ∀ A ∈ cur, A ∈ G.rules.map ProdRule.lhs)
    (hfuel : G.rules.length < cur.length + fuel) :
    let S := nullableLoop fuel G cur
    ∀ A ∈ nullableStep G S, A ∈ S := by
  induction fuel generalizing cur with
  | zero =>
      have hle : cur.length ≤ G.rules.length := by
        have hfs : cur.toFinset ⊆ (G.rules.map ProdRule.lhs).toFinset := fun A hA =>
          List.mem_toFinset.mpr (hsub A (List.mem_toFinset.mp hA))
        calc cur.length
            = cur.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (G.rules.map ProdRule.lhs).toFinset.card := Finset.card_le_card hfs
          _ ≤ (G.rules.map ProdRule.lhs).length := List.toFinset_card_le _
          _ = G.rules.length := List.length_map ..
      omega
  | succ fuel ih =>
      unfold nullableLoop
      set next := nullableStep G cur
      have hnd_next : next.Nodup := nodup_dedupAppend hnd
      have hinc : ∀ x ∈ cur, x ∈ next := fun x hx => mem_dedupAppend.mpr (Or.inl hx)
      by_cases hlen : next.length == cur.length
      · simp only [hlen, ↓reduceIte]
        exact mem_of_subset_length_eq hnd hnd_next hinc (beq_iff_eq.mp hlen)
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        have hne : next.length ≠ cur.length := fun h => hlen (beq_iff_eq.mpr h)
        have hle_len : cur.length ≤ next.length := by
          have hfs : cur.toFinset ⊆ next.toFinset := fun x hx =>
            List.mem_toFinset.mpr (hinc x (List.mem_toFinset.mp hx))
          rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hnd_next]
          exact Finset.card_le_card hfs
        have hgt : cur.length < next.length := Nat.lt_of_le_of_ne hle_len hne.symm
        exact ih hnd_next (nullableStep_subset_lhs G hsub) (by omega)

omit [DecidableEq T] in
private theorem nullable_mem_of_validTree (G : EarleyCFG N T)
    (hfp : ∀ A ∈ nullableStep G (nullableList G), A ∈ nullableList G) :
    ∀ {t : ParseTree N T} {sym : Symbol N T},
      ValidTree G t sym → t.yield = [] →
      ∃ B, sym = Symbol.nt B ∧ B ∈ nullableList G
  | .leaf _, .term _, .leaf _, hy => by simp at hy
  | .node r cs, .nt _, .node hr hcs, hy => by
      rw [ParseTree.yield_node] at hy
      have hfl : ∀ {xs : List (ParseTree N T)} {syms : List (Symbol N T)},
          List.Forall₂ (ValidTree G) xs syms → forestYield xs = [] →
          (∀ x ∈ xs, ∀ s, ValidTree G x s → x.yield = [] →
            ∃ B, s = Symbol.nt B ∧ B ∈ nullableList G) →
          ∀ s ∈ syms,
            (match s with
             | Symbol.nt B => decide (B ∈ nullableList G)
             | Symbol.term _ => false) = true := by
        intro xs syms hfor hyf ihf
        induction hfor with
        | nil => intro _ hs; cases hs
        | @cons x s xs' syms' hx _ ih' =>
            rw [forestYield_cons, List.append_eq_nil_iff] at hyf
            intro s0 hs0
            rcases List.mem_cons.mp hs0 with rfl | hmem
            · obtain ⟨B, rfl, hB⟩ := ihf x (List.mem_cons_self ..) s0 hx hyf.1
              exact decide_eq_true hB
            · exact ih' hyf.2 (fun y hy' => ihf y (List.mem_cons_of_mem x hy')) s0 hmem
      have hall := hfl hcs hy (fun x _ s hxs hyx => nullable_mem_of_validTree G hfp hxs hyx)
      refine ⟨r.lhs, rfl, hfp r.lhs ?_⟩
      unfold nullableStep
      rw [mem_dedupAppend]
      right
      rw [List.mem_map]
      exact ⟨r, List.mem_filter.mpr ⟨hr, List.all_eq_true.mpr hall⟩, rfl⟩

omit [DecidableEq T] in
/-- Exact characterization of computable nullability: `isNullable G A = true ↔ G.Derives [nt A] []`. -/
theorem isNullable_iff_derives_nil (G : EarleyCFG N T) (A : N) :
    isNullable G A = true ↔ G.Derives [Symbol.nt A] [] := by
  unfold isNullable
  rw [decide_eq_true_eq]
  constructor
  · intro hA
    exact nullableLoop_sound (G.rules.length + 1) G (fun _ h => by cases h) A hA
  · intro hder
    obtain ⟨t, ht, hy⟩ := (derives_single_iff_validTree (u := [])).mp (by simpa using hder)
    have hfp := nullableLoop_fixed_point (G.rules.length + 1) G List.nodup_nil
      (fun _ h => by cases h) (by omega)
    obtain ⟨B, hsym, hB⟩ := nullable_mem_of_validTree G hfp ht hy
    cases hsym
    exact hB

private theorem nullable_advance_of_validTree (G : EarleyCFG N T) (w : List T) (j : Nat) :
    ∀ {t : ParseTree N T} {sym : Symbol N T},
      ValidTree G t sym → t.yield = [] →
      ∀ {B : N}, sym = Symbol.nt B →
      ∀ {wItem : EarleyItem N T},
        wItem ∈ earleyCol G w j → wItem.nextSym = some (Symbol.nt B) →
        wItem.advance ∈ earleyCol G w j
  | .leaf _, .term _, .leaf _, hy, _, _, _, _, _ => by simp at hy
  | .node r cs, .nt _, .node hr hcs, hy, B, hsym, wItem, hwItem, hnsItem => by
      cases hsym
      rw [ParseTree.yield_node] at hy
      have h0 : ⟨r, 0, j⟩ ∈ earleyCol G w j :=
        earleyCol_predict G w hwItem hnsItem hr rfl
      have hwalk : ∀ (d : Nat) (xs : List (ParseTree N T)),
          d ≤ r.rhs.length →
          List.Forall₂ (ValidTree G) xs (r.rhs.drop d) →
          forestYield xs = [] →
          (∀ x ∈ xs, ∀ s, ValidTree G x s → x.yield = [] →
            ∀ {C : N}, s = Symbol.nt C →
            ∀ {it' : EarleyItem N T},
              it' ∈ earleyCol G w j → it'.nextSym = some (Symbol.nt C) →
              it'.advance ∈ earleyCol G w j) →
          ⟨r, d, j⟩ ∈ earleyCol G w j →
          ⟨r, r.rhs.length, j⟩ ∈ earleyCol G w j := by
        intro d xs hd hfor hyf ihf hcur
        generalize hdrop_eq : r.rhs.drop d = syms at hfor
        induction hfor generalizing d with
        | nil =>
            have hlen : r.rhs.length ≤ d := List.drop_eq_nil_iff.mp hdrop_eq
            have heq : d = r.rhs.length := Nat.le_antisymm hd hlen
            exact heq ▸ hcur
        | @cons x s xs' syms' hx _ ih' =>
            rw [forestYield_cons, List.append_eq_nil_iff] at hyf
            have hlt : d < r.rhs.length := by
              by_contra hge
              rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop_eq
              cases hdrop_eq
            have hdrop := List.drop_eq_getElem_cons hlt
            rw [hdrop] at hdrop_eq
            have hget : r.rhs[d]? = some s := by
              rw [List.getElem?_eq_getElem hlt]
              exact congrArg some (List.cons.inj hdrop_eq).1
            have hdrop_succ : r.rhs.drop (d + 1) = syms' := (List.cons.inj hdrop_eq).2
            cases s with
            | term a =>
                cases hx; simp at hyf
            | nt C =>
                have hnext : ⟨r, d + 1, j⟩ ∈ earleyCol G w j :=
                  ihf x (List.mem_cons_self ..) (Symbol.nt C) hx hyf.1 rfl hcur hget
                exact ih' (d + 1) hlt hyf.2
                  (fun y hy' => ihf y (List.mem_cons_of_mem x hy')) hnext hdrop_succ
      have hcomp : ⟨r, r.rhs.length, j⟩ ∈ earleyCol G w j :=
        hwalk 0 cs (Nat.zero_le _) (by simpa using hcs) hy
          (fun x _ _ hxs hyx {_} hC {_} hw' hns' =>
            nullable_advance_of_validTree G w j hxs hyx hC hw' hns') h0
      exact earleyCol_complete G w hcomp (by simp [EarleyItem.isComplete])
        (Nat.le_refl j) hwItem hnsItem

/-- **Aycock–Horspool (2002) Nullable-Advance Theorem:**
Whenever `wait ∈ earleyCol G w j` expects a nullable nonterminal `A` (`G.Derives [nt A] []`),
our same-column fixed-point closure automatically advances the dot past `A` in column `j`. -/
theorem earleyCol_nullable_advance (G : EarleyCFG N T) (w : List T) {j : Nat}
    {wait : EarleyItem N T} {A : N}
    (hwait : wait ∈ earleyCol G w j) (hns : wait.nextSym = some (Symbol.nt A))
    (hnull : G.Derives [Symbol.nt A] []) :
    wait.advance ∈ earleyCol G w j := by
  obtain ⟨t, ht, hy⟩ := (derives_single_iff_validTree (u := [])).mp (by simpa using hnull)
  exact nullable_advance_of_validTree G w j ht hy rfl hwait hns

/-! ## Section 8: Exact Two-Sided Item Soundness Invariant -/

/-- Two-sided Earley item soundness invariant at column `j`:
1. Syntactic validity (`rule ∈ G.rules`, `dot ≤ rule.rhs.length`, `origin ≤ j`),
2. **Bottom-up derivation soundness:** `beforeDot ⇒* w[origin..j)`, and
3. **Top-down reachability soundness:** `∃ γ, S ⇒* w[0..origin) · rule.lhs · γ`. -/
structure ItemSound (G : EarleyCFG N T) (w : List T) (j : Nat) (it : EarleyItem N T) : Prop where
  -- Production rule belongs to `G.rules`.
  rule_mem : it.rule ∈ G.rules
  -- Dot index is within `it.rule.rhs.length`.
  dot_le : it.dot ≤ it.rule.rhs.length
  -- Origin index is at most the current column `j`.
  origin_le : it.origin ≤ j
  -- Bottom-up soundness: symbols before the dot derive the scanned slice `w[origin..j)`.
  derives_slice : G.Derives it.beforeDot ((slice w it.origin j).map Symbol.term)
  -- Top-down soundness: `it.rule.lhs` is reachable after prefix `w[0..origin)`.
  top_reachable :
    ∃ γ : List (Symbol N T),
      G.Derives [Symbol.nt G.start]
        ((w.take it.origin).map Symbol.term ++ [Symbol.nt it.rule.lhs] ++ γ)

/-- `closeStep` preserves `ItemSound` when all prior columns satisfy `ItemSound`. -/
theorem closeStep_sound (G : EarleyCFG N T) (w : List T) (prev : List (List (EarleyItem N T)))
    {j : Nat}
    (hprev : ∀ i < j, ∀ it ∈ prev.getD i [], ItemSound G w i it)
    {cur : List (EarleyItem N T)} (hcur : ∀ it ∈ cur, ItemSound G w j it) :
    ∀ it ∈ closeStep G prev j cur, ItemSound G w j it := by
  intro it hit
  rcases mem_dedupAppend.mp hit with h | h
  · exact hcur it h
  · rcases List.mem_append.mp h with hp | hc
    · -- Predictor case
      unfold predictStep at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨src, hsrc_mem, hsrc⟩ := hp
      cases hns : src.nextSym with
      | none => simp [hns] at hsrc
      | some sym =>
          cases sym with
          | term _ => simp [hns] at hsrc
          | nt A =>
              simp only [hns, List.mem_map, List.mem_filter, decide_eq_true_eq] at hsrc
              obtain ⟨r, ⟨hr, hlhs⟩, rfl⟩ := hsrc
              have hs := hcur src hsrc_mem
              refine ⟨hr, Nat.zero_le _, Nat.le_refl j, ?_, ?_⟩
              · simp [EarleyItem.beforeDot, slice_self]
                exact EarleyCFG.Derives.refl G []
              · obtain ⟨γ, hγ⟩ := hs.top_reachable
                refine ⟨src.rule.rhs.drop (src.dot + 1) ++ γ, ?_⟩
                have hrhs := EarleyItem.rhs_eq_beforeDot_nextSym_drop hns
                have hrule : G.Derives [Symbol.nt src.rule.lhs]
                    (src.beforeDot ++ [Symbol.nt A] ++ src.rule.rhs.drop (src.dot + 1)) := by
                  rw [← hrhs]
                  exact EarleyCFG.Derives.of_rule hs.rule_mem
                have h1 : G.Derives
                    ((w.take src.origin).map Symbol.term ++ [Symbol.nt src.rule.lhs] ++ γ)
                    ((w.take src.origin).map Symbol.term ++
                      (src.beforeDot ++ [Symbol.nt A] ++ src.rule.rhs.drop (src.dot + 1)) ++ γ) :=
                  (hrule.append_left _).append_right γ
                have h2 : G.Derives
                    ((w.take src.origin).map Symbol.term ++
                      src.beforeDot ++ [Symbol.nt A] ++ (src.rule.rhs.drop (src.dot + 1) ++ γ))
                    ((w.take src.origin).map Symbol.term ++
                      (slice w src.origin j).map Symbol.term ++ [Symbol.nt A] ++
                      (src.rule.rhs.drop (src.dot + 1) ++ γ)) :=
                  ((hs.derives_slice.append_left _).append_right _).append_right _
                have hcomb := hγ.trans (by simpa [List.append_assoc] using h1)
                have hcomb2 := hcomb.trans (by simpa [List.append_assoc] using h2)
                rw [hlhs]
                have htake : (w.take src.origin).map (Symbol.term : T → Symbol N T) ++
                    (slice w src.origin j).map (Symbol.term : T → Symbol N T) =
                    (w.take j).map (Symbol.term : T → Symbol N T) := by
                  rw [← List.map_append, take_append_slice w hs.origin_le]
                have hcomb3 : G.Derives [Symbol.nt G.start]
                    (((w.take src.origin).map (Symbol.term : T → Symbol N T) ++
                      (slice w src.origin j).map (Symbol.term : T → Symbol N T)) ++
                      [Symbol.nt A] ++ (src.rule.rhs.drop (src.dot + 1) ++ γ)) := by
                  simpa [List.append_assoc, List.map_take] using hcomb2
                rw [htake] at hcomb3
                exact hcomb3
    · -- Completer case
      unfold completeStep at hc
      rw [List.mem_flatMap] at hc
      obtain ⟨comp, hcomp_mem, hcomp⟩ := hc
      by_cases hcond : (comp.isComplete && decide (comp.origin ≤ j)) = true
      · simp only [hcond, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq] at hcomp
        obtain ⟨wait, ⟨hwait_mem, hwait_ns⟩, rfl⟩ := hcomp
        have hcs := hcur comp hcomp_mem
        have hcomp_done : comp.isComplete = true := (Bool.and_eq_true ..).mp hcond |>.1
        have hws : ItemSound G w comp.origin wait := by
          by_cases hlt : comp.origin < j
          · simp only [hlt, ↓reduceIte] at hwait_mem
            exact hprev comp.origin hlt wait hwait_mem
          · simp only [hlt, ↓reduceIte] at hwait_mem
            have heq : comp.origin = j := Nat.le_antisymm hcs.origin_le (Nat.le_of_not_lt hlt)
            rw [heq]
            exact hcur wait hwait_mem
        refine ⟨hws.rule_mem, EarleyItem.dot_lt_of_nextSym hwait_ns,
          Nat.le_trans hws.origin_le hcs.origin_le, ?_, hws.top_reachable⟩
        rw [EarleyItem.beforeDot_advance hwait_ns]
        have hcomp_der : G.Derives [Symbol.nt comp.rule.lhs]
            ((slice w comp.origin j).map Symbol.term) := by
          have hbd := EarleyItem.beforeDot_of_isComplete hcomp_done
          have hcs_der := hcs.derives_slice
          rw [hbd] at hcs_der
          exact (EarleyCFG.Derives.of_rule hcs.rule_mem).trans hcs_der
        have happ := hws.derives_slice.append hcomp_der
        rw [← List.map_append, slice_append w hws.origin_le hcs.origin_le] at happ
        exact happ
      · simp [hcond] at hcomp

/-- `closeLoop` preserves `ItemSound`. -/
theorem closeLoop_sound (fuel : Nat) (G : EarleyCFG N T) (w : List T)
    (prev : List (List (EarleyItem N T))) {j : Nat}
    (hprev : ∀ i < j, ∀ it ∈ prev.getD i [], ItemSound G w i it)
    {cur : List (EarleyItem N T)} (hcur : ∀ it ∈ cur, ItemSound G w j it) :
    ∀ it ∈ closeLoop fuel G prev j cur, ItemSound G w j it := by
  induction fuel generalizing cur with
  | zero => exact hcur
  | succ fuel ih =>
      unfold closeLoop
      by_cases hlen : (closeStep G prev j cur).length == cur.length
      · simp only [hlen, ↓reduceIte]; exact hcur
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        exact ih (closeStep_sound G w prev hprev hcur)

/-- **Exact Item Soundness Theorem:** Every item `(A → α • β, i) ∈ earleyCol G w j` (for
`j ≤ w.length`) satisfies BOTH bottom-up derivation soundness `α ⇒* w[i..j)` AND top-down
reachability `S ⇒* w[0..i) A γ`. -/
theorem earleyCol_sound (G : EarleyCFG N T) (w : List T) :
    ∀ j, j ≤ w.length → ∀ it ∈ earleyCol G w j, ItemSound G w j it := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hjw
      cases j with
      | zero =>
          intro it hit
          rw [earleyCol_zero] at hit
          refine closeLoop_sound _ G w [] (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ it hit
          intro x hx
          unfold initItems at hx
          rcases mem_dedupAppend.mp hx with hnil | hmap
          · cases hnil
          · rw [List.mem_map] at hmap
            obtain ⟨r, hr, rfl⟩ := hmap
            rw [List.mem_filter, decide_eq_true_eq] at hr
            refine ⟨hr.1, Nat.zero_le _, Nat.le_refl 0, ?_, ?_⟩
            · simp [EarleyItem.beforeDot, slice_self]
              exact EarleyCFG.Derives.refl G []
            · refine ⟨[], ?_⟩
              simp [hr.2]
              exact EarleyCFG.Derives.refl G _
      | succ j =>
          intro it hit
          rw [earleyCol_succ] at hit
          have hprev : ∀ i < j + 1, ∀ x ∈ (earleyTableUpTo G w j).getD i [],
              ItemSound G w i x := by
            intro i hi x hx
            rw [earleyTableUpTo_getD G w (Nat.lt_succ_iff.mp hi)] at hx
            exact ih i hi (Nat.le_trans (Nat.le_of_lt hi) hjw) x hx
          refine closeLoop_sound _ G w _ hprev ?_ it hit
          intro x hx
          unfold scanCol at hx
          cases hw : w[j]? with
          | none => simp [hw] at hx
          | some a =>
              simp only [hw] at hx
              rcases mem_dedupAppend.mp hx with hnil | hmap
              · cases hnil
              · rw [List.mem_map] at hmap
                obtain ⟨src, hsrc, rfl⟩ := hmap
                rw [List.mem_filter, decide_eq_true_eq] at hsrc
                have hs := ih j (Nat.lt_succ_self j) (Nat.le_of_succ_le hjw) src hsrc.1
                refine ⟨hs.rule_mem, EarleyItem.dot_lt_of_nextSym hsrc.2,
                  Nat.le_trans hs.origin_le (Nat.le_succ j), ?_, hs.top_reachable⟩
                rw [EarleyItem.beforeDot_advance hsrc.2]
                change G.Derives (src.beforeDot ++ [Symbol.term a])
                  ((slice w src.origin (j + 1)).map Symbol.term)
                rw [slice_succ w hs.origin_le hw, List.map_append]
                exact hs.derives_slice.append (EarleyCFG.Derives.refl G [Symbol.term a])

/-- **Soundness of Earley Acceptance:** If `earleyAccepts G w = true`, then `G` derives `w`. -/
theorem earleyAccepts_sound (G : EarleyCFG N T) (w : List T)
    (hacc : earleyAccepts G w = true) :
    G.Derives [Symbol.nt G.start] (w.map Symbol.term) := by
  unfold earleyAccepts at hacc
  rw [List.any_eq_true] at hacc
  obtain ⟨it, hit_mem, hit_cond⟩ := hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit_cond
  obtain ⟨⟨hlhs, hdone⟩, horig⟩ := hit_cond
  have hs := earleyCol_sound G w w.length (Nat.le_refl _) it hit_mem
  have hbd := EarleyItem.beforeDot_of_isComplete hdone
  have hder := hs.derives_slice
  rw [hbd, horig, slice_full] at hder
  rw [← hlhs]
  exact (EarleyCFG.Derives.of_rule hs.rule_mem).trans hder

end ChartConstruction

end PNP.Earley70ChartItemsCore
