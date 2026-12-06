/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Relation

/-!
# Control Flow Graphs, Dominance Partial Order, Linearity, and Dominator Trees

This module formalizes the graph-theoretic foundations of static single assignment (`SSA`)
construction from Ron Cytron, Jeanne Ferrante, Barry K. Rosen, Mark N. Wegman, and
F. Kenneth Zadeck, *"Efficiently computing static single assignment form and the control
dependence graph"*, *ACM Transactions on Programming Languages and Systems* **13**(4):451–490
(October 1991), `doi:10.1145/115372.115320`.

## Main Definitions

- `CFG V`: a concrete finite directed control flow graph over vertex type `V` with designated
  entry node `entry : V` and executable successor lists `succ : V → List V`, inducing the edge
  relation `CFG.Edge u v` and finite predecessor sets `CFG.predFinset`.
- `CFG.Path u v p` and `CFG.PathPos u v p`: explicit vertex-list paths from `u` to `v` (all
  paths of length `≥ 1`, and non-empty paths containing at least one edge).
- `CFG.Reachable v`, `CFG.ReachableFrom u v`, and `CFG.ReachableAvoiding x v`: reachability from
  `entry`, general reachability, and reachability along paths avoiding `x`, together with sound
  and complete finite-set fixpoint procedures (`reachableFinset`, `reachableFromFinset`,
  `reachableAvoidingFinset`) yielding computable `Decidable` instances.
- `CFG.Dom u v`, `CFG.SDom u v`, and `CFG.IDom u v`: dominance (every path from `entry` to `v`
  passes through `u`), strict dominance (`Dom u v ∧ u ≠ v`), and immediate dominance.
- `CFG.domParent`, `CFG.domChildren`, `CFG.DomTreeEdge`, `CFG.DomAncestor`, `CFG.domDepth`, and
  `CFG.domTree`: computable immediate-dominator parent map and rooted dominator tree.

## Main Theorems

- `dom_refl`, `dom_entry`, `dom_trans`, `dom_antisymm`: `Dom` is a partial order on reachable
  nodes with minimum element `entry`.
- `dom_total_of_dom` (**Dominator Linearity**): the dominators of any reachable node `v` form a
  totally ordered chain under `Dom`.
- `exists_unique_idom` (**Unique Immediate Dominator Theorem**): every reachable non-entry node
  `v ≠ entry` has a unique immediate dominator `u`.
- `domParent_eq_some_iff`: the computable `domParent G v` returns `some u` if and only if `v` is
  reachable and `IDom u v`.
- `dom_iff_domAncestor` (**Dominator Tree Theorem**): for every reachable node `v`, `Dom u v`
  holds if and only if `u` is an ancestor of `v` in the dominator tree.
- `dom_iff_eq_or_exists_domChild_dom` (**Dominator-Tree Branching**) and
  `dom_of_edge_sdom` (**Edge-Dominance Lemma**) and `mem_path_of_dom_not_dom`
  (**Dominance Entry Lemma**): structural interfaces supporting dominance frontiers, `J⁺ = DF⁺`,
  control dependence, and SSA renaming.

## Prior Art & Attribution

Dominance relations and dominator trees originate with Lowry and Medlock (1969), Aho and Ullman
(1977), and Lengauer and Tarjan (1979, *"A fast algorithm for finding dominators in a flowgraph"*,
TOPLAS 1(1):121–141), and serve as the structural backbone of Cytron et al. (1991,
`doi:10.1145/115372.115320`). Prior mechanized formalizations of dominator trees and SSA include
CompCertSSA (Barthe, Demange, and Pichardie 2014), Vellvm (Zhao et al. 2012), and Isabelle/HOL
SSA verification (Ullrich and Lohner 2016).
-/

set_option autoImplicit false

namespace PNP.Cytron91DominatorTreeCore

/-! ## Section 1: Concrete Finite Control Flow Graphs and Paths -/

/-- A concrete finite Control Flow Graph (`CFG`) over vertex type `V`, specified by a
designated `entry` node and an executable successor list `succ : V → List V`. -/
structure CFG (V : Type) where
  -- Designated entry vertex of the CFG.
  entry : V
  -- Directed outgoing successor list for each vertex.
  succ : V → List V

namespace CFG

section BasicPaths

variable {V : Type}

/-- Directed edge relation `u → v` in a CFG, defined by membership in `G.succ u`. -/
def Edge (G : CFG V) (u v : V) : Prop := v ∈ G.succ u

/-- Decidability of `CFG.Edge` whenever vertex equality is decidable. -/
instance instDecidableEdge [DecidableEq V] (G : CFG V) (u v : V) : Decidable (G.Edge u v) :=
  inferInstanceAs (Decidable (v ∈ G.succ u))

/-- Explicit vertex-list directed paths from `u` to `v` in `G`. The list `p` records every
vertex visited from `u` (head) through `v` (last), inclusive. -/
inductive Path (G : CFG V) : V → V → List V → Prop where
  -- Zero-edge path `[u]` from `u` to itself.
  | nil (u : V) : Path G u u [u]
  -- Extending a path `w →* v` by a single leading edge `u → w`.
  | cons {u w v : V} {p : List V} (he : G.Edge u w) (hp : Path G w v p) :
      Path G u v (u :: p)

/-- Non-empty (at least one edge) directed path from `u` to `v` in `G`. -/
def PathPos (G : CFG V) (u v : V) (p : List V) : Prop :=
  G.Path u v p ∧ 2 ≤ p.length

/-- Every path list is non-empty (`p ≠ []`). -/
theorem Path.ne_nil {G : CFG V} {u v : V} {p : List V} (hp : G.Path u v p) : p ≠ [] := by
  cases hp <;> simp

/-- Every path has length at least `1`. -/
theorem Path.length_pos {G : CFG V} {u v : V} {p : List V} (hp : G.Path u v p) : 1 ≤ p.length := by
  cases hp <;> simp

/-- The start vertex `u` belongs to any path `u →* v`. -/
theorem Path.head_mem {G : CFG V} {u v : V} {p : List V} (hp : G.Path u v p) : u ∈ p := by
  cases hp <;> simp

/-- The end vertex `v` belongs to any path `u →* v`. -/
theorem Path.last_mem {G : CFG V} {u v : V} {p : List V} (hp : G.Path u v p) : v ∈ p := by
  induction hp with
  | nil u => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The head of any path `u →* v` is `u`. -/
theorem Path.head_eq {G : CFG V} {u v : V} {p : List V} (hp : G.Path u v p) :
    p.head hp.ne_nil = u := by
  cases hp <;> rfl

/-- The last element of any path `u →* v` is `v`. -/
theorem Path.getLast_eq {G : CFG V} {u v : V} {p : List V} (hp : G.Path u v p) :
    p.getLast hp.ne_nil = v := by
  induction hp with
  | nil u => rfl
  | cons _ hp' ih =>
      rw [List.getLast_cons hp'.ne_nil]
      exact ih

/-- A single-edge path `[u, v]` from `G.Edge u v`. -/
theorem Path.single {G : CFG V} {u v : V} (he : G.Edge u v) : G.Path u v [u, v] :=
  Path.cons he (Path.nil v)

/-- Concatenation of paths `u →* w` and `w →* v`, dropping the duplicate junction vertex `w`. -/
theorem Path.append {G : CFG V} {u w v : V} {p q : List V}
    (hp : G.Path u w p) (hq : G.Path w v q) :
    G.Path u v (p.dropLast ++ q) := by
  induction hp with
  | nil _ => simpa using hq
  | @cons a b c r he hr ih =>
      rw [List.dropLast_cons_of_ne_nil hr.ne_nil, List.cons_append]
      exact Path.cons he (ih hq)

/-- Extending a path `u →* w` at its right end by a single edge `w → v`. -/
theorem Path.snoc {G : CFG V} {u w v : V} {p : List V}
    (hp : G.Path u w p) (he : G.Edge w v) :
    G.Path u v (p ++ [v]) := by
  induction hp with
  | nil _ => exact Path.single he
  | cons he' _ ih => exact Path.cons he' (ih he)

/-- Membership in `l.dropLast` implies membership in `l`. -/
theorem mem_of_mem_dropLast {a : V} {l : List V} (h : a ∈ l.dropLast) : a ∈ l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      cases xs with
      | nil => simp at h
      | cons y ys =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys), List.mem_cons] at h
          rcases h with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h')

/-- Every vertex in `l` other than its last element belongs to `l.dropLast`. -/
theorem mem_dropLast_of_mem_ne_last {a : V} {l : List V} (hne : l ≠ [])
    (hm : a ∈ l) (hna : a ≠ l.getLast hne) : a ∈ l.dropLast := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp only [List.mem_singleton] at hm
          exact absurd hm hna
      | cons y ys =>
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys), List.mem_cons]
          rcases List.mem_cons.mp hm with rfl | h'
          · exact Or.inl rfl
          · rw [List.getLast_cons (List.cons_ne_nil y ys)] at hna
            exact Or.inr (ih (List.cons_ne_nil y ys) h' hna)

/-- Every vertex in `p.dropLast ++ q` belongs to `p` or `q`. -/
theorem mem_append_dropLast {a : V} {p q : List V} (h : a ∈ p.dropLast ++ q) :
    a ∈ p ∨ a ∈ q := by
  rcases List.mem_append.mp h with h1 | h2
  · exact Or.inl (mem_of_mem_dropLast h1)
  · exact Or.inr h2

/-- A path of length at most `1` has equal endpoints (`u = v`) and equals `[u]`. -/
theorem Path.eq_nil_of_length_le_one {G : CFG V} {u v : V} {p : List V}
    (hp : G.Path u v p) (hl : p.length ≤ 1) : u = v ∧ p = [u] := by
  cases hp with
  | nil u => exact ⟨rfl, rfl⟩
  | cons _ hp' =>
      have := hp'.length_pos
      simp only [List.length_cons] at hl
      omega

/-- Any path between distinct endpoints has length at least `2` (is a `PathPos`). -/
theorem Path.toPathPos_of_ne {G : CFG V} {u v : V} {p : List V}
    (hp : G.Path u v p) (hne : u ≠ v) : G.PathPos u v p := by
  refine ⟨hp, ?_⟩
  cases hp with
  | nil _ => exact absurd rfl hne
  | cons _ hp' =>
      have := hp'.length_pos
      simp only [List.length_cons]; omega

/-- A `PathPos` from `u` to `v` decomposes at its last edge `w → v` as `p = p.dropLast ++ [v]`
with `G.Path u w p.dropLast`. -/
theorem PathPos.split_snoc {G : CFG V} {u v : V} {p : List V} (hp : G.PathPos u v p) :
    ∃ w, G.Path u w p.dropLast ∧ G.Edge w v ∧ p = p.dropLast ++ [v] := by
  rcases hp with ⟨hpath, hlen⟩
  induction hpath with
  | nil _ => simp at hlen
  | @cons a b c r he hr ih =>
      cases hr with
      | nil _ =>
          refine ⟨a, Path.nil a, he, rfl⟩
      | cons he' hr' =>
          rename_i w₀ r₀
          have hpos_len : 2 ≤ (b :: r₀).length := by
            have := hr'.length_pos; simp only [List.length_cons]; omega
          obtain ⟨w, hpw, hew, heq⟩ := ih hpos_len
          refine ⟨w, ?_, hew, ?_⟩
          · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
            exact Path.cons he hpw
          · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_append]
            exact congrArg (a :: ·) heq

/-- For a `PathPos`, the start vertex `u` belongs to `p.dropLast`. -/
theorem PathPos.head_mem_dropLast {G : CFG V} {u v : V} {p : List V} (hp : G.PathPos u v p) :
    u ∈ p.dropLast := by
  obtain ⟨w, hpw, _, _⟩ := hp.split_snoc
  exact hpw.head_mem

/-- Splitting a path `u →* v` at the **first** occurrence of `x ∈ p`: yields `p₁ : u →* x` and
`p₂ : x →* v` with `p₁.dropLast ++ p₂ = p`, `x ∉ p₁.dropLast`, and both contained in `p`. -/
theorem Path.split_first [DecidableEq V] {G : CFG V} {u v x : V} {p : List V}
    (hp : G.Path u v p) (hx : x ∈ p) :
    ∃ p₁ p₂, G.Path u x p₁ ∧ G.Path x v p₂ ∧
      p₁.dropLast ++ p₂ = p ∧ x ∉ p₁.dropLast ∧
      (∀ z, z ∈ p₁ → z ∈ p) ∧ (∀ z, z ∈ p₂ → z ∈ p) := by
  induction hp with
  | nil u =>
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨[x], [x], Path.nil x, Path.nil x, rfl, by simp, fun _ h => h, fun _ h => h⟩
  | @cons a b c r he hr ih =>
      by_cases hax : a = x
      · subst hax
        exact ⟨[a], a :: r, Path.nil a, Path.cons he hr, rfl, by simp,
          fun _ h => by simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self,
          fun _ h => h⟩
      · have hxr : x ∈ r := by
          rcases List.mem_cons.mp hx with rfl | h'
          · exact absurd rfl hax
          · exact h'
        obtain ⟨p₁, p₂, hp₁, hp₂, hcat, hnot, hsub₁, hsub₂⟩ := ih hxr
        refine ⟨a :: p₁, p₂, Path.cons he hp₁, hp₂, ?_, ?_, ?_, ?_⟩
        · rw [List.dropLast_cons_of_ne_nil hp₁.ne_nil, List.cons_append, hcat]
        · rw [List.dropLast_cons_of_ne_nil hp₁.ne_nil, List.mem_cons]
          rintro (rfl | h')
          · exact hax rfl
          · exact hnot h'
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub₁ z h')
        · intro z hz
          exact List.mem_cons_of_mem _ (hsub₂ z hz)

/-- Splitting a path `u →* v` at the **last** occurrence of `x ∈ p`: yields `p₁ : u →* x` and
`p₂ : x →* v` with `p₁.dropLast ++ p₂ = p`, `x ∉ p₂.tail`, and both contained in `p`. -/
theorem Path.split_last [DecidableEq V] {G : CFG V} {u v x : V} {p : List V}
    (hp : G.Path u v p) (hx : x ∈ p) :
    ∃ p₁ p₂, G.Path u x p₁ ∧ G.Path x v p₂ ∧
      p₁.dropLast ++ p₂ = p ∧ x ∉ p₂.tail ∧
      (∀ z, z ∈ p₁ → z ∈ p) ∧ (∀ z, z ∈ p₂ → z ∈ p) := by
  induction hp with
  | nil u =>
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨[x], [x], Path.nil x, Path.nil x, rfl, by simp, fun _ h => h, fun _ h => h⟩
  | @cons a b c r he hr ih =>
      by_cases hxr : x ∈ r
      · obtain ⟨p₁, p₂, hp₁, hp₂, hcat, hnot, hsub₁, hsub₂⟩ := ih hxr
        refine ⟨a :: p₁, p₂, Path.cons he hp₁, hp₂, ?_, hnot, ?_, ?_⟩
        · rw [List.dropLast_cons_of_ne_nil hp₁.ne_nil, List.cons_append, hcat]
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub₁ z h')
        · intro z hz
          exact List.mem_cons_of_mem _ (hsub₂ z hz)
      · have hax : x = a := by
          rcases List.mem_cons.mp hx with rfl | h'
          · rfl
          · exact absurd h' hxr
        subst hax
        exact ⟨[x], x :: r, Path.nil x, Path.cons he hr, rfl, by simpa using hxr,
          fun _ h => by simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self,
          fun _ h => h⟩

/-- Every path `u →* v` can be shortened to a simple (duplicate-free) path `u →* v` using only
a subset of its vertices. -/
theorem Path.toSimple [DecidableEq V] {G : CFG V} {u v : V} {p : List V} (hp : G.Path u v p) :
    ∃ q, G.Path u v q ∧ q.Nodup ∧ (∀ z, z ∈ q → z ∈ p) := by
  induction hp with
  | nil u =>
      exact ⟨[u], Path.nil u, List.nodup_singleton u, fun _ h => h⟩
  | @cons a b c r he hr ih =>
      obtain ⟨q, hq, hnodup, hsub⟩ := ih
      by_cases ha : a ∈ q
      · obtain ⟨q₁, q₂, _, hq₂, hcat, _, _, hsub₂⟩ := hq.split_last ha
        have hnodup₂ : q₂.Nodup := by
          rw [← hcat] at hnodup
          exact (List.nodup_append.mp hnodup).2.1
        exact ⟨q₂, hq₂, hnodup₂, fun z hz => List.mem_cons_of_mem _ (hsub z (hsub₂ z hz))⟩
      · exact ⟨a :: q, Path.cons he hq, List.nodup_cons.mpr ⟨ha, hnodup⟩, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub z h')⟩

/-- If `p₁ : u →* x` and `p₂ : x →* v` satisfy `p₁.dropLast ++ p₂ = p` with `x ≠ v`, then every
vertex of `p₁` belongs to `p.dropLast`. -/
theorem mem_dropLast_of_split_ne {G : CFG V} {u x v : V} {p₁ p₂ p : List V}
    (hp₁ : G.Path u x p₁) (hp₂ : G.Path x v p₂)
    (hcat : p₁.dropLast ++ p₂ = p) (hne : x ≠ v) :
    ∀ z, z ∈ p₁ → z ∈ p.dropLast := by
  intro z hz
  cases hp₂ with
  | nil _ => exact absurd rfl hne
  | @cons _ w _ r _ hr =>
      have hdl : p.dropLast = p₁.dropLast ++ (x :: r).dropLast := by
        rw [← hcat, List.dropLast_append_of_ne_nil (List.cons_ne_nil x r)]
      rw [hdl, List.dropLast_cons_of_ne_nil hr.ne_nil, List.mem_append, List.mem_cons]
      by_cases hzx : z = x
      · exact Or.inr (Or.inl hzx)
      · have hne_last : z ≠ p₁.getLast hp₁.ne_nil := by
          rw [hp₁.getLast_eq]; exact hzx
        exact Or.inl (mem_dropLast_of_mem_ne_last hp₁.ne_nil hz hne_last)

end BasicPaths

/-! ## Section 2: Reachability, Dominance Relations, and Computable Fixpoints -/

section ReachabilityAndDominance

variable {V : Type}

/-- Reachability of `v` from `u` in `G`. -/
def ReachableFrom (G : CFG V) (u v : V) : Prop :=
  ∃ p, G.Path u v p

/-- Reachability of `v` from the CFG entry node `G.entry`. -/
def Reachable (G : CFG V) (v : V) : Prop :=
  G.ReachableFrom G.entry v

/-- Reachability of `v` from `G.entry` via a path that avoids vertex `x`. -/
def ReachableAvoiding (G : CFG V) (x v : V) : Prop :=
  ∃ p, G.Path G.entry v p ∧ x ∉ p

/-- **Dominance (`Dom u v`):** every directed path from `G.entry` to `v` passes through `u`. -/
def Dom (G : CFG V) (u v : V) : Prop :=
  ∀ p, G.Path G.entry v p → u ∈ p

/-- **Strict Dominance (`SDom u v`):** `u` dominates `v` and `u ≠ v`. -/
def SDom (G : CFG V) (u v : V) : Prop :=
  G.Dom u v ∧ u ≠ v

/-- **Immediate Dominance (`IDom u v`):** `u` strictly dominates `v` and is dominated by every
other strict dominator of `v`. -/
def IDom (G : CFG V) (u v : V) : Prop :=
  G.SDom u v ∧ ∀ w, G.SDom w v → G.Dom w u

/-- The entry node is always reachable from itself. -/
theorem reachable_entry (G : CFG V) : G.Reachable G.entry :=
  ⟨[G.entry], Path.nil G.entry⟩

/-- Reachability is closed under directed edges. -/
theorem reachable_of_edge {G : CFG V} {u v : V} (hu : G.Reachable u) (he : G.Edge u v) :
    G.Reachable v := by
  obtain ⟨p, hp⟩ := hu
  exact ⟨p ++ [v], hp.snoc he⟩

/-- Reachability is closed under paths. -/
theorem reachable_of_path {G : CFG V} {u v : V} {q : List V}
    (hu : G.Reachable u) (hq : G.Path u v q) : G.Reachable v := by
  obtain ⟨p, hp⟩ := hu
  exact ⟨p.dropLast ++ q, hp.append hq⟩

/-- Every dominator of a reachable node is itself reachable. -/
theorem reachable_of_dom [DecidableEq V] {G : CFG V} {u v : V}
    (hv : G.Reachable v) (hdom : G.Dom u v) : G.Reachable u := by
  obtain ⟨p, hp⟩ := hv
  obtain ⟨p₁, _, hp₁, _, _, _, _, _⟩ := hp.split_first (hdom p hp)
  exact ⟨p₁, hp₁⟩

/-- Dominance is equivalent to the non-existence of an `entry →* v` path avoiding `u`. -/
theorem dom_iff_not_reachableAvoiding {G : CFG V} {u v : V} :
    G.Dom u v ↔ ¬ G.ReachableAvoiding u v := by
  constructor
  · rintro hdom ⟨p, hp, hnot⟩
    exact hnot (hdom p hp)
  · intro hnot p hp
    by_contra hu
    exact hnot ⟨p, hp, hu⟩

/-- **Reflexivity of Dominance:** every vertex dominates itself. -/
theorem dom_refl (G : CFG V) (v : V) : G.Dom v v :=
  fun _ hp => hp.last_mem

/-- **Bottom Element of Dominance:** `G.entry` dominates every vertex. -/
theorem dom_entry (G : CFG V) (v : V) : G.Dom G.entry v :=
  fun _ hp => hp.head_mem

/-- **Transitivity of Dominance:** if `u` dominates `v` and `v` dominates `w`, then `u`
dominates `w`. -/
theorem dom_trans [DecidableEq V] {G : CFG V} {u v w : V}
    (huv : G.Dom u v) (hvw : G.Dom v w) : G.Dom u w := by
  intro p hp
  obtain ⟨p₁, _, hp₁, _, _, _, hsub₁, _⟩ := hp.split_first (hvw p hp)
  exact hsub₁ u (huv p₁ hp₁)

/-- **Antisymmetry of Dominance on Reachable Nodes:** if `v` is reachable, `Dom u v`, and
`Dom v u`, then `u = v`. -/
theorem dom_antisymm [DecidableEq V] {G : CFG V} {u v : V}
    (hv : G.Reachable v) (huv : G.Dom u v) (hvu : G.Dom v u) : u = v := by
  by_contra hne
  obtain ⟨p, hp⟩ := hv
  obtain ⟨p₁, _, hp₁, _, _, hu_not, _, _⟩ := hp.split_first (huv p hp)
  have hvp₁ : v ∈ p₁ := hvu p₁ hp₁
  obtain ⟨p₁₁, p₁₂, hp₁₁, hp₁₂, hcat, _, _, _⟩ := hp₁.split_first hvp₁
  have hup₁₁ : u ∈ p₁₁ := huv p₁₁ hp₁₁
  have hup₁_dl : u ∈ p₁.dropLast :=
    mem_dropLast_of_split_ne hp₁₁ hp₁₂ hcat (Ne.symm hne) u hup₁₁
  exact hu_not hup₁_dl

/-- **Irreflexivity of Strict Dominance.** -/
theorem sdom_irrefl (G : CFG V) (v : V) : ¬ G.SDom v v :=
  fun h => h.2 rfl

/-- **Asymmetry of Strict Dominance on Reachable Nodes.** -/
theorem sdom_asymm [DecidableEq V] {G : CFG V} {u v : V}
    (hv : G.Reachable v) (huv : G.SDom u v) : ¬ G.SDom v u := by
  intro hvu
  exact huv.2 (dom_antisymm hv huv.1 hvu.1)

/-- **Transitivity of Strict Dominance on Reachable Nodes.** -/
theorem sdom_trans [DecidableEq V] {G : CFG V} {u v w : V}
    (hw : G.Reachable w) (huv : G.SDom u v) (hvw : G.SDom v w) : G.SDom u w := by
  refine ⟨dom_trans huv.1 hvw.1, ?_⟩
  rintro rfl
  exact hvw.2 (dom_antisymm hw hvw.1 huv.1)

/-- Strict dominance composed with dominance yields strict dominance on reachable nodes. -/
theorem sdom_of_sdom_of_dom [DecidableEq V] {G : CFG V} {u v w : V}
    (hw : G.Reachable w) (huv : G.SDom u v) (hvw : G.Dom v w) : G.SDom u w := by
  by_cases hvw_eq : v = w
  · subst hvw_eq; exact huv
  · exact sdom_trans hw huv ⟨hvw, hvw_eq⟩

/-- Dominance composed with strict dominance yields strict dominance on reachable nodes. -/
theorem sdom_of_dom_of_sdom [DecidableEq V] {G : CFG V} {u v w : V}
    (hw : G.Reachable w) (huv : G.Dom u v) (hvw : G.SDom v w) : G.SDom u w := by
  by_cases huv_eq : u = v
  · subst huv_eq; exact hvw
  · exact sdom_trans hw ⟨huv, huv_eq⟩ hvw

/-- No node strictly dominates `G.entry`. -/
theorem not_sdom_entry [DecidableEq V] (G : CFG V) (u : V) : ¬ G.SDom u G.entry := by
  rintro ⟨hdom, hne⟩
  exact hne (dom_antisymm G.reachable_entry hdom (G.dom_entry u))

/-- **Dominator Linearity Theorem:** the dominators of any reachable node `v` form a total
chain under `Dom`. -/
theorem dom_total_of_dom [DecidableEq V] {G : CFG V} {a b v : V}
    (hv : G.Reachable v) (ha : G.Dom a v) (hb : G.Dom b v) :
    G.Dom a b ∨ G.Dom b a := by
  by_cases hab : G.Dom a b
  · exact Or.inl hab
  · right
    have hnot : G.ReachableAvoiding a b := by
      by_contra h
      exact hab (dom_iff_not_reachableAvoiding.mpr h)
    obtain ⟨q, hq, ha_not_q⟩ := hnot
    obtain ⟨p, hp⟩ := hv
    obtain ⟨_, p₂, _, hp₂, _, hb_not_tail, _, _⟩ := hp.split_last (hb p hp)
    have hqp₂ : G.Path G.entry v (q.dropLast ++ p₂) := hq.append hp₂
    have ha_in : a ∈ q.dropLast ++ p₂ := ha _ hqp₂
    have ha_p₂ : a ∈ p₂ := by
      rcases mem_append_dropLast ha_in with h1 | h2
      · exact absurd h1 ha_not_q
      · exact h2
    intro t ht
    by_cases heq : a = b
    · subst heq; exact ht.last_mem
    · cases hp₂ with
      | nil _ =>
          simp only [List.mem_singleton] at ha_p₂
          exact absurd ha_p₂ heq
      | @cons _ w _ r _ hr =>
          have ha_r : a ∈ r := by
            rcases List.mem_cons.mp ha_p₂ with rfl | h'
            · exact absurd rfl heq
            · exact h'
          obtain ⟨_, s₂, _, hs₂, _, _, _, hsub_r⟩ := hr.split_first ha_r
          have hb_not_s₂ : b ∉ s₂ := fun hbs => hb_not_tail (hsub_r b hbs)
          have hts₂ : G.Path G.entry v (t.dropLast ++ s₂) := ht.append hs₂
          have hb_in : b ∈ t.dropLast ++ s₂ := hb _ hts₂
          rcases mem_append_dropLast hb_in with h1 | h2
          · exact h1
          · exact absurd h2 hb_not_s₂

/-- **Edge-Dominance Lemma:** if `p` is reachable, `p → y` is an edge, and `u` strictly
dominates `y`, then `u` dominates `p`. -/
theorem dom_of_edge_sdom {G : CFG V} {u p y : V}
    (he : G.Edge p y) (huy : G.SDom u y) : G.Dom u p := by
  intro q hq
  have hmem : u ∈ q ++ [y] := huy.1 (q ++ [y]) (hq.snoc he)
  rcases List.mem_append.mp hmem with h1 | h2
  · exact h1
  · simp only [List.mem_singleton] at h2
    exact absurd h2 huy.2

/-- **Dominance Entry Lemma:** if `u` dominates `y` but does not dominate `x`, then every path
`p : x →* y` passes through `u` in `p.tail` (and in particular `u ∈ p` and `u ≠ x`). -/
theorem mem_path_of_dom_not_dom {G : CFG V} {u x y : V} {p : List V}
    (hp : G.Path x y p) (huy : G.Dom u y) (hnux : ¬ G.Dom u x) :
    u ∈ p ∧ u ≠ x := by
  have hnot : G.ReachableAvoiding u x := by
    by_contra h
    exact hnux (dom_iff_not_reachableAvoiding.mpr h)
  obtain ⟨q, hq, hu_not_q⟩ := hnot
  have hmem : u ∈ q.dropLast ++ p := huy _ (hq.append hp)
  have hup : u ∈ p := by
    rcases mem_append_dropLast hmem with h1 | h2
    · exact absurd h1 hu_not_q
    · exact h2
  have hne : u ≠ x := fun heq => hu_not_q (heq ▸ hq.last_mem)
  exact ⟨hup, hne⟩

/-- Equivalent characterization of immediate dominance on reachable nodes: `IDom u v` holds
iff `SDom u v` and there is no intermediate strict dominator `w` with `SDom u w` and `SDom w v`. -/
theorem idom_iff_no_between [DecidableEq V] {G : CFG V} {u v : V} (hv : G.Reachable v) :
    G.IDom u v ↔ G.SDom u v ∧ ¬ ∃ w, G.SDom u w ∧ G.SDom w v := by
  constructor
  · rintro ⟨huv, hmax⟩
    refine ⟨huv, ?_⟩
    rintro ⟨w, huw, hwv⟩
    have hwu : G.Dom w u := hmax w hwv
    have hw_reach : G.Reachable w := reachable_of_dom hv hwv.1
    exact huw.2 (dom_antisymm hw_reach huw.1 hwu)
  · rintro ⟨huv, hnobet⟩
    refine ⟨huv, fun w hwv => ?_⟩
    rcases dom_total_of_dom hv hwv.1 huv.1 with hwu | huw
    · exact hwu
    · by_cases heq : u = w
      · subst heq; exact G.dom_refl u
      · exact absurd ⟨w, ⟨huw, heq⟩, hwv⟩ hnobet

/-- Immediate dominance is unique on reachable nodes: if `IDom u₁ v` and `IDom u₂ v`, then
`u₁ = u₂`. -/
theorem idom_unique [DecidableEq V] {G : CFG V} {u₁ u₂ v : V}
    (hv : G.Reachable v) (h₁ : G.IDom u₁ v) (h₂ : G.IDom u₂ v) : u₁ = u₂ := by
  have h12 : G.Dom u₁ u₂ := h₂.2 u₁ h₁.1
  have h21 : G.Dom u₂ u₁ := h₁.2 u₂ h₂.1
  have hu₂_reach : G.Reachable u₂ := reachable_of_dom hv h₂.1.1
  exact dom_antisymm hu₂_reach h12 h21

end ReachabilityAndDominance

/-! ## Section 3: Computable Finite Fixpoints and Decidability -/

section ComputableFixpoints

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Finite predecessor set `pred(v) = { u | u → v }` of vertex `v` in `G`. -/
def predFinset (G : CFG V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Edge u v)

/-- Membership in `predFinset G v` is equivalent to `G.Edge u v`. -/
@[simp] theorem mem_predFinset_iff (G : CFG V) (u v : V) :
    u ∈ G.predFinset v ↔ G.Edge u v := by
  simp [predFinset]

/-- Iterating an endofunction `f` `n` times from the outside (`iterStep f (n + 1) x = f (iterStep f n x)`). -/
def iterStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterStep f n x)

/-- Single frontier-expansion step for reachability. -/
def stepReach (G : CFG V) (S : Finset V) : Finset V :=
  S ∪ S.biUnion (fun u => (G.succ u).toFinset)

/-- Single frontier-expansion step for reachability avoiding vertex `x`. -/
def stepReachAvoiding (G : CFG V) (x : V) (S : Finset V) : Finset V :=
  S ∪ S.biUnion (fun u => ((G.succ u).filter (fun w => decide (w ≠ x))).toFinset)

/-- Computable finite set of vertices reachable from `s` in `G`. -/
def reachableFromFinset (G : CFG V) (s : V) : Finset V :=
  iterStep (stepReach G) (Fintype.card V) {s}

/-- Computable finite set of vertices reachable from `G.entry` in `G`. -/
def reachableFinset (G : CFG V) : Finset V :=
  G.reachableFromFinset G.entry

/-- Computable finite set of vertices reachable from `G.entry` along a path avoiding `x`. -/
def reachableAvoidingFinset (G : CFG V) (x : V) : Finset V :=
  iterStep (stepReachAvoiding G x) (Fintype.card V) (if G.entry = x then ∅ else {G.entry})

omit [Fintype V] in
private theorem subset_stepReach (G : CFG V) (S : Finset V) : S ⊆ stepReach G S :=
  Finset.subset_union_left

omit [Fintype V] in
private theorem subset_iterStep_stepReach (G : CFG V) (S : Finset V) :
    ∀ k, S ⊆ iterStep (stepReach G) k S
  | 0 => Finset.Subset.rfl
  | k + 1 => Finset.Subset.trans (subset_iterStep_stepReach G S k) (subset_stepReach G _)

omit [Fintype V] in
private theorem iterStep_stepReach_sound (G : CFG V) (s : V) :
    ∀ k v, v ∈ iterStep (stepReach G) k {s} → G.ReachableFrom s v
  | 0, v, hv => by
      simp only [iterStep, Finset.mem_singleton] at hv
      subst hv
      exact ⟨[v], Path.nil v⟩
  | k + 1, v, hv => by
      simp only [iterStep, stepReach, Finset.mem_union, Finset.mem_biUnion,
        List.mem_toFinset] at hv
      rcases hv with hv' | ⟨u, hu, he⟩
      · exact iterStep_stepReach_sound G s k v hv'
      · obtain ⟨p, hp⟩ := iterStep_stepReach_sound G s k u hu
        exact ⟨p ++ [v], hp.snoc he⟩

omit [Fintype V] in
private theorem iterStep_stepReach_complete (G : CFG V) (s : V) :
    ∀ k {v : V} {p : List V}, G.Path s v p → p.length ≤ k + 1 →
      v ∈ iterStep (stepReach G) k {s}
  | 0, v, p, hp, hl => by
      obtain ⟨rfl, _⟩ := hp.eq_nil_of_length_le_one hl
      simp [iterStep]
  | k + 1, v, p, hp, hl => by
      by_cases h1 : p.length ≤ 1
      · obtain ⟨rfl, _⟩ := hp.eq_nil_of_length_le_one h1
        exact subset_iterStep_stepReach G {s} (k + 1) (Finset.mem_singleton_self s)
      · have hpos : G.PathPos s v p := ⟨hp, by omega⟩
        obtain ⟨w, hpw, hew, heq⟩ := hpos.split_snoc
        have hlen : p.dropLast.length ≤ k + 1 := by
          have hcat : p.length = p.dropLast.length + 1 := by
            conv_lhs => rw [heq]
            simp
          omega
        have hw : w ∈ iterStep (stepReach G) k {s} :=
          iterStep_stepReach_complete G s k hpw hlen
        simp only [iterStep, stepReach, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
        exact Or.inr ⟨w, hw, hew⟩

/-- **Soundness and Completeness of `reachableFromFinset`:** `v ∈ reachableFromFinset G s` iff
`v` is reachable from `s`. -/
theorem mem_reachableFromFinset_iff (G : CFG V) (s v : V) :
    v ∈ G.reachableFromFinset s ↔ G.ReachableFrom s v := by
  constructor
  · exact iterStep_stepReach_sound G s (Fintype.card V) v
  · rintro ⟨p, hp⟩
    obtain ⟨q, hq, hnodup, _⟩ := hp.toSimple
    have hlen : q.length ≤ Fintype.card V + 1 := by
      have hcard : q.length ≤ Fintype.card V := hnodup.length_le_card
      omega
    exact iterStep_stepReach_complete G s (Fintype.card V) hq hlen

/-- **Soundness and Completeness of `reachableFinset`:** `v ∈ reachableFinset G` iff `v` is
reachable from `G.entry`. -/
theorem mem_reachableFinset_iff (G : CFG V) (v : V) :
    v ∈ G.reachableFinset ↔ G.Reachable v :=
  mem_reachableFromFinset_iff G G.entry v

omit [Fintype V] in
private theorem subset_stepReachAvoiding (G : CFG V) (x : V) (S : Finset V) :
    S ⊆ stepReachAvoiding G x S :=
  Finset.subset_union_left

omit [Fintype V] in
private theorem subset_iterStep_stepReachAvoiding (G : CFG V) (x : V) (S : Finset V) :
    ∀ k, S ⊆ iterStep (stepReachAvoiding G x) k S
  | 0 => Finset.Subset.rfl
  | k + 1 =>
      Finset.Subset.trans (subset_iterStep_stepReachAvoiding G x S k)
        (subset_stepReachAvoiding G x _)

omit [Fintype V] in
private theorem iterStep_stepReachAvoiding_sound (G : CFG V) (x : V) :
    ∀ k v,
      v ∈ iterStep (stepReachAvoiding G x) k (if G.entry = x then ∅ else {G.entry}) →
      G.ReachableAvoiding x v
  | 0, v, hv => by
      simp only [iterStep] at hv
      split_ifs at hv with heq
      · simp at hv
      · simp only [Finset.mem_singleton] at hv
        subst hv
        exact ⟨[G.entry], Path.nil G.entry, by simp [Ne.symm heq]⟩
  | k + 1, v, hv => by
      simp only [iterStep, stepReachAvoiding, Finset.mem_union, Finset.mem_biUnion,
        List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv
      rcases hv with hv' | ⟨u, hu, he, hvx⟩
      · exact iterStep_stepReachAvoiding_sound G x k v hv'
      · obtain ⟨p, hp, hnot⟩ := iterStep_stepReachAvoiding_sound G x k u hu
        refine ⟨p ++ [v], hp.snoc he, ?_⟩
        simp only [List.mem_append, List.mem_singleton]
        rintro (h1 | rfl)
        · exact hnot h1
        · exact hvx rfl

omit [Fintype V] in
private theorem iterStep_stepReachAvoiding_complete (G : CFG V) (x : V) :
    ∀ k {v : V} {p : List V}, G.Path G.entry v p → x ∉ p → p.length ≤ k + 1 →
      v ∈ iterStep (stepReachAvoiding G x) k (if G.entry = x then ∅ else {G.entry})
  | 0, v, p, hp, hnot, hl => by
      obtain ⟨rfl, rfl⟩ := hp.eq_nil_of_length_le_one hl
      have hne : G.entry ≠ x := fun h => hnot (by simp [h])
      simp [iterStep, hne]
  | k + 1, v, p, hp, hnot, hl => by
      by_cases h1 : p.length ≤ 1
      · obtain ⟨rfl, rfl⟩ := hp.eq_nil_of_length_le_one h1
        have hne : G.entry ≠ x := fun h => hnot (by simp [h])
        apply subset_iterStep_stepReachAvoiding G x _ (k + 1)
        simp [hne]
      · have hpos : G.PathPos G.entry v p := ⟨hp, by omega⟩
        obtain ⟨w, hpw, hew, heq⟩ := hpos.split_snoc
        have hlen : p.dropLast.length ≤ k + 1 := by
          have hcat : p.length = p.dropLast.length + 1 := by
            conv_lhs => rw [heq]
            simp
          omega
        have hnot_dl : x ∉ p.dropLast := fun h => hnot (mem_of_mem_dropLast h)
        have hvx : v ≠ x := fun h => hnot (h ▸ hp.last_mem)
        have hw := iterStep_stepReachAvoiding_complete G x k hpw hnot_dl hlen
        simp only [iterStep, stepReachAvoiding, Finset.mem_union, Finset.mem_biUnion,
          List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact Or.inr ⟨w, hw, hew, hvx⟩

/-- **Soundness and Completeness of `reachableAvoidingFinset`:** `v ∈ reachableAvoidingFinset G x`
iff `v` is reachable from `G.entry` via a path avoiding `x`. -/
theorem mem_reachableAvoidingFinset_iff (G : CFG V) (x v : V) :
    v ∈ G.reachableAvoidingFinset x ↔ G.ReachableAvoiding x v := by
  constructor
  · exact iterStep_stepReachAvoiding_sound G x (Fintype.card V) v
  · rintro ⟨p, hp, hnot⟩
    obtain ⟨q, hq, hnodup, hsub⟩ := hp.toSimple
    have hnot_q : x ∉ q := fun h => hnot (hsub x h)
    have hlen : q.length ≤ Fintype.card V + 1 := by
      have hcard : q.length ≤ Fintype.card V := hnodup.length_le_card
      omega
    exact iterStep_stepReachAvoiding_complete G x (Fintype.card V) hq hnot_q hlen

/-- **Computable Dominance Characterization:** `G.Dom u v` holds iff `v` is not in
`G.reachableAvoidingFinset u`. -/
theorem dom_iff_not_mem_reachableAvoidingFinset (G : CFG V) (u v : V) :
    G.Dom u v ↔ v ∉ G.reachableAvoidingFinset u := by
  rw [dom_iff_not_reachableAvoiding, mem_reachableAvoidingFinset_iff]

/-- Computable decidability of `CFG.ReachableFrom`. -/
instance instDecidableReachableFrom (G : CFG V) (s v : V) : Decidable (G.ReachableFrom s v) :=
  decidable_of_iff (v ∈ G.reachableFromFinset s) (mem_reachableFromFinset_iff G s v)

/-- Computable decidability of `CFG.Reachable`. -/
instance instDecidableReachable (G : CFG V) (v : V) : Decidable (G.Reachable v) :=
  decidable_of_iff (v ∈ G.reachableFinset) (mem_reachableFinset_iff G v)

/-- Computable decidability of `CFG.ReachableAvoiding`. -/
instance instDecidableReachableAvoiding (G : CFG V) (x v : V) :
    Decidable (G.ReachableAvoiding x v) :=
  decidable_of_iff (v ∈ G.reachableAvoidingFinset x) (mem_reachableAvoidingFinset_iff G x v)

/-- Computable decidability of `CFG.Dom`. -/
instance instDecidableDom (G : CFG V) (u v : V) : Decidable (G.Dom u v) :=
  decidable_of_iff (v ∉ G.reachableAvoidingFinset u)
    (dom_iff_not_mem_reachableAvoidingFinset G u v).symm

/-- Computable decidability of `CFG.SDom`. -/
instance instDecidableSDom (G : CFG V) (u v : V) : Decidable (G.SDom u v) :=
  inferInstanceAs (Decidable (G.Dom u v ∧ u ≠ v))

/-- Computable decidability of `CFG.IDom`. -/
instance instDecidableIDom (G : CFG V) (u v : V) : Decidable (G.IDom u v) :=
  inferInstanceAs (Decidable (G.SDom u v ∧ ∀ w, G.SDom w v → G.Dom w u))

end ComputableFixpoints

/-! ## Section 4: Unique Immediate Dominator Theorem and Dominator Tree -/

section DominatorTree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Finite set of all dominators of `v` in `G`. -/
def domFinset (G : CFG V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Dom u v)

/-- Finite set of all strict dominators of `v` in `G`. -/
def sdomFinset (G : CFG V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.SDom u v)

/-- Membership in `domFinset G v` is equivalent to `G.Dom u v`. -/
@[simp] theorem mem_domFinset_iff (G : CFG V) (u v : V) :
    u ∈ G.domFinset v ↔ G.Dom u v := by
  simp [domFinset]

/-- Membership in `sdomFinset G v` is equivalent to `G.SDom u v`. -/
@[simp] theorem mem_sdomFinset_iff (G : CFG V) (u v : V) :
    u ∈ G.sdomFinset v ↔ G.SDom u v := by
  simp [sdomFinset]

/-- Depth of vertex `v` in the dominator tree, defined as the cardinality of its strict-dominator
chain `(sdomFinset G v).card`. -/
def domDepth (G : CFG V) (v : V) : Nat :=
  (G.sdomFinset v).card

/-- Every nonempty finite set equipped with a reflexive, transitive, total relation has a
maximum element. -/
private theorem finset_exists_max_of_total {α : Type} [DecidableEq α]
    (R : α → α → Prop) (S : Finset α) (hne : S.Nonempty)
    (hrefl : ∀ x ∈ S, R x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (htotal : ∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) :
    ∃ m ∈ S, ∀ x ∈ S, R x m := by
  induction S using Finset.induction_on with
  | empty => exact absurd rfl hne.ne_empty
  | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · have hrefl' : ∀ x ∈ s, R x x := fun x hx => hrefl x (Finset.mem_insert_of_mem hx)
        have htrans' : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, R x y → R y z → R x z :=
          fun x hx y hy z hz => htrans x (Finset.mem_insert_of_mem hx)
            y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz)
        have htotal' : ∀ x ∈ s, ∀ y ∈ s, R x y ∨ R y x :=
          fun x hx y hy => htotal x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
        obtain ⟨m, hm, hmax⟩ := ih hs hrefl' htrans' htotal'
        have hm_ins : m ∈ insert a s := Finset.mem_insert_of_mem hm
        have ha_ins : a ∈ insert a s := Finset.mem_insert_self a s
        rcases htotal a ha_ins m hm_ins with ham | hma
        · refine ⟨m, hm_ins, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact ham
          · exact hmax x hxs
        · refine ⟨a, ha_ins, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact hrefl x ha_ins
          · exact htrans x (Finset.mem_insert_of_mem hxs) m hm_ins a ha_ins (hmax x hxs) hma
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨a, Finset.mem_insert_self a ∅, fun x hx => ?_⟩
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        subst hx
        exact hrefl x (Finset.mem_insert_self x ∅)

/-- **Unique Immediate Dominator Theorem:** every reachable non-entry node `v ≠ G.entry` has a
unique immediate dominator `u`. -/
theorem exists_unique_idom (G : CFG V) {v : V} (hv : G.Reachable v) (hne : v ≠ G.entry) :
    ∃! u, G.IDom u v := by
  have hneS : (G.sdomFinset v).Nonempty :=
    ⟨G.entry, (mem_sdomFinset_iff G G.entry v).mpr ⟨G.dom_entry v, Ne.symm hne⟩⟩
  obtain ⟨u, huS, hmax⟩ := finset_exists_max_of_total G.Dom (G.sdomFinset v) hneS
    (fun x _ => G.dom_refl x)
    (fun _ _ _ _ _ _ h1 h2 => dom_trans h1 h2)
    (fun x hx y hy => dom_total_of_dom hv
      ((mem_sdomFinset_iff G x v).mp hx).1 ((mem_sdomFinset_iff G y v).mp hy).1)
  refine ⟨u, ⟨(mem_sdomFinset_iff G u v).mp huS, fun w hw =>
    hmax w ((mem_sdomFinset_iff G w v).mpr hw)⟩, ?_⟩
  intro u' hu'
  exact idom_unique hv hu' ⟨(mem_sdomFinset_iff G u v).mp huS, fun w hw =>
    hmax w ((mem_sdomFinset_iff G w v).mpr hw)⟩

/-- Computable extraction of the unique element of a singleton `Finset`: returns `some a` iff
`s = {a}` and `none` otherwise. Implemented via `Quot.liftOn` so it reduces directly in the
kernel on concrete `Fin n` graphs without `Classical.choice`. -/
def uniqueElem? {α : Type} (s : Finset α) : Option α :=
  Quot.liftOn s.val
    (fun l => if l.length = 1 then l.head? else none)
    (by
      intro l₁ l₂ hp
      have hlen : l₁.length = l₂.length := hp.length_eq
      by_cases h1 : l₁.length = 1
      · have h2 : l₂.length = 1 := hlen ▸ h1
        cases l₁ with
        | nil => simp at h1
        | cons a ta =>
            cases ta with
            | nil =>
                cases l₂ with
                | nil => simp at h2
                | cons b tb =>
                    cases tb with
                    | nil =>
                        have hab : a = b := by
                          simpa using List.perm_singleton.mp hp
                        simp [hab]
                    | cons _ _ => simp at h2
            | cons _ _ => simp at h1
      · have h2 : l₂.length ≠ 1 := hlen ▸ h1
        simp [h1, h2])

/-- `uniqueElem? s = some a` holds if and only if `s = {a}`. -/
theorem uniqueElem?_eq_some_iff {α : Type} (s : Finset α) (a : α) :
    uniqueElem? s = some a ↔ s = {a} := by
  rcases s with ⟨m, hnd⟩
  induction m using Quot.ind with
  | _ l =>
      change (if l.length = 1 then l.head? else none) = some a ↔
        (⟨Quot.mk _ l, hnd⟩ : Finset α) = {a}
      constructor
      · intro h
        by_cases h1 : l.length = 1
        · simp only [h1, ↓reduceIte] at h
          cases l with
          | nil => simp at h1
          | cons b tb =>
              cases tb with
              | nil =>
                  simp only [List.head?_cons, Option.some.injEq] at h
                  subst h
                  ext x
                  simp
              | cons _ _ => simp at h1
        · simp only [h1, ↓reduceIte] at h; cases h
      · intro h
        have hmem : ∀ x, x ∈ l ↔ x = a := by
          intro x
          have := Finset.ext_iff.mp h x
          simpa using this
        have hlen : l.length = 1 := by
          have hc : (⟨Quot.mk _ l, hnd⟩ : Finset α).card = 1 := by rw [h]; simp
          exact hc
        cases l with
        | nil => simp at hlen
        | cons b tb =>
            cases tb with
            | nil =>
                have hba : b = a := (hmem b).mp List.mem_cons_self
                simp [hba]
            | cons _ _ => simp at hlen

/-- `uniqueElem? {a} = some a`. -/
@[simp] theorem uniqueElem?_singleton {α : Type} (a : α) :
    uniqueElem? ({a} : Finset α) = some a :=
  (uniqueElem?_eq_some_iff {a} a).mpr rfl

/-- `uniqueElem? ∅ = none`. -/
@[simp] theorem uniqueElem?_empty {α : Type} :
    uniqueElem? (∅ : Finset α) = none := rfl

/-- Computable immediate-dominator parent map: returns `some u` when `v` is reachable with
immediate dominator `u`, and `none` for `G.entry` or unreachable nodes. -/
def domParent (G : CFG V) (v : V) : Option V :=
  if G.Reachable v then uniqueElem? (Finset.univ.filter (fun u => G.IDom u v)) else none

/-- **Exact Characterization of `domParent`:** `G.domParent v = some u` iff `v` is reachable and
`G.IDom u v`. -/
theorem domParent_eq_some_iff (G : CFG V) (u v : V) :
    G.domParent v = some u ↔ G.Reachable v ∧ G.IDom u v := by
  unfold domParent
  split_ifs with hv
  · rw [uniqueElem?_eq_some_iff]
    constructor
    · intro h
      have hu : u ∈ Finset.univ.filter (fun w => G.IDom w v) := by
        rw [h]; exact Finset.mem_singleton_self u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨hv, hu⟩
    · rintro ⟨_, huv⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hw => idom_unique hv hw huv, fun h => h ▸ huv⟩
  · constructor
    · intro h; cases h
    · rintro ⟨hvr, _⟩; exact absurd hvr hv

/-- `G.entry` has no dominator-tree parent (`G.domParent G.entry = none`). -/
@[simp] theorem domParent_entry (G : CFG V) : G.domParent G.entry = none := by
  cases h : G.domParent G.entry with
  | none => rfl
  | some u =>
      have ⟨_, hidom⟩ := (domParent_eq_some_iff G u G.entry).mp h
      exact absurd hidom.1 (not_sdom_entry G u)

/-- Every reachable non-entry node has a `some` parent in `domParent`. -/
theorem domParent_isSome_of_reachable_ne_entry (G : CFG V) {v : V}
    (hv : G.Reachable v) (hne : v ≠ G.entry) :
    ∃ u, G.domParent v = some u ∧ G.IDom u v := by
  obtain ⟨u, hu, _⟩ := exists_unique_idom G hv hne
  exact ⟨u, (domParent_eq_some_iff G u v).mpr ⟨hv, hu⟩, hu⟩

/-- Computable finite set of children of `u` in the dominator tree (`{ v | domParent v = some u }`). -/
def domChildren (G : CFG V) (u : V) : Finset V :=
  Finset.univ.filter (fun v => G.domParent v = some u)

/-- Directed parent-to-child edge `u →_dom v` in the dominator tree. -/
def DomTreeEdge (G : CFG V) (u v : V) : Prop :=
  G.domParent v = some u

/-- Membership in `domChildren G u` is equivalent to `DomTreeEdge G u v` (and to
`G.Reachable v ∧ G.IDom u v`). -/
@[simp] theorem mem_domChildren_iff (G : CFG V) (u v : V) :
    v ∈ G.domChildren u ↔ G.DomTreeEdge u v := by
  simp [domChildren, DomTreeEdge]

/-- `DomTreeEdge G u v` holds iff `v` is reachable and `IDom u v`. -/
theorem domTreeEdge_iff (G : CFG V) (u v : V) :
    G.DomTreeEdge u v ↔ G.Reachable v ∧ G.IDom u v :=
  domParent_eq_some_iff G u v

/-- Reflexive-transitive ancestor relation in the dominator tree (`u` is an ancestor of `v`). -/
def DomAncestor (G : CFG V) : V → V → Prop :=
  Relation.ReflTransGen G.DomTreeEdge

/-- Strict (non-reflexive) ancestor relation in the dominator tree (`u` is a proper ancestor of `v`). -/
def DomStrictAncestor (G : CFG V) : V → V → Prop :=
  Relation.TransGen G.DomTreeEdge

/-- Along any dominator-tree edge `p →_dom v`, the strict dominators of `v` equal
`insert p (sdomFinset G p)`. -/
theorem sdomFinset_eq_insert_of_domTreeEdge {G : CFG V} {p v : V}
    (he : G.DomTreeEdge p v) :
    G.sdomFinset v = insert p (G.sdomFinset p) := by
  have ⟨hv, hpv⟩ := (domTreeEdge_iff G p v).mp he
  ext w
  simp only [mem_sdomFinset_iff, Finset.mem_insert]
  constructor
  · intro hwv
    have hwp : G.Dom w p := hpv.2 w hwv
    by_cases h : w = p
    · exact Or.inl h
    · exact Or.inr ⟨hwp, h⟩
  · rintro (rfl | hwp)
    · exact hpv.1
    · exact sdom_trans hv hwp hpv.1

/-- Every dominator-tree edge strictly increases `domDepth` by exactly `1`. -/
theorem domDepth_of_domTreeEdge {G : CFG V} {p v : V} (he : G.DomTreeEdge p v) :
    G.domDepth v = G.domDepth p + 1 := by
  unfold domDepth
  rw [sdomFinset_eq_insert_of_domTreeEdge he, Finset.card_insert_of_notMem]
  simp [sdom_irrefl]

/-- `G.entry` has dominator-tree depth `0`. -/
@[simp] theorem domDepth_entry (G : CFG V) : G.domDepth G.entry = 0 := by
  unfold domDepth
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  exact not_sdom_entry G u ((mem_sdomFinset_iff G u G.entry).mp hu)

/-- A strict ancestor in the dominator tree strictly dominates its descendant (and the
descendant is reachable). -/
theorem sdom_of_domStrictAncestor {G : CFG V} {u v : V} (h : G.DomStrictAncestor u v) :
    G.Reachable v ∧ G.SDom u v := by
  induction h with
  | single he =>
      have ⟨hv, hid⟩ := (domTreeEdge_iff G _ _).mp he
      exact ⟨hv, hid.1⟩
  | tail _ he ih =>
      have ⟨hw, hid⟩ := (domTreeEdge_iff G _ _).mp he
      exact ⟨hw, sdom_trans hw ih.2 hid.1⟩

/-- Every ancestor in the dominator tree dominates its descendant. -/
theorem dom_of_domAncestor {G : CFG V} {u v : V} (h : G.DomAncestor u v) : G.Dom u v := by
  induction h with
  | refl => exact G.dom_refl u
  | tail _ he ih =>
      have ⟨_, hid⟩ := (domTreeEdge_iff G _ _).mp he
      exact dom_trans ih hid.1.1

/-- **Dominator Tree Theorem (`dom_iff_domAncestor`):** for every reachable vertex `v`,
`G.Dom u v` holds if and only if `u` is an ancestor of `v` in the dominator tree. -/
theorem dom_iff_domAncestor (G : CFG V) {u v : V} (hv : G.Reachable v) :
    G.Dom u v ↔ G.DomAncestor u v := by
  refine ⟨?_, dom_of_domAncestor⟩
  suffices ∀ d, ∀ {v : V}, G.Reachable v → G.domDepth v ≤ d → G.Dom u v → G.DomAncestor u v from
    this (G.domDepth v) hv (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
      intro w hw hd hdom
      by_cases huw : u = w
      · subst huw; exact Relation.ReflTransGen.refl
      · have hu_in : u ∈ G.sdomFinset w := (mem_sdomFinset_iff G u w).mpr ⟨hdom, huw⟩
        have hpos : 0 < G.domDepth w := Finset.card_pos.mpr ⟨u, hu_in⟩
        omega
  | succ k ih =>
      intro w hw hd hdom
      by_cases huw : u = w
      · subst huw; exact Relation.ReflTransGen.refl
      · have hne_entry : w ≠ G.entry := by
          rintro rfl
          exact not_sdom_entry G u ⟨hdom, huw⟩
        obtain ⟨p, hpar, hid⟩ := domParent_isSome_of_reachable_ne_entry G hw hne_entry
        have he : G.DomTreeEdge p w := hpar
        have hp_reach : G.Reachable p := reachable_of_dom hw hid.1.1
        have hdepth : G.domDepth w = G.domDepth p + 1 := domDepth_of_domTreeEdge he
        have hup : G.Dom u p := hid.2 u ⟨hdom, huw⟩
        have hanc : G.DomAncestor u p := ih hp_reach (by omega) hup
        exact Relation.ReflTransGen.tail hanc he

/-- **Strict Dominator Tree Theorem:** for every reachable vertex `v`, `G.SDom u v` holds if and
only if `u` is a strict ancestor of `v` in the dominator tree. -/
theorem sdom_iff_domStrictAncestor (G : CFG V) {u v : V} (hv : G.Reachable v) :
    G.SDom u v ↔ G.DomStrictAncestor u v := by
  constructor
  · rintro ⟨hdom, hne⟩
    have hanc := (dom_iff_domAncestor G hv).mp hdom
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hanc with rfl | ht
    · exact absurd rfl hne
    · exact ht
  · intro ht
    exact (sdom_of_domStrictAncestor ht).2

/-- **Dominator-Tree Branching Lemma:** for every reachable vertex `v`, `u` dominates `v` iff
either `u = v` or some dominator-tree child `c ∈ G.domChildren u` dominates `v`. -/
theorem dom_iff_eq_or_exists_domChild_dom (G : CFG V) {u v : V} (hv : G.Reachable v) :
    G.Dom u v ↔ u = v ∨ ∃ c ∈ G.domChildren u, G.Dom c v := by
  constructor
  · intro hdom
    by_cases heq : u = v
    · exact Or.inl heq
    · right
      have ht : G.DomStrictAncestor u v := (sdom_iff_domStrictAncestor G hv).mp ⟨hdom, heq⟩
      obtain ⟨c, huc, hcv⟩ := Relation.TransGen.head'_iff.mp ht
      exact ⟨c, (mem_domChildren_iff G u c).mpr huc, dom_of_domAncestor hcv⟩
  · rintro (rfl | ⟨c, hc, hcv⟩)
    · exact G.dom_refl u
    · have ⟨_, hid⟩ := (domTreeEdge_iff G u c).mp ((mem_domChildren_iff G u c).mp hc)
      exact dom_trans hid.1.1 hcv

/-- **Dominator-Tree Subtree Disjointness:** distinct children `c₁ ≠ c₂` of `u` in the dominator
tree cannot both dominate the same reachable vertex `v`. -/
theorem not_dom_both_domChildren (G : CFG V) {u c₁ c₂ v : V}
    (hv : G.Reachable v) (hc₁ : c₁ ∈ G.domChildren u) (hc₂ : c₂ ∈ G.domChildren u)
    (hne : c₁ ≠ c₂) (hd₁ : G.Dom c₁ v) (hd₂ : G.Dom c₂ v) : False := by
  have ⟨hc₁_r, hid₁⟩ := (domTreeEdge_iff G u c₁).mp ((mem_domChildren_iff G u c₁).mp hc₁)
  have ⟨hc₂_r, hid₂⟩ := (domTreeEdge_iff G u c₂).mp ((mem_domChildren_iff G u c₂).mp hc₂)
  rcases dom_total_of_dom hv hd₁ hd₂ with h12 | h21
  · have hcu : G.Dom c₁ u := hid₂.2 c₁ ⟨h12, hne⟩
    exact hid₁.1.2 (dom_antisymm hc₁_r hid₁.1.1 hcu)
  · have hcu : G.Dom c₂ u := hid₁.2 c₂ ⟨h21, Ne.symm hne⟩
    exact hid₂.1.2 (dom_antisymm hc₂_r hid₂.1.1 hcu)

/-- Packaged rooted dominator tree of a finite CFG, bundling the root, immediate-dominator parent
map, child sets, and structural invariants (root has no parent, children match parent, acyclic). -/
structure DomTree (V : Type) where
  -- Root vertex of the dominator tree (`G.entry`).
  root : V
  -- Parent pointer (`none` at root and unreachable vertices; `some u` iff `IDom u v`).
  parent : V → Option V
  -- Finite set of dominator-tree children for each vertex.
  children : V → Finset V
  -- The root has no parent.
  parent_root : parent root = none
  -- Children sets agree exactly with the parent map.
  mem_children_iff : ∀ u v, v ∈ children u ↔ parent v = some u
  -- The parent relation is strictly acyclic (no vertex is a strict ancestor of itself).
  acyclic : ∀ u v, Relation.TransGen (fun a b => parent b = some a) u v → u ≠ v

/-- Constructs the canonical **Dominator Tree** `domTree G` of a finite CFG `G`. -/
def domTree (G : CFG V) : DomTree V where
  root := G.entry
  parent := G.domParent
  children := G.domChildren
  parent_root := domParent_entry G
  mem_children_iff := fun u v => mem_domChildren_iff G u v
  acyclic := fun _ _ h => (sdom_of_domStrictAncestor h).2.2

/-- Every vertex dominated by `u` in `G` (and reachable) is an ancestor-descendant pair in
`(domTree G)` and vice versa. -/
theorem domTree_ancestor_iff_dom (G : CFG V) {u v : V} (hv : G.Reachable v) :
    Relation.ReflTransGen (fun a b => (G.domTree).parent b = some a) u v ↔ G.Dom u v :=
  (dom_iff_domAncestor G hv).symm

/-- Every reachable vertex is a descendant of `G.entry` in the dominator tree. -/
theorem domTree_entry_ancestor (G : CFG V) {v : V} (hv : G.Reachable v) :
    G.DomAncestor G.entry v :=
  (dom_iff_domAncestor G hv).mp (G.dom_entry v)

end DominatorTree

end CFG
end PNP.Cytron91DominatorTreeCore
