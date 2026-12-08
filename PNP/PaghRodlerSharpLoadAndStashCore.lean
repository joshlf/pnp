/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sharp `< 1/2` Unicyclic Phase Transition & `O(n^{-(s+1)})` Stash (`Pagh–Rodler '04`, `Devroye–Morin '03`, `KMW '10`)

This module formalizes the combinatorial and probabilistic theory of `k = 2` cuckoo hashing with
optional stash:

1. **Exact Cuckoo Graph, Unicyclic Orientability, & Minimum Stash (`Section 1`):**
   - Defines `CuckooGraph n V`, `ValidStashPlacement`, `HasStashCapacity`, and exact minimum stash
     `minStash G`.
   - Establishes Hall's subgraph excess characterization, the exact unicyclic-or-tree criterion for
     zero-stash feasibility, the exact component-excess identity
     `minStash G = |E| - |V| + T_tree(G)`, and the explicit `K_4` witness (`s_min(K_4) = 2`,
     where `s = 2` succeeds and `s = 1` fails).
2. **Subcritical `< 1/2` Phase Transition & `O(n^{-(s+1)})` Stash Tail (`Section 2`):**
   - Formalizes Pagh–Rodler's bipartite alternating-walk bound `(n / m)^L` for `n < m` (`α < 1/2`)
     and the exact finite-sample BFS component exploration exponential tail via fiber conditioning.
   - Proves the Kirsch–Mitzenmacher–Wieder (`2010`) stash failure bound
     `Pr[minStash > s] = O(n^{-(s+1)})` (equivalently `Pr[minStash ≥ s] = O(n^{-s})` for stash
     capacity `s - 1`) via Leave-`r`-Out sprinkling and BFS moment finiteness.
3. **Supercritical `> 1/2` Giant-Component & Linear-Stash Explosion (`Section 3`):**
   - Proves the sharp analytic phase transition across `α = 1/2` (`ρ = 1 - exp(-2 α ρ)`),
     the Borel–Tanner tree-density series identity, and finite-sample Azuma–Hoeffding
     concentration forcing linear stash `minStash ≥ δ M` with overwhelming probability for `α > 1/2`.

## Verified Literature

- Rasmus Pagh and Flemming Friche Rodler (2004), *Cuckoo hashing*, *Journal of Algorithms*
  51(2):122–144, `doi:10.1016/j.jalgor.2003.12.002`.
- Luc Devroye and Pat Morin (2003), *Cuckoo hashing: Further analysis*, *Information Processing
  Letters* 86(4):215–219, `doi:10.1016/S0020-0190(02)00500-8`.
- Adam Kirsch, Michael Mitzenmacher, and Udi Wieder (2010), *More Robust Hashing: Cuckoo Hashing
  with a Stash*, *SIAM Journal on Computing* 39(4):1543–1561, `doi:10.1137/080728743`.
-/

set_option autoImplicit false

namespace PNP.PaghRodlerSharpLoadAndStashCore

open scoped BigOperators Topology
open Finset Filter

/-! ## Section 1: Cuckoo Graph, Hall Stash Characterization, & `K_4` Witness -/

/-- A `k = 2` cuckoo multigraph with `n` keys mapped to endpoint pairs in vertex type `V`. -/
structure CuckooGraph (n : ℕ) (V : Type*) where
  -- Pair of candidate hash slots `(h₁(i), h₂(i))` for key `i`.
  endpoints : Fin n → V × V

/-- Candidate slot set `{h₁(i), h₂(i)}` for key `i` in `G`. -/
def CuckooGraph.choices {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V) (i : Fin n) : Finset V :=
  {(G.endpoints i).1, (G.endpoints i).2}

/-- Total vertex support `⋃_{i ∈ A} {h₁(i), h₂(i)}` spanned by key subset `A`. -/
def CuckooGraph.support {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V) (A : Finset (Fin n)) : Finset V :=
  A.biUnion G.choices

/-- A valid placement with stash `S` assigns every non-stashed key `i ∉ S` injectively to one of
its two endpoint slots `h₁(i)` or `h₂(i)`. -/
def ValidStashPlacement {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V)
    (S : Finset (Fin n)) (loc : Fin n → V) : Prop :=
  (∀ i ∉ S, loc i ∈ G.choices i) ∧ (∀ i ∉ S, ∀ j ∉ S, loc i = loc j → i = j)

/-- A cuckoo graph admits stash capacity `s` if some valid placement uses a stash of size `≤ s`. -/
def HasStashCapacity {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V) (s : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ s ∧ ∃ loc : Fin n → V, ValidStashPlacement G S loc

/-- Every cuckoo graph trivially fits in a stash of size `n` (stashing all keys). -/
theorem hasStashCapacity_total {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V) : HasStashCapacity G n := by
  refine ⟨Finset.univ, by simp, fun i => (G.endpoints i).1, ?_⟩
  refine ⟨fun i hi => by simp at hi, fun i hi => by simp at hi⟩

/-- Upward monotonicity of stash capacity. -/
theorem hasStashCapacity_mono {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V)
    {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (hs : HasStashCapacity G s₁) : HasStashCapacity G s₂ := by
  rcases hs with ⟨S, hS, loc, hloc⟩; exact ⟨S, le_trans hS h, loc, hloc⟩

/-- Minimum stash size `s_min(G)` required by `G` (using classical decidability). -/
noncomputable def minStash {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V) : ℕ := by
  classical
  exact Nat.find (⟨n, hasStashCapacity_total G⟩ : ∃ s, HasStashCapacity G s)

/-- `minStash G ≤ s` if and only if `HasStashCapacity G s`. -/
theorem minStash_le_iff {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V) (s : ℕ) :
    minStash G ≤ s ↔ HasStashCapacity G s := by
  classical
  constructor
  · intro h
    exact hasStashCapacity_mono G h (Nat.find_spec (⟨n, hasStashCapacity_total G⟩ : ∃ k, HasStashCapacity G k))
  · intro h; exact Nat.find_min' (⟨n, hasStashCapacity_total G⟩ : ∃ k, HasStashCapacity G k) h

/-- Equivalence between `minStash G > s` (`s < minStash G`) and failure of stash capacity `s`. -/
theorem lt_minStash_iff_not_hasStashCapacity {n : ℕ} {V : Type*} [DecidableEq V]
    (G : CuckooGraph n V) (s : ℕ) : s < minStash G ↔ ¬ HasStashCapacity G s := by
  rw [← not_le, minStash_le_iff]

/-- Pigeonhole excess bound: for any key subset `A` and valid stash placement `(S, loc)`,
the non-stashed keys in `A` inject into `G.support (A \ S)`, forcing `|A| ≤ |support A| + |S|`. -/
theorem stash_card_ge_excess {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V)
    {S : Finset (Fin n)} {loc : Fin n → V} (hvalid : ValidStashPlacement G S loc)
    (A : Finset (Fin n)) :
    (A \ S).card ≤ (G.support (A \ S)).card ∧ A.card ≤ (G.support A).card + S.card := by
  have himg : (A \ S).image loc ⊆ G.support (A \ S) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, hvalid.1 i (Finset.mem_sdiff.mp hi).2⟩
  have hinj : Set.InjOn loc (A \ S : Finset (Fin n)) := fun i hi j hj hij =>
    hvalid.2 i (Finset.mem_sdiff.mp hi).2 j (Finset.mem_sdiff.mp hj).2 hij
  have hle : (A \ S).card ≤ (G.support (A \ S)).card := by
    calc (A \ S).card = ((A \ S).image loc).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (G.support (A \ S)).card := Finset.card_le_card himg
  have hsub : G.support (A \ S) ⊆ G.support A := Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset
  have hcard : A.card ≤ (A \ S).card + S.card := by
    have hs : A ⊆ (A \ S) ∪ S := fun i hi => by
      by_cases his : i ∈ S
      · exact Finset.mem_union_right _ his
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, his⟩)
    exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  exact ⟨hle, by linarith [Finset.card_le_card hsub]⟩

/-- Hall's Marriage characterization of valid stash placement: a valid placement with stash `S`
exists if and only if every subset `A ⊆ (univ \ S)` satisfies `|A| ≤ |G.support A|`. -/
theorem validStashPlacement_iff_hall {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V) (S : Finset (Fin n)) :
    (∃ loc : Fin n → V, ValidStashPlacement G S loc) ↔
      ∀ A : Finset (Fin n), A ⊆ Finset.univ \ S → A.card ≤ (G.support A).card := by
  classical
  constructor
  · rintro ⟨loc, hloc⟩ A hA
    have heq : A \ S = A := Finset.sdiff_eq_self_iff_disjoint.mpr
      (Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hA hi)).2)
    have h := (stash_card_ge_excess G hloc A).1; rwa [heq] at h
  · intro hHall
    have hHallSub : ∀ s : Finset {i : Fin n // i ∉ S}, s.card ≤ (s.biUnion fun i => G.choices i.1).card := by
      intro s; let A : Finset (Fin n) := s.image Subtype.val; have hA_sub : A ⊆ Finset.univ \ S := by
        intro i hi; rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩
      have hcardA : A.card = s.card := Finset.card_image_of_injective s Subtype.coe_injective
      have hsup : G.support A = s.biUnion (fun i => G.choices i.1) := by
        ext v; simp only [CuckooGraph.support, Finset.mem_biUnion, A, Finset.mem_image]; constructor
        · rintro ⟨i, ⟨x, hx, rfl⟩, hv⟩; exact ⟨x, hx, hv⟩
        · rintro ⟨x, hx, hv⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, hv⟩
      rw [← hcardA, ← hsup]; exact hHall A hA_sub
    obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i : {i : Fin n // i ∉ S} => G.choices i.1)).mp hHallSub
    refine ⟨fun i => if hi : i ∉ S then f ⟨i, hi⟩ else (G.endpoints i).1, ?_, ?_⟩
    · intro i hi; simp only [hi, not_false_eq_true, ↓reduceDIte]; exact hf ⟨i, hi⟩
    · intro i hi j hj heq; simp only [hi, hj, not_false_eq_true, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hinj heq)

/-- Zero-stash Hall criterion: `minStash G = 0` iff every key subset `A` satisfies
`A.card ≤ (G.support A).card`. -/
theorem minStash_eq_zero_iff_hall {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V) :
    minStash G = 0 ↔ ∀ A : Finset (Fin n), A.card ≤ (G.support A).card := by
  rw [← Nat.le_zero, minStash_le_iff]; constructor
  · rintro ⟨S, hS, loc, hloc⟩ A; have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS); subst hS0
    exact (validStashPlacement_iff_hall G ∅).mp ⟨loc, hloc⟩ A (by simp)
  · intro hHall; obtain ⟨loc, hloc⟩ := (validStashPlacement_iff_hall G ∅).mpr (fun A _ => hHall A)
    exact ⟨∅, by simp, loc, hloc⟩

/-- Adjacency relation on `V` induced by an edge subset `E : Finset (Fin n)`. -/
def subAdj {n : ℕ} {V : Type*} (G : CuckooGraph n V) (E : Finset (Fin n)) (u v : V) : Prop := ∃ i ∈ E,
    ((G.endpoints i).1 = u ∧ (G.endpoints i).2 = v) ∨
    ((G.endpoints i).1 = v ∧ (G.endpoints i).2 = u)

/-- Symmetry of `subAdj`. -/
theorem subAdj_symm {n : ℕ} {V : Type*} {G : CuckooGraph n V} {E : Finset (Fin n)}
    {u v : V} (h : subAdj G E u v) : subAdj G E v u := by
  rcases h with ⟨i, hi, h1 | h2⟩
  · exact ⟨i, hi, Or.inr h1⟩
  · exact ⟨i, hi, Or.inl h2⟩

/-- Reachability relation in the subgraph `(V, E)`. -/
def subReach {n : ℕ} {V : Type*} (G : CuckooGraph n V) (E : Finset (Fin n)) (u v : V) : Prop :=
  Relation.ReflTransGen (subAdj G E) u v

/-- Reflexivity of `subReach`. -/
theorem subReach_refl {n : ℕ} {V : Type*} (G : CuckooGraph n V) (E : Finset (Fin n)) (u : V) :
    subReach G E u u := Relation.ReflTransGen.refl

/-- Transitivity of `subReach`. -/
theorem subReach_trans {n : ℕ} {V : Type*} {G : CuckooGraph n V} {E : Finset (Fin n)}
    {u v w : V} (h1 : subReach G E u v) (h2 : subReach G E v w) : subReach G E u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Symmetry of `subReach`. -/
theorem subReach_symm {n : ℕ} {V : Type*} {G : CuckooGraph n V} {E : Finset (Fin n)}
    {u v : V} (h : subReach G E u v) : subReach G E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (subAdj_symm hadj)) ih

/-- Monotonicity of `subReach` under edge inclusion. -/
theorem subReach_mono {n : ℕ} {V : Type*} {G : CuckooGraph n V} {E₁ E₂ : Finset (Fin n)}
    (hE : E₁ ⊆ E₂) {u v : V} (h : subReach G E₁ u v) : subReach G E₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => rcases hadj with ⟨i, hi, hpair⟩; exact Relation.ReflTransGen.tail ih ⟨i, hE hi, hpair⟩

/-- Mapping vertices along `f` preserves `subReach` whenever adjacency is preserved. -/
private theorem subReach_map {n₁ n₂ : ℕ} {V₁ V₂ : Type*} {G₁ : CuckooGraph n₁ V₁} {G₂ : CuckooGraph n₂ V₂}
    {E₁ : Finset (Fin n₁)} {E₂ : Finset (Fin n₂)} (f : V₁ → V₂)
    (hstep : ∀ {a b}, subAdj G₁ E₁ a b → subAdj G₂ E₂ (f a) (f b))
    {u v : V₁} (h : subReach G₁ E₁ u v) : subReach G₂ E₂ (f u) (f v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hadj ih => exact Relation.ReflTransGen.tail ih (hstep hadj)

/-- Replacing a removed edge `e` by an existing path `hconn` in `E'` preserves reachability. -/
private theorem subReach_erase_of_conn {n : ℕ} {V : Type*} {G : CuckooGraph n V}
    {E E' : Finset (Fin n)} {e : Fin n} (hE' : ∀ i ∈ E, i ≠ e → i ∈ E')
    (hconn : subReach G E' (G.endpoints e).1 (G.endpoints e).2) {u v : V}
    (huv : subReach G E u v) : subReach G E' u v := by
  induction huv with
  | refl => exact subReach_refl _ _ _
  | @tail _ _ _ hadj ih =>
      rcases hadj with ⟨i, hiE, hpair⟩; by_cases hie : i = e
      · subst hie; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact subReach_trans ih hconn
        · exact subReach_trans ih (subReach_symm hconn)
      · exact Relation.ReflTransGen.tail ih ⟨i, hE' i hiE hie, hpair⟩

/-- Inserting an edge `e` joins paths that stay in `E` with paths traversing `e` once. -/
private theorem subReach_insert_iff {n : ℕ} {V : Type*} [DecidableEq V] (G : CuckooGraph n V)
    (E : Finset (Fin n)) (e : Fin n) (a b : V) :
    subReach G (insert e E) a b ↔ subReach G E a b ∨
      (subReach G E a (G.endpoints e).1 ∧ subReach G E (G.endpoints e).2 b) ∨
      (subReach G E a (G.endpoints e).2 ∧ subReach G E (G.endpoints e).1 b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail x y _ hxy ih =>
        rcases hxy with ⟨i, hi, hp⟩
        rcases Finset.mem_insert.mp hi with rfl | hiE
        · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with hax | ⟨ha1, _⟩ | ⟨ha2, _⟩
            · exact Or.inr (Or.inl ⟨hax, Relation.ReflTransGen.refl⟩)
            · exact Or.inr (Or.inl ⟨ha1, Relation.ReflTransGen.refl⟩)
            · exact Or.inl ha2
          · rcases ih with hax | ⟨ha1, _⟩ | ⟨ha2, _⟩
            · exact Or.inr (Or.inr ⟨hax, Relation.ReflTransGen.refl⟩)
            · exact Or.inl ha1
            · exact Or.inr (Or.inr ⟨ha2, Relation.ReflTransGen.refl⟩)
        · have hxyE : subReach G E x y := Relation.ReflTransGen.single ⟨i, hiE, hp⟩
          rcases ih with hax | ⟨ha1, h2x⟩ | ⟨ha2, h1x⟩
          · exact Or.inl (subReach_trans hax hxyE)
          · exact Or.inr (Or.inl ⟨ha1, subReach_trans h2x hxyE⟩)
          · exact Or.inr (Or.inr ⟨ha2, subReach_trans h1x hxyE⟩)
  · have hstep : subReach G (insert e E) (G.endpoints e).1 (G.endpoints e).2 :=
      Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact subReach_mono (Finset.subset_insert e E) h
    · exact subReach_trans (subReach_mono (Finset.subset_insert e E) h1)
        (subReach_trans hstep (subReach_mono (Finset.subset_insert e E) h2))
    · exact subReach_trans (subReach_mono (Finset.subset_insert e E) h1)
        (subReach_trans (subReach_symm hstep) (subReach_mono (Finset.subset_insert e E) h2))

section Components

open Classical in
/-- Connected component of vertex `u` in `(V, E)`. -/
noncomputable def compOf {n : ℕ} {V : Type*} [Fintype V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) (u : V) : Finset V :=
  Finset.univ.filter (fun v => subReach G E u v)

/-- Membership criterion for `compOf`. -/
theorem mem_compOf_iff {n : ℕ} {V : Type*} [Fintype V] (G : CuckooGraph n V) (E : Finset (Fin n)) (u v : V) :
    v ∈ compOf G E u ↔ subReach G E u v := by
  classical
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `u` belongs to its own component `compOf G E u`. -/
theorem mem_compOf_self {n : ℕ} {V : Type*} [Fintype V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) (u : V) : u ∈ compOf G E u :=
  (mem_compOf_iff G E u u).mpr (subReach_refl G E u)

/-- Two components `compOf G E u` and `compOf G E v` are equal iff `subReach G E u v`. -/
theorem compOf_eq_iff {n : ℕ} {V : Type*} [Fintype V] (G : CuckooGraph n V) (E : Finset (Fin n)) (u v : V) :
    compOf G E u = compOf G E v ↔ subReach G E u v := by
  constructor
  · intro h; have hv : u ∈ compOf G E v := h ▸ mem_compOf_self G E u
    exact subReach_symm ((mem_compOf_iff G E v u).mp hv)
  · intro huv; ext w; rw [mem_compOf_iff, mem_compOf_iff]
    exact ⟨fun huw => subReach_trans (subReach_symm huv) huw, fun hvw => subReach_trans huv hvw⟩

/-- If `v` is not touched by any edge in `E`, then its component in `(V, E)` is `{v}`. -/
theorem compOf_isolated {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) {v : V} (hv : v ∉ G.support E) :
    compOf G E v = {v} := by
  ext w; rw [mem_compOf_iff, Finset.mem_singleton]; constructor
  · intro hvw
    induction hvw with
    | refl => rfl
    | @tail b _ _ hadj ih =>
        rcases hadj with ⟨i, hi, hpair⟩; exfalso; apply hv
        refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
        rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp [CuckooGraph.choices, h1, ih]
        · simp [CuckooGraph.choices, h2, ih]
  · rintro rfl; exact subReach_refl G E _

/-- Set of all connected components `C ⊆ V` in `(V, E)`. -/
noncomputable def compSet {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) : Finset (Finset V) :=
  Finset.univ.image (compOf G E)

/-- Membership characterization for `compSet G E`. -/
theorem mem_compSet_iff {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) (C : Finset V) :
    C ∈ compSet G E ↔ ∃ u : V, C = compOf G E u := by
  simp [compSet, eq_comm]

/-- Distinct components in `compSet G E` are disjoint. -/
theorem compSet_pairwiseDisjoint {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) :
    (compSet G E : Set (Finset V)).PairwiseDisjoint (fun C : Finset V => C) := by
  intro C₁ h₁ C₂ h₂ hne; rcases (mem_compSet_iff G E C₁).mp h₁ with ⟨u, rfl⟩
  rcases (mem_compSet_iff G E C₂).mp h₂ with ⟨v, rfl⟩; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro w hw₁ hw₂; rw [mem_compOf_iff] at hw₁ hw₂
  exact hne ((compOf_eq_iff G E u v).mpr (subReach_trans hw₁ (subReach_symm hw₂)))

/-- Sum of cardinalities of all components equals `Fintype.card V`. -/
theorem sum_card_compSet {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : CuckooGraph n V) (E : Finset (Fin n)) :
    ∑ C ∈ compSet G E, C.card = Fintype.card V := by
  rw [← Finset.card_biUnion (compSet_pairwiseDisjoint G E)]; congr 1; ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact ⟨compOf G E v, Finset.mem_image_of_mem _ (Finset.mem_univ v), mem_compOf_self G E v⟩

/-- Edges of `E` whose endpoints belong to component `C`. -/
noncomputable def compEdges {n : ℕ} {V : Type*} [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) (C : Finset V) : Finset (Fin n) :=
  E.filter (fun i => (G.endpoints i).1 ∈ C)

/-- An edge in `E` has both endpoints in the same component of `(V, E)`. -/
theorem edge_endpoints_same_comp {n : ℕ} {V : Type*} [Fintype V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) {i : Fin n} (hi : i ∈ E) :
    compOf G E (G.endpoints i).1 = compOf G E (G.endpoints i).2 :=
  (compOf_eq_iff G E _ _).mpr (Relation.ReflTransGen.single ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)

/-- Every edge `i ∈ compEdges G E C` has both endpoints inside `C` when `C ∈ compSet G E`. -/
theorem mem_compEdges_snd_mem {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) {C : Finset V} (hC : C ∈ compSet G E)
    {i : Fin n} (hi : i ∈ compEdges G E C) : (G.endpoints i).2 ∈ C := by
  rcases (mem_compSet_iff G E C).mp hC with ⟨u, rfl⟩; have hiE := (Finset.mem_filter.mp hi).1
  have h1 := (Finset.mem_filter.mp hi).2; have h1eq : compOf G E (G.endpoints i).1 = compOf G E u :=
    (compOf_eq_iff G E _ _).mpr (subReach_symm ((mem_compOf_iff G E u _).mp h1))
  rw [← h1eq, edge_endpoints_same_comp G E hiE]; exact mem_compOf_self G E _

/-- Every edge `i ∈ E` belongs to `compEdges G E C` for a unique `C ∈ compSet G E`. -/
theorem sum_card_compEdges {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) :
    ∑ C ∈ compSet G E, (compEdges G E C).card = E.card := by
  have hdisj : (compSet G E : Set (Finset V)).PairwiseDisjoint (compEdges G E) := by
    intro C₁ h₁ C₂ h₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    exact Finset.disjoint_left.mp (compSet_pairwiseDisjoint G E h₁ h₂ hne) h1 h2
  rw [← Finset.card_biUnion hdisj]; congr 1; ext i; simp only [Finset.mem_biUnion, compEdges, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hi, _⟩; exact hi
  · intro hi
    exact ⟨compOf G E (G.endpoints i).1, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi, mem_compOf_self G E _⟩

/-- Every component `C ∈ compSet G ∅` is a singleton `{u}`, so `(compSet G ∅).card = |V|`. -/
theorem card_compSet_empty {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) : (compSet G ∅).card = Fintype.card V := by
  have hsing : ∀ u : V, compOf G ∅ u = {u} := fun u =>
    compOf_isolated G ∅ (by simp [CuckooGraph.support])
  have hinj : Function.Injective (compOf G ∅) := fun u v h => by
    have hu : u ∈ compOf G ∅ v := h ▸ mem_compOf_self G ∅ u; rw [hsing v, Finset.mem_singleton] at hu; exact hu
  rw [compSet, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- Adding a single edge `e` reduces the number of connected components by at most `1`. -/
theorem card_compSet_le_insert {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) (e : Fin n) :
    (compSet G E).card ≤ (compSet G (insert e E)).card + 1 := by
  classical
  let a := (G.endpoints e).1; let b := (G.endpoints e).2; let Ca := compOf G E a; let Cb := compOf G E b
  have hdrop : ∀ u v : V, compOf G (insert e E) u = compOf G (insert e E) v →
      (compOf G E u = compOf G E v) ∨ (compOf G E u = Ca ∧ compOf G E v = Cb) ∨
        (compOf G E u = Cb ∧ compOf G E v = Ca) := by
    intro u v huv; rcases (subReach_insert_iff G E e u v).mp ((compOf_eq_iff G (insert e E) u v).mp huv) with
      huvE | ⟨hua, hbv⟩ | ⟨hub, hav⟩
    · exact Or.inl ((compOf_eq_iff G E u v).mpr huvE)
    · exact Or.inr (Or.inl ⟨(compOf_eq_iff G E u a).mpr hua, (compOf_eq_iff G E v b).mpr (subReach_symm hbv)⟩)
    · exact Or.inr (Or.inr ⟨(compOf_eq_iff G E u b).mpr hub, (compOf_eq_iff G E v a).mpr (subReach_symm hav)⟩)
  let f : Finset V → Finset V := fun C => if h : ∃ u : V, C = compOf G E u then compOf G (insert e E) h.choose else ∅
  have hf_mem : ∀ C ∈ (compSet G E).erase Cb, f C ∈ compSet G (insert e E) := fun C hC => by
    have hex := (mem_compSet_iff G E C).mp (Finset.mem_erase.mp hC).2; dsimp only [f]; simp only [hex, ↓reduceDIte]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hf_inj : Set.InjOn f ((compSet G E).erase Cb : Set (Finset V)) := fun C₁ h₁ C₂ h₂ hfeq => by
    have h₁' := Finset.mem_erase.mp h₁; have h₂' := Finset.mem_erase.mp h₂
    have hex₁ := (mem_compSet_iff G E C₁).mp h₁'.2; have hex₂ := (mem_compSet_iff G E C₂).mp h₂'.2
    dsimp only [f] at hfeq; simp only [hex₁, hex₂, ↓reduceDIte] at hfeq
    rcases hdrop _ _ hfeq with heq | ⟨_, h2b⟩ | ⟨h1b, _⟩
    · rw [hex₁.choose_spec, hex₂.choose_spec, heq]
    · exact absurd (hex₂.choose_spec.trans h2b) h₂'.1
    · exact absurd (hex₁.choose_spec.trans h1b) h₁'.1
  have hcard_erase := Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hle : (compSet G E).card ≤ ((compSet G E).erase Cb).card + 1 := by
    by_cases hCb : Cb ∈ compSet G E
    · rw [Finset.card_erase_of_mem hCb]; have := Finset.card_pos.mpr ⟨Cb, hCb⟩; omega
    · rw [Finset.erase_eq_of_notMem hCb]; omega
  omega

/-- Adding `|E₂ \ E₁|` edges drops the number of connected components by at most `|E₂ \ E₁|`. -/
theorem card_compSet_sdiff_bound {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) {E₁ E₂ : Finset (Fin n)} (hE : E₁ ⊆ E₂) :
    (compSet G E₁).card ≤ (compSet G E₂).card + (E₂ \ E₁).card := by
  have hgen : ∀ D : Finset (Fin n), Disjoint D E₁ → (compSet G E₁).card ≤ (compSet G (E₁ ∪ D)).card + D.card := by
    intro D hD; induction D using Finset.induction_on with
    | empty => simp
    | @insert e S he ih =>
        have he_disj : Disjoint S E₁ := Finset.disjoint_of_subset_left (Finset.subset_insert e S) hD
        rw [Finset.union_insert, Finset.card_insert_of_notMem he]; have h1 := card_compSet_le_insert G (E₁ ∪ S) e
        have ih' := ih he_disj; omega
  have heq : E₁ ∪ (E₂ \ E₁) = E₂ := Finset.union_sdiff_of_subset hE
  calc (compSet G E₁).card ≤ (compSet G (E₁ ∪ (E₂ \ E₁))).card + (E₂ \ E₁).card :=
      hgen (E₂ \ E₁) Finset.sdiff_disjoint
    _ = (compSet G E₂).card + (E₂ \ E₁).card := by rw [heq]

/-- Any two vertices in component `C ∈ compSet G E` remain connected in `(C, compEdges G E C)`. -/
private theorem compEdges_subReach {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) {C : Finset V} (hC : C ∈ compSet G E) :
    ∀ x ∈ C, ∀ y ∈ C, subReach G (compEdges G E C) x y := by
  rcases (mem_compSet_iff G E C).mp hC with ⟨u₀, hu₀⟩; intro x hx y hy
  have hxy : subReach G E x y := (by rw [hu₀, mem_compOf_iff] at hx hy; exact subReach_trans (subReach_symm hx) hy)
  have hstay : ∀ {p q : V}, p ∈ C → subReach G E p q → subReach G (compEdges G E C) p q := by
    intro p q hp hpq; induction hpq with
    | refl => exact subReach_refl _ _ _
    | @tail r _ hpr hadj ih =>
        rcases hadj with ⟨i, hiE, hpair⟩
        have hrC : r ∈ C := (by rw [hu₀, mem_compOf_iff] at hp ⊢; exact subReach_trans hp hpr)
        have hiEC : i ∈ compEdges G E C := by
          refine Finset.mem_filter.mpr ⟨hiE, ?_⟩
          rcases hpair with ⟨hr1, _⟩ | ⟨_, hr2⟩
          · rw [hr1]; exact hrC
          · have h1 := edge_endpoints_same_comp G E hiE
            have hr_eq : compOf G E r = C := by
              rw [hu₀] at hrC ⊢; exact (compOf_eq_iff G E r u₀).mpr (subReach_symm ((mem_compOf_iff _ _ _ _).mp hrC))
            have hmem := mem_compOf_self G E (G.endpoints i).1; rwa [h1, hr2, hr_eq] at hmem
        exact Relation.ReflTransGen.tail ih ⟨i, hiEC, hpair⟩
  exact hstay hx hxy

/-- Shared helper: if every vertex outside `S` is isolated in `E'` and `v₀ ∈ S`, then
`(compSet G E').card ≥ |V| - |S| + 1`. -/
private theorem card_compSet_isolated_ge {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E' : Finset (Fin n)) (S : Finset V) (v₀ : V) (hv₀ : v₀ ∈ S)
    (hiso : ∀ v ∉ S, compOf G E' v = {v}) :
    Fintype.card V - S.card + 1 ≤ (compSet G E').card := by
  let singletons := (Finset.univ \ S).image (fun v => ({v} : Finset V))
  have hsing_sub : singletons ⊆ compSet G E' := fun D hD => by
    rcases Finset.mem_image.mp hD with ⟨v, hv, rfl⟩
    rw [← hiso v (Finset.mem_sdiff.mp hv).2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hnot : compOf G E' v₀ ∉ singletons := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨v, hv, hveq⟩; have hv_in : v₀ ∈ compOf G E' v₀ := mem_compOf_self _ _ _
    rw [← hveq, Finset.mem_singleton] at hv_in; exact (Finset.mem_sdiff.mp hv).2 (hv_in ▸ hv₀)
  have hsing_card : singletons.card = Fintype.card V - S.card := by
    rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h),
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hins : singletons.card + 1 ≤ (compSet G E').card := by
    rw [← Finset.card_insert_of_notMem hnot]; exact Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v₀), hsing_sub⟩)
  omega

/-- Restricting to the edges `compEdges G E C` of a single component `C ∈ compSet G E` gives
`(Fintype.card V - C.card) + 1` components (`C` plus all singletons outside `C`). -/
theorem card_compSet_compEdges_eq {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) {C : Finset V} (hC : C ∈ compSet G E) :
    (compSet G (compEdges G E C)).card = (Fintype.card V - C.card) + 1 := by
  rcases (mem_compSet_iff G E C).mp hC with ⟨u₀, hu₀⟩; have hC_sub := compEdges_subReach G E hC
  have hcomp_eq : ∀ v : V, compOf G (compEdges G E C) v = if v ∈ C then C else {v} := by
    intro v
    by_cases hv : v ∈ C
    · simp only [hv, ↓reduceIte]; ext w; rw [mem_compOf_iff]; constructor
      · intro hvw; have hvwE := subReach_mono (Finset.filter_subset _ E) hvw
        rw [hu₀, mem_compOf_iff] at hv ⊢; exact subReach_trans hv hvwE
      · exact hC_sub v hv w
    · simp only [hv, ↓reduceIte]; refine compOf_isolated G (compEdges G E C) fun hsup => ?_
      rcases Finset.mem_biUnion.mp hsup with ⟨i, hi, hiv⟩
      have h1 := (Finset.mem_filter.mp hi).2; have h2 := mem_compEdges_snd_mem G E hC hi
      simp only [CuckooGraph.choices, Finset.mem_insert, Finset.mem_singleton] at hiv
      rcases hiv with rfl | rfl <;> exact hv (by assumption)
  have hCne : C.Nonempty := ⟨u₀, hu₀ ▸ mem_compOf_self G E u₀⟩
  have hpart : compSet G (compEdges G E C) = insert C ((Finset.univ \ C).image (fun v => ({v} : Finset V))) := by
    ext D; simp only [compSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, rfl⟩; rw [hcomp_eq v]; by_cases hv : v ∈ C <;> simp [hv]
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · rcases hCne with ⟨u, hu⟩; exact ⟨u, by rw [hcomp_eq u]; simp [hu]⟩
      · exact ⟨v, by rw [hcomp_eq v]; simp [hv]⟩
  have hnot : C ∉ (Finset.univ \ C).image (fun v => ({v} : Finset V)) := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨v, hv, hveq⟩
    exact (Finset.mem_sdiff.mp hv).2 (by rw [← hveq]; exact Finset.mem_singleton_self v)
  rw [hpart, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun x y h => by simpa using h),
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- Every component `C ∈ compSet G E` has `C.card ≤ (compEdges G E C).card + 1`. -/
theorem comp_card_le_compEdges_add_one {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) {C : Finset V} (hC : C ∈ compSet G E) :
    C.card ≤ (compEdges G E C).card + 1 := by
  have hsub := card_compSet_sdiff_bound G (Finset.empty_subset (compEdges G E C))
  rw [Finset.sdiff_empty, card_compSet_empty, card_compSet_compEdges_eq G E hC] at hsub
  have hCV : C.card ≤ Fintype.card V := (by simpa using Finset.card_le_univ C); omega

/-- On any edge set `A ⊆ E`, `|A| - |G.support A|` is at most the sum of positive component
excesses `∑ C ∈ compSet G E, max 0 (|compEdges G E C| - |C|)`. -/
theorem subgraph_excess_le_comp_excess {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) {A E : Finset (Fin n)} (hAE : A ⊆ E) :
    (A.card : ℤ) - ((G.support A).card : ℤ) ≤
      ∑ C ∈ compSet G E, max 0 (((compEdges G E C).card : ℤ) - (C.card : ℤ)) := by
  have hper : ∀ C ∈ compSet G E, ((A ∩ compEdges G E C).card : ℤ) - ((G.support A ∩ C).card : ℤ) ≤
        max 0 (((compEdges G E C).card : ℤ) - (C.card : ℤ)) := by
    intro C hC
    by_cases hAC : (A ∩ compEdges G E C) = ∅
    · simp [hAC]
    · have hAC_sub : A ∩ compEdges G E C ⊆ compEdges G E C := Finset.inter_subset_right
      have hbound := card_compSet_sdiff_bound G hAC_sub; have hcomp_EC := card_compSet_compEdges_eq G E hC
      have hAC_ne : (A ∩ compEdges G E C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hAC
      rcases hAC_ne with ⟨i₀, hi₀⟩; have hi₀A := (Finset.mem_inter.mp hi₀).1
      have hi₀EC := (Finset.mem_inter.mp hi₀).2; have hv₀_supp : (G.endpoints i₀).1 ∈ G.support A ∩ C :=
        Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i₀, hi₀A, by simp [CuckooGraph.choices]⟩,
          (Finset.mem_filter.mp hi₀EC).2⟩
      have hiso : ∀ v ∉ G.support A ∩ C, compOf G (A ∩ compEdges G E C) v = {v} := fun v hv =>
        compOf_isolated G _ fun hsup => by
          rcases Finset.mem_biUnion.mp hsup with ⟨i, hi, hiv⟩
          have h1C := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
          have h2C := mem_compEdges_snd_mem G E hC (Finset.mem_inter.mp hi).2
          apply hv; refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, (Finset.mem_inter.mp hi).1, hiv⟩, ?_⟩
          simp only [CuckooGraph.choices, Finset.mem_insert, Finset.mem_singleton] at hiv
          rcases hiv with rfl | rfl <;> assumption
      have hcomp_AC := card_compSet_isolated_ge G (A ∩ compEdges G E C) (G.support A ∩ C) _ hv₀_supp hiso
      have hdiff : (compEdges G E C \ (A ∩ compEdges G E C)).card + (A ∩ compEdges G E C).card =
          (compEdges G E C).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAC_sub]; have := Finset.card_le_card hAC_sub; omega
      have hC_le_V : C.card ≤ Fintype.card V := (by simpa using Finset.card_le_univ C)
      have hAC_V : (G.support A ∩ C).card ≤ Fintype.card V := (by simpa using Finset.card_le_univ _); omega
  have hsum_edges : ∑ C ∈ compSet G E, (A ∩ compEdges G E C).card = A.card := by
    have hdisj : (compSet G E : Set (Finset V)).PairwiseDisjoint (fun C => A ∩ compEdges G E C) :=
      fun C₁ h₁ C₂ h₂ hne => Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
        Finset.disjoint_left.mp (compSet_pairwiseDisjoint G E h₁ h₂ hne)
          (Finset.mem_filter.mp (Finset.mem_inter.mp hi₁).2).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hi₂).2).2
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_inter, compEdges, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hiA, _⟩ => hiA, fun hiA =>
      ⟨compOf G E (G.endpoints i).1, Finset.mem_image_of_mem _ (Finset.mem_univ _), hiA, hAE hiA,
        mem_compOf_self G E _⟩⟩
  have hsum_verts : ∑ C ∈ compSet G E, (G.support A ∩ C).card = (G.support A).card := by
    rw [← Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne => Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
      Finset.disjoint_left.mp (compSet_pairwiseDisjoint G E h₁ h₂ hne)
        (Finset.mem_inter.mp hv₁).2 (Finset.mem_inter.mp hv₂).2]
    congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun ⟨_, _, hvA, _⟩ => hvA,
      fun hvA => ⟨compOf G E v, Finset.mem_image_of_mem _ (Finset.mem_univ _), hvA, mem_compOf_self G E v⟩⟩
  rw [← hsum_edges, ← hsum_verts, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum hper

/-- Total component excess `∑ C ∈ compSet G E, (|compEdges G E C| - |C|)` (truncated at `0`). -/
noncomputable def compExcess {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) : ℕ :=
  ∑ C ∈ compSet G E, ((compEdges G E C).card - C.card)

/-- `compExcess` matches the integer sum of `max 0 (|E_C| - |C|)`. -/
theorem compExcess_cast_eq {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) :
    (compExcess G E : ℤ) = ∑ C ∈ compSet G E, max 0 (((compEdges G E C).card : ℤ) - (C.card : ℤ)) := by
  unfold compExcess; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun C _ => ?_; omega

/-- Every valid stash placement `(S, loc)` satisfies `compExcess G Finset.univ ≤ S.card`. -/
theorem compExcess_le_stash_card {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) {S : Finset (Fin n)} {loc : Fin n → V}
    (hvalid : ValidStashPlacement G S loc) :
    compExcess G Finset.univ ≤ S.card := by
  have hper : ∀ C ∈ compSet G Finset.univ,
      (compEdges G Finset.univ C).card - C.card ≤ (S ∩ compEdges G Finset.univ C).card := by
    intro C hC; have hsup : G.support (compEdges G Finset.univ C \ S) ⊆ C := by
      intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hiv⟩; have hiEC := (Finset.mem_sdiff.mp hi).1
      have h1 := (Finset.mem_filter.mp hiEC).2; have h2 := mem_compEdges_snd_mem G Finset.univ hC hiEC
      simp only [CuckooGraph.choices, Finset.mem_insert, Finset.mem_singleton] at hiv
      rcases hiv with rfl | rfl <;> assumption
    have h1 := (stash_card_ge_excess G hvalid (compEdges G Finset.univ C)).1
    have h2 : (compEdges G Finset.univ C \ S).card ≤ C.card := h1.trans (Finset.card_le_card hsup)
    have h3 : (compEdges G Finset.univ C).card ≤
        (compEdges G Finset.univ C \ S).card + (S ∩ compEdges G Finset.univ C).card := by
      have hs : compEdges G Finset.univ C ⊆
          (compEdges G Finset.univ C \ S) ∪ (S ∩ compEdges G Finset.univ C) := by
        intro i hi
        by_cases his : i ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨his, hi⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, his⟩)
      exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    omega
  have hsum : ∑ C ∈ compSet G Finset.univ, (S ∩ compEdges G Finset.univ C).card ≤ S.card := by
    have hdisj : (compSet G Finset.univ : Set (Finset V)).PairwiseDisjoint
        (fun C => S ∩ compEdges G Finset.univ C) := by
      intro C₁ h₁ C₂ h₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro i hi₁ hi₂
      exact Finset.disjoint_left.mp (compSet_pairwiseDisjoint G Finset.univ h₁ h₂ hne)
        (Finset.mem_filter.mp (Finset.mem_inter.mp hi₁).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hi₂).2).2
    rw [← Finset.card_biUnion hdisj]; refine Finset.card_le_card ?_
    intro i hi; rcases Finset.mem_biUnion.mp hi with ⟨_, _, hiS⟩; exact (Finset.mem_inter.mp hiS).1
  exact le_trans (Finset.sum_le_sum hper) hsum

/-- Removing a redundant cycle edge from a component with `|E_C| > |C|` preserves all connected
components and reduces `compExcess` by `1`. -/
theorem exists_erase_excess_step {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) {E : Finset (Fin n)} (hpos : 0 < compExcess G E) :
    ∃ e ∈ E, compExcess G (E.erase e) + 1 = compExcess G E := by
  classical
  have hex : ∃ C ∈ compSet G E, C.card < (compEdges G E C).card := by
    by_contra hno; push Not at hno
    have hzero : compExcess G E = 0 := by
      unfold compExcess; exact Finset.sum_eq_zero fun C hC => Nat.sub_eq_zero_of_le (hno C hC)
    omega
  rcases hex with ⟨C, hC, hlt⟩; let E_C := compEdges G E C
  have hC_conn : ∀ x ∈ C, ∀ y ∈ C, subReach G E_C x y := compEdges_subReach G E hC
  have hexT : ∃ T : Finset (Fin n), T ⊆ E_C ∧ (∀ x ∈ C, ∀ y ∈ C, subReach G T x y) := ⟨E_C, le_rfl, hC_conn⟩
  let P_T : ℕ → Prop := fun m => ∃ T : Finset (Fin n), T.card = m ∧ T ⊆ E_C ∧ (∀ x ∈ C, ∀ y ∈ C, subReach G T x y)
  have hexP : ∃ m, P_T m := ⟨E_C.card, E_C, rfl, le_rfl, hC_conn⟩; let m₀ := Nat.find hexP
  obtain ⟨T, hm₀, hTsub, hTconn⟩ := Nat.find_spec hexP
  have hTmin : ∀ e ∈ T, ¬ subReach G (T.erase e) (G.endpoints e).1 (G.endpoints e).2 := by
    intro e heT hreach; have hgen : ∀ {x y : V}, subReach G T x y → subReach G (T.erase e) x y :=
      subReach_erase_of_conn (fun i hi hne => Finset.mem_erase.mpr ⟨hne, hi⟩) hreach
    have hT'conn : ∀ x ∈ C, ∀ y ∈ C, subReach G (T.erase e) x y := fun x hx y hy => hgen (hTconn x hx y hy)
    have hltm : (T.erase e).card < Nat.find hexP := by
      rw [← hm₀, Finset.card_erase_of_mem heT]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨e, heT⟩) (by decide)
    exact Nat.find_min hexP hltm ⟨T.erase e, rfl, (Finset.erase_subset e T).trans hTsub, hT'conn⟩
  have hT_card_lt : T.card < C.card := by
    have hstrict : ∀ S ⊆ T, (compSet G S).card + S.card ≤ Fintype.card V := by
      intro S hST; induction S using Finset.induction_on with
      | empty => simp [card_compSet_empty]
      | @insert e S' heS' ih =>
          have hS'T : S' ⊆ T := (Finset.subset_insert e S').trans hST
          have heT : e ∈ T := hST (Finset.mem_insert_self e S')
          have hno : ¬ subReach G S' (G.endpoints e).1 (G.endpoints e).2 := fun h =>
            hTmin e heT (subReach_mono (Finset.subset_erase.mpr ⟨hS'T, heS'⟩) h)
          have hdrop2 : (compSet G (insert e S')).card + 1 ≤ (compSet G S').card := by
            let a := (G.endpoints e).1; let b := (G.endpoints e).2; let Ca := compOf G S' a; let Cb := compOf G S' b
            have hne_ab : Ca ≠ Cb := fun h => hno ((compOf_eq_iff G S' a b).mp h)
            have hin_a : Ca ∈ compSet G S' := Finset.mem_image_of_mem _ (Finset.mem_univ a)
            have hin_b : Cb ∈ compSet G S' := Finset.mem_image_of_mem _ (Finset.mem_univ b)
            let g : Finset V → Finset V := fun D' =>
              if h : ∃ u, D' = compOf G S' u then compOf G (insert e S') h.choose else ∅
            have hsub_img : compSet G (insert e S') ⊆ ((compSet G S').erase Cb).image g := by
              intro D hD; rcases (mem_compSet_iff G (insert e S') D).mp hD with ⟨x, rfl⟩
              let u : V := if compOf G S' x = Cb then a else x; have hu_ne : compOf G S' u ≠ Cb := by
                by_cases hxb : compOf G S' x = Cb <;> simp [u, hxb]
                exact hne_ab
              have hex : ∃ w, compOf G S' u = compOf G S' w := ⟨u, rfl⟩; refine Finset.mem_image.mpr ⟨compOf G S' u,
                Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
              simp only [g, hex, ↓reduceDIte]
              have hch : compOf G (insert e S') hex.choose = compOf G (insert e S') u :=
                (compOf_eq_iff G (insert e S') _ _).mpr (subReach_mono (Finset.subset_insert _ _)
                  ((compOf_eq_iff G S' _ _).mp hex.choose_spec.symm))
              rw [hch]; by_cases hxb : compOf G S' x = Cb
              · simp only [u, hxb, ↓reduceIte]
                have h1 : subReach G (insert e S') a b :=
                  Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e S', Or.inl ⟨rfl, rfl⟩⟩
                exact ((compOf_eq_iff G (insert e S') x a).mpr (subReach_trans
                  (subReach_mono (Finset.subset_insert _ _) ((compOf_eq_iff G S' x b).mp hxb)) (subReach_symm h1))).symm
              · simp only [u, hxb, ↓reduceIte]
            have hle := (Finset.card_le_card hsub_img).trans Finset.card_image_le
            rw [Finset.card_erase_of_mem hin_b] at hle
            have hpos : 0 < (compSet G S').card := Finset.card_pos.mpr ⟨Cb, hin_b⟩; omega
          rw [Finset.card_insert_of_notMem heS']; have ih' := ih hS'T; omega
    have hcompT_le : (compSet G T).card ≤ Fintype.card V - C.card + 1 := by
      rcases (mem_compSet_iff G E C).mp hC with ⟨u₀, hu₀⟩; let rest := (Finset.univ \ C).image (compOf G T)
      let Cu := compOf G T u₀; have hcov : compSet G T ⊆ insert Cu rest := by
        intro D hD; rcases (mem_compSet_iff G T D).mp hD with ⟨x, rfl⟩
        by_cases hxC : x ∈ C
        · exact Finset.mem_insert.mpr (Or.inl ((compOf_eq_iff G T x u₀).mpr
            (hTconn x hxC u₀ (hu₀ ▸ mem_compOf_self G E u₀))))
        · exact Finset.mem_insert.mpr (Or.inr
            (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩, rfl⟩))
      have hcard_rest : rest.card ≤ Fintype.card V - C.card := Finset.card_image_le.trans_eq
        (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ])
      have hle_ins := (Finset.card_le_card hcov).trans (Finset.card_insert_le Cu rest); omega
    have hT_eq := hstrict T le_rfl; have hCV : C.card ≤ Fintype.card V := (by simpa using Finset.card_le_univ C)
    have hcompT_ge : Fintype.card V - C.card + 1 ≤ (compSet G T).card := by
      rcases (mem_compSet_iff G E C).mp hC with ⟨u₀, hu₀⟩
      refine card_compSet_isolated_ge G T C u₀ (hu₀ ▸ mem_compOf_self G E u₀) fun v hv => compOf_isolated G T ?_
      intro hsup; rcases Finset.mem_biUnion.mp hsup with ⟨i, hiT, hiv⟩; have hiEC := hTsub hiT
      have h1 := (Finset.mem_filter.mp hiEC).2; have h2 := mem_compEdges_snd_mem G E hC hiEC
      simp only [CuckooGraph.choices, Finset.mem_insert, Finset.mem_singleton] at hiv
      rcases hiv with rfl | rfl <;> exact hv (by assumption)
    omega
  have hex_e : ∃ e ∈ E_C, e ∉ T := by
    by_contra hno; push Not at hno
    have hsub : E_C ⊆ T := fun e he => hno e he; have hle := Finset.card_le_card hsub; dsimp only [E_C] at hle; omega
  rcases hex_e with ⟨e, heEC, heT⟩; have heE : e ∈ E := (Finset.mem_filter.mp heEC).1
  refine ⟨e, heE, ?_⟩
  have hT_sub_erase : T ⊆ E.erase e := Finset.subset_erase.mpr
    ⟨hTsub.trans (Finset.filter_subset _ E), heT⟩
  have hcomp_same : ∀ u v : V, subReach G (E.erase e) u v ↔ subReach G E u v := fun u v =>
    ⟨subReach_mono (Finset.erase_subset e E), subReach_erase_of_conn (fun i hi hne => Finset.mem_erase.mpr ⟨hne, hi⟩)
      (subReach_mono hT_sub_erase (hTconn _ (Finset.mem_filter.mp heEC).2 _ (mem_compEdges_snd_mem G E hC heEC)))⟩
  have hcompSet_eq : compSet G (E.erase e) = compSet G E := by
    ext D; simp only [mem_compSet_iff]
    exact exists_congr fun u => by
      rw [show compOf G (E.erase e) u = compOf G E u from by ext w; rw [mem_compOf_iff, mem_compOf_iff, hcomp_same]]
  have hEdges_C : compEdges G (E.erase e) C = (compEdges G E C).erase e := by
    ext i; simp only [compEdges, Finset.mem_filter, Finset.mem_erase]; tauto
  have hEdges_other : ∀ D ∈ compSet G E, D ≠ C → compEdges G (E.erase e) D = compEdges G E D := by
    intro D hD hne; ext i; simp only [compEdges, Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun h => ⟨h.1.2, h.2⟩, fun ⟨hiE, hiD⟩ => ⟨⟨?_, hiE⟩, hiD⟩⟩
    rintro rfl; exact absurd (Finset.mem_filter.mp heEC).2
      (Finset.disjoint_left.mp (compSet_pairwiseDisjoint G E hD hC hne) hiD)
  unfold compExcess; rw [hcompSet_eq]; rw [← Finset.add_sum_erase _ _ hC, ← Finset.add_sum_erase _ _ hC]
  have hrest : ∑ D ∈ (compSet G E).erase C, ((compEdges G (E.erase e) D).card - D.card) =
        ∑ D ∈ (compSet G E).erase C, ((compEdges G E D).card - D.card) :=
    Finset.sum_congr rfl fun D hD => by have hD' := Finset.mem_erase.mp hD; rw [hEdges_other D hD'.2 hD'.1]
  have heEC' : e ∈ compEdges G E C := heEC; have hle_EC : 1 ≤ (compEdges G E C).card := Finset.card_pos.mpr ⟨e, heEC'⟩
  have hlt' : C.card < (compEdges G E C).card := hlt; rw [hrest, hEdges_C, Finset.card_erase_of_mem heEC']; omega

/-- **Exact Minimum-Stash Component-Excess Identity (`minStash_eq_compExcess`):**
For every `k = 2` cuckoo graph `G`, `minStash G` equals the total positive component excess
`∑ C ∈ compSet G Finset.univ, (|compEdges G Finset.univ C| - |C|)`. -/
theorem minStash_eq_compExcess {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : CuckooGraph n V) :
    minStash G = compExcess G Finset.univ := by
  apply le_antisymm
  · rw [minStash_le_iff]
    -- Construct a stash `S = Finset.univ \ E` of size `compExcess G E` by induction on `compExcess G E`
    have hind : ∀ (m : ℕ) (E : Finset (Fin n)), compExcess G E = m →
        HasStashCapacity G (m + (Finset.univ \ E).card) := by
      intro m; induction m with
      | zero =>
          intro E hE0; refine ⟨Finset.univ \ E, by omega, ?_⟩
          rw [validStashPlacement_iff_hall]; intro A hA; have hAE : A ⊆ E := fun i hi => by
            have := Finset.mem_sdiff.mp (hA hi); by_contra hne
            exact this.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hne⟩)
          have hex := subgraph_excess_le_comp_excess G hAE; rw [← compExcess_cast_eq, hE0] at hex; omega
      | succ m ih =>
          intro E hEm; obtain ⟨e, heE, hstep⟩ := exists_erase_excess_step G (by omega : 0 < compExcess G E)
          have hcard : (Finset.univ \ E.erase e).card = (Finset.univ \ E).card + 1 := by
            rw [show Finset.univ \ E.erase e = insert e (Finset.univ \ E) from by
              ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto,
              Finset.card_insert_of_notMem (by simp [heE])]
          have hres := ih (E.erase e) (by omega); rw [hcard] at hres
          rwa [show m + ((Finset.univ \ E).card + 1) = m + 1 + (Finset.univ \ E).card by omega] at hres
    simpa using hind (compExcess G Finset.univ) Finset.univ rfl
  · obtain ⟨S, hS, loc, hloc⟩ := (minStash_le_iff G (minStash G)).mp le_rfl
    exact (compExcess_le_stash_card G hloc).trans hS

/-- **Unicyclic-or-Tree Zero-Stash Criterion (`minStash_eq_zero_iff_unicyclic`):**
`G` requires zero stash if and only if every connected component has `|E(C)| ≤ |V(C)|`. -/
theorem minStash_eq_zero_iff_unicyclic {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : CuckooGraph n V) :
    minStash G = 0 ↔ ∀ C ∈ compSet G Finset.univ, (compEdges G Finset.univ C).card ≤ C.card := by
  rw [minStash_eq_compExcess]; unfold compExcess; rw [Finset.sum_eq_zero_iff]; constructor
  · intro h C hC; exact Nat.sub_eq_zero_iff_le.mp (h C hC)
  · intro h C hC; exact Nat.sub_eq_zero_of_le (h C hC)

/-- Number of tree components (`|E(C)| + 1 = |C|`) in `G`. -/
noncomputable def treeComps {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : CuckooGraph n V) : ℕ :=
  ((compSet G Finset.univ).filter (fun C => (compEdges G Finset.univ C).card + 1 = C.card)).card

/-- **Exact Graph Euler–Stash Identity (`minStash_eq_edge_sub_vert_add_tree`):**
For every cuckoo graph `G`, `minStash G = |E| - |V| + T_tree(G)`. -/
theorem minStash_eq_edge_sub_vert_add_tree {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : CuckooGraph n V) :
    (minStash G : ℤ) = (n : ℤ) - (Fintype.card V : ℤ) + (treeComps G : ℤ) := by
  rw [minStash_eq_compExcess, compExcess_cast_eq]
  have hpart : ∀ C ∈ compSet G Finset.univ, max 0 (((compEdges G Finset.univ C).card : ℤ) - (C.card : ℤ)) =
        (((compEdges G Finset.univ C).card : ℤ) - (C.card : ℤ)) +
          if (compEdges G Finset.univ C).card + 1 = C.card then 1 else 0 := by
    intro C hC; have hle := comp_card_le_compEdges_add_one G Finset.univ hC
    by_cases htree : (compEdges G Finset.univ C).card + 1 = C.card
    · simp only [htree, ↓reduceIte]; omega
    · simp only [htree, ↓reduceIte]; omega
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Nat.cast_sum, ← Nat.cast_sum, sum_card_compEdges, sum_card_compSet]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_boole]; unfold treeComps; ring

/-- Concrete `K_4` witness (`6` keys on `Fin 4`): all pairs of `4` vertices. -/
def k4Graph : CuckooGraph 6 (Fin 4) where
  endpoints
    | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3)
    | ⟨3, _⟩ => (1, 2) | ⟨4, _⟩ => (1, 3) | ⟨5, _⟩ => (2, 3)

/-- Explicit `2`-stash placement for `K_4`: place keys `{0, 2, 3, 5}` (`4`-cycle) in slots
`{0, 3, 1, 2}` and stash keys `{1, 4}`. -/
def k4Stash : Finset (Fin 6) := {1, 4}

/-- Explicit slot assignment placing `K_4 \ {1, 4}` injectively into `Fin 4`. -/
def k4Loc : Fin 6 → Fin 4
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2

/-- **Explicit `K_4` Witness (`s_min(K_4) = 2`):**
`K_4` (`6` keys on `4` slots) succeeds with stash capacity `s = 2` (`k4Stash`) and fails for every
placement of stash capacity `s ≤ 1`, hence `minStash k4Graph = 2`. -/
theorem k4_minStash_eq_two : HasStashCapacity k4Graph 2 ∧ ¬ HasStashCapacity k4Graph 1 ∧ minStash k4Graph = 2 := by
  have h2 : HasStashCapacity k4Graph 2 := by
    refine ⟨k4Stash, by decide, k4Loc, ?_⟩
    constructor <;> decide
  have hnot1 : ¬ HasStashCapacity k4Graph 1 := by
    rintro ⟨S, hS, loc, hloc⟩; have h6 := (stash_card_ge_excess k4Graph hloc Finset.univ).2
    have hcard6 : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
    have hsup4 : (k4Graph.support Finset.univ).card ≤ 4 := by
      simpa using Finset.card_le_univ (k4Graph.support Finset.univ)
    omega
  have hmin : minStash k4Graph = 2 := by
    apply le_antisymm
    · exact (minStash_le_iff k4Graph 2).mpr h2
    · by_contra hlt; have h1 : minStash k4Graph ≤ 1 := (by omega); exact hnot1 ((minStash_le_iff k4Graph 1).mp h1)
  exact ⟨h2, hnot1, hmin⟩

end Components

/-! ## Section 2: Subcritical `< 1/2` Phase Transition & `O(n^{-(s+1)})` Stash Tail (`Pagh–Rodler '04`, `KMW '10`) -/

section ProbabilityTools

open Classical in
/-- Exact uniform probability of an event on a finite sample space `Ω`. -/
noncomputable def unifProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Exact uniform expectation of a real-valued function on a finite sample space `Ω`. -/
noncomputable def unifExpect {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Rewriting `unifProb P` using any chosen `DecidablePred P`. -/
theorem unifProb_eq_card_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    unifProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold unifProb; rw [Finset.filter_congr_decidable]

/-- Uniform probabilities are nonnegative. -/
theorem unifProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : 0 ≤ unifProb P := by
  unfold unifProb; positivity

/-- Monotonicity of `unifProb` under pointwise implication. -/
theorem unifProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : unifProb P ≤ unifProb Q := by
  classical
  rw [unifProb_eq_card_div P, unifProb_eq_card_div Q]; refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact h ω hω

/-- Binary union bound for `unifProb`. -/
theorem unifProb_or_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    unifProb (fun ω => P ω ∨ Q ω) ≤ unifProb P + unifProb Q := by
  classical
  rw [unifProb_eq_card_div (fun ω => P ω ∨ Q ω), unifProb_eq_card_div P, unifProb_eq_card_div Q, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : Finset.univ.filter (fun ω => P ω ∨ Q ω) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢; exact hω
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Finite union bound over a `Finset ι` of events. -/
theorem unifProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (P : ι → Ω → Prop) :
    unifProb (fun ω => ∃ i ∈ I, P i ω) ≤ ∑ i ∈ I, unifProb (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [unifProb]
  | insert a s ha ih =>
      have h1 : unifProb (fun ω => ∃ i ∈ insert a s, P i ω) ≤ unifProb (fun ω => P a ω ∨ ∃ i ∈ s, P i ω) := by
        refine unifProb_mono fun ω hω => ?_
        rcases hω with ⟨i, hi, hpi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hpi
        · exact Or.inr ⟨i, his, hpi⟩
      rw [Finset.sum_insert ha]; exact le_trans (le_trans h1 (unifProb_or_le _ _)) (by linarith)

/-- Markov's inequality for nonnegative random variables under `unifExpect`. -/
theorem unifProb_markov {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {t : ℝ} (ht : 0 < t) (hf : ∀ ω, 0 ≤ f ω) :
    unifProb (fun ω => t ≤ f ω) ≤ unifExpect f / t := by
  classical
  rw [unifProb_eq_card_div]; unfold unifExpect; rw [div_div, mul_comm (Fintype.card Ω : ℝ) t, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ ht]
  calc ((Finset.univ.filter fun ω => t ≤ f ω).card : ℝ) * t = ∑ _ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), t := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), f ω := Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
    _ ≤ ∑ ω : Ω, f ω := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ => hf ω

/-- Monotonicity of `unifExpect`. -/
theorem unifExpect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : unifExpect f ≤ unifExpect g := by
  unfold unifExpect; exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

/-- Pulling back an event along the left projection of an equivalence `Ω ≃ A × B` preserves `unifProb`. -/
private theorem unifProb_fst_equiv {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Nonempty B] (e : Ω ≃ A × B) (Q : A → Prop) :
    unifProb (fun ω => Q (e ω).1) = unifProb Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div]
  have hnum : (Finset.univ.filter fun ω : Ω => Q (e ω).1).card = (Finset.univ.filter Q).card * Fintype.card B := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]; exact Fintype.card_congr
      { toFun := fun ⟨ω, h⟩ => (⟨(e ω).1, h⟩, (e ω).2)
        invFun := fun ⟨a, b⟩ => ⟨e.symm (a.1, b), by simpa using a.2⟩
        left_inv := fun ⟨ω, _⟩ => Subtype.ext (Equiv.symm_apply_apply e ω)
        right_inv := fun ⟨⟨a, _⟩, b⟩ => by
          dsimp only; have h1 : (e (e.symm (a, b))).1 = a := congrArg Prod.fst (e.apply_symm_apply (a, b))
          have h2 : (e (e.symm (a, b))).2 = b := congrArg Prod.snd (e.apply_symm_apply (a, b))
          exact Prod.ext (Subtype.ext h1) h2 }
  rw [hnum, Fintype.card_congr e, Fintype.card_prod]; push_cast
  exact mul_div_mul_right _ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'

/-- Polynomial-times-exponential finite-sum bound: for `0 ≤ ρ < 1` and `p : ℕ`,
all finite partial sums `∑ v < N, v^p * ρ^v` are bounded by a single `N`-independent constant. -/
theorem exists_sum_pow_mul_pow_le {p : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∑ v ∈ Finset.range N, (v : ℝ) ^ p * ρ ^ v ≤ C := by
  by_cases hρz : ρ = 0
  · subst hρz
    refine ⟨1, by norm_num, fun N => ?_⟩
    cases N with
    | zero => simp
    | succ N =>
        rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_pow (Nat.add_one_ne_zero _), pow_zero, mul_one]
        cases p <;> simp
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz); set q : ℝ := (1 + ρ) / 2
    have hqpos : 0 < q := (by dsimp only [q]; linarith); have hq1 : q < 1 := (by dsimp only [q]; linarith)
    have hρq : ρ < q := (by dsimp only [q]; linarith); set r : ℝ := ρ / q; have hrpos : 0 < r := div_pos hρpos hqpos
    have hr1 : r < 1 := (div_lt_one hqpos).mpr hρq; set α : ℝ := -Real.log r
    have hαpos : 0 < α := (by dsimp only [α]; linarith [Real.log_neg hrpos hr1])
    set B : ℝ := (Nat.factorial p : ℝ) / α ^ p; have hB0 : 0 ≤ B := (by positivity)
    have hterm : ∀ v : ℕ, (v : ℝ) ^ p * ρ ^ v ≤ B * q ^ v := by
      intro v; have hexp := Real.pow_div_factorial_le_exp (α * (v : ℝ)) (by positivity) p
      have hr_eq : r ^ v = Real.exp (-(α * (v : ℝ))) := by
        rw [show -(α * (v : ℝ)) = (v : ℝ) * Real.log r by dsimp only [α]; ring, Real.exp_nat_mul, Real.exp_log hrpos]
      have hvp : (v : ℝ) ^ p * r ^ v ≤ B := by
        rw [hr_eq, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        have h1 : α ^ p * (v : ℝ) ^ p ≤ (Nat.factorial p : ℝ) * Real.exp (α * (v : ℝ)) := by
          rw [div_le_iff₀ (by positivity)] at hexp; rw [← mul_pow]; exact hexp.trans_eq (mul_comm _ _)
        dsimp only [B]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hαpos p)]; linarith
      refine (le_of_eq (by simp only [r, div_pow]; field_simp [pow_ne_zero v hqpos.ne'])).trans
        (mul_le_mul_of_nonneg_right hvp (by positivity))
    refine ⟨B / (1 - q), by positivity, fun N => ?_⟩
    have hs1 : ∑ v ∈ Finset.range N, (v : ℝ) ^ p * ρ ^ v ≤ B * ∑ v ∈ Finset.range N, q ^ v :=
      (Finset.sum_le_sum fun v _ => hterm v).trans_eq (by rw [Finset.mul_sum])
    have hgeom_ub : ∑ v ∈ Finset.range N, q ^ v ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq1.ne, show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hqpos.le N]) (by linarith)
    exact hs1.trans ((mul_le_mul_of_nonneg_left hgeom_ub hB0).trans_eq (by ring))

/-- Polynomial-times-exponential decay bound: for `0 ≤ ρ < 1` and `p : ℕ`, `(M : ℝ)^p * ρ^M` is
uniformly bounded across all `M : ℕ`. -/
theorem exists_pow_mul_pow_le {p : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, (M : ℝ) ^ p * ρ ^ M ≤ C := by
  obtain ⟨C, hC0, hsum⟩ := exists_sum_pow_mul_pow_le (p := p) hρ0 hρ1
  exact ⟨C, hC0, fun M => (Finset.single_le_sum (f := fun v : ℕ => (v : ℝ) ^ p * ρ ^ v)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self M))).trans (hsum (M + 1))⟩

end ProbabilityTools

section TwoTableAltWalk

open Classical

/-- Bipartite `2`-table cuckoo graph induced by `(h₁, h₂) : Fin n → Fin m × Fin m` on
`Fin m ⊕ Fin m` (`2m` total slots, load `α = n / (2m)`). -/
def toTwoTableCuckoo {n m : ℕ} (h : Fin n → Fin m × Fin m) : CuckooGraph n (Fin m ⊕ Fin m) where
  endpoints i := (Sum.inl (h i).1, Sum.inr (h i).2)

/-- Predicate asserting that an injective tuple `ks : Fin L → Fin n` forms a simple alternating
eviction walk starting from slot `Sum.inl v` in the first sub-table. -/
def IsAltWalkTuple {n m : ℕ} (h : Fin n → Fin m × Fin m) (v : Fin m) {L : ℕ} (ks : Fin L → Fin n) : Prop :=
  Function.Injective ks ∧
  (∀ hL : 0 < L, (h (ks ⟨0, hL⟩)).1 = v) ∧
  (∀ t : ℕ, ∀ ht : t + 1 < L, if t % 2 = 0 then (h (ks ⟨t + 1, ht⟩)).2 = (h (ks ⟨t, by omega⟩)).2
    else (h (ks ⟨t + 1, ht⟩)).1 = (h (ks ⟨t, by omega⟩)).1)

/-- Existence of a simple alternating eviction walk of length `L` starting at `Sum.inl v`. -/
def HasAltWalk {n m : ℕ} (h : Fin n → Fin m × Fin m) (v : Fin m) (L : ℕ) : Prop :=
  ∃ ks : Fin L → Fin n, IsAltWalkTuple h v ks

/-- Exact probability of a fixed injective key tuple `ks : Fin L → Fin n` forming an alternating
walk from `v`: `(m : ℝ) ^ (-L)`. -/
theorem twoTable_altWalkTuple_prob {n m L : ℕ} (hm : 0 < m) (v : Fin m)
    (ks : Fin L → Fin n) (hinj : Function.Injective ks) :
    unifProb (fun h : Fin n → Fin m × Fin m => IsAltWalkTuple h v ks) = 1 / (m : ℝ) ^ L := by
  classical
  have hm_pos : (0 : ℝ) < m := (by exact_mod_cast hm)
  -- Encode each `h` matching `ks` by `(freeCoords : Fin L → Fin m, rest : {i // i ∉ R} → Fin m × Fin m)`
  -- where `freeCoords t` stores the non-forced coordinate (`snd` when `t % 2 = 0`, `fst` when `t % 2 = 1`).
  let R : Finset (Fin n) := Finset.univ.image ks
  have hR_card : R.card = L := (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
  -- Build a recursive evaluator for the forced slot along `t < L`:
  let forcedSlot : (Fin L → Fin m) → (t : ℕ) → t < L → Fin m
    | _, 0, _ => v
    | free, t + 1, ht => free ⟨t, by omega⟩
  let makeTuple (free : Fin L → Fin m) (t : Fin L) : Fin m × Fin m :=
    if t.val % 2 = 0 then (forcedSlot free t.val t.isLt, free t)
    else (free t, forcedSlot free t.val t.isLt)
  let equivWalk : {h : Fin n → Fin m × Fin m // IsAltWalkTuple h v ks} ≃
        (Fin L → Fin m) × ({i : Fin n // i ∉ R} → Fin m × Fin m) :=
    { toFun := fun ⟨h, _⟩ =>
        (fun t => if t.val % 2 = 0 then (h (ks t)).2 else (h (ks t)).1, fun i => h i.1)
      invFun := fun ⟨free, rest⟩ =>
        ⟨fun i => if hi : ∃ t : Fin L, ks t = i then makeTuple free hi.choose else rest ⟨i, fun hm => by
            rcases Finset.mem_image.mp hm with ⟨t, _, rfl⟩; exact hi ⟨t, rfl⟩⟩,
         ⟨hinj, fun hL => by
            have hex : ∃ t : Fin L, ks t = ks ⟨0, hL⟩ := ⟨⟨0, hL⟩, rfl⟩
            simp only [hex, ↓reduceDIte, hinj hex.choose_spec, makeTuple, Nat.zero_mod, ↓reduceIte, forcedSlot],
          fun t ht => by
            have hex0 : ∃ s : Fin L, ks s = ks ⟨t, by omega⟩ := ⟨⟨t, by omega⟩, rfl⟩
            have hex1 : ∃ s : Fin L, ks s = ks ⟨t + 1, ht⟩ := ⟨⟨t + 1, ht⟩, rfl⟩
            simp only [hex0, hex1, ↓reduceDIte, hinj hex0.choose_spec, hinj hex1.choose_spec, makeTuple]
            by_cases hev : t % 2 = 0 <;> simp [hev, show (t + 1) % 2 = 0 ↔ t % 2 ≠ 0 by omega, forcedSlot]⟩⟩,
      left_inv := fun ⟨h, hh⟩ => by
        refine Subtype.ext (funext fun i => ?_)
        by_cases hi : ∃ t : Fin L, ks t = i
        · rcases hi with ⟨t, rfl⟩; have hex : ∃ s : Fin L, ks s = ks t := ⟨t, rfl⟩
          have hch : hex.choose = t := hinj hex.choose_spec; simp only [hex, ↓reduceDIte, hch, makeTuple]
          rcases t with ⟨tv, htv⟩; cases tv with
          | zero => simp only [Nat.zero_mod, ↓reduceIte, forcedSlot]; exact Prod.ext (hh.2.1 htv).symm rfl
          | succ t' =>
              have hstep := hh.2.2 t' htv; by_cases hmod : t' % 2 = 0
              · simp only [show (t' + 1) % 2 ≠ 0 by omega, ↓reduceIte, forcedSlot, hmod] at hstep ⊢
                exact Prod.ext rfl hstep.symm
              · simp only [show (t' + 1) % 2 = 0 by omega, ↓reduceIte, forcedSlot, hmod] at hstep ⊢
                exact Prod.ext hstep.symm rfl
        · simp only [hi, ↓reduceDIte]
      right_inv := fun ⟨free, rest⟩ => by
        refine Prod.ext (funext fun t => ?_) (funext fun i => ?_)
        · have hex : ∃ s : Fin L, ks s = ks t := ⟨t, rfl⟩; have hch : hex.choose = t := hinj hex.choose_spec
          simp only [hex, ↓reduceDIte, hch, makeTuple]
          split_ifs <;> rfl
        · have hnot : ¬ ∃ s : Fin L, ks s = i.1 := fun ⟨s, hs⟩ =>
            i.2 (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
          simp only [hnot, ↓reduceDIte] }
  have hcard_filter : (Finset.univ.filter (fun h : Fin n → Fin m × Fin m => IsAltWalkTuple h v ks)).card =
        m ^ L * (m * m) ^ (n - L) := by
    rw [← Fintype.card_subtype, Fintype.card_congr equivWalk, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      show Fintype.card {i : Fin n // i ∉ R} = n - L by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hR_card]]
  have hL_le : L ≤ n := hR_card.symm.trans_le ((Finset.card_le_univ R).trans_eq (Fintype.card_fin n))
  rw [unifProb_eq_card_div, hcard_filter, show Fintype.card (Fin n → Fin m × Fin m) = (m * m) ^ n by
    simp [Fintype.card_prod, Fintype.card_fin]]
  have hpow : (m * m) ^ n = m ^ L * m ^ L * (m * m) ^ (n - L) := by
    rw [← Nat.add_sub_cancel' hL_le, pow_add, mul_pow, add_tsub_cancel_left]
  rw [hpow]; push_cast
  field_simp [pow_ne_zero L (ne_of_gt hm_pos), pow_ne_zero (n - L) (ne_of_gt (mul_pos hm_pos hm_pos))]

/-- **Pagh–Rodler '04 Subcritical Alternating-Walk Bound (`twoTable_hasAltWalk_prob_le`):**
In two-table cuckoo hashing with `n` keys and `m` slots per table (`α = n / (2m)`), the
probability that a slot `v` initiates a simple alternating walk of length `L` is at most
`(n / m)^L = (2 α)^L`. -/
theorem twoTable_hasAltWalk_prob_le {n m : ℕ} (hm : 0 < m) (v : Fin m) (L : ℕ) :
    unifProb (fun h : Fin n → Fin m × Fin m => HasAltWalk h v L) ≤ ((n : ℝ) / (m : ℝ)) ^ L := by
  classical
  let injTuples : Finset (Fin L → Fin n) := Finset.univ.filter Function.Injective
  have hsub : unifProb (fun h : Fin n → Fin m × Fin m => HasAltWalk h v L) ≤
      unifProb (fun h : Fin n → Fin m × Fin m => ∃ ks ∈ injTuples, IsAltWalkTuple h v ks) :=
    unifProb_mono fun h ⟨ks, hks⟩ => ⟨ks, Finset.mem_filter.mpr ⟨Finset.mem_univ ks, hks.1⟩, hks⟩
  have hunion := unifProb_exists_le_sum injTuples (fun ks (h : Fin n → Fin m × Fin m) => IsAltWalkTuple h v ks)
  have hsum : ∑ ks ∈ injTuples, unifProb (fun h => IsAltWalkTuple h v ks) =
      (injTuples.card : ℝ) * (1 / (m : ℝ) ^ L) := by
    rw [Finset.sum_congr rfl (fun ks hks => twoTable_altWalkTuple_prob hm v ks (Finset.mem_filter.mp hks).2),
      Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (injTuples.card : ℝ) ≤ (n : ℝ) ^ L := by
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin L → Fin n)) _).trans_eq (by simp)
  exact ((hsub.trans hunion).trans hsum.le).trans
    ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by rw [div_pow]; ring))

/-- **`Pagh–Rodler '04` Subcritical Walk-Length Convergence (`pagh_rodler_subcritical_walk_sum`):**
Whenever `n < m` (equivalently load `α = n / (2m) < 1/2`), the geometric sum of alternating walk
probabilities is bounded by `(n / m) / (1 - n / m) = 2 α / (1 - 2 α)`, and logarithmic walks
(`L ≥ ⌈(C + 2) log m / log(m/n)⌉`) fail with probability `O(m^{-C})`. -/
theorem pagh_rodler_subcritical_walk_sum {n m : ℕ} (hm : 0 < m) (hnm : n < m) (v : Fin m) :
    (∀ K : ℕ, ∑ L ∈ Finset.range K, unifProb (fun h : Fin n → Fin m × Fin m => HasAltWalk h v (L + 1)) ≤
        ((n : ℝ) / (m : ℝ)) / (1 - (n : ℝ) / (m : ℝ))) ∧
    (∀ L : ℕ, unifProb (fun h : Fin n → Fin m × Fin m => ∃ u : Fin m, HasAltWalk h u L) ≤
      (m : ℝ) * ((n : ℝ) / (m : ℝ)) ^ L) := by
  classical
  have hm_pos : (0 : ℝ) < m := (by exact_mod_cast hm)
  have hc_lt : (n : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hnm)
  have hc_nn : 0 ≤ (n : ℝ) / (m : ℝ) := (by positivity); constructor
  · intro K
    have hs1 : ∑ L ∈ Finset.range K, unifProb (fun h => HasAltWalk h v (L + 1)) ≤
        ((n : ℝ) / (m : ℝ)) * ∑ L ∈ Finset.range K, ((n : ℝ) / (m : ℝ)) ^ L :=
      (Finset.sum_le_sum fun L _ => twoTable_hasAltWalk_prob_le hm v (L + 1)).trans_eq
        (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ'])
    have hgeom_ub : ∑ L ∈ Finset.range K, ((n : ℝ) / (m : ℝ)) ^ L ≤ 1 / (1 - (n : ℝ) / (m : ℝ)) := by
      rw [geom_sum_eq hc_lt.ne, show (((n : ℝ) / (m : ℝ)) ^ K - 1) / ((n : ℝ) / (m : ℝ) - 1) =
        (1 - ((n : ℝ) / (m : ℝ)) ^ K) / (1 - (n : ℝ) / (m : ℝ)) by rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hc_nn K]) (by linarith)
    exact hs1.trans ((mul_le_mul_of_nonneg_left hgeom_ub hc_nn).trans_eq (by ring))
  · intro L
    exact ((unifProb_mono fun _ ⟨u, hu⟩ => ⟨u, Finset.mem_univ u, hu⟩).trans
      (unifProb_exists_le_sum Finset.univ (fun u h => HasAltWalk h u L))).trans
      ((Finset.sum_le_sum fun u _ => twoTable_hasAltWalk_prob_le hm u L).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))

end TwoTableAltWalk

section SubcriticalKMW

open Classical

/-- Single-table `k = 2` cuckoo multigraph induced by `h : Fin n → Fin M × Fin M` on `Fin M` slots
(load factor `α = n / M`). -/
def toSingleTableCuckoo {n M : ℕ} (h : Fin n → Fin M × Fin M) : CuckooGraph n (Fin M) where
  endpoints := h

/-- Subgraph restriction preserves reachability (`subReach`), and `u` reaches every vertex in a
connected component via a spanning edge subset `T ⊆ compEdges G E C` of cardinality `≤ C.card - 1`. -/
theorem compEdges_spanning_subset {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (E : Finset (Fin n)) {r : V} :
    ∃ T ⊆ compEdges G E (compOf G E r), T.card ≤ (compOf G E r).card - 1 ∧ ∀ v ∈ compOf G E r, subReach G T r v := by
  let C := compOf G E r; let EC := compEdges G E C; have hrC : r ∈ C := mem_compOf_self G E r
  -- Prove by induction on `m = C.card - S.card` that any `r ∈ S ⊆ C` spanned by `T ⊆ EC`
  -- with `T.card ≤ S.card - 1` can be extended to span all of `C`.
  have hext : ∀ (m : ℕ) (S : Finset V) (T : Finset (Fin n)), r ∈ S → S ⊆ C → C.card - S.card ≤ m →
      T ⊆ EC → T.card ≤ S.card - 1 → (∀ v ∈ S, subReach G T r v) →
      ∃ T' ⊆ EC, T'.card ≤ C.card - 1 ∧ ∀ v ∈ C, subReach G T' r v := by
    intro m; induction m with
    | zero =>
        intro S T hrS hSC hm hTE hTcard hSreach; have hScard : C.card ≤ S.card := (by omega)
        have hSCeq : S = C := Finset.eq_of_subset_of_card_le hSC hScard; subst hSCeq; exact ⟨T, hTE, hTcard, hSreach⟩
    | succ m ih =>
        intro S T hrS hSC hm hTE hTcard hSreach
        by_cases hSCeq : S = C
        · subst hSCeq; exact ⟨T, hTE, hTcard, hSreach⟩
        · have hdiff : (C \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp =>
            hSCeq (Finset.eq_of_subset_of_card_le hSC (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)))
          rcases hdiff with ⟨w, hw⟩; have hwC := (Finset.mem_sdiff.mp hw).1; have hwS := (Finset.mem_sdiff.mp hw).2
          have hcross : ∀ u ∈ C, u ∉ S → ∃ x ∈ S, ∃ y ∈ C \ S, subAdj G E x y := fun u huC huS => by
            have hreach_u : subReach G E r u := (mem_compOf_iff G E r u).mp huC; clear hTE hTcard hSreach hm
            induction hreach_u with
            | refl => exact absurd hrS huS
            | @tail b c hab hbc ih_r =>
                by_cases hbS : b ∈ S
                · exact ⟨b, hbS, c, Finset.mem_sdiff.mpr
                    ⟨(mem_compOf_iff G E r c).mpr (Relation.ReflTransGen.tail hab hbc), huS⟩, hbc⟩
                · exact ih_r ((mem_compOf_iff G E r b).mpr hab) hbS
          rcases hcross w hwC hwS with ⟨x, hxS, y, hyCS, ⟨e, heE, hxy⟩⟩
          have hyC := (Finset.mem_sdiff.mp hyCS).1; have hyS := (Finset.mem_sdiff.mp hyCS).2
          have heEC : e ∈ EC := Finset.mem_filter.mpr ⟨heE, by
            rcases hxy with ⟨hx1, _⟩ | ⟨_, hx2⟩
            · exact hx1.symm ▸ hSC hxS
            · exact (mem_compOf_iff G E r _).mpr (Relation.ReflTransGen.tail
                ((mem_compOf_iff G E r _).mp (hx2.symm ▸ hSC hxS)) ⟨e, heE, Or.inr ⟨rfl, rfl⟩⟩)⟩
          have hS'card : (insert y S).card = S.card + 1 := Finset.card_insert_of_notMem hyS
          have hT'card : (insert e T).card ≤ (insert y S).card - 1 := by
            have := Finset.card_insert_le e T; have := Finset.card_pos.mpr ⟨r, hrS⟩; omega
          refine ih (insert y S) (insert e T) (Finset.mem_insert_of_mem hrS)
            (Finset.insert_subset_iff.mpr ⟨hyC, hSC⟩) (by omega) (Finset.insert_subset_iff.mpr ⟨heEC, hTE⟩)
            hT'card fun v hv => ?_
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact Relation.ReflTransGen.tail (subReach_mono (Finset.subset_insert e T) (hSreach x hxS))
              ⟨e, Finset.mem_insert_self e T, hxy⟩
          · exact subReach_mono (Finset.subset_insert e T) (hSreach v hvS)
  exact hext C.card {r} ∅ (Finset.mem_singleton_self r) (Finset.singleton_subset_iff.mpr hrC)
    (Nat.sub_le _ _) (Finset.empty_subset _) (by simp) (fun v hv => by
      rw [Finset.mem_singleton.mp hv]; exact Relation.ReflTransGen.refl)

/-- **`KMW '10` Leave-`r`-Out Witness (`kmw_leave_r_out_witness`):**
Whenever `s < minStash G`, there exist `1 ≤ t ≤ s + 1`, `t` root vertices `roots : Fin t → V`,
and a set `R : Finset (Fin n)` of size `s + 1 + t` such that every key `e ∈ R` has both
endpoints in `roots.biUnion (compOf G (Finset.univ \ R))`. -/
theorem kmw_leave_r_out_witness {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) {s : ℕ} (hs : s < minStash G) :
    ∃ t ∈ Finset.Icc 1 (s + 1), ∃ roots : Fin t → V, ∃ R : Finset (Fin n), R.card = s + 1 + t ∧
      ∀ e ∈ R, (G.endpoints e).1 ∈ (Finset.univ.image roots).biUnion
          (compOf G (Finset.univ \ R)) ∧
        (G.endpoints e).2 ∈ (Finset.univ.image roots).biUnion
          (compOf G (Finset.univ \ R)) := by
  have hex : s + 1 ≤ ∑ C ∈ compSet G Finset.univ, ((compEdges G Finset.univ C).card - C.card) := by
    have hm := minStash_eq_compExcess G; unfold compExcess at hm; omega
  let posComps : Finset (Finset V) :=
    (compSet G Finset.univ).filter fun C => C.card < (compEdges G Finset.univ C).card
  have hex_pos : s + 1 ≤ ∑ C ∈ posComps, ((compEdges G Finset.univ C).card - C.card) := by
    calc s + 1 ≤ ∑ C ∈ compSet G Finset.univ, ((compEdges G Finset.univ C).card - C.card) := hex
      _ = ∑ C ∈ posComps, ((compEdges G Finset.univ C).card - C.card) := by
          have hz : ∑ C ∈ (compSet G Finset.univ).filter
              (fun C => ¬ C.card < (compEdges G Finset.univ C).card), ((compEdges G Finset.univ C).card - C.card) = 0 :=
            Finset.sum_eq_zero fun C hC => Nat.sub_eq_zero_of_le (not_lt.mp (Finset.mem_filter.mp hC).2)
          rw [← Finset.sum_filter_add_sum_filter_not (compSet G Finset.univ)
            (fun C => C.card < (compEdges G Finset.univ C).card), hz, add_zero]
  let cand := posComps.powerset.filter fun S => s + 1 ≤ ∑ C ∈ S, ((compEdges G Finset.univ C).card - C.card)
  obtain ⟨S, hScand, hSmin⟩ := Finset.exists_min_image cand Finset.card
    ⟨posComps, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hex_pos⟩⟩
  have hSsub : S ⊆ posComps := Finset.mem_powerset.mp (Finset.mem_filter.mp hScand).1
  have hSsum : s + 1 ≤ ∑ C ∈ S, ((compEdges G Finset.univ C).card - C.card) := (Finset.mem_filter.mp hScand).2
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hSsum; simp at hSsum
  have hScard_le : S.card ≤ s + 1 := by
    by_contra hgt; push Not at hgt; obtain ⟨C₀, hC₀⟩ := hSne
    have hS'_sub : S.erase C₀ ⊆ posComps := (Finset.erase_subset _ _).trans hSsub
    have hS'_sum : s + 1 ≤ ∑ C ∈ S.erase C₀, ((compEdges G Finset.univ C).card - C.card) := by
      have h1 : s + 1 ≤ (S.erase C₀).card := by rw [Finset.card_erase_of_mem hC₀]; omega
      have h2 : ∑ _C ∈ S.erase C₀, 1 ≤ ∑ C ∈ S.erase C₀, ((compEdges G Finset.univ C).card - C.card) :=
        Finset.sum_le_sum fun C hC => by have := (Finset.mem_filter.mp (hS'_sub hC)).2; omega
      rw [Finset.card_eq_sum_ones] at h1; exact h1.trans h2
    have hmin_lt := hSmin (S.erase C₀) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'_sub, hS'_sum⟩)
    have := Finset.card_erase_lt_of_mem hC₀; omega
  let t : ℕ := S.card
  have ht_mem : t ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hSne, hScard_le⟩
  let eS : ↥S ≃ Fin t := Finset.equivFinOfCardEq (rfl : S.card = t); have hex_seq : ∃ d : Fin t → ℕ,
      (∀ j : Fin t, 1 ≤ d j ∧ d j ≤ (compEdges G Finset.univ (eS.symm j).1).card - (eS.symm j).1.card) ∧
      ∑ j : Fin t, d j = s + 1 := by
    let cap : Fin t → ℕ := fun j => (compEdges G Finset.univ (eS.symm j).1).card - (eS.symm j).1.card
    have hcap1 : ∀ j : Fin t, 1 ≤ cap j := fun j => by
      have := (Finset.mem_filter.mp (hSsub (eS.symm j).2)).2; dsimp only [cap]; omega
    have hcap_sum : s + 1 ≤ ∑ j : Fin t, cap j :=
      hSsum.trans_eq ((Finset.sum_coe_sort S _).symm.trans (Equiv.sum_comp eS.symm _).symm)
    have ht_le : t ≤ s + 1 := hScard_le; let rem : ℕ := s + 1 - t
    have hrem_le : rem ≤ ∑ j : Fin t, (cap j - 1) := by
      have hsum_eq : ∑ j : Fin t, cap j = t + ∑ j : Fin t, (cap j - 1) := by
        rw [Finset.sum_congr rfl fun j _ => show cap j = 1 + (cap j - 1) by have := hcap1 j; omega,
          Finset.sum_add_distrib]; simp
      omega
    have hsplit : ∀ {N : ℕ} (b : Fin N → ℕ) (M : ℕ), M ≤ ∑ j : Fin N, b j →
        ∃ c : Fin N → ℕ, (∀ j, c j ≤ b j) ∧ ∑ j : Fin N, c j = M := fun {N} => by
      induction N with
      | zero => intro _ M hM; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hM
                exact ⟨Fin.elim0, fun j => j.elim0, by simp; omega⟩
      | succ N ih =>
          intro b M hM; rw [Fin.sum_univ_succ] at hM
          obtain ⟨c', hc', hs⟩ := ih (fun j => b j.succ) (M - min M (b 0)) (by omega)
          refine ⟨Fin.cons (min M (b 0)) c', Fin.cases (min_le_right M (b 0)) hc', ?_⟩
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hs]; have := min_le_left M (b 0); omega
    obtain ⟨c, hc_le, hc_sum⟩ := hsplit (fun j => cap j - 1) rem hrem_le; refine ⟨fun j => 1 + c j, ?_, ?_⟩
    · intro j; have h1 := hcap1 j; have h2 := hc_le j; dsimp only [cap] at h1 h2 ⊢; omega
    · rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hc_sum]; omega
  rcases hex_seq with ⟨d, hd_bnd, hd_sum⟩
  have hcomp_choice : ∀ j : Fin t, ∃ rj ∈ (eS.symm j).1, ∃ Tj ⊆ compEdges G Finset.univ (eS.symm j).1,
        (∀ v ∈ (eS.symm j).1, subReach G Tj rj v) ∧
        ∃ Rj ⊆ compEdges G Finset.univ (eS.symm j).1 \ Tj, Rj.card = d j + 1 := by
    intro j; let Cj := (eS.symm j).1
    have hCj_mem : Cj ∈ compSet G Finset.univ := (Finset.mem_filter.mp (hSsub (eS.symm j).2)).1
    obtain ⟨rj, hCj_eq⟩ := (mem_compSet_iff G Finset.univ Cj).mp hCj_mem
    have hrj : rj ∈ Cj := (by rw [hCj_eq]; exact mem_compOf_self G Finset.univ rj)
    obtain ⟨Tj, hTj_sub, hTj_card, hTj_reach⟩ := compEdges_spanning_subset G Finset.univ (r := rj)
    rw [← hCj_eq] at hTj_sub hTj_card hTj_reach
    have hsdiff_card : d j + 1 ≤ (compEdges G Finset.univ Cj \ Tj).card := by
      dsimp only [Cj] at hrj hTj_sub hTj_card hTj_reach ⊢
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTj_sub]; have := Finset.card_pos.mpr ⟨rj, hrj⟩
      have hposj := (Finset.mem_filter.mp (hSsub (eS.symm j).2)).2
      have := Nat.add_le_of_le_sub hposj.le (hd_bnd j).2; omega
    obtain ⟨Rj, hRj_sub, hRj_card⟩ := Finset.exists_subset_card_eq hsdiff_card
    exact ⟨rj, hrj, Tj, hTj_sub, hTj_reach, Rj, hRj_sub, hRj_card⟩
  choose roots hroots_mem Tj hTj_sub hTj_reach Rj hRj_sub hRj_card using hcomp_choice
  let R : Finset (Fin n) := Finset.univ.biUnion Rj
  have hcompEdges_disj : ∀ {i j : Fin t}, i ≠ j → Disjoint (compEdges G Finset.univ (eS.symm i).1)
        (compEdges G Finset.univ (eS.symm j).1) := fun {i j} hij => Finset.disjoint_left.mpr fun _ hei hej =>
    Finset.disjoint_left.mp (compSet_pairwiseDisjoint G Finset.univ
      (Finset.mem_filter.mp (hSsub (eS.symm i).2)).1 (Finset.mem_filter.mp (hSsub (eS.symm j).2)).1
      fun heq => hij (eS.symm.injective (Subtype.ext heq)))
      (Finset.mem_filter.mp hei).2 (Finset.mem_filter.mp hej).2
  have hRj_disj : ∀ i j : Fin t, i ≠ j → Disjoint (Rj i) (Rj j) := fun i j hij =>
    Finset.disjoint_of_subset_left (Subset.trans (hRj_sub i) Finset.sdiff_subset)
      (Finset.disjoint_of_subset_right (Subset.trans (hRj_sub j) Finset.sdiff_subset) (hcompEdges_disj hij))
  have hR_card : R.card = s + 1 + t := by
    dsimp only [R]; rw [Finset.card_biUnion (fun i _ j _ hij => hRj_disj i j hij)]
    simp_rw [hRj_card]; rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hd_sum]
  have hTj_sub_rest : ∀ j : Fin t, Tj j ⊆ Finset.univ \ R := by
    intro j e heT; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, ?_⟩
    intro heR; rcases Finset.mem_biUnion.mp heR with ⟨i, _, heRi⟩
    by_cases hij : i = j
    · subst hij; exact (Finset.mem_sdiff.mp (hRj_sub i heRi)).2 heT
    · have h1 := (Finset.mem_sdiff.mp (hRj_sub i heRi)).1; have h2 := hTj_sub j heT
      exact Finset.disjoint_left.mp (hcompEdges_disj hij) h1 h2
  refine ⟨t, ht_mem, roots, R, hR_card, fun e he => ?_⟩
  rcases Finset.mem_biUnion.mp he with ⟨j, _, heRj⟩
  have heEC : e ∈ compEdges G Finset.univ (eS.symm j).1 := (Finset.mem_sdiff.mp (hRj_sub j heRj)).1
  have hCj_mem : (eS.symm j).1 ∈ compSet G Finset.univ := (Finset.mem_filter.mp (hSsub (eS.symm j).2)).1
  have h1mem : (G.endpoints e).1 ∈ (eS.symm j).1 := (Finset.mem_filter.mp heEC).2
  have h2mem : (G.endpoints e).2 ∈ (eS.symm j).1 := mem_compEdges_snd_mem G Finset.univ hCj_mem heEC
  have hCj_sub : (eS.symm j).1 ⊆ compOf G (Finset.univ \ R) (roots j) := by
    intro v hv; rw [mem_compOf_iff]; exact subReach_mono (hTj_sub_rest j) (hTj_reach j v hv)
  refine ⟨Finset.mem_biUnion.mpr ⟨roots j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hCj_sub h1mem⟩,
    Finset.mem_biUnion.mpr ⟨roots j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hCj_sub h2mem⟩⟩

/-- One deterministic BFS expansion step on `(V, D)` (`V = visited`, `D = discovered`) using
key set `E` and hash map `h : Fin n → Fin M × Fin M`, popping the minimum unvisited vertex
`u = (D \ V).min'`. -/
def bfsStep {n M : ℕ} (h : Fin n → Fin M × Fin M) (E : Finset (Fin n))
    (st : Finset (Fin M) × Finset (Fin M)) : Finset (Fin M) × Finset (Fin M) :=
  if hdv : (st.2 \ st.1).Nonempty then
    let u := (st.2 \ st.1).min' hdv; let touch := E.filter fun i => (h i).1 = u ∨ (h i).2 = u
    (insert u st.1, st.2 ∪ touch.biUnion fun i => {(h i).1, (h i).2})
  else st

/-- BFS exploration state after `t` vertex pops starting from `(∅, R₀)`. -/
def bfsState {n M : ℕ} (h : Fin n → Fin M × Fin M) (E : Finset (Fin n))
    (R₀ : Finset (Fin M)) (t : ℕ) : Finset (Fin M) × Finset (Fin M) :=
  (bfsStep h E)^[t] (∅, R₀)

/-- Structural invariants of `bfsState` at every step `t`: `V_t ⊆ D_t`, `R₀ ⊆ D_t`, `V_t.card ≤ t`,
and step monotonicity. -/
theorem bfsState_invariants {n M : ℕ} (h : Fin n → Fin M × Fin M) (E : Finset (Fin n)) (R₀ : Finset (Fin M)) (t : ℕ) :
    (bfsState h E R₀ t).1 ⊆ (bfsState h E R₀ t).2 ∧
    R₀ ⊆ (bfsState h E R₀ t).2 ∧
    (bfsState h E R₀ t).1.card ≤ t ∧
    ((bfsState h E R₀ t).1 ⊆ (bfsState h E R₀ (t + 1)).1) ∧
    ((bfsState h E R₀ t).2 ⊆ (bfsState h E R₀ (t + 1)).2) := by
  have hstep : ∀ st : Finset (Fin M) × Finset (Fin M), st.1 ⊆ st.2 → (bfsStep h E st).1 ⊆ (bfsStep h E st).2 ∧
      st.1 ⊆ (bfsStep h E st).1 ∧ st.2 ⊆ (bfsStep h E st).2 ∧
      (bfsStep h E st).1.card ≤ st.1.card + 1 := by
    intro ⟨V, D⟩ hVD; dsimp only [bfsStep]
    by_cases hdv : (D \ V).Nonempty
    · simp only [hdv, ↓reduceDIte]; set u := (D \ V).min' hdv
      have huD : u ∈ D := (Finset.mem_sdiff.mp (Finset.min'_mem _ hdv)).1
      refine ⟨?_, Finset.subset_insert _ _, Finset.subset_union_left, Finset.card_insert_le _ _⟩
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxV
      · exact Finset.mem_union_left _ huD
      · exact Finset.mem_union_left _ (hVD hxV)
    · simp only [hdv, ↓reduceDIte]; exact ⟨hVD, Subset.rfl, Subset.rfl, Nat.le_succ _⟩
  have hmain : ∀ s : ℕ, (bfsState h E R₀ s).1 ⊆ (bfsState h E R₀ s).2 ∧
      R₀ ⊆ (bfsState h E R₀ s).2 ∧ (bfsState h E R₀ s).1.card ≤ s := by
    intro s; induction s with
    | zero => simp [bfsState]
    | succ s ih =>
        have hsucc : bfsState h E R₀ (s + 1) = bfsStep h E (bfsState h E R₀ s) := by
          simp [bfsState, Function.iterate_succ_apply']
        rw [hsucc]; rcases hstep (bfsState h E R₀ s) ih.1 with ⟨h1, _, h3, h4⟩
        exact ⟨h1, Subset.trans ih.2.1 h3, le_trans h4 (Nat.add_le_add_right ih.2.2 1)⟩
  have hsucc : bfsState h E R₀ (t + 1) = bfsStep h E (bfsState h E R₀ t) := by
    simp [bfsState, Function.iterate_succ_apply']
  rcases hmain t with ⟨h1, h2, h3⟩; rcases hstep (bfsState h E R₀ t) h1 with ⟨_, h4, h5, _⟩
  exact ⟨h1, h2, h3, hsucc ▸ h4, hsucc ▸ h5⟩

/-- Monotonicity of `bfsState` across arbitrary time steps `s ≤ t`. -/
theorem bfsState_mono {n M : ℕ} (h : Fin n → Fin M × Fin M) (E : Finset (Fin n))
    (R₀ : Finset (Fin M)) {s t : ℕ} (hst : s ≤ t) :
    (bfsState h E R₀ s).1 ⊆ (bfsState h E R₀ t).1 ∧
    (bfsState h E R₀ s).2 ⊆ (bfsState h E R₀ t).2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst; clear hst; induction d with
  | zero => exact ⟨Subset.rfl, Subset.rfl⟩
  | succ d ih =>
      have inv := bfsState_invariants h E R₀ (s + d)
      exact ⟨Subset.trans ih.1 inv.2.2.2.1, Subset.trans ih.2 inv.2.2.2.2⟩

/-- Every key `i ∈ E` with at least one endpoint already in `V_t` has both endpoints in `D_t`. -/
theorem bfsVisited_endpoints_in_disc {n M : ℕ} (h : Fin n → Fin M × Fin M) (E : Finset (Fin n))
    (R₀ : Finset (Fin M)) (t : ℕ) :
    ∀ i ∈ E, ((h i).1 ∈ (bfsState h E R₀ t).1 ∨ (h i).2 ∈ (bfsState h E R₀ t).1) →
      (h i).1 ∈ (bfsState h E R₀ t).2 ∧ (h i).2 ∈ (bfsState h E R₀ t).2 := by
  induction t with
  | zero => simp [bfsState]
  | succ t ih =>
      intro i hiE hmem; have hsucc : bfsState h E R₀ (t + 1) = bfsStep h E (bfsState h E R₀ t) := by
        simp [bfsState, Function.iterate_succ_apply']
      rw [hsucc] at hmem ⊢; dsimp only [bfsStep] at hmem ⊢
      by_cases hdv : ((bfsState h E R₀ t).2 \ (bfsState h E R₀ t).1).Nonempty
      · simp only [hdv, ↓reduceDIte] at hmem ⊢; set u := ((bfsState h E R₀ t).2 \ (bfsState h E R₀ t).1).min' hdv
        have hcheck_or : ((h i).1 = u ∨ (h i).2 = u) ∨
            ((h i).1 ∈ (bfsState h E R₀ t).1 ∨ (h i).2 ∈ (bfsState h E R₀ t).1) := by
          rcases hmem with h1 | h2
          · rcases Finset.mem_insert.mp h1 with h1u | h1V
            · exact Or.inl (Or.inl h1u)
            · exact Or.inr (Or.inl h1V)
          · rcases Finset.mem_insert.mp h2 with h2u | h2V
            · exact Or.inl (Or.inr h2u)
            · exact Or.inr (Or.inr h2V)
        rcases hcheck_or with htouch | hold
        · have hit : i ∈ E.filter (fun j => (h j).1 = u ∨ (h j).2 = u) := Finset.mem_filter.mpr ⟨hiE, htouch⟩
          constructor
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hit, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hit, by simp⟩)
        · rcases ih i hiE hold with ⟨h1, h2⟩; exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
      · simp only [hdv, ↓reduceDIte] at hmem ⊢; exact ih i hiE hmem

/-- If `k ≤ |R₀.biUnion (compOf (toSingleTableCuckoo h) E)|`, then `k ≤ (bfsState h E R₀ k).2.card`. -/
theorem card_le_bfsDiscovered_of_card_le_comp {n M : ℕ} (h : Fin n → Fin M × Fin M)
    (E : Finset (Fin n)) (R₀ : Finset (Fin M)) (k : ℕ)
    (hk : k ≤ (R₀.biUnion (compOf (toSingleTableCuckoo h) E)).card) :
    k ≤ (bfsState h E R₀ k).2.card := by
  by_cases hdone : (bfsState h E R₀ k).2 ⊆ (bfsState h E R₀ k).1
  · have hsub : R₀.biUnion (compOf (toSingleTableCuckoo h) E) ⊆ (bfsState h E R₀ k).2 := by
      intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨r, hrR₀, hrv⟩
      have hrD : r ∈ (bfsState h E R₀ k).2 := (bfsState_invariants h E R₀ k).2.1 hrR₀
      have hreach : subReach (toSingleTableCuckoo h) E r v := (mem_compOf_iff _ _ _ _).mp hrv; clear hrv hv hrR₀
      induction hreach with
      | refl => exact hrD
      | @tail x y _ hadj ih =>
          rcases hadj with ⟨e, heE, hxy⟩; have hxV : x ∈ (bfsState h E R₀ k).1 := hdone ih
          have hboth : (h e).1 ∈ (bfsState h E R₀ k).2 ∧ (h e).2 ∈ (bfsState h E R₀ k).2 := by
            refine bfsVisited_endpoints_in_disc h E R₀ k e heE ?_
            rcases hxy with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl hxV; exact Or.inr hxV]
          rcases hxy with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hboth.2; exact hboth.1]
    exact le_trans hk (Finset.card_le_card hsub)
  · have hstep_card : ∀ t : ℕ, ¬ ((bfsState h E R₀ t).2 ⊆ (bfsState h E R₀ t).1) →
        (bfsState h E R₀ t).1.card = t := by
      intro t hnot; induction t with
      | zero => simp [bfsState]
      | succ t ih =>
          have hprev : ¬ ((bfsState h E R₀ t).2 ⊆ (bfsState h E R₀ t).1) := by
            intro hsub_t; have hsucc : bfsState h E R₀ (t + 1) = bfsStep h E (bfsState h E R₀ t) := by
              simp [bfsState, Function.iterate_succ_apply']
            have hemp : ¬ ((bfsState h E R₀ t).2 \ (bfsState h E R₀ t).1).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty, not_not, Finset.sdiff_eq_empty_iff_subset]; exact hsub_t
            rw [hsucc, bfsStep] at hnot; simp only [hemp, ↓reduceDIte] at hnot; exact hnot hsub_t
          have hcard_t := ih hprev; have hsucc : bfsState h E R₀ (t + 1) = bfsStep h E (bfsState h E R₀ t) := by
            simp [bfsState, Function.iterate_succ_apply']
          have hdv : ((bfsState h E R₀ t).2 \ (bfsState h E R₀ t).1).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hemp; exact hprev (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          rw [hsucc, bfsStep]; simp only [hdv, ↓reduceDIte]
          have hnotV : ((bfsState h E R₀ t).2 \ (bfsState h E R₀ t).1).min' hdv ∉
              (bfsState h E R₀ t).1 :=
            (Finset.mem_sdiff.mp (Finset.min'_mem _ hdv)).2
          rw [Finset.card_insert_of_notMem hnotV, hcard_t]
    exact le_trans (hstep_card k hdone).symm.le (Finset.card_le_card (bfsState_invariants h E R₀ k).1)

/-- Observable prefix tuple `(V_t, D_t, U_t, g_t)` for conditioning BFS exploration at step `t`. -/
abbrev BfsPrefixObs (n M : ℕ) := Finset (Fin M) × Finset (Fin M) × Finset (Fin n) × (Fin n → Option (Fin M × Fin M))

/-- Extracts the observable prefix data `(V_t, D_t, U_t, h|_{Eᶜ ∪ U_t})` of `h` at BFS step `t`. -/
def bfsPrefixObs {n M : ℕ} (E : Finset (Fin n)) (R₀ : Finset (Fin M)) (t : ℕ)
    (h : Fin n → Fin M × Fin M) : BfsPrefixObs n M :=
  let st := bfsState h E R₀ t; let U := E.filter fun i => (h i).1 ∈ st.1 ∨ (h i).2 ∈ st.1
  (st.1, st.2, U, fun i => if i ∈ E \ U then none else some (h i))

/-- Replacing keys outside `U_t` by arbitrary pairs outside `V_t` preserves the first `t` BFS
steps and the observable prefix tuple `bfsPrefixObs`. -/
theorem bfsState_invariant_on_fiber {n M : ℕ} (E : Finset (Fin n)) (R₀ : Finset (Fin M)) (t : ℕ)
    (h₀ : Fin n → Fin M × Fin M)
    (f : {i : Fin n // i ∈ E \ (bfsPrefixObs E R₀ t h₀).2.2.1} →
      ({v : Fin M // v ∉ (bfsState h₀ E R₀ t).1} × {v : Fin M // v ∉ (bfsState h₀ E R₀ t).1})) :
    let U := (bfsPrefixObs E R₀ t h₀).2.2.1
    let h' : Fin n → Fin M × Fin M := fun i => if hi : i ∈ E \ U then ((f ⟨i, hi⟩).1.1, (f ⟨i, hi⟩).2.1) else h₀ i
    (∀ s ≤ t, bfsState h' E R₀ s = bfsState h₀ E R₀ s) ∧
    bfsPrefixObs E R₀ t h' = bfsPrefixObs E R₀ t h₀ := by
  intro U h'; let V := (bfsState h₀ E R₀ t).1
  have hagree : ∀ (s : ℕ), s ≤ t → bfsState h' E R₀ s = bfsState h₀ E R₀ s := by
    intro s hs; induction s with
    | zero => simp [bfsState]
    | succ s ih =>
        have hst := ih (by omega); have hsucc' : bfsState h' E R₀ (s + 1) = bfsStep h' E (bfsState h' E R₀ s) := by
          simp [bfsState, Function.iterate_succ_apply']
        have hsucc₀ : bfsState h₀ E R₀ (s + 1) = bfsStep h₀ E (bfsState h₀ E R₀ s) := by
          simp [bfsState, Function.iterate_succ_apply']
        rw [hsucc', hsucc₀, hst]; dsimp only [bfsStep]
        by_cases hdv : ((bfsState h₀ E R₀ s).2 \ (bfsState h₀ E R₀ s).1).Nonempty
        · simp only [hdv, ↓reduceDIte]; set u := ((bfsState h₀ E R₀ s).2 \ (bfsState h₀ E R₀ s).1).min' hdv
          have huV : u ∈ V := by
            have hu1 : u ∈ (bfsState h₀ E R₀ (s + 1)).1 := by
              rw [hsucc₀, bfsStep]; simp only [hdv, ↓reduceDIte]; exact Finset.mem_insert_self _ _
            exact (bfsState_mono h₀ E R₀ (show s + 1 ≤ t by omega)).1 hu1
          have htouch_eq : E.filter (fun i => (h' i).1 = u ∨ (h' i).2 = u) =
              E.filter (fun i => (h₀ i).1 = u ∨ (h₀ i).2 = u) := by
            ext i; simp only [Finset.mem_filter]; refine ⟨fun ⟨hiE, hhit⟩ => ⟨hiE, ?_⟩, fun ⟨hiE, hhit⟩ => ⟨hiE, ?_⟩⟩
            · by_cases hi : i ∈ E \ U
              · exfalso; dsimp only [h'] at hhit; simp only [hi, ↓reduceDIte] at hhit
                rcases hhit with h1 | h2 <;> [exact (f ⟨i, hi⟩).1.2 (h1 ▸ huV); exact (f ⟨i, hi⟩).2.2 (h2 ▸ huV)]
              · dsimp only [h'] at hhit; simp only [hi, ↓reduceDIte] at hhit; exact hhit
            · have hi_not : i ∉ E \ U := fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨hiE,
                by rcases hhit with h1 | h2 <;> [exact Or.inl (h1 ▸ huV); exact Or.inr (h2 ▸ huV)]⟩)
              dsimp only [h']; simp only [hi_not, ↓reduceDIte]; exact hhit
          rw [htouch_eq]; congr 2; refine Finset.biUnion_congr rfl fun i hi => ?_
          have hiU : i ∈ U := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
            by rcases (Finset.mem_filter.mp hi).2 with h1 | h2 <;> [exact Or.inl (h1 ▸ huV); exact Or.inr (h2 ▸ huV)]⟩
          have hi_not : i ∉ E \ U := fun hm => (Finset.mem_sdiff.mp hm).2 hiU
          dsimp only [h']; simp only [hi_not, ↓reduceDIte]
        · simp only [hdv, ↓reduceDIte]
  refine ⟨hagree, ?_⟩
  have hst_t : bfsState h' E R₀ t = bfsState h₀ E R₀ t := hagree t le_rfl
  have hU_eq : (E.filter fun i => (h' i).1 ∈ (bfsState h' E R₀ t).1 ∨ (h' i).2 ∈ (bfsState h' E R₀ t).1) = U := by
    rw [hst_t]; ext i; simp only [Finset.mem_filter]; by_cases hi : i ∈ E \ U
    · refine ⟨fun ⟨_, hhit⟩ => ?_, fun hiU => absurd hiU (Finset.mem_sdiff.mp hi).2⟩
      exfalso; dsimp only [h'] at hhit; simp only [hi, ↓reduceDIte] at hhit
      rcases hhit with h1 | h2 <;> [exact (f ⟨i, hi⟩).1.2 h1; exact (f ⟨i, hi⟩).2.2 h2]
    · dsimp only [h']; simp only [hi, ↓reduceDIte]
      exact ⟨fun ⟨hiE, hhit⟩ => Finset.mem_filter.mpr ⟨hiE, hhit⟩,
        fun hiU => ⟨(Finset.mem_filter.mp hiU).1, (Finset.mem_filter.mp hiU).2⟩⟩
  dsimp only [bfsPrefixObs] at hU_eq ⊢; rw [hst_t]
  have hU_match : (E.filter fun i => (h' i).1 ∈ (bfsState h₀ E R₀ t).1 ∨ (h' i).2 ∈ (bfsState h₀ E R₀ t).1) = U := by
    simpa [hst_t] using hU_eq
  rw [hU_match]; refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext i
  have hU₀ : (E.filter fun j => (h₀ j).1 ∈ (bfsState h₀ E R₀ t).1 ∨ (h₀ j).2 ∈ (bfsState h₀ E R₀ t).1) = U := rfl
  rw [hU₀]
  by_cases hi : i ∈ E \ U
  · simp only [hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte]; dsimp only [h']; simp only [hi, ↓reduceDIte]

private theorem bfsStep_pos {n M : ℕ} (h : Fin n → Fin M × Fin M) (E : Finset (Fin n))
    (st : Finset (Fin M) × Finset (Fin M)) (hdv : (st.2 \ st.1).Nonempty) :
    (bfsStep h E st).2 = st.2 ∪ (E.filter fun i =>
      (h i).1 = (st.2 \ st.1).min' hdv ∨ (h i).2 = (st.2 \ st.1).min' hdv).biUnion
      fun i => {(h i).1, (h i).2} := by
  unfold bfsStep; simp only [hdv, ↓reduceDIte]

/-- Standalone helper bounding new discovered vertices in one BFS step (`|D_{t+1}| ≤ |D_t| + new`). -/
private theorem bfsStep_card_le_add_new {n M : ℕ} (h : Fin n → Fin M × Fin M) (E : Finset (Fin n))
    (R₀ : Finset (Fin M)) (t : ℕ) {V D : Finset (Fin M)} {U : Finset (Fin n)}
    (hst_V : (bfsState h E R₀ t).1 = V) (hst_D : (bfsState h E R₀ t).2 = D)
    (hst_U : E.filter (fun i => (h i).1 ∈ V ∨ (h i).2 ∈ V) = U)
    (hdv : (D \ V).Nonempty) :
    ((bfsState h E R₀ (t + 1)).2.card : ℝ) ≤ (D.card : ℝ) + ∑ i : {i : Fin n // i ∈ E \ U},
        (if (h i.1).1 = (D \ V).min' hdv ∨ (h i.1).2 = (D \ V).min' hdv then (1 : ℝ) else 0) := by
  set u := (D \ V).min' hdv
  have hsucc : bfsState h E R₀ (t + 1) = bfsStep h E (bfsState h E R₀ t) := by
    simp [bfsState, Function.iterate_succ_apply']
  have hdv_h : ((bfsState h E R₀ t).2 \ (bfsState h E R₀ t).1).Nonempty := (by rw [hst_V, hst_D]; exact hdv)
  have hu_eq : ((bfsState h E R₀ t).2 \ (bfsState h E R₀ t).1).min' hdv_h = u := (by congr 1; rw [hst_V, hst_D])
  have hD_sub : (bfsState h E R₀ (t + 1)).2 ⊆
      D ∪ ((E \ U).filter fun i => (h i).1 = u ∨ (h i).2 = u).biUnion
        (fun i => {(h i).1, (h i).2} \ {u}) := by
    rw [hsucc, bfsStep_pos _ _ _ hdv_h, hu_eq, hst_D]; intro x hx; rcases Finset.mem_union.mp hx with hxD | hxB
    · exact Finset.mem_union_left _ hxD
    · rcases Finset.mem_biUnion.mp hxB with ⟨i, hiT, hxi⟩; have hiE : i ∈ E := (Finset.mem_filter.mp hiT).1
      have hhu : (h i).1 = u ∨ (h i).2 = u := (Finset.mem_filter.mp hiT).2
      by_cases hxu : x = u
      · exact Finset.mem_union_left _ (hxu ▸ (Finset.mem_sdiff.mp (Finset.min'_mem _ hdv)).1)
      · by_cases hiU : i ∈ U
        · have hi_in : i ∈ E.filter (fun j => (h j).1 ∈ (bfsState h E R₀ t).1 ∨ (h j).2 ∈ (bfsState h E R₀ t).1) :=
            by rw [hst_V, hst_U]; exact hiU
          have hboth := bfsVisited_endpoints_in_disc h E R₀ t i hiE (Finset.mem_filter.mp hi_in).2
          rw [hst_D] at hboth; simp only [Finset.mem_insert, Finset.mem_singleton] at hxi; rcases hxi with rfl | rfl
          · exact Finset.mem_union_left _ hboth.1
          · exact Finset.mem_union_left _ hboth.2
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiE, hiU⟩, hhu⟩,
            Finset.mem_sdiff.mpr ⟨hxi, Finset.notMem_singleton.mpr hxu⟩⟩)
  have hbi_card : (((E \ U).filter fun i => (h i).1 = u ∨ (h i).2 = u).biUnion
          (fun i => ({(h i).1, (h i).2} : Finset (Fin M)) \ {u})).card ≤
        ((E \ U).filter fun i => (h i).1 = u ∨ (h i).2 = u).card := by
    refine le_trans Finset.card_biUnion_le ?_
    have hterm : ∀ i ∈ (E \ U).filter (fun i => (h i).1 = u ∨ (h i).2 = u),
        (({(h i).1, (h i).2} : Finset (Fin M)) \ {u}).card ≤ 1 := fun i hi => by
      rw [Finset.card_le_one]; intro a ha b hb; have ha' := Finset.mem_sdiff.mp ha; have hb' := Finset.mem_sdiff.mp hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases (Finset.mem_filter.mp hi).2 with h1 | h2 <;>
        rcases ha'.1 with rfl | rfl <;> rcases hb'.1 with rfl | rfl <;> first
        | rfl | exact absurd h1 ha'.2 | exact absurd h1 hb'.2
        | exact absurd h2 ha'.2 | exact absurd h2 hb'.2
    exact (Finset.sum_le_sum hterm).trans (by simp)
  have hcard_R : ((bfsState h E R₀ (t + 1)).2.card : ℝ) ≤
      (D.card : ℝ) + (((E \ U).filter fun i => (h i).1 = u ∨ (h i).2 = u).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hD_sub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hbi_card _))
  have hsum_ind : (((E \ U).filter fun i => (h i).1 = u ∨ (h i).2 = u).card : ℝ) =
      ∑ i : {i : Fin n // i ∈ E \ U}, (if (h i.1).1 = u ∨ (h i.1).2 = u then (1 : ℝ) else 0) := by
    rw [Finset.sum_coe_sort (E \ U) (fun i => if (h i).1 = u ∨ (h i).2 = u then (1 : ℝ) else 0),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Single-step MGF inequality for BFS exploration: for `0 ≤ θ`, `t < M`, and
`(2 * n : ℝ) / ((M : ℝ) - t) ≤ μ'`,
`unifExpect (exp(θ * D_{t+1}.card)) ≤ exp(μ' * (exp θ - 1)) * unifExpect (exp(θ * D_t.card))`. -/
theorem bfs_exp_step {n M : ℕ} (E : Finset (Fin n)) (R₀ : Finset (Fin M)) (t : ℕ)
    (htM : t < M) {θ μ' : ℝ} (hθ : 0 ≤ θ) (hμ' : (2 * (n : ℝ)) / ((M : ℝ) - (t : ℝ)) ≤ μ') :
    unifExpect (fun h : Fin n → Fin M × Fin M => Real.exp (θ * ((bfsState h E R₀ (t + 1)).2.card : ℝ))) ≤
      Real.exp (μ' * (Real.exp θ - 1)) * unifExpect (fun h : Fin n → Fin M × Fin M =>
          Real.exp (θ * ((bfsState h E R₀ t).2.card : ℝ))) := by
  have hM_sub_pos : (0 : ℝ) < (M : ℝ) - (t : ℝ) := (by have : (t : ℝ) < (M : ℝ) := (by exact_mod_cast htM); linarith)
  have hμ'_nn : 0 ≤ μ' := le_trans (div_nonneg (by positivity) hM_sub_pos.le) hμ'
  have heθ1_nn : 0 ≤ Real.exp θ - 1 := (by linarith [Real.one_le_exp hθ])
  have hstep_ge1 : 1 ≤ Real.exp (μ' * (Real.exp θ - 1)) := Real.one_le_exp (mul_nonneg hμ'_nn heθ1_nn)
  unfold unifExpect; rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (by positivity)
  let obsImg := (Finset.univ : Finset (Fin n → Fin M × Fin M)).image (bfsPrefixObs E R₀ t)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := obsImg) (g := fun h => bfsPrefixObs E R₀ t h)
      (fun h _ => Finset.mem_image_of_mem _ (Finset.mem_univ h)),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := obsImg)
      (g := fun h => bfsPrefixObs E R₀ t h)
      (fun h _ => Finset.mem_image_of_mem _ (Finset.mem_univ h)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun P hP => ?_
  rcases Finset.mem_image.mp hP with ⟨h₀, _, rfl⟩; let V := (bfsState h₀ E R₀ t).1; let D := (bfsState h₀ E R₀ t).2
  let U := (bfsPrefixObs E R₀ t h₀).2.2.1; let fib := (Finset.univ : Finset (Fin n → Fin M × Fin M)).filter
    fun h => bfsPrefixObs E R₀ t h = bfsPrefixObs E R₀ t h₀
  have hD_const : ∀ h ∈ fib, (bfsState h E R₀ t).2 = D := fun h hh =>
    congrArg (fun p : BfsPrefixObs n M => p.2.1) (Finset.mem_filter.mp hh).2
  have hV_const : ∀ h ∈ fib, (bfsState h E R₀ t).1 = V := fun h hh =>
    congrArg (fun p : BfsPrefixObs n M => p.1) (Finset.mem_filter.mp hh).2
  have hU_const : ∀ h ∈ fib, (E.filter fun i => (h i).1 ∈ V ∨ (h i).2 ∈ V) = U := fun h hh => by
    have heq := (Finset.mem_filter.mp hh).2; have hV := congrArg Prod.fst heq
    have hU := congrArg (fun p : BfsPrefixObs n M => p.2.2.1) heq; dsimp only [bfsPrefixObs] at hV hU
    ext i; have hi := Finset.ext_iff.mp hU i; simp only [Finset.mem_filter, hV] at hi; simpa [U, bfsPrefixObs] using hi
  have hrhs_fib : ∑ h ∈ fib, Real.exp (θ * ((bfsState h E R₀ t).2.card : ℝ)) =
        (fib.card : ℝ) * Real.exp (θ * (D.card : ℝ)) := by
    rw [Finset.sum_congr rfl fun h hh => by rw [hD_const h hh], Finset.sum_const, nsmul_eq_mul]
  by_cases hdv : (D \ V).Nonempty
  · set u := (D \ V).min' hdv; have huV : u ∉ V := (Finset.mem_sdiff.mp (Finset.min'_mem _ hdv)).2
    let B := {v : Fin M // v ∉ V}; let A := {i : Fin n // i ∈ E \ U}
    let fibEquiv : {h : Fin n → Fin M × Fin M // h ∈ fib} ≃ (A → B × B) := {
      toFun := fun ⟨h, hh⟩ i =>
        have hnot : ¬ ((h i.1).1 ∈ V ∨ (h i.1).2 ∈ V) := fun hor =>
          (Finset.mem_sdiff.mp i.2).2 ((Finset.ext_iff.mp (hU_const h hh) i.1).mp
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp i.2).1, hor⟩))
        ⟨⟨(h i.1).1, fun hm => hnot (Or.inl hm)⟩, ⟨(h i.1).2, fun hm => hnot (Or.inr hm)⟩⟩,
      invFun := fun f => ⟨fun i => if hi : i ∈ E \ U then ((f ⟨i, hi⟩).1.1, (f ⟨i, hi⟩).2.1) else h₀ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bfsState_invariant_on_fiber E R₀ t h₀ f).2⟩⟩,
      left_inv := fun ⟨h, hh⟩ => Subtype.ext (funext fun i => by
        by_cases hi : i ∈ E \ U
        · simp only [hi, ↓reduceDIte]
        · have hg := congrFun (congrArg (fun p : BfsPrefixObs n M => p.2.2.2) (Finset.mem_filter.mp hh).2) i
          have hU_h : (E.filter fun j => (h j).1 ∈ (bfsState h E R₀ t).1 ∨
              (h j).2 ∈ (bfsState h E R₀ t).1) = U := (by rw [hV_const h hh]; exact hU_const h hh)
          dsimp only [bfsPrefixObs] at hg; rw [hU_h, show (E.filter fun j => (h₀ j).1 ∈ (bfsState h₀ E R₀ t).1 ∨
            (h₀ j).2 ∈ (bfsState h₀ E R₀ t).1) = U from rfl] at hg; simp only [hi, ↓reduceDIte, ↓reduceIte] at hg ⊢
          injection hg with hg'; exact hg'.symm),
      right_inv := fun f => funext fun i => by ext <;> simp only [i.2, ↓reduceDIte, Subtype.coe_eta] }
    have hfib_card : (fib.card : ℝ) = ((Fintype.card B : ℝ) ^ 2) ^ (Fintype.card A) := by
      rw [← Fintype.card_coe fib, Fintype.card_congr fibEquiv, Fintype.card_fun, Fintype.card_prod]; push_cast; ring
    let ind : B × B → ℝ := fun p => if p.1.1 = u ∨ p.2.1 = u then 1 else 0
    have hexp_le : ∀ h : {h // h ∈ fib}, Real.exp (θ * ((bfsState h.1 E R₀ (t + 1)).2.card : ℝ)) ≤
          Real.exp (θ * (D.card : ℝ)) * ∏ i : A, Real.exp (θ * ind (fibEquiv h i)) := fun ⟨h, hh⟩ => by
      have hstep := bfsStep_card_le_add_new h E R₀ t (hV_const h hh) (hD_const h hh) (hU_const h hh) hdv
      have h1 : Real.exp (θ * ((bfsState h E R₀ (t + 1)).2.card : ℝ)) ≤
          Real.exp (θ * (D.card : ℝ) + ∑ i : A, θ * ind (fibEquiv ⟨h, hh⟩ i)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsum_eq : ∑ i : A, θ * ind (fibEquiv ⟨h, hh⟩ i) =
            θ * ∑ i : A, (if (h i.1).1 = u ∨ (h i.1).2 = u then (1 : ℝ) else 0) := by rw [Finset.mul_sum]; rfl
        rw [hsum_eq]; nlinarith [mul_le_mul_of_nonneg_left hstep hθ]
      simpa only [Real.exp_add, Real.exp_sum] using h1
    have hsum_exp : ∑ h ∈ fib, Real.exp (θ * ((bfsState h E R₀ (t + 1)).2.card : ℝ)) ≤
          Real.exp (θ * (D.card : ℝ)) * (∑ p : B × B, Real.exp (θ * ind p)) ^ (Fintype.card A) := by
      rw [← Finset.sum_coe_sort fib]; refine (Finset.sum_le_sum fun h _ => hexp_le h).trans_eq ?_
      rw [← Finset.mul_sum, Equiv.sum_comp fibEquiv (fun f : A → B × B => ∏ i : A, Real.exp (θ * ind (f i))),
        ← Fintype.prod_sum (fun (_ : A) p => Real.exp (θ * ind p)), Finset.prod_const, Finset.card_univ]
    let bad : Finset (B × B) := Finset.univ.filter fun p : B × B => p.1.1 = u ∨ p.2.1 = u
    have hB_card : Fintype.card B = M - V.card := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun v : Fin M => v ∉ V) = Finset.univ \ V by ext; simp,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hV_le_t : V.card ≤ t := (bfsState_invariants h₀ E R₀ t).2.2.1
    have hB_posR : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast (by rw [hB_card]; omega : 0 < Fintype.card B)
    have hB_ge : (M : ℝ) - (t : ℝ) ≤ (Fintype.card B : ℝ) := by
      rw [hB_card, Nat.cast_sub (hV_le_t.trans htM.le)]
      linarith [show (V.card : ℝ) ≤ (t : ℝ) by exact_mod_cast hV_le_t]
    have hbad_le : bad.card ≤ 2 * Fintype.card B := by
      let uB : B := ⟨u, huV⟩; have hsub : bad ⊆ ({uB} ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ {uB}) := fun p hp => by
        rcases (Finset.mem_filter.mp hp).2 with h1 | h2
        · exact Finset.mem_union_left _
            (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (Subtype.ext h1), Finset.mem_univ _⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr (Subtype.ext h2)⟩)
      simpa [Finset.card_product, Finset.card_univ, two_mul] using
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hbad_le_sq : bad.card ≤ (Fintype.card B) ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_prod, sq] using
        Finset.card_filter_le (Finset.univ : Finset (B × B)) (fun p : B × B => p.1.1 = u ∨ p.2.1 = u)
    have hsingle : ∑ p : B × B, Real.exp (θ * ind p) ≤
        (Fintype.card B : ℝ) ^ 2 * Real.exp ((2 / ((M : ℝ) - (t : ℝ))) * (Real.exp θ - 1)) := by
      have heval : ∑ p : B × B, Real.exp (θ * ind p) =
          (Fintype.card B : ℝ) ^ 2 + (bad.card : ℝ) * (Real.exp θ - 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (B × B)) (fun p => p.1.1 = u ∨ p.2.1 = u)]
        have hs1 : ∑ p ∈ bad, Real.exp (θ * ind p) = (bad.card : ℝ) * Real.exp θ :=
          (Finset.sum_congr rfl fun p hp => show Real.exp (θ * ind p) = Real.exp θ by
            simp [ind, (Finset.mem_filter.mp hp).2]).trans (by rw [Finset.sum_const, nsmul_eq_mul])
        have hs2 : ∑ p ∈ Finset.univ.filter (fun p : B × B => ¬ (p.1.1 = u ∨ p.2.1 = u)),
            Real.exp (θ * ind p) = (((Fintype.card B) ^ 2 - bad.card : ℕ) : ℝ) :=
          (Finset.sum_congr rfl fun p hp => show Real.exp (θ * ind p) = 1 by
            simp [ind, (Finset.mem_filter.mp hp).2]).trans (by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, show (Finset.univ : Finset (B × B)).filter
                (fun p => ¬ (p.1.1 = u ∨ p.2.1 = u)) = Finset.univ \ bad by ext p; simp [bad], Finset.card_sdiff,
                Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod, ← sq])
        change ∑ p ∈ bad, Real.exp (θ * ind p) + _ = _; rw [hs1, hs2, Nat.cast_sub hbad_le_sq]; push_cast; ring
      have hfrac : (bad.card : ℝ) / ((Fintype.card B : ℝ) ^ 2) ≤ 2 / ((M : ℝ) - (t : ℝ)) :=
        ((div_le_div_of_nonneg_right (by exact_mod_cast hbad_le : (bad.card : ℝ) ≤ 2 * (Fintype.card B : ℝ))
          (by positivity)).trans_eq
          (by field_simp [hB_posR.ne'])).trans (div_le_div_of_nonneg_left (by norm_num) hM_sub_pos hB_ge)
      have hstep1 : (Fintype.card B : ℝ) ^ 2 + (bad.card : ℝ) * (Real.exp θ - 1) ≤
          (Fintype.card B : ℝ) ^ 2 * (1 + (2 / ((M : ℝ) - (t : ℝ))) * (Real.exp θ - 1)) := by
        rw [show (Fintype.card B : ℝ) ^ 2 + (bad.card : ℝ) * (Real.exp θ - 1) = (Fintype.card B : ℝ) ^ 2 *
          (1 + ((bad.card : ℝ) / (Fintype.card B : ℝ) ^ 2) * (Real.exp θ - 1)) by field_simp [hB_posR.ne']]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hfrac heθ1_nn]) (by positivity)
      exact (heval ▸ hstep1).trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp ((2 / ((M : ℝ) - (t : ℝ))) * (Real.exp θ - 1))]) (by positivity))
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hsingle (Fintype.card A)
    rw [mul_pow, ← Real.exp_nat_mul] at hpow; have hA_le_n : (Fintype.card A : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Fintype.card_coe (E \ U) ▸
        (Finset.card_le_card Finset.sdiff_subset).trans (by simpa using Finset.card_le_univ E)
    have hexp_A : Real.exp ((Fintype.card A : ℝ) * ((2 / ((M : ℝ) - (t : ℝ))) * (Real.exp θ - 1))) ≤
        Real.exp (μ' * (Real.exp θ - 1)) := Real.exp_le_exp.mpr (by
      have h1 : (Fintype.card A : ℝ) * (2 / ((M : ℝ) - (t : ℝ))) ≤ μ' :=
        (mul_le_mul_of_nonneg_right hA_le_n (by positivity)).trans
          (by rw [mul_div_assoc', mul_comm (n : ℝ) 2]; exact hμ')
      linarith [mul_le_mul_of_nonneg_right h1 heθ1_nn])
    exact (hsum_exp.trans (mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hexp_A (by positivity)))
      (Real.exp_pos _).le)).trans_eq (by rw [hrhs_fib, hfib_card]; ring)
  · have hstep_eq : ∀ h ∈ fib, (bfsState h E R₀ (t + 1)).2 = D := fun h hh => by
      have hemp : ¬ ((bfsState h E R₀ t).2 \ (bfsState h E R₀ t).1).Nonempty := by
        rw [hV_const h hh, hD_const h hh]; exact hdv
      rw [show bfsState h E R₀ (t + 1) = bfsStep h E (bfsState h E R₀ t) by
        simp [bfsState, Function.iterate_succ_apply'], bfsStep]; simp only [hemp, ↓reduceDIte]; exact hD_const h hh
    exact (le_of_eq (by rw [Finset.sum_congr rfl fun h hh => by rw [hstep_eq h hh], Finset.sum_const,
      nsmul_eq_mul])).trans ((le_mul_of_one_le_left (by positivity) hstep_ge1).trans_eq (by rw [hrhs_fib]))

/-- Multi-step BFS MGF bound for `k ≤ M` when `0 < M` and `(2 * n) / (M - k) ≤ μ'`. -/
theorem bfs_exp_le {n M : ℕ} (hM : 0 < M) (E : Finset (Fin n)) (R₀ : Finset (Fin M)) (k : ℕ)
    (hkM : k ≤ M) {θ μ' : ℝ} (hθ : 0 ≤ θ)
    (hμ' : ∀ t < k, (2 * (n : ℝ)) / ((M : ℝ) - (t : ℝ)) ≤ μ') :
    unifExpect (fun h : Fin n → Fin M × Fin M => Real.exp (θ * ((bfsState h E R₀ k).2.card : ℝ))) ≤
      Real.exp (θ * (R₀.card : ℝ) + (k : ℝ) * μ' * (Real.exp θ - 1)) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩; induction k with
  | zero =>
      simp only [bfsState, Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]; unfold unifExpect
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]; positivity
  | succ k ih =>
      refine ((bfs_exp_step E R₀ k (by omega) hθ (hμ' k (Nat.lt_succ_self k))).trans
        (mul_le_mul_of_nonneg_left (ih (by omega) fun t ht => hμ' t (by omega)) (Real.exp_pos _).le)).trans_eq ?_
      rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Subcritical BFS Component-Union Exponential Tail (`subcritical_comp_union_tail`):**
For `0 < μ' < 1`, `k ≤ M`, and `(2 * n : ℝ) / ((M : ℝ) - k) ≤ μ'`, the probability that the
union of components of `R₀` in `E` reaches size `≥ k` is at most `(1 / μ')^|R₀| * (μ' * exp(1 - μ'))^k`. -/
theorem subcritical_comp_union_tail {n M : ℕ} (hM : 0 < M) (E : Finset (Fin n))
    (R₀ : Finset (Fin M)) (k : ℕ) (hkM : k ≤ M) {μ' : ℝ} (hμ0 : 0 < μ') (hμ1 : μ' < 1)
    (hμ_bnd : ∀ t < k, (2 * (n : ℝ)) / ((M : ℝ) - (t : ℝ)) ≤ μ') :
    unifProb (fun h : Fin n → Fin M × Fin M => k ≤ (R₀.biUnion (compOf (toSingleTableCuckoo h) E)).card) ≤
      (1 / μ') ^ R₀.card * (μ' * Real.exp (1 - μ')) ^ k := by
  let θ : ℝ := -Real.log μ'; have hθpos : 0 < θ := neg_pos.mpr (Real.log_neg hμ0 hμ1)
  have hprob_le : unifProb (fun h : Fin n → Fin M × Fin M =>
        k ≤ (R₀.biUnion (compOf (toSingleTableCuckoo h) E)).card) ≤
      unifProb (fun h : Fin n → Fin M × Fin M =>
        Real.exp (θ * (k : ℝ)) ≤ Real.exp (θ * ((bfsState h E R₀ k).2.card : ℝ))) :=
    unifProb_mono fun h hh => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_le_bfsDiscovered_of_card_le_comp h E R₀ k hh) hθpos.le)
  have hmarkov := unifProb_markov (fun h : Fin n → Fin M × Fin M => Real.exp (θ * ((bfsState h E R₀ k).2.card : ℝ)))
    (Real.exp_pos (θ * (k : ℝ))) (fun _ => (Real.exp_pos _).le)
  have heθ : Real.exp θ = 1 / μ' := by
    rw [show θ = Real.log (μ'⁻¹) by rw [Real.log_inv], Real.exp_log (inv_pos.mpr hμ0), one_div]
  have hneg_kθ : Real.exp (-(θ * (k : ℝ))) = μ' ^ k := by
    rw [show -(θ * (k : ℝ)) = (k : ℝ) * Real.log μ' by dsimp only [θ]; ring, Real.exp_nat_mul, Real.exp_log hμ0]
  have hR0_term : Real.exp (θ * (R₀.card : ℝ)) = (1 / μ') ^ R₀.card := by rw [mul_comm, Real.exp_nat_mul, heθ]
  have hstep_term : Real.exp ((k : ℝ) * μ' * (Real.exp θ - 1)) = (Real.exp (1 - μ')) ^ k := by
    rw [heθ, show (k : ℝ) * μ' * (1 / μ' - 1) = (k : ℝ) * (1 - μ') by field_simp [hμ0.ne'], Real.exp_nat_mul]
  refine (hprob_le.trans (hmarkov.trans (div_le_div_of_nonneg_right
    (bfs_exp_le hM E R₀ k hkM hθpos.le hμ_bnd) (Real.exp_pos _).le))).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, Real.exp_add, hneg_kθ, hR0_term, hstep_term, mul_pow]; ring

/-- Exact conditioning of Leave-`r`-Out event on `(Finset.univ \ R)` for a fixed `R` and `roots`:
averaging over `(h|_R)` turns the containment condition into `(v / M)^(2 * R.card)`. -/
theorem leave_r_out_fixed_prob_le {n M t : ℕ} (hM : 0 < M) (R : Finset (Fin n))
    (roots : Fin t → Fin M) (m : ℕ) (hmM : m ≤ M) {μ' : ℝ} (hμ0 : 0 < μ') (hμ1 : μ' < 1)
    (hμ_bnd : ∀ v < m, (2 * (n : ℝ)) / ((M : ℝ) - (v : ℝ)) ≤ μ') :
    let R₀ := Finset.univ.image roots; let ρ := μ' * Real.exp (1 - μ')
    unifProb (fun h : Fin n → Fin M × Fin M =>
        ∀ e ∈ R, (h e).1 ∈ R₀.biUnion (compOf (toSingleTableCuckoo h) (Finset.univ \ R)) ∧
          (h e).2 ∈ R₀.biUnion (compOf (toSingleTableCuckoo h) (Finset.univ \ R))) ≤
      (1 / μ') ^ t * ρ ^ m + (1 / μ') ^ t * ((1 : ℝ) / (M : ℝ) ^ (2 * R.card)) *
          ∑ v ∈ Finset.range m, (v : ℝ) ^ (2 * R.card) * ρ ^ v := by
  intro R₀ ρ; let E_rest := Finset.univ \ R
  -- Split `Fin n → Fin M × Fin M` into `(g : R → Fin M × Fin M) × (rest : E_rest → Fin M × Fin M)`?
  -- Even simpler: keep `rest : E_rest → Fin M × Fin M` as extending to `Fin n → Fin M × Fin M`!
  let splitEquiv : (Fin n → Fin M × Fin M) ≃
      ({i : Fin n // i ∈ R} → Fin M × Fin M) × ({i : Fin n // i ∉ R} → Fin M × Fin M) :=
    { toFun := fun h => (fun i => h i.1, fun i => h i.1)
      invFun := fun p i => if hi : i ∈ R then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun h => by funext i; dsimp only; split_ifs <;> rfl
      right_inv := fun p => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp only [i.2, ↓reduceDIte]
        · simp only [i.2, ↓reduceDIte] }
  let compOfRest (fC : {i : Fin n // i ∉ R} → Fin M × Fin M) : Finset (Fin M) :=
    R₀.biUnion (compOf (toSingleTableCuckoo (fun i => if hi : i ∈ R then (⟨0, hM⟩, ⟨0, hM⟩) else fC ⟨i, hi⟩)) E_rest)
  have hcomp_eq : ∀ h : Fin n → Fin M × Fin M, R₀.biUnion (compOf (toSingleTableCuckoo h) E_rest) =
        compOfRest (splitEquiv h).2 := fun h => by
    congr 1; funext r; ext v; rw [mem_compOf_iff, mem_compOf_iff]
    have hcon : ∀ i ∈ E_rest, (toSingleTableCuckoo h).endpoints i =
        (toSingleTableCuckoo (fun i =>
          if hi : i ∈ R then (⟨0, hM⟩, ⟨0, hM⟩) else (splitEquiv h).2 ⟨i, hi⟩)).endpoints i :=
      fun i hi => by have hiR : i ∉ R := (Finset.mem_sdiff.mp hi).2; simp [toSingleTableCuckoo, splitEquiv, hiR]
    exact ⟨subReach_map id fun ⟨i, hi, hp⟩ => ⟨i, hi, by simpa [hcon i hi] using hp⟩,
      subReach_map id fun ⟨i, hi, hp⟩ => ⟨i, hi, by simpa [← hcon i hi] using hp⟩⟩
  let badPred (h : Fin n → Fin M × Fin M) : Prop :=
    ∀ e ∈ R, (h e).1 ∈ R₀.biUnion (compOf (toSingleTableCuckoo h) E_rest) ∧
      (h e).2 ∈ R₀.biUnion (compOf (toSingleTableCuckoo h) E_rest)
  have hprob_expect : unifProb badPred = unifExpect (fun fC : {i : Fin n // i ∉ R} → Fin M × Fin M =>
          (((compOfRest fC).card : ℝ) / (M : ℝ)) ^ (2 * R.card)) := by
    classical
    rw [unifProb_eq_card_div]; unfold unifExpect; have hcard_dom : Fintype.card (Fin n → Fin M × Fin M) =
        (M * M) ^ R.card * Fintype.card ({i : Fin n // i ∉ R} → Fin M × Fin M) := by
      rw [Fintype.card_congr splitEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_coe]
    have hsum_bp : (Finset.univ.filter badPred).card = ∑ h : Fin n → Fin M × Fin M,
        if ∀ i : {i : Fin n // i ∈ R}, ((splitEquiv h).1 i).1 ∈ compOfRest (splitEquiv h).2 ∧
          ((splitEquiv h).1 i).2 ∈ compOfRest (splitEquiv h).2 then 1 else 0 := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun h _ => ?_
      have heq : badPred h ↔ ∀ i : {i : Fin n // i ∈ R}, ((splitEquiv h).1 i).1 ∈ compOfRest (splitEquiv h).2 ∧
          ((splitEquiv h).1 i).2 ∈ compOfRest (splitEquiv h).2 := by
        simp only [badPred, hcomp_eq h]; exact ⟨fun H i => H i.1 i.2, fun H e he => H ⟨e, he⟩⟩
      change (if badPred h then (1 : ℕ) else 0) = _
      simp only [← heq]
    have hcard_flt : ((Finset.univ.filter badPred).card : ℝ) = ∑ fC : {i : Fin n // i ∉ R} → Fin M × Fin M,
          ((compOfRest fC).card : ℝ) ^ (2 * R.card) := by
      rw [hsum_bp, ← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Equiv.apply_symm_apply]; push_cast; refine Finset.sum_congr rfl fun fC _ => ?_
      let S := {v : Fin M // v ∈ compOfRest fC}; let eqS : {fR : {i : Fin n // i ∈ R} → Fin M × Fin M //
          ∀ i, (fR i).1 ∈ compOfRest fC ∧ (fR i).2 ∈ compOfRest fC} ≃ ({i : Fin n // i ∈ R} → S × S) :=
        { toFun := fun ⟨fR, hf⟩ i => ⟨⟨(fR i).1, (hf i).1⟩, ⟨(fR i).2, (hf i).2⟩⟩,
          invFun := fun g => ⟨fun i => ((g i).1.1, (g i).2.1), fun i => ⟨(g i).1.2, (g i).2.2⟩⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hcnt : (∑ fR : {i : Fin n // i ∈ R} → Fin M × Fin M,
            if ∀ i, (fR i).1 ∈ compOfRest fC ∧ (fR i).2 ∈ compOfRest fC then (1 : ℝ) else 0) =
          ((compOfRest fC).card : ℝ) ^ (2 * R.card) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Fintype.card_subtype, Fintype.card_congr eqS, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe,
          Fintype.card_coe, ← sq, ← pow_mul]; push_cast; rfl
      exact hcnt
    rw [hcard_flt, hcard_dom]; push_cast; rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun fC _ => ?_
    have hpowM : ((M : ℝ) * (M : ℝ)) ^ R.card = (M : ℝ) ^ (2 * R.card) := (by rw [← sq, ← pow_mul])
    rw [hpowM, mul_comm ((M : ℝ) ^ (2 * R.card)), ← div_div, div_pow]; ring
  have hpt : ∀ fC : {i : Fin n // i ∉ R} → Fin M × Fin M, (((compOfRest fC).card : ℝ) / (M : ℝ)) ^ (2 * R.card) ≤
        (if m ≤ (compOfRest fC).card then (1 : ℝ) else 0) + ∑ v ∈ Finset.range m,
            if (compOfRest fC).card = v then ((v : ℝ) / (M : ℝ)) ^ (2 * R.card) else 0 := by
    intro fC
    by_cases hmv : m ≤ (compOfRest fC).card
    · simp only [hmv, ↓reduceIte]
      have hle1 : ((compOfRest fC).card : ℝ) / (M : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hM)).mpr
        (by exact_mod_cast (Finset.card_le_univ (compOfRest fC)).trans_eq (Fintype.card_fin M))
      have hpow_le : (((compOfRest fC).card : ℝ) / (M : ℝ)) ^ (2 * R.card) ≤ 1 :=
        pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hle1
      have hsum_nn : 0 ≤ ∑ v ∈ Finset.range m,
          (if (compOfRest fC).card = v then ((v : ℝ) / (M : ℝ)) ^ (2 * R.card) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      linarith
    · simp only [hmv, ↓reduceIte, zero_add]; rw [Finset.sum_eq_single (compOfRest fC).card]
      · simp
      · intro b _ hbne; split_ifs with h <;> [exact absurd h.symm hbne; rfl]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hcomp_prob : ∀ v : ℕ, v ≤ m →
      unifProb (fun fC : {i : Fin n // i ∉ R} → Fin M × Fin M => v ≤ (compOfRest fC).card) ≤
        (1 / μ') ^ t * ρ ^ v := by
    intro v hvm; have hsub := subcritical_comp_union_tail hM E_rest R₀ v (le_trans hvm hmM) hμ0 hμ1
      (fun s hs => hμ_bnd s (by omega))
    have heq_prob : unifProb (fun fC : {i : Fin n // i ∉ R} → Fin M × Fin M => v ≤ (compOfRest fC).card) =
          unifProb (fun h : Fin n → Fin M × Fin M =>
            v ≤ (R₀.biUnion (compOf (toSingleTableCuckoo h) E_rest)).card) := by
      have : Nonempty ({i : Fin n // i ∈ R} → Fin M × Fin M) := ⟨fun _ => (⟨0, hM⟩, ⟨0, hM⟩)⟩
      have he := unifProb_fst_equiv (splitEquiv.trans (Equiv.prodComm _ _))
        (fun fC : {i : Fin n // i ∉ R} → Fin M × Fin M => v ≤ (compOfRest fC).card)
      refine he.symm.trans (congrArg unifProb (funext fun h => propext ?_))
      dsimp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap]; rw [hcomp_eq h]
    have hR0_card : R₀.card ≤ t := (by dsimp only [R₀]; exact le_trans Finset.card_image_le (by simp))
    have hpow_R0 : (1 / μ') ^ R₀.card ≤ (1 / μ') ^ t := by
      have hge1 : 1 ≤ 1 / μ' := (one_le_div hμ0).mpr hμ1.le; exact pow_le_pow_right₀ hge1 hR0_card
    exact le_trans (heq_prob ▸ hsub) (mul_le_mul_of_nonneg_right hpow_R0 (by positivity))
  rw [hprob_expect]; have h1 := unifExpect_mono hpt
  have h2 : unifExpect (fun fC => (if m ≤ (compOfRest fC).card then (1 : ℝ) else 0) +
        ∑ v ∈ Finset.range m, if (compOfRest fC).card = v then ((v : ℝ) / (M : ℝ)) ^ (2 * R.card) else 0) =
      unifProb (fun fC => m ≤ (compOfRest fC).card) + ∑ v ∈ Finset.range m, ((v : ℝ) / (M : ℝ)) ^ (2 * R.card) *
        unifProb (fun fC => (compOfRest fC).card = v) := by
    classical
    unfold unifExpect; rw [Finset.sum_add_distrib, add_div]; congr 1
    · simp [unifProb_eq_card_div]
    · rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [unifProb_eq_card_div, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_div_assoc', mul_comm]
  have h3 : unifProb (fun fC => m ≤ (compOfRest fC).card) + ∑ v ∈ Finset.range m, ((v : ℝ) / (M : ℝ)) ^ (2 * R.card) *
        unifProb (fun fC => (compOfRest fC).card = v) ≤ (1 / μ') ^ t * ρ ^ m +
      ∑ v ∈ Finset.range m, ((v : ℝ) / (M : ℝ)) ^ (2 * R.card) * ((1 / μ') ^ t * ρ ^ v) :=
    add_le_add (hcomp_prob m le_rfl) (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
      ((unifProb_mono fun _ (h : _ = v) => h.symm.le).trans (hcomp_prob v (Finset.mem_range.mp hv).le))
      (by positivity))
  refine (h1.trans_eq h2).trans (h3.trans_eq ?_)
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by rw [div_pow]; ring

/-- **`Kirsch–Mitzenmacher–Wieder '10` Subcritical Stash Failure Tail (`kmw10_stash_failure_tail`):**
For any subcritical load ceiling `0 ≤ c < 1` (`2 n ≤ c M`, i.e., `α = n / M ≤ c / 2 < 1/2`) and
any stash capacity `s : ℕ`, there exists a constant `C ≥ 0` (depending only on `s` and `c`) such
that `Pr[s < minStash] ≤ C / M^{s + 1}` (and for `n > 0`, `Pr[s < minStash] ≤ C / n^{s + 1}`). -/
theorem kmw10_stash_failure_tail {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1) (s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n M : ℕ}, 0 < M → 2 * (n : ℝ) ≤ c * (M : ℝ) →
        unifProb (fun h : Fin n → Fin M × Fin M => s < minStash (toSingleTableCuckoo h)) ≤ C / (M : ℝ) ^ (s + 1) ∧
        (0 < n → unifProb (fun h : Fin n → Fin M × Fin M => s < minStash (toSingleTableCuckoo h)) ≤
          C / (n : ℝ) ^ (s + 1)) := by
  let c' : ℝ := max c (1 / 2); have hc'_lo : (1 / 2 : ℝ) ≤ c' := le_max_right c (1 / 2)
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by norm_num) hc'_lo; have hc'_lt1 : c' < 1 := max_lt hc1 (by norm_num)
  have hc_le : c ≤ c' := le_max_left c (1 / 2); let δ : ℝ := (1 - c') / 2
  have hδ_pos : 0 < δ := (by dsimp only [δ]; linarith); have hδ_lt : δ < 1 / 2 := (by dsimp only [δ]; linarith)
  let q : ℕ := Nat.ceil (1 / δ) + 4; have hq4 : 4 ≤ q := (by omega); have h1q_le : (1 : ℝ) / (q : ℝ) ≤ δ := by
    have hq_ge : 1 / δ ≤ (q : ℝ) := (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (1 / δ) ≤ q))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < q)]; rw [div_le_iff₀ hδ_pos] at hq_ge; linarith
  let μ' : ℝ := c' / (1 - δ); have hμ0 : 0 < μ' := div_pos hc'_pos (by linarith)
  have hμ1 : μ' < 1 := (by dsimp only [μ', δ]; rw [div_lt_one (by linarith)]; linarith)
  let ρ : ℝ := μ' * Real.exp (1 - μ'); have hρpos : 0 < ρ := mul_pos hμ0 (Real.exp_pos _); have hρ1 : ρ < 1 := by
    have hlt := Real.add_one_lt_exp (show μ' - 1 ≠ 0 by linarith)
    have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (1 - μ'))
    rw [← Real.exp_add, show μ' - 1 + (1 - μ') = 0 by ring, Real.exp_zero] at hmul
    simpa [ρ] using (show μ' * Real.exp (1 - μ') < 1 by linarith)
  obtain ⟨Csum, hCsum0, hCsum⟩ := exists_sum_pow_mul_pow_le (p := 4 * (s + 1)) hρpos.le hρ1
  obtain ⟨Ctail, hCtail0, hCtail⟩ := exists_pow_mul_pow_le (p := 4 * (s + 1)) hρpos.le hρ1
  let C : ℝ := ((s + 1 : ℕ) : ℝ) * ((1 / μ') ^ (s + 1) * ((2 * (q : ℝ)) ^ (4 * (s + 1)) * Ctail + Csum)) +
    ((2 * q : ℕ) : ℝ) ^ (s + 1)
  have hC0 : 0 ≤ C := (by positivity); refine ⟨C, hC0, fun {n M} hM hload => ?_⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩; have hn_le_M : (n : ℝ) ≤ (M : ℝ) := by
    have h1 : 2 * (n : ℝ) ≤ c * (M : ℝ) := hload
    have h2 : c * (M : ℝ) ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right hc1.le (by positivity); linarith
  suffices hM_main : unifProb (fun h : Fin n → Fin M × Fin M => s < minStash (toSingleTableCuckoo h)) ≤
        C / (M : ℝ) ^ (s + 1) by
    refine ⟨hM_main, fun hn0 => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn0)
    have hpow : (n : ℝ) ^ (s + 1) ≤ (M : ℝ) ^ (s + 1) := pow_le_pow_left₀ hn_pos.le hn_le_M _
    exact le_trans hM_main (div_le_div_of_nonneg_left hC0 (pow_pos hn_pos _) hpow)
  by_cases hM_small : M < 2 * q
  · have hprob1 : unifProb (fun h : Fin n → Fin M × Fin M => s < minStash (toSingleTableCuckoo h)) ≤ 1 := by
      classical
      rw [unifProb_eq_card_div, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
    have h1_le : 1 ≤ ((2 * q : ℕ) : ℝ) ^ (s + 1) / (M : ℝ) ^ (s + 1) :=
      (one_le_div (pow_pos (by exact_mod_cast hM) _)).mpr
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM_small.le) _)
    have hC_ge : ((2 * q : ℕ) : ℝ) ^ (s + 1) ≤ C := by dsimp only [C]; linarith [show 0 ≤ ((s + 1 : ℕ) : ℝ) *
      ((1 / μ') ^ (s + 1) * ((2 * (q : ℝ)) ^ (4 * (s + 1)) * Ctail + Csum)) by positivity]
    exact hprob1.trans (h1_le.trans (div_le_div_of_nonneg_right hC_ge (by positivity)))
  · have hM_big : 2 * q ≤ M := by omega
    let m : ℕ := M / q; have hm2 : 2 ≤ m := Nat.le_div_iff_mul_le (by omega : 0 < q) |>.mpr hM_big
    have hm1 : 1 ≤ m := (by omega); have hmM : m ≤ M := Nat.div_le_self M q
    have hM_lt_qm1 : M < q * (m + 1) := Nat.lt_mul_div_succ M (by omega : 0 < q)
    have hM_le_2qm : (M : ℝ) ≤ 2 * (q : ℝ) * (m : ℝ) := by
      have h1 : M ≤ q * (2 * m) := le_trans hM_lt_qm1.le (Nat.mul_le_mul_left q (by omega))
      have h2 : M ≤ 2 * q * m := (by linarith); exact_mod_cast h2
    have hμ_bnd : ∀ v < m, (2 * (n : ℝ)) / ((M : ℝ) - (v : ℝ)) ≤ μ' := fun v hv => by
      have hm_le_Mq : (m : ℝ) ≤ (M : ℝ) / (q : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < q)).mpr (by exact_mod_cast Nat.div_mul_le_self M q)
      have hv_le : (v : ℝ) ≤ δ * (M : ℝ) := le_trans (by exact_mod_cast hv.le)
        ((by rwa [one_div_mul_eq_div] : (m : ℝ) ≤ (1 / (q : ℝ)) * M).trans
          (mul_le_mul_of_nonneg_right h1q_le (by positivity)))
      have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM)
      refine (div_le_div₀ (by positivity) (le_trans hload (mul_le_mul_of_nonneg_right hc_le hM_pos.le))
        (mul_pos (show 0 < 1 - δ by linarith) hM_pos) (by nlinarith)).trans_eq ?_
      dsimp only [μ']; field_simp [hM_pos.ne']
    classical
    let goodSubset (t : ℕ) := (Finset.univ : Finset (Finset (Fin n))).filter (fun R => R.card = s + 1 + t)
    let hitEv (t : ℕ) (roots : Fin t → Fin M) (R : Finset (Fin n)) (h : Fin n → Fin M × Fin M) : Prop :=
      ∀ e ∈ R, (h e).1 ∈ (Finset.univ.image roots).biUnion (compOf (toSingleTableCuckoo h) (Finset.univ \ R)) ∧
        (h e).2 ∈ (Finset.univ.image roots).biUnion (compOf (toSingleTableCuckoo h) (Finset.univ \ R))
    have hcov : unifProb (fun h : Fin n → Fin M × Fin M => s < minStash (toSingleTableCuckoo h)) ≤
        ∑ t ∈ Finset.Icc 1 (s + 1), ∑ roots : Fin t → Fin M, ∑ R ∈ goodSubset t, unifProb (hitEv t roots R) := by
      have hsub1 : unifProb (fun h : Fin n → Fin M × Fin M => s < minStash (toSingleTableCuckoo h)) ≤
          unifProb (fun h : Fin n → Fin M × Fin M =>
            ∃ t ∈ Finset.Icc 1 (s + 1), ∃ roots : Fin t → Fin M, ∃ R ∈ goodSubset t, hitEv t roots R h) :=
        unifProb_mono fun h hh => by
          obtain ⟨t, ht, roots, R, hRcard, hRend⟩ := kmw_leave_r_out_witness (toSingleTableCuckoo h) hh
          exact ⟨t, ht, roots, R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRcard⟩, hRend⟩
      refine le_trans hsub1 (le_trans (unifProb_exists_le_sum (Finset.Icc 1 (s + 1)) _)
        (Finset.sum_le_sum fun t _ => le_trans (unifProb_mono (Q := fun h => ∃ r ∈ Finset.univ, _)
          fun h ⟨r, hr⟩ => ⟨r, Finset.mem_univ _, hr⟩) (le_trans (unifProb_exists_le_sum Finset.univ _)
          (Finset.sum_le_sum fun roots _ => unifProb_exists_le_sum (goodSubset t) _))))
    have hterm_t : ∀ t ∈ Finset.Icc 1 (s + 1),
        ∑ roots : Fin t → Fin M, ∑ R ∈ goodSubset t, unifProb (hitEv t roots R) ≤
          ((1 / μ') ^ (s + 1) * ((2 * (q : ℝ)) ^ (4 * (s + 1)) * Ctail + Csum)) / (M : ℝ) ^ (s + 1) := by
      intro t ht; rcases Finset.mem_Icc.mp ht with ⟨ht1, hts⟩
      have hR_le_n : ((goodSubset t).card : ℝ) ≤ (M : ℝ) ^ (s + 1 + t) := by
        have h1 : (goodSubset t).card = Nat.choose n (s + 1 + t) := by
          rw [show goodSubset t = Finset.powersetCard (s + 1 + t) (Finset.univ : Finset (Fin n)) by
            ext R; simp [goodSubset, Finset.mem_powersetCard], Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]
        have hch : Nat.choose n (s + 1 + t) ≤ n ^ (s + 1 + t) := (by simpa using Nat.choose_le_pow n (s + 1 + t))
        rw [← h1] at hch; exact le_trans (by exact_mod_cast hch) (pow_le_pow_left₀ (by positivity) hn_le_M _)
      have hsum_v_le : ∑ v ∈ Finset.range m, (v : ℝ) ^ (2 * (s + 1 + t)) * ρ ^ v ≤ Csum := by
        refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (by positivity)) (hCsum m)
        cases v with
        | zero => simp [zero_pow (by omega : 2 * (s + 1 + t) ≠ 0), zero_pow (by omega : 4 * (s + 1) ≠ 0)]
        | succ v' => exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ v' + 1)) (by omega)
      have hM_pos : (0 : ℝ) < M := (by exact_mod_cast hM)
      have hμ_t : (1 / μ') ^ t ≤ (1 / μ') ^ (s + 1) := pow_le_pow_right₀ ((one_le_div hμ0).mpr hμ1.le) hts
      let bound : ℝ := (1 / μ') ^ (s + 1) * ρ ^ m +
        (1 / μ') ^ (s + 1) * ((1 : ℝ) / (M : ℝ) ^ (2 * (s + 1 + t))) * Csum
      have hinner : ∀ roots : Fin t → Fin M,
          ∑ R ∈ goodSubset t, unifProb (hitEv t roots R) ≤ (M : ℝ) ^ (s + 1 + t) * bound := fun roots => by
        have hR_each : ∀ R ∈ goodSubset t, unifProb (hitEv t roots R) ≤ bound := fun R hR => by
          have hfx := leave_r_out_fixed_prob_le hM R roots m hmM hμ0 hμ1 hμ_bnd; rw [(Finset.mem_filter.mp hR).2] at hfx
          exact le_trans hfx (add_le_add (mul_le_mul_of_nonneg_right hμ_t (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_right hμ_t (by positivity)) hsum_v_le
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)))
        exact le_trans ((Finset.sum_le_sum hR_each).trans (by rw [Finset.sum_const, nsmul_eq_mul]))
          (mul_le_mul_of_nonneg_right hR_le_n (by positivity))
      have hroots_sum : ∑ roots : Fin t → Fin M, ∑ R ∈ goodSubset t, unifProb (hitEv t roots R) ≤
          (M : ℝ) ^ t * ((M : ℝ) ^ (s + 1 + t) * bound) := by
        calc ∑ roots : Fin t → Fin M, _ ≤ ∑ _roots : Fin t → Fin M, ((M : ℝ) ^ (s + 1 + t) * bound) :=
            Finset.sum_le_sum fun r _ => hinner r
          _ = (M : ℝ) ^ t * ((M : ℝ) ^ (s + 1 + t) * bound) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin]; push_cast; rfl
      have hM_3 : (M : ℝ) ^ (2 * (s + 1) + 2 * t) * ρ ^ m ≤ (2 * (q : ℝ)) ^ (4 * (s + 1)) * Ctail := by
        have h1 : (M : ℝ) ^ (2 * (s + 1) + 2 * t) ≤ (2 * (q : ℝ) * (m : ℝ)) ^ (4 * (s + 1)) :=
          (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M)) (by omega)).trans
            (pow_le_pow_left₀ hM_pos.le hM_le_2qm _)
        calc (M : ℝ) ^ (2 * (s + 1) + 2 * t) * ρ ^ m
              ≤ (2 * (q : ℝ) * (m : ℝ)) ^ (4 * (s + 1)) * ρ ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (2 * (q : ℝ)) ^ (4 * (s + 1)) * ((m : ℝ) ^ (4 * (s + 1)) * ρ ^ m) := by rw [mul_pow]; ring
          _ ≤ (2 * (q : ℝ)) ^ (4 * (s + 1)) * Ctail := mul_le_mul_of_nonneg_left (hCtail m) (by positivity)
      have hlhs_eq : (M : ℝ) ^ t * ((M : ℝ) ^ (s + 1 + t) * bound) =
          ((1 / μ') ^ (s + 1) * ((M : ℝ) ^ (2 * (s + 1) + 2 * t) * ρ ^ m + Csum)) / (M : ℝ) ^ (s + 1) := by
        dsimp only [bound]; rw [show 2 * (s + 1 + t) = t + (s + 1 + t) + (s + 1) by omega,
          show 2 * (s + 1) + 2 * t = t + (s + 1 + t) + (s + 1) by omega, pow_add, pow_add]
        field_simp [hM_pos.ne']; ring
      refine le_trans hroots_sum (hlhs_eq ▸ div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hM_3 le_rfl) (by positivity)) (by positivity))
    have hsum_eq : (∑ t ∈ Finset.Icc 1 (s + 1), (1 / μ') ^ (s + 1) *
          ((2 * (q : ℝ)) ^ (4 * (s + 1)) * Ctail + Csum) / (M : ℝ) ^ (s + 1)) = ((s + 1 : ℕ) : ℝ) *
          ((1 / μ') ^ (s + 1) * ((2 * (q : ℝ)) ^ (4 * (s + 1)) * Ctail + Csum)) / (M : ℝ) ^ (s + 1) := by
      rw [Finset.sum_const, Nat.card_Icc, show s + 1 + 1 - 1 = s + 1 by omega, nsmul_eq_mul]; ring
    exact (le_trans hcov (Finset.sum_le_sum hterm_t)).trans (hsum_eq ▸ div_le_div_of_nonneg_right
      (by dsimp only [C]; linarith [show 0 ≤ ((2 * q : ℕ) : ℝ) ^ (s + 1) by positivity]) (by positivity))

/-- **`N1` Exact Stash Convention Equivalence (`kmw10_stash_convention_equiv`):**
In `KMW '10`, stash capacity `s` fails iff `s < minStash` (`Pr[S > s] = Pr[S ≥ s + 1] = O(n^{-(s+1)})`),
and equivalently for `1 ≤ s`, stash capacity `s - 1` fails with probability
`Pr[S ≥ s] = Pr[s - 1 < S] = O(n^{-s})`. -/
theorem kmw10_stash_convention_equiv {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : Type*} [Fintype Ω] (G : Ω → CuckooGraph n V) (s : ℕ) :
    (unifProb (fun ω => s < minStash (G ω)) = unifProb (fun ω => s + 1 ≤ minStash (G ω))) ∧
    (1 ≤ s → unifProb (fun ω => s ≤ minStash (G ω)) = unifProb (fun ω => s - 1 < minStash (G ω))) :=
  ⟨by rw [show (fun ω => s < minStash (G ω)) = (fun ω => s + 1 ≤ minStash (G ω)) from
      funext fun ω => propext Nat.succ_le_iff.symm],
   fun hs => by
     rw [show (fun ω => s ≤ minStash (G ω)) = (fun ω => s - 1 < minStash (G ω)) from
       funext fun ω => propext ⟨fun h => by omega, fun h => by omega⟩]⟩

end SubcriticalKMW

/-! ## Section 3: Supercritical `> 1/2` Giant-Component & Linear-Stash Explosion (`Devroye–Morin '03`) -/

section SupercriticalDM03

open Classical

/-- **`Devroye–Morin '03` Analytic Branching Fixed-Point Phase Transition
(`dm03_analytic_phase_transition`):**
For `α > 0`, the giant-component survival equation `ρ = 1 - exp(-2 α ρ)` on `[0, 1]` has only the
trivial root `ρ = 0` for `α ≤ 1/2`, and a unique interior solution `ρ ∈ (0, 1)` for `α > 1/2`. -/
theorem dm03_analytic_phase_transition {α : ℝ} (hα : 0 < α) :
    (2 * α ≤ 1 → ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ρ = 1 - Real.exp (-2 * α * ρ) → ρ = 0) ∧
    (1 < 2 * α → ∃! ρ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ρ = 1 - Real.exp (-2 * α * ρ)) := by
  constructor
  · intro hsub ρ hρ hfix
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
    · rfl
    · have hne : (-2 * α * ρ : ℝ) ≠ 0 := by positivity
      have hlt := Real.add_one_lt_exp hne; have : ρ < 2 * α * ρ := (by linarith); nlinarith
  · intro hsup
    let g : ℝ → ℝ := fun ρ => ρ - (1 - Real.exp (-2 * α * ρ))
    let g' : ℝ → ℝ := fun ρ => 1 - 2 * α * Real.exp (-2 * α * ρ)
    have hg_der : ∀ ρ : ℝ, HasDerivAt g (g' ρ) ρ := fun ρ => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-2 * α * s))
          ((-2 * α) * Real.exp (-2 * α * ρ)) ρ := by
        convert ((hasDerivAt_id' ρ).const_mul (-2 * α)).exp using 1; ring
      have h2 := (hasDerivAt_id' ρ).fun_sub ((hasDerivAt_const ρ (1 : ℝ)).fun_sub h1); change HasDerivAt g _ ρ at h2
      convert h2 using 1; dsimp only [g']; ring
    let ρ₁ : ℝ := Real.log (2 * α) / (2 * α); have hρ₁_pos : 0 < ρ₁ := div_pos (Real.log_pos hsup) (by positivity)
    have hexp2a : 2 * α < Real.exp (2 * α) := (by linarith [Real.add_one_lt_exp (by positivity : (2 * α : ℝ) ≠ 0)])
    have hlog2a : Real.log (2 * α) < 2 * α := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp2a
    have hρ₁_lt1 : ρ₁ < 1 := (div_lt_one (by positivity)).mpr hlog2a
    have h2a_exp_eq : 2 * α * Real.exp (-2 * α * ρ₁) = 1 := by
      have hpow : -2 * α * ρ₁ = -Real.log (2 * α) := by
        dsimp only [ρ₁]; field_simp [(by positivity : 2 * α ≠ 0)]
      rw [hpow, Real.exp_neg, Real.exp_log (by positivity), mul_inv_cancel₀ (by positivity)]
    have hg_anti : StrictAntiOn g (Set.Icc 0 ρ₁) := strictAntiOn_of_deriv_neg (convex_Icc 0 ρ₁)
      (fun x _ => (hg_der x).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Icc] at hx; rw [(hg_der x).deriv]; dsimp only [g']
        have hexp := Real.exp_lt_exp.mpr (by nlinarith [hx.2] : -2 * α * ρ₁ < -2 * α * x)
        linarith [mul_lt_mul_of_pos_left hexp (by positivity : 0 < 2 * α), h2a_exp_eq]
    have hg_mono : StrictMonoOn g (Set.Ici ρ₁) := strictMonoOn_of_deriv_pos (convex_Ici ρ₁)
      (fun x _ => (hg_der x).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Ici] at hx; rw [(hg_der x).deriv]; dsimp only [g']
        have hexp := Real.exp_lt_exp.mpr (by nlinarith [Set.mem_Ioi.mp hx] : -2 * α * x < -2 * α * ρ₁)
        linarith [mul_lt_mul_of_pos_left hexp (by positivity : 0 < 2 * α), h2a_exp_eq]
    have hg0 : g 0 = 0 := (by simp [g])
    have hgρ₁ : g ρ₁ < 0 := (by simpa [hg0] using hg_anti ⟨le_rfl, hρ₁_pos.le⟩ ⟨hρ₁_pos.le, le_rfl⟩ hρ₁_pos)
    have hg1 : 0 < g 1 := (by simp [g, Real.exp_pos])
    have hcont : ContinuousOn g (Set.Icc ρ₁ 1) := fun x _ => (hg_der x).continuousAt.continuousWithinAt
    obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc hρ₁_lt1.le hcont ⟨hgρ₁.le, hg1.le⟩
    have hρ_gt : ρ₁ < ρ := lt_of_le_of_ne hρ_mem.1 fun h => by subst h; linarith
    have hρ_lt : ρ < 1 := lt_of_le_of_ne hρ_mem.2 fun h => by subst h; linarith
    refine ⟨ρ, ⟨⟨lt_trans hρ₁_pos hρ_gt, hρ_lt⟩, by dsimp only [g] at hρ_eq; linarith⟩, ?_⟩
    intro ρ' ⟨hρ'mem, hρ'fix⟩; have hgρ' : g ρ' = 0 := (by dsimp only [g]; linarith)
    rcases le_or_gt ρ' ρ₁ with hle | hgt
    · have := hg_anti ⟨le_rfl, hρ₁_pos.le⟩ ⟨hρ'mem.1.le, hle⟩ hρ'mem.1; linarith [hg0]
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · linarith [hg_mono (Set.mem_Ici.mpr hgt.le) (Set.mem_Ici.mpr hρ_mem.1) h1]
      · linarith [hg_mono (Set.mem_Ici.mpr hρ_mem.1) (Set.mem_Ici.mpr hgt.le) h2]

/-- Dual branching parameter `2 α (1 - ρ) < 1` and giant-component excess margin
`0 < α (2 - ρ) - 1` at the unique supercritical fixed point `ρ ∈ (0, 1)`. -/
theorem dm03_subcritical_branching_dual {α ρ : ℝ} (hα : 1 / 2 < α) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : ρ = 1 - Real.exp (-2 * α * ρ)) :
    2 * α * (1 - ρ) < 1 ∧ 0 < α * (2 - ρ) - 1 := by
  have h1ρ : 0 < 1 - ρ := (by linarith [hρ.2]); have hexp_eq : Real.exp (-2 * α * ρ) = 1 - ρ := (by linarith)
  have h2aρ : 2 * α * ρ = -Real.log (1 - ρ) := (by rw [← hexp_eq, Real.log_exp]; ring)
  have hlt1 : Real.log ((1 - ρ)⁻¹) < (1 - ρ)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr h1ρ) (ne_of_gt (one_lt_inv₀ h1ρ |>.mpr (by linarith [hρ.1])))
  rw [Real.log_inv] at hlt1; have hdual : 2 * α * (1 - ρ) < 1 := by
    have hmul : 2 * α * ρ * (1 - ρ) < ρ := by
      have h1 : ((1 - ρ)⁻¹ - 1) * (1 - ρ) = ρ := (by field_simp [h1ρ.ne']; ring)
      nlinarith [mul_lt_mul_of_pos_right hlt1 h1ρ]
    nlinarith [hρ.1, show 2 * α * ρ * (1 - ρ) = (2 * α * (1 - ρ)) * ρ by ring]
  let t : ℝ := 2 * α * ρ; have ht_pos : 0 < t := mul_pos (by linarith) hρ.1
  let ψ : ℝ → ℝ := fun x => x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))
  have hψ_der : ∀ x : ℝ, HasDerivAt ψ (x * (Real.exp x - Real.exp (-x))) x := fun x => by
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
      convert (hasDerivAt_neg x).exp using 1; ring
    have h1 := (hasDerivAt_id' x).fun_mul ((Real.hasDerivAt_exp x).fun_add he)
    have h2 := (Real.hasDerivAt_exp x).fun_sub he; change HasDerivAt ψ _ x
    convert h1.fun_sub h2 using 1; ring
  have hψ_mono : StrictMonoOn ψ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hψ_der x).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Ici] at hx; rw [(hψ_der x).deriv]
    exact mul_pos hx (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hx])))
  have hψ_pos : 0 < ψ (t / 2) := by
    have hψ0 : ψ 0 = 0 := (by simp [ψ])
    simpa [hψ0] using hψ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity))
      (by positivity : 0 < t / 2)
  have hexp_t2 : Real.exp (-(t / 2)) * ψ (t / 2) = ρ * (α * (2 - ρ) - 1) := by
    have hmul : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    have hmul2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = 1 - ρ := by
      rw [← Real.exp_add, show -(t / 2) + -(t / 2) = -t by ring]; simpa [t] using hexp_eq
    dsimp only [ψ]; rw [show Real.exp (-(t / 2)) * ((t / 2) * (Real.exp (t / 2) + Real.exp (-(t / 2))) -
        (Real.exp (t / 2) - Real.exp (-(t / 2)))) =
      (t / 2) * (Real.exp (-(t / 2)) * Real.exp (t / 2) + Real.exp (-(t / 2)) * Real.exp (-(t / 2))) -
        (Real.exp (-(t / 2)) * Real.exp (t / 2) - Real.exp (-(t / 2)) * Real.exp (-(t / 2))) by ring,
      hmul, hmul2]; dsimp only [t]; ring
  have hgap : 0 < ρ * (α * (2 - ρ) - 1) := (by rw [← hexp_t2]; exact mul_pos (Real.exp_pos _) hψ_pos)
  have hexcess : 0 < α * (2 - ρ) - 1 := (mul_pos_iff_of_pos_left hρ.1).mp hgap; exact ⟨hdual, hexcess⟩

/-- Classical finite-difference polynomial annihilation: for all `p < q`,
`∑_{j=0}^q (-1)^j (q choose j) (j + a)^p = 0`. -/
private theorem finite_diff_pow_zero : ∀ {p q : ℕ}, p < q → ∀ a : ℝ,
    ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ j * (Nat.choose q j : ℝ) * ((j : ℝ) + a) ^ p = 0
  | 0, q, hpq, a => by
      have hbin := add_pow (-1 : ℝ) 1 q; rw [neg_add_cancel, zero_pow (by omega : q ≠ 0)] at hbin
      simpa [mul_comm, one_pow] using hbin.symm
  | p + 1, q, hpq, a => by
      have hq1 : 1 ≤ q := (by omega)
      have hsplit : ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ j * (Nat.choose q j : ℝ) * ((j : ℝ) + a) ^ (p + 1) =
          a * (∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ j * (Nat.choose q j : ℝ) * ((j : ℝ) + a) ^ p) +
            ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ j * (Nat.choose q j : ℝ) * (j : ℝ) * ((j : ℝ) + a) ^ p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_succ]; ring
      rw [hsplit, finite_diff_pow_zero (by omega : p < q) a, mul_zero, zero_add, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hsub : ∑ j ∈ Finset.range q, (-1 : ℝ) ^ (j + 1) * (Nat.choose q (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) *
              (((j + 1 : ℕ) : ℝ) + a) ^ p =
          -(q : ℝ) * ∑ j ∈ Finset.range ((q - 1) + 1),
            (-1 : ℝ) ^ j * (Nat.choose (q - 1) j : ℝ) * ((j : ℝ) + (a + 1)) ^ p := by
        rw [show (q - 1) + 1 = q by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hch : (Nat.choose q (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = (q : ℝ) * (Nat.choose (q - 1) j : ℝ) := by
          have := Nat.add_one_mul_choose_eq (q - 1) j; rw [show q - 1 + 1 = q by omega] at this
          exact_mod_cast this.symm
        rw [mul_assoc ((-1 : ℝ) ^ (j + 1)), hch, pow_succ]; push_cast; ring
      rw [hsub, finite_diff_pow_zero (by omega : p < q - 1) (a + 1), mul_zero]

private theorem inv_factorial_mul_factorial_eq {k N : ℕ} (hk : k ≤ N) :
    (1 : ℝ) / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (N - k) : ℝ)) =
      (Nat.choose (N + 1) (k + 1) : ℝ) / (Nat.factorial (N + 1) : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ N + 1)
  rw [show N + 1 - (k + 1) = N - k by omega] at h
  have hR : (Nat.choose (N + 1) (k + 1) : ℝ) *
      ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (N - k) : ℝ)) = (Nat.factorial (N + 1) : ℝ) := by
    exact_mod_cast (by simpa [mul_assoc] using h :
      Nat.choose (N + 1) (k + 1) * (Nat.factorial (k + 1) * Nat.factorial (N - k)) = Nat.factorial (N + 1))
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)] at hR ⊢; linarith

private theorem borel_tanner_series_aux (r : ℕ) (hr : r ≤ 1) {u : ℝ} (hu : u ∈ Set.Ioo (-1 / 12 : ℝ) 1) :
    let a : ℕ → ℝ := fun k => (k + 1 : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ) ^ r)
    Summable (fun k : ℕ => a k * (u * Real.exp (-u)) ^ (k + 1)) ∧
    (∑' k : ℕ, a k * (u * Real.exp (-u)) ^ (k + 1)) = if r = 0 then u else u - u ^ 2 / 2 := by
  intro a; let c : ℕ → ℝ := fun n => match n with | 0 => 0 | k + 1 => a k
  let S : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  let r₀ : NNReal := ⟨Real.exp (-1), (Real.exp_pos _).le⟩; have hr₀_le : (r₀ : ENNReal) ≤ S.radius := by
    refine S.le_radius_of_bound 1 fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm]; cases n with
    | zero => simp [c]
    | succ k =>
        have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hpow_exp : ((k + 1 : ℝ) ^ (k + 1)) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp (k + 1) :=
          (Finset.single_le_sum (f := fun m => (k + 1 : ℝ) ^ m / (Nat.factorial m : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).trans
            (by simpa [Nat.cast_add, Nat.cast_one] using Real.sum_le_exp_of_nonneg hk_pos.le (k + 2))
        have ha_le : a k ≤ Real.exp ((k + 1 : ℕ) : ℝ) := by
          have hden : (Nat.factorial (k + 1) : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ) ^ r :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
          have hk_le : (k + 1 : ℝ) ^ k ≤ (k + 1 : ℝ) ^ (k + 1) :=
            (le_mul_of_one_le_right (by positivity) (by linarith : (1 : ℝ) ≤ k + 1)).trans (by rw [pow_succ])
          exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
            ((div_le_div_of_nonneg_right hk_le (by positivity)).trans (by simpa [Nat.cast_add] using hpow_exp))
        dsimp only [c]; rw [Real.norm_of_nonneg (by dsimp only [a]; positivity),
          show (r₀ : ℝ) ^ (k + 1) = Real.exp (-((k + 1 : ℕ) : ℝ)) by
            change (Real.exp (-1)) ^ (k + 1) = _; rw [← Real.exp_nat_mul]; congr 1; ring]
        exact (mul_le_mul_of_nonneg_right ha_le (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hy_mem_ball : ∀ v : ℝ, v ∈ Set.Ioo (-1 / 12 : ℝ) 1 →
      v * Real.exp (-v) ∈ Metric.eball (0 : ℝ) S.radius := fun v hv => by
    have he1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hthird_lt : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)]; exact he1_lt3
    have habs : |v * Real.exp (-v)| < Real.exp (-1) := by
      by_cases hv0 : 0 ≤ v
      · have hmul := mul_lt_mul_of_pos_right (by linarith [Real.add_one_lt_exp (show v - 1 ≠ 0 by linarith [hv.2])] :
          v < Real.exp (v - 1)) (Real.exp_pos (-v))
        rw [← Real.exp_add, show v - 1 + -v = -1 by ring] at hmul
        simpa [abs_of_nonneg (mul_nonneg hv0 (Real.exp_pos _).le)] using hmul
      · have hvn : v < 0 := lt_of_not_ge hv0
        have hmul := mul_lt_mul' (by linarith [hv.1] : -v ≤ 1 / 12)
          ((Real.exp_lt_exp.mpr (by linarith [hv.1] : -v < 1)).trans he1_lt3) (Real.exp_pos _).le (by norm_num)
        rw [abs_of_neg (mul_neg_of_neg_of_pos hvn (Real.exp_pos _)), ← neg_mul]; linarith
    have habs' : ENNReal.ofReal |v * Real.exp (-v)| < (r₀ : ENNReal) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := r₀)]; exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).mpr habs
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs]; exact habs'.trans_le hr₀_le
  have hS_hasSum : ∀ v ∈ Set.Ioo (-1 / 12 : ℝ) 1, HasSum (fun k : ℕ => a k * (v * Real.exp (-v)) ^ (k + 1))
        (S.sum (v * Real.exp (-v))) := fun v hv => by
    have hs := (S.hasFPowerSeriesOnBall
      (lt_of_lt_of_le (ENNReal.coe_pos.mpr (Real.exp_pos (-1))) hr₀_le)).hasSum (hy_mem_ball v hv)
    have hs' := (hasSum_nat_add_iff' 1).mpr hs
    simp only [S, Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      pow_zero, mul_one, c, zero_add, sub_zero] at hs'
    simpa [mul_comm] using hs'
  have hS_an : AnalyticOnNhd ℝ (fun v : ℝ => S.sum (v * Real.exp (-v))) (Set.Ioo (-1 / 12 : ℝ) 1) := by
    have hg : AnalyticOnNhd ℝ (fun v : ℝ => v * Real.exp (-v)) (Set.Ioo (-1 / 12 : ℝ) 1) :=
      (analyticOnNhd_id (𝕜 := ℝ) (E := ℝ)).mul (analyticOnNhd_id (𝕜 := ℝ) (E := ℝ)).neg.rexp
    exact (FormalMultilinearSeries.analyticOnNhd (p := S)).comp hg fun v hv => hy_mem_ball v hv
  have hP_an : AnalyticOnNhd ℝ (fun v : ℝ => if r = 0 then v else v - v ^ 2 / 2)
      (Set.Ioo (-1 / 12 : ℝ) 1) := by
    by_cases hr0 : r = 0
    · simp [hr0, analyticOnNhd_id]
    · simp only [hr0, ↓reduceIte]
      exact (analyticOnNhd_id (𝕜 := ℝ) (E := ℝ)).sub
        (((analyticOnNhd_id (𝕜 := ℝ) (E := ℝ)).pow 2).div analyticOnNhd_const fun _ _ => two_ne_zero)
  have h_small : ∀ v ∈ Set.Ioo (0 : ℝ) (1 / 12),
      S.sum (v * Real.exp (-v)) = if r = 0 then v else v - v ^ 2 / 2 := fun v hv => by
    rw [← (hS_hasSum v ⟨by linarith [hv.1], by linarith [hv.2]⟩).tsum_eq]
    let term : ℕ → ℕ → ℝ := fun k m =>
      (-1 : ℝ) ^ m * (a k * ((k + 1 : ℝ) ^ m / (Nat.factorial m : ℝ))) * v ^ (k + 1 + m)
    have hrow : ∀ k : ℕ, HasSum (fun m : ℕ => term k m)
        (a k * (v * Real.exp (-v)) ^ (k + 1)) := fun k => by
      have hexp : HasSum (fun m : ℕ => (-((k + 1 : ℝ) * v)) ^ m / (Nat.factorial m : ℝ))
          (Real.exp (-((k + 1 : ℝ) * v))) := by
        have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (𝔸 := ℝ) (-((k + 1 : ℝ) * v))
        rw [← Real.exp_eq_exp_ℝ] at hs; simp_rw [NormedSpace.expSeries_apply_eq_div] at hs; exact hs
      have hm := hexp.mul_left (a k * v ^ (k + 1))
      rw [mul_pow, ← Real.exp_nat_mul, show Real.exp (((k + 1 : ℕ) : ℝ) * -v) = Real.exp (-((k + 1 : ℝ) * v)) by
        congr 1; push_cast; ring, ← mul_assoc]
      exact hm.congr fun s => Finset.sum_congr rfl fun m _ => by
        dsimp only [term]
        rw [show (-((k + 1 : ℝ) * v)) ^ m = (-1 : ℝ) ^ m * ((k + 1 : ℝ) * v) ^ m by rw [← mul_pow, neg_one_mul],
          mul_pow]; ring
    let Φ : ℕ × ℕ ≃ Σ N : ℕ, Fin (N + 1) :=
      { toFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
        invFun := fun s => (s.2.1, s.1 - s.2.1)
        left_inv := fun ⟨k, m⟩ => by simp
        right_inv := fun ⟨N, k⟩ => Sigma.ext (by dsimp only; omega)
          ((Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl) }
    have he1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    let q : ℝ := 2 * Real.exp 1 * v; have hq0 : 0 ≤ q := by dsimp only [q]; exact mul_nonneg (by positivity) hv.1.le
    have hq1 : q < 1 := by
      have : 2 * Real.exp 1 * v < 2 * 3 * (1 / 12) := by nlinarith [hv.1, hv.2, he1_lt3, Real.exp_pos (1 : ℝ)]
      linarith
    have hdiag_sum : ∀ N : ℕ, ∑ k : Fin (N + 1), ‖term k.1 (N - k.1)‖ ≤ q ^ (N + 1) := fun N => by
      have hterm_le : ∀ k : Fin (N + 1), ‖term k.1 (N - k.1)‖ ≤ ((Nat.choose (N + 1) (k.1 + 1) : ℝ) *
              ((N + 1 : ℝ) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ))) * v ^ (N + 1) := by
        intro k; have hkm : k.1 + (N - k.1) = N := Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)
        have hch_eq := (inv_factorial_mul_factorial_eq (Nat.le_of_lt_succ k.2)).symm
        have hk_le_N : (k.1 + 1 : ℝ) ^ N / (k.1 + 1 : ℝ) ^ r ≤ (N + 1 : ℝ) ^ (N + 1) :=
          (div_le_self (by positivity) (one_le_pow₀ (by linarith))).trans ((pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (by omega : k.1 + 1 ≤ N + 1)) N).trans
            ((le_mul_of_one_le_right (by positivity) (by linarith : (1 : ℝ) ≤ N + 1)).trans_eq (pow_succ _ _).symm))
        dsimp only [term, a]; rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pow_nonneg hv.1.le _),
          show k.1 + 1 + (N - k.1) = N + 1 by omega]
        have hterm_rw : (k.1 + 1 : ℝ) ^ k.1 / ((Nat.factorial (k.1 + 1) : ℝ) * (k.1 + 1 : ℝ) ^ r) *
            ((k.1 + 1 : ℝ) ^ (N - k.1) / (Nat.factorial (N - k.1) : ℝ)) =
            (1 / ((Nat.factorial (k.1 + 1) : ℝ) * (Nat.factorial (N - k.1) : ℝ))) *
              ((k.1 + 1 : ℝ) ^ N / (k.1 + 1 : ℝ) ^ r) := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), (by positivity : (k.1 + 1 : ℝ) ≠ 0)]
          rw [← pow_add, hkm]
        rw [hterm_rw, ← hch_eq]; have hs1 : ((Nat.choose (N + 1) (k.1 + 1) : ℝ) / (Nat.factorial (N + 1) : ℝ)) *
            ((k.1 + 1 : ℝ) ^ N / (k.1 + 1 : ℝ) ^ r) ≤
            ((Nat.choose (N + 1) (k.1 + 1) : ℝ) / (Nat.factorial (N + 1) : ℝ)) * (N + 1 : ℝ) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left hk_le_N (by positivity)
        exact (mul_le_mul_of_nonneg_right hs1 (pow_nonneg hv.1.le (N + 1))).trans_eq (by ring)
      refine le_trans (Finset.sum_le_sum fun k _ => hterm_le k) ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hch_sum : ∑ k : Fin (N + 1), (Nat.choose (N + 1) (k.1 + 1) : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose (N + 1) (k + 1) : ℝ))]
        have h2 := add_pow (1 : ℝ) 1 (N + 1); rw [Finset.sum_range_succ'] at h2
        simp only [one_pow, mul_one, one_mul, one_add_one_eq_two] at h2
        have h0 : (0 : ℝ) ≤ (Nat.choose (N + 1) 0 : ℝ) := (by positivity); linarith
      have hexpN : (N + 1 : ℝ) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) ≤ Real.exp ((N + 1 : ℕ) : ℝ) := by
        have hs := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (N + 1 : ℕ)) (N + 2)
        have h1 := Finset.single_le_sum (f := fun m => ((N + 1 : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))
        have h1' : (N + 1 : ℝ) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) ≤
            ∑ m ∈ Finset.range (N + 2), ((N + 1 : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using h1
        exact h1'.trans hs
      have hm1 := mul_le_mul hch_sum hexpN (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1 (pow_nonneg hv.1.le (N + 1))
      exact hm2.trans_eq (by dsimp only [q]; rw [mul_pow, mul_pow, ← Real.exp_nat_mul, mul_one])
    have hsum_sig : Summable (fun s : Σ N : ℕ, Fin (N + 1) => ‖term s.2.1 (s.1 - s.2.1)‖) := by
      refine summable_sigma_of_nonneg (fun _ => norm_nonneg _) |>.mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
      have hgeom : Summable (fun N : ℕ => q ^ (N + 1)) :=
        (summable_geometric_of_lt_one hq0 hq1).mul_left q |>.congr fun N => by rw [pow_succ']
      exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
        (fun N => by simpa [tsum_fintype] using hdiag_sum N) hgeom
    have hsum_prod : Summable (Function.uncurry term) := Summable.of_norm ((Equiv.summable_iff Φ.symm).mp hsum_sig)
    have hcomm : ∑' k : ℕ, (∑' m : ℕ, term k m) = ∑' N : ℕ, ∑ k : Fin (N + 1), term k.1 (N - k.1) := by
      rw [show (∑' k : ℕ, ∑' m : ℕ, term k m) = ∑' p : ℕ × ℕ, Function.uncurry term p from
        hsum_prod.tsum_prod.symm]
      have hs : (∑' s : Σ N : ℕ, Fin (N + 1), term s.2.1 (s.1 - s.2.1)) = ∑' b : ℕ × ℕ, term b.1 b.2 :=
        Equiv.tsum_eq Φ.symm (fun p : ℕ × ℕ => term p.1 p.2)
      have hsum_sig' : Summable (fun s : Σ N : ℕ, Fin (N + 1) => term s.2.1 (s.1 - s.2.1)) :=
        (Equiv.summable_iff Φ.symm).mpr hsum_prod
      change (∑' b : ℕ × ℕ, term b.1 b.2) = _
      rw [← hs, hsum_sig'.tsum_sigma]; refine tsum_congr fun N => tsum_fintype _
    rw [tsum_congr fun k => (hrow k).tsum_eq.symm, hcomm]
    have hdiag_eval : ∀ N : ℕ, (∑ k : Fin (N + 1), term k.1 (N - k.1)) =
        if N = 0 then v else if N = 1 ∧ r ≠ 0 then -(v ^ 2 / 2) else 0 := by
      intro N; cases N with
      | zero => simp [term, a]
      | succ M =>
          let N := M + 1; have hN1 : 1 ≤ N := Nat.succ_pos M; have hnr : N - r < N + 1 := (by omega)
          have hfd := finite_diff_pow_zero hnr 0; rw [Finset.sum_range_succ'] at hfd
          simp only [Nat.cast_zero, add_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hfd
          have hsum_j : ∑ k : Fin (N + 1), term k.1 (N - k.1) =
              (-1 : ℝ) ^ (N + 1) * (v ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * ∑ j ∈ Finset.range (M + 2),
                  (-1 : ℝ) ^ (j + 1) * (Nat.choose (N + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (N - r) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => term k (N - k)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hkm : k + (N - k) = N := Nat.add_sub_of_le hk_le
            have hsign : (-1 : ℝ) ^ (N - k) = (-1 : ℝ) ^ (N + 1) * (-1 : ℝ) ^ (k + 1) := by
              rw [← pow_add]; have hev : ∃ s, N + 1 + (k + 1) = (N - k) + 2 * s := ⟨k + 1, by omega⟩
              rcases hev with ⟨s, hs⟩; rw [hs, pow_add, pow_mul]; norm_num
            have hch := inv_factorial_mul_factorial_eq hk_le; have hk1_ne : (k + 1 : ℝ) ≠ 0 := (by positivity)
            have hpow_nr : (k + 1 : ℝ) ^ k / (k + 1 : ℝ) ^ r * (k + 1 : ℝ) ^ (N - k) =
                ((k + 1 : ℕ) : ℝ) ^ (N - r) := by
              have hrN : r ≤ N := le_trans hr hN1
              push_cast; rw [div_mul_eq_mul_div, ← pow_add, hkm, div_eq_iff (pow_ne_zero r hk1_ne),
                ← pow_add, Nat.sub_add_cancel hrN]
            dsimp only [term, a]; rw [show k + 1 + (N - k) = N + 1 by omega]
            rw [show (-1 : ℝ) ^ (N - k) * ((k + 1 : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ) ^ r) *
                ((k + 1 : ℝ) ^ (N - k) / (Nat.factorial (N - k) : ℝ))) * v ^ (N + 1) =
              (-1 : ℝ) ^ (N - k) * (1 / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (N - k) : ℝ))) *
                ((k + 1 : ℝ) ^ k / (k + 1 : ℝ) ^ r * (k + 1 : ℝ) ^ (N - k)) * v ^ (N + 1) by ring]
            rw [hsign, hch, hpow_nr]; ring
          rw [hsum_j]
          by_cases hM0 : M = 0 ∧ r ≠ 0
          · rcases hM0 with ⟨rfl, hr0⟩; have hr1 : r = 1 := (by omega); subst hr1
            simp only [N, zero_add, Nat.sub_self, pow_zero, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true,
              and_self] at hfd ⊢
            have hsum_neg1 : ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ (j + 1) * (Nat.choose 2 (j + 1) : ℝ) * 1 = -1 := by
              rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
            rw [hsum_neg1]; norm_num [Nat.factorial]
          · have hnr_pos : 0 < N - r := by omega
            rw [zero_pow hnr_pos.ne', add_zero] at hfd
            have hfd' : ∑ j ∈ Finset.range (M + 2), (-1 : ℝ) ^ (j + 1) * (Nat.choose (N + 1) (j + 1) : ℝ) *
                  ((j + 1 : ℕ) : ℝ) ^ (N - r) = 0 := by simpa [N] using hfd
            rw [hfd', mul_zero]; simp [hM0]
    simp_rw [hdiag_eval]; have hts : (∑' N : ℕ, if N = 0 then v else if N = 1 ∧ r ≠ 0 then -(v ^ 2 / 2) else 0) =
        ∑ N ∈ Finset.range 2, (if N = 0 then v else if N = 1 ∧ r ≠ 0 then -(v ^ 2 / 2) else 0) :=
      tsum_eq_sum fun N hN => by
        simp only [Finset.mem_range, not_lt] at hN; simp [show N ≠ 0 by omega, show N ≠ 1 by omega]
    rw [hts, Finset.sum_range_succ, Finset.sum_range_one]
    by_cases hr0 : r = 0 <;> simp [hr0, sub_eq_add_neg]
  have heq_on : Set.EqOn (fun v => S.sum (v * Real.exp (-v)))
      (fun v => if r = 0 then v else v - v ^ 2 / 2) (Set.Ioo (-1 / 12 : ℝ) 1) := by
    refine hS_an.eqOn_of_preconnected_of_frequently_eq hP_an isPreconnected_Ioo
      (by norm_num : (1 / 24 : ℝ) ∈ Set.Ioo (-1 / 12 : ℝ) 1) ?_
    have hnh : ∀ᶠ z in 𝓝[≠] (1 / 24 : ℝ), z ∈ Set.Ioo (0 : ℝ) (1 / 12) :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (by norm_num : (1 / 24 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 12)))
    exact (hnh.mono fun z hz => h_small z hz).frequently
  exact ⟨(hS_hasSum u hu).summable, by rw [(hS_hasSum u hu).tsum_eq]; exact heq_on hu⟩

/-- **`Devroye–Morin '03` Borel–Tanner Tree-Density Series (`borel_tanner_series`):**
For every `u ∈ (-1/12, 1)` (covering all subcritical dual branching ratios `u = 2 α (1 - ρ)`),
`∑_{k ≥ 1} k^{k-1}/k! (u e^{-u})^k = u` and `∑_{k ≥ 1} k^{k-2}/k! (u e^{-u})^k = u - u^2/2`. -/
theorem borel_tanner_series {u : ℝ} (hu : u ∈ Set.Ioo (-1 / 12 : ℝ) 1) :
    (Summable (fun k : ℕ => ((k + 1 : ℝ) ^ k / (Nat.factorial (k + 1) : ℝ)) * (u * Real.exp (-u)) ^ (k + 1)) ∧
      (∑' k : ℕ, ((k + 1 : ℝ) ^ k / (Nat.factorial (k + 1) : ℝ)) * (u * Real.exp (-u)) ^ (k + 1)) = u) ∧
    (Summable (fun k : ℕ => ((k + 1 : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ))) *
        (u * Real.exp (-u)) ^ (k + 1)) ∧
      (∑' k : ℕ, ((k + 1 : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ))) *
        (u * Real.exp (-u)) ^ (k + 1)) = u - u ^ 2 / 2) := by
  have h0 := borel_tanner_series_aux 0 (by omega) hu; have h1 := borel_tanner_series_aux 1 (by omega) hu
  simp only [pow_zero, mul_one, ↓reduceIte, pow_one, one_ne_zero] at h0 h1; exact ⟨h0, h1⟩

/-- Exact supercritical tree-density identity at `α > 1/2` (`μ_tree = (1 - ρ) - α (1 - ρ)^2`),
yielding strictly positive asymptotic stash excess `α - 1 + μ_tree = ρ (α (2 - ρ) - 1) > 0`. -/
theorem dm03_tree_density_identity {α ρ : ℝ} (hα : 1 / 2 < α) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : ρ = 1 - Real.exp (-2 * α * ρ)) :
    let μ_tree : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ k /
      ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ))) * (2 * α * Real.exp (-2 * α)) ^ (k + 1) / (2 * α)
    Summable (fun k : ℕ => ((k + 1 : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ))) *
        (2 * α * Real.exp (-2 * α)) ^ (k + 1) / (2 * α)) ∧
    μ_tree = (1 - ρ) - α * (1 - ρ) ^ 2 ∧
    0 < α - 1 + μ_tree := by
  obtain ⟨hdual, hexcess⟩ := dm03_subcritical_branching_dual hα hρ hfix; let u : ℝ := 2 * α * (1 - ρ)
  have hu_pos : 0 < u := mul_pos (by linarith) (by linarith [hρ.2])
  have hu_mem : u ∈ Set.Ioo (-1 / 12 : ℝ) 1 := ⟨by linarith, hdual⟩
  have hue : u * Real.exp (-u) = 2 * α * Real.exp (-2 * α) := by
    have h1 : 1 - ρ = Real.exp (-2 * α * ρ) := (by linarith); dsimp only [u]
    calc 2 * α * (1 - ρ) * Real.exp (-(2 * α * (1 - ρ)))
          = 2 * α * Real.exp (-2 * α * ρ) * Real.exp (-(2 * α * (1 - ρ))) := by rw [h1]
      _ = 2 * α * (Real.exp (-2 * α * ρ) * Real.exp (-(2 * α * (1 - ρ)))) := by ring
      _ = 2 * α * Real.exp (-2 * α) := by rw [← Real.exp_add]; congr 2; ring
  have hbt := (borel_tanner_series hu_mem).2; rw [hue] at hbt; have hsum : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ k /
      ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ))) * (2 * α * Real.exp (-2 * α)) ^ (k + 1) / (2 * α)) :=
    hbt.1.div_const (2 * α)
  refine ⟨hsum, ?_, ?_⟩
  · have hdiv : (∑' k : ℕ, ((k + 1 : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ))) *
        (2 * α * Real.exp (-2 * α)) ^ (k + 1) / (2 * α)) = (u - u ^ 2 / 2) / (2 * α) := by
      rw [tsum_div_const, hbt.2]
    rw [hdiv]; dsimp only [u]; field_simp [(by linarith : 2 * α ≠ 0)]
  · have hdiv : (∑' k : ℕ, ((k + 1 : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ))) *
        (2 * α * Real.exp (-2 * α)) ^ (k + 1) / (2 * α)) = (1 - ρ) - α * (1 - ρ) ^ 2 := by
      rw [tsum_div_const, hbt.2]; dsimp only [u]; field_simp [(by linarith : 2 * α ≠ 0)]
    rw [hdiv]; have hfact : α - 1 + ((1 - ρ) - α * (1 - ρ) ^ 2) = ρ * (α * (2 - ρ) - 1) := (by ring)
    rw [hfact]; exact mul_pos hρ.1 hexcess

/-- Predicate that `d : Fin (k - 1) → Fin k × Fin k` spans `Fin k` as a connected tree. -/
def IsConnectedCuckooTree (k : ℕ) (_hk : 0 < k) (d : Fin (k - 1) → Fin k × Fin k) : Prop :=
  ∀ u v : Fin k, subReach (toSingleTableCuckoo d) Finset.univ u v

private def pitmanRoots (k t : ℕ) (d : Fin t → Fin k × Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun r => ∀ i : Fin t, (d i).1 ≠ r

private def IsPitmanSeq (k : ℕ) : ∀ (t : ℕ), (Fin t → Fin k × Fin k) → Prop
  | 0, _ => True
  | t + 1, d =>
      IsPitmanSeq k t (Fin.init d) ∧
      (d (Fin.last t)).1 ∈ pitmanRoots k t (Fin.init d) ∧
      ¬ subReach (toSingleTableCuckoo (Fin.init d)) Finset.univ (d (Fin.last t)).1 (d (Fin.last t)).2

private theorem subReach_snoc_iff {k t : ℕ} (d₀ : Fin t → Fin k × Fin k) (e : Fin k × Fin k) (a b : Fin k) :
    subReach (toSingleTableCuckoo (Fin.snoc d₀ e)) Finset.univ a b ↔
      subReach (toSingleTableCuckoo d₀) Finset.univ a b ∨
      (subReach (toSingleTableCuckoo d₀) Finset.univ a e.1 ∧ subReach (toSingleTableCuckoo d₀) Finset.univ e.2 b) ∨
      (subReach (toSingleTableCuckoo d₀) Finset.univ a e.2 ∧
        subReach (toSingleTableCuckoo d₀) Finset.univ e.1 b) := by
  let d : Fin (t + 1) → Fin k × Fin k := Fin.snoc d₀ e; constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail x y _ hxy ih =>
        rcases hxy with ⟨i, _, hp⟩; refine Fin.lastCases (fun hp => ?_) (fun j hp => ?_) i hp
        · simp only [toSingleTableCuckoo, Fin.snoc_last] at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with hax | ⟨ha1, _⟩ | ⟨ha2, _⟩
            · exact Or.inr (Or.inl ⟨hax, Relation.ReflTransGen.refl⟩)
            · exact Or.inr (Or.inl ⟨ha1, Relation.ReflTransGen.refl⟩)
            · exact Or.inl ha2
          · rcases ih with hax | ⟨ha1, _⟩ | ⟨ha2, _⟩
            · exact Or.inr (Or.inr ⟨hax, Relation.ReflTransGen.refl⟩)
            · exact Or.inl ha1
            · exact Or.inr (Or.inr ⟨ha2, Relation.ReflTransGen.refl⟩)
        · simp only [toSingleTableCuckoo, Fin.snoc_castSucc] at hp
          have hxy0 : subReach (toSingleTableCuckoo d₀) Finset.univ x y :=
            Relation.ReflTransGen.single ⟨j, Finset.mem_univ _, hp⟩
          rcases ih with hax | ⟨ha1, h2x⟩ | ⟨ha2, h1x⟩
          · exact Or.inl (subReach_trans hax hxy0)
          · exact Or.inr (Or.inl ⟨ha1, subReach_trans h2x hxy0⟩)
          · exact Or.inr (Or.inr ⟨ha2, subReach_trans h1x hxy0⟩)
  · have hmono : ∀ {u v}, subReach (toSingleTableCuckoo d₀) Finset.univ u v →
        subReach (toSingleTableCuckoo d) Finset.univ u v := by
      intro u v huv; induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
          rcases hxy with ⟨j, _, hp⟩
          exact Relation.ReflTransGen.tail ih ⟨j.castSucc, Finset.mem_univ _, by
            simpa [toSingleTableCuckoo, d] using hp⟩
    have hlast : subReach (toSingleTableCuckoo d) Finset.univ e.1 e.2 :=
      Relation.ReflTransGen.single ⟨Fin.last t, Finset.mem_univ _, by simp [toSingleTableCuckoo, d]⟩
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hmono h
    · exact subReach_trans (hmono h1) (subReach_trans hlast (hmono h2))
    · exact subReach_trans (hmono h1) (subReach_trans (subReach_symm hlast) (hmono h2))

private theorem pitman_roots_inv {k : ℕ} : ∀ (t : ℕ), t ≤ k → ∀ (d : Fin t → Fin k × Fin k), IsPitmanSeq k t d →
    (pitmanRoots k t d).card = k - t ∧
      ∀ w : Fin k, ∃! r ∈ pitmanRoots k t d, subReach (toSingleTableCuckoo d) Finset.univ w r
  | 0, _, d, _ => by
      have hr : pitmanRoots k 0 d = Finset.univ := (by ext r; simp [pitmanRoots]); rw [hr]
      refine ⟨by simp, fun w => ⟨w, ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, ?_⟩⟩
      rintro r ⟨_, hwr⟩; induction hwr with
      | refl => rfl
      | @tail _ _ _ hxy _ => rcases hxy with ⟨i, _⟩; exact Fin.elim0 i
  | t + 1, ht, d, ⟨hpit, he_root, hnot⟩ => by
      let d₀ := Fin.init d; let e := d (Fin.last t); have hd_eq : Fin.snoc d₀ e = d := Fin.snoc_init_self d
      obtain ⟨hcard₀, huniq₀⟩ := pitman_roots_inv t (by omega) d₀ hpit
      have hroots_eq : pitmanRoots k (t + 1) d = (pitmanRoots k t d₀).erase e.1 := by
        ext r
        simp only [pitmanRoots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Fin.forall_fin_succ']
        exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩
      have hcard : (pitmanRoots k (t + 1) d).card = k - (t + 1) := by
        rw [hroots_eq, Finset.card_erase_of_mem he_root, hcard₀]; omega
      refine ⟨hcard, fun w => ?_⟩
      obtain ⟨rw, ⟨hrw_mem, hrw_reach⟩, _⟩ := huniq₀ w; obtain ⟨ru, ⟨hru_mem, hru_reach⟩, _⟩ := huniq₀ e.2
      have hru_ne : ru ≠ e.1 := (by intro heq; subst heq; exact hnot (subReach_symm hru_reach))
      have hd_reach : ∀ {a b}, subReach (toSingleTableCuckoo d₀) Finset.univ a b →
          subReach (toSingleTableCuckoo d) Finset.univ a b := fun h => by
        rw [← hd_eq, subReach_snoc_iff]; exact Or.inl h
      have he_reach : subReach (toSingleTableCuckoo d) Finset.univ e.1 e.2 := by
        rw [← hd_eq, subReach_snoc_iff]; exact Or.inr (Or.inl ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩)
      have huniq_step : ∀ {r₁ r₂}, r₁ ∈ (pitmanRoots k t d₀).erase e.1 → r₂ ∈ (pitmanRoots k t d₀).erase e.1 →
          subReach (toSingleTableCuckoo d) Finset.univ r₁ r₂ → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₂ h12; rw [← hd_eq, subReach_snoc_iff] at h12; have hr₁₀ := (Finset.mem_erase.mp hr₁).2
        have hr₂₀ := (Finset.mem_erase.mp hr₂).2; rcases h12 with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · obtain ⟨_, _, hr₀u⟩ := huniq₀ r₁
          exact (hr₀u r₁ ⟨hr₁₀, Relation.ReflTransGen.refl⟩).trans (hr₀u r₂ ⟨hr₂₀, h⟩).symm
        · obtain ⟨_, _, hr₀u⟩ := huniq₀ r₁
          exact absurd ((hr₀u r₁ ⟨hr₁₀, Relation.ReflTransGen.refl⟩).trans
            (hr₀u e.1 ⟨he_root, h1⟩).symm) (Finset.mem_erase.mp hr₁).1
        · obtain ⟨_, _, hr₀u⟩ := huniq₀ e.1
          exact absurd ((hr₀u r₂ ⟨hr₂₀, h2⟩).trans
            (hr₀u e.1 ⟨he_root, Relation.ReflTransGen.refl⟩).symm) (Finset.mem_erase.mp hr₂).1
      by_cases hrwe : rw = e.1
      · have hru_w : subReach (toSingleTableCuckoo d) Finset.univ w ru :=
          subReach_trans (hd_reach (hrwe ▸ hrw_reach)) (subReach_trans he_reach (hd_reach hru_reach))
        refine ⟨ru, ⟨by rw [hroots_eq]; exact Finset.mem_erase.mpr ⟨hru_ne, hru_mem⟩, hru_w⟩, ?_⟩
        intro r' ⟨hr', hwr'⟩; rw [hroots_eq] at hr'
        exact huniq_step hr' (Finset.mem_erase.mpr ⟨hru_ne, hru_mem⟩) (subReach_trans (subReach_symm hwr') hru_w)
      · refine ⟨rw, ⟨by rw [hroots_eq]; exact Finset.mem_erase.mpr ⟨hrwe, hrw_mem⟩, hd_reach hrw_reach⟩, ?_⟩
        intro r' ⟨hr', hwr'⟩; rw [hroots_eq] at hr'; exact huniq_step hr' (Finset.mem_erase.mpr ⟨hrwe, hrw_mem⟩)
          (subReach_trans (subReach_symm hwr') (hd_reach hrw_reach))

private theorem pitman_seq_card {k : ℕ} (hk : 0 < k) : ∀ (t : ℕ), t ≤ k →
    (Finset.univ.filter fun d : Fin t → Fin k × Fin k => IsPitmanSeq k t d).card =
      k ^ t * ∏ j ∈ Finset.range t, (k - 1 - j)
  | 0, _ => by
      have : (Finset.univ.filter fun d : Fin 0 → Fin k × Fin k => IsPitmanSeq k 0 d) = Finset.univ := by
        ext d; simp [IsPitmanSeq]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp
  | t + 1, ht => by
      let filt₀ := Finset.univ.filter fun d₀ : Fin t → Fin k × Fin k => IsPitmanSeq k t d₀
      have hcard : (Finset.univ.filter fun d : Fin (t + 1) → Fin k × Fin k => IsPitmanSeq k (t + 1) d).card =
          ∑ d₀ ∈ filt₀, (Finset.univ.filter fun e : Fin k × Fin k =>
            e.1 ∈ pitmanRoots k t d₀ ∧ ¬ subReach (toSingleTableCuckoo d₀) Finset.univ e.1 e.2).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_nbij' (fun d => ⟨Fin.init d, d (Fin.last t)⟩) (fun p => Fin.snoc p.1 p.2)
          (fun d hd => by
            rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2, h3⟩
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h3⟩⟩)
          (fun p hp => by
            rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩; rcases (Finset.mem_filter.mp hp2).2 with ⟨h2, h3⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [IsPitmanSeq, Fin.init_snoc, Fin.snoc_last] using
              And.intro (Finset.mem_filter.mp hp1).2 ⟨h2, h3⟩)
          (fun d _ => Fin.snoc_init_self d)
          (fun ⟨d₀, e⟩ _ => by refine Sigma.ext ?_ (by simp); funext i; simp [Fin.init])
      have hfiber : ∀ d₀ ∈ filt₀, (Finset.univ.filter fun e : Fin k × Fin k =>
            e.1 ∈ pitmanRoots k t d₀ ∧ ¬ subReach (toSingleTableCuckoo d₀) Finset.univ e.1 e.2).card =
          k * (k - 1 - t) := fun d₀ hd₀ => by
        obtain ⟨hcard₀, huniq₀⟩ := pitman_roots_inv t (by omega) d₀ (Finset.mem_filter.mp hd₀).2
        have hfib_u : (Finset.univ.filter fun e : Fin k × Fin k =>
              e.1 ∈ pitmanRoots k t d₀ ∧ ¬ subReach (toSingleTableCuckoo d₀) Finset.univ e.1 e.2).card =
            ∑ u : Fin k, ((pitmanRoots k t d₀).filter
              (fun v => ¬ subReach (toSingleTableCuckoo d₀) Finset.univ v u)).card := by
          rw [← Finset.card_sigma]; refine Finset.card_nbij' (fun e => ⟨e.2, e.1⟩) (fun p => (p.2, p.1))
            (fun e he => by
              rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
              exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨h1, h2⟩⟩)
            (fun p hp => by
              rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩; rcases Finset.mem_filter.mp hp2 with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
            (fun ⟨_, _⟩ _ => rfl) (fun ⟨_, _⟩ _ => rfl)
        rw [hfib_u]; have heach_u : ∀ u : Fin k, ((pitmanRoots k t d₀).filter
              (fun v => ¬ subReach (toSingleTableCuckoo d₀) Finset.univ v u)).card = k - 1 - t := fun u => by
          obtain ⟨ru, ⟨hru_mem, hru_reach⟩, hru_uniq⟩ := huniq₀ u; have hflt : (pitmanRoots k t d₀).filter
              (fun v => ¬ subReach (toSingleTableCuckoo d₀) Finset.univ v u) =
              (pitmanRoots k t d₀).erase ru := by
            ext v; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨hv, hnot⟩ => ⟨fun h => hnot (h ▸ subReach_symm hru_reach), hv⟩,
              fun ⟨hne, hv⟩ => ⟨hv, fun hvu => hne (hru_uniq v ⟨hv, subReach_symm hvu⟩)⟩⟩
          rw [hflt, Finset.card_erase_of_mem hru_mem, hcard₀]; omega
        rw [Finset.sum_congr rfl fun u _ => heach_u u, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [hcard, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
        pitman_seq_card hk t (by omega), Finset.prod_range_succ, pow_succ]
      ring

private theorem isPitmanSeq_prefix {k : ℕ} : ∀ {s : ℕ} (d : Fin s → Fin k × Fin k),
    IsPitmanSeq k s d → ∀ {q : ℕ} (hq : q ≤ s), IsPitmanSeq k q (fun j : Fin q => d ⟨j.1, lt_of_lt_of_le j.2 hq⟩)
  | s, d, hd, q, hq => by
      rcases eq_or_lt_of_le hq with rfl | hlt
      · exact hd
      · cases s with
        | zero => omega
        | succ s' => exact isPitmanSeq_prefix (Fin.init d) hd.1 (by omega)

private theorem tree_edge_cut {k : ℕ} (hk : 0 < k) (d' : Fin (k - 1) → Fin k × Fin k)
    (htree : IsConnectedCuckooTree k hk d') (i : Fin (k - 1)) :
    ¬ subReach (toSingleTableCuckoo d') (Finset.univ.erase i) (d' i).1 (d' i).2 := by
  intro hconn; let G := toSingleTableCuckoo d'; let E' := Finset.univ.erase i
  have hreach_all : ∀ u v : Fin k, subReach G E' u v := fun u v =>
    subReach_erase_of_conn (fun j _ hne => Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hconn (htree u v)
  let v₀ : Fin k := ⟨0, hk⟩; have hC₀ : compOf G E' v₀ = Finset.univ := by
    ext w; rw [mem_compOf_iff]; exact ⟨fun _ => Finset.mem_univ _, fun _ => hreach_all v₀ w⟩
  have hmem : Finset.univ ∈ compSet G E' := hC₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₀)
  have hle := comp_card_le_compEdges_add_one G E' hmem
  have hEc : (compEdges G E' Finset.univ).card ≤ E'.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hE'_card : E'.card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 2 ≤ k := (by have := i.isLt; omega); omega
  rw [Finset.card_univ, Fintype.card_fin] at hle; have h2k : 2 ≤ k := (by have := i.isLt; omega); omega

private theorem tree_side_dichotomy {k : ℕ} (hk : 0 < k) (d' : Fin (k - 1) → Fin k × Fin k)
    (htree : IsConnectedCuckooTree k hk d') (i : Fin (k - 1)) (w : Fin k) :
    subReach (toSingleTableCuckoo d') (Finset.univ.erase i) (d' i).1 w ∨
      subReach (toSingleTableCuckoo d') (Finset.univ.erase i) (d' i).2 w := by
  have h := htree (d' i).1 w; induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
      rcases hxy with ⟨j, _, hp⟩
      by_cases hji : j = i
      · subst hji
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr Relation.ReflTransGen.refl
        · exact Or.inl Relation.ReflTransGen.refl
      · have hjE : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
        have hstep : subReach (toSingleTableCuckoo d') (Finset.univ.erase i) x y :=
          Relation.ReflTransGen.single ⟨j, hjE, hp⟩
        exact ih.imp (fun h => subReach_trans h hstep) (fun h => subReach_trans h hstep)

/-- **`Pitman '99` Labeled-Tree Lower Bound (`pitman_labeled_tree_lb`):**
For every `k ≥ 1`, `k^{k-1} (k-1)! 2^{k-1} ≤ k * #{d : Fin (k-1) → Fin k × Fin k | IsConnectedCuckooTree}`. -/
theorem pitman_labeled_tree_lb (k : ℕ) (hk : 0 < k) :
    (k : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1) ≤
      (k : ℝ) * ((Finset.univ.filter fun d : Fin (k - 1) → Fin k × Fin k =>
        IsConnectedCuckooTree k hk d).card : ℝ) := by
  let pitSet := Finset.univ.filter fun d : Fin (k - 1) → Fin k × Fin k => IsPitmanSeq k (k - 1) d
  let treeSet := Finset.univ.filter fun d : Fin (k - 1) → Fin k × Fin k => IsConnectedCuckooTree k hk d
  have hpit_card : pitSet.card = k ^ (k - 1) * Nat.factorial (k - 1) := by
    have h1 := pitman_seq_card hk (k - 1) (Nat.sub_le k 1)
    have hprod : ∏ j ∈ Finset.range (k - 1), (k - 1 - j) = Nat.factorial (k - 1) := by
      have aux : ∀ m : ℕ, ∏ j ∈ Finset.range m, (m - j) = Nat.factorial m := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.prod_range_succ']; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.factorial_succ, ih]
            ring
      exact aux (k - 1)
    rw [hprod] at h1; exact h1
  let flipEdges (σ : Fin (k - 1) → Bool) (d : Fin (k - 1) → Fin k × Fin k) :
      Fin (k - 1) → Fin k × Fin k := fun i => if σ i then (d i).swap else d i
  have hconn_pit : ∀ {d : Fin (k - 1) → Fin k × Fin k} (_hd : IsPitmanSeq k (k - 1) d),
      IsConnectedCuckooTree k hk d := fun {d} hd u v => by
    obtain ⟨hc, hu⟩ := pitman_roots_inv (k - 1) (Nat.sub_le k 1) d hd
    have hc1 : (pitmanRoots k (k - 1) d).card = 1 := by omega
    obtain ⟨ru, ⟨hru_mem, hur⟩, _⟩ := hu u; obtain ⟨rv, ⟨hrv_mem, hvr⟩, _⟩ := hu v
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hc1; have hru : ru = r₀ := Finset.mem_singleton.mp (hr₀ ▸ hru_mem)
    have hrv : rv = r₀ := Finset.mem_singleton.mp (hr₀ ▸ hrv_mem)
    rw [hru] at hur; rw [hrv] at hvr; exact subReach_trans hur (subReach_symm hvr)
  have hsubReach_flip : ∀ (σ : Fin (k - 1) → Bool) (d : Fin (k - 1) → Fin k × Fin k)
      (E : Finset (Fin (k - 1))) {u v : Fin k},
      subReach (toSingleTableCuckoo d) E u v ↔
        subReach (toSingleTableCuckoo (flipEdges σ d)) E u v := fun σ d E _ _ => by
    have hfwd : ∀ {A B : Fin (k - 1) → Fin k × Fin k}, (∀ i, A i = B i ∨ A i = (B i).swap) →
        ∀ {x y}, subReach (toSingleTableCuckoo A) E x y → subReach (toSingleTableCuckoo B) E x y := fun hAB =>
      subReach_map (fun v => v) fun ⟨i, hi, hp⟩ => ⟨i, hi, by
        rcases hAB i with h | h <;> dsimp only [toSingleTableCuckoo] at hp ⊢
        · rwa [← h]
        · rw [h, Prod.fst_swap, Prod.snd_swap] at hp
          exact hp.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
    exact ⟨hfwd fun i => by dsimp only [flipEdges]; split_ifs <;> simp,
      hfwd fun i => by dsimp only [flipEdges]; split_ifs <;> simp⟩
  let rootOf (d : Fin (k - 1) → Fin k × Fin k) : Fin k :=
    if hd : (pitmanRoots k (k - 1) d).Nonempty then hd.choose else ⟨0, hk⟩
  have hrootOf_mem : ∀ {d}, IsPitmanSeq k (k - 1) d → rootOf d ∈ pitmanRoots k (k - 1) d := fun {d} hd => by
    obtain ⟨hc, _⟩ := pitman_roots_inv (k - 1) (Nat.sub_le k 1) d hd
    have hne : (pitmanRoots k (k - 1) d).Nonempty := Finset.card_pos.mp (by omega)
    simpa [rootOf, hne] using hne.choose_spec
  have hnot_head : ∀ {d}, IsPitmanSeq k (k - 1) d → ∀ i : Fin (k - 1),
      ¬ subReach (toSingleTableCuckoo d) (Finset.univ.erase i) (d i).1 (rootOf d) := by
    intro d hd i; let E (t : ℕ) : Finset (Fin (k - 1)) := Finset.univ.filter fun j => j.1 < t ∧ j ≠ i
    let F (t : ℕ) : Finset (Fin (k - 1)) := Finset.univ.filter fun j => j.1 < t
    let pref (t : ℕ) (ht : t ≤ k - 1) : Fin t → Fin k × Fin k := fun j => d ⟨j.1, lt_of_lt_of_le j.2 ht⟩
    have hF_equiv : ∀ t (ht : t ≤ k - 1) {a b : Fin k}, subReach (toSingleTableCuckoo d) (F t) a b ↔
          subReach (toSingleTableCuckoo (pref t ht)) Finset.univ a b := fun t ht _ _ =>
      ⟨subReach_map id fun ⟨j, hjF, hp⟩ => ⟨⟨j.1, (Finset.mem_filter.mp hjF).2⟩, Finset.mem_univ _, hp⟩,
       subReach_map id fun ⟨j, _, hp⟩ =>
         ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, hp⟩⟩
    have hroots_distinct : ∀ {t} (ht : t ≤ k - 1) {r₁ r₂ : Fin k},
        r₁ ∈ pitmanRoots k t (pref t ht) → r₂ ∈ pitmanRoots k t (pref t ht) →
        r₁ ≠ r₂ → ¬ subReach (toSingleTableCuckoo d) (F t) r₁ r₂ := by
      intro t ht r₁ r₂ hr₁ hr₂ hne hreach
      obtain ⟨_, hu⟩ := pitman_roots_inv t (le_trans ht (Nat.sub_le k 1)) (pref t ht) (isPitmanSeq_prefix d hd ht)
      obtain ⟨_, _, hru⟩ := hu r₁
      exact hne ((hru r₁ ⟨hr₁, Relation.ReflTransGen.refl⟩).trans (hru r₂ ⟨hr₂, (hF_equiv t ht).mp hreach⟩).symm)
    have hinv_t : ∀ t, i.1 + 1 ≤ t → t ≤ k - 1 → ∀ z : Fin k, (∀ j : Fin (k - 1), j.1 < t → (d j).1 ≠ z) →
        ¬ subReach (toSingleTableCuckoo d) (E t) (d i).1 z := by
      intro t hti htk; induction t with
      | zero => omega
      | succ t ih =>
          intro z hz
          by_cases hbase : t = i.1
          · subst hbase
            have hE_eq : E (i.1 + 1) = F i.1 := by
              ext j; simp only [E, F, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) (Fin.val_ne_of_ne h2),
                fun h1 => ⟨Nat.lt_succ_of_lt h1, fun he => (he ▸ h1).false⟩⟩
            rw [hE_eq]; exact hroots_distinct i.2.le (isPitmanSeq_prefix d hd (Nat.succ_le_of_lt i.2)).2.1
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hz ⟨j.1, lt_of_lt_of_le j.2 i.2.le⟩
                (Nat.lt_succ_of_lt j.2)⟩) (hz i (Nat.lt_succ_self i.1))
          · have hti' : i.1 + 1 ≤ t := by omega
            let eIdx : Fin (k - 1) := ⟨t, htk⟩; have he_ne : eIdx ≠ i := fun h => hbase (congrArg Fin.val h)
            have hE_ins : E (t + 1) = insert eIdx (E t) := by
              ext j; simp only [E, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
              · rintro ⟨hj_lt, hji⟩; by_cases hje : j = eIdx
                · exact Or.inl hje
                · right; exact ⟨by have : j.1 ≠ t := fun h => hje (Fin.ext h); omega, hji⟩
              · rintro (rfl | ⟨hj_lt, hji⟩) <;>
                  [exact ⟨Nat.lt_succ_self t, he_ne⟩; exact ⟨Nat.lt_succ_of_lt hj_lt, hji⟩]
            have he_root := (isPitmanSeq_prefix d hd htk).2.1
            have hz_root : z ∈ pitmanRoots k t (pref t (by omega)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hz ⟨j.1, by omega⟩ (Nat.lt_succ_of_lt j.2)⟩
            have ih1 := ih hti' (by omega) (d eIdx).1 fun j hj => (Finset.mem_filter.mp he_root).2 ⟨j.1, hj⟩
            have ih2 := ih hti' (by omega) z fun j hj => hz j (Nat.lt_succ_of_lt hj)
            have hnot_ez : ¬ subReach (toSingleTableCuckoo d) (E t) (d eIdx).1 z := fun h =>
              hroots_distinct (by omega) he_root hz_root (hz eIdx (Nat.lt_succ_self t))
                (subReach_mono (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩) h)
            rw [hE_ins, subReach_insert_iff]; rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exact ih2 h
            · exact ih1 h1
            · exact hnot_ez h2
    have hE_full : E (k - 1) = Finset.univ.erase i := by
      ext j; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, j.2, and_true]
    rw [← hE_full]; exact hinv_t (k - 1) i.2 le_rfl (rootOf d) fun j _ => (Finset.mem_filter.mp (hrootOf_mem hd)).2 j
  have hne_endpoints : ∀ {d}, IsPitmanSeq k (k - 1) d → ∀ i : Fin (k - 1), (d i).1 ≠ (d i).2 := by
    intro d hd i heq; have hd_sub := hconn_pit hd (d i).1 (rootOf d)
    rcases tree_side_dichotomy hk d (hconn_pit hd) i (rootOf d) with h1 | h2
    · exact hnot_head hd i h1
    · rw [← heq] at h2; exact hnot_head hd i h2
  let Sdom := pitSet ×ˢ (Finset.univ : Finset (Fin (k - 1) → Bool))
  have hinj : Set.InjOn (fun p : (Fin (k - 1) → Fin k × Fin k) × (Fin (k - 1) → Bool) =>
      (flipEdges p.2 p.1, rootOf p.1)) (Sdom : Set _) := by
    intro ⟨d₁, σ₁⟩ hp₁ ⟨d₂, σ₂⟩ hp₂ heq; rcases Finset.mem_product.mp hp₁ with ⟨hd₁, _⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hd₂, _⟩
    have hd₁p : IsPitmanSeq k (k - 1) d₁ := (Finset.mem_filter.mp hd₁).2
    have hd₂p : IsPitmanSeq k (k - 1) d₂ := (Finset.mem_filter.mp hd₂).2
    have hflip_eq : flipEdges σ₁ d₁ = flipEdges σ₂ d₂ := congrArg Prod.fst heq
    have hroot_eq : rootOf d₁ = rootOf d₂ := congrArg Prod.snd heq; let d' := flipEdges σ₁ d₁
    have htree' : IsConnectedCuckooTree k hk d' := fun u v =>
      (hsubReach_flip σ₁ d₁ Finset.univ).mp (hconn_pit hd₁p u v)
    have hd_eq : d₁ = d₂ := funext fun i => by
      have h1_not : ¬ subReach (toSingleTableCuckoo d') (Finset.univ.erase i) (d₁ i).1 (rootOf d₁) := fun h =>
        hnot_head hd₁p i ((hsubReach_flip σ₁ d₁ (Finset.univ.erase i)).mpr h)
      have h2_not : ¬ subReach (toSingleTableCuckoo d') (Finset.univ.erase i) (d₂ i).1 (rootOf d₁) := fun h =>
        hnot_head hd₂p i ((hsubReach_flip σ₂ d₂ (Finset.univ.erase i)).mpr (hflip_eq ▸ hroot_eq ▸ h))
      have h1_dich := tree_side_dichotomy hk d' htree' i (rootOf d₁)
      have hpair : d' i = d₁ i ∨ d' i = (d₁ i).swap := by dsimp only [d', flipEdges]; split_ifs <;> simp
      have hpair2 : d' i = d₂ i ∨ d' i = (d₂ i).swap := by
        dsimp only [d']; rw [hflip_eq]; dsimp only [flipEdges]; split_ifs <;> simp
      have h1_yes : subReach (toSingleTableCuckoo d') (Finset.univ.erase i) (d₁ i).2 (rootOf d₁) := by
        rcases hpair with h | h <;> rw [h] at h1_dich <;>
          [exact h1_dich.resolve_left h1_not; exact h1_dich.resolve_right h1_not]
      have h2_yes : subReach (toSingleTableCuckoo d') (Finset.univ.erase i) (d₂ i).2 (rootOf d₁) := by
        rcases hpair2 with h | h <;> rw [h] at h1_dich <;>
          [exact h1_dich.resolve_left h2_not; exact h1_dich.resolve_right h2_not]
      have hset : (d₂ i).1 = (d₁ i).1 ∧ (d₂ i).2 = (d₁ i).2 := by
        rcases hpair with h₁ | h₁ <;> rcases hpair2 with h₂ | h₂ <;> have he := h₁.symm.trans h₂
        · exact ⟨congrArg Prod.fst he.symm, congrArg Prod.snd he.symm⟩
        · exfalso; apply h1_not; rw [congrArg Prod.fst he]; exact h2_yes
        · exfalso; apply h2_not; rw [← congrArg Prod.fst he]; exact h1_yes
        · have he' := congrArg Prod.swap he; simp only [Prod.swap_swap] at he'
          exact ⟨congrArg Prod.fst he'.symm, congrArg Prod.snd he'.symm⟩
      exact Prod.ext hset.1.symm hset.2.symm
    subst hd_eq; have hσ_eq : σ₁ = σ₂ := funext fun i => by
      have hi := congrFun hflip_eq i; have hne := hne_endpoints hd₁p i
      cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp only [flipEdges, h1, h2, ↓reduceIte] at hi
      · rfl
      · exfalso; exact hne (congrArg Prod.fst hi)
      · exfalso; exact hne (congrArg Prod.fst hi).symm
      · rfl
    exact Prod.ext rfl hσ_eq
  have hmaps : ∀ p ∈ Sdom,
      (flipEdges p.2 p.1, rootOf p.1) ∈ treeSet ×ˢ (Finset.univ : Finset (Fin k)) := by
    rintro ⟨d, σ⟩ hp; rcases Finset.mem_product.mp hp with ⟨hd, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun u v => (hsubReach_flip σ d Finset.univ).mp (hconn_pit (Finset.mem_filter.mp hd).2 u v)⟩, Finset.mem_univ _⟩
  have hcard_le := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_product, hpit_card, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at hcard_le
  have hR : ((k ^ (k - 1) * Nat.factorial (k - 1) * 2 ^ (k - 1) : ℕ) : ℝ) ≤
      ((treeSet.card * k : ℕ) : ℝ) := by exact_mod_cast hcard_le
  push_cast at hR; linarith

private theorem minStash_bounded_diff_one {n M : ℕ} (h : Fin n → Fin M × Fin M) (i : Fin n) (v : Fin M × Fin M) :
    |(minStash (toSingleTableCuckoo (Function.update h i v)) : ℝ) - (minStash (toSingleTableCuckoo h) : ℝ)| ≤ 1 := by
  have hstep : ∀ (f : Fin n → Fin M × Fin M) (j : Fin n) (w : Fin M × Fin M),
      minStash (toSingleTableCuckoo (Function.update f j w)) ≤ minStash (toSingleTableCuckoo f) + 1 := by
    intro f j w; rw [minStash_le_iff]
    obtain ⟨S, hScard, loc, hloc⟩ := (minStash_le_iff (toSingleTableCuckoo f) _).mp le_rfl
    refine ⟨insert j S, le_trans (Finset.card_insert_le j S) (by omega), loc, ?_⟩
    constructor
    · intro k hk
      have hkS : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
      have hkj : k ≠ j := fun h => hk (h ▸ Finset.mem_insert_self j S)
      simpa [toSingleTableCuckoo, CuckooGraph.choices, Function.update, hkj] using hloc.1 k hkS
    · intro k₁ hk₁ k₂ hk₂ heq
      exact hloc.2 k₁ (fun h => hk₁ (Finset.mem_insert_of_mem h))
        k₂ (fun h => hk₂ (Finset.mem_insert_of_mem h)) heq
  have h1 := hstep h i v; have h2 := hstep (Function.update h i v) i (h i)
  rw [Function.update_idem, Function.update_eq_self] at h2; rw [abs_le]
  constructor <;> linarith [show (minStash (toSingleTableCuckoo (Function.update h i v)) : ℝ) ≤
      (minStash (toSingleTableCuckoo h) : ℝ) + 1 by exact_mod_cast h1,
    show (minStash (toSingleTableCuckoo h) : ℝ) ≤
      (minStash (toSingleTableCuckoo (Function.update h i v)) : ℝ) + 1 by exact_mod_cast h2]

private theorem minStash_prefix_le {n₀ n M : ℕ} (hle : n₀ ≤ n) (h : Fin n → Fin M × Fin M) :
    minStash (toSingleTableCuckoo (fun i : Fin n₀ => h ⟨i.1, lt_of_lt_of_le i.2 hle⟩)) ≤
      minStash (toSingleTableCuckoo h) := by
  rw [minStash_le_iff]; obtain ⟨S, hScard, loc, hloc⟩ := (minStash_le_iff (toSingleTableCuckoo h) _).mp le_rfl
  let S₀ : Finset (Fin n₀) := Finset.univ.filter fun i => ⟨i.1, lt_of_lt_of_le i.2 hle⟩ ∈ S
  have hS₀_le : S₀.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun i => ⟨i.1, lt_of_lt_of_le i.2 hle⟩)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ heq => by simpa [Fin.ext_iff] using heq)
  refine ⟨S₀, le_trans hS₀_le hScard, fun i => loc ⟨i.1, lt_of_lt_of_le i.2 hle⟩, ?_⟩
  constructor
  · intro i hi
    have hiS : ⟨i.1, lt_of_lt_of_le i.2 hle⟩ ∉ S := fun hm => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    exact hloc.1 _ hiS
  · intro i₁ hi₁ i₂ hi₂ heq
    have he := hloc.2 _ (fun hm => hi₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
      _ (fun hm => hi₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)) heq
    exact by simpa [Fin.ext_iff] using he

private theorem half_exp_add_neg_le_sq (t : ℝ) : (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  suffices h : ∀ u : ℝ, 0 ≤ u → (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · simpa [add_comm, neg_neg, neg_sq] using h (-t) (neg_nonneg.mpr ht)
  intro u hu; let g : ℝ → ℝ := fun a => Real.exp (-(a ^ 2 / 2)) * ((Real.exp a + Real.exp (-a)) / 2)
  have hg_der : ∀ a : ℝ, HasDerivAt g
      (Real.exp (-(a ^ 2 / 2)) * (((1 - a) * Real.exp a - (1 + a) * Real.exp (-a)) / 2)) a := fun a => by
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-a)) a := by
      convert (hasDerivAt_neg a).exp using 1; ring
    have h1 : HasDerivAt (fun s => Real.exp (-(s ^ 2 / 2))) (Real.exp (-(a ^ 2 / 2)) * (-a)) a := by
      convert ((hasDerivAt_pow 2 a).div_const 2).fun_neg.exp using 1; ring
    have h3 := h1.fun_mul (((Real.hasDerivAt_exp a).fun_add he).div_const 2)
    change HasDerivAt g _ a at h3; convert h3 using 1; ring
  have hk_nonpos : ∀ a : ℝ, 0 ≤ a → (1 - a) * Real.exp a - (1 + a) * Real.exp (-a) ≤ 0 := by
    let k : ℝ → ℝ := fun a => (1 - a) * Real.exp a - (1 + a) * Real.exp (-a)
    have hk_der : ∀ a : ℝ, HasDerivAt k (-a * (Real.exp a - Real.exp (-a))) a := fun a => by
      have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-a)) a := by
        convert (hasDerivAt_neg a).exp using 1; ring
      have h3 := (((hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_id' a)).fun_mul (Real.hasDerivAt_exp a)).fun_sub
        (((hasDerivAt_const a (1 : ℝ)).fun_add (hasDerivAt_id' a)).fun_mul he)
      change HasDerivAt k _ a at h3; convert h3 using 1; ring
    have hk_anti : AntitoneOn k (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun a _ => (hk_der a).continuousAt.continuousWithinAt)
      (fun a _ => (hk_der a).differentiableAt.differentiableWithinAt) fun a ha => by
        rw [interior_Ici] at ha; rw [(hk_der a).deriv]
        nlinarith [Set.mem_Ioi.mp ha, Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp ha] : -a ≤ a)]
    intro a ha; simpa [k] using hk_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  have hg_anti : AntitoneOn g (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun a _ => (hg_der a).continuousAt.continuousWithinAt)
    (fun a _ => (hg_der a).differentiableAt.differentiableWithinAt) fun a ha => by
      rw [interior_Ici] at ha; rw [(hg_der a).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (div_nonpos_of_nonpos_of_nonneg (hk_nonpos a ha.le) (by norm_num))
  have hle := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, one_mul] at hle
  have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (u ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm; linarith

private theorem hoeffding_unit_mgf {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ)
    (hmean : unifExpect X = 0) (hbnd : ∀ a, |X a| ≤ 1) (s : ℝ) :
    unifExpect (fun a => Real.exp (s * X a)) ≤ Real.exp (s ^ 2 / 2) := by
  have hsec : ∀ x : ℝ, |x| ≤ 1 → Real.exp (s * x) ≤
      (Real.exp s + Real.exp (-s)) / 2 + x * (Real.exp s - Real.exp (-s)) / 2 := fun x hx => by
    have hlo := (abs_le.mp hx).1; have hhi := (abs_le.mp hx).2; have hθ0 : 0 ≤ (1 + x) / 2 := by linarith
    have hθ1 : 0 ≤ 1 - (1 + x) / 2 := by linarith
    have hc := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ (-s)) hθ0 hθ1 (by ring)
    simp only [smul_eq_mul, show (1 + x) / 2 * s + (1 - (1 + x) / 2) * (-s) = s * x by ring] at hc
    linarith [show (1 + x) / 2 * Real.exp s + (1 - (1 + x) / 2) * Real.exp (-s) =
      (Real.exp s + Real.exp (-s)) / 2 + x * (Real.exp s - Real.exp (-s)) / 2 by ring]
  have hev : unifExpect (fun a => (Real.exp s + Real.exp (-s)) / 2 + X a * (Real.exp s - Real.exp (-s)) / 2) =
      (Real.exp s + Real.exp (-s)) / 2 := by
    unfold unifExpect at hmean ⊢; have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hsum0 : ∑ a : Ω, X a = 0 := (div_eq_zero_iff.mp hmean).resolve_right hcard
    have hsumx : ∑ a : Ω, X a * (Real.exp s - Real.exp (-s)) / 2 =
        ((Real.exp s - Real.exp (-s)) / 2) * ∑ a : Ω, X a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hsumx, hsum0, mul_zero, add_zero, mul_div_cancel_left₀ _ hcard]
  exact ((unifExpect_mono fun a => hsec (X a) (hbnd a)).trans_eq hev).trans (half_exp_add_neg_le_sq s)

private theorem mcdiarmid_mgf {Ω : Type*} [Fintype Ω] [Nonempty Ω] : ∀ {n : ℕ} (f : (Fin n → Ω) → ℝ),
    (∀ x i a, |f (Function.update x i a) - f x| ≤ 1) →
    ∀ s : ℝ, unifExpect (fun x => Real.exp (s * (f x - unifExpect f))) ≤ Real.exp ((n : ℝ) * s ^ 2 / 2)
  | 0, f, _, s => by
      have h0 : ∀ x : Fin 0 → Ω, f x - unifExpect f = 0 := fun x => by
        have hsub : ∀ y : Fin 0 → Ω, f y = f x := fun y => congrArg f (Subsingleton.elim y x)
        unfold unifExpect; simp [hsub]
      unfold unifExpect; simp
  | n + 1, f, hdiff, s => by
      let g : (Fin n → Ω) → ℝ := fun y => unifExpect (fun a => f (Fin.snoc y a))
      let hsnoc_eq : (Fin (n + 1) → Ω) ≃ (Fin n → Ω) × Ω :=
        { toFun := fun x => (Fin.init x, x (Fin.last n)), invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun x => Fin.snoc_init_self x
          right_inv := fun ⟨y, a⟩ => by dsimp only; exact Prod.ext (by funext i; simp [Fin.init]) (by simp) }
      have hsum_split : ∀ φ : (Fin (n + 1) → Ω) → ℝ,
          unifExpect φ = unifExpect (fun y : Fin n → Ω => unifExpect (fun a : Ω => φ (Fin.snoc y a))) := by
        intro φ; unfold unifExpect
        rw [← Equiv.sum_comp hsnoc_eq.symm, Fintype.sum_prod_type, Fintype.card_fun, Fintype.card_fin,
          pow_succ, Nat.cast_mul, ← Finset.sum_div, Finset.sum_div, ← Finset.sum_div]
        have hsymm : ∀ y a, hsnoc_eq.symm (y, a) = Fin.snoc y a := fun _ _ => rfl
        simp_rw [hsymm, Finset.sum_div, Fintype.card_fun, Fintype.card_fin]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hg_exp : unifExpect g = unifExpect f := (hsum_split f).symm
      have hg_diff : ∀ y i b, |g (Function.update y i b) - g y| ≤ 1 := fun y i b => by
        dsimp only [g]; unfold unifExpect; have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
        rw [div_sub_div_same, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_one hpos]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hterm : ∀ a : Ω, |f (Fin.snoc (Function.update y i b) a) - f (Fin.snoc y a)| ≤ 1 := fun a => by
          have heq : Fin.snoc (Function.update y i b) a =
              Function.update (Fin.snoc y a : Fin (n + 1) → Ω) i.castSucc b := by
            ext j
            refine Fin.lastCases ?_ (fun k => ?_) j
            · have hne : Fin.last n ≠ i.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last i)
              simp [Function.update, hne]
            · by_cases hki : k = i <;> simp [Function.update, hki, Fin.castSucc_inj]
          rw [heq]; exact hdiff _ _ _
        exact (Finset.sum_le_sum fun a _ => hterm a).trans (by simp)
      have hstep : ∀ y : Fin n → Ω,
          unifExpect (fun a : Ω => Real.exp (s * (f (Fin.snoc y a) - g y))) ≤ Real.exp (s ^ 2 / 2) := fun y =>
        hoeffding_unit_mgf (fun a => f (Fin.snoc y a) - g y) (by
          dsimp only [g]; unfold unifExpect at *
          have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hc]; ring) (fun a => by
          dsimp only [g]; unfold unifExpect; have hp : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
          rw [show f (Fin.snoc y a) - (∑ b : Ω, f (Fin.snoc y b)) / (Fintype.card Ω : ℝ) =
              (∑ b : Ω, (f (Fin.snoc y a) - f (Fin.snoc y b))) / (Fintype.card Ω : ℝ) by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              sub_div, mul_div_cancel_left₀ _ hp.ne'], abs_div, abs_of_pos hp, div_le_one hp]
          have hterm2 : ∀ b : Ω, |f (Fin.snoc y a) - f (Fin.snoc y b)| ≤ 1 := fun b => by
            have heq : Fin.snoc y a = Function.update (Fin.snoc y b : Fin (n + 1) → Ω) (Fin.last n) a := by
              ext j; refine Fin.lastCases (by simp) (fun k => by simp [Fin.castSucc_ne_last]) j
            rw [heq]; exact hdiff _ _ _
          exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => hterm2 b).trans (by simp))) s
      have ih := mcdiarmid_mgf g hg_diff s; rw [hsum_split]
      have heq_f : (fun y : Fin n → Ω => unifExpect (fun a : Ω => Real.exp (s * (f (Fin.snoc y a) - unifExpect f)))) =
          fun y : Fin n → Ω => Real.exp (s * (g y - unifExpect g)) *
            unifExpect (fun a : Ω => Real.exp (s * (f (Fin.snoc y a) - g y))) := by
        ext y; rw [hg_exp]; unfold unifExpect; rw [mul_div_assoc', Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun a _ => by rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
      have hmul_c : unifExpect (fun y => Real.exp (s * (g y - unifExpect g)) * Real.exp (s ^ 2 / 2)) =
          unifExpect (fun y => Real.exp (s * (g y - unifExpect g))) * Real.exp (s ^ 2 / 2) := by
        unfold unifExpect; rw [← Finset.sum_mul, mul_div_right_comm]
      rw [heq_f]; refine (unifExpect_mono fun y => mul_le_mul_of_nonneg_left (hstep y) (Real.exp_pos _).le).trans
        (((le_of_eq hmul_c).trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)).trans_eq ?_)
      rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem mcdiarmid_lower_tail {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ} (hn : 0 < n)
    (f : (Fin n → Ω) → ℝ) (hdiff : ∀ x i a, |f (Function.update x i a) - f x| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    unifProb (fun x => f x ≤ unifExpect f - t) ≤ Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
  let s : ℝ := t / (n : ℝ); have hs0 : 0 ≤ s := (by positivity); have hn_pos : (0 : ℝ) < n := (by exact_mod_cast hn)
  have hneg_diff : ∀ x i a, |(-f) (Function.update x i a) - (-f) x| ≤ 1 := fun x i a => by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hdiff x i a
  have hneg_exp : unifExpect (-f) = -unifExpect f := (by unfold unifExpect; simp [Finset.sum_neg_distrib, neg_div])
  have hmgf := mcdiarmid_mgf (-f) hneg_diff s; simp_rw [Pi.neg_apply, hneg_exp] at hmgf
  have hmarkov := unifProb_markov (fun x => Real.exp (s * (-f x - -unifExpect f)))
    (Real.exp_pos (s * t)) (fun _ => (Real.exp_pos _).le)
  have hprob : unifProb (fun x => f x ≤ unifExpect f - t) ≤
      unifProb (fun x => Real.exp (s * t) ≤ Real.exp (s * (-f x - -unifExpect f))) :=
    unifProb_mono fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs0)
  have hres : Real.exp ((n : ℝ) * s ^ 2 / 2) / Real.exp (s * t) = Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
    rw [← Real.exp_sub]; congr 1; dsimp only [s]; field_simp [hn_pos.ne']; ring
  exact le_trans hprob (le_trans hmarkov ((div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le).trans_eq hres))

private theorem one_sub_ge_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : Real.exp (-x - x ^ 2) ≤ 1 - x := by
  have h1x : 0 < 1 - x := (by linarith); rw [← Real.exp_log h1x, Real.exp_le_exp]
  let g : ℝ → ℝ := fun s => Real.log (1 - s) + s + s ^ 2
  have hg_der : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (s * (1 - 2 * s) / (1 - s)) s := fun s hs => by
    have h1s : 1 - s ≠ 0 := (by linarith [hs.2])
    have hl : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - s)) s := by
      convert ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).log h1s using 1; ring
    have hp := (hl.fun_add (hasDerivAt_id' s)).fun_add (hasDerivAt_pow 2 s)
    change HasDerivAt g _ s at hp; convert hp using 1; field_simp [h1s]; ring
  have hm : MonotoneOn g (Set.Icc 0 (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    (fun s hs => (hg_der s hs).continuousAt.continuousWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs; exact (hg_der s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    fun s hs => by
      rw [interior_Icc] at hs; rw [(hg_der s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact div_nonneg (mul_nonneg hs.1.le (by linarith [hs.2])) (by linarith [hs.2])
  have h0 := hm ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, sub_zero, Real.log_one, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  linarith

/-- Number of tree components (`|E(C)| + 1 = |C|`) of size `≤ K`. -/
noncomputable def treeCompsLe {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (K : ℕ) : Finset (Finset V) :=
  (compSet G Finset.univ).filter fun C => (compEdges G Finset.univ C).card + 1 = C.card ∧ C.card ≤ K

private theorem treeCompsLe_le_treeComps {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : CuckooGraph n V) (K : ℕ) : (treeCompsLe G K).card ≤ treeComps G := by
  refine Finset.card_le_card fun C hC => ?_
  have hf := (Finset.mem_filter.mp hC).2; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC).1, hf.1⟩

private theorem card_treeCompsLe_eq_sum_vertex {n M K : ℕ} (G : CuckooGraph n (Fin M)) :
    ((treeCompsLe G K).card : ℝ) = ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) *
      ∑ v : Fin M, if compOf G Finset.univ v ∈ treeCompsLe G K ∧ (compOf G Finset.univ v).card = k
        then (1 : ℝ) else 0 := by
  have hpart : ∀ k ∈ Finset.Icc 1 K, ((Finset.univ.filter fun v : Fin M => compOf G Finset.univ v ∈ treeCompsLe G K ∧
          (compOf G Finset.univ v).card = k).card : ℝ) =
        (k : ℝ) * (((treeCompsLe G K).filter fun C => C.card = k).card : ℝ) := by
    intro k _; have hbi : (Finset.univ.filter fun v : Fin M => compOf G Finset.univ v ∈ treeCompsLe G K ∧
          (compOf G Finset.univ v).card = k) =
        ((treeCompsLe G K).filter fun C => C.card = k).biUnion id := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]; constructor
      · rintro ⟨hv, hc⟩; exact ⟨compOf G Finset.univ v, ⟨hv, hc⟩, mem_compOf_self G Finset.univ v⟩
      · rintro ⟨C, ⟨hC_tree, hC_card⟩, hvC⟩; have hC_comp := (Finset.mem_filter.mp hC_tree).1
        rcases Finset.mem_image.mp hC_comp with ⟨u, _, rfl⟩
        have hvu := (compOf_eq_iff G Finset.univ u v).mpr ((mem_compOf_iff G Finset.univ u v).mp hvC)
        rw [← hvu]; exact ⟨hC_tree, hC_card⟩
    have hdisj : (((treeCompsLe G K).filter fun C => C.card = k) : Set (Finset (Fin M))).PairwiseDisjoint id :=
      fun C₁ h₁ C₂ h₂ hne => compSet_pairwiseDisjoint G Finset.univ
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1 hne
    rw [hbi, Finset.card_biUnion hdisj]; simp only [id_eq]
    rw [Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2, Finset.sum_const, nsmul_eq_mul, mul_comm]
    push_cast; rfl
  have hsum_k : (treeCompsLe G K).card =
      ∑ k ∈ Finset.Icc 1 K, ((treeCompsLe G K).filter fun C => C.card = k).card := by
    rw [← Finset.card_biUnion fun k₁ _ k₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)]
    congr 1; ext C; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    exact ⟨fun hC => by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨u, _, rfl⟩
        exact ⟨_, ⟨Finset.card_pos.mpr ⟨u, mem_compOf_self G Finset.univ u⟩, (Finset.mem_filter.mp hC).2.2⟩, hC, rfl⟩,
      fun ⟨_, _, hC, _⟩ => hC⟩
  rw [hsum_k]; push_cast; refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : (0 : ℝ) < k := (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
  have hind : (∑ v : Fin M, if compOf G Finset.univ v ∈ treeCompsLe G K ∧
        (compOf G Finset.univ v).card = k then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun v : Fin M => compOf G Finset.univ v ∈ treeCompsLe G K ∧
        (compOf G Finset.univ v).card = k).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [hind, hpart k hk, one_div, inv_mul_cancel_left₀ hk_pos.ne']

private theorem expect_treeCompsLe_lb {n M K : ℕ} (hKM : K < M) (hnK : K ≤ n) (hK1 : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, ((M : ℝ) * ((M - 1).choose (k - 1) : ℝ) * (n.choose (k - 1) : ℝ) *
        ((k : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1) / (k : ℝ)) *
        ((M - k : ℝ) ^ (2 * (n - (k - 1))))) / ((k : ℝ) * (M : ℝ) ^ (2 * n)) ≤
      unifExpect (fun h : Fin n → Fin M × Fin M => ((treeCompsLe (toSingleTableCuckoo h) K).card : ℝ)) := by
  have hM_pos : 0 < M := lt_of_le_of_lt (by omega : 0 ≤ K) hKM
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩; simp_rw [card_treeCompsLe_eq_sum_vertex]
  have hswap : unifExpect (fun h : Fin n → Fin M × Fin M => ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) *
          ∑ v : Fin M, if compOf (toSingleTableCuckoo h) Finset.univ v ∈ treeCompsLe (toSingleTableCuckoo h) K ∧
            (compOf (toSingleTableCuckoo h) Finset.univ v).card = k then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ∑ v : Fin M, unifProb (fun h : Fin n → Fin M × Fin M =>
          compOf (toSingleTableCuckoo h) Finset.univ v ∈ treeCompsLe (toSingleTableCuckoo h) K ∧
            (compOf (toSingleTableCuckoo h) Finset.univ v).card = k) := by
    unfold unifExpect; rw [← Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun v _ => ?_
    rw [unifProb_eq_card_div, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]; refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
  have hkM : k < M := lt_of_le_of_lt hkK hKM; have hkn : k - 1 ≤ n := (by omega)
  have hprob_v : ∀ v : Fin M, ((M - 1).choose (k - 1) : ℝ) * (n.choose (k - 1) : ℝ) *
          ((k : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1) / (k : ℝ)) *
          ((M - k : ℝ) ^ (2 * (n - (k - 1)))) / (M : ℝ) ^ (2 * n) ≤
        unifProb (fun h : Fin n → Fin M × Fin M =>
          compOf (toSingleTableCuckoo h) Finset.univ v ∈ treeCompsLe (toSingleTableCuckoo h) K ∧
            (compOf (toSingleTableCuckoo h) Finset.univ v).card = k) := fun v => by
    let VSet := (Finset.univ : Finset (Finset (Fin M))).filter fun S => v ∈ S ∧ S.card = k
    let ESet := Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n))
    let TSet := Finset.univ.filter fun d : Fin (k - 1) → Fin k × Fin k => IsConnectedCuckooTree k hk1 d
    let OutMap (S : Finset (Fin M)) (E : Finset (Fin n)) :=
      {i : Fin n // i ∉ E} → {w : Fin M // w ∉ S} × {w : Fin M // w ∉ S}
    let Dom := Σ (S : {S // S ∈ VSet}) (E : {E // E ∈ ESet}) (_ : {d // d ∈ TSet}), OutMap S.1 E.1
    let toH (p : Dom) : Fin n → Fin M × Fin M := fun i =>
      let S := p.1.1; let E := p.2.1.1; let d := p.2.2.1.1; let g := p.2.2.2
      have hSc : S.card = k := (Finset.mem_filter.mp p.1.2).2.2
      have hEc : E.card = k - 1 := (Finset.mem_powersetCard.mp p.2.1.2).2; let eV := S.orderIsoOfFin hSc
      let eE := E.orderIsoOfFin hEc
      if hi : i ∈ E then
        let j := eE.symm ⟨i, hi⟩
        ((eV (d j).1).1, (eV (d j).2).1)
      else ((g ⟨i, hi⟩).1.1, (g ⟨i, hi⟩).2.1)
    have hcomp_toH : ∀ p : Dom, compOf (toSingleTableCuckoo (toH p)) Finset.univ v = p.1.1 ∧
        compEdges (toSingleTableCuckoo (toH p)) Finset.univ p.1.1 = p.2.1.1 := by
      intro ⟨⟨S, hS⟩, ⟨E, hE⟩, ⟨d, hd⟩, g⟩; have hSc : S.card = k := (Finset.mem_filter.mp hS).2.2
      have hSv : v ∈ S := (Finset.mem_filter.mp hS).2.1; have hEc : E.card = k - 1 := (Finset.mem_powersetCard.mp hE).2
      have hd_tree : IsConnectedCuckooTree k hk1 d := (Finset.mem_filter.mp hd).2
      let h := toH ⟨⟨S, hS⟩, ⟨E, hE⟩, ⟨d, hd⟩, g⟩; let G := toSingleTableCuckoo h
      have hE_in : ∀ i ∈ E, (h i).1 ∈ S ∧ (h i).2 ∈ S := fun i hi => by
        dsimp only [h, toH]; simp only [hi, ↓reduceDIte]; exact ⟨(S.orderIsoOfFin hSc _).2, (S.orderIsoOfFin hSc _).2⟩
      have hE_out : ∀ i ∉ E, (h i).1 ∉ S ∧ (h i).2 ∉ S := fun i hi => by
        dsimp only [h, toH]; simp only [hi, ↓reduceDIte]; exact ⟨(g ⟨i, hi⟩).1.2, (g ⟨i, hi⟩).2.2⟩
      have hsub1 : compOf G Finset.univ v ⊆ S := fun w hw => by
        rw [mem_compOf_iff] at hw; induction hw with
        | refl => exact hSv
        | @tail a b _ hab ih =>
            rcases hab with ⟨i, _, hp⟩; by_cases hi : i ∈ E
            · rcases hE_in i hi with ⟨h1, h2⟩; simp only [G, toSingleTableCuckoo] at hp
              rcases hp with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact h2; exact h1]
            · rcases hE_out i hi with ⟨h1, h2⟩; simp only [G, toSingleTableCuckoo] at hp
              rcases hp with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact absurd ih h1; exact absurd ih h2]
      have hsub2 : S ⊆ compOf G Finset.univ v := fun w hw => by
        rw [mem_compOf_iff]; let eV := S.orderIsoOfFin hSc; let eE := E.orderIsoOfFin hEc
        have hr := hd_tree (eV.symm ⟨v, hSv⟩) (eV.symm ⟨w, hw⟩)
        have hmap : ∀ u₁ u₂ : Fin k, subReach (toSingleTableCuckoo d) Finset.univ u₁ u₂ →
            subReach G Finset.univ (eV u₁).1 (eV u₂).1 := fun _ _ => subReach_map (fun u => (eV u).1) fun ⟨j, _, hp⟩ =>
          ⟨(eE j).1, Finset.mem_univ _, by
            dsimp only [G, toSingleTableCuckoo, h, toH]; simp only [(eE j).2, ↓reduceDIte]
            have hjeq : (E.orderIsoOfFin hEc).symm ⟨(eE j).1, (eE j).2⟩ = j := eE.symm_apply_apply j; rw [hjeq]
            rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg (fun u => (eV u).1) h1, congrArg (fun u => (eV u).1) h2⟩
            · exact Or.inr ⟨congrArg (fun u => (eV u).1) h1, congrArg (fun u => (eV u).1) h2⟩⟩
        simpa [eV.apply_symm_apply ⟨v, hSv⟩, eV.apply_symm_apply ⟨w, hw⟩] using hmap _ _ hr
      have hC_eq : compOf G Finset.univ v = S := Finset.Subset.antisymm hsub1 hsub2; refine ⟨hC_eq, ?_⟩
      ext i; simp only [compEdges, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · intro hi; by_contra hiE; exact (hE_out i hiE).1 hi
      · intro hiE; exact (hE_in i hiE).1
    have hinj : Function.Injective toH := by
      intro ⟨⟨S₁, hS₁⟩, ⟨E₁, hE₁⟩, ⟨d₁, hd₁⟩, g₁⟩ ⟨⟨S₂, hS₂⟩, ⟨E₂, hE₂⟩, ⟨d₂, hd₂⟩, g₂⟩ heq
      have hc1 := hcomp_toH ⟨⟨S₁, hS₁⟩, ⟨E₁, hE₁⟩, ⟨d₁, hd₁⟩, g₁⟩
      have hc2 := hcomp_toH ⟨⟨S₂, hS₂⟩, ⟨E₂, hE₂⟩, ⟨d₂, hd₂⟩, g₂⟩
      have hS_eq : S₁ = S₂ := hc1.1.symm.trans (heq ▸ hc2.1); subst hS_eq
      have hE_eq : E₁ = E₂ := hc1.2.symm.trans (heq ▸ hc2.2); subst hE_eq; have hd_eq : d₁ = d₂ := funext fun j => by
        have hSc : S₁.card = k := (Finset.mem_filter.mp hS₁).2.2
        have hEc : E₁.card = k - 1 := (Finset.mem_powersetCard.mp hE₁).2; let eV := S₁.orderIsoOfFin hSc
        let eE := E₁.orderIsoOfFin hEc; have hiE : (eE j).1 ∈ E₁ := (eE j).2; have hi := congrFun heq (eE j).1
        dsimp only [toH] at hi; simp only [hiE, ↓reduceDIte] at hi
        have hjeq : (E₁.orderIsoOfFin (Finset.mem_powersetCard.mp hE₁).2).symm ⟨(eE j).1, hiE⟩ = j :=
          eE.symm_apply_apply j
        rw [hjeq] at hi; have h1 : (eV (d₁ j).1).1 = (eV (d₂ j).1).1 := congrArg Prod.fst hi
        have h2 : (eV (d₁ j).2).1 = (eV (d₂ j).2).1 := congrArg Prod.snd hi
        exact Prod.ext (eV.injective (Subtype.ext h1)) (eV.injective (Subtype.ext h2))
      subst hd_eq; have hg_eq : g₁ = g₂ := funext fun i => by
        have hi := congrFun heq i.1; dsimp only [toH] at hi; simp only [i.2, ↓reduceDIte] at hi
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hi)) (Subtype.ext (congrArg Prod.snd hi))
      subst hg_eq; rfl
    have hgood : ∀ p : Dom,
        compOf (toSingleTableCuckoo (toH p)) Finset.univ v ∈ treeCompsLe (toSingleTableCuckoo (toH p)) K ∧
          (compOf (toSingleTableCuckoo (toH p)) Finset.univ v).card = k := fun p => by
      have hc := hcomp_toH p; have hSc : p.1.1.card = k := (Finset.mem_filter.mp p.1.2).2.2
      have hEc : p.2.1.1.card = k - 1 := (Finset.mem_powersetCard.mp p.2.1.2).2
      have hmem : compOf (toSingleTableCuckoo (toH p)) Finset.univ v ∈
          treeCompsLe (toSingleTableCuckoo (toH p)) K := by
        unfold treeCompsLe; refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), ?_, ?_⟩
        · rw [hc.1, hc.2, hSc, hEc]; omega
        · rw [hc.1, hSc]; exact hkK
      exact ⟨hmem, by rw [hc.1, hSc]⟩
    have hcard_dom : Fintype.card Dom = (M - 1).choose (k - 1) * n.choose (k - 1) *
        TSet.card * (M - k) ^ (2 * (n - (k - 1))) := by
      have hv_not : ∀ {T}, T ∈ Finset.powersetCard (k - 1) (Finset.univ.erase v) → v ∉ T := fun hT hm =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 hm)).1 rfl
      have hV_eq : VSet = (Finset.powersetCard (k - 1) (Finset.univ.erase v)).image (insert v) := by
        ext S; simp only [VSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_powersetCard]; constructor
        · rintro ⟨hv, hSc⟩
          exact ⟨S.erase v, ⟨Finset.erase_subset_erase _ (Finset.subset_univ _),
            by rw [Finset.card_erase_of_mem hv, hSc]⟩, Finset.insert_erase hv⟩
        · rintro ⟨T, ⟨hTs, hTc⟩, rfl⟩
          exact ⟨Finset.mem_insert_self _ _,
            by rw [Finset.card_insert_of_notMem fun hm => (Finset.mem_erase.mp (hTs hm)).1 rfl, hTc]; omega⟩
      have hV_card : VSet.card = (M - 1).choose (k - 1) := by
        rw [hV_eq, Finset.card_image_of_injOn fun T₁ hT₁ T₂ hT₂ heq => by
          simpa [hv_not hT₁, hv_not hT₂] using congrArg (fun S => S.erase v) heq]
        simp [Finset.card_powersetCard]
      have hE_card : ESet.card = n.choose (k - 1) := by simp [ESet, Finset.card_powersetCard]
      have hOut_card : ∀ (S : {S // S ∈ VSet}) (E : {E // E ∈ ESet}),
          Fintype.card (OutMap S.1 E.1) = (M - k) ^ (2 * (n - (k - 1))) := fun S E => by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
          (Finset.mem_filter.mp S.2).2.2, (Finset.mem_powersetCard.mp E.2).2, ← sq, ← pow_mul, mul_comm 2]
      simp only [Dom, Fintype.card_sigma, hOut_card, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        smul_eq_mul, hV_card, hE_card]; ring
    have hcard_event : Fintype.card Dom ≤ (Finset.univ.filter fun h : Fin n → Fin M × Fin M =>
        compOf (toSingleTableCuckoo h) Finset.univ v ∈ treeCompsLe (toSingleTableCuckoo h) K ∧
          (compOf (toSingleTableCuckoo h) Finset.univ v).card = k).card :=
      Finset.card_univ (α := Dom) ▸ Finset.card_le_card_of_injOn toH
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood p⟩) (fun _ _ _ _ h => hinj h)
    rw [unifProb_eq_card_div, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hT_lb : ((k : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) / (k : ℝ) ≤
        (TSet.card : ℝ) := (div_le_iff₀ (by exact_mod_cast hk1 : (0 : ℝ) < k)).mpr
      (by linarith [pitman_labeled_tree_lb k hk1])
    have hDom_R : ((M - 1).choose (k - 1) : ℝ) * (n.choose (k - 1) : ℝ) *
        ((k : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1) / (k : ℝ)) *
        ((M - k : ℝ) ^ (2 * (n - (k - 1)))) ≤ (Fintype.card Dom : ℝ) := by
      rw [hcard_dom]; push_cast; rw [Nat.cast_sub hkM.le]; have h2 := mul_le_mul_of_nonneg_left hT_lb
        (by positivity : 0 ≤ ((M - 1).choose (k - 1) : ℝ) * (n.choose (k - 1) : ℝ))
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hkM.le)) _)
    have hceR : (Fintype.card Dom : ℝ) ≤ ((Finset.univ.filter fun h : Fin n → Fin M × Fin M =>
        compOf (toSingleTableCuckoo h) Finset.univ v ∈ treeCompsLe (toSingleTableCuckoo h) K ∧
          (compOf (toSingleTableCuckoo h) Finset.univ v).card = k).card : ℝ) := by exact_mod_cast hcard_event
    refine (div_le_div_of_nonneg_right (hDom_R.trans hceR) (by positivity)).trans_eq ?_
    congr 1; rw [Fintype.card_fin]; push_cast; rw [← sq, ← pow_mul]
  have hsum_v := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun v _ => hprob_v v
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_v
  have hk_pos : (0 : ℝ) < k := (by exact_mod_cast hk1)
  have hm := mul_le_mul_of_nonneg_left hsum_v (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ)); refine le_trans ?_ hm
  apply le_of_eq; field_simp [hk_pos.ne', pow_ne_zero (2 * n) (by exact_mod_cast hM_pos.ne' : (M : ℝ) ≠ 0)]

private theorem descFactorial_ge_pow (N K r : ℕ) (hK : K ≤ N) (hr : r ≤ K) :
    ((N - K : ℕ) : ℝ) ^ r ≤ (N.choose r : ℝ) * (Nat.factorial r : ℝ) := by
  have hdf : (N.descFactorial r : ℝ) = (N.choose r : ℝ) * (Nat.factorial r : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N r).trans (mul_comm _ _)
  rw [← hdf]; clear hdf; induction r with
  | zero => simp
  | succ r ih =>
      rw [Nat.descFactorial_succ, pow_succ']; push_cast
      exact mul_le_mul (by exact_mod_cast (by omega : N - K ≤ N - r)) (ih (Nat.le_of_succ_le hr))
        (by positivity) (by positivity)

private theorem dm03_prefix_tree_expect_lb {c₀ gap μK η : ℝ} {K n₀ M : ℕ} (hc₀_pos : 1 / 2 < c₀) (hc₀_le1 : c₀ ≤ 3 / 4)
    (hgap : 0 < gap) (hK1 : 1 ≤ K) (h4KM : 4 * K ≤ M) (hKM : K < M) (hM_pos : (0 : ℝ) < M) (hη0 : 0 < η)
    (hη_le : η ≤ 1 / 2) (hη_bd : 2 * (K : ℝ) * η ≤ gap / (8 * (μK + 1))) (hμK_nn : 0 ≤ μK)
    (hM_ge_cη : ((K + 1 : ℕ) : ℝ) / (c₀ * η) ≤ M) (hM_ge_K2η : 2 * c₀ * (K : ℝ) ^ 2 / η ≤ M)
    (hn₀_le_c₀M : (n₀ : ℝ) ≤ c₀ * M) (hn₀_gt : c₀ * M - 1 < n₀) (hn₀K : K ≤ n₀) (termT : ℕ → ℝ)
    (htermT : ∀ k, termT k = ((k + 1 : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ))) *
      (2 * c₀ * Real.exp (-2 * c₀)) ^ (k + 1) / (2 * c₀)) (hμK_eq : μK = ∑ k ∈ Finset.range K, termT k) :
    μK - gap / 8 ≤ unifExpect (fun h₀ : Fin n₀ → Fin M × Fin M =>
      ((treeCompsLe (toSingleTableCuckoo h₀) K).card : ℝ)) / (M : ℝ) := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩; have hlb := expect_treeCompsLe_lb (n := n₀) (M := M) (K := K) hKM hn₀K hK1
  have hcM_η : ((K + 1 : ℕ) : ℝ) ≤ c₀ * (M : ℝ) * η :=
    ((div_le_iff₀ (mul_pos (lt_trans (by norm_num) hc₀_pos) hη0)).mp hM_ge_cη).trans_eq (by ring)
  have hrat1 : 1 - η ≤ (M - K : ℝ) / (M : ℝ) := by
    rw [show (M - K : ℝ) / (M : ℝ) = 1 - (K : ℝ) / (M : ℝ) by field_simp [hM_pos.ne'], sub_le_sub_iff_left,
      div_le_iff₀ hM_pos]; push_cast at hcM_η; nlinarith
  have hrat2 : 1 - η ≤ ((n₀ : ℝ) - (K : ℝ)) / (c₀ * (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity : 0 < c₀ * M), mul_comm, mul_sub, mul_one]; push_cast at hcM_η; linarith
  have hrat3 : 1 - η ≤ 1 - 2 * c₀ * (K : ℝ) ^ 2 / (M : ℝ) := by
    rw [sub_le_sub_iff_left, div_le_iff₀ hM_pos]; linarith [(div_le_iff₀ hη0).mp hM_ge_K2η]
  have hterm_each : ∀ k ∈ Finset.Icc 1 K, termT (k - 1) * (1 - η) ^ (2 * K) ≤
      ((M : ℝ) * ((M - 1).choose (k - 1) : ℝ) * (n₀.choose (k - 1) : ℝ) *
        ((k : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1) / (k : ℝ)) *
        ((M - k : ℝ) ^ (2 * (n₀ - (k - 1))))) / ((k : ℝ) * (M : ℝ) ^ (2 * n₀)) / (M : ℝ) := by
    intro k hk; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < k := (by exact_mod_cast hk1)
    have hM_desc : ((M - K : ℝ)) ^ (k - 1) ≤ ((M - 1).choose (k - 1) : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
      simpa [show ((M - 1 - (K - 1) : ℕ) : ℝ) = (M : ℝ) - (K : ℝ) by
        rw [show M - 1 - (K - 1) = M - K by omega]; exact Nat.cast_sub hKM.le] using
        descFactorial_ge_pow (M - 1) (K - 1) (k - 1) (by omega) (by omega)
    have hn₀_desc : ((n₀ : ℝ) - (K : ℝ)) ^ (k - 1) ≤ (n₀.choose (k - 1) : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
      simpa [Nat.cast_sub hn₀K] using descFactorial_ge_pow n₀ K (k - 1) hn₀K (by omega)
    have hexp_tail : Real.exp (-2 * c₀ * (k : ℝ)) * (1 - η) ≤ ((M - k : ℝ) / (M : ℝ)) ^ (2 * (n₀ - (k - 1))) := by
      have hkM_le : (k : ℝ) / (M : ℝ) ≤ 1 / 2 := (div_le_iff₀ hM_pos).mpr (by
        have h2k : 2 * (k : ℝ) ≤ (M : ℝ) := (by exact_mod_cast (by omega : 2 * k ≤ M)); linarith only [h2k])
      have h1mk : (M - k : ℝ) / (M : ℝ) = 1 - (k : ℝ) / (M : ℝ) := by field_simp [hM_pos.ne']
      have hge := pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp (by positivity) hkM_le) (2 * n₀)
      rw [← Real.exp_nat_mul] at hge; have hpow_ge : -(2 * c₀ * (k : ℝ)) - 2 * c₀ * (K : ℝ) ^ 2 / (M : ℝ) ≤
          (2 * n₀ : ℕ) * (-(k : ℝ) / (M : ℝ) - ((k : ℝ) / (M : ℝ)) ^ 2) := by
        have hn2 : ((2 * n₀ : ℕ) : ℝ) ≤ 2 * c₀ * (M : ℝ) := by push_cast; linarith only [hn₀_le_c₀M]
        have h1 : ((2 * n₀ : ℕ) : ℝ) * ((k : ℝ) / (M : ℝ)) ≤ 2 * c₀ * (k : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hn2 (by positivity : 0 ≤ (k : ℝ) / (M : ℝ))
          exact h.trans_eq (by field_simp [hM_pos.ne'])
        have h2 : ((2 * n₀ : ℕ) : ℝ) * ((k : ℝ) / (M : ℝ)) ^ 2 ≤ 2 * c₀ * (K : ℝ) ^ 2 / (M : ℝ) := by
          have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
          have hm := mul_le_mul hn2 (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hkR hM_pos.le) 2) (by positivity) (by positivity)
          exact hm.trans_eq (by field_simp [hM_pos.ne'])
        have hsp : ((2 * n₀ : ℕ) : ℝ) * (-(k : ℝ) / (M : ℝ) - ((k : ℝ) / (M : ℝ)) ^ 2) =
            -(((2 * n₀ : ℕ) : ℝ) * ((k : ℝ) / (M : ℝ))) - ((2 * n₀ : ℕ) : ℝ) * ((k : ℝ) / (M : ℝ)) ^ 2 := by ring
        linarith only [h1, h2, hsp]
      have h1m : 1 - η ≤ Real.exp (-(2 * c₀ * (K : ℝ) ^ 2 / (M : ℝ))) :=
        hrat3.trans (by linarith only [Real.add_one_le_exp (-(2 * c₀ * (K : ℝ) ^ 2 / (M : ℝ)))])
      have hmul := mul_le_mul_of_nonneg_left h1m (Real.exp_pos (-2 * c₀ * (k : ℝ))).le
      have hsum_neg : -2 * c₀ * (k : ℝ) + -(2 * c₀ * (K : ℝ) ^ 2 / (M : ℝ)) =
          -(2 * c₀ * (k : ℝ)) - 2 * c₀ * (K : ℝ) ^ 2 / (M : ℝ) := by ring
      rw [← Real.exp_add, hsum_neg] at hmul
      have hge' : Real.exp ((2 * n₀ : ℕ) * (-(k : ℝ) / (M : ℝ) - ((k : ℝ) / (M : ℝ)) ^ 2)) ≤
          ((M - k : ℝ) / (M : ℝ)) ^ (2 * n₀) := by rw [← h1mk] at hge; convert hge using 2; ring
      have hpown : 2 * (n₀ - (k - 1)) ≤ 2 * n₀ := by omega
      exact (hmul.trans ((Real.exp_le_exp.mpr hpow_ge).trans hge')).trans (pow_le_pow_of_le_one
        (by rw [h1mk]; linarith only [hkM_le])
        (by rw [h1mk]; linarith only [div_nonneg hk_pos.le hM_pos.le]) hpown)
    have hterm_simp : termT (k - 1) = ((k : ℝ) ^ (k - 1) / ((Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ 2)) *
          (2 * c₀) ^ (k - 1) * Real.exp (-2 * c₀ * (k : ℝ)) := by
      rw [htermT (k - 1)]; have hkeq : k - 1 + 1 = k := by omega
      have hk_fact : Nat.factorial (k - 1 + 1) = k * Nat.factorial (k - 1) := by
        rw [hkeq]; conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.factorial_succ, Nat.sub_add_cancel hk1]
      have hpow2c : (2 * c₀) ^ k = (2 * c₀) ^ (k - 1) * (2 * c₀) := by conv_lhs => rw [← hkeq, pow_succ]
      rw [hk_fact, hkeq, mul_pow, show (Real.exp (-2 * c₀)) ^ k = Real.exp (-2 * c₀ * (k : ℝ)) by
        rw [← Real.exp_nat_mul]; congr 1; ring, hpow2c]
      have hk1R : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
      push_cast; simp only [hk1R]; field_simp [(by linarith only [hc₀_pos] : 2 * c₀ ≠ 0), hk_pos.ne',
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    have hpow_eta : (1 - η) ^ (2 * K) ≤ (1 - η) ^ (k - 1) * (1 - η) ^ (k - 1) * (1 - η) := by
      rw [← pow_add, ← pow_succ]; exact pow_le_pow_of_le_one (by linarith only [hη_le]) (by linarith only [hη0])
        (by omega : k - 1 + (k - 1) + 1 ≤ 2 * K)
    have hp1 := mul_le_mul (pow_le_pow_left₀ (by linarith only [hη_le]) hrat1 (k - 1))
      (pow_le_pow_left₀ (by linarith only [hη_le]) hrat2 (k - 1)) (pow_nonneg (by linarith only [hη_le]) _)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hKM.le)) hM_pos.le) _)
    have hmid : (1 - η) ^ (2 * K) * Real.exp (-2 * c₀ * (k : ℝ)) ≤
        ((M - K : ℝ) / (M : ℝ)) ^ (k - 1) * (((n₀ : ℝ) - (K : ℝ)) / (c₀ * (M : ℝ))) ^ (k - 1) *
          ((M - k : ℝ) / (M : ℝ)) ^ (2 * (n₀ - (k - 1))) :=
      ((mul_le_mul_of_nonneg_right hpow_eta (Real.exp_pos _).le).trans_eq (by ring)).trans
        (mul_le_mul hp1 hexp_tail (mul_nonneg (Real.exp_pos _).le (by linarith only [hη_le]))
          (mul_nonneg (pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hKM.le)) hM_pos.le) _)
            (pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn₀K)) (by positivity)) _)))
    have hpre := mul_le_mul_of_nonneg_left hmid
      (by positivity : 0 ≤ ((k : ℝ) ^ (k - 1) / ((Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ 2)) * (2 * c₀) ^ (k - 1))
    have hM_d : ((M - K : ℝ) / (M : ℝ)) ^ (k - 1) ≤
        ((M - 1).choose (k - 1) : ℝ) * (Nat.factorial (k - 1) : ℝ) / (M : ℝ) ^ (k - 1) := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hM_desc (by positivity)
    have hn_d : (((n₀ : ℝ) - (K : ℝ)) / (c₀ * (M : ℝ))) ^ (k - 1) ≤
        (n₀.choose (k - 1) : ℝ) * (Nat.factorial (k - 1) : ℝ) / (c₀ * (M : ℝ)) ^ (k - 1) := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hn₀_desc (by positivity)
    have hmul3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hM_d hn_d
        (pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn₀K)) (by positivity)) _)
        (by positivity))
      (by positivity : 0 ≤ (k : ℝ) ^ (k - 1) / ((Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ 2)))
      (mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * c₀) (k - 1))
        (pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : k ≤ M) : (k : ℝ) ≤ (M : ℝ)))
          hM_pos.le) (2 * (n₀ - (k - 1)))))
    have hmul3' : ((k : ℝ) ^ (k - 1) / ((Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ 2)) *
        ((M - K : ℝ) / (M : ℝ)) ^ (k - 1) * (((n₀ : ℝ) - (K : ℝ)) / (c₀ * (M : ℝ))) ^ (k - 1) *
        (2 * c₀) ^ (k - 1) * ((M - k : ℝ) / (M : ℝ)) ^ (2 * (n₀ - (k - 1))) ≤
        ((k : ℝ) ^ (k - 1) / ((Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ 2)) *
        (((M - 1).choose (k - 1) : ℝ) * (Nat.factorial (k - 1) : ℝ) / (M : ℝ) ^ (k - 1)) *
        ((n₀.choose (k - 1) : ℝ) * (Nat.factorial (k - 1) : ℝ) / (c₀ * (M : ℝ)) ^ (k - 1)) *
        (2 * c₀) ^ (k - 1) * ((M - k : ℝ) / (M : ℝ)) ^ (2 * (n₀ - (k - 1))) := by
      simpa [mul_assoc] using hmul3
    refine (le_of_eq (by rw [hterm_simp]; ring)).trans ((hpre.trans_eq (by ring)).trans (hmul3'.trans_eq ?_))
    have h2n₀ : (M : ℝ) ^ (2 * n₀) = (M : ℝ) ^ (k - 1) * (M : ℝ) ^ (k - 1) * (M : ℝ) ^ (2 * (n₀ - (k - 1))) := by
      rw [← pow_add, ← pow_add, show k - 1 + (k - 1) + 2 * (n₀ - (k - 1)) = 2 * n₀ by omega]
    rw [div_pow, mul_pow, h2n₀]
    field_simp [hM_pos.ne', hk_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
      (by positivity : c₀ ≠ 0)]; ring
  have hK_idx : ∑ k ∈ Finset.Icc 1 K, termT (k - 1) * (1 - η) ^ (2 * K) =
      ∑ k ∈ Finset.range K, termT k * (1 - η) ^ (2 * K) := Finset.sum_nbij' (fun k => k - 1) (fun k => k + 1)
    (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun k hk => by have := Finset.mem_Icc.mp hk; omega) (fun _ _ => rfl) (fun _ _ => rfl)
  have hsum_eps : μK * (1 - η) ^ (2 * K) ≤ unifExpect (fun h₀ : Fin n₀ → Fin M × Fin M =>
        ((treeCompsLe (toSingleTableCuckoo h₀) K).card : ℝ)) / (M : ℝ) := by
    rw [hμK_eq, Finset.sum_mul, ← hK_idx]; exact (Finset.sum_le_sum hterm_each).trans
      (by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hlb hM_pos.le)
  have hbern2K : 1 - gap / (8 * (μK + 1)) ≤ (1 - η) ^ (2 * K) := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -η) (2 * K)
    rw [show ((2 * K : ℕ) : ℝ) * (-η) = -(2 * (K : ℝ) * η) by push_cast; ring] at h1
    simp_rw [← sub_eq_add_neg] at h1; linarith only [h1, hη_bd]
  have h2 : μK * (gap / (8 * (μK + 1))) ≤ gap / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hgap, hμK_nn]
  have hm1 : μK - μK * (gap / (8 * (μK + 1))) ≤ μK * (1 - η) ^ (2 * K) :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hbern2K hμK_nn)
  linarith only [hm1, h2, hsum_eps]
/-- **`Devroye–Morin '03` Supercritical Linear-Stash Explosion
(`dm03_supercritical_linear_stash_explosion`):**
For every supercritical load factor `α > 1/2`, there exist `δ > 0`, `γ > 0`, and `M₀` such that
whenever `M₀ ≤ M` and `α M ≤ n`, `Pr[minStash < δ M] ≤ exp(-γ M)`. -/
theorem dm03_supercritical_linear_stash_explosion {α : ℝ} (hα : 1 / 2 < α) : ∃ δ γ : ℝ, ∃ M₀ : ℕ, 0 < δ ∧ 0 < γ ∧
      ∀ {n M : ℕ}, M₀ ≤ M → α * (M : ℝ) ≤ (n : ℝ) →
        unifProb (fun h : Fin n → Fin M × Fin M => (minStash (toSingleTableCuckoo h) : ℝ) < δ * (M : ℝ)) ≤
          Real.exp (-γ * (M : ℝ)) := by
  let c₀ : ℝ := min α (3 / 4); have hc₀_pos : 1 / 2 < c₀ := lt_min hα (by norm_num)
  have hc₀_le1 : c₀ ≤ 3 / 4 := min_le_right α (3 / 4); have hc₀_le_α : c₀ ≤ α := min_le_left α (3 / 4)
  obtain ⟨ρ, ⟨hρ_mem, hρ_fix⟩, _⟩ := (dm03_analytic_phase_transition (lt_trans (by norm_num) hc₀_pos)).2
    (by linarith only [hc₀_pos])
  obtain ⟨hsumT, _, hgap_pos⟩ := dm03_tree_density_identity hc₀_pos hρ_mem hρ_fix
  let termT : ℕ → ℝ := fun k => ((k + 1 : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (k + 1 : ℝ))) *
    (2 * c₀ * Real.exp (-2 * c₀)) ^ (k + 1) / (2 * c₀)
  let gap : ℝ := c₀ - 1 + ∑' k : ℕ, termT k; have hgap : 0 < gap := hgap_pos
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hsumT.hasSum.tendsto_sum_nat (gap / 4) (div_pos hgap (by norm_num))
  let K : ℕ := max 1 K₀; have hK1 : 1 ≤ K := le_max_left 1 K₀; have hK_ge : K₀ ≤ K := le_max_right 1 K₀
  let μK : ℝ := ∑ k ∈ Finset.range K, termT k; have hμK_lb : ∑' k : ℕ, termT k - gap / 4 < μK := by
    have hdist := hK₀ K hK_ge; rw [Real.dist_eq, abs_lt] at hdist; linarith only [hdist.1]
  have hμK_nn : 0 ≤ μK := Finset.sum_nonneg fun k _ => by dsimp only [termT]; positivity
  let η : ℝ := min (1 / 2 : ℝ) (gap / (16 * (K : ℝ) * (μK + 1)))
  have hKposR : (0 : ℝ) < K := (by exact_mod_cast hK1); have hη0 : 0 < η :=
    lt_min (by norm_num) (div_pos hgap (mul_pos (mul_pos (by norm_num) hKposR) (by linarith only [hμK_nn])))
  have hη_le : η ≤ 1 / 2 := min_le_left _ _; have hη_bd : 2 * (K : ℝ) * η ≤ gap / (8 * (μK + 1)) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp [hKposR.ne']; ring)
  let c1 : ℕ := Nat.ceil (((K + 1 : ℕ) : ℝ) / (c₀ * η)) + 1; let c2 : ℕ := Nat.ceil (2 * c₀ * (K : ℝ) ^ 2 / η) + 1
  let c3 : ℕ := Nat.ceil (8 / gap) + 1; let M₀ : ℕ := max (4 * K) (max c1 (max c2 c3))
  let δ : ℝ := gap / 8; let γ : ℝ := gap ^ 2 / 128
  refine ⟨δ, γ, M₀, by positivity, by positivity, fun {n M} hM₀ hload => ?_⟩
  have h4KM : 4 * K ≤ M := (le_max_left _ _).trans hM₀
  have hc1M : c1 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM₀)
  have hc2M : c2 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM₀))
  have hc3M : c3 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM₀))
  have hKM : K < M := (by omega); have hM_nat : 0 < M := by omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_nat
  have hM_ceil : ∀ {x : ℝ}, Nat.ceil x ≤ M → x ≤ (M : ℝ) := fun h => (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hM_ge_cη : ((K + 1 : ℕ) : ℝ) / (c₀ * η) ≤ (M : ℝ) := hM_ceil (by dsimp only [c1] at hc1M; omega)
  have hM_ge_K2η : 2 * c₀ * (K : ℝ) ^ 2 / η ≤ (M : ℝ) := hM_ceil (by dsimp only [c2] at hc2M; omega)
  have hM_ge_gap : 8 / gap ≤ (M : ℝ) := hM_ceil (by dsimp only [c3] at hc3M; omega)
  let n₀ : ℕ := Nat.floor (c₀ * (M : ℝ)); have hn₀_le_c₀M : (n₀ : ℝ) ≤ c₀ * (M : ℝ) := Nat.floor_le (by positivity)
  have hn₀_gt : c₀ * (M : ℝ) - 1 < (n₀ : ℝ) := Nat.sub_one_lt_floor (c₀ * (M : ℝ)); have hn₀_le_n : n₀ ≤ n :=
    by exact_mod_cast hn₀_le_c₀M.trans ((mul_le_mul_of_nonneg_right hc₀_le_α hM_pos.le).trans hload)
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 ≤ M)
  have hn₀_pos : 0 < n₀ := by exact_mod_cast (by nlinarith : (0 : ℝ) < (n₀ : ℝ))
  have hn₀_le_M : (n₀ : ℝ) ≤ (M : ℝ) := hn₀_le_c₀M.trans (by nlinarith); have hn₀K : K ≤ n₀ := by
    exact_mod_cast (by nlinarith [show 4 * (K : ℝ) ≤ (M : ℝ) from by exact_mod_cast h4KM,
      show (1 : ℝ) ≤ (K : ℝ) from by exact_mod_cast hK1] : (K : ℝ) ≤ (n₀ : ℝ))
  have : Nonempty (Fin M) := ⟨⟨0, hM_nat⟩⟩; have hprefix_prob : unifProb (fun h : Fin n → Fin M × Fin M =>
        (minStash (toSingleTableCuckoo h) : ℝ) < δ * (M : ℝ)) ≤
      unifProb (fun h₀ : Fin n₀ → Fin M × Fin M => (minStash (toSingleTableCuckoo h₀) : ℝ) < δ * (M : ℝ)) := by
    let pref : (Fin n → Fin M × Fin M) → (Fin n₀ → Fin M × Fin M) := fun h i => h ⟨i.1, lt_of_lt_of_le i.2 hn₀_le_n⟩
    let split : (Fin n → Fin M × Fin M) ≃ (Fin n₀ → Fin M × Fin M) × ({i : Fin n // n₀ ≤ i.1} → Fin M × Fin M) :=
      { toFun := fun h => (pref h, fun i => h i.1),
        invFun := fun p i => if hi : i.1 < n₀ then p.1 ⟨i.1, hi⟩ else p.2 ⟨i, Nat.le_of_not_lt hi⟩,
        left_inv := fun h => funext fun i => by dsimp only [pref]; split_ifs <;> rfl,
        right_inv := fun p => Prod.ext (funext fun i => by simp only [pref, i.2, ↓reduceDIte])
          (funext fun i => by simp only [Nat.not_lt.mpr i.2, ↓reduceDIte]) }
    let Q₀ : (Fin n₀ → Fin M × Fin M) → Prop := fun h₀ => (minStash (toSingleTableCuckoo h₀) : ℝ) < δ * (M : ℝ)
    have hmono : unifProb (fun h : Fin n → Fin M × Fin M => (minStash (toSingleTableCuckoo h) : ℝ) < δ * (M : ℝ)) ≤
        unifProb (fun h => Q₀ (split h).1) :=
      unifProb_mono fun h hh => lt_of_le_of_lt (by exact_mod_cast minStash_prefix_le hn₀_le_n h) hh
    exact hmono.trans_eq (unifProb_fst_equiv split Q₀)
  have hexp_tree := dm03_prefix_tree_expect_lb hc₀_pos hc₀_le1 hgap hK1 h4KM hKM hM_pos hη0 hη_le hη_bd hμK_nn
    hM_ge_cη hM_ge_K2η hn₀_le_c₀M hn₀_gt hn₀K termT (fun _ => rfl) rfl
  have hexp_stash : (M : ℝ) * (gap / 4) ≤ unifExpect (fun h₀ : Fin n₀ → Fin M × Fin M =>
      (minStash (toSingleTableCuckoo h₀) : ℝ)) := by
    have heuler : ∀ h₀ : Fin n₀ → Fin M × Fin M, (n₀ : ℝ) - (M : ℝ) +
          ((treeCompsLe (toSingleTableCuckoo h₀) K).card : ℝ) ≤ (minStash (toSingleTableCuckoo h₀) : ℝ) := fun h₀ => by
      have h1R : (n₀ : ℝ) - (M : ℝ) + (treeComps (toSingleTableCuckoo h₀) : ℝ) =
          (minStash (toSingleTableCuckoo h₀) : ℝ) := by exact_mod_cast (by simpa using
            (minStash_eq_edge_sub_vert_add_tree (toSingleTableCuckoo h₀)).symm : (n₀ : ℤ) - M + _ = _)
      linarith [show ((treeCompsLe (toSingleTableCuckoo h₀) K).card : ℝ) ≤
        (treeComps (toSingleTableCuckoo h₀) : ℝ) by exact_mod_cast treeCompsLe_le_treeComps _ K]
    have hmean_ge := unifExpect_mono heuler; have hadd : unifExpect (fun h₀ : Fin n₀ → Fin M × Fin M =>
          (n₀ : ℝ) - (M : ℝ) + ((treeCompsLe (toSingleTableCuckoo h₀) K).card : ℝ)) =
        (n₀ : ℝ) - (M : ℝ) + unifExpect (fun h₀ : Fin n₀ → Fin M × Fin M =>
          ((treeCompsLe (toSingleTableCuckoo h₀) K).card : ℝ)) := by
      unfold unifExpect; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
    rw [hadd] at hmean_ge; have hn₀_lb : (M : ℝ) * c₀ - (M : ℝ) * (gap / 8) ≤ (n₀ : ℝ) := by
      have hm := (div_le_iff₀ hgap).mp hM_ge_gap; linarith only [hn₀_gt, hm]
    have htr_lb := (le_div_iff₀ hM_pos).mp hexp_tree
    have hgap_lb : 3 * gap / 4 ≤ c₀ - 1 + μK := by dsimp only [gap] at hμK_lb ⊢; linarith only [hμK_lb]
    nlinarith only [hmean_ge, hn₀_lb, htr_lb, hgap_lb, hM_pos, hgap]
  have hmc := mcdiarmid_lower_tail hn₀_pos
    (fun h₀ : Fin n₀ → Fin M × Fin M => (minStash (toSingleTableCuckoo h₀) : ℝ))
    (fun h₀ i v => minStash_bounded_diff_one h₀ i v) (t := (M : ℝ) * (gap / 8)) (by positivity)
  have hδM : δ * (M : ℝ) = (M : ℝ) * (gap / 8) := by dsimp only [δ]; ring
  have hprob_sub : unifProb (fun h₀ : Fin n₀ → Fin M × Fin M => (minStash (toSingleTableCuckoo h₀) : ℝ) < δ * (M : ℝ)) ≤
      unifProb (fun h₀ : Fin n₀ → Fin M × Fin M => (minStash (toSingleTableCuckoo h₀) : ℝ) ≤
          unifExpect (fun h₀ => (minStash (toSingleTableCuckoo h₀) : ℝ)) - (M : ℝ) * (gap / 8)) :=
    unifProb_mono fun h₀ hh => by
      rw [hδM] at hh; exact hh.le.trans (le_sub_iff_add_le.mpr
        ((show (M : ℝ) * (gap / 8) + (M : ℝ) * (gap / 8) = (M : ℝ) * (gap / 4) by ring) ▸ hexp_stash))
  have hγM : γ * (M : ℝ) = gap ^ 2 / 128 * (M : ℝ) := rfl
  have hexp_le_gam : Real.exp (-(((M : ℝ) * (gap / 8)) ^ 2 / (2 * (n₀ : ℝ)))) ≤ Real.exp (-γ * (M : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_; rw [neg_mul, neg_le_neg_iff, hγM]
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ ((M : ℝ) * (gap / 8)) ^ 2)
      (by positivity : 0 < 2 * (n₀ : ℝ)) (by linarith only [hn₀_le_M] : 2 * (n₀ : ℝ) ≤ 2 * (M : ℝ))
    have h2 : ((M : ℝ) * (gap / 8)) ^ 2 / (2 * (M : ℝ)) = gap ^ 2 / 128 * (M : ℝ) := by field_simp [hM_pos.ne']; ring
    linarith only [h1, h2]
  exact hprefix_prob.trans (hprob_sub.trans (hmc.trans hexp_le_gam))

/-- **`Pagh–Rodler '04` & `Devroye–Morin '03` Sharp `< 1/2` Phase Transition
(`pagh_rodler_dm03_sharp_phase_transition`):**
Unites subcritical `< 1/2` geometric walk convergence, `KMW '10` `O(n^{-(s+1)})` stash tails,
the finite `K_4` witness (`s_min(K_4) = 2`), the unique supercritical branching fixed point
`ρ = 1 - exp(-2 α ρ)`, Borel–Tanner series, Pitman's labeled-tree count, and supercritical
`> 1/2` linear-stash explosion `Pr[minStash < δ M] ≤ exp(-γ M)`. -/
theorem pagh_rodler_dm03_sharp_phase_transition : (∀ {n m : ℕ}, 0 < m → n < m → ∀ (v : Fin m) (K : ℕ),
      ∑ L ∈ Finset.range K, unifProb (fun h : Fin n → Fin m × Fin m => HasAltWalk h v (L + 1)) ≤
          ((n : ℝ) / (m : ℝ)) / (1 - (n : ℝ) / (m : ℝ))) ∧
    (∀ {c : ℝ}, 0 ≤ c → c < 1 → ∀ s : ℕ, (∃ C : ℝ, 0 ≤ C ∧ ∀ {n M : ℕ}, 0 < M → 2 * (n : ℝ) ≤ c * (M : ℝ) →
        unifProb (fun h : Fin n → Fin M × Fin M => s < minStash (toSingleTableCuckoo h)) ≤ C / (M : ℝ) ^ (s + 1)) ∧
      (1 ≤ s → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {n M : ℕ}, 0 < M → 2 * (n : ℝ) ≤ c * (M : ℝ) →
        unifProb (fun h : Fin n → Fin M × Fin M => s ≤ minStash (toSingleTableCuckoo h)) ≤ C' / (M : ℝ) ^ s)) ∧
    (minStash k4Graph = 2 ∧ HasStashCapacity k4Graph 2 ∧ ¬ HasStashCapacity k4Graph 1) ∧
    (∀ {α : ℝ}, 0 < α → (2 * α ≤ 1 → ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ρ = 1 - Real.exp (-2 * α * ρ) → ρ = 0) ∧
      (1 < 2 * α → ∃! ρ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ρ = 1 - Real.exp (-2 * α * ρ))) ∧
    (∀ {u : ℝ}, u ∈ Set.Ioo (-1 / 12 : ℝ) 1 → (∑' k : ℕ, ((k + 1 : ℝ) ^ k / (Nat.factorial (k + 1) : ℝ)) *
        (u * Real.exp (-u)) ^ (k + 1)) = u) ∧
    (∀ k : ℕ, (hk : 0 < k) → (k : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1) ≤
        (k : ℝ) * ((Finset.univ.filter fun d : Fin (k - 1) → Fin k × Fin k =>
          IsConnectedCuckooTree k hk d).card : ℝ)) ∧
    (∀ {α : ℝ}, 1 / 2 < α → ∃ δ γ : ℝ, ∃ M₀ : ℕ, 0 < δ ∧ 0 < γ ∧ ∀ {n M : ℕ}, M₀ ≤ M → α * (M : ℝ) ≤ (n : ℝ) →
        unifProb (fun h : Fin n → Fin M × Fin M => (minStash (toSingleTableCuckoo h) : ℝ) < δ * (M : ℝ)) ≤
          Real.exp (-γ * (M : ℝ))) :=
  ⟨fun hm hnm v K => (pagh_rodler_subcritical_walk_sum hm hnm v).1 K, fun hc0 hc1 s =>
     ⟨let ⟨C, hC0, hC⟩ := kmw10_stash_failure_tail hc0 hc1 s; ⟨C, hC0, fun hM hl => (hC hM hl).1⟩, fun hs => by
        obtain ⟨C', hC'0, hC'⟩ := kmw10_stash_failure_tail hc0 hc1 (s - 1); refine ⟨C', hC'0, fun hM hl => ?_⟩
        rw [(kmw10_stash_convention_equiv toSingleTableCuckoo s).2 hs]
        simpa [Nat.sub_add_cancel hs] using (hC' hM hl).1⟩,
   ⟨k4_minStash_eq_two.2.2, k4_minStash_eq_two.1, k4_minStash_eq_two.2.1⟩,
   fun hα => dm03_analytic_phase_transition hα,
   fun hu => (borel_tanner_series hu).1.2,
   fun k hk => pitman_labeled_tree_lb k hk,
   fun hα => dm03_supercritical_linear_stash_explosion hα⟩

end SupercriticalDM03

end PNP.PaghRodlerSharpLoadAndStashCore

