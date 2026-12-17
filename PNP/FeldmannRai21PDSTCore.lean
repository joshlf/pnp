/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Parameterized Directed Steiner Tree LP `(PDST)`, Duality, Correctness, and Degree-3 Reduction

Formalization of Section 2 and Appendix A of Andreas Emil Feldmann and Ashutosh Rai,
*"On Extended Formulations For Parameterized Steiner Trees"*, 16th International Symposium on
Parameterized and Exact Computation (IPEC 2021), LIPIcs Vol. 214, Art. 18, pp. 18:1–18:16
(`doi:10.4230/LIPIcs.IPEC.2021.18`), strictly over `ℚ` and `ℕ`:

1. **Directed Graphs, Walks, Reachability, and Minimal Arborescences (`Section 1`):**
   Simple loopless directed graphs `DiGraph`, edge-list walks `IsWalk` with cycle shortcutting and
   computable decidable `Reachable`, general `DSTInstance` (`T.Nonempty`, `[FR21-E4]`), inclusion-
   minimal arborescences `IsMinimalArborescence`, and `ReducedDSTInstance`.
2. **Reachability Sets `R_{T'}`, Unordered Disjoint Pairs, `(PDST)` and `(PDST*)` (`Section 2`):**
   Exact unordered-pair indexing `{T₁, T₂}` (`(3^k - 1) / 2` pairs), exact active-variable bound
   `≤ ((3^k - 1) / 2) * |E|` and constraint bound `≤ (2^k - 1) * |V| + ((3^k - 1) / 2) * |E|`,
   primal LP `IsPDSTFeasible`, dual LP `IsPDSTDualFeasible`, exact rational weak duality
   (`pdst_weak_duality`), and complementary slackness (`pdst_complementary_slackness`).
3. **Correctness of `(PDST)` (`Section 3`, Lemmas 3–4, Theorem 5, `[FR21-E6..E7]`):**
   - `lemma3_dst_to_pdst` (Lemma 3, with `[FR21-E7]` exact subtree-union partition `T₃ ∪ T₄ = T₁`).
   - `lemma4_pdst_to_dst` (repaired Lemma 4, `[FR21-E6]`: strong induction on total integer variable
     sum eliminates zero-weight directed cycles cleanly).
   - `theorem5_pdst_correctness` (Theorem 5 equivalence).
4. **Polynomial-Size Degree-3 Reduction (`Section 4`, Appendix A Lemma 13, `[FR21-E9]`):**
   Two-stage leaf-attachment and port-cycle expansion `reducedOfDST`, proving
   `lemma13_degree3_reduction` with honest `"weight ≤ W"` equivalence (`[FR21-E9]`) and linear
   `O(|V| + |E|)` size bounds.

All statements and proofs are exact over `ℚ` and `ℕ` with standard Lean axioms only.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PNP.FeldmannRai21PDSTCore

/-! ## Section 1: Simple Directed Graphs, Walks, Reachability, and Arborescences -/

section WalksBasic

variable {V : Type}

/-- A simple loopless directed graph on finite vertex type `V`. -/
structure DiGraph (V : Type) [DecidableEq V] [Fintype V] where
  -- Directed edge set `E ⊆ V × V`.
  edges : Finset (V × V)
  -- No self-loops `(v, v) ∈ E`.
  loopless : ∀ e ∈ edges, e.1 ≠ e.2

/-- Directed edge-list walk `IsWalk E u v p` from `u` to `v` using edges in `E`. -/
inductive IsWalk (E : Finset (V × V)) : V → V → List (V × V) → Prop where
  -- Empty walk at vertex `v`.
  | nil (v : V) : IsWalk E v v []
  -- Prepending an edge `(u, v) ∈ E` onto a walk from `v` to `w`.
  | cons {u v w : V} {p : List (V × V)} (he : (u, v) ∈ E) (hp : IsWalk E v w p) :
      IsWalk E u w ((u, v) :: p)

/-- Walk concatenation. -/
theorem IsWalk.append {E : Finset (V × V)} {u v w : V} {p q : List (V × V)}
    (hp : IsWalk E u v p) (hq : IsWalk E v w q) : IsWalk E u w (p ++ q) := by
  induction hp with
  | nil _ => exact hq
  | cons he _ ih => exact IsWalk.cons he (ih hq)

/-- Re-typing a walk into any edge set `E₂` containing all edges of `p`. -/
theorem IsWalk.of_edges_mem {E₁ E₂ : Finset (V × V)} {u v : V} {p : List (V × V)}
    (hp : IsWalk E₁ u v p) (hsub : ∀ e ∈ p, e ∈ E₂) : IsWalk E₂ u v p := by
  induction hp with
  | nil _ => exact IsWalk.nil _
  | cons _ _ ih =>
    exact IsWalk.cons (hsub _ List.mem_cons_self) (ih fun e he => hsub e (List.mem_cons_of_mem _ he))

/-- Every edge appearing in a walk lies in `E`. -/
theorem IsWalk.edge_mem {E : Finset (V × V)} {u v : V} {p : List (V × V)}
    (hp : IsWalk E u v p) : ∀ e ∈ p, e ∈ E := by
  induction hp with
  | nil _ => intro _ h; cases h
  | cons he _ ih =>
    intro e h; rcases List.mem_cons.mp h with rfl | hm
    · exact he
    · exact ih e hm

/-- Monotonicity of walks under edge-set inclusion. -/
theorem IsWalk.mono {E₁ E₂ : Finset (V × V)} (hsub : E₁ ⊆ E₂) {u v : V} {p : List (V × V)}
    (hp : IsWalk E₁ u v p) : IsWalk E₂ u v p :=
  hp.of_edges_mem fun e he => hsub (hp.edge_mem e he)

/-- Every nonempty walk from `u` to `v` has a last edge into `v`. -/
theorem IsWalk.exists_last_edge {E : Finset (V × V)} {u v : V} {p : List (V × V)}
    (hp : IsWalk E u v p) (hne : p ≠ []) :
    ∃ (w : V) (q : List (V × V)), IsWalk E u w q ∧ (w, v) ∈ E ∧ p = q ++ [(w, v)] := by
  induction hp with
  | nil _ => exact absurd rfl hne
  | @cons a b c r he hr ih =>
    cases r with
    | nil => cases hr; exact ⟨a, [], IsWalk.nil a, he, rfl⟩
    | cons e' r' =>
      obtain ⟨w, q, hq, hlast, hreq⟩ := ih (List.cons_ne_nil e' r')
      exact ⟨w, (a, b) :: q, IsWalk.cons he hq, hlast, by simp [hreq]⟩

/-- Sequence of vertices visited by a walk starting at `u`. -/
def walkVertices : V → List (V × V) → List V
  | u, [] => [u]
  | u, e :: p => u :: walkVertices e.2 p

/-- Length of `walkVertices u p` is `p.length + 1`. -/
@[simp] theorem walkVertices_length (u : V) (p : List (V × V)) :
    (walkVertices u p).length = p.length + 1 := by
  induction p generalizing u with
  | nil => rfl
  | cons e p ih => simp [walkVertices, ih]

/-- Ending vertex of a walk is in `walkVertices u p`. -/
theorem IsWalk.mem_walkVertices_end {E : Finset (V × V)} {u v : V} {p : List (V × V)}
    (hp : IsWalk E u v p) : v ∈ walkVertices u p := by
  induction hp with
  | nil _ => simp [walkVertices]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- First endpoint of every edge in `p` lies in `walkVertices u p`. -/
theorem IsWalk.edge_fst_mem_walkVertices {E : Finset (V × V)} {u v : V} {p : List (V × V)}
    (hp : IsWalk E u v p) {e : V × V} (he : e ∈ p) : e.1 ∈ walkVertices u p := by
  induction hp with
  | nil _ => cases he
  | cons _ _ ih =>
    rcases List.mem_cons.mp he with rfl | hm
    · simp [walkVertices]
    · exact List.mem_cons_of_mem _ (ih hm)

/-- Splitting a walk at any intermediate vertex `x ∈ walkVertices u p`. -/
theorem IsWalk.split_at_vertex {E : Finset (V × V)} {u v x : V} {p : List (V × V)}
    (hp : IsWalk E u v p) (hx : x ∈ walkVertices u p) :
    ∃ p₁ p₂ : List (V × V), p = p₁ ++ p₂ ∧ IsWalk E u x p₁ ∧ IsWalk E x v p₂ := by
  induction hp with
  | nil _ =>
    simp only [walkVertices, List.mem_singleton] at hx
    subst hx; exact ⟨[], [], rfl, IsWalk.nil _, IsWalk.nil _⟩
  | @cons a b c r he hr ih =>
    simp only [walkVertices, List.mem_cons] at hx
    rcases hx with rfl | hm
    · exact ⟨[], (x, b) :: r, rfl, IsWalk.nil _, IsWalk.cons he hr⟩
    · obtain ⟨p₁, p₂, hcat, hp₁, hp₂⟩ := ih hm
      exact ⟨(a, b) :: p₁, p₂, by simp [hcat], IsWalk.cons he hp₁, hp₂⟩

/-- Splitting a walk at an edge `e ∈ p`. -/
theorem IsWalk.split_at_edge {E : Finset (V × V)} {u v : V} {p : List (V × V)}
    (hp : IsWalk E u v p) {e : V × V} (he : e ∈ p) :
    ∃ p₁ p₂ : List (V × V), p = p₁ ++ e :: p₂ ∧ IsWalk E u e.1 p₁ ∧ IsWalk E e.2 v p₂ := by
  induction hp with
  | nil _ => cases he
  | @cons a b c r h1 hr ih =>
    rcases List.mem_cons.mp he with rfl | hm
    · exact ⟨[], r, rfl, IsWalk.nil _, hr⟩
    · obtain ⟨p₁, p₂, hcat, hp₁, hp₂⟩ := ih hm
      exact ⟨(a, b) :: p₁, p₂, by simp [hcat], IsWalk.cons h1 hp₁, hp₂⟩

/-- Vertices of a concatenated walk `p₁ ++ p₂`. -/
theorem walkVertices_append {E : Finset (V × V)} {u v : V} {p₁ p₂ : List (V × V)}
    (hp₁ : IsWalk E u v p₁) :
    walkVertices u (p₁ ++ p₂) = (walkVertices u p₁).dropLast ++ walkVertices v p₂ := by
  induction hp₁ with
  | nil _ => simp [walkVertices]
  | @cons a b c r _ hr ih =>
    cases r with
    | nil => cases hr; simp [walkVertices]
    | cons e' r' =>
      change a :: walkVertices b ((e' :: r') ++ p₂) =
        (a :: walkVertices b (e' :: r')).dropLast ++ walkVertices c p₂
      rw [ih]; simp [walkVertices]

/-- In a vertex-simple walk `p₁ ++ (a, b) :: p₂`, `a` does not reappear in `walkVertices b p₂`. -/
theorem simple_walk_tail_not_in_suffix {E : Finset (V × V)} {u a b : V} {p₁ p₂ : List (V × V)}
    (hp₁ : IsWalk E u a p₁) (hnd : (walkVertices u (p₁ ++ (a, b) :: p₂)).Nodup) :
    a ∉ walkVertices b p₂ := by
  rw [walkVertices_append hp₁] at hnd
  have hnd2 := (List.nodup_append.mp hnd).2.1
  simp only [walkVertices, List.nodup_cons] at hnd2
  exact hnd2.1

/-- Every walk contains a simple (vertex-`Nodup`) subwalk between the same endpoints. -/
theorem IsWalk.exists_simple {E : Finset (V × V)} {u v : V} {p : List (V × V)}
    (hp : IsWalk E u v p) :
    ∃ q : List (V × V), IsWalk E u v q ∧ (walkVertices u q).Nodup ∧
      q.length ≤ p.length ∧ ∀ e ∈ q, e ∈ p := by
  suffices h : ∀ n (x y : V) (w : List (V × V)), w.length ≤ n → IsWalk E x y w →
      ∃ q : List (V × V), IsWalk E x y q ∧ (walkVertices x q).Nodup ∧
        q.length ≤ w.length ∧ ∀ e ∈ q, e ∈ w from
    h p.length u v p le_rfl hp
  intro n
  induction n with
  | zero =>
    intro x y w hlen hw
    cases w with
    | nil => exact ⟨[], hw, by simp [walkVertices], le_rfl, fun _ h => h⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro x y w hlen hw
    cases hw with
    | nil _ => exact ⟨[], IsWalk.nil _, by simp [walkVertices], le_rfl, fun _ h => h⟩
    | @cons _ b _ r he hr =>
      have hrlen : r.length ≤ n := by simpa using hlen
      obtain ⟨q, hq, hnd, hqlen, hqsub⟩ := ih b y r hrlen hr
      by_cases hxq : x ∈ walkVertices b q
      · obtain ⟨q₁, q₂, hcat, _, hq₂⟩ := hq.split_at_vertex hxq
        have hq₂len : q₂.length ≤ q.length := by rw [hcat, List.length_append]; omega
        obtain ⟨q', hq', hnd', hq'len, hq'sub⟩ := ih x y q₂ (hq₂len.trans (hqlen.trans hrlen)) hq₂
        refine ⟨q', hq', hnd', by simp; omega, fun e he' => ?_⟩
        exact List.mem_cons_of_mem _
          (hqsub e (by rw [hcat]; exact List.mem_append_right _ (hq'sub e he')))
      · refine ⟨(x, b) :: q, IsWalk.cons he hq, by simp [walkVertices, hxq, hnd],
          by simp; omega, fun e heq => ?_⟩
        rcases List.mem_cons.mp heq with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hqsub e hm)

/-- A vertex-simple walk in a finite graph has length strictly less than `|V|`. -/
theorem walkVertices_nodup_length_lt [Fintype V] {u : V} {p : List (V × V)}
    (hnd : (walkVertices u p).Nodup) : p.length < Fintype.card V := by
  have hle := hnd.length_le_card; rw [walkVertices_length] at hle; omega

/-- Reachability from `u` to `v` in edge set `E`. -/
def Reachable (E : Finset (V × V)) (u v : V) : Prop := ∃ p : List (V × V), IsWalk E u v p

/-- Reflexivity of `Reachable`. -/
theorem Reachable.refl {E : Finset (V × V)} (v : V) : Reachable E v v := ⟨[], IsWalk.nil v⟩

/-- Transitivity of `Reachable`. -/
theorem Reachable.trans {E : Finset (V × V)} {u v w : V}
    (h₁ : Reachable E u v) (h₂ : Reachable E v w) : Reachable E u w := by
  obtain ⟨p, hp⟩ := h₁; obtain ⟨q, hq⟩ := h₂; exact ⟨p ++ q, hp.append hq⟩

/-- Single-edge reachability. -/
theorem Reachable.edge {E : Finset (V × V)} {u v : V} (he : (u, v) ∈ E) : Reachable E u v :=
  ⟨[(u, v)], IsWalk.cons he (IsWalk.nil v)⟩

/-- Monotonicity of reachability under edge-set inclusion. -/
theorem Reachable.mono {E₁ E₂ : Finset (V × V)} (hsub : E₁ ⊆ E₂) {u v : V}
    (h : Reachable E₁ u v) : Reachable E₂ u v := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.mono hsub⟩

end WalksBasic

section WalksDec

variable {V : Type} [DecidableEq V]

/-- Incoming edges `δ⁻_E(v)` of vertex `v` in an edge subset `E`. -/
def inEdgesOf (E : Finset (V × V)) (v : V) : Finset (V × V) := E.filter fun e => e.2 = v

/-- Outgoing edges `δ⁺_E(v)` of vertex `v` in an edge subset `E`. -/
def outEdgesOf (E : Finset (V × V)) (v : V) : Finset (V × V) := E.filter fun e => e.1 = v

/-- Membership in `inEdgesOf E v`. -/
@[simp] theorem mem_inEdgesOf {E : Finset (V × V)} {v : V} {e : V × V} :
    e ∈ inEdgesOf E v ↔ e ∈ E ∧ e.2 = v := Finset.mem_filter

/-- Membership in `outEdgesOf E v`. -/
@[simp] theorem mem_outEdgesOf {E : Finset (V × V)} {v : V} {e : V × V} :
    e ∈ outEdgesOf E v ↔ e ∈ E ∧ e.1 = v := Finset.mem_filter

/-- Incoming edges `δ⁻(v)` of `v` in `G`. -/
def DiGraph.inEdges [Fintype V] (G : DiGraph V) (v : V) : Finset (V × V) := inEdgesOf G.edges v

/-- Outgoing edges `δ⁺(v)` of `v` in `G`. -/
def DiGraph.outEdges [Fintype V] (G : DiGraph V) (v : V) : Finset (V × V) := outEdgesOf G.edges v

/-- In-degree `deg⁻(v)` of `v` in `G`. -/
def DiGraph.inDeg [Fintype V] (G : DiGraph V) (v : V) : ℕ := (G.inEdges v).card

/-- Out-degree `deg⁺(v)` of `v` in `G`. -/
def DiGraph.outDeg [Fintype V] (G : DiGraph V) (v : V) : ℕ := (G.outEdges v).card

/-- Bounded-length boolean reachability checker for computable decidability of `Reachable`. -/
def canReachIn (E : Finset (V × V)) : ℕ → V → V → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
      canReachIn E k u v || decide (∃ e ∈ outEdgesOf E u, canReachIn E k e.2 v = true)

/-- `canReachIn E k u v = true` iff there exists a walk from `u` to `v` of length at most `k`. -/
theorem canReachIn_eq_true_iff (E : Finset (V × V)) (k : ℕ) (u v : V) :
    canReachIn E k u v = true ↔ ∃ p : List (V × V), IsWalk E u v p ∧ p.length ≤ k := by
  induction k generalizing u with
  | zero =>
    simp only [canReachIn, decide_eq_true_eq, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h => h ▸ ⟨[], IsWalk.nil u, rfl⟩, fun ⟨p, hp, h0⟩ => by subst h0; cases hp; rfl⟩
  | succ k ih =>
    simp only [canReachIn, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨⟨a, b⟩, he, hrec⟩)
      · obtain ⟨p, hp, hlen⟩ := (ih u).mp h; exact ⟨p, hp, Nat.le_succ_of_le hlen⟩
      · obtain ⟨p, hp, hlen⟩ := (ih b).mp hrec
        rw [mem_outEdgesOf] at he; rcases he with ⟨heE, h1⟩; dsimp only at h1; subst h1
        exact ⟨(a, b) :: p, IsWalk.cons heE hp, Nat.succ_le_succ hlen⟩
    · rintro ⟨p, hp, hlen⟩
      cases hp with
      | nil _ => exact Or.inl ((ih v).mpr ⟨[], IsWalk.nil _, Nat.zero_le k⟩)
      | @cons _ b _ r he hr =>
        exact Or.inr ⟨(u, b), mem_outEdgesOf.mpr ⟨he, rfl⟩,
          (ih b).mpr ⟨r, hr, by simpa using hlen⟩⟩

/-- `Reachable E u v` is equivalent to `canReachIn E (Fintype.card V) u v = true`. -/
theorem reachable_iff_canReachIn [Fintype V] (E : Finset (V × V)) (u v : V) :
    Reachable E u v ↔ canReachIn E (Fintype.card V) u v = true := by
  rw [canReachIn_eq_true_iff]
  exact ⟨fun ⟨_, hp⟩ => by
      obtain ⟨q, hq, hnd, _, _⟩ := hp.exists_simple
      exact ⟨q, hq, Nat.le_of_lt (walkVertices_nodup_length_lt hnd)⟩,
    fun ⟨p, hp, _⟩ => ⟨p, hp⟩⟩

/-- Computable decidability instance for `Reachable E u v`. -/
instance decidableReachable [Fintype V] (E : Finset (V × V)) (u v : V) :
    Decidable (Reachable E u v) :=
  decidable_of_iff (canReachIn E (Fintype.card V) u v = true)
    (reachable_iff_canReachIn E u v).symm

/-- In a graph with out-degree `≤ 1`, two walks from the same vertex have comparable endpoints. -/
theorem outDeg_le_one_walk_dichotomy {A : Finset (V × V)}
    (hdeg : ∀ v : V, (outEdgesOf A v).card ≤ 1) {u v w : V} {p q : List (V × V)}
    (hp : IsWalk A u v p) (hq : IsWalk A u w q) :
    Reachable A v w ∨ Reachable A w v := by
  induction hp generalizing q with
  | nil _ => exact Or.inl ⟨q, hq⟩
  | @cons x b _ r h1 hr ih =>
    cases hq with
    | nil _ => exact Or.inr ⟨(w, b) :: r, IsWalk.cons h1 hr⟩
    | @cons _ b' _ r' h2 hr' =>
      have heq : (x, b) = (x, b') := Finset.card_le_one.mp (hdeg x)
        (x, b) (mem_outEdgesOf.mpr ⟨h1, rfl⟩) (x, b') (mem_outEdgesOf.mpr ⟨h2, rfl⟩)
      injection heq with _ hbb'; subst hbb'
      exact ih hr'

/-- In a graph with out-degree `≤ 1` and sink `r` (`outDeg r = 0`), no cycle vertex reaches `r`. -/
theorem outDeg_le_one_no_cycle_reaches_sink {A : Finset (V × V)}
    (hdeg : ∀ v : V, (outEdgesOf A v).card ≤ 1) {r : V} (hr0 : outEdgesOf A r = ∅)
    {u : V} {c : List (V × V)} (hc : IsWalk A u u c) (hcne : c ≠ []) :
    ¬ Reachable A u r := by
  intro ⟨p, hp⟩
  suffices h : ∀ n (x : V) (p : List (V × V)), p.length ≤ n → IsWalk A x r p →
      ∀ (c : List (V × V)), IsWalk A x x c → c ≠ [] → False from
    h p.length u p le_rfl hp c hc hcne
  intro n
  induction n with
  | zero =>
    intro x p hlen hp c hc hcne
    cases p with
    | nil =>
      cases hp; cases hc with
      | nil _ => exact hcne rfl
      | cons hstep _ =>
        have hmem : (_, _) ∈ outEdgesOf A r := mem_outEdgesOf.mpr ⟨hstep, rfl⟩
        rw [hr0] at hmem; exact Finset.notMem_empty _ hmem
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro x p hlen hp c hc hcne
    cases hp with
    | nil =>
      cases hc with
      | nil _ => exact hcne rfl
      | cons hstep _ =>
        have hmem : (_, _) ∈ outEdgesOf A r := mem_outEdgesOf.mpr ⟨hstep, rfl⟩
        rw [hr0] at hmem; exact Finset.notMem_empty _ hmem
    | @cons _ b _ p' h1 hp' =>
      cases hc with
      | nil _ => exact hcne rfl
      | @cons _ b' _ c' h2 hc' =>
        have heq : (x, b) = (x, b') := Finset.card_le_one.mp (hdeg x)
          (x, b) (mem_outEdgesOf.mpr ⟨h1, rfl⟩) (x, b') (mem_outEdgesOf.mpr ⟨h2, rfl⟩)
        injection heq with _ hbb'; subst hbb'
        exact ih b p' (by simpa using hlen) hp' (c' ++ [(x, b)])
          (hc'.append (IsWalk.cons h1 (IsWalk.nil b))) (by simp)

end WalksDec

section InstancesAndArborescences

variable {V : Type} [DecidableEq V] [Fintype V]

/-- A Directed Steiner Tree instance `(G, T, r, w)` with nonempty terminal set `T` (`[FR21-E4]`),
root `r ∉ T`, and nonnegative rational edge weights `w ≥ 0`. -/
structure DSTInstance (V : Type) [DecidableEq V] [Fintype V] where
  -- Underlying simple directed graph.
  G : DiGraph V
  -- Terminal vertex set `T ⊆ V`.
  T : Finset V
  -- Distinguished root vertex `r ∈ V`.
  r : V
  -- Rational edge weight function `w : V × V → ℚ`.
  w : V × V → ℚ
  -- Nonempty terminal guard (`[FR21-E4]`).
  T_nonempty : T.Nonempty
  -- Root is disjoint from terminals (`r ∉ T`).
  r_not_mem_T : r ∉ T
  -- Nonnegative edge weights (`w(e) ≥ 0`).
  w_nonneg : ∀ e : V × V, 0 ≤ w e

/-- Total rational weight of an edge subset `A`. -/
def dstWeight (I : DSTInstance V) (A : Finset (V × V)) : ℚ := ∑ e ∈ A, I.w e

/-- Monotonicity of `dstWeight` under edge-set inclusion (using `w ≥ 0`). -/
theorem dstWeight_mono (I : DSTInstance V) {A B : Finset (V × V)} (hsub : A ⊆ B) :
    dstWeight I A ≤ dstWeight I B :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => I.w_nonneg e

/-- A feasible Directed Steiner Tree subgraph connecting every terminal `t ∈ T` to `r`. -/
def IsDSTSubgraph (I : DSTInstance V) (A : Finset (V × V)) : Prop :=
  A ⊆ I.G.edges ∧ ∀ t ∈ I.T, Reachable A t I.r

/-- An inclusion-wise minimal feasible DST subgraph (minimal Steiner arborescence). -/
def IsMinimalArborescence (I : DSTInstance V) (A : Finset (V × V)) : Prop :=
  IsDSTSubgraph I A ∧ ∀ A' ⊂ A, ¬ IsDSTSubgraph I A'

/-- Every feasible DST subgraph contains an inclusion-minimal arborescence of no greater weight. -/
theorem exists_minimalArborescence (I : DSTInstance V) {A : Finset (V × V)}
    (hA : IsDSTSubgraph I A) :
    ∃ A' : Finset (V × V), A' ⊆ A ∧ IsMinimalArborescence I A' ∧
      dstWeight I A' ≤ dstWeight I A := by
  suffices h : ∀ n (B : Finset (V × V)), B.card ≤ n → IsDSTSubgraph I B →
      ∃ A' : Finset (V × V), A' ⊆ B ∧ IsMinimalArborescence I A' from by
    obtain ⟨A', hsub, hmin⟩ := h A.card A le_rfl hA
    exact ⟨A', hsub, hmin, dstWeight_mono I hsub⟩
  intro n
  induction n with
  | zero =>
    intro B hcard hB
    exact ⟨B, Finset.Subset.refl B, hB, fun B' hss _ => by
      have := Finset.card_lt_card hss; omega⟩
  | succ n ih =>
    intro B hcard hB
    by_cases hmin : ∀ B' ⊂ B, ¬ IsDSTSubgraph I B'
    · exact ⟨B, Finset.Subset.refl B, hB, hmin⟩
    · push Not at hmin
      obtain ⟨B', hss, hB'⟩ := hmin
      obtain ⟨A', hsub', hAmin⟩ := ih B' (by have := Finset.card_lt_card hss; omega) hB'
      exact ⟨A', hsub'.trans hss.subset, hAmin⟩

/-- In a minimal arborescence, every edge `e ∈ A` appears on some simple `t → r` walk. -/
theorem minimalArb_edge_on_simple_walk {I : DSTInstance V} {A : Finset (V × V)}
    (hA : IsMinimalArborescence I A) {e : V × V} (he : e ∈ A) :
    ∃ (t : V) (p : List (V × V)), t ∈ I.T ∧ IsWalk A t I.r p ∧
      (walkVertices t p).Nodup ∧ e ∈ p := by
  by_contra hnone
  have hsub : IsDSTSubgraph I (A.erase e) := by
    refine ⟨(Finset.erase_subset e A).trans hA.1.1, fun t ht => ?_⟩
    obtain ⟨_, hp⟩ := hA.1.2 t ht
    obtain ⟨q, hq, hnd, _, _⟩ := hp.exists_simple
    have henot : e ∉ q := fun hm => hnone ⟨t, q, ht, hq, hnd, hm⟩
    exact ⟨q, hq.of_edges_mem fun e' he' =>
      Finset.mem_erase.mpr ⟨fun heq => henot (heq ▸ he'), hq.edge_mem e' he'⟩⟩
  exact hA.2 (A.erase e) (Finset.erase_ssubset he) hsub

/-- In a minimal arborescence, the root `I.r` has out-degree `0`. -/
theorem minimalArb_root_outDeg_zero {I : DSTInstance V} {A : Finset (V × V)}
    (hA : IsMinimalArborescence I A) : outEdgesOf A I.r = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_outEdgesOf, Finset.notMem_empty, iff_false, not_and]
  intro heA h1; subst h1
  obtain ⟨_, p, _, hp, hnd, hep⟩ := minimalArb_edge_on_simple_walk hA heA
  obtain ⟨p₁, p₂, hcat, hp₁, hp₂⟩ := hp.split_at_edge hep
  exact simple_walk_tail_not_in_suffix hp₁ (hcat ▸ hnd) hp₂.mem_walkVertices_end

/-- In a minimal arborescence, every vertex has out-degree at most `1`. -/
theorem minimalArb_outDeg_le_one {I : DSTInstance V} {A : Finset (V × V)}
    (hA : IsMinimalArborescence I A) (u : V) : (outEdgesOf A u).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro ⟨a₁, b₁⟩ he₁ ⟨a₂, b₂⟩ he₂
  rw [mem_outEdgesOf] at he₁ he₂
  rcases he₁ with ⟨he₁A, h1⟩; rcases he₂ with ⟨he₂A, h2⟩
  dsimp only at h1 h2; subst a₁; subst a₂
  by_contra hne
  obtain ⟨_, p, _, hp, hnd, he₁p⟩ := minimalArb_edge_on_simple_walk hA he₁A
  obtain ⟨p₁, p₂, hcat, hp₁, hp₂⟩ := hp.split_at_edge he₁p
  have hu_notin : u ∉ walkVertices b₁ p₂ := simple_walk_tail_not_in_suffix hp₁ (hcat ▸ hnd)
  have he₂_notin_p₂ : (u, b₂) ∉ p₂ := fun hm => hu_notin (hp₂.edge_fst_mem_walkVertices hm)
  have hQ : IsWalk (A.erase (u, b₂)) u I.r ((u, b₁) :: p₂) :=
    IsWalk.cons (Finset.mem_erase.mpr ⟨hne, he₁A⟩)
      (hp₂.of_edges_mem fun e' he' =>
        Finset.mem_erase.mpr ⟨fun heq => he₂_notin_p₂ (heq ▸ he'), hp₂.edge_mem e' he'⟩)
  have hsub : IsDSTSubgraph I (A.erase (u, b₂)) := by
    refine ⟨(Finset.erase_subset _ A).trans hA.1.1, fun t ht => ?_⟩
    obtain ⟨_, hw⟩ := hA.1.2 t ht
    obtain ⟨q, hq, hqnd, _, _⟩ := hw.exists_simple
    by_cases hmem : (u, b₂) ∈ q
    · obtain ⟨q₁, q₂, hqcat, hq₁, hq₂⟩ := hq.split_at_edge hmem
      have he₂_notin_q₁ : (u, b₂) ∉ q₁ := fun hbad => by
        obtain ⟨q₁a, q₁b, hq₁cat, hq₁a, hq₁b⟩ := hq₁.split_at_edge hbad
        have hnd' : (walkVertices t (q₁a ++ (u, b₂) :: (q₁b ++ (u, b₂) :: q₂))).Nodup := by
          have : q = q₁a ++ (u, b₂) :: (q₁b ++ (u, b₂) :: q₂) := by simp [hqcat, hq₁cat]
          rwa [← this]
        exact simple_walk_tail_not_in_suffix hq₁a hnd'
          ((hq₁b.append (IsWalk.cons he₂A hq₂)).edge_fst_mem_walkVertices
            (e := (u, b₂)) (by simp))
      exact ⟨q₁ ++ (u, b₁) :: p₂,
        (hq₁.of_edges_mem fun e' he' =>
          Finset.mem_erase.mpr ⟨fun (heq : e' = (u, b₂)) => he₂_notin_q₁ (heq ▸ he'),
            hq₁.edge_mem e' he'⟩).append hQ⟩
    · exact ⟨q, hq.of_edges_mem fun e' he' =>
        Finset.mem_erase.mpr ⟨fun heq => hmem (heq ▸ he'), hq.edge_mem e' he'⟩⟩
  exact hA.2 (A.erase (u, b₂)) (Finset.erase_ssubset he₂A) hsub

/-- Every edge `e ∈ A` of a minimal arborescence lies on a terminal-to-root path. -/
theorem minimalArb_edge_terminal_and_root {I : DSTInstance V} {A : Finset (V × V)}
    (hA : IsMinimalArborescence I A) {e : V × V} (he : e ∈ A) :
    (∃ t ∈ I.T, Reachable A t e.1) ∧ Reachable A e.2 I.r := by
  obtain ⟨t, p, ht, hp, _, hep⟩ := minimalArb_edge_on_simple_walk hA he
  obtain ⟨p₁, p₂, _, hp₁, hp₂⟩ := hp.split_at_edge hep
  exact ⟨⟨t, ht, p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩

/-- Terminals in the subtree of `A` rooted at `u`: `{t ∈ T | Reachable A t u}`. -/
def subtreeTerms (I : DSTInstance V) (A : Finset (V × V)) (u : V) : Finset V :=
  I.T.filter fun t => Reachable A t u

/-- In a minimal arborescence, distinct incoming edges into `u` have disjoint terminal subtrees. -/
theorem minimalArb_inEdge_subtree_disjoint {I : DSTInstance V} {A : Finset (V × V)}
    (hA : IsMinimalArborescence I A) {u w₁ w₂ : V}
    (h₁ : (w₁, u) ∈ A) (h₂ : (w₂, u) ∈ A) (hne : w₁ ≠ w₂) :
    Disjoint (subtreeTerms I A w₁) (subtreeTerms I A w₂) := by
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  simp only [subtreeTerms, Finset.mem_filter] at ht₁ ht₂
  obtain ⟨_, hp₁⟩ := ht₁.2; obtain ⟨_, hp₂⟩ := ht₂.2
  have hdeg := minimalArb_outDeg_le_one hA
  have hr0 := minimalArb_root_outDeg_zero hA
  have hreach_u : Reachable A u I.r := (minimalArb_edge_terminal_and_root hA h₁).2
  have hcyc : ∀ (a b : V) (_ : (a, u) ∈ A) (_ : (b, u) ∈ A), a ≠ b → Reachable A a b → False := by
    intro a b ha hb hab ⟨q, hq⟩
    cases hq with
    | nil _ => exact hab rfl
    | @cons _ x _ q' hstep hq' =>
      have heq : (a, x) = (a, u) := Finset.card_le_one.mp (hdeg a)
        (a, x) (mem_outEdgesOf.mpr ⟨hstep, rfl⟩) (a, u) (mem_outEdgesOf.mpr ⟨ha, rfl⟩)
      injection heq with _ hxu; subst x
      exact outDeg_le_one_no_cycle_reaches_sink hdeg hr0
        (hq'.append (IsWalk.cons hb (IsWalk.nil u))) (by simp) hreach_u
  rcases outDeg_le_one_walk_dichotomy hdeg hp₁ hp₂ with h12 | h21
  · exact hcyc w₁ w₂ h₁ h₂ hne h12
  · exact hcyc w₂ w₁ h₂ h₁ hne.symm h21

/-- For `u ∉ I.T`, `subtreeTerms I A u` is the union of `subtreeTerms` over in-neighbors of `u`. -/
theorem minimalArb_subtreeTerms_eq_biUnion {I : DSTInstance V} {A : Finset (V × V)}
    {u : V} (hu : u ∉ I.T) :
    subtreeTerms I A u = (inEdgesOf A u).biUnion (fun e => subtreeTerms I A e.1) := by
  ext t
  simp only [subtreeTerms, Finset.mem_filter, Finset.mem_biUnion, mem_inEdgesOf]
  constructor
  · rintro ⟨ht, p, hp⟩
    cases p with
    | nil => cases hp; exact absurd ht hu
    | cons e' r' =>
      obtain ⟨w, q, hq, hlast, _⟩ := hp.exists_last_edge (List.cons_ne_nil e' r')
      exact ⟨(w, u), ⟨hlast, rfl⟩, ht, q, hq⟩
  · rintro ⟨⟨a, b⟩, ⟨heA, hbu⟩, ht, q, hq⟩
    dsimp only at hbu; subst hbu
    exact ⟨ht, q ++ [(a, b)], hq.append (IsWalk.cons heA (IsWalk.nil b))⟩

/-- A reduced Directed Steiner Tree instance (Feldmann & Rai, IPEC 2021, Section 2). -/
structure ReducedDSTInstance (V : Type) [DecidableEq V] [Fintype V]
    extends DSTInstance V where
  -- Every terminal has in-degree `0`.
  term_inDeg : ∀ t ∈ T, G.inDeg t = 0
  -- Every terminal has out-degree `1`.
  term_outDeg : ∀ t ∈ T, G.outDeg t = 1
  -- The root has in-degree `1`.
  root_inDeg : G.inDeg r = 1
  -- The root has out-degree `0`.
  root_outDeg : G.outDeg r = 0
  -- Every Steiner vertex has total degree at most `3`.
  steiner_deg : ∀ v : V, v ∉ T → v ≠ r → G.inDeg v + G.outDeg v ≤ 3

/-- In a reduced instance, no edge enters any terminal. -/
theorem ReducedDSTInstance.not_mem_T_of_edge_snd (I : ReducedDSTInstance V) {e : V × V}
    (he : e ∈ I.G.edges) : e.2 ∉ I.T := by
  intro ht
  have h0 : (I.G.inEdges e.2).card = 0 := I.term_inDeg e.2 ht
  have hpos : 0 < (I.G.inEdges e.2).card := Finset.card_pos.mpr ⟨e, mem_inEdgesOf.mpr ⟨he, rfl⟩⟩
  omega

/-- In a reduced instance, no edge leaves the root. -/
theorem ReducedDSTInstance.ne_root_of_edge_fst (I : ReducedDSTInstance V) {e : V × V}
    (he : e ∈ I.G.edges) : e.1 ≠ I.r := by
  intro hr
  have h0 : (I.G.outEdges I.r).card = 0 := I.root_outDeg
  have hpos : 0 < (I.G.outEdges I.r).card := Finset.card_pos.mpr ⟨e, mem_outEdgesOf.mpr ⟨he, hr⟩⟩
  omega

/-- In a reduced instance, every terminal has a unique outgoing edge. -/
theorem ReducedDSTInstance.exists_unique_term_out (I : ReducedDSTInstance V) {t : V}
    (ht : t ∈ I.T) : ∃! v : V, (t, v) ∈ I.G.edges := by
  obtain ⟨⟨a, b⟩, he⟩ := Finset.card_eq_one.mp (I.term_outDeg t ht)
  have hmem : (a, b) ∈ I.G.outEdges t := by rw [he]; exact Finset.mem_singleton_self _
  rw [DiGraph.outEdges, mem_outEdgesOf] at hmem
  rcases hmem with ⟨heG, h1⟩; dsimp only at h1; subst h1
  refine ⟨b, heG, fun v hv => ?_⟩
  have hvmem : (a, v) ∈ I.G.outEdges a := mem_outEdgesOf.mpr ⟨hv, rfl⟩
  rw [he, Finset.mem_singleton] at hvmem; exact (Prod.mk.inj hvmem).2

/-- In a reduced instance, the root has a unique incoming edge. -/
theorem ReducedDSTInstance.exists_unique_root_in (I : ReducedDSTInstance V) :
    ∃! u : V, (u, I.r) ∈ I.G.edges := by
  obtain ⟨⟨a, b⟩, he⟩ := Finset.card_eq_one.mp I.root_inDeg
  have hmem : (a, b) ∈ I.G.inEdges I.r := by rw [he]; exact Finset.mem_singleton_self _
  rw [DiGraph.inEdges, mem_inEdgesOf] at hmem
  rcases hmem with ⟨heG, h2⟩; dsimp only at h2; subst b
  refine ⟨a, heG, fun u hu => ?_⟩
  have humem : (u, I.r) ∈ I.G.inEdges I.r := mem_inEdgesOf.mpr ⟨hu, rfl⟩
  rw [he, Finset.mem_singleton] at humem; exact (Prod.mk.inj humem).1

/-- In a reduced instance, only `t` can reach terminal `t ∈ T`. -/
theorem ReducedDSTInstance.eq_of_reachable_term (I : ReducedDSTInstance V) {t u : V}
    (ht : t ∈ I.T) (h : Reachable I.G.edges u t) : u = t := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => cases hp; rfl
  | cons e r =>
    obtain ⟨_, _, _, hlast, _⟩ := hp.exists_last_edge (List.cons_ne_nil e r)
    exact absurd ht (I.not_mem_T_of_edge_snd hlast)

end InstancesAndArborescences

/-! ## Section 2: Reachability Sets, Unordered Disjoint Pairs, `(PDST)`, and `(PDST*)` -/

section PDSTFormulation

variable {V : Type} [DecidableEq V]

/-- Reachability vertex set `R_{T'} ∩ V`: vertices reachable from every terminal `t ∈ T'`. -/
def reachVerts [Fintype V] (I : DSTInstance V) (T' : Finset V) : Finset V :=
  Finset.univ.filter fun u => ∀ t ∈ T', Reachable I.G.edges t u

/-- Membership in `reachVerts I T'`. -/
@[simp] theorem mem_reachVerts [Fintype V] (I : DSTInstance V) {T' : Finset V} {u : V} :
    u ∈ reachVerts I T' ↔ ∀ t ∈ T', Reachable I.G.edges t u := by simp [reachVerts]

/-- Antitonicity of `reachVerts` in the terminal subset. -/
theorem reachVerts_anti [Fintype V] (I : DSTInstance V) {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    reachVerts I S₂ ⊆ reachVerts I S₁ := by
  intro u hu; rw [mem_reachVerts] at hu ⊢; exact fun t ht => hu t (hsub ht)

/-- Forward closure of `reachVerts` along directed edges. -/
theorem reachVerts_edge_snd [Fintype V] (I : DSTInstance V) {T' : Finset V} {e : V × V}
    (he : e ∈ I.G.edges) (hu : e.1 ∈ reachVerts I T') : e.2 ∈ reachVerts I T' := by
  rw [mem_reachVerts] at hu ⊢; exact fun t ht => (hu t ht).trans (Reachable.edge he)

/-- Reachability edge set `R_{T'} ∩ E`: edges `uv ∈ E` with `u ∈ R_{T'}`. -/
def reachEdges [Fintype V] (I : DSTInstance V) (T' : Finset V) : Finset (V × V) :=
  I.G.edges.filter fun e => e.1 ∈ reachVerts I T'

/-- Unordered pair `{T₁, T₂}` represented as a 2-element finset of terminal subsets. -/
def mkPair (T₁ T₂ : Finset V) : Finset (Finset V) := {T₁, T₂}

/-- Commutativity of `mkPair`. -/
theorem mkPair_comm (T₁ T₂ : Finset V) : mkPair T₁ T₂ = mkPair T₂ T₁ := Finset.pair_comm T₁ T₂

/-- Equality characterization for `mkPair`. -/
theorem mkPair_eq_mkPair_iff {A B C D : Finset V} :
    mkPair A B = mkPair C D ↔ (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  constructor
  · intro h
    have hA : A ∈ mkPair C D := h ▸ Finset.mem_insert_self A {B}
    have hB : B ∈ mkPair C D := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
    have hC : C ∈ mkPair A B := h.symm ▸ Finset.mem_insert_self C {D}
    have hD : D ∈ mkPair A B := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self D)
    simp only [mkPair, Finset.mem_insert, Finset.mem_singleton] at hA hB hC hD
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · rcases hD with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hC with rfl | rfl <;> exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkPair_comm _ _

/-- Union of the terminal subsets in an unordered pair `p`. -/
def pairUnion (p : Finset (Finset V)) : Finset V := p.biUnion id

/-- `pairUnion (mkPair T₁ T₂) = T₁ ∪ T₂`. -/
@[simp] theorem pairUnion_mkPair (T₁ T₂ : Finset V) : pairUnion (mkPair T₁ T₂) = T₁ ∪ T₂ := by
  ext x; simp [pairUnion, mkPair]

/-- Disjoint subsets with nonempty union are always distinct (`T₁ ≠ T₂`). -/
theorem ne_of_disjoint_union_nonempty {T₁ T₂ : Finset V}
    (hd : Disjoint T₁ T₂) (hne : (T₁ ∪ T₂).Nonempty) : T₁ ≠ T₂ := by
  intro heq; subst heq; have h0 : T₁ = ∅ := disjoint_self.mp hd; subst h0; simp at hne

/-- Ordered disjoint pairs `(T₁, T₂)` of subsets of `T` with `T₁ ∪ T₂ ≠ ∅`. -/
def orderedPairs (T : Finset V) : Finset (Finset V × Finset V) :=
  (T.powerset ×ˢ T.powerset).filter fun p => Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).Nonempty

/-- Unordered disjoint pairs `{T₁, T₂}` of subsets of `T` with `T₁ ∪ T₂ ≠ ∅`. -/
def unorderedPairs (T : Finset V) : Finset (Finset (Finset V)) :=
  (orderedPairs T).image fun p => mkPair p.1 p.2

/-- Membership in `orderedPairs T`. -/
@[simp] theorem mem_orderedPairs {T : Finset V} {q : Finset V × Finset V} :
    q ∈ orderedPairs T ↔ q.1 ⊆ T ∧ q.2 ⊆ T ∧ Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).Nonempty := by
  simp [orderedPairs, and_assoc]

/-- Membership in `unorderedPairs T`. -/
theorem mem_unorderedPairs {T : Finset V} {p : Finset (Finset V)} :
    p ∈ unorderedPairs T ↔
      ∃ T₁ T₂ : Finset V, T₁ ⊆ T ∧ T₂ ⊆ T ∧ Disjoint T₁ T₂ ∧ (T₁ ∪ T₂).Nonempty ∧
        p = mkPair T₁ T₂ := by
  simp only [unorderedPairs, Finset.mem_image, mem_orderedPairs, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨h1, h2, hd, hne⟩, heq⟩ => ⟨A, B, h1, h2, hd, hne, heq.symm⟩,
    fun ⟨A, B, h1, h2, hd, hne, heq⟩ => ⟨A, B, ⟨h1, h2, hd, hne⟩, heq.symm⟩⟩

/-- Exact cardinality of all ordered disjoint pairs of subsets of `T`: `3^|T|`. -/
theorem card_all_disjoint_pairs (T : Finset V) :
    ((T.powerset ×ˢ T.powerset).filter fun p => Disjoint p.1 p.2).card = 3 ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    have h : ((∅ : Finset V).powerset ×ˢ (∅ : Finset V).powerset).filter
        (fun p => Disjoint p.1 p.2) = {(∅, ∅)} := by
      ext ⟨A, B⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.powerset_empty,
        Finset.mem_singleton, Prod.mk.injEq, and_iff_left_iff_imp]
      rintro ⟨rfl, rfl⟩; exact Finset.disjoint_empty_left _
    rw [h]; simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    let S := (s.powerset ×ˢ s.powerset).filter fun p => Disjoint p.1 p.2
    let f : (Finset V × Finset V) × Fin 3 → Finset V × Finset V := fun q =>
      match q.2.val with
      | 0 => q.1
      | 1 => (insert a q.1.1, q.1.2)
      | _ => (q.1.1, insert a q.1.2)
    have hnot : ∀ p ∈ S, a ∉ p.1 ∧ a ∉ p.2 := fun p hp => by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      exact ⟨fun h => ha (hp.1.1 h), fun h => ha (hp.1.2 h)⟩
    have himg : ((insert a s).powerset ×ˢ (insert a s).powerset).filter
        (fun p => Disjoint p.1 p.2) = (S ×ˢ (Finset.univ : Finset (Fin 3))).image f := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_image,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨hA, hB⟩, hd⟩
        have hsub : ∀ X ⊆ insert a s, a ∉ X → X ⊆ s := fun X hX haX x hx =>
          (Finset.mem_insert.mp (hX hx)).resolve_left fun h => haX (h ▸ hx)
        by_cases haA : a ∈ A
        · have haB : a ∉ B := fun h => Finset.disjoint_left.mp hd haA h
          refine ⟨((A.erase a, B), 1), ?_, by simp [f, Finset.insert_erase haA]⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr (hsub _ ((Finset.erase_subset a A).trans hA)
              (Finset.notMem_erase a A)),
             Finset.mem_powerset.mpr (hsub _ hB haB)⟩, hd.mono_left (Finset.erase_subset a A)⟩
        · by_cases haB : a ∈ B
          · refine ⟨((A, B.erase a), 2), ?_, by simp [f, Finset.insert_erase haB]⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr (hsub _ hA haA),
               Finset.mem_powerset.mpr (hsub _ ((Finset.erase_subset a B).trans hB)
                (Finset.notMem_erase a B))⟩, hd.mono_right (Finset.erase_subset a B)⟩
          · refine ⟨((A, B), 0), ?_, by simp [f]⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr (hsub _ hA haA),
               Finset.mem_powerset.mpr (hsub _ hB haB)⟩, hd⟩
      · rintro ⟨⟨⟨X, Y⟩, c⟩, hXY, heq⟩
        have hXY' := hXY
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hXY'
        fin_cases c <;> simp only [f, Prod.mk.injEq] at heq
        · rcases heq with ⟨rfl, rfl⟩
          exact ⟨⟨hXY'.1.1.trans (Finset.subset_insert a s),
            hXY'.1.2.trans (Finset.subset_insert a s)⟩, hXY'.2⟩
        · rcases heq with ⟨rfl, rfl⟩
          exact ⟨⟨Finset.insert_subset_insert a hXY'.1.1,
            hXY'.1.2.trans (Finset.subset_insert a s)⟩,
            Finset.disjoint_insert_left.mpr ⟨(hnot _ hXY).2, hXY'.2⟩⟩
        · rcases heq with ⟨rfl, rfl⟩
          exact ⟨⟨hXY'.1.1.trans (Finset.subset_insert a s),
            Finset.insert_subset_insert a hXY'.1.2⟩,
            Finset.disjoint_insert_right.mpr ⟨(hnot _ hXY).1, hXY'.2⟩⟩
    have hinj : Set.InjOn f ↑(S ×ˢ (Finset.univ : Finset (Fin 3))) := by
      rintro ⟨⟨A₁, B₁⟩, c₁⟩ h₁ ⟨⟨A₂, B₂⟩, c₂⟩ h₂ heq
      have hp₁ := (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).1
      have hp₂ := (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).1
      have hn₁ := hnot _ hp₁; have hn₂ := hnot _ hp₂
      fin_cases c₁ <;> fin_cases c₂ <;> simp only [f, Prod.mk.injEq] at heq
      · exact Prod.ext (Prod.ext heq.1 heq.2) rfl
      · exfalso; exact hn₁.1 (heq.1.symm ▸ Finset.mem_insert_self a _)
      · exfalso; exact hn₁.2 (heq.2.symm ▸ Finset.mem_insert_self a _)
      · exfalso; exact hn₂.1 (heq.1 ▸ Finset.mem_insert_self a _)
      · have h1 := congrArg (fun X => X.erase a) heq.1
        simp only [Finset.erase_insert hn₁.1, Finset.erase_insert hn₂.1] at h1
        exact Prod.ext (Prod.ext h1 heq.2) rfl
      · exfalso; exact hn₂.1 (heq.1 ▸ Finset.mem_insert_self a _)
      · exfalso; exact hn₂.2 (heq.2 ▸ Finset.mem_insert_self a _)
      · exfalso; exact hn₁.1 (heq.1.symm ▸ Finset.mem_insert_self a _)
      · have h2 := congrArg (fun X => X.erase a) heq.2
        simp only [Finset.erase_insert hn₁.2, Finset.erase_insert hn₂.2] at h2
        exact Prod.ext (Prod.ext heq.1 h2) rfl
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, ih]

/-- Exact cardinality of `orderedPairs T`: `3^|T| - 1`. -/
theorem card_orderedPairs (T : Finset V) : (orderedPairs T).card = 3 ^ T.card - 1 := by
  let S := (T.powerset ×ˢ T.powerset).filter fun p => Disjoint p.1 p.2
  have heq : orderedPairs T = S.erase (∅, ∅) := by
    ext ⟨A, B⟩
    simp only [orderedPairs, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_product,
      Finset.mem_powerset, Finset.nonempty_iff_ne_empty, ne_eq, Finset.union_eq_empty,
      Prod.mk.injEq]
    tauto
  rw [heq, Finset.card_erase_of_mem (by simp [S]), card_all_disjoint_pairs]

/-- Exact cardinality of unordered disjoint pairs: `2 * |unorderedPairs T| = 3^|T| - 1`. -/
theorem two_mul_card_unorderedPairs (T : Finset V) :
    2 * (unorderedPairs T).card = 3 ^ T.card - 1 := by
  have hfib : ∀ p ∈ unorderedPairs T,
      ((orderedPairs T).filter fun q => mkPair q.1 q.2 = p).card = 2 := by
    intro p hp
    obtain ⟨A, B, hA, hB, hd, hne, rfl⟩ := mem_unorderedPairs.mp hp
    have hAB : A ≠ B := ne_of_disjoint_union_nonempty hd hne
    have hset : ((orderedPairs T).filter fun q => mkPair q.1 q.2 = mkPair A B) =
        {(A, B), (B, A)} := by
      ext ⟨C, D⟩
      simp only [Finset.mem_filter, mem_orderedPairs, mkPair_eq_mkPair_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h => h.2, fun h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hA, hB, hd, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hB, hA, hd.symm, by rwa [Finset.union_comm]⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
    rw [hset, Finset.card_pair (fun h => hAB (congrArg Prod.fst h))]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun q : Finset V × Finset V => mkPair q.1 q.2)
    (s := orderedPairs T) (t := unorderedPairs T)
    (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  rw [card_orderedPairs, Finset.sum_congr rfl hfib, Finset.sum_const] at hsum
  simp only [Nat.nsmul_eq_mul] at hsum
  omega

/-- Exact closed form `|unorderedPairs T| = (3^|T| - 1) / 2`. -/
theorem card_unorderedPairs (T : Finset V) :
    (unorderedPairs T).card = (3 ^ T.card - 1) / 2 := by
  have h := two_mul_card_unorderedPairs T; omega

variable [Fintype V]

/-- Active `(PDST)` variable index set. -/
def activeVars (I : ReducedDSTInstance V) : Finset ((V × V) × Finset (Finset V)) :=
  (I.G.edges ×ˢ unorderedPairs I.T).filter fun ep =>
    (ep.1.1 ∉ I.T ∧ ep.1.1 ∈ reachVerts I.toDSTInstance (pairUnion ep.2)) ∨
    (ep.1.1 ∈ I.T ∧ ep.1.2 ∈ reachVerts I.toDSTInstance (pairUnion ep.2))

/-- Exact variable count upper bound: `|activeVars I| ≤ ((3^k - 1) / 2) * |E|`. -/
theorem card_activeVars_le (I : ReducedDSTInstance V) :
    (activeVars I).card ≤ ((3 ^ I.T.card - 1) / 2) * I.G.edges.card := by
  calc (activeVars I).card
      ≤ (I.G.edges ×ˢ unorderedPairs I.T).card := Finset.card_filter_le _ _
    _ = I.G.edges.card * (unorderedPairs I.T).card := Finset.card_product _ _
    _ = ((3 ^ I.T.card - 1) / 2) * I.G.edges.card := by rw [card_unorderedPairs, mul_comm]

/-- Single-exponential variable bound `|activeVars I| ≤ 3^k * |E|`. -/
theorem card_activeVars_le_three_pow (I : ReducedDSTInstance V) :
    (activeVars I).card ≤ 3 ^ I.T.card * I.G.edges.card :=
  (card_activeVars_le I).trans
    (Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)))

/-- Equality-constraint index set `(v, T')` of `(PDST)`. -/
def pdstEqConstraints (I : ReducedDSTInstance V) : Finset (V × Finset V) :=
  Finset.univ ×ˢ (I.T.powerset.filter Finset.Nonempty)

/-- Exact equality-constraint count: `(2^k - 1) * |V|`. -/
theorem card_pdstEqConstraints (I : ReducedDSTInstance V) :
    (pdstEqConstraints I).card = (2 ^ I.T.card - 1) * Fintype.card V := by
  have hne : (I.T.powerset.filter Finset.Nonempty).card = 2 ^ I.T.card - 1 := by
    have heq : I.T.powerset.filter Finset.Nonempty = I.T.powerset.erase ∅ := by
      ext S; simp [Finset.nonempty_iff_ne_empty, and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.empty_mem_powerset I.T), Finset.card_powerset]
  rw [pdstEqConstraints, Finset.card_product, Finset.card_univ, hne, mul_comm]

/-- Total `(PDST)` constraint count bound (equalities plus nonnegativities). -/
theorem pdst_total_constraints_le (I : ReducedDSTInstance V) :
    (pdstEqConstraints I).card + (activeVars I).card ≤
      (2 ^ I.T.card - 1) * Fintype.card V + ((3 ^ I.T.card - 1) / 2) * I.G.edges.card := by
  rw [card_pdstEqConstraints]; exact Nat.add_le_add_left (card_activeVars_le I) _

/-- Primal assignment type `x_e^{{T₁, T₂}} ∈ ℚ`. -/
abbrev PrimalSol (V : Type) [DecidableEq V] : Type := (V × V) → Finset (Finset V) → ℚ

/-- Dual assignment type `z_v^{T'} ∈ ℚ`. -/
abbrev DualSol (V : Type) [DecidableEq V] : Type := Finset V → V → ℚ

/-- Primal objective `∑_{(e,p) ∈ activeVars I} x(e, p) * w(e)`. -/
def primalObj (I : ReducedDSTInstance V) (x : PrimalSol V) : ℚ :=
  ∑ ep ∈ activeVars I, x ep.1 ep.2 * I.w ep.1

/-- Dual objective `z_r^T + ∑_{t ∈ T} z_t^{{t}}`. -/
def dualObj (I : ReducedDSTInstance V) (z : DualSol V) : ℚ :=
  z I.T I.r + ∑ t ∈ I.T, z {t} t

/-- Incoming active flow for terminal set `T'` at vertex `v` (LHS of Constraints (1), (4), (5)). -/
def pdstInFlow (I : ReducedDSTInstance V) (x : PrimalSol V) (T' : Finset V) (v : V) : ℚ :=
  ∑ ep ∈ activeVars I, if ep.1.2 = v ∧ pairUnion ep.2 = T' then x ep.1 ep.2 else 0

/-- Outgoing active flow for terminal set `T'` at Steiner vertex `v` (RHS of Constraint (1)). -/
def pdstOutFlow (I : ReducedDSTInstance V) (x : PrimalSol V) (T' : Finset V) (v : V) : ℚ :=
  ∑ ep ∈ activeVars I, if ep.1.1 = v ∧ T' ∈ ep.2 then x ep.1 ep.2 else 0

/-- Terminal outgoing active flow for terminal set `T'` from `t ∈ T` (Constraints (2), (3)). -/
def pdstTermFlow (I : ReducedDSTInstance V) (x : PrimalSol V) (T' : Finset V) (t : V) : ℚ :=
  ∑ ep ∈ activeVars I, if ep.1.1 = t ∧ pairUnion ep.2 = T' then x ep.1 ep.2 else 0

/-- Feasibility of a rational assignment `x` for `(PDST)` (Constraints (1)–(6)). -/
def IsPDSTFeasible (I : ReducedDSTInstance V) (x : PrimalSol V) : Prop :=
  (∀ T' ⊆ I.T, T'.Nonempty → ∀ v ∈ reachVerts I.toDSTInstance T', v ∉ I.T → v ≠ I.r →
    pdstInFlow I x T' v = pdstOutFlow I x T' v) ∧
  (∀ t ∈ I.T, ∀ e ∈ I.G.outEdges t, x e (mkPair {t} ∅) = 1) ∧
  (∀ t ∈ I.T, ∀ T' ⊆ I.T, T'.Nonempty → T' ≠ {t} → pdstTermFlow I x T' t = 0) ∧
  (pdstInFlow I x I.T I.r = 1) ∧
  (∀ T' ⊆ I.T, T'.Nonempty → T' ≠ I.T → pdstInFlow I x T' I.r = 0) ∧
  (∀ ep ∈ activeVars I, 0 ≤ x ep.1 ep.2)

/-- Integral (`ℕ`-valued) feasible solution to `(PDST)`. -/
def IsIntegralPDST (I : ReducedDSTInstance V) (x : PrimalSol V) : Prop :=
  IsPDSTFeasible I x ∧ ∀ ep ∈ activeVars I, ∃ n : ℕ, x ep.1 ep.2 = (n : ℚ)

/-- Binary (`0/1`-valued) feasible solution to `(PDST)`. -/
def IsBinaryPDST (I : ReducedDSTInstance V) (x : PrimalSol V) : Prop :=
  IsPDSTFeasible I x ∧ ∀ ep ∈ activeVars I, x ep.1 ep.2 = 0 ∨ x ep.1 ep.2 = 1

/-- Every binary `(PDST)` solution is integral. -/
theorem IsBinaryPDST.toIntegral {I : ReducedDSTInstance V} {x : PrimalSol V}
    (hx : IsBinaryPDST I x) : IsIntegralPDST I x :=
  ⟨hx.1, fun ep hep => by
    rcases hx.2 ep hep with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩⟩

/-- Feasibility of a rational assignment `z` for `(PDST*)` (Constraints (7)–(9)). -/
def IsPDSTDualFeasible (I : ReducedDSTInstance V) (z : DualSol V) : Prop :=
  (∀ T₁ ⊆ I.T, ∀ T₂ ⊆ I.T, Disjoint T₁ T₂ → (T₁ ∪ T₂).Nonempty →
    ∀ e ∈ I.G.edges, e.1 ∉ I.T → e.1 ∈ reachVerts I.toDSTInstance (T₁ ∪ T₂) →
      z (T₁ ∪ T₂) e.2 ≤ z T₁ e.1 + z T₂ e.1 + I.w e) ∧
  (∀ T' ⊆ I.T, T'.Nonempty → ∀ t ∈ I.T, ∀ v : V,
    (t, v) ∈ I.G.edges → v ∈ reachVerts I.toDSTInstance T' →
      z T' t + z T' v ≤ I.w (t, v)) ∧
  (∀ u : V, u ∉ I.T → z ∅ u = 0)

/-- Dual Lagrangian coefficient of variable `(e, p)` under dual assignment `z`. -/
def dualCoeff (I : ReducedDSTInstance V) (z : DualSol V) (e : V × V)
    (p : Finset (Finset V)) : ℚ :=
  if e.1 ∈ I.T then z (pairUnion p) e.1 + z (pairUnion p) e.2
  else z (pairUnion p) e.2 - ∑ S ∈ p, z S e.1

/-- For any dual-feasible `z` and active variable `(e, p)`, `dualCoeff I z e p ≤ w(e)`. -/
theorem dualCoeff_le_weight {I : ReducedDSTInstance V} {z : DualSol V}
    (hz : IsPDSTDualFeasible I z) {ep : (V × V) × Finset (Finset V)} (hep : ep ∈ activeVars I) :
    dualCoeff I z ep.1 ep.2 ≤ I.w ep.1 := by
  rcases ep with ⟨⟨u, v⟩, p⟩
  simp only [activeVars, Finset.mem_filter, Finset.mem_product] at hep
  rcases hep with ⟨⟨he, hp⟩, hreach⟩
  obtain ⟨T₁, T₂, hT₁, hT₂, hd, hne, rfl⟩ := mem_unorderedPairs.mp hp
  have h12ne : T₁ ≠ T₂ := ne_of_disjoint_union_nonempty hd hne
  dsimp only [dualCoeff]; rw [pairUnion_mkPair]
  by_cases hu : u ∈ I.T
  · simp only [hu, ↓reduceIte]
    rcases hreach with ⟨hu', _⟩ | ⟨_, hv⟩
    · exact absurd hu hu'
    · rw [pairUnion_mkPair] at hv
      exact hz.2.1 (T₁ ∪ T₂) (Finset.union_subset hT₁ hT₂) hne u hu v he hv
  · simp only [hu, ↓reduceIte]
    rcases hreach with ⟨_, huR⟩ | ⟨hu', _⟩
    · rw [pairUnion_mkPair] at huR
      have h7 := hz.1 T₁ hT₁ T₂ hT₂ hd hne (u, v) he hu huR
      rw [mkPair, Finset.sum_pair h12ne]; linarith
    · exact absurd hu' hu

/-- Every active variable `(e, p)` has `e.2 ∈ reachVerts I (pairUnion p)`. -/
theorem activeVars_snd_mem_reachVerts {I : ReducedDSTInstance V}
    {ep : (V × V) × Finset (Finset V)} (hep : ep ∈ activeVars I) :
    ep.1.2 ∈ reachVerts I.toDSTInstance (pairUnion ep.2) := by
  simp only [activeVars, Finset.mem_filter, Finset.mem_product] at hep
  rcases hep with ⟨⟨he, _⟩, ⟨_, hu⟩ | ⟨_, hv⟩⟩
  · exact reachVerts_edge_snd I.toDSTInstance he hu
  · exact hv

/-- The unique outgoing edge of a terminal `t ∈ T` is active for `{{t}, ∅}`. -/
theorem term_singleton_mem_activeVars (I : ReducedDSTInstance V) {t v : V}
    (ht : t ∈ I.T) (he : (t, v) ∈ I.G.edges) : ((t, v), mkPair {t} ∅) ∈ activeVars I := by
  simp only [activeVars, Finset.mem_filter, Finset.mem_product, mem_unorderedPairs,
    pairUnion_mkPair, Finset.union_empty]
  refine ⟨⟨he, {t}, ∅, Finset.singleton_subset_iff.mpr ht, Finset.empty_subset _,
    Finset.disjoint_empty_right _, Finset.singleton_nonempty t, rfl⟩,
    Or.inr ⟨ht, (mem_reachVerts I.toDSTInstance).mpr fun s hs => ?_⟩⟩
  rw [Finset.mem_singleton.mp hs]; exact Reachable.edge he

/-- At a terminal `t ∈ T`, `pdstTermFlow I x {t} t = 1` for any feasible `x`. -/
theorem pdstTermFlow_singleton_eq_one {I : ReducedDSTInstance V} {x : PrimalSol V}
    (hx : IsPDSTFeasible I x) {t : V} (ht : t ∈ I.T) : pdstTermFlow I x {t} t = 1 := by
  obtain ⟨v, hv, hvuniq⟩ := I.exists_unique_term_out ht
  have hact := term_singleton_mem_activeVars I ht hv
  unfold pdstTermFlow
  rw [Finset.sum_eq_single ((t, v), mkPair {t} ∅)]
  · simp [hx.2.1 t ht (t, v) (mem_outEdgesOf.mpr ⟨hv, rfl⟩)]
  · intro ⟨⟨a, b⟩, p⟩ hep hne
    by_cases hcond : a = t ∧ pairUnion p = {t}
    · exfalso
      rcases hcond with ⟨rfl, hunion⟩
      have heG : (a, b) ∈ I.G.edges := (Finset.mem_product.mp (Finset.mem_filter.mp hep).1).1
      have hbv : b = v := hvuniq b heG; subst hbv
      have hp := (Finset.mem_product.mp (Finset.mem_filter.mp hep).1).2
      obtain ⟨A, B, _, _, hd, _, rfl⟩ := mem_unorderedPairs.mp hp
      rw [pairUnion_mkPair] at hunion
      have hpeq : mkPair A B = mkPair {a} ∅ := by
        rcases Finset.subset_singleton_iff.mp (Finset.subset_union_left.trans (le_of_eq hunion))
          with rfl | rfl
        · rw [Finset.empty_union] at hunion; subst hunion; exact mkPair_comm ∅ {a}
        · rcases Finset.subset_singleton_iff.mp
            (Finset.subset_union_right.trans (le_of_eq hunion)) with rfl | rfl
          · rfl
          · exact absurd (Finset.mem_singleton_self a)
              (Finset.disjoint_left.mp hd (Finset.mem_singleton_self a))
      exact hne (Prod.ext rfl hpeq)
    · simp [hcond]
  · intro hnot; exact absurd hact hnot

/-- Exact Lagrangian identity: for any primal-feasible `x` and dual `z` satisfying Constraint (9),
`dualObj I z = ∑_{(e, p) ∈ activeVars I} dualCoeff I z e p * x e p`. -/
theorem pdst_lagrangian_identity {I : ReducedDSTInstance V} {x : PrimalSol V}
    (hx : IsPDSTFeasible I x) {z : DualSol V} (hz9 : ∀ u : V, u ∉ I.T → z ∅ u = 0) :
    dualObj I z = ∑ ep ∈ activeVars I, dualCoeff I z ep.1 ep.2 * x ep.1 ep.2 := by
  let NE := I.T.powerset.filter Finset.Nonempty
  have hNE_mem : ∀ ep ∈ activeVars I, pairUnion ep.2 ∈ NE := fun ep hep => by
    have hp := (Finset.mem_product.mp (Finset.mem_filter.mp hep).1).2
    obtain ⟨A, B, hA, hB, _, hne, hp_eq⟩ := mem_unorderedPairs.mp hp
    rw [hp_eq, pairUnion_mkPair]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hA hB), hne⟩
  have hroot : ∑ T' ∈ NE, z T' I.r * pdstInFlow I x T' I.r = z I.T I.r := by
    rw [Finset.sum_eq_single I.T]
    · rw [hx.2.2.2.1, mul_one]
    · intro T' hT' hne
      simp only [NE, Finset.mem_filter, Finset.mem_powerset] at hT'
      rw [hx.2.2.2.2.1 T' hT'.1 hT'.2 hne, mul_zero]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I.T, I.T_nonempty⟩) h
  have hterm : ∑ T' ∈ NE, ∑ t ∈ I.T, z T' t * pdstTermFlow I x T' t = ∑ t ∈ I.T, z {t} t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_eq_single {t}]
    · rw [pdstTermFlow_singleton_eq_one hx ht, mul_one]
    · intro T' hT' hne
      simp only [NE, Finset.mem_filter, Finset.mem_powerset] at hT'
      rw [hx.2.2.1 t ht T' hT'.1 hT'.2 hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ht),
          Finset.singleton_nonempty t⟩) h
  have hbal : ∑ T' ∈ NE,
      ∑ v ∈ (reachVerts I.toDSTInstance T').filter (fun v => v ∉ I.T ∧ v ≠ I.r),
        z T' v * (pdstInFlow I x T' v - pdstOutFlow I x T' v) = 0 := by
    refine Finset.sum_eq_zero fun T' hT' => Finset.sum_eq_zero fun v hv => ?_
    simp only [NE, Finset.mem_filter, Finset.mem_powerset] at hT' hv
    rw [hx.1 T' hT'.1 hT'.2 v hv.1 hv.2.1 hv.2.2, sub_self, mul_zero]
  have hA : ∑ T' ∈ NE, (z T' I.r * pdstInFlow I x T' I.r +
      ∑ v ∈ (reachVerts I.toDSTInstance T').filter (fun v => v ∉ I.T ∧ v ≠ I.r),
        z T' v * pdstInFlow I x T' v) =
      ∑ ep ∈ activeVars I, z (pairUnion ep.2) ep.1.2 * x ep.1 ep.2 := by
    trans ∑ T' ∈ NE, ∑ ep ∈ activeVars I,
        if pairUnion ep.2 = T' then z T' ep.1.2 * x ep.1 ep.2 else 0
    · refine Finset.sum_congr rfl fun T' _ => ?_
      simp only [pdstInFlow, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ep hep => ?_
      have he : ep.1 ∈ I.G.edges := (Finset.mem_product.mp (Finset.mem_filter.mp hep).1).1
      by_cases hU : pairUnion ep.2 = T'
      · have hvR : ep.1.2 ∈ reachVerts I.toDSTInstance T' := hU ▸ activeVars_snd_mem_reachVerts hep
        by_cases hvr : ep.1.2 = I.r
        · have h0 : ∑ v ∈ (reachVerts I.toDSTInstance T').filter (fun v => v ∉ I.T ∧ v ≠ I.r),
              z T' v * (if ep.1.2 = v ∧ pairUnion ep.2 = T' then x ep.1 ep.2 else 0) = 0 :=
            Finset.sum_eq_zero fun v hv => by
              simp [show ep.1.2 ≠ v from hvr ▸ (Finset.mem_filter.mp hv).2.2.symm]
          rw [h0, add_zero]; simp [hU, hvr]
        · have hmem : ep.1.2 ∈ (reachVerts I.toDSTInstance T').filter
              (fun v => v ∉ I.T ∧ v ≠ I.r) :=
            Finset.mem_filter.mpr ⟨hvR, I.not_mem_T_of_edge_snd he, hvr⟩
          have hsum : ∑ v ∈ (reachVerts I.toDSTInstance T').filter (fun v => v ∉ I.T ∧ v ≠ I.r),
              z T' v * (if ep.1.2 = v ∧ pairUnion ep.2 = T' then x ep.1 ep.2 else 0) =
              z T' ep.1.2 * x ep.1 ep.2 := by
            rw [Finset.sum_eq_single ep.1.2]
            · simp [hU]
            · intro v _ hne; simp [hne.symm]
            · intro hnot; exact absurd hmem hnot
          rw [hsum]; simp [hU, hvr]
      · simp [hU]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ep hep => ?_
      rw [Finset.sum_eq_single (pairUnion ep.2)]
      · simp
      · intro T' _ hne; simp [hne.symm]
      · intro hnot; exact absurd (hNE_mem ep hep) hnot
  have hB : ∑ T' ∈ NE, ∑ t ∈ I.T, z T' t * pdstTermFlow I x T' t =
      ∑ ep ∈ activeVars I, (if ep.1.1 ∈ I.T then z (pairUnion ep.2) ep.1.1 else 0) * x ep.1 ep.2 := by
    trans ∑ T' ∈ NE, ∑ ep ∈ activeVars I,
        if ep.1.1 ∈ I.T ∧ pairUnion ep.2 = T' then z T' ep.1.1 * x ep.1 ep.2 else 0
    · refine Finset.sum_congr rfl fun T' _ => ?_
      simp only [pdstTermFlow, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ep _ => ?_
      by_cases hU : pairUnion ep.2 = T'
      · by_cases ht : ep.1.1 ∈ I.T
        · rw [Finset.sum_eq_single ep.1.1]
          · simp [hU, ht]
          · intro t _ hne; simp [hne.symm]
          · intro hnot; exact absurd ht hnot
        · have h0 : ∑ t ∈ I.T, z T' t *
              (if ep.1.1 = t ∧ pairUnion ep.2 = T' then x ep.1 ep.2 else 0) = 0 :=
            Finset.sum_eq_zero fun t htm => by simp [show ep.1.1 ≠ t from fun h => ht (h ▸ htm)]
          rw [h0]; simp [ht]
      · simp [hU]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ep hep => ?_
      by_cases ht : ep.1.1 ∈ I.T
      · rw [Finset.sum_eq_single (pairUnion ep.2)]
        · simp [ht]
        · intro T' _ hne; simp [hne.symm]
        · intro hnot; exact absurd (hNE_mem ep hep) hnot
      · simp [ht]
  have hC : ∑ T' ∈ NE,
      ∑ v ∈ (reachVerts I.toDSTInstance T').filter (fun v => v ∉ I.T ∧ v ≠ I.r),
        z T' v * pdstOutFlow I x T' v =
      ∑ ep ∈ activeVars I, (if ep.1.1 ∉ I.T then ∑ S ∈ ep.2, z S ep.1.1 else 0) * x ep.1 ep.2 := by
    trans ∑ T' ∈ NE, ∑ ep ∈ activeVars I,
        if ep.1.1 ∉ I.T ∧ T' ∈ ep.2 then z T' ep.1.1 * x ep.1 ep.2 else 0
    · refine Finset.sum_congr rfl fun T' _ => ?_
      simp only [pdstOutFlow, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ep hep => ?_
      by_cases hcond : ep.1.1 ∉ I.T ∧ T' ∈ ep.2
      · have hact' := hep
        simp only [activeVars, Finset.mem_filter, Finset.mem_product] at hact'
        have huR : ep.1.1 ∈ reachVerts I.toDSTInstance T' := by
          rcases hact'.2 with ⟨_, hR⟩ | ⟨hT, _⟩
          · exact reachVerts_anti I.toDSTInstance
              (fun y hy => Finset.mem_biUnion.mpr ⟨T', hcond.2, hy⟩) hR
          · exact absurd hT hcond.1
        have hmem : ep.1.1 ∈ (reachVerts I.toDSTInstance T').filter
            (fun v => v ∉ I.T ∧ v ≠ I.r) :=
          Finset.mem_filter.mpr ⟨huR, hcond.1, I.ne_root_of_edge_fst hact'.1.1⟩
        rw [Finset.sum_eq_single ep.1.1]
        · simp [hcond]
        · intro v _ hne; simp [hne.symm]
        · intro hnot; exact absurd hmem hnot
      · have h0 : ∑ v ∈ (reachVerts I.toDSTInstance T').filter (fun v => v ∉ I.T ∧ v ≠ I.r),
            z T' v * (if ep.1.1 = v ∧ T' ∈ ep.2 then x ep.1 ep.2 else 0) = 0 :=
          Finset.sum_eq_zero fun v hv => by
            by_cases hveq : ep.1.1 = v
            · have hvT : ep.1.1 ∉ I.T := hveq ▸ (Finset.mem_filter.mp hv).2.1
              simp [show T' ∉ ep.2 from fun hm => hcond ⟨hvT, hm⟩]
            · simp [hveq]
        rw [h0]; simp [hcond]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ep hep => ?_
      by_cases hu : ep.1.1 ∈ I.T
      · simp [hu]
      · simp only [hu, not_false_eq_true, true_and, ↓reduceIte]
        have hp := (Finset.mem_product.mp (Finset.mem_filter.mp hep).1).2
        obtain ⟨A, B, hA, hB, hd, hne, hp_eq⟩ := mem_unorderedPairs.mp hp
        rw [hp_eq]
        have hAB : A ≠ B := ne_of_disjoint_union_nonempty hd hne
        have hpair : ∀ S ∈ ({A, B} : Finset (Finset V)),
            (if S ∈ NE then z S ep.1.1 else 0) = z S ep.1.1 := fun S hS => by
          by_cases hSne : S.Nonempty
          · have hST : S ⊆ I.T := by
              rcases Finset.mem_insert.mp hS with rfl | hB'
              · exact hA
              · rw [Finset.mem_singleton.mp hB']; exact hB
            have hSm : S ∈ NE := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hST, hSne⟩
            simp [hSm]
          · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
            subst hS0; simp [hz9 ep.1.1 hu]
        trans (∑ T' ∈ NE, if T' ∈ mkPair A B then z T' ep.1.1 else 0) * x ep.1 (mkPair A B)
        · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T' _ => by split_ifs <;> ring
        · congr 1
          rw [← Finset.sum_filter]
          have hsub : NE.filter (fun T' => T' ∈ mkPair A B) =
              (mkPair A B).filter (fun S => S ∈ NE) := by ext S; simp [and_comm]
          rw [hsub, Finset.sum_filter, mkPair, Finset.sum_pair hAB, Finset.sum_pair hAB,
            hpair A (Finset.mem_insert_self A {B}),
            hpair B (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))]
  have hcombine : dualObj I z =
      (∑ ep ∈ activeVars I, z (pairUnion ep.2) ep.1.2 * x ep.1 ep.2) +
      (∑ ep ∈ activeVars I, (if ep.1.1 ∈ I.T then z (pairUnion ep.2) ep.1.1 else 0) * x ep.1 ep.2) -
      (∑ ep ∈ activeVars I, (if ep.1.1 ∉ I.T then ∑ S ∈ ep.2, z S ep.1.1 else 0) * x ep.1 ep.2) := by
    rw [← hA, ← hB, ← hC]; unfold dualObj; rw [← hroot, ← hterm]
    have h0 : ∑ T' ∈ NE,
        ∑ v ∈ (reachVerts I.toDSTInstance T').filter (fun v => v ∉ I.T ∧ v ≠ I.r),
          z T' v * pdstInFlow I x T' v -
      ∑ T' ∈ NE,
        ∑ v ∈ (reachVerts I.toDSTInstance T').filter (fun v => v ∉ I.T ∧ v ≠ I.r),
          z T' v * pdstOutFlow I x T' v = 0 := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ T' ∈ NE,
          ∑ v ∈ (reachVerts I.toDSTInstance T').filter (fun v => v ∉ I.T ∧ v ≠ I.r),
            z T' v * (pdstInFlow I x T' v - pdstOutFlow I x T' v)
      · refine Finset.sum_congr rfl fun T' _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      · exact hbal
    rw [Finset.sum_add_distrib]; linarith
  rw [hcombine, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ep _ => ?_
  dsimp only [dualCoeff]
  by_cases hu : ep.1.1 ∈ I.T <;> simp [hu] <;> ring

/-- Weak LP duality over `ℚ`: for any feasible primal `x` and dual `z`,
`dualObj I z ≤ primalObj I x`. -/
theorem pdst_weak_duality {I : ReducedDSTInstance V} {x : PrimalSol V} {z : DualSol V}
    (hx : IsPDSTFeasible I x) (hz : IsPDSTDualFeasible I z) :
    dualObj I z ≤ primalObj I x := by
  rw [pdst_lagrangian_identity hx hz.2.2]
  unfold primalObj
  refine Finset.sum_le_sum fun ep hep => ?_
  rw [mul_comm (x ep.1 ep.2) (I.w ep.1)]
  exact mul_le_mul_of_nonneg_right (dualCoeff_le_weight hz hep) (hx.2.2.2.2.2 ep hep)

/-- Complementary slackness over `ℚ`: if every nonzero active variable of primal-feasible `x`
is tight for dual-feasible `z`, then `dualObj I z = primalObj I x` and `x` is globally optimal
for `(PDST)`. -/
theorem pdst_complementary_slackness {I : ReducedDSTInstance V} {x : PrimalSol V} {z : DualSol V}
    (hx : IsPDSTFeasible I x) (hz : IsPDSTDualFeasible I z)
    (hcs : ∀ ep ∈ activeVars I, x ep.1 ep.2 ≠ 0 → dualCoeff I z ep.1 ep.2 = I.w ep.1) :
    dualObj I z = primalObj I x ∧ ∀ x' : PrimalSol V, IsPDSTFeasible I x' →
      primalObj I x ≤ primalObj I x' := by
  have heq : dualObj I z = primalObj I x := by
    rw [pdst_lagrangian_identity hx hz.2.2]
    unfold primalObj
    refine Finset.sum_congr rfl fun ep hep => ?_
    by_cases h0 : x ep.1 ep.2 = 0
    · simp [h0]
    · rw [hcs ep hep h0, mul_comm]
  exact ⟨heq, fun x' hx' => heq ▸ pdst_weak_duality hx' hz⟩

end PDSTFormulation

/-! ## Section 3: Correctness of `(PDST)` (Lemmas 3–4, Theorem 5, `[FR21-E6..E7]`) -/

section PDSTCorrectness

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Unordered terminal-subset pair assigned to edge `e` of a minimal arborescence `A'` in
Lemma 3 (`[FR21-E7]`): `{t, ∅}` on terminal edges, `{T(w₁), T(w₂)}` when `deg⁻_{A'}(u) = 2`,
and `{T(u), ∅}` when `deg⁻_{A'}(u) = 1`. -/
def arbEdgePair (I : ReducedDSTInstance V) (A' : Finset (V × V)) (e : V × V) :
    Finset (Finset V) :=
  if e.1 ∈ I.T then mkPair {e.1} ∅
  else if (inEdgesOf A' e.1).card = 2 then
    (inEdgesOf A' e.1).image fun e' => subtreeTerms I.toDSTInstance A' e'.1
  else mkPair (subtreeTerms I.toDSTInstance A' e.1) ∅

/-- Binary primal solution induced by a minimal arborescence `A'` in Lemma 3. -/
def arbPrimalSol (I : ReducedDSTInstance V) (A' : Finset (V × V)) : PrimalSol V :=
  fun e p => if e ∈ A' ∧ p = arbEdgePair I A' e then 1 else 0

/-- Helper: in a minimal arborescence `A'` of a reduced instance, every edge `e = (u, v) ∈ A'`
with `u ∉ T` has `1 ≤ deg⁻_{A'}(u) ≤ 2`, and `arbEdgePair I A' e` is an unordered disjoint pair
whose union equals `subtreeTerms I A' u` (`[FR21-E7]`). -/
theorem arbEdgePair_props {I : ReducedDSTInstance V} {A' : Finset (V × V)}
    (hmin : IsMinimalArborescence I.toDSTInstance A') {e : V × V} (he : e ∈ A') :
    arbEdgePair I A' e ∈ unorderedPairs I.T ∧
    pairUnion (arbEdgePair I A' e) = subtreeTerms I.toDSTInstance A' e.1 ∧
    (e, arbEdgePair I A' e) ∈ activeVars I := by
  have heG : e ∈ I.G.edges := hmin.1.1 he
  obtain ⟨⟨t₀, ht₀, hreach₀⟩, _⟩ := minimalArb_edge_terminal_and_root hmin he
  have hsub_ne : (subtreeTerms I.toDSTInstance A' e.1).Nonempty :=
    ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, hreach₀⟩⟩
  have hsub_T : subtreeTerms I.toDSTInstance A' e.1 ⊆ I.T := Finset.filter_subset _ _
  have hreach_sub : e.1 ∈ reachVerts I.toDSTInstance (subtreeTerms I.toDSTInstance A' e.1) := by
    rw [mem_reachVerts]
    intro t ht
    exact (Finset.mem_filter.mp ht).2.mono hmin.1.1
  by_cases huT : e.1 ∈ I.T
  · have hsub_eq : subtreeTerms I.toDSTInstance A' e.1 = {e.1} := by
      ext s; simp only [subtreeTerms, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hr⟩ => I.eq_of_reachable_term huT (hr.mono hmin.1.1),
        by rintro rfl; exact ⟨huT, Reachable.refl _⟩⟩
    have hp_eq : arbEdgePair I A' e = mkPair {e.1} ∅ := by simp [arbEdgePair, huT]
    rw [hp_eq, pairUnion_mkPair, Finset.union_empty, hsub_eq]
    have hact := term_singleton_mem_activeVars I huT heG
    exact ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hact).1).2, rfl, hact⟩
  · have hur : e.1 ≠ I.r := I.ne_root_of_edge_fst heG
    have hdeg3 : I.G.inDeg e.1 + I.G.outDeg e.1 ≤ 3 := I.steiner_deg e.1 huT hur
    have hout1 : 1 ≤ I.G.outDeg e.1 := Finset.card_pos.mpr ⟨e, mem_outEdgesOf.mpr ⟨heG, rfl⟩⟩
    have hin_le : (inEdgesOf A' e.1).card ≤ 2 := by
      have hsub_in : inEdgesOf A' e.1 ⊆ I.G.inEdges e.1 :=
        Finset.filter_subset_filter _ hmin.1.1
      have hle := Finset.card_le_card hsub_in
      unfold DiGraph.inDeg at hdeg3; omega
    have hpair_mem : arbEdgePair I A' e ∈ unorderedPairs I.T ∧
        pairUnion (arbEdgePair I A' e) = subtreeTerms I.toDSTInstance A' e.1 := by
      by_cases h2 : (inEdgesOf A' e.1).card = 2
      · obtain ⟨e₁, e₂, hne, hset⟩ := Finset.card_eq_two.mp h2
        have he₁ : e₁ ∈ inEdgesOf A' e.1 := by rw [hset]; simp
        have he₂ : e₂ ∈ inEdgesOf A' e.1 := by rw [hset]; simp
        rw [mem_inEdgesOf] at he₁ he₂
        have hwne : e₁.1 ≠ e₂.1 := fun h => hne (Prod.ext h (he₁.2.trans he₂.2.symm))
        have hd : Disjoint (subtreeTerms I.toDSTInstance A' e₁.1)
            (subtreeTerms I.toDSTInstance A' e₂.1) := by
          rcases e₁ with ⟨w₁, u₁⟩; rcases e₂ with ⟨w₂, u₂⟩
          rcases he₁ with ⟨he₁A, hu₁⟩; rcases he₂ with ⟨he₂A, hu₂⟩
          dsimp only at hu₁ hu₂ hwne; subst u₁; subst u₂
          exact minimalArb_inEdge_subtree_disjoint hmin he₁A he₂A hwne
        have hp_eq : arbEdgePair I A' e =
            mkPair (subtreeTerms I.toDSTInstance A' e₁.1)
              (subtreeTerms I.toDSTInstance A' e₂.1) := by
          unfold arbEdgePair; simp only [huT, ↓reduceIte, h2]; rw [hset]; simp [mkPair]
        have hunion : subtreeTerms I.toDSTInstance A' e₁.1 ∪
            subtreeTerms I.toDSTInstance A' e₂.1 = subtreeTerms I.toDSTInstance A' e.1 := by
          rw [minimalArb_subtreeTerms_eq_biUnion huT, hset]; simp
        rw [hp_eq, pairUnion_mkPair, hunion]
        exact ⟨mem_unorderedPairs.mpr ⟨_, _, Finset.filter_subset _ _, Finset.filter_subset _ _,
          hd, hunion ▸ hsub_ne, rfl⟩, rfl⟩
      · have hp_eq : arbEdgePair I A' e = mkPair (subtreeTerms I.toDSTInstance A' e.1) ∅ := by
          simp [arbEdgePair, huT, h2]
        rw [hp_eq, pairUnion_mkPair, Finset.union_empty]
        exact ⟨mem_unorderedPairs.mpr ⟨_, ∅, hsub_T, Finset.empty_subset _,
          Finset.disjoint_empty_right _, by simpa using hsub_ne, rfl⟩, rfl⟩
    refine ⟨hpair_mem.1, hpair_mem.2, ?_⟩
    simp only [activeVars, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨heG, hpair_mem.1⟩, Or.inl ⟨huT, hpair_mem.2 ▸ hreach_sub⟩⟩

/-- **Lemma 3 (Feldmann & Rai, IPEC 2021, §2, `[FR21-E7]`):** If a reduced Directed Steiner Tree
instance `I` admits a feasible solution of weight at most `W`, then `(PDST)` admits a binary
(`0/1`) feasible solution of weight at most `W`. -/
theorem lemma3_dst_to_pdst {I : ReducedDSTInstance V} {A : Finset (V × V)} {W : ℚ}
    (hA : IsDSTSubgraph I.toDSTInstance A) (hW : dstWeight I.toDSTInstance A ≤ W) :
    ∃ x : PrimalSol V, IsBinaryPDST I x ∧ primalObj I x ≤ W := by
  obtain ⟨A', hsub, hmin, hwle⟩ := exists_minimalArborescence I.toDSTInstance hA
  refine ⟨arbPrimalSol I A', ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · -- Constraint (1): Steiner flow conservation at `(T', v)`.
    intro T' _ hT'ne v _ hvT hvr
    have hin_eval : pdstInFlow I (arbPrimalSol I A') T' v =
        if ∃ e ∈ inEdgesOf A' v, subtreeTerms I.toDSTInstance A' e.1 = T' then 1 else 0 := by
      unfold pdstInFlow
      by_cases hex : ∃ e ∈ inEdgesOf A' v, subtreeTerms I.toDSTInstance A' e.1 = T'
      · simp only [hex, ↓reduceIte]
        obtain ⟨e₀, he₀, he₀T⟩ := hex
        have he₀A : e₀ ∈ A' := (mem_inEdgesOf.mp he₀).1
        have he₀v : e₀.2 = v := (mem_inEdgesOf.mp he₀).2
        have hpr₀ := arbEdgePair_props hmin he₀A
        rw [Finset.sum_eq_single (e₀, arbEdgePair I A' e₀)]
        · simp [arbPrimalSol, he₀A, he₀v, hpr₀.2.1, he₀T]
        · intro ⟨e, p⟩ _ hne
          by_cases h1 : e ∈ A' ∧ p = arbEdgePair I A' e ∧ e.2 = v ∧ pairUnion p = T'
          · exfalso
            rcases h1 with ⟨heA, rfl, hev, hun⟩
            have hpr := arbEdgePair_props hmin heA
            have heT : subtreeTerms I.toDSTInstance A' e.1 = T' := hpr.2.1 ▸ hun
            have heq : e = e₀ := by
              by_contra hene
              have hwne : e.1 ≠ e₀.1 := fun h => hene (Prod.ext h (hev.trans he₀v.symm))
              have hd : Disjoint (subtreeTerms I.toDSTInstance A' e.1)
                  (subtreeTerms I.toDSTInstance A' e₀.1) := by
                rcases e with ⟨w₁, u₁⟩; rcases e₀ with ⟨w₂, u₂⟩
                dsimp only at hev he₀v hwne; subst u₁; subst u₂
                exact minimalArb_inEdge_subtree_disjoint hmin heA he₀A hwne
              rw [heT, he₀T] at hd
              have h0 : T' = ∅ := disjoint_self.mp hd
              subst h0; simp at hT'ne
            exact hne (Prod.ext heq (by rw [heq]))
          · simp only [arbPrimalSol]
            by_cases hc1 : e.2 = v ∧ pairUnion p = T'
            · simp only [hc1, and_self, ↓reduceIte]
              have hc2 : ¬ (e ∈ A' ∧ p = arbEdgePair I A' e) := fun h => h1 ⟨h.1, h.2, hc1.1, hc1.2⟩
              simp [hc2]
            · simp [hc1]
        · intro hnot; exact absurd hpr₀.2.2 hnot
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨e, p⟩ _ => ?_
        by_cases hc1 : e.2 = v ∧ pairUnion p = T'
        · simp only [hc1, and_self, ↓reduceIte, arbPrimalSol]
          have hc2 : ¬ (e ∈ A' ∧ p = arbEdgePair I A' e) := fun ⟨heA, hp⟩ =>
            hex ⟨e, mem_inEdgesOf.mpr ⟨heA, hc1.1⟩,
              (arbEdgePair_props hmin heA).2.1 ▸ (hp ▸ hc1.2)⟩
          simp [hc2]
        · simp [hc1]
    have hout_eval : pdstOutFlow I (arbPrimalSol I A') T' v =
        if ∃ e ∈ inEdgesOf A' v, subtreeTerms I.toDSTInstance A' e.1 = T' then 1 else 0 := by
      unfold pdstOutFlow
      have hin_iff : (∃ e ∈ inEdgesOf A' v, subtreeTerms I.toDSTInstance A' e.1 = T') ↔
          ∃ e ∈ outEdgesOf A' v, T' ∈ arbEdgePair I A' e := by
        constructor
        · rintro ⟨e₁, he₁, he₁T⟩
          have he₁A : e₁ ∈ A' := (mem_inEdgesOf.mp he₁).1
          have he₁v : e₁.2 = v := (mem_inEdgesOf.mp he₁).2
          obtain ⟨q, hq⟩ := (minimalArb_edge_terminal_and_root hmin he₁A).2
          rw [he₁v] at hq
          cases hq with
          | nil => exact absurd rfl hvr
          | @cons _ w _ _ hout _ =>
            refine ⟨(v, w), mem_outEdgesOf.mpr ⟨hout, rfl⟩, ?_⟩
            have hin_le : (inEdgesOf A' v).card ≤ 2 := by
              have h3 := I.steiner_deg v hvT hvr
              have h1 : 1 ≤ I.G.outDeg v :=
                Finset.card_pos.mpr ⟨(v, w), mem_outEdgesOf.mpr ⟨hmin.1.1 hout, rfl⟩⟩
              have hle : (inEdgesOf A' v).card ≤ I.G.inDeg v :=
                Finset.card_le_card (Finset.filter_subset_filter _ hmin.1.1)
              omega
            have hin_pos : 1 ≤ (inEdgesOf A' v).card := Finset.card_pos.mpr ⟨e₁, he₁⟩
            by_cases h2 : (inEdgesOf A' v).card = 2
            · simp only [arbEdgePair, hvT, ↓reduceIte, h2, Finset.mem_image]
              exact ⟨e₁, he₁, he₁T⟩
            · have h1 : (inEdgesOf A' v).card = 1 := by omega
              obtain ⟨e', he'⟩ := Finset.card_eq_one.mp h1
              have heq : e₁ = e' := Finset.mem_singleton.mp (he' ▸ he₁)
              subst heq
              have hsub : subtreeTerms I.toDSTInstance A' v = T' := by
                rw [minimalArb_subtreeTerms_eq_biUnion hvT, he']; simp [he₁T]
              simp [arbEdgePair, hvT, h2, mkPair, hsub]
        · rintro ⟨e, he, hT'in⟩
          have heA : e ∈ A' := (mem_outEdgesOf.mp he).1
          have hev : e.1 = v := (mem_outEdgesOf.mp he).2
          rw [← hev] at hvT ⊢
          by_cases h2 : (inEdgesOf A' e.1).card = 2
          · simp only [arbEdgePair, hvT, ↓reduceIte, h2, Finset.mem_image] at hT'in
            exact hT'in
          · simp only [arbEdgePair, hvT, ↓reduceIte, h2, mkPair, Finset.mem_insert,
              Finset.mem_singleton] at hT'in
            have hT'sub : T' = subtreeTerms I.toDSTInstance A' e.1 :=
              hT'in.resolve_right hT'ne.ne_empty
            have hin_le : (inEdgesOf A' e.1).card ≤ 2 := by
              have h3 := I.steiner_deg e.1 hvT (hev ▸ hvr)
              have h1 : 1 ≤ I.G.outDeg e.1 :=
                Finset.card_pos.mpr ⟨e, mem_outEdgesOf.mpr ⟨hmin.1.1 heA, rfl⟩⟩
              have hle : (inEdgesOf A' e.1).card ≤ I.G.inDeg e.1 :=
                Finset.card_le_card (Finset.filter_subset_filter _ hmin.1.1)
              omega
            have hin_pos : 1 ≤ (inEdgesOf A' e.1).card := by
              obtain ⟨t₀, ht₀, p, hp⟩ := (minimalArb_edge_terminal_and_root hmin heA).1
              cases p with
              | nil => cases hp; exact absurd ht₀ hvT
              | cons e' r' =>
                obtain ⟨w, _, _, hlast, _⟩ := hp.exists_last_edge (List.cons_ne_nil e' r')
                exact Finset.card_pos.mpr ⟨(w, e.1), mem_inEdgesOf.mpr ⟨hlast, rfl⟩⟩
            have h1 : (inEdgesOf A' e.1).card = 1 := by omega
            obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp h1
            refine ⟨e₁, by rw [he₁]; simp, ?_⟩
            rw [hT'sub, minimalArb_subtreeTerms_eq_biUnion hvT, he₁]; simp
      simp only [hin_iff]
      by_cases hex : ∃ e ∈ outEdgesOf A' v, T' ∈ arbEdgePair I A' e
      · simp only [hex, ↓reduceIte]
        obtain ⟨e₀, he₀, hT'₀⟩ := hex
        have he₀A : e₀ ∈ A' := (mem_outEdgesOf.mp he₀).1
        have he₀v : e₀.1 = v := (mem_outEdgesOf.mp he₀).2
        have hpr₀ := arbEdgePair_props hmin he₀A
        rw [Finset.sum_eq_single (e₀, arbEdgePair I A' e₀)]
        · simp [arbPrimalSol, he₀A, he₀v, hT'₀]
        · intro ⟨e, p⟩ _ hne
          by_cases h1 : (e.1 = v ∧ T' ∈ p) ∧ (e ∈ A' ∧ p = arbEdgePair I A' e)
          · exfalso
            rcases h1 with ⟨⟨hev, _⟩, ⟨heA, rfl⟩⟩
            have heq : e = e₀ := Finset.card_le_one.mp (minimalArb_outDeg_le_one hmin v)
              e (mem_outEdgesOf.mpr ⟨heA, hev⟩) e₀ he₀
            exact hne (Prod.ext heq (by rw [heq]))
          · simp only [arbPrimalSol]
            by_cases hc1 : e.1 = v ∧ T' ∈ p
            · simp only [hc1, and_self, ↓reduceIte]
              have hc2 : ¬ (e ∈ A' ∧ p = arbEdgePair I A' e) := fun h => h1 ⟨hc1, h⟩
              simp [hc2]
            · simp [hc1]
        · intro hnot; exact absurd hpr₀.2.2 hnot
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨e, p⟩ _ => ?_
        by_cases hc1 : e.1 = v ∧ T' ∈ p
        · simp only [hc1, and_self, ↓reduceIte, arbPrimalSol]
          have hc2 : ¬ (e ∈ A' ∧ p = arbEdgePair I A' e) := fun ⟨heA, hp⟩ =>
            hex ⟨e, mem_outEdgesOf.mpr ⟨heA, hc1.1⟩, hp ▸ hc1.2⟩
          simp [hc2]
        · simp [hc1]
    rw [hin_eval, hout_eval]
  · -- Constraint (2): terminal outgoing singleton edge equals `1`.
    intro t ht e he
    rw [DiGraph.outEdges, mem_outEdgesOf] at he
    obtain ⟨p, hp⟩ := hmin.1.2 t ht
    cases hp with
    | nil => exact absurd ht I.r_not_mem_T
    | @cons _ w _ _ hstep _ =>
      obtain ⟨v₀, _, hvuniq⟩ := I.exists_unique_term_out ht
      have heeq : e = (t, w) := by
        rcases e with ⟨a, b⟩; rcases he with ⟨heG, h1⟩; dsimp only at h1; subst h1
        exact Prod.ext rfl ((hvuniq b heG).trans (hvuniq w (hmin.1.1 hstep)).symm)
      subst heeq
      simp [arbPrimalSol, hstep, arbEdgePair, ht]
  · -- Constraint (3): no non-singleton terminal flow leaves `t ∈ T`.
    intro t ht T' _ _ hne
    unfold pdstTermFlow
    refine Finset.sum_eq_zero fun ⟨e, p⟩ _ => ?_
    by_cases hc1 : e.1 = t ∧ pairUnion p = T'
    · simp only [hc1, and_self, ↓reduceIte, arbPrimalSol]
      have hc2 : ¬ (e ∈ A' ∧ p = arbEdgePair I A' e) := fun ⟨_, hp⟩ => by
        rw [hp] at hc1; simp [arbEdgePair, hc1.1, ht] at hc1; exact hne hc1.symm
      simp [hc2]
    · simp [hc1]
  · -- Constraint (4): inflow to root `I.r` for full set `I.T` equals `1`.
    obtain ⟨u₀, hu₀G, hu₀uniq⟩ := I.exists_unique_root_in
    obtain ⟨t₀, ht₀⟩ := I.T_nonempty
    obtain ⟨p₀, hp₀⟩ := hmin.1.2 t₀ ht₀
    have hu₀A : (u₀, I.r) ∈ A' := by
      cases p₀ with
      | nil => cases hp₀; exact absurd ht₀ I.r_not_mem_T
      | cons e' r' =>
        obtain ⟨w, _, _, hlast, _⟩ := hp₀.exists_last_edge (List.cons_ne_nil e' r')
        have hw : w = u₀ := hu₀uniq w (hmin.1.1 hlast)
        rwa [hw] at hlast
    have hsub_u₀ : subtreeTerms I.toDSTInstance A' u₀ = I.T := by
      ext t; simp only [subtreeTerms, Finset.mem_filter, and_iff_left_iff_imp]
      intro ht
      obtain ⟨p, hp⟩ := hmin.1.2 t ht
      cases p with
      | nil => cases hp; exact absurd ht I.r_not_mem_T
      | cons e' r' =>
        obtain ⟨w, q, hq, hlast, _⟩ := hp.exists_last_edge (List.cons_ne_nil e' r')
        have hw : w = u₀ := hu₀uniq w (hmin.1.1 hlast)
        exact ⟨q, hw ▸ hq⟩
    have hpr₀ := arbEdgePair_props hmin hu₀A
    unfold pdstInFlow
    rw [Finset.sum_eq_single ((u₀, I.r), arbEdgePair I A' (u₀, I.r))]
    · simp [arbPrimalSol, hu₀A, hpr₀.2.1, hsub_u₀]
    · intro ⟨e, p⟩ _ hne
      by_cases hc : (e.2 = I.r ∧ pairUnion p = I.T) ∧ (e ∈ A' ∧ p = arbEdgePair I A' e)
      · exfalso; rcases hc with ⟨⟨her, _⟩, ⟨heA, rfl⟩⟩
        have heq : e = (u₀, I.r) := by
          rcases e with ⟨a, b⟩; dsimp only at her; subst b
          exact Prod.ext (hu₀uniq a (hmin.1.1 heA)) rfl
        exact hne (Prod.ext heq (by rw [heq]))
      · simp only [arbPrimalSol]
        by_cases hc1 : e.2 = I.r ∧ pairUnion p = I.T
        · simp only [hc1, and_self, ↓reduceIte]
          have hc2 : ¬ (e ∈ A' ∧ p = arbEdgePair I A' e) := fun h => hc ⟨hc1, h⟩
          simp [hc2]
        · simp [hc1]
    · intro hnot; exact absurd hpr₀.2.2 hnot
  · -- Constraint (5): inflow to root `I.r` for `T' ≠ I.T` equals `0`.
    intro T' _ _ hne
    obtain ⟨u₀, _, hu₀uniq⟩ := I.exists_unique_root_in
    unfold pdstInFlow
    refine Finset.sum_eq_zero fun ⟨e, p⟩ _ => ?_
    by_cases hc1 : e.2 = I.r ∧ pairUnion p = T'
    · simp only [hc1, and_self, ↓reduceIte, arbPrimalSol]
      have hc2 : ¬ (e ∈ A' ∧ p = arbEdgePair I A' e) := fun ⟨heA, hp⟩ => by
        have he1 : e.1 = u₀ := by
          rcases e with ⟨a, b⟩; dsimp only at hc1; rcases hc1 with ⟨hbr, _⟩; subst b
          exact hu₀uniq a (hmin.1.1 heA)
        have hsub_u₀ : subtreeTerms I.toDSTInstance A' u₀ = I.T := by
          ext t; simp only [subtreeTerms, Finset.mem_filter, and_iff_left_iff_imp]
          intro ht; obtain ⟨p', hp'⟩ := hmin.1.2 t ht
          cases p' with
          | nil => cases hp'; exact absurd ht I.r_not_mem_T
          | cons e' r' =>
            obtain ⟨w, q, hq, hlast, _⟩ := hp'.exists_last_edge (List.cons_ne_nil e' r')
            exact ⟨q, hu₀uniq w (hmin.1.1 hlast) ▸ hq⟩
        have hT : pairUnion (arbEdgePair I A' e) = I.T := by
          rw [(arbEdgePair_props hmin heA).2.1, he1, hsub_u₀]
        exact hne ((hp ▸ hc1.2).symm.trans hT)
      simp [hc2]
    · simp [hc1]
  · -- Constraint (6): nonnegativity.
    intro ep _; simp only [arbPrimalSol]; split_ifs <;> norm_num
  · -- Binary `0/1` values.
    intro ep _; simp only [arbPrimalSol]; split_ifs <;> simp
  · -- Objective equals `dstWeight I A' ≤ W`.
    have hobj : primalObj I (arbPrimalSol I A') = dstWeight I.toDSTInstance A' := by
      unfold primalObj dstWeight
      trans ∑ ep ∈ (activeVars I).filter (fun ep => ep.1 ∈ A' ∧ ep.2 = arbEdgePair I A' ep.1),
          I.w ep.1
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ep _ => ?_
        simp only [arbPrimalSol]; split_ifs <;> ring
      · refine Finset.sum_bij (fun ep _ => ep.1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro ep hep; exact (Finset.mem_filter.mp hep).2.1
        · intro ep₁ h₁ ep₂ h₂ heq
          have h1 := (Finset.mem_filter.mp h₁).2.2
          have h2 := (Finset.mem_filter.mp h₂).2.2
          exact Prod.ext heq (by rw [h1, h2, heq])
        · intro e he
          exact ⟨(e, arbEdgePair I A' e),
            Finset.mem_filter.mpr ⟨(arbEdgePair_props hmin he).2.2, he, rfl⟩, rfl⟩
    linarith

/-- Helper: any bounded monotone nondecreasing sequence `f : ℕ → ℕ` with `f i ≤ K` has a flat
plateau of length `L + 1` starting at some `j ≤ K * (L + 1)`. -/
private theorem exists_monotone_plateau (f : ℕ → ℕ) (K L : ℕ)
    (hmono : ∀ i, f i ≤ f (i + 1)) (hbound : ∀ i, f i ≤ K) :
    ∃ j : ℕ, ∀ d ≤ L, f (j + d) = f j := by
  by_contra hall
  push Not at hall
  have hstep : ∀ m : ℕ, f m + 1 ≤ f (m + L) := by
    intro m
    have hle_add : ∀ k : ℕ, f m ≤ f (m + k) := fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (by simpa [Nat.add_assoc] using hmono (m + k))
    obtain ⟨d, hd, hne⟩ := hall m
    have hle1 : f m ≤ f (m + d) := hle_add d
    have hle2 : f (m + d) ≤ f (m + L) := by
      have hdiff : ∀ k, f (m + d) ≤ f (m + d + k) := fun k => by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact ih.trans (by simpa [Nat.add_assoc] using hmono (m + d + k))
      have heq : m + d + (L - d) = m + L := by omega
      simpa [heq] using hdiff (L - d)
    omega
  have hgrow : ∀ r : ℕ, r ≤ f (r * L) := by
    intro r
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have h1 := hstep (r * L)
      have heq : (r + 1) * L = r * L + L := by ring
      rw [heq]; omega
  have hK := hbound ((K + 1) * L)
  have hG := hgrow (K + 1)
  omega

/-- Helper: given a function `g : ℕ → V` on a finite type `V`, there exist `a < b ≤ |V|` with
`g a = g b` and pairwise distinct `g k` for `a ≤ k < b` (shortest repeat / simple cycle). -/
private theorem exists_minimal_repeat (g : ℕ → V) :
    ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card V ∧ g a = g b ∧
      ∀ i j : ℕ, a ≤ i → i < j → j < b → g i ≠ g j := by
  classical
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, a + d ≤ Fintype.card V ∧ g a = g (a + d) := by
    have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card V + 1) => g k.val) := by
      intro hinj
      have hle : (Finset.univ.image (fun k : Fin (Fintype.card V + 1) => g k.val)).card ≤
          (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin] at hle
      omega
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, heq, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
    · exact ⟨j.val - i.val, by omega, i.val, by omega, by rwa [Nat.add_sub_of_le (le_of_lt hij)]⟩
    · exact ⟨i.val - j.val, by omega, j.val, by omega,
        by rw [Nat.add_sub_of_le (le_of_lt hji)]; exact heq.symm⟩
  let d := Nat.find hex
  obtain ⟨hd1, a, hab, hgab⟩ := Nat.find_spec hex
  refine ⟨a, a + d, by omega, hab, hgab, fun i j hai hij hjb heq => ?_⟩
  exact Nat.find_min hex (show j - i < d by omega)
    ⟨by omega, i, by omega, by rwa [Nat.add_sub_of_le (le_of_lt hij)]⟩

/-- **Repaired Lemma 4 (Feldmann & Rai, IPEC 2021, §2, `[FR21-E6]`):** If `(PDST)` has an integral
(`ℕ`-valued) feasible solution of weight at most `W`, then `I` has a feasible DST solution of weight
at most `W`. Uses strong induction on the total integer variable sum `∑ x` so zero-weight directed
cycles strictly decrease the measure even when `w(C) = 0`. -/
theorem lemma4_pdst_to_dst {I : ReducedDSTInstance V} {x : PrimalSol V} {W : ℚ}
    (hx : IsIntegralPDST I x) (hW : primalObj I x ≤ W) :
    ∃ A : Finset (V × V), IsDSTSubgraph I.toDSTInstance A ∧ dstWeight I.toDSTInstance A ≤ W := by
  let xn0 : (V × V) → Finset (Finset V) → ℕ := fun e p =>
    if h : (e, p) ∈ activeVars I then Classical.choose (hx.2 (e, p) h) else 0
  have hxn0_eq : ∀ ep ∈ activeVars I, x ep.1 ep.2 = (xn0 ep.1 ep.2 : ℚ) := fun ep hep => by
    simp only [xn0, hep, ↓reduceDIte]; exact Classical.choose_spec (hx.2 ep hep)
  let xq : ((V × V) → Finset (Finset V) → ℕ) → PrimalSol V := fun f e p => (f e p : ℚ)
  have hfeas0 : IsPDSTFeasible I (xq xn0) := by
    have hcongr : ∀ ep ∈ activeVars I, xq xn0 ep.1 ep.2 = x ep.1 ep.2 :=
      fun ep hep => (hxn0_eq ep hep).symm
    have hin : ∀ T' v, pdstInFlow I (xq xn0) T' v = pdstInFlow I x T' v := fun T' v =>
      Finset.sum_congr rfl fun ep hep => by split_ifs <;> simp [hcongr ep hep]
    have hout : ∀ T' v, pdstOutFlow I (xq xn0) T' v = pdstOutFlow I x T' v := fun T' v =>
      Finset.sum_congr rfl fun ep hep => by split_ifs <;> simp [hcongr ep hep]
    have hterm : ∀ T' t, pdstTermFlow I (xq xn0) T' t = pdstTermFlow I x T' t := fun T' t =>
      Finset.sum_congr rfl fun ep hep => by split_ifs <;> simp [hcongr ep hep]
    refine ⟨fun T' h1 h2 v h3 h4 h5 => by rw [hin, hout]; exact hx.1.1 T' h1 h2 v h3 h4 h5,
      fun t ht e he => ?_,
      fun t ht T' h1 h2 h3 => by rw [hterm]; exact hx.1.2.2.1 t ht T' h1 h2 h3,
      by rw [hin]; exact hx.1.2.2.2.1,
      fun T' h1 h2 h3 => by rw [hin]; exact hx.1.2.2.2.2.1 T' h1 h2 h3,
      fun ep _ => Nat.cast_nonneg _⟩
    rw [DiGraph.outEdges, mem_outEdgesOf] at he
    rcases e with ⟨a, b⟩; rcases he with ⟨heG, h1⟩; dsimp only at h1
    rw [h1] at heG ⊢
    rw [hcongr _ (term_singleton_mem_activeVars I ht heG)]
    exact hx.1.2.1 t ht (t, b) (mem_outEdgesOf.mpr ⟨heG, rfl⟩)
  have hobj0 : primalObj I (xq xn0) = primalObj I x :=
    Finset.sum_congr rfl fun ep hep => by rw [hxn0_eq ep hep]
  suffices hmain : ∀ N (xn : (V × V) → Finset (Finset V) → ℕ),
      (∑ ep ∈ activeVars I, xn ep.1 ep.2) ≤ N → IsPDSTFeasible I (xq xn) →
      ∃ A : Finset (V × V), IsDSTSubgraph I.toDSTInstance A ∧
        dstWeight I.toDSTInstance A ≤ primalObj I (xq xn) from by
    obtain ⟨A, hA, hle⟩ := hmain _ xn0 le_rfl hfeas0
    exact ⟨A, hA, hle.trans (hobj0.le.trans hW)⟩
  intro N
  induction N with
  | zero =>
    intro xn hsum hfeas
    exfalso
    obtain ⟨t₀, ht₀⟩ := I.T_nonempty
    obtain ⟨v₀, hv₀, _⟩ := I.exists_unique_term_out ht₀
    have hact := term_singleton_mem_activeVars I ht₀ hv₀
    have h1 : (xn (t₀, v₀) (mkPair {t₀} ∅) : ℚ) = 1 :=
      hfeas.2.1 t₀ ht₀ (t₀, v₀) (mem_outEdgesOf.mpr ⟨hv₀, rfl⟩)
    have h1n : xn (t₀, v₀) (mkPair {t₀} ∅) = 1 := by exact_mod_cast h1
    have hle : xn (t₀, v₀) (mkPair {t₀} ∅) ≤ ∑ ep ∈ activeVars I, xn ep.1 ep.2 :=
      Finset.single_le_sum (f := fun ep : (V × V) × Finset (Finset V) => xn ep.1 ep.2)
        (fun _ _ => Nat.zero_le _) hact
    omega
  | succ N ih =>
    intro xn hsum hfeas
    let F : Finset (V × V) := I.G.edges.filter fun e => ∃ p, (e, p) ∈ activeVars I ∧ 0 < xn e p
    by_cases hreach : ∀ t ∈ I.T, Reachable F t I.r
    · refine ⟨F, ⟨Finset.filter_subset _ _, hreach⟩, ?_⟩
      unfold dstWeight primalObj xq
      have hterm_le : ∀ e ∈ F, I.w e ≤
          ∑ ep ∈ (activeVars I).filter (fun ep => ep.1 = e), (xn ep.1 ep.2 : ℚ) * I.w ep.1 := by
        intro e heF
        obtain ⟨p₀, hp₀act, hp₀pos⟩ := (Finset.mem_filter.mp heF).2
        have h1 : (1 : ℚ) ≤ (xn e p₀ : ℚ) := by exact_mod_cast hp₀pos
        have hw1 : I.w e ≤ (xn e p₀ : ℚ) * I.w e := by
          have := mul_le_mul_of_nonneg_right h1 (I.w_nonneg e); simpa using this
        have hmem : (e, p₀) ∈ (activeVars I).filter (fun ep => ep.1 = e) :=
          Finset.mem_filter.mpr ⟨hp₀act, rfl⟩
        exact hw1.trans (Finset.single_le_sum
          (fun ep _ => mul_nonneg (Nat.cast_nonneg _) (I.w_nonneg ep.1)) hmem)
      calc ∑ e ∈ F, I.w e
          ≤ ∑ e ∈ F, ∑ ep ∈ (activeVars I).filter (fun ep => ep.1 = e),
              (xn ep.1 ep.2 : ℚ) * I.w ep.1 := Finset.sum_le_sum hterm_le
        _ = ∑ ep ∈ F.biUnion (fun e => (activeVars I).filter (fun ep => ep.1 = e)),
              (xn ep.1 ep.2 : ℚ) * I.w ep.1 := by
            rw [Finset.sum_biUnion]
            intro e₁ _ e₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro ep h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ ep ∈ activeVars I, (xn ep.1 ep.2 : ℚ) * I.w ep.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
              fun ep _ _ => mul_nonneg (Nat.cast_nonneg _) (I.w_nonneg ep.1)
    · push Not at hreach
      obtain ⟨t₀, ht₀, hno_r⟩ := hreach
      -- Build infinite walk state `(e, T₁, T₂)` carrying `t₀` in `F`.
      let Good (s : (V × V) × Finset V × Finset V) : Prop :=
        (s.1, mkPair s.2.1 s.2.2) ∈ activeVars I ∧ 0 < xn s.1 (mkPair s.2.1 s.2.2) ∧
        t₀ ∈ s.2.1 ∧ s.2.1 ⊆ I.T ∧ s.2.2 ⊆ I.T ∧ Disjoint s.2.1 s.2.2 ∧
        Reachable F t₀ s.1.2
      have hstart : ∃ s, Good s := by
        obtain ⟨v₀, hv₀, _⟩ := I.exists_unique_term_out ht₀
        have hact := term_singleton_mem_activeVars I ht₀ hv₀
        have h1 : (xn (t₀, v₀) (mkPair {t₀} ∅) : ℚ) = 1 :=
          hfeas.2.1 t₀ ht₀ (t₀, v₀) (mem_outEdgesOf.mpr ⟨hv₀, rfl⟩)
        have hpos : 0 < xn (t₀, v₀) (mkPair {t₀} ∅) := by
          have : xn (t₀, v₀) (mkPair {t₀} ∅) = 1 := by exact_mod_cast h1
          omega
        have heF : (t₀, v₀) ∈ F := Finset.mem_filter.mpr ⟨hv₀, _, hact, hpos⟩
        exact ⟨((t₀, v₀), {t₀}, ∅), hact, hpos, Finset.mem_singleton_self t₀,
          Finset.singleton_subset_iff.mpr ht₀, Finset.empty_subset _,
          Finset.disjoint_empty_right _, Reachable.edge heF⟩
      have hnext : ∀ s, Good s → ∃ s', Good s' ∧ s'.1.1 = s.1.2 ∧ s'.2.1 = s.2.1 ∪ s.2.2 := by
        intro ⟨e, T₁, T₂⟩ ⟨hact, hpos, ht₀1, h1T, h2T, hd, hrt⟩
        have heG : e ∈ I.G.edges := (Finset.mem_product.mp (Finset.mem_filter.mp hact).1).1
        have hvT : e.2 ∉ I.T := I.not_mem_T_of_edge_snd heG
        have hvr : e.2 ≠ I.r := fun hr => hno_r (hr ▸ hrt)
        have hT'sub : T₁ ∪ T₂ ⊆ I.T := Finset.union_subset h1T h2T
        have hT'ne : (T₁ ∪ T₂).Nonempty := ⟨t₀, Finset.mem_union_left _ ht₀1⟩
        have hvR : e.2 ∈ reachVerts I.toDSTInstance (T₁ ∪ T₂) := by
          simpa using activeVars_snd_mem_reachVerts hact
        have hbal := hfeas.1 (T₁ ∪ T₂) hT'sub hT'ne e.2 hvR hvT hvr
        have hin_pos : (0 : ℚ) < pdstInFlow I (xq xn) (T₁ ∪ T₂) e.2 := by
          have h1 : (0 : ℚ) < (xn e (mkPair T₁ T₂) : ℚ) := by exact_mod_cast hpos
          have hle := Finset.single_le_sum (f := fun ep : (V × V) × Finset (Finset V) =>
              if ep.1.2 = e.2 ∧ pairUnion ep.2 = T₁ ∪ T₂ then (xn ep.1 ep.2 : ℚ) else 0)
            (fun _ _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]) hact
          simp only [pairUnion_mkPair, and_self, ↓reduceIte] at hle
          exact lt_of_lt_of_le h1 hle
        rw [hbal] at hin_pos
        have hex : ∃ ep ∈ activeVars I, (ep.1.1 = e.2 ∧ T₁ ∪ T₂ ∈ ep.2) ∧ 0 < xn ep.1 ep.2 := by
          by_contra hnone; push Not at hnone
          have h0 : pdstOutFlow I (xq xn) (T₁ ∪ T₂) e.2 = 0 :=
            Finset.sum_eq_zero fun ep hep => by
              split_ifs with hc
              · have h0 := Nat.eq_zero_of_le_zero (hnone ep hep hc); simp [xq, h0]
              · rfl
          linarith
        obtain ⟨⟨e', p'⟩, hact', ⟨he'1, hmem'⟩, hpos'⟩ := hex
        have hp' := (Finset.mem_product.mp (Finset.mem_filter.mp hact').1).2
        obtain ⟨A, B, hAT, hBT, hd', _, rfl⟩ := mem_unorderedPairs.mp hp'
        have he'G : e' ∈ I.G.edges := (Finset.mem_product.mp (Finset.mem_filter.mp hact').1).1
        have he'F : e' ∈ F := Finset.mem_filter.mpr ⟨he'G, _, hact', hpos'⟩
        have hrt' : Reachable F t₀ e'.2 := hrt.trans (by rw [← he'1]; exact Reachable.edge he'F)
        simp only [mkPair, Finset.mem_insert, Finset.mem_singleton] at hmem'
        rcases hmem' with hA | hB
        · refine ⟨(e', T₁ ∪ T₂, B), ⟨?_, ?_, Finset.mem_union_left _ ht₀1, hT'sub, hBT,
            hA ▸ hd', hrt'⟩, he'1, rfl⟩
          · rwa [hA]
          · rwa [hA]
        · refine ⟨(e', T₁ ∪ T₂, A), ⟨?_, ?_, Finset.mem_union_left _ ht₀1, hT'sub, hAT,
            (hB ▸ hd').symm, hrt'⟩, he'1, rfl⟩
          · rw [mkPair_comm]; rwa [hB]
          · rw [mkPair_comm]; rwa [hB]
      -- Iterate `hnext` via `Nat.rec` to produce the infinite sequence `seq : ℕ → State`.
      let seq : ℕ → {s // Good s} := Nat.rec ⟨Classical.choose hstart, Classical.choose_spec hstart⟩
        fun _ cur =>
          let h := hnext cur.1 cur.2
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      have hseq_step : ∀ i, (seq (i + 1)).1.1.1 = (seq i).1.1.2 ∧
          (seq (i + 1)).1.2.1 = (seq i).1.2.1 ∪ (seq i).1.2.2 := fun i =>
        (Classical.choose_spec (hnext (seq i).1 (seq i).2)).2
      obtain ⟨j, hjflat⟩ := exists_monotone_plateau (fun i => (seq i).1.2.1.card) I.T.card
        (Fintype.card V)
        (fun i => Finset.card_le_card (by rw [(hseq_step i).2]; exact Finset.subset_union_left))
        (fun i => Finset.card_le_card (seq i).2.2.2.2.1)
      have hconst : ∀ d ≤ Fintype.card V, (seq (j + d)).1.2.1 = (seq j).1.2.1 := fun d hd => by
        induction d with
        | zero => rfl
        | succ d ih' =>
          have hsub : (seq (j + d)).1.2.1 ⊆ (seq (j + d + 1)).1.2.1 := by
            rw [(hseq_step (j + d)).2]; exact Finset.subset_union_left
          have hcard : (seq (j + d)).1.2.1.card = (seq (j + d + 1)).1.2.1.card :=
            (hjflat d (by omega)).trans (hjflat (d + 1) hd).symm
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm.trans
            (ih' (by omega))
      have hT2_empty : ∀ d < Fintype.card V, (seq (j + d)).1.2.2 = ∅ := fun d hd => by
        have h1 := hconst d (by omega)
        have h2 := hconst (d + 1) (by omega)
        have hstep := (hseq_step (j + d)).2
        have hdisj := (seq (j + d)).2.2.2.2.2.2.1
        rw [← Nat.add_assoc, hstep, h1] at h2
        have hsub : (seq (j + d)).1.2.2 ⊆ (seq j).1.2.1 := by
          rw [← h2]; exact Finset.subset_union_right
        rw [h1] at hdisj
        exact Finset.subset_empty.mp fun x hx =>
          absurd hx (Finset.disjoint_left.mp hdisj (hsub hx))
      -- Extract a simple cycle on the plateau `[j, j + |V|]`.
      obtain ⟨a, b, hab, hbV, hgab, hnodup⟩ :=
        exists_minimal_repeat (fun d => (seq (j + d)).1.1.1)
      let S := (seq j).1.2.1
      let idxRange : Finset ℕ := (Finset.range b).filter fun d => a ≤ d
      let cycEdges : Finset (V × V) := idxRange.image fun d => (seq (j + d)).1.1
      have hcyc_prop : ∀ e ∈ cycEdges,
          (e, mkPair S ∅) ∈ activeVars I ∧ 0 < xn e (mkPair S ∅) ∧ e.1 ∉ I.T ∧ e.2 ≠ I.r := by
        intro e he
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
        have hda : a ≤ d := (Finset.mem_filter.mp hd).2
        have hdb : d < b := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
        have hdV : d < Fintype.card V := lt_of_lt_of_le hdb hbV
        have hS1 : (seq (j + d)).1.2.1 = S := hconst d (le_of_lt hdV)
        have hS2 : (seq (j + d)).1.2.2 = ∅ := hT2_empty d hdV
        have hgd := (seq (j + d)).2
        have hne_r : (seq (j + d)).1.1.2 ≠ I.r := fun hr => hno_r (hr ▸ hgd.2.2.2.2.2.2)
        have hnotT : (seq (j + d)).1.1.1 ∉ I.T := by
          by_cases hjd : j + d = 0
          · have hj0 : j = 0 := by omega
            have hd0 : d = 0 := by omega
            have ha0 : a = 0 := by omega
            subst hj0; subst hd0; subst ha0
            have hbpos : 0 < b := by omega
            have hprev : (seq b).1.1.1 = (seq (b - 1)).1.1.2 := by
              have := (hseq_step (b - 1)).1; rwa [Nat.sub_add_cancel hbpos] at this
            have heprev : (seq (b - 1)).1.1 ∈ I.G.edges :=
              (Finset.mem_product.mp (Finset.mem_filter.mp (seq (b - 1)).2.1).1).1
            rw [show (seq 0).1.1.1 = (seq b).1.1.1 from by simpa using hgab, hprev]
            exact I.not_mem_T_of_edge_snd heprev
          · have hprev : (seq (j + d)).1.1.1 = (seq (j + d - 1)).1.1.2 := by
              have := (hseq_step (j + d - 1)).1; rwa [Nat.sub_add_cancel (by omega)] at this
            have heprev : (seq (j + d - 1)).1.1 ∈ I.G.edges :=
              (Finset.mem_product.mp (Finset.mem_filter.mp (seq (j + d - 1)).2.1).1).1
            rw [hprev]; exact I.not_mem_T_of_edge_snd heprev
        refine ⟨hS1 ▸ hS2 ▸ hgd.1, hS1 ▸ hS2 ▸ hgd.2.1, hnotT, hne_r⟩
      -- Every vertex has equal in-degree and out-degree in the simple cycle `cycEdges`.
      have hcyc_deg : ∀ v : V, (inEdgesOf cycEdges v).card = (outEdgesOf cycEdges v).card := by
        intro v
        have hbij_out : (outEdgesOf cycEdges v).card =
            (idxRange.filter fun d => (seq (j + d)).1.1.1 = v).card := by
          refine Finset.card_bij (fun d _ => (seq (j + d)).1.1) ?_ ?_ ?_ |>.symm
          · intro d hd
            simp only [Finset.mem_filter] at hd
            exact mem_outEdgesOf.mpr ⟨Finset.mem_image.mpr ⟨d, hd.1, rfl⟩, hd.2⟩
          · intro d₁ h₁ d₂ h₂ heq
            have h1 := (Finset.mem_filter.mp h₁).1; have h2 := (Finset.mem_filter.mp h₂).1
            have h1a := (Finset.mem_filter.mp h1).2
            have h1b := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
            have h2a := (Finset.mem_filter.mp h2).2
            have h2b := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hnodup d₁ d₂ h1a hlt h2b (congrArg Prod.fst heq)
            · exact hnodup d₂ d₁ h2a hgt h1b (congrArg Prod.fst heq).symm
          · intro e he
            rw [mem_outEdgesOf] at he
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he.1
            exact ⟨d, Finset.mem_filter.mpr ⟨hd, he.2⟩, rfl⟩
        have hbij_in : (inEdgesOf cycEdges v).card =
            (idxRange.filter fun d => (seq (j + d)).1.1.2 = v).card := by
          refine Finset.card_bij (fun d _ => (seq (j + d)).1.1) ?_ ?_ ?_ |>.symm
          · intro d hd
            simp only [Finset.mem_filter] at hd
            exact mem_inEdgesOf.mpr ⟨Finset.mem_image.mpr ⟨d, hd.1, rfl⟩, hd.2⟩
          · intro d₁ h₁ d₂ h₂ heq
            have h1 := (Finset.mem_filter.mp h₁).1; have h2 := (Finset.mem_filter.mp h₂).1
            have h1a := (Finset.mem_filter.mp h1).2
            have h1b := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
            have h2a := (Finset.mem_filter.mp h2).2
            have h2b := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hnodup d₁ d₂ h1a hlt h2b (congrArg Prod.fst heq)
            · exact hnodup d₂ d₁ h2a hgt h1b (congrArg Prod.fst heq).symm
          · intro e he
            rw [mem_inEdgesOf] at he
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he.1
            exact ⟨d, Finset.mem_filter.mpr ⟨hd, he.2⟩, rfl⟩
        rw [hbij_in, hbij_out]
        refine Finset.card_bij (fun d _ => if d + 1 = b then a else d + 1) ?_ ?_ ?_
        · intro d hd
          simp only [idxRange, Finset.mem_filter, Finset.mem_range] at hd ⊢
          have hstep : (seq (j + (d + 1))).1.1.1 = v := by
            rw [← Nat.add_assoc, (hseq_step (j + d)).1, hd.2]
          split_ifs with hlast
          · exact ⟨⟨hab, le_rfl⟩, hgab.trans (hlast ▸ hstep)⟩
          · exact ⟨⟨by omega, by omega⟩, hstep⟩
        · intro d₁ h₁ d₂ h₂ heq
          simp only [idxRange, Finset.mem_filter, Finset.mem_range] at h₁ h₂
          split_ifs at heq with hl1 hl2 <;> omega
        · intro d hd
          simp only [idxRange, Finset.mem_filter, Finset.mem_range] at hd
          by_cases hda : d = a
          · refine ⟨b - 1, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩,
              by simp [show b - 1 + 1 = b by omega, hda]⟩
            have hstep := (hseq_step (j + (b - 1))).1
            rw [Nat.add_assoc, Nat.sub_add_cancel (by omega)] at hstep
            exact hstep.symm.trans (hgab.symm.trans (hda ▸ hd.2))
          · refine ⟨d - 1, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩,
              by simp only [show d - 1 + 1 ≠ b by omega, ↓reduceIte]; omega⟩
            have hstep := (hseq_step (j + (d - 1))).1
            rw [Nat.add_assoc, Nat.sub_add_cancel (by omega)] at hstep
            exact hstep.symm.trans hd.2
      -- Subtract `1` along `cycEdges` on label `mkPair S ∅`.
      let xn' : (V × V) → Finset (Finset V) → ℕ := fun e p =>
        if e ∈ cycEdges ∧ p = mkPair S ∅ then xn e p - 1 else xn e p
      have hcyc_ne : cycEdges.Nonempty :=
        ⟨(seq (j + a)).1.1, Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, le_rfl⟩, rfl⟩⟩
      have hsum_lt : (∑ ep ∈ activeVars I, xn' ep.1 ep.2) ≤ N := by
        have hsub_sum : ∑ ep ∈ activeVars I, xn' ep.1 ep.2 + cycEdges.card =
            ∑ ep ∈ activeVars I, xn ep.1 ep.2 := by
          have hcard : cycEdges.card =
              ∑ ep ∈ activeVars I, if ep.1 ∈ cycEdges ∧ ep.2 = mkPair S ∅ then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
            refine Finset.card_bij (fun e _ => (e, mkPair S ∅)) ?_ ?_ ?_
            · intro e he; exact Finset.mem_filter.mpr ⟨(hcyc_prop e he).1, he, rfl⟩
            · intro e₁ _ e₂ _ h; exact congrArg Prod.fst h
            · intro ⟨e, p⟩ hp
              simp only [Finset.mem_filter] at hp
              exact ⟨e, hp.2.1, Prod.ext rfl hp.2.2.symm⟩
          rw [hcard, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ep _ => ?_
          dsimp only [xn']
          split_ifs with hc
          · have hpos := (hcyc_prop ep.1 hc.1).2.1
            rw [hc.2]; omega
          · omega
        have hpos : 0 < cycEdges.card := Finset.card_pos.mpr hcyc_ne
        omega
      have hxq' : ∀ ep ∈ activeVars I, xq xn' ep.1 ep.2 =
          xq xn ep.1 ep.2 - if ep.1 ∈ cycEdges ∧ ep.2 = mkPair S ∅ then 1 else 0 := fun ep _ => by
        dsimp only [xq, xn']
        split_ifs with hc
        · have hpos : 1 ≤ xn ep.1 ep.2 := hc.2 ▸ (hcyc_prop ep.1 hc.1).2.1
          rw [Nat.cast_sub hpos, Nat.cast_one]
        · ring
      have hfeas' : IsPDSTFeasible I (xq xn') := by
        have hin_diff : ∀ T' v, pdstInFlow I (xq xn') T' v =
            pdstInFlow I (xq xn) T' v -
              if T' = S then ((inEdgesOf cycEdges v).card : ℚ) else 0 := fun T' v => by
          unfold pdstInFlow
          trans ∑ ep ∈ activeVars I,
              ((if ep.1.2 = v ∧ pairUnion ep.2 = T' then xq xn ep.1 ep.2 else 0) -
               (if ep.1.2 = v ∧ pairUnion ep.2 = T' ∧ ep.1 ∈ cycEdges ∧ ep.2 = mkPair S ∅
                then (1 : ℚ) else 0))
          · refine Finset.sum_congr rfl fun ep hep => ?_
            rw [hxq' ep hep]
            by_cases h1 : ep.1.2 = v ∧ pairUnion ep.2 = T' <;>
              by_cases h2 : ep.1 ∈ cycEdges ∧ ep.2 = mkPair S ∅ <;>
              simp [h1, h2] <;> split_ifs <;> ring
          · rw [Finset.sum_sub_distrib]; congr 1
            by_cases hTS : T' = S
            · subst hTS; simp only [↓reduceIte]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 1
              refine Finset.card_bij (fun ep _ => ep.1) ?_ ?_ ?_
              · intro ep hep
                simp only [Finset.mem_filter] at hep
                exact mem_inEdgesOf.mpr ⟨hep.2.2.2.1, hep.2.1⟩
              · intro ep₁ h₁ ep₂ h₂ heq
                exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.2.2.2.trans
                  (Finset.mem_filter.mp h₂).2.2.2.2.symm)
              · intro e he
                rw [mem_inEdgesOf] at he
                exact ⟨(e, mkPair S ∅), Finset.mem_filter.mpr
                  ⟨(hcyc_prop e he.1).1, he.2, by simp, he.1, rfl⟩, rfl⟩
            · simp only [hTS, ↓reduceIte]
              refine Finset.sum_eq_zero fun ep _ => ?_
              split_ifs with hc
              · exfalso; rw [hc.2.2.2, pairUnion_mkPair, Finset.union_empty] at hc
                exact hTS hc.2.1.symm
              · rfl
        have hout_diff : ∀ T', T'.Nonempty → ∀ v, pdstOutFlow I (xq xn') T' v =
            pdstOutFlow I (xq xn) T' v -
              if T' = S then ((outEdgesOf cycEdges v).card : ℚ) else 0 := fun T' hT'ne v => by
          unfold pdstOutFlow
          trans ∑ ep ∈ activeVars I,
              ((if ep.1.1 = v ∧ T' ∈ ep.2 then xq xn ep.1 ep.2 else 0) -
               (if ep.1.1 = v ∧ T' ∈ ep.2 ∧ ep.1 ∈ cycEdges ∧ ep.2 = mkPair S ∅
                then (1 : ℚ) else 0))
          · refine Finset.sum_congr rfl fun ep hep => ?_
            rw [hxq' ep hep]
            by_cases h1 : ep.1.1 = v ∧ T' ∈ ep.2 <;>
              by_cases h2 : ep.1 ∈ cycEdges ∧ ep.2 = mkPair S ∅ <;>
              simp [h1, h2] <;> split_ifs <;> ring
          · rw [Finset.sum_sub_distrib]; congr 1
            by_cases hTS : T' = S
            · subst hTS; simp only [↓reduceIte]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 1
              refine Finset.card_bij (fun ep _ => ep.1) ?_ ?_ ?_
              · intro ep hep
                simp only [Finset.mem_filter] at hep
                exact mem_outEdgesOf.mpr ⟨hep.2.2.2.1, hep.2.1⟩
              · intro ep₁ h₁ ep₂ h₂ heq
                exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.2.2.2.trans
                  (Finset.mem_filter.mp h₂).2.2.2.2.symm)
              · intro e he
                rw [mem_outEdgesOf] at he
                exact ⟨(e, mkPair S ∅), Finset.mem_filter.mpr
                  ⟨(hcyc_prop e he.1).1, he.2, Finset.mem_insert_self S {∅}, he.1, rfl⟩, rfl⟩
            · simp only [hTS, ↓reduceIte]
              refine Finset.sum_eq_zero fun ep _ => ?_
              split_ifs with hc
              · exfalso
                rw [hc.2.2.2, mkPair, Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc.2.1 with h1 | h2
                · exact hTS h1
                · exact hT'ne.ne_empty h2
              · rfl
        have hno_root : inEdgesOf cycEdges I.r = ∅ := by
          ext e; simp only [mem_inEdgesOf, Finset.notMem_empty, iff_false, not_and]
          intro he hr; exact (hcyc_prop e he).2.2.2 hr
        refine ⟨fun T' h1 h2 v h3 h4 h5 => ?_, fun t ht e he => ?_,
          fun t ht T' h1 h2 h3 => ?_, ?_, fun T' h1 h2 h3 => ?_, fun ep _ => Nat.cast_nonneg _⟩
        · rw [hin_diff, hout_diff T' h2, hfeas.1 T' h1 h2 v h3 h4 h5, hcyc_deg v]
        · have hnotc : e ∉ cycEdges := fun hc =>
            (hcyc_prop e hc).2.2.1 ((mem_outEdgesOf.mp he).2.symm ▸ ht)
          simp only [xq, xn', hnotc, false_and, ↓reduceIte]
          exact hfeas.2.1 t ht e he
        · rw [← hfeas.2.2.1 t ht T' h1 h2 h3]
          refine Finset.sum_congr rfl fun ep _ => ?_
          split_ifs with hc
          · have hnotc : ep.1 ∉ cycEdges := fun hcm =>
              (hcyc_prop ep.1 hcm).2.2.1 (hc.1.symm ▸ ht)
            simp [xq, xn', hnotc]
          · rfl
        · rw [hin_diff, hno_root, Finset.card_empty, Nat.cast_zero, ite_self, sub_zero]
          exact hfeas.2.2.2.1
        · rw [hin_diff, hno_root, Finset.card_empty, Nat.cast_zero, ite_self, sub_zero]
          exact hfeas.2.2.2.2.1 T' h1 h2 h3
      have hobj_le : primalObj I (xq xn') ≤ primalObj I (xq xn) := by
        unfold primalObj
        refine Finset.sum_le_sum fun ep hep => ?_
        rw [hxq' ep hep]
        have hle : xq xn ep.1 ep.2 - (if ep.1 ∈ cycEdges ∧ ep.2 = mkPair S ∅ then 1 else 0) ≤
            xq xn ep.1 ep.2 := by split_ifs <;> linarith
        exact mul_le_mul_of_nonneg_right hle (I.w_nonneg ep.1)
      obtain ⟨A, hA, hle⟩ := ih xn' hsum_lt hfeas'
      exact ⟨A, hA, hle.trans hobj_le⟩

/-- **Theorem 5 (Feldmann & Rai, IPEC 2021, §2):** For any reduced Directed Steiner Tree instance
`I` and rational threshold `W`, `(PDST)` has an integral feasible solution of weight at most `W`
if and only if `I` has a feasible Directed Steiner Tree solution of weight at most `W`. -/
theorem theorem5_pdst_correctness {I : ReducedDSTInstance V} {W : ℚ} :
    (∃ x : PrimalSol V, IsIntegralPDST I x ∧ primalObj I x ≤ W) ↔
      ∃ A : Finset (V × V), IsDSTSubgraph I.toDSTInstance A ∧ dstWeight I.toDSTInstance A ≤ W :=
  ⟨fun ⟨_, hx, hW⟩ => lemma4_pdst_to_dst hx hW,
   fun ⟨_, hA, hW⟩ => let ⟨x, hx, hw⟩ := lemma3_dst_to_pdst hA hW; ⟨x, hx.toIntegral, hw⟩⟩

end PDSTCorrectness

/-! ## Section 4: Degree-3 Preprocessing Reduction (Appendix A, Lemma 13, `[FR21-E9]`) -/

section Degree3Reduction

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Stage-1 vertex type adding a fresh leaf copy for each terminal `t ∈ T` and a fresh root leaf. -/
abbrev Stage1Vert (I : DSTInstance V) : Type := V ⊕ {t : V // t ∈ I.T} ⊕ Unit

/-- Embed an original vertex into `Stage1Vert I`. -/
def s1Orig (I : DSTInstance V) (v : V) : Stage1Vert I := Sum.inl v

/-- Leaf terminal vertex in `Stage1Vert I`. -/
def s1Term (I : DSTInstance V) (t : {t : V // t ∈ I.T}) : Stage1Vert I := Sum.inr (Sum.inl t)

/-- Leaf root vertex in `Stage1Vert I`. -/
def s1Root (I : DSTInstance V) : Stage1Vert I := Sum.inr (Sum.inr ())

/-- Stage-1 terminal set. -/
def s1T (I : DSTInstance V) : Finset (Stage1Vert I) := Finset.univ.image (s1Term I)

/-- Stage-1 directed edge set. -/
def s1Edges (I : DSTInstance V) : Finset (Stage1Vert I × Stage1Vert I) :=
  (I.G.edges.image fun e => (s1Orig I e.1, s1Orig I e.2)) ∪
  ((Finset.univ.image fun t : {t : V // t ∈ I.T} => (s1Term I t, s1Orig I t.1)) ∪
   {(s1Orig I I.r, s1Root I)})

/-- Stage-1 edge weights (original weights on original edges, `0` on leaf attachments). -/
def s1Weight (I : DSTInstance V) (e : Stage1Vert I × Stage1Vert I) : ℚ :=
  match e with
  | (Sum.inl u, Sum.inl v) => I.w (u, v)
  | _ => 0

/-- Stage-1 edges are loopless. -/
theorem s1Edges_loopless (I : DSTInstance V) {e : Stage1Vert I × Stage1Vert I}
    (he : e ∈ s1Edges I) : e.1 ≠ e.2 := by
  simp only [s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at he
  rcases he with ⟨e₀, he₀, rfl⟩ | ⟨t, rfl⟩ | rfl
  · exact fun h => I.G.loopless e₀ he₀ (Sum.inl.inj h)
  · exact fun h => by cases h
  · exact fun h => by cases h

/-- Incident ports `(isOut, e)` at a Stage-1 vertex `v` (`false` = incoming, `true` = outgoing). -/
def s2Ports (I : DSTInstance V) (v : Stage1Vert I) :
    Finset (Bool × (Stage1Vert I × Stage1Vert I)) :=
  (inEdgesOf (s1Edges I) v).image (fun e => (false, e)) ∪
  (outEdgesOf (s1Edges I) v).image (fun e => (true, e))

/-- Cycle length assigned to Stage-1 vertex `v` in Stage 2: `1` for leaves/isolated vertices,
`max 2 |ports(v)|` for Steiner vertices with incident edges. -/
def s2CycleLen (I : DSTInstance V) (v : Stage1Vert I) : ℕ :=
  if v ∈ s1T I ∨ v = s1Root I ∨ (s2Ports I v).card = 0 then 1
  else max 2 (s2Ports I v).card

/-- `s2CycleLen I v` is always strictly positive. -/
theorem s2CycleLen_pos (I : DSTInstance V) (v : Stage1Vert I) : 0 < s2CycleLen I v := by
  unfold s2CycleLen; split_ifs <;> omega

/-- Uniform upper bound on cycle lengths across all Stage-1 vertices. -/
def s2MaxLen (I : DSTInstance V) : ℕ := max 2 (2 * (s1Edges I).card)

/-- Every Stage-1 vertex satisfies `s2CycleLen I v ≤ s2MaxLen I`. -/
theorem s2CycleLen_le_maxLen (I : DSTInstance V) (v : Stage1Vert I) :
    s2CycleLen I v ≤ s2MaxLen I := by
  have hp : (s2Ports I v).card ≤ 2 * (s1Edges I).card := by
    unfold s2Ports
    have h1 : ((inEdgesOf (s1Edges I) v).image (fun e => (false, e))).card ≤ (s1Edges I).card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have h2 : ((outEdgesOf (s1Edges I) v).image (fun e => (true, e))).card ≤ (s1Edges I).card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have hu := Finset.card_union_le
      ((inEdgesOf (s1Edges I) v).image (fun e => (false, e)))
      ((outEdgesOf (s1Edges I) v).image (fun e => (true, e)))
    omega
  unfold s2CycleLen s2MaxLen; split_ifs <;> omega

/-- Vertex type of the degree-3 reduced instance `reducedOfDST I`. -/
abbrev ReducedVert (I : DSTInstance V) : Type :=
  {p : Stage1Vert I × Fin (s2MaxLen I) // p.2.val < s2CycleLen I p.1}

/-- Decidable equality on `ReducedVert I`. -/
instance instDecidableEqReducedVert (I : DSTInstance V) : DecidableEq (ReducedVert I) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- Construct a `ReducedVert I` from Stage-1 vertex `v` and cycle index `k < s2CycleLen I v`. -/
def mkRV (I : DSTInstance V) (v : Stage1Vert I) (k : ℕ) (hk : k < s2CycleLen I v) :
    ReducedVert I :=
  ⟨(v, ⟨k, lt_of_lt_of_le hk (s2CycleLen_le_maxLen I v)⟩), hk⟩

/-- Port index on the cycle of `v` assigned to an incident port `p ∈ s2Ports I v`. -/
noncomputable def s2PortIdx (I : DSTInstance V) (v : Stage1Vert I)
    (p : Bool × (Stage1Vert I × Stage1Vert I)) (hp : p ∈ s2Ports I v) : ℕ :=
  if v ∈ s1T I ∨ v = s1Root I ∨ (s2Ports I v).card = 0 then 0
  else (Fintype.equivFin {q // q ∈ s2Ports I v} ⟨p, hp⟩).val

/-- `s2PortIdx I v p hp` is strictly less than `s2CycleLen I v`. -/
theorem s2PortIdx_lt (I : DSTInstance V) (v : Stage1Vert I)
    (p : Bool × (Stage1Vert I × Stage1Vert I)) (hp : p ∈ s2Ports I v) :
    s2PortIdx I v p hp < s2CycleLen I v := by
  unfold s2PortIdx s2CycleLen
  by_cases h : v ∈ s1T I ∨ v = s1Root I ∨ (s2Ports I v).card = 0
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    have hlt : (Fintype.equivFin {q // q ∈ s2Ports I v} ⟨p, hp⟩).val < (s2Ports I v).card := by
      simpa [Fintype.card_coe] using (Fintype.equivFin {q // q ∈ s2Ports I v} ⟨p, hp⟩).isLt
    exact lt_of_lt_of_le hlt (le_max_right 2 _)

/-- For any Steiner vertex `v ∉ s1T I ∪ {s1Root I}`, `s2PortIdx` is injective across all ports. -/
theorem s2PortIdx_inj (I : DSTInstance V) {v : Stage1Vert I}
    (hvT : v ∉ s1T I) (hvr : v ≠ s1Root I)
    {p₁ p₂ : Bool × (Stage1Vert I × Stage1Vert I)} (h₁ : p₁ ∈ s2Ports I v) (h₂ : p₂ ∈ s2Ports I v)
    (heq : s2PortIdx I v p₁ h₁ = s2PortIdx I v p₂ h₂) : p₁ = p₂ := by
  have hpos : (s2Ports I v).card ≠ 0 := (Finset.card_pos.mpr ⟨p₁, h₁⟩).ne'
  have hcond : ¬ (v ∈ s1T I ∨ v = s1Root I ∨ (s2Ports I v).card = 0) := by tauto
  simp only [s2PortIdx, hcond, ↓reduceIte] at heq
  exact congrArg Subtype.val ((Fintype.equivFin {q // q ∈ s2Ports I v}).injective (Fin.ext heq))

/-- Lifting a Stage-1 edge `e ∈ s1Edges I` to its unique pair of port vertices in `ReducedVert I`. -/
noncomputable def s2LiftEdge (I : DSTInstance V) (e : Stage1Vert I × Stage1Vert I)
    (he : e ∈ s1Edges I) : ReducedVert I × ReducedVert I :=
  (mkRV I e.1 (s2PortIdx I e.1 (true, e)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, mem_outEdgesOf.mpr ⟨he, rfl⟩, rfl⟩)))
      (s2PortIdx_lt I e.1 _ _),
   mkRV I e.2 (s2PortIdx I e.2 (false, e)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, mem_inEdgesOf.mpr ⟨he, rfl⟩, rfl⟩)))
      (s2PortIdx_lt I e.2 _ _))

/-- Lifted Stage-1 edges in `ReducedVert I`. -/
noncomputable def s2LiftedEdges (I : DSTInstance V) : Finset (ReducedVert I × ReducedVert I) :=
  (s1Edges I).attach.image fun e => s2LiftEdge I e.1 e.2

/-- Next vertex along the directed cycle `C_v`. -/
def cycleNextRV (I : DSTInstance V) (x : ReducedVert I) : ReducedVert I :=
  mkRV I x.1.1 ((x.1.2.val + 1) % s2CycleLen I x.1.1) (Nat.mod_lt _ (s2CycleLen_pos I x.1.1))

/-- Zero-weight directed cycle edges `C_v` for all expanded Steiner vertices (`2 ≤ s2CycleLen`). -/
def s2CycleEdges (I : DSTInstance V) : Finset (ReducedVert I × ReducedVert I) :=
  (Finset.univ.filter fun x : ReducedVert I => 2 ≤ s2CycleLen I x.1.1).image
    fun x => (x, cycleNextRV I x)

/-- Full edge set of the Stage-2 degree-3 reduced graph. -/
noncomputable def s2Edges (I : DSTInstance V) : Finset (ReducedVert I × ReducedVert I) :=
  s2LiftedEdges I ∪ s2CycleEdges I

/-- Edge weights of the Stage-2 graph (`0` on cycle edges, `s1Weight` on lifted edges). -/
def s2Weight (I : DSTInstance V) (e : ReducedVert I × ReducedVert I) : ℚ :=
  if e.1.1.1 = e.2.1.1 then 0 else s1Weight I (e.1.1.1, e.2.1.1)

/-- Lifted edges connect distinct Stage-1 vertices. -/
theorem s2Lifted_fst_ne_snd (I : DSTInstance V) {e : ReducedVert I × ReducedVert I}
    (he : e ∈ s2LiftedEdges I) : e.1.1.1 ≠ e.2.1.1 := by
  obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp he
  exact s1Edges_loopless I he₁

/-- Cycle edges stay inside one Stage-1 vertex and are loopless. -/
theorem s2Cycle_props (I : DSTInstance V) {e : ReducedVert I × ReducedVert I}
    (he : e ∈ s2CycleEdges I) : e.1.1.1 = e.2.1.1 ∧ e.1 ≠ e.2 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
  have h2 : 2 ≤ s2CycleLen I x.1.1 := (Finset.mem_filter.mp hx).2
  refine ⟨rfl, fun heq => ?_⟩
  have hval : x.1.2.val = (x.1.2.val + 1) % s2CycleLen I x.1.1 :=
    congrArg (fun y : ReducedVert I => y.1.2.val) heq
  by_cases hlast : x.1.2.val + 1 < s2CycleLen I x.1.1
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · have htop : x.1.2.val + 1 = s2CycleLen I x.1.1 := by have := x.2; omega
    rw [htop, Nat.mod_self] at hval; omega

/-- Any two vertices on the same cycle `C_v` are mutually reachable in `s2CycleEdges I`. -/
theorem cycle_reachable (I : DSTInstance V) (x y : ReducedVert I) (hsame : x.1.1 = y.1.1) :
    Reachable (s2CycleEdges I) x y := by
  by_cases h2 : 2 ≤ s2CycleLen I x.1.1
  · suffices h : ∀ k (a : ReducedVert I), a.1.1 = x.1.1 →
        Reachable (s2CycleEdges I) a
          (mkRV I a.1.1 ((a.1.2.val + k) % s2CycleLen I a.1.1)
            (Nat.mod_lt _ (s2CycleLen_pos I a.1.1))) from by
      let m := s2CycleLen I x.1.1
      let d := (y.1.2.val + m - x.1.2.val) % m
      have hmod : (x.1.2.val + d) % m = y.1.2.val := by
        have hx := x.2
        have hy : y.1.2.val < m := by dsimp only [m]; rw [hsame]; exact y.2
        dsimp only [d]; rw [Nat.add_mod_mod]
        have heq : x.1.2.val + (y.1.2.val + m - x.1.2.val) = y.1.2.val + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      have hy_eq : mkRV I x.1.1 ((x.1.2.val + d) % m) (Nat.mod_lt _ (s2CycleLen_pos I x.1.1)) =
          y := Subtype.ext (Prod.ext hsame (Fin.ext hmod))
      exact hy_eq ▸ h d x rfl
    intro k
    induction k with
    | zero =>
      intro a _
      have heq : mkRV I a.1.1 ((a.1.2.val + 0) % s2CycleLen I a.1.1)
          (Nat.mod_lt _ (s2CycleLen_pos I a.1.1)) = a :=
        Subtype.ext (Prod.ext rfl (Fin.ext (by simp [mkRV, Nat.mod_eq_of_lt a.2])))
      rw [heq]; exact Reachable.refl a
    | succ k ih =>
      intro a ha
      have hstep : (a, cycleNextRV I a) ∈ s2CycleEdges I :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ h2⟩, rfl⟩
      have hnext := ih (cycleNextRV I a) ha
      have hmod : ((a.1.2.val + 1) % s2CycleLen I a.1.1 + k) % s2CycleLen I a.1.1 =
          (a.1.2.val + (k + 1)) % s2CycleLen I a.1.1 := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
      have hfin : mkRV I (cycleNextRV I a).1.1
            (((cycleNextRV I a).1.2.val + k) % s2CycleLen I (cycleNextRV I a).1.1)
            (Nat.mod_lt _ (s2CycleLen_pos I _)) =
          mkRV I a.1.1 ((a.1.2.val + (k + 1)) % s2CycleLen I a.1.1)
            (Nat.mod_lt _ (s2CycleLen_pos I a.1.1)) :=
        Subtype.ext (Prod.ext rfl (Fin.ext hmod))
      exact (Reachable.edge hstep).trans (hfin ▸ hnext)
  · have h1 : s2CycleLen I x.1.1 = 1 := by have := s2CycleLen_pos I x.1.1; omega
    have hxy : x = y := Subtype.ext (Prod.ext hsame (Fin.ext (by
      have hx := x.2; have hy : y.1.2.val < s2CycleLen I x.1.1 := hsame ▸ y.2; omega)))
    subst hxy; exact Reachable.refl _

/-- Terminal set of `reducedOfDST I`. -/
def s2T (I : DSTInstance V) : Finset (ReducedVert I) :=
  Finset.univ.image fun t : {t : V // t ∈ I.T} => mkRV I (s1Term I t) 0 (s2CycleLen_pos I _)

/-- Root vertex of `reducedOfDST I`. -/
def s2Root (I : DSTInstance V) : ReducedVert I := mkRV I (s1Root I) 0 (s2CycleLen_pos I _)

/-- Exact cardinality of `ReducedVert I`: `∑ v, s2CycleLen I v`. -/
theorem card_reducedVert (I : DSTInstance V) :
    Fintype.card (ReducedVert I) = ∑ v : Stage1Vert I, s2CycleLen I v := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun x : ReducedVert I => x.1.1)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hbij : (Finset.univ.filter fun x : ReducedVert I => x.1.1 = v).card =
      (Finset.range (s2CycleLen I v)).card := by
    refine Finset.card_bij (fun x _ => x.1.2.val) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_range.mpr ((Finset.mem_filter.mp hx).2 ▸ x.2)
    · intro x₁ h₁ x₂ h₂ heq
      exact Subtype.ext (Prod.ext
        ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) (Fin.ext heq))
    · intro k hk
      exact ⟨mkRV I v k (Finset.mem_range.mp hk), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        rfl⟩
  rw [hbij, Finset.card_range]

/-- The polynomial-size degree-3 reduced Directed Steiner Tree instance (Appendix A, Lemma 13). -/
noncomputable def reducedOfDST (I : DSTInstance V) : ReducedDSTInstance (ReducedVert I) where
  G :=
    { edges := s2Edges I
      loopless := fun e he => by
        rcases Finset.mem_union.mp he with hl | hc
        · exact fun h => s2Lifted_fst_ne_snd I hl (congrArg (fun x => x.1.1) h)
        · exact (s2Cycle_props I hc).2 }
  T := s2T I
  r := s2Root I
  w := s2Weight I
  T_nonempty := by
    obtain ⟨t, ht⟩ := I.T_nonempty
    exact ⟨mkRV I (s1Term I ⟨t, ht⟩) 0 (s2CycleLen_pos I _),
      Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩⟩
  r_not_mem_T := by
    simp only [s2T, s2Root, mkRV, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro t h; cases congrArg (fun x : ReducedVert I => x.1.1) h
  w_nonneg := fun e => by
    unfold s2Weight; split_ifs
    · exact le_rfl
    · unfold s1Weight
      cases e.1.1.1 <;> cases e.2.1.1 <;> first | exact I.w_nonneg _ | exact le_rfl
  term_inDeg := fun x hx => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    have h0 : inEdgesOf (s2Edges I) (mkRV I (s1Term I t) 0 (s2CycleLen_pos I _)) = ∅ := by
      ext e; simp only [mem_inEdgesOf, Finset.notMem_empty, iff_false, not_and]
      intro he h2
      rcases Finset.mem_union.mp he with hl | hc
      · obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hl
        have hf : e₁.2 = s1Term I t := congrArg (fun y : ReducedVert I => y.1.1) h2
        simp only [s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at he₁
        rcases he₁ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hf
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        have hy1 : y.1.1 = s1Term I t := congrArg (fun z : ReducedVert I => z.1.1) h2
        have hlen : s2CycleLen I (s1Term I t) = 1 := by simp [s2CycleLen, s1T]
        have h2le : 2 ≤ s2CycleLen I y.1.1 := (Finset.mem_filter.mp hy).2
        rw [hy1, hlen] at h2le; omega
    simp [DiGraph.inDeg, DiGraph.inEdges, h0]
  term_outDeg := fun x hx => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    have he1 : (s1Term I t, s1Orig I t.1) ∈ s1Edges I :=
      Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    have hset : outEdgesOf (s2Edges I) (mkRV I (s1Term I t) 0 (s2CycleLen_pos I _)) =
        {s2LiftEdge I (s1Term I t, s1Orig I t.1) he1} := by
      ext e; simp only [mem_outEdgesOf, Finset.mem_singleton]
      constructor
      · rintro ⟨he, h1⟩
        rcases Finset.mem_union.mp he with hl | hc
        · obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hl
          have hf : e₁.1 = s1Term I t := congrArg (fun y : ReducedVert I => y.1.1) h1
          have he₁_eq : e₁ = (s1Term I t, s1Orig I t.1) := by
            simp only [s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_singleton] at he₁
            rcases he₁ with ⟨_, _, rfl⟩ | ⟨t', rfl⟩ | rfl
            · cases hf
            · have htt : t' = t := Sum.inl.inj (Sum.inr.inj hf); subst htt; rfl
            · cases hf
          subst he₁_eq; rfl
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
          have hy1 : y.1.1 = s1Term I t := congrArg (fun z : ReducedVert I => z.1.1) h1
          have hlen : s2CycleLen I (s1Term I t) = 1 := by simp [s2CycleLen, s1T]
          have h2le : 2 ≤ s2CycleLen I y.1.1 := (Finset.mem_filter.mp hy).2
          rw [hy1, hlen] at h2le; omega
      · rintro rfl
        refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨_, he1⟩, Finset.mem_attach _ _, rfl⟩),
          Subtype.ext (Prod.ext rfl (Fin.ext ?_))⟩
        have hlen : s2CycleLen I (s1Term I t) = 1 := by simp [s2CycleLen, s1T]
        have hlt := s2PortIdx_lt I (s1Term I t) (true, (s1Term I t, s1Orig I t.1))
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, mem_outEdgesOf.mpr ⟨he1, rfl⟩, rfl⟩))
        change s2PortIdx I (s1Term I t) _ _ = 0; omega
    simp [DiGraph.outDeg, DiGraph.outEdges, hset]
  root_inDeg := by
    have he1 : (s1Orig I I.r, s1Root I) ∈ s1Edges I :=
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have hset : inEdgesOf (s2Edges I) (s2Root I) = {s2LiftEdge I (s1Orig I I.r, s1Root I) he1} := by
      ext e; simp only [mem_inEdgesOf, Finset.mem_singleton]
      constructor
      · rintro ⟨he, h2⟩
        rcases Finset.mem_union.mp he with hl | hc
        · obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hl
          have hf : e₁.2 = s1Root I := congrArg (fun y : ReducedVert I => y.1.1) h2
          have he₁_eq : e₁ = (s1Orig I I.r, s1Root I) := by
            simp only [s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_singleton] at he₁
            rcases he₁ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl
            · cases hf
            · cases hf
            · rfl
          subst he₁_eq; rfl
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
          have hy1 : y.1.1 = s1Root I := congrArg (fun z : ReducedVert I => z.1.1) h2
          have hlen : s2CycleLen I (s1Root I) = 1 := by simp [s2CycleLen]
          have h2le : 2 ≤ s2CycleLen I y.1.1 := (Finset.mem_filter.mp hy).2
          rw [hy1, hlen] at h2le; omega
      · rintro rfl
        refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨_, he1⟩, Finset.mem_attach _ _, rfl⟩),
          Subtype.ext (Prod.ext rfl (Fin.ext ?_))⟩
        have hlen : s2CycleLen I (s1Root I) = 1 := by simp [s2CycleLen]
        have hlt := s2PortIdx_lt I (s1Root I) (false, (s1Orig I I.r, s1Root I))
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, mem_inEdgesOf.mpr ⟨he1, rfl⟩, rfl⟩))
        change s2PortIdx I (s1Root I) _ _ = 0; omega
    simp [DiGraph.inDeg, DiGraph.inEdges, hset]
  root_outDeg := by
    have h0 : outEdgesOf (s2Edges I) (s2Root I) = ∅ := by
      ext e; simp only [mem_outEdgesOf, Finset.notMem_empty, iff_false, not_and]
      intro he h1
      rcases Finset.mem_union.mp he with hl | hc
      · obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hl
        have hf : e₁.1 = s1Root I := congrArg (fun y : ReducedVert I => y.1.1) h1
        simp only [s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at he₁
        rcases he₁ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hf
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        have hy1 : y.1.1 = s1Root I := congrArg (fun z : ReducedVert I => z.1.1) h1
        have hlen : s2CycleLen I (s1Root I) = 1 := by simp [s2CycleLen]
        have h2le : 2 ≤ s2CycleLen I y.1.1 := (Finset.mem_filter.mp hy).2
        rw [hy1, hlen] at h2le; omega
    simp [DiGraph.outDeg, DiGraph.outEdges, h0]
  steiner_deg := fun x hxT hxr => by
    have hvT : x.1.1 ∉ s1T I := fun hv => by
      obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hv
      have hlen : s2CycleLen I (s1Term I t) = 1 := by simp [s2CycleLen, s1T]
      have hx_eq : x = mkRV I (s1Term I t) 0 (s2CycleLen_pos I _) :=
        Subtype.ext (Prod.ext heq.symm (Fin.ext (by
          have := x.2; rw [← heq, hlen] at this; change x.1.2.val = 0; omega)))
      exact hxT (hx_eq ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    have hvr : x.1.1 ≠ s1Root I := fun hv => by
      have hlen : s2CycleLen I (s1Root I) = 1 := by simp [s2CycleLen]
      have hx_eq : x = s2Root I :=
        Subtype.ext (Prod.ext hv (Fin.ext (by
          have := x.2; rw [hv, hlen] at this; change x.1.2.val = 0; omega)))
      exact hxr hx_eq
    have hcyc_out : (outEdgesOf (s2CycleEdges I) x).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ h₁ e₂ h₂
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (mem_outEdgesOf.mp h₁).1
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (mem_outEdgesOf.mp h₂).1
      have hx1 : x₁ = x := (mem_outEdgesOf.mp h₁).2
      have hx2 : x₂ = x := (mem_outEdgesOf.mp h₂).2
      rw [hx1, hx2]
    have hcyc_in : (inEdgesOf (s2CycleEdges I) x).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ h₁ e₂ h₂
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (mem_inEdgesOf.mp h₁).1
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (mem_inEdgesOf.mp h₂).1
      have hv1 : x₁.1.1 = x.1.1 := by
        simpa [cycleNextRV, mkRV] using
          congrArg (fun y : ReducedVert I => y.1.1) (mem_inEdgesOf.mp h₁).2
      have hv2 : x₂.1.1 = x.1.1 := by
        simpa [cycleNextRV, mkRV] using
          congrArg (fun y : ReducedVert I => y.1.1) (mem_inEdgesOf.mp h₂).2
      have hk1 : (x₁.1.2.val + 1) % s2CycleLen I x₁.1.1 = x.1.2.val :=
        congrArg (fun y : ReducedVert I => y.1.2.val) (mem_inEdgesOf.mp h₁).2
      have hk2 : (x₂.1.2.val + 1) % s2CycleLen I x₂.1.1 = x.1.2.val :=
        congrArg (fun y : ReducedVert I => y.1.2.val) (mem_inEdgesOf.mp h₂).2
      rw [hv1] at hk1; rw [hv2] at hk2
      have hlt1 : x₁.1.2.val < s2CycleLen I x.1.1 := hv1 ▸ x₁.2
      have hlt2 : x₂.1.2.val < s2CycleLen I x.1.1 := hv2 ▸ x₂.2
      have heq_val : x₁.1.2.val = x₂.1.2.val := by
        have h12 := hk1.trans hk2.symm
        by_cases c1 : x₁.1.2.val + 1 < s2CycleLen I x.1.1 <;>
          by_cases c2 : x₂.1.2.val + 1 < s2CycleLen I x.1.1
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h12; omega
        · have ht2 : x₂.1.2.val + 1 = s2CycleLen I x.1.1 := by omega
          rw [Nat.mod_eq_of_lt c1, ht2, Nat.mod_self] at h12; omega
        · have ht1 : x₁.1.2.val + 1 = s2CycleLen I x.1.1 := by omega
          rw [ht1, Nat.mod_self, Nat.mod_eq_of_lt c2] at h12; omega
        · omega
      have hx12 : x₁ = x₂ := Subtype.ext (Prod.ext (hv1.trans hv2.symm) (Fin.ext heq_val))
      subst hx12; rfl
    have hlift_sum : (inEdgesOf (s2LiftedEdges I) x).card +
        (outEdgesOf (s2LiftedEdges I) x).card ≤ 1 := by
      have hdisj : Disjoint (inEdgesOf (s2LiftedEdges I) x) (outEdgesOf (s2LiftedEdges I) x) := by
        rw [Finset.disjoint_left]
        intro e hin hout
        exact s2Lifted_fst_ne_snd I (mem_inEdgesOf.mp hin).1
          (congrArg (fun y : ReducedVert I => y.1.1)
            ((mem_outEdgesOf.mp hout).2.trans (mem_inEdgesOf.mp hin).2.symm))
      rw [← Finset.card_union_of_disjoint hdisj, Finset.card_le_one]
      intro e₁ h₁ e₂ h₂
      have getPort : ∀ e ∈ inEdgesOf (s2LiftedEdges I) x ∪ outEdgesOf (s2LiftedEdges I) x,
          ∃ (b : Bool) (e₀ : Stage1Vert I × Stage1Vert I) (he₀ : e₀ ∈ s1Edges I)
            (hp : (b, e₀) ∈ s2Ports I x.1.1),
            e = s2LiftEdge I e₀ he₀ ∧ s2PortIdx I x.1.1 (b, e₀) hp = x.1.2.val := by
        intro e he
        rcases Finset.mem_union.mp he with hin | hout
        · obtain ⟨⟨e₀, he₀⟩, _, rfl⟩ := Finset.mem_image.mp (mem_inEdgesOf.mp hin).1
          have h2 := (mem_inEdgesOf.mp hin).2
          have hv0 : e₀.2 = x.1.1 := congrArg (fun y : ReducedVert I => y.1.1) h2
          have hk0 : s2PortIdx I e₀.2 (false, e₀) _ = x.1.2.val :=
            congrArg (fun y : ReducedVert I => y.1.2.val) h2
          refine ⟨false, e₀, he₀,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e₀, mem_inEdgesOf.mpr ⟨he₀, hv0⟩, rfl⟩),
            rfl, ?_⟩
          rcases e₀ with ⟨a, b⟩; dsimp only at hv0 hk0 ⊢; subst hv0; exact hk0
        · obtain ⟨⟨e₀, he₀⟩, _, rfl⟩ := Finset.mem_image.mp (mem_outEdgesOf.mp hout).1
          have h1 := (mem_outEdgesOf.mp hout).2
          have hv0 : e₀.1 = x.1.1 := congrArg (fun y : ReducedVert I => y.1.1) h1
          have hk0 : s2PortIdx I e₀.1 (true, e₀) _ = x.1.2.val :=
            congrArg (fun y : ReducedVert I => y.1.2.val) h1
          refine ⟨true, e₀, he₀,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₀, mem_outEdgesOf.mpr ⟨he₀, hv0⟩, rfl⟩),
            rfl, ?_⟩
          rcases e₀ with ⟨a, b⟩; dsimp only at hv0 hk0 ⊢; subst hv0; exact hk0
      obtain ⟨b₁, e₀₁, he₀₁, hp₁, rfl, hi₁⟩ := getPort e₁ h₁
      obtain ⟨b₂, e₀₂, he₀₂, hp₂, rfl, hi₂⟩ := getPort e₂ h₂
      have hpeq := s2PortIdx_inj I hvT hvr hp₁ hp₂ (hi₁.trans hi₂.symm)
      have heeq : e₀₁ = e₀₂ := congrArg Prod.snd hpeq
      subst heeq; rfl
    have hin_le : (inEdgesOf (s2Edges I) x).card ≤
        (inEdgesOf (s2LiftedEdges I) x).card + (inEdgesOf (s2CycleEdges I) x).card := by
      calc (inEdgesOf (s2Edges I) x).card
          = (inEdgesOf (s2LiftedEdges I) x ∪ inEdgesOf (s2CycleEdges I) x).card := by
            congr 1; ext e; simp [s2Edges, inEdgesOf]; tauto
        _ ≤ _ := Finset.card_union_le _ _
    have hout_le : (outEdgesOf (s2Edges I) x).card ≤
        (outEdgesOf (s2LiftedEdges I) x).card + (outEdgesOf (s2CycleEdges I) x).card := by
      calc (outEdgesOf (s2Edges I) x).card
          = (outEdgesOf (s2LiftedEdges I) x ∪ outEdgesOf (s2CycleEdges I) x).card := by
            congr 1; ext e; simp [s2Edges, outEdgesOf]; tauto
        _ ≤ _ := Finset.card_union_le _ _
    unfold DiGraph.inDeg DiGraph.outDeg DiGraph.inEdges DiGraph.outEdges
    dsimp only; omega

/-- **Appendix A, Lemma 13 (Feldmann & Rai, IPEC 2021, `[FR21-E9]`):** Any Directed Steiner Tree
instance `I` reduces to a `ReducedDSTInstance` (`reducedOfDST I`) preserving terminal count and
minimum-weight feasibility (`weight ≤ W`) with linear `O(|V| + |E|)` vertex and edge counts. -/
theorem lemma13_degree3_reduction (I : DSTInstance V) (W : ℚ) :
    ((∃ A : Finset (V × V), IsDSTSubgraph I A ∧ dstWeight I A ≤ W) ↔
      ∃ A' : Finset (ReducedVert I × ReducedVert I),
        IsDSTSubgraph (reducedOfDST I).toDSTInstance A' ∧
        dstWeight (reducedOfDST I).toDSTInstance A' ≤ W) ∧
    (reducedOfDST I).T.card = I.T.card ∧
    Fintype.card (ReducedVert I) ≤
      2 * (Fintype.card V + I.T.card + 1) + 2 * (I.G.edges.card + I.T.card + 1) ∧
    (reducedOfDST I).G.edges.card ≤
      (I.G.edges.card + I.T.card + 1) + Fintype.card (ReducedVert I) := by
  have hTcard : (reducedOfDST I).T.card = I.T.card := by
    change (s2T I).card = I.T.card
    unfold s2T
    rw [Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ h; exact Sum.inl.inj (Sum.inr.inj (congrArg (fun x : ReducedVert I => x.1.1) h))
  have hs1V : Fintype.card (Stage1Vert I) = Fintype.card V + I.T.card + 1 := by
    simp [Stage1Vert, add_assoc]
  have hs1E : (s1Edges I).card ≤ I.G.edges.card + I.T.card + 1 := by
    unfold s1Edges
    calc ((I.G.edges.image fun e => (s1Orig I e.1, s1Orig I e.2)) ∪
          ((Finset.univ.image fun t : {t : V // t ∈ I.T} => (s1Term I t, s1Orig I t.1)) ∪
           {(s1Orig I I.r, s1Root I)})).card
        ≤ (I.G.edges.image fun e => (s1Orig I e.1, s1Orig I e.2)).card +
          ((Finset.univ.image fun t : {t : V // t ∈ I.T} => (s1Term I t, s1Orig I t.1)).card +
           ({(s1Orig I I.r, s1Root I)} : Finset _).card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ I.G.edges.card + (I.T.card + 1) := by
          have h1 := Finset.card_image_le (s := I.G.edges)
            (f := fun e => (s1Orig I e.1, s1Orig I e.2))
          have h2 : (Finset.univ.image fun t : {t : V // t ∈ I.T} =>
              (s1Term I t, s1Orig I t.1)).card ≤ I.T.card := by
            calc _ ≤ (Finset.univ : Finset {t : V // t ∈ I.T}).card := Finset.card_image_le
              _ = I.T.card := by simp
          simp only [Finset.card_singleton]; omega
      _ = I.G.edges.card + I.T.card + 1 := by omega
  have hVbound : Fintype.card (ReducedVert I) ≤
      2 * (Fintype.card V + I.T.card + 1) + 2 * (I.G.edges.card + I.T.card + 1) := by
    rw [card_reducedVert]
    have hpt : ∀ v : Stage1Vert I,
        s2CycleLen I v ≤ 2 + (inEdgesOf (s1Edges I) v).card + (outEdgesOf (s1Edges I) v).card := by
      intro v
      have hp : (s2Ports I v).card ≤
          (inEdgesOf (s1Edges I) v).card + (outEdgesOf (s1Edges I) v).card := by
        unfold s2Ports
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      unfold s2CycleLen; split_ifs <;> omega
    have hsum_in : ∑ v : Stage1Vert I, (inEdgesOf (s1Edges I) v).card = (s1Edges I).card := by
      simpa [inEdgesOf] using (Finset.card_eq_sum_card_fiberwise
        (f := fun e : Stage1Vert I × Stage1Vert I => e.2)
        (s := s1Edges I) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hsum_out : ∑ v : Stage1Vert I, (outEdgesOf (s1Edges I) v).card = (s1Edges I).card := by
      simpa [outEdgesOf] using (Finset.card_eq_sum_card_fiberwise
        (f := fun e : Stage1Vert I × Stage1Vert I => e.1)
        (s := s1Edges I) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hle : ∑ v : Stage1Vert I, s2CycleLen I v ≤
        ∑ v : Stage1Vert I,
          (2 + (inEdgesOf (s1Edges I) v).card + (outEdgesOf (s1Edges I) v).card) :=
      Finset.sum_le_sum fun v _ => hpt v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
      hsum_in, hsum_out, hs1V] at hle
    omega
  have hEbound : (reducedOfDST I).G.edges.card ≤
      (I.G.edges.card + I.T.card + 1) + Fintype.card (ReducedVert I) := by
    change (s2LiftedEdges I ∪ s2CycleEdges I).card ≤ _
    have h1 : (s2LiftedEdges I).card ≤ (s1Edges I).card := by
      calc (s2LiftedEdges I).card ≤ (s1Edges I).attach.card := Finset.card_image_le
        _ = (s1Edges I).card := Finset.card_attach
    have h2 : (s2CycleEdges I).card ≤ Fintype.card (ReducedVert I) := by
      calc (s2CycleEdges I).card ≤ (Finset.univ.filter fun x : ReducedVert I =>
              2 ≤ s2CycleLen I x.1.1).card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (ReducedVert I)).card := Finset.card_filter_le _ _
        _ = Fintype.card (ReducedVert I) := Finset.card_univ
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h1.trans hs1E) h2)
  refine ⟨⟨?_, ?_⟩, hTcard, hVbound, hEbound⟩
  · -- Forward direction: lift `A` to Stage 2 + all zero-weight cycle edges.
    rintro ⟨A, ⟨hAG, hAreach⟩, hAW⟩
    let A1 : Finset (Stage1Vert I × Stage1Vert I) :=
      (A.image fun e => (s1Orig I e.1, s1Orig I e.2)) ∪
      ((Finset.univ.image fun t : {t : V // t ∈ I.T} => (s1Term I t, s1Orig I t.1)) ∪
       {(s1Orig I I.r, s1Root I)})
    have hA1_sub : A1 ⊆ s1Edges I := by
      intro e he
      simp only [A1, s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at he ⊢
      rcases he with ⟨e₀, he₀, rfl⟩ | h
      · exact Or.inl ⟨e₀, hAG he₀, rfl⟩
      · exact Or.inr h
    let A2 : Finset (ReducedVert I × ReducedVert I) :=
      A1.attach.image (fun e => s2LiftEdge I e.1 (hA1_sub e.2)) ∪ s2CycleEdges I
    refine ⟨A2, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with hl | hc
      · obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨e₁, hA1_sub he₁⟩, Finset.mem_attach _ _, rfl⟩)
      · exact Finset.mem_union_right _ hc
    · intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      have hwalk1 : Reachable A1 (s1Term I t) (s1Root I) := by
        obtain ⟨p, hp⟩ := hAreach t.1 t.2
        have hlift : ∀ {u v : V} {q : List (V × V)}, IsWalk A u v q →
            Reachable A1 (s1Orig I u) (s1Orig I v) := by
          intro u v q hq
          induction hq with
          | nil _ => exact Reachable.refl _
          | @cons a b _ _ he _ ih =>
            exact (Reachable.edge (E := A1) (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(a, b), he, rfl⟩))).trans ih
        have hfirst : (s1Term I t, s1Orig I t.1) ∈ A1 :=
          Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
        have hlast : (s1Orig I I.r, s1Root I) ∈ A1 :=
          Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        exact (Reachable.edge hfirst).trans ((hlift hp).trans (Reachable.edge hlast))
      obtain ⟨p1, hp1⟩ := hwalk1
      have hlift2 : ∀ {u v : Stage1Vert I} {p : List (Stage1Vert I × Stage1Vert I)},
          IsWalk A1 u v p → ∀ (xu xv : ReducedVert I), xu.1.1 = u → xv.1.1 = v →
            Reachable A2 xu xv := by
        intro u v p hp
        induction hp with
        | nil _ =>
          intro xu xv hu hv
          exact (cycle_reachable I xu xv (hu.trans hv.symm)).mono Finset.subset_union_right
        | @cons a b c r he _ ih =>
          intro xa xc ha hc
          let e2 := s2LiftEdge I (a, b) (hA1_sub he)
          have he2A : e2 ∈ A2 := Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨(a, b), he⟩, Finset.mem_attach _ _, rfl⟩)
          exact ((cycle_reachable I xa e2.1 ha).mono Finset.subset_union_right).trans
            ((Reachable.edge he2A).trans (ih e2.2 xc rfl hc))
      exact hlift2 hp1 _ _ rfl rfl
    · have hdisj : Disjoint (A1.attach.image fun e => s2LiftEdge I e.1 (hA1_sub e.2))
          (s2CycleEdges I) := by
        rw [Finset.disjoint_left]
        intro e hl hc
        obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hl
        exact s1Edges_loopless I (hA1_sub he₁) (s2Cycle_props I hc).1
      change ∑ e ∈ A2, s2Weight I e ≤ W
      rw [Finset.sum_union hdisj]
      have hcyc0 : ∑ e ∈ s2CycleEdges I, s2Weight I e = 0 :=
        Finset.sum_eq_zero fun e he => by simp [s2Weight, (s2Cycle_props I he).1]
      rw [hcyc0, add_zero]
      have hinj_lift : ∀ (x y : {e // e ∈ A1}),
          s2LiftEdge I x.1 (hA1_sub x.2) = s2LiftEdge I y.1 (hA1_sub y.2) → x = y := fun x y h =>
        Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) h) (congrArg (fun p => p.2.1.1) h))
      rw [Finset.sum_image (fun x _ y _ h => hinj_lift x y h)]
      have hsum_le : ∑ e ∈ A1.attach, s2Weight I (s2LiftEdge I e.1 (hA1_sub e.2)) =
          ∑ e ∈ A1, s1Weight I e := by
        trans ∑ e ∈ A1.attach, s1Weight I e.1
        · exact Finset.sum_congr rfl fun e _ => by
            simp [s2Weight, s2LiftEdge, mkRV, s1Edges_loopless I (hA1_sub e.2)]
        · exact Finset.sum_attach A1 (s1Weight I)
      rw [hsum_le]
      have hA1w : ∑ e ∈ A1, s1Weight I e ≤ dstWeight I A := by
        have hsub_disj : Disjoint (A.image fun e => (s1Orig I e.1, s1Orig I e.2))
            ((Finset.univ.image fun t : {t : V // t ∈ I.T} => (s1Term I t, s1Orig I t.1)) ∪
             {(s1Orig I I.r, s1Root I)}) := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton] at h2
          rcases h2 with ⟨_, h⟩ | h
          · cases congrArg Prod.fst h
          · cases congrArg Prod.snd h
        rw [Finset.sum_union hsub_disj]
        have hzero : ∑ e ∈ (Finset.univ.image fun t : {t : V // t ∈ I.T} =>
            (s1Term I t, s1Orig I t.1)) ∪ {(s1Orig I I.r, s1Root I)}, s1Weight I e = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton] at he
          rcases he with ⟨_, rfl⟩ | rfl <;> rfl
        rw [hzero, add_zero, Finset.sum_image]
        · exact le_rfl
        · intro e₁ _ e₂ _ h; exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
            (Sum.inl.inj (congrArg Prod.snd h))
      linarith
  · -- Backward direction: project `A'` back to `I.G.edges`.
    rintro ⟨A', ⟨hA'E, hA'reach⟩, hA'W⟩
    let A : Finset (V × V) := I.G.edges.filter fun e =>
      ∃ e' ∈ A', e'.1.1.1 = s1Orig I e.1 ∧ e'.2.1.1 = s1Orig I e.2
    refine ⟨A, ⟨Finset.filter_subset _ _, fun t ht => ?_⟩, ?_⟩
    · have ht' : mkRV I (s1Term I ⟨t, ht⟩) 0 (s2CycleLen_pos I _) ∈ s2T I :=
        Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨p', hp'⟩ := hA'reach _ ht'
      let A1 : Finset (Stage1Vert I × Stage1Vert I) :=
        (A'.filter fun e' => e'.1.1.1 ≠ e'.2.1.1).image fun e' => (e'.1.1.1, e'.2.1.1)
      have hA1_sub : A1 ⊆ s1Edges I := by
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        rcases Finset.mem_union.mp (hA'E (Finset.mem_filter.mp he').1) with hl | hc
        · obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hl; exact he₁
        · exact absurd (s2Cycle_props I hc).1 (Finset.mem_filter.mp he').2
      have hproj : ∀ {x y : ReducedVert I} {q : List (ReducedVert I × ReducedVert I)},
          IsWalk A' x y q → Reachable A1 x.1.1 y.1.1 := by
        intro x y q hq
        induction hq with
        | nil _ => exact Reachable.refl _
        | @cons a b _ _ he _ ih =>
          by_cases hsame : a.1.1 = b.1.1
          · rw [hsame]; exact ih
          · exact (Reachable.edge (E := A1) (Finset.mem_image.mpr
              ⟨(a, b), Finset.mem_filter.mpr ⟨he, hsame⟩, rfl⟩)).trans ih
      obtain ⟨p1, hp1⟩ := hproj hp'
      cases hp1 with
      | @cons _ b _ r1 hfirst hr1 =>
        have hb : b = s1Orig I t := by
          have hf := hA1_sub hfirst
          simp only [s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hf
          rcases hf with ⟨_, _, h⟩ | ⟨t', h⟩ | h
          · cases congrArg Prod.fst h
          · have htt : t' = ⟨t, ht⟩ := Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst h))
            subst htt; exact (congrArg Prod.snd h).symm
          · cases congrArg Prod.fst h
        subst hb
        cases r1 with
        | nil => cases hr1
        | cons e1 r1' =>
          obtain ⟨w, q1, hq1, hlast, _⟩ := hr1.exists_last_edge (List.cons_ne_nil e1 r1')
          have hw : w = s1Orig I I.r := by
            have hl := hA1_sub hlast
            simp only [s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_singleton] at hl
            rcases hl with ⟨_, _, h⟩ | ⟨_, h⟩ | h
            · cases congrArg Prod.snd h
            · cases congrArg Prod.snd h
            · exact congrArg Prod.fst h
          subst hw
          have hlift_back : ∀ {u v : V} {q : List (Stage1Vert I × Stage1Vert I)},
              IsWalk A1 (s1Orig I u) (s1Orig I v) q → Reachable A u v := by
            intro u v q hq
            suffices hgen : ∀ {x y : Stage1Vert I} {q : List (Stage1Vert I × Stage1Vert I)},
                IsWalk A1 x y q → ∀ u' v' : V, x = s1Orig I u' → y = s1Orig I v' →
                  Reachable A u' v' from hgen hq u v rfl rfl
            intro x y q hq
            induction hq with
            | nil _ =>
              intro u' v' hu hv; have : u' = v' := Sum.inl.inj (hu.symm.trans hv)
              subst this; exact Reachable.refl _
            | @cons a b c r hstep hr ih =>
              intro u' v' ha hc; subst ha; subst hc
              have hstep_s1 := hA1_sub hstep
              simp only [s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_singleton] at hstep_s1
              rcases hstep_s1 with ⟨e₀, he₀G, heq⟩ | ⟨_, h⟩ | h
              · have hu0 : e₀.1 = u' := Sum.inl.inj (congrArg Prod.fst heq)
                have hb0 : b = s1Orig I e₀.2 := (congrArg Prod.snd heq).symm
                subst hb0
                obtain ⟨e', he', he'eq⟩ := Finset.mem_image.mp hstep
                have heA : (u', e₀.2) ∈ A := Finset.mem_filter.mpr
                  ⟨hu0 ▸ he₀G, e', (Finset.mem_filter.mp he').1,
                    congrArg Prod.fst he'eq, congrArg Prod.snd he'eq⟩
                exact (Reachable.edge heA).trans (ih e₀.2 v' rfl rfl)
              · cases congrArg Prod.fst h
              · have hbr : b = s1Root I := congrArg Prod.snd h
                subst hbr
                cases hr with
                | @cons _ b' _ _ hbad _ =>
                  have hbad' := hA1_sub hbad
                  simp only [s1Edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
                    Finset.mem_singleton] at hbad'
                  rcases hbad' with ⟨_, _, h'⟩ | ⟨_, h'⟩ | h' <;> cases congrArg Prod.fst h'
          exact hlift_back hq1
    · have hchoose : ∀ e ∈ A, ∃ e' ∈ A', e'.1.1.1 = s1Orig I e.1 ∧ e'.2.1.1 = s1Orig I e.2 :=
        fun e he => (Finset.mem_filter.mp he).2
      let pick : {e // e ∈ A} → ReducedVert I × ReducedVert I :=
        fun e => Classical.choose (hchoose e.1 e.2)
      have hpick_spec : ∀ e : {e // e ∈ A},
          pick e ∈ A' ∧ (pick e).1.1.1 = s1Orig I e.1.1 ∧ (pick e).2.1.1 = s1Orig I e.1.2 :=
        fun e => Classical.choose_spec (hchoose e.1 e.2)
      have hpick_inj : Function.Injective pick := by
        intro e₁ e₂ heq
        have h1 := hpick_spec e₁; have h2 := hpick_spec e₂
        apply Subtype.ext; apply Prod.ext
        · exact Sum.inl.inj (h1.2.1.symm.trans ((congrArg (fun p => p.1.1.1) heq).trans h2.2.1))
        · exact Sum.inl.inj (h1.2.2.symm.trans ((congrArg (fun p => p.2.1.1) heq).trans h2.2.2))
      have hle : dstWeight I A ≤ ∑ e' ∈ A', s2Weight I e' := by
        unfold dstWeight
        rw [← Finset.sum_attach A I.w]
        calc ∑ e ∈ A.attach, I.w e.1
            = ∑ e ∈ A.attach, s2Weight I (pick e) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              have hs := hpick_spec e
              have hne_v : e.1.1 ≠ e.1.2 := I.G.loopless e.1 (Finset.filter_subset _ _ e.2)
              simp [s2Weight, hs.2.1, hs.2.2, s1Orig, hne_v, s1Weight]
          _ = ∑ e' ∈ A.attach.image pick, s2Weight I e' :=
              (Finset.sum_image fun x _ y _ h => hpick_inj h).symm
          _ ≤ ∑ e' ∈ A', s2Weight I e' :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun e' he' => by obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he'; exact (hpick_spec e).1)
                (fun e' _ _ => (reducedOfDST I).w_nonneg e')
      exact hle.trans hA'W

end Degree3Reduction

end PNP.FeldmannRai21PDSTCore
