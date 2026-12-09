/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Gate Error-Correcting Code Circuits, Matroid Closure, and Property 2

This module formalizes the graph-theoretic connectivity foundation of Gál, Hansen, Koucký,
Pudlák, and Viola (*STOC 2012*, `doi:10.1145/2213977.2214023`; *IEEE Trans. Inform. Theory*
59(10):6611–6627, 2013, `doi:10.1109/tit.2013.2270275`):

1. **Finite Directed Graphs and Menger's Theorem (`Theorem 7`, Section 1):**
   - Simple directed paths, walk-to-simple-path extraction, vertex-disjoint `X`-to-`Y` path
     families (`HasDisjointPaths`, `maxDisjointPaths`), and vertex cuts (`IsVertexCut`,
     `minVertexCut`).
   - Complete, self-contained proof of directed vertex **Menger's Theorem**
     (`menger_vertex_theorem`: `maxDisjointPaths G X Y = minVertexCut G X Y`) via edge-deletion
     induction (Göring 2000).
2. **Bad-Vertex Matroid Endpoint Closure (`Lemma 6`, Section 2):**
   - Self-contained formalization of the alternating-walk proof from Appendix §7.2:
     `claim38_blue_star_before_red`, `claim39_red_star_before_blue`,
     `claim40_alternating_direction_invariant`, the two-vertex base case, and the general
     closure theorem (`lemma6_bad_vertex_matroid_closure`).
3. **Unbounded-Fan-in Arbitrary-Gate Circuits and Property 2 (`Lemma 3`, Section 3):**
   - `ArbitraryGateCircuit m n N` supporting arbitrary Boolean gate functions on a topologically
     ordered DAG, `IsGoodCode` (`(ρ, δ)`-good codes), and cut-determination of output bits
     (`evalVal_eq_of_cut_eq`).
   - Unconditional proof of **Property 2** (`lemma3_property2_expected_paths`): for every
     `0 < k ≤ m` and every `k`-element input set `X`, the average of `maxDisjointPaths G X Y`
     over all `k`-element output subsets `Y` is at least `δ * k`.
4. **Iterated Inverse-Ackermann Wire Hierarchy (`gkpvLambda`, Section 4):**
   - Computable definition of `λ₁(n) = ⌈log₂ n⌉`, `λ_{i+1}(n) = λ_i*(n)`, monotonicity and
     strict-decrease properties, and verified concrete values (`λ₁(65536) = 16`,
     `λ₂(65536) = 4`, `λ₃(65536) = 3`, `λ₃(65537) = 4`, `λ₄(65536) = 3`).

## References

- A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, and E. Viola, *Tight bounds on computing
  error-correcting codes by bounded-depth circuits with arbitrary gates*, *Proc. 44th ACM STOC*
  (2012), pp. 479–494, `doi:10.1145/2213977.2214023`; *IEEE Trans. Inform. Theory*
  59(10):6611–6627 (2013), `doi:10.1109/tit.2013.2270275`.
- F. Göring, *Short proof of Menger's theorem*, *Discrete Mathematics* 219(1–3):295–296 (2000),
  `doi:10.1016/S0012-365X(00)00088-1`.
- L. R. Ford and D. R. Fulkerson, *Flows in Networks*, Princeton University Press (1962).
-/

namespace PNP.GKPV12ArbitraryGateCodeMatroid

open scoped BigOperators

/-! ## Section 1: Finite Directed Graphs, Simple Paths, Cuts, and Menger's Theorem -/

/-- A finite directed graph on vertex type `V` represented by its boolean adjacency matrix. -/
structure DiGraph (V : Type*) where
  -- Adjacency predicate: `edge u v = true` iff there is a directed edge `u → v`.
  edge : V → V → Bool

namespace DiGraph

variable {V : Type*}

/-- Remove a single directed edge `(a, b)` from `G`. -/
def deleteEdge [DecidableEq V] (G : DiGraph V) (a b : V) : DiGraph V where
  edge u v := if u = a ∧ v = b then false else G.edge u v

/-- Number of directed edges in `G`. -/
def edgeCount [Fintype V] (G : DiGraph V) : Nat :=
  ((Finset.univ : Finset (V × V)).filter (fun p => G.edge p.1 p.2 = true)).card

/-- Every edge of `G.deleteEdge a b` is an edge of `G`. -/
theorem edge_of_deleteEdge [DecidableEq V] {G : DiGraph V} {a b u v : V}
    (h : (G.deleteEdge a b).edge u v = true) : G.edge u v = true := by
  simp only [deleteEdge] at h
  split_ifs at h
  exact h

/-- Deleting an existing edge strictly decreases `edgeCount`. -/
theorem edgeCount_deleteEdge_lt [Fintype V] [DecidableEq V] (G : DiGraph V) {a b : V}
    (hab : G.edge a b = true) : (G.deleteEdge a b).edgeCount < G.edgeCount := by
  unfold edgeCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(a, b), ?_, ?_⟩
    · simp [hab]
    · simp [deleteEdge]
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, edge_of_deleteEdge hp.2⟩

/-- Helper: if `l = a ++ v :: b`, then `(v :: b).getLast` equals `l.getLast`. -/
theorem list_getLast_of_append_eq {l a b : List V} {v : V}
    (h : l = a ++ v :: b) (hl : l ≠ []) :
    (v :: b).getLast (List.cons_ne_nil v b) = l.getLast hl := by
  subst h
  exact (List.getLast_append_right (List.cons_ne_nil v b)).symm

/-- Helper: if `l.tail ≠ []`, then `l.tail.getLast` equals `l.getLast`. -/
theorem list_getLast_tail_eq {l : List V} (ht : l.tail ≠ []) (hl : l ≠ []) :
    l.tail.getLast ht = l.getLast hl := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x xs => exact (List.getLast_cons (by simpa using ht)).symm

/-- Helper: if `l.tail = []`, then `l.head` equals `l.getLast`. -/
theorem list_head_eq_getLast_of_tail_nil {l : List V} (hl : l ≠ []) (ht : l.tail = []) :
    l.head hl = l.getLast hl := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x xs =>
      simp only [List.tail_cons] at ht
      subst ht
      rfl

/-- A list `w` is a directed walk in `G` if consecutive vertices are joined by edges of `G`. -/
def IsWalk (G : DiGraph V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.edge u v = true ∧ IsWalk G (v :: rest)

/-- Every directed walk is non-empty. -/
theorem IsWalk.ne_nil {G : DiGraph V} {w : List V} (hw : G.IsWalk w) : w ≠ [] := by
  cases w with
  | nil => exact False.elim hw
  | cons _ _ => exact List.cons_ne_nil _ _

/-- A single vertex is a directed walk. -/
theorem isWalk_singleton (G : DiGraph V) (v : V) : G.IsWalk [v] := trivial

/-- Monotonicity of walks under edge-preserving supergraphs. -/
theorem IsWalk.mono {G₁ G₂ : DiGraph V} (hsub : ∀ u v, G₁.edge u v = true → G₂.edge u v = true)
    {w : List V} (hw : G₁.IsWalk w) : G₂.IsWalk w := by
  induction w with
  | nil => exact False.elim hw
  | cons u rest ih =>
      cases rest with
      | nil => trivial
      | cons v tail => exact ⟨hsub u v hw.1, ih hw.2⟩

/-- Concatenating a walk ending at `v` with a walk starting at `v` (dropping the duplicate `v`)
yields a directed walk. -/
theorem isWalk_append_tail {G : DiGraph V} :
    ∀ {w₁ w₂ : List V} (h₁ : G.IsWalk w₁) (h₂ : G.IsWalk w₂),
      w₁.getLast h₁.ne_nil = w₂.head h₂.ne_nil →
      G.IsWalk (w₁ ++ w₂.tail)
  | [], _, h₁, _, _ => False.elim h₁
  | [u], [], _, h₂, _ => False.elim h₂
  | [u], v :: rest, _, h₂, hEq => by
      simp only [List.getLast_singleton, List.head_cons] at hEq
      subst hEq
      simpa using h₂
  | u :: v :: rest, w₂, h₁, h₂, hEq => by
      have hLast : (v :: rest).getLast h₁.2.ne_nil = w₂.head h₂.ne_nil := by
        simpa [List.getLast_cons (List.cons_ne_nil v rest)] using hEq
      have hrec := isWalk_append_tail h₁.2 h₂ hLast
      exact ⟨h₁.1, hrec⟩

/-- Concatenating two walks joined by an edge from the end of `w₁` to the start of `w₂`. -/
theorem isWalk_append_edge {G : DiGraph V} :
    ∀ {w₁ w₂ : List V} (h₁ : G.IsWalk w₁) (h₂ : G.IsWalk w₂),
      G.edge (w₁.getLast h₁.ne_nil) (w₂.head h₂.ne_nil) = true →
      G.IsWalk (w₁ ++ w₂)
  | [], _, h₁, _, _ => False.elim h₁
  | [u], [], _, h₂, _ => False.elim h₂
  | [u], v :: rest, _, h₂, hedge => by
      simp only [List.getLast_singleton, List.head_cons] at hedge
      exact ⟨hedge, h₂⟩
  | u :: v :: rest, w₂, h₁, h₂, hedge => by
      have hedge' : G.edge ((v :: rest).getLast h₁.2.ne_nil) (w₂.head h₂.ne_nil) = true := by
        simpa [List.getLast_cons (List.cons_ne_nil v rest)] using hedge
      have hrec := isWalk_append_edge h₁.2 h₂ hedge'
      exact ⟨h₁.1, hrec⟩

/-- Every directed walk contains a simple (`Nodup`) directed walk with the same start and end
vertices and vertex set contained in the original walk. -/
theorem walk_to_simple [DecidableEq V] {G : DiGraph V} :
    ∀ (w : List V) (hw : G.IsWalk w),
      ∃ p : List V, ∃ hp : G.IsWalk p,
        p.Nodup ∧
        p.head hp.ne_nil = w.head hw.ne_nil ∧
        p.getLast hp.ne_nil = w.getLast hw.ne_nil ∧
        (∀ v, v ∈ p → v ∈ w) := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
      intro hw
      cases w with
      | nil => exact False.elim hw
      | cons u rest =>
          cases rest with
          | nil =>
              exact ⟨[u], trivial, List.nodup_singleton u, rfl, rfl, fun _ h => h⟩
          | cons v tail =>
              obtain ⟨p, hp, hnd, hhd, hlast, hsub⟩ :=
                ih (v :: tail).length (by simp [← hn]) (v :: tail) rfl hw.2
              by_cases hu : u ∈ p
              · obtain ⟨a, b, hab⟩ := List.append_of_mem hu
                have hwalk_tail : G.IsWalk (u :: b) := by
                  have : ∀ (x y : List V), G.IsWalk (x ++ u :: y) → G.IsWalk (u :: y) := by
                    intro x
                    induction x with
                    | nil => intro y h; exact h
                    | cons z zs ihx =>
                        intro y h
                        cases zs with
                        | nil => exact h.2
                        | cons z' zs' => exact ihx y h.2
                  exact this a b (hab ▸ hp)
                have hnd_tail : (u :: b).Nodup := by
                  have h1 : (a ++ u :: b).Nodup := hab ▸ hnd
                  exact (List.nodup_append.mp h1).2.1
                have hlast_tail : (u :: b).getLast hwalk_tail.ne_nil = p.getLast hp.ne_nil :=
                  list_getLast_of_append_eq hab hp.ne_nil
                refine ⟨u :: b, hwalk_tail, hnd_tail, rfl, hlast_tail.trans ?_, ?_⟩
                · simpa [List.getLast_cons (List.cons_ne_nil v tail)] using hlast
                · intro x hx
                  have hxp : x ∈ p := by rw [hab]; exact List.mem_append_right a hx
                  exact List.mem_cons_of_mem u (hsub x hxp)
              · have hp_cons : G.IsWalk (u :: p) := by
                  cases hp_eq : p with
                  | nil => exact False.elim (hp.ne_nil hp_eq)
                  | cons y ys =>
                      have hyv : y = v := by simpa [hp_eq] using hhd
                      subst hyv
                      exact ⟨hw.1, hp_eq ▸ hp⟩
                refine ⟨u :: p, hp_cons, List.nodup_cons.mpr ⟨hu, hnd⟩, rfl, ?_, ?_⟩
                · simp only [List.getLast_cons hp.ne_nil,
                    List.getLast_cons (List.cons_ne_nil v tail)]
                  exact hlast
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hxp
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem u (hsub x hxp)

/-- A simple directed path in `G` from a vertex in `X` to a vertex in `Y`. -/
def IsXYPath (G : DiGraph V) (X Y : Finset V) (p : List V) : Prop :=
  ∃ hp : G.IsWalk p, p.Nodup ∧ p.head hp.ne_nil ∈ X ∧ p.getLast hp.ne_nil ∈ Y

/-- Every `IsXYPath` is non-empty. -/
theorem IsXYPath.ne_nil {G : DiGraph V} {X Y : Finset V} {p : List V}
    (hp : G.IsXYPath X Y p) : p ≠ [] := hp.1.ne_nil

/-- Every `IsXYPath` is duplicate-free. -/
theorem IsXYPath.nodup {G : DiGraph V} {X Y : Finset V} {p : List V}
    (hp : G.IsXYPath X Y p) : p.Nodup := hp.2.1

/-- Monotonicity of `IsXYPath` under edge-preserving supergraphs and larger endpoint sets. -/
theorem IsXYPath.mono {G₁ G₂ : DiGraph V} {X₁ X₂ Y₁ Y₂ : Finset V} {p : List V}
    (hG : ∀ u v, G₁.edge u v = true → G₂.edge u v = true)
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) (hp : G₁.IsXYPath X₁ Y₁ p) : G₂.IsXYPath X₂ Y₂ p :=
  ⟨hp.1.mono hG, hp.2.1, hX hp.2.2.1, hY hp.2.2.2⟩

/-- Splitting a directed walk at a membership position `p = a ++ v :: b` produces a prefix walk
`a ++ [v]` ending at `v` and a suffix walk `v :: b` starting at `v`. -/
theorem isWalk_split {G : DiGraph V} :
    ∀ {a b : List V} {v : V}, G.IsWalk (a ++ v :: b) →
      G.IsWalk (a ++ [v]) ∧ G.IsWalk (v :: b)
  | [], _, _, hw => ⟨trivial, hw⟩
  | [u], _, _, hw => ⟨⟨hw.1, trivial⟩, hw.2⟩
  | u :: x :: rest, b, v, hw => by
      have ⟨hpre, hsuf⟩ := isWalk_split (a := x :: rest) (b := b) (v := v) hw.2
      exact ⟨⟨hw.1, hpre⟩, hsuf⟩

/-- Deleting a self-loop `(a, a)` does not change simple directed walks. -/
theorem isWalk_deleteEdge_self_iff [DecidableEq V] {G : DiGraph V} {a : V} {p : List V}
    (hnd : p.Nodup) : (G.deleteEdge a a).IsWalk p ↔ G.IsWalk p := by
  constructor
  · exact IsWalk.mono (fun _ _ h => edge_of_deleteEdge h)
  · intro hw
    induction p with
    | nil => exact False.elim hw
    | cons u rest ih =>
        cases rest with
        | nil => trivial
        | cons v tail =>
            have hne : u ≠ v := by
              intro h; subst h
              exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
            have h1 : (G.deleteEdge a a).edge u v = true := by
              simp only [deleteEdge]
              split_ifs with h
              · exact False.elim (hne (h.1.trans h.2.symm))
              · exact hw.1
            exact ⟨h1, ih (List.nodup_cons.mp hnd).2 hw.2⟩

/-- A directed walk `w` uses no edge `(a, b)` whenever no consecutive pair in `w` is `(a, b)`.
In particular, if `a` appears at most at the last position (or `b` appears at most at the first
position) of a `Nodup` walk `w` in `G`, then `w` is a walk in `G.deleteEdge a b`. -/
theorem isWalk_deleteEdge_of_not_mem_dropLast [DecidableEq V] {G : DiGraph V} {a b : V} :
    ∀ {w : List V}, G.IsWalk w → a ∉ w.dropLast → (G.deleteEdge a b).IsWalk w
  | [], hw, _ => False.elim hw
  | [_], _, _ => trivial
  | u :: v :: rest, hw, ha => by
      have hua : u ≠ a := by
        intro h; subst h
        exact ha (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v rest)])
      have ha' : a ∉ (v :: rest).dropLast := by
        intro h
        exact ha (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v rest), h])
      refine ⟨?_, isWalk_deleteEdge_of_not_mem_dropLast hw.2 ha'⟩
      simp [deleteEdge, hua, hw.1]

/-- Symmetric version: if `b ∉ w.tail`, then `w` does not traverse `(a, b)`. -/
theorem isWalk_deleteEdge_of_not_mem_tail [DecidableEq V] {G : DiGraph V} {a b : V} :
    ∀ {w : List V}, G.IsWalk w → b ∉ w.tail → (G.deleteEdge a b).IsWalk w
  | [], hw, _ => False.elim hw
  | [_], _, _ => trivial
  | u :: v :: rest, hw, hb => by
      have hvb : v ≠ b := by
        intro h; subst h
        exact hb (by simp)
      have hb' : b ∉ (v :: rest).tail := by
        intro h
        exact hb (List.mem_cons_of_mem v h)
      refine ⟨?_, isWalk_deleteEdge_of_not_mem_tail hw.2 hb'⟩
      simp [deleteEdge, hvb, hw.1]

/-- Existence of `k` pairwise vertex-disjoint simple directed `X`-to-`Y` paths in `G`. -/
def HasDisjointPaths (G : DiGraph V) (X Y : Finset V) (k : Nat) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i, G.IsXYPath X Y (P i)) ∧
    (∀ i j, i ≠ j → ∀ v, v ∈ P i → v ∉ P j)

/-- A vertex cut `S` separates `X` from `Y` in `G` if every simple `X`-to-`Y` path hits `S`. -/
def IsVertexCut (G : DiGraph V) (X Y S : Finset V) : Prop :=
  ∀ p : List V, G.IsXYPath X Y p → ∃ v ∈ S, v ∈ p

/-- Weak duality: any collection of `k` pairwise vertex-disjoint `X`-to-`Y` paths has size at
most the cardinality of any vertex cut separating `X` and `Y`. -/
theorem hasDisjointPaths_le_cut_card {G : DiGraph V} {X Y S : Finset V} {k : Nat}
    (hP : G.HasDisjointPaths X Y k) (hS : G.IsVertexCut X Y S) : k ≤ S.card := by
  classical
  obtain ⟨P, hpaths, hdisj⟩ := hP
  have hpick : ∀ i : Fin k, ∃ v ∈ S, v ∈ P i := fun i => hS (P i) (hpaths i)
  choose f hfS hfP using hpick
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hdisj i j hne (f i) (hfP i) (hij ▸ hfP j)
  have hsub : (Finset.univ.image f) ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact hfS i
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- `X` itself is always a vertex cut separating `X` from `Y`. -/
theorem isVertexCut_left (G : DiGraph V) (X Y : Finset V) : G.IsVertexCut X Y X := by
  intro p ⟨hp, _, hhd, _⟩
  exact ⟨p.head hp.ne_nil, hhd, List.head_mem hp.ne_nil⟩

/-- `Y` itself is always a vertex cut separating `X` from `Y`. -/
theorem isVertexCut_right (G : DiGraph V) (X Y : Finset V) : G.IsVertexCut X Y Y := by
  intro p ⟨hp, _, _, hlast⟩
  exact ⟨p.getLast hp.ne_nil, hlast, List.getLast_mem hp.ne_nil⟩

/-- Minimum cardinality of a vertex cut separating `X` and `Y` in `G`. -/
noncomputable def minVertexCut [Fintype V] (G : DiGraph V) (X Y : Finset V) : Nat := by
  classical
  exact Nat.find (⟨X.card, X, G.isVertexCut_left X Y, rfl⟩ :
    ∃ k, ∃ S : Finset V, G.IsVertexCut X Y S ∧ S.card = k)

/-- There exists a vertex cut of size `minVertexCut G X Y`. -/
theorem exists_minVertexCut [Fintype V] (G : DiGraph V) (X Y : Finset V) :
    ∃ S : Finset V, G.IsVertexCut X Y S ∧ S.card = G.minVertexCut X Y := by
  classical
  exact Nat.find_spec (⟨X.card, X, G.isVertexCut_left X Y, rfl⟩ :
    ∃ k, ∃ S : Finset V, G.IsVertexCut X Y S ∧ S.card = k)

/-- Every vertex cut has size at least `minVertexCut G X Y`. -/
theorem minVertexCut_le_of_isVertexCut [Fintype V] {G : DiGraph V} {X Y S : Finset V}
    (hS : G.IsVertexCut X Y S) : G.minVertexCut X Y ≤ S.card := by
  classical
  exact Nat.find_min' _ ⟨S, hS, rfl⟩

/-- Maximum number of pairwise vertex-disjoint simple `X`-to-`Y` paths in `G`. -/
noncomputable def maxDisjointPaths [Fintype V] (G : DiGraph V) (X Y : Finset V) : Nat := by
  classical
  exact ((Finset.range (Fintype.card V + 1)).filter (fun k => G.HasDisjointPaths X Y k)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩⟩

/-- There exists a disjoint path family of size `maxDisjointPaths G X Y`. -/
theorem hasDisjointPaths_maxDisjointPaths [Fintype V] (G : DiGraph V) (X Y : Finset V) :
    G.HasDisjointPaths X Y (G.maxDisjointPaths X Y) := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (Fintype.card V + 1)).filter (fun k => G.HasDisjointPaths X Y k))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Every disjoint path family has size at most `maxDisjointPaths G X Y`. -/
theorem le_maxDisjointPaths_of_hasDisjointPaths [Fintype V] {G : DiGraph V} {X Y : Finset V}
    {k : Nat} (hP : G.HasDisjointPaths X Y k) : k ≤ G.maxDisjointPaths X Y := by
  classical
  have hle : k ≤ Fintype.card V := by
    have h := hasDisjointPaths_le_cut_card hP (G.isVertexCut_left X Y)
    exact h.trans (Finset.card_le_univ X)
  exact Finset.le_max'
    ((Finset.range (Fintype.card V + 1)).filter (fun j => G.HasDisjointPaths X Y j)) k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hP⟩)

/-- Weak duality in terms of `maxDisjointPaths` and `minVertexCut`. -/
theorem maxDisjointPaths_le_minVertexCut [Fintype V] (G : DiGraph V) (X Y : Finset V) :
    G.maxDisjointPaths X Y ≤ G.minVertexCut X Y := by
  obtain ⟨S, hS, hcard⟩ := G.exists_minVertexCut X Y
  rw [← hcard]
  exact hasDisjointPaths_le_cut_card (G.hasDisjointPaths_maxDisjointPaths X Y) hS

/-- Truncating a simple `X`-to-`S` path at its first hit in `S` gives a simple `X`-to-`S` path
whose vertices lie in the original path and which intersects `S` only at its last vertex. -/
theorem truncate_first_hit [DecidableEq V] {G : DiGraph V} {X S : Finset V} {p : List V}
    (hp : G.IsXYPath X S p) :
    ∃ q : List V, G.IsXYPath X S q ∧
      (∀ v, v ∈ q → v ∈ p) ∧
      (∀ v, v ∈ q.dropLast → v ∉ S) := by
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | h n ih =>
      obtain ⟨hw, hnd, hhd, hlast⟩ := hp
      by_cases hex : ∃ v ∈ p.dropLast, v ∈ S
      · obtain ⟨v, hv_dl, hvS⟩ := hex
        have hv_mem : v ∈ p := List.mem_of_mem_dropLast hv_dl
        obtain ⟨a, b, hab⟩ := List.append_of_mem hv_mem
        have hb_ne : b ≠ [] := by
          intro hb0
          subst hb0
          have hdl_eq : (a ++ [v]).dropLast = a := List.dropLast_concat
          have hva : v ∈ a := by rw [← hdl_eq, ← hab]; exact hv_dl
          have hnd_ab : (a ++ [v]).Nodup := hab ▸ hnd
          exact (List.nodup_append.mp hnd_ab).2.2 v hva v List.mem_cons_self rfl
        have hsplit := isWalk_split (hab ▸ hw)
        have hlen : (a ++ [v]).length < n := by
          rw [← hn, hab]
          simp only [List.length_append, List.length_cons, List.length_nil]
          have : 0 < b.length := List.length_pos_of_ne_nil hb_ne
          omega
        have hnd' : (a ++ [v]).Nodup := by
          have h1 := List.nodup_append.mp (hab ▸ hnd)
          exact List.nodup_append.mpr ⟨h1.1, List.nodup_singleton v,
            fun x hx y hy => h1.2.2 x hx y (by simp [List.mem_singleton.mp hy])⟩
        have hhd' : (a ++ [v]).head hsplit.1.ne_nil ∈ X := by
          cases a with
          | nil => simpa [hab] using hhd
          | cons u as => simpa [hab] using hhd
        have hlast' : (a ++ [v]).getLast hsplit.1.ne_nil ∈ S := by
          simp [hvS]
        obtain ⟨q, hq, hsub, hdl⟩ :=
          ih (a ++ [v]).length hlen ⟨hsplit.1, hnd', hhd', hlast'⟩ rfl
        refine ⟨q, hq, fun x hx => ?_, hdl⟩
        have hxa := hsub x hx
        rw [hab]
        rcases List.mem_append.mp hxa with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (by simp [List.mem_singleton.mp h2])
      · push Not at hex
        exact ⟨p, ⟨hw, hnd, hhd, hlast⟩, fun _ h => h, hex⟩

/-- Dual truncation: truncating a simple `S`-to-`Y` path at its last hit in `S` gives a simple
`S`-to-`Y` path intersecting `S` only at its head. -/
theorem truncate_last_hit [DecidableEq V] {G : DiGraph V} {S Y : Finset V} {p : List V}
    (hp : G.IsXYPath S Y p) :
    ∃ q : List V, G.IsXYPath S Y q ∧
      (∀ v, v ∈ q → v ∈ p) ∧
      (∀ v, v ∈ q.tail → v ∉ S) := by
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | h n ih =>
      obtain ⟨hw, hnd, hhd, hlast⟩ := hp
      by_cases hex : ∃ v ∈ p.tail, v ∈ S
      · obtain ⟨v, hv_tl, hvS⟩ := hex
        have hv_mem : v ∈ p := List.mem_of_mem_tail hv_tl
        obtain ⟨a, b, hab⟩ := List.append_of_mem hv_mem
        have ha_ne : a ≠ [] := by
          intro ha0
          subst ha0
          have htl_eq : (v :: b).tail = b := rfl
          have hvb : v ∈ b := by rw [← htl_eq]; simpa [hab] using hv_tl
          have hnd_vb : (v :: b).Nodup := by simpa [hab] using hnd
          exact (List.nodup_cons.mp hnd_vb).1 hvb
        have hsplit := isWalk_split (hab ▸ hw)
        have hlen : (v :: b).length < n := by
          rw [← hn, hab]
          simp only [List.length_append, List.length_cons]
          have : 0 < a.length := List.length_pos_of_ne_nil ha_ne
          omega
        have hnd' : (v :: b).Nodup := (List.nodup_append.mp (hab ▸ hnd)).2.1
        have hhd' : (v :: b).head hsplit.2.ne_nil ∈ S := by simp [hvS]
        have hlast' : (v :: b).getLast hsplit.2.ne_nil ∈ Y := by
          rw [list_getLast_of_append_eq hab hw.ne_nil]; exact hlast
        obtain ⟨q, hq, hsub, htl⟩ :=
          ih (v :: b).length hlen ⟨hsplit.2, hnd', hhd', hlast'⟩ rfl
        refine ⟨q, hq, fun x hx => ?_, htl⟩
        rw [hab]
        exact List.mem_append_right a (hsub x hx)
      · push Not at hex
        exact ⟨p, ⟨hw, hnd, hhd, hlast⟩, fun _ h => h, hex⟩

/-- **Theorem 7 (Directed Vertex Menger's Theorem, Göring 2000 proof):**
In every finite directed graph `G` and any vertex sets `X, Y`, the maximum number of pairwise
vertex-disjoint simple directed `X`-to-`Y` paths equals the minimum cardinality of a vertex cut
separating `X` and `Y`. -/
theorem menger_vertex_theorem [Fintype V] [DecidableEq V] (G : DiGraph V) (X Y : Finset V) :
    G.maxDisjointPaths X Y = G.minVertexCut X Y := by
  apply le_antisymm (G.maxDisjointPaths_le_minVertexCut X Y)
  apply le_maxDisjointPaths_of_hasDisjointPaths
  -- Prove `G.HasDisjointPaths X Y (G.minVertexCut X Y)` by strong induction on `G.edgeCount`.
  induction hm : G.edgeCount using Nat.strong_induction_on generalizing G X Y with
  | h m ih =>
      by_cases hm0 : m = 0
      · -- Base case: no edges, so `X ∩ Y` is a cut and gives `|X ∩ Y|` singleton paths.
        have hno : ∀ u v, G.edge u v = false := by
          intro u v
          by_contra h
          have ht : G.edge u v = true := by cases h' : G.edge u v <;> simp_all
          have hpos : 0 < G.edgeCount := by
            unfold edgeCount
            exact Finset.card_pos.mpr ⟨(u, v), by simp [ht]⟩
          omega
        have hcut : G.IsVertexCut X Y (X ∩ Y) := by
          intro p ⟨hw, _, hhd, hlast⟩
          cases p with
          | nil => exact False.elim hw
          | cons u rest =>
              cases rest with
              | nil =>
                  simp only [List.head_cons, List.getLast_singleton] at hhd hlast
                  exact ⟨u, Finset.mem_inter.mpr ⟨hhd, hlast⟩, List.mem_cons_self⟩
              | cons v tail =>
                  exact False.elim (by simpa [hno u v] using hw.1)
        have hk_le : G.minVertexCut X Y ≤ (X ∩ Y).card := minVertexCut_le_of_isVertexCut hcut
        let e : Fin (X ∩ Y).card ≃ {v : V // v ∈ X ∩ Y} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe (X ∩ Y))).symm
        refine ⟨fun i => [(e ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩).val], ?_, ?_⟩
        · intro i
          have hmem := (e ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩).property
          exact ⟨trivial, List.nodup_singleton _,
            (Finset.mem_inter.mp hmem).1, (Finset.mem_inter.mp hmem).2⟩
        · intro i j hij v hvi hvj
          have h1 : v = (e ⟨i.val, _⟩).val := List.mem_singleton.mp hvi
          have h2 : v = (e ⟨j.val, _⟩).val := List.mem_singleton.mp hvj
          have heq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩ : Fin (X ∩ Y).card) =
              ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk_le⟩ :=
            e.injective (Subtype.ext (h1.symm.trans h2))
          exact hij (Fin.ext (by simpa using congrArg Fin.val heq))
      · -- Inductive step: pick an existing edge `(a, b)`.
        have hpos : 0 < G.edgeCount := by omega
        obtain ⟨⟨a, b⟩, hab_mem⟩ := Finset.card_pos.mp hpos
        have hab : G.edge a b = true := (Finset.mem_filter.mp hab_mem).2
        let G' := G.deleteEdge a b
        have hlt : G'.edgeCount < m := hm ▸ G.edgeCount_deleteEdge_lt hab
        by_cases hself : a = b
        · -- Deleting a self-loop does not change simple paths or cuts.
          subst hself
          have hiff : ∀ p, G'.IsXYPath X Y p ↔ G.IsXYPath X Y p := by
            intro p
            constructor
            · rintro ⟨hw, hnd, hhd, hlast⟩
              exact ⟨(isWalk_deleteEdge_self_iff hnd).mp hw, hnd, hhd, hlast⟩
            · rintro ⟨hw, hnd, hhd, hlast⟩
              exact ⟨(isWalk_deleteEdge_self_iff hnd).mpr hw, hnd, hhd, hlast⟩
          have hmin : G'.minVertexCut X Y = G.minVertexCut X Y := by
            apply le_antisymm
            · obtain ⟨S, hS, hcard⟩ := G.exists_minVertexCut X Y
              rw [← hcard]
              exact minVertexCut_le_of_isVertexCut (fun p hp => hS p ((hiff p).mp hp))
            · obtain ⟨S, hS, hcard⟩ := G'.exists_minVertexCut X Y
              rw [← hcard]
              exact minVertexCut_le_of_isVertexCut (fun p hp => hS p ((hiff p).mpr hp))
          obtain ⟨P, hP, hdisj⟩ := ih G'.edgeCount hlt G' X Y rfl
          rw [← hmin]
          exact ⟨P, fun i => (hiff (P i)).mp (hP i), hdisj⟩
        · -- Edge `(a, b)` with `a ≠ b`.
          have hmin_le : G'.minVertexCut X Y ≤ G.minVertexCut X Y := by
            obtain ⟨S, hS, hcard⟩ := G.exists_minVertexCut X Y
            rw [← hcard]
            exact minVertexCut_le_of_isVertexCut
              (fun p hp => hS p (hp.mono (fun _ _ h => edge_of_deleteEdge h) subset_rfl subset_rfl))
          by_cases heq : G'.minVertexCut X Y = G.minVertexCut X Y
          · -- Case 1: minimum cut is unchanged after deleting `(a, b)`.
            obtain ⟨P, hP, hdisj⟩ := ih G'.edgeCount hlt G' X Y rfl
            rw [← heq]
            exact ⟨P, fun i => (hP i).mono (fun _ _ h => edge_of_deleteEdge h) subset_rfl subset_rfl,
              hdisj⟩
          · -- Case 2: minimum cut drops strictly; apply Göring's splitting argument.
            have hlt_cut : G'.minVertexCut X Y < G.minVertexCut X Y := lt_of_le_of_ne hmin_le heq
            obtain ⟨S', hS'_cut, hS'_card⟩ := G'.exists_minVertexCut X Y
            let k := G.minVertexCut X Y
            let Sa := insert a S'
            let Sb := insert b S'
            -- Helper: every `X`-to-`Y` path in `G` either avoids `(a, b)` (hitting `S'`)
            -- or contains both `a` and `b`.
            have hSa_cut : G.IsVertexCut X Y Sa := by
              intro p hp
              by_cases ha : a ∈ p
              · exact ⟨a, Finset.mem_insert_self a S', ha⟩
              · have ha_dl : a ∉ p.dropLast := fun h => ha (List.mem_of_mem_dropLast h)
                have hp' : G'.IsXYPath X Y p :=
                  ⟨isWalk_deleteEdge_of_not_mem_dropLast hp.1 ha_dl, hp.2⟩
                obtain ⟨v, hvS', hvp⟩ := hS'_cut p hp'
                exact ⟨v, Finset.mem_insert_of_mem hvS', hvp⟩
            have hSb_cut : G.IsVertexCut X Y Sb := by
              intro p hp
              by_cases hb : b ∈ p
              · exact ⟨b, Finset.mem_insert_self b S', hb⟩
              · have hb_tl : b ∉ p.tail := fun h => hb (List.mem_of_mem_tail h)
                have hp' : G'.IsXYPath X Y p :=
                  ⟨isWalk_deleteEdge_of_not_mem_tail hp.1 hb_tl, hp.2⟩
                obtain ⟨v, hvS', hvp⟩ := hS'_cut p hp'
                exact ⟨v, Finset.mem_insert_of_mem hvS', hvp⟩
            have hk_le_Sa : k ≤ Sa.card := minVertexCut_le_of_isVertexCut hSa_cut
            have hk_le_Sb : k ≤ Sb.card := minVertexCut_le_of_isVertexCut hSb_cut
            have ha_not_S' : a ∉ S' := by
              intro h
              have : Sa.card = S'.card := by simp [Sa, Finset.insert_eq_of_mem h]
              omega
            have hb_not_S' : b ∉ S' := by
              intro h
              have : Sb.card = S'.card := by simp [Sb, Finset.insert_eq_of_mem h]
              omega
            have hS'_eq : S'.card = k - 1 := by
              have : Sa.card = S'.card + 1 := Finset.card_insert_of_notMem ha_not_S'
              omega
            have hSa_card : Sa.card = k := by
              rw [Finset.card_insert_of_notMem ha_not_S']; omega
            have hSb_card : Sb.card = k := by
              rw [Finset.card_insert_of_notMem hb_not_S']; omega
            -- Show `minVertexCut G' X Sa = k`.
            have hcut_X_Sa : G'.minVertexCut X Sa = k := by
              apply le_antisymm
              · rw [← hSa_card]
                exact minVertexCut_le_of_isVertexCut (G'.isVertexCut_right X Sa)
              · obtain ⟨T, hT, hTcard⟩ := G'.exists_minVertexCut X Sa
                rw [← hTcard]
                apply minVertexCut_le_of_isVertexCut
                intro p hp
                -- Truncate `p` at its first hit in `Sa` (which exists since `Sa` cuts `X` from `Y`).
                obtain ⟨v, hvSa, hvp⟩ := hSa_cut p hp
                obtain ⟨x, y, hxy⟩ := List.append_of_mem hvp
                have hsplit := isWalk_split (hxy ▸ hp.1)
                have hnd_pre : (x ++ [v]).Nodup := by
                  have h1 := List.nodup_append.mp (hxy ▸ hp.2.1)
                  exact List.nodup_append.mpr ⟨h1.1, List.nodup_singleton v,
                    fun u hu w hw => h1.2.2 u hu w (by simp [List.mem_singleton.mp hw])⟩
                have hhd_pre : (x ++ [v]).head hsplit.1.ne_nil ∈ X := by
                  cases x <;> simpa [hxy] using hp.2.2.1
                have hp_pre : G.IsXYPath X Sa (x ++ [v]) :=
                  ⟨hsplit.1, hnd_pre, hhd_pre, by simp [hvSa]⟩
                obtain ⟨q, hq, hq_sub, hq_dl⟩ := truncate_first_hit hp_pre
                have ha_not_dl : a ∉ q.dropLast := fun ha =>
                  hq_dl a ha (Finset.mem_insert_self a S')
                have hq' : G'.IsXYPath X Sa q :=
                  ⟨isWalk_deleteEdge_of_not_mem_dropLast hq.1 ha_not_dl, hq.2⟩
                obtain ⟨t, htT, htq⟩ := hT q hq'
                have htxv := hq_sub t htq
                refine ⟨t, htT, ?_⟩
                rw [hxy]
                rcases List.mem_append.mp htxv with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (by simp [List.mem_singleton.mp h2])
            -- Show `minVertexCut G' Sb Y = k`.
            have hcut_Sb_Y : G'.minVertexCut Sb Y = k := by
              apply le_antisymm
              · rw [← hSb_card]
                exact minVertexCut_le_of_isVertexCut (G'.isVertexCut_left Sb Y)
              · obtain ⟨T, hT, hTcard⟩ := G'.exists_minVertexCut Sb Y
                rw [← hTcard]
                apply minVertexCut_le_of_isVertexCut
                intro p hp
                obtain ⟨v, hvSb, hvp⟩ := hSb_cut p hp
                obtain ⟨x, y, hxy⟩ := List.append_of_mem hvp
                have hsplit := isWalk_split (hxy ▸ hp.1)
                have hnd_suf : (v :: y).Nodup := (List.nodup_append.mp (hxy ▸ hp.2.1)).2.1
                have hlast_suf : (v :: y).getLast hsplit.2.ne_nil ∈ Y := by
                  rw [list_getLast_of_append_eq hxy hp.ne_nil]; exact hp.2.2.2
                have hp_suf : G.IsXYPath Sb Y (v :: y) :=
                  ⟨hsplit.2, hnd_suf, by simp [hvSb], hlast_suf⟩
                obtain ⟨q, hq, hq_sub, hq_tl⟩ := truncate_last_hit hp_suf
                have hb_not_tl : b ∉ q.tail := fun hb =>
                  hq_tl b hb (Finset.mem_insert_self b S')
                have hq' : G'.IsXYPath Sb Y q :=
                  ⟨isWalk_deleteEdge_of_not_mem_tail hq.1 hb_not_tl, hq.2⟩
                obtain ⟨t, htT, htq⟩ := hT q hq'
                refine ⟨t, htT, ?_⟩
                rw [hxy]
                exact List.mem_append_right x (hq_sub t htq)
            -- Apply IH to `G'` for `(X, Sa)` and `(Sb, Y)`.
            have hP0_ex : G'.HasDisjointPaths X Sa k := by
              rw [← hcut_X_Sa]; exact ih G'.edgeCount hlt G' X Sa rfl
            have hQ0_ex : G'.HasDisjointPaths Sb Y k := by
              rw [← hcut_Sb_Y]; exact ih G'.edgeCount hlt G' Sb Y rfl
            obtain ⟨P0, hP0, hP0_disj⟩ := hP0_ex
            obtain ⟨Q0, hQ0, hQ0_disj⟩ := hQ0_ex
            -- Truncate every `P0 i` at its first hit in `Sa` and every `Q0 j` at its last hit in `Sb`.
            have hPt : ∀ i : Fin k, ∃ q, G'.IsXYPath X Sa q ∧
                (∀ v, v ∈ q → v ∈ P0 i) ∧ (∀ v, v ∈ q.dropLast → v ∉ Sa) :=
              fun i => truncate_first_hit (hP0 i)
            choose P hP hP_sub hP_dl using hPt
            have hQt : ∀ j : Fin k, ∃ q, G'.IsXYPath Sb Y q ∧
                (∀ v, v ∈ q → v ∈ Q0 j) ∧ (∀ v, v ∈ q.tail → v ∉ Sb) :=
              fun j => truncate_last_hit (hQ0 j)
            choose Q hQ hQ_sub hQ_tl using hQt
            have hP_disj : ∀ i j, i ≠ j → ∀ v, v ∈ P i → v ∉ P j :=
              fun i j hij v hvi hvj => hP0_disj i j hij v (hP_sub i v hvi) (hP_sub j v hvj)
            have hQ_disj : ∀ i j, i ≠ j → ∀ v, v ∈ Q i → v ∉ Q j :=
              fun i j hij v hvi hvj => hQ0_disj i j hij v (hQ_sub i v hvi) (hQ_sub j v hvj)
            -- Key separation: any vertex `z` shared by `P i` and `Q j` MUST belong to `S'`
            -- and be the last vertex of `P i` and the first vertex of `Q j`.
            have hPQ_inter : ∀ i j z, z ∈ P i → z ∈ Q j →
                z ∈ S' ∧ z = (P i).getLast (hP i).ne_nil ∧ z = (Q j).head (hQ j).ne_nil := by
              intro i j z hzP hzQ
              obtain ⟨a₁, b₁, hab₁⟩ := List.append_of_mem hzP
              obtain ⟨a₂, b₂, hab₂⟩ := List.append_of_mem hzQ
              have hsp₁ := isWalk_split (hab₁ ▸ (hP i).1)
              have hsp₂ := isWalk_split (hab₂ ▸ (hQ j).1)
              have hwalk : G'.IsWalk ((a₁ ++ [z]) ++ (z :: b₂).tail) :=
                isWalk_append_tail hsp₁.1 hsp₂.2 (by simp)
              obtain ⟨r, hr_w, hr_nd, hr_hd, hr_last, hr_sub⟩ := walk_to_simple _ hwalk
              have hr_xy : G'.IsXYPath X Y r := by
                refine ⟨hr_w, hr_nd, ?_, ?_⟩
                · rw [hr_hd]
                  cases a₁ with
                  | nil => simpa [hab₁] using (hP i).2.2.1
                  | cons u us => simpa [hab₁] using (hP i).2.2.1
                · rw [hr_last]
                  have hne_z : (z :: b₂) ≠ [] := List.cons_ne_nil z b₂
                  have hlast2 : (z :: b₂).getLast hne_z = (Q j).getLast (hQ j).ne_nil :=
                    list_getLast_of_append_eq hab₂ (hQ j).ne_nil
                  cases b₂ with
                  | nil =>
                      have hzY : z ∈ Y := by
                        rw [← List.getLast_singleton (a := z) hne_z, hlast2]; exact (hQ j).2.2.2
                      simp [hzY]
                  | cons u us =>
                      have hne_u : u :: us ≠ [] := List.cons_ne_nil u us
                      have h1 : ((a₁ ++ [z]) ++ u :: us).getLast hwalk.ne_nil = (u :: us).getLast hne_u :=
                        List.getLast_append_right (l := a₁ ++ [z]) hne_u
                      have h2 : (z :: u :: us).getLast hne_z = (u :: us).getLast hne_u :=
                        List.getLast_cons hne_u
                      simpa [h1, ← h2, hlast2] using (hQ j).2.2.2
              obtain ⟨s, hsS', hsr⟩ := hS'_cut r hr_xy
              have hs_mem := hr_sub s hsr
              have hb1_nil : b₁ = [] := by
                by_contra hb1
                -- Either `s ∈ a₁ ++ [z]` (all in `(P i).dropLast` since `b₁ ≠ []`) or `s ∈ b₂` (all in `(Q j).tail`)!
                rcases List.mem_append.mp hs_mem with hs1 | hs2
                · have hs_dl : s ∈ (P i).dropLast := by
                    rw [hab₁, List.dropLast_append_of_ne_nil (List.cons_ne_nil z b₁)]
                    rcases List.mem_append.mp hs1 with hsa | hsz
                    · exact List.mem_append_left _ hsa
                    · have : s = z := List.mem_singleton.mp hsz
                      subst this
                      exact List.mem_append_right _ (by simp [List.dropLast_cons_of_ne_nil hb1])
                  exact hP_dl i s hs_dl (Finset.mem_insert_of_mem hsS')
                · have hs_tl : s ∈ (Q j).tail := by
                    rw [hab₂]
                    cases a₂ with
                    | nil => simpa using hs2
                    | cons u us => exact List.mem_append_right us (List.mem_cons_of_mem z hs2)
                  exact hQ_tl j s hs_tl (Finset.mem_insert_of_mem hsS')
              have ha2_nil : a₂ = [] := by
                by_contra ha2
                rcases List.mem_append.mp hs_mem with hs1 | hs2
                · have hs_dl : s ∈ (P i).dropLast ∨ s = z := by
                    rcases List.mem_append.mp hs1 with hsa | hsz
                    · left
                      rw [hab₁, List.dropLast_append_of_ne_nil (List.cons_ne_nil z b₁)]
                      exact List.mem_append_left _ hsa
                    · exact Or.inr (List.mem_singleton.mp hsz)
                  rcases hs_dl with hdl | rfl
                  · exact hP_dl i s hdl (Finset.mem_insert_of_mem hsS')
                  · have hz_tl : s ∈ (Q j).tail := by
                      rw [hab₂]
                      cases a₂ with
                      | nil => exact False.elim (ha2 rfl)
                      | cons u us => exact List.mem_append_right us List.mem_cons_self
                    exact hQ_tl j s hz_tl (Finset.mem_insert_of_mem hsS')
                · have hs_tl : s ∈ (Q j).tail := by
                    rw [hab₂]
                    cases a₂ with
                    | nil => exact False.elim (ha2 rfl)
                    | cons u us => exact List.mem_append_right us (List.mem_cons_of_mem z hs2)
                  exact hQ_tl j s hs_tl (Finset.mem_insert_of_mem hsS')
              -- Therefore `b₁ = []` and `a₂ = []`, so `z = (P i).getLast` and `z = (Q j).head`,
              -- and `s` must equal `z` (otherwise `s ∈ a₁ ⊆ (P i).dropLast` or `s ∈ b₂ = (Q j).tail`).
              have hsz : s = z := by
                rcases List.mem_append.mp hs_mem with hs1 | hs2
                · rcases List.mem_append.mp hs1 with hsa | hsz'
                  · have hs_dl : s ∈ (P i).dropLast := by
                      rw [hab₁, hb1_nil, List.dropLast_concat]; exact hsa
                    exact False.elim (hP_dl i s hs_dl (Finset.mem_insert_of_mem hsS'))
                  · exact List.mem_singleton.mp hsz'
                · have hs_tl : s ∈ (Q j).tail := by
                    rw [hab₂, ha2_nil]; exact hs2
                  exact False.elim (hQ_tl j s hs_tl (Finset.mem_insert_of_mem hsS'))
              subst hsz
              refine ⟨hsS', ?_, ?_⟩
              · simp [hab₁, hb1_nil]
              · simp [hab₂, ha2_nil]
            -- Bijections `endP : Fin k ≃ Sa` and `startQ : Fin k ≃ Sb`.
            let endP : Fin k → {v : V // v ∈ Sa} := fun i => ⟨(P i).getLast (hP i).ne_nil, (hP i).2.2.2⟩
            let startQ : Fin k → {v : V // v ∈ Sb} := fun j => ⟨(Q j).head (hQ j).ne_nil, (hQ j).2.2.1⟩
            have hendP_inj : Function.Injective endP := by
              intro i₁ i₂ h
              by_contra hne
              have hv : (P i₁).getLast (hP i₁).ne_nil = (P i₂).getLast (hP i₂).ne_nil :=
                congrArg Subtype.val h
              exact hP_disj i₁ i₂ hne _ (List.getLast_mem _) (by rw [hv]; exact List.getLast_mem _)
            have hstartQ_inj : Function.Injective startQ := by
              intro j₁ j₂ h
              by_contra hne
              have hv : (Q j₁).head (hQ j₁).ne_nil = (Q j₂).head (hQ j₂).ne_nil :=
                congrArg Subtype.val h
              exact hQ_disj j₁ j₂ hne _ (List.head_mem _) (by rw [hv]; exact List.head_mem _)
            have hendP_bij : Function.Bijective endP :=
              (Fintype.bijective_iff_injective_and_card endP).mpr
                ⟨hendP_inj, by rw [Fintype.card_fin, Fintype.card_coe, hSa_card]⟩
            have hstartQ_bij : Function.Bijective startQ :=
              (Fintype.bijective_iff_injective_and_card startQ).mpr
                ⟨hstartQ_inj, by rw [Fintype.card_fin, Fintype.card_coe, hSb_card]⟩
            let eQ : {v : V // v ∈ Sb} ≃ Fin k := (Equiv.ofBijective startQ hstartQ_bij).symm
            -- Pair each `i : Fin k`: if `endP i = a`, join `P i` with `Q (eQ b)` across `(a, b)`;
            -- otherwise `endP i ∈ S'`, splice `P i` with `Q (eQ (endP i))` at `endP i`.
            let matchQ : Fin k → Fin k := fun i =>
              if h : (endP i).val = a then eQ ⟨b, Finset.mem_insert_self b S'⟩
              else eQ ⟨(endP i).val, Finset.mem_insert_of_mem
                (Finset.mem_of_mem_insert_of_ne (endP i).property h)⟩
            have hmatchQ_inj : Function.Injective matchQ := by
              intro i₁ i₂ h
              dsimp only [matchQ] at h
              split_ifs at h with h1 h2 h2
              · exact hendP_inj (Subtype.ext (h1.trans h2.symm))
              · have hval : b = (endP i₂).val := congrArg Subtype.val (eQ.injective h)
                have hmem : (endP i₂).val ∈ S' := Finset.mem_of_mem_insert_of_ne (endP i₂).property h2
                exact False.elim (hb_not_S' (hval ▸ hmem))
              · have hval : (endP i₁).val = b := congrArg Subtype.val (eQ.injective h)
                have hmem : (endP i₁).val ∈ S' := Finset.mem_of_mem_insert_of_ne (endP i₁).property h1
                exact False.elim (hb_not_S' (hval.symm ▸ hmem))
              · have hval := congrArg Subtype.val (eQ.injective h)
                exact hendP_inj (Subtype.ext hval)
            let R : Fin k → List V := fun i =>
              if (endP i).val = a then P i ++ Q (matchQ i)
              else P i ++ (Q (matchQ i)).tail
            have hR_sub : ∀ i v, v ∈ R i → v ∈ P i ∨ v ∈ Q (matchQ i) := by
              intro i v hv
              dsimp only [R] at hv
              split_ifs at hv
              · exact List.mem_append.mp hv
              · rcases List.mem_append.mp hv with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (List.mem_of_mem_tail h2)
            refine ⟨R, ?_, ?_⟩
            · -- Each `R i` is a valid simple `X`-to-`Y` path in `G`.
              intro i
              dsimp only [R]
              split_ifs with ha_eq
              · -- Case `endP i = a`: `P i ++ Q (matchQ i)` across edge `(a, b)`.
                have hQhd : (Q (matchQ i)).head (hQ (matchQ i)).ne_nil = b := by
                  have h1 : startQ (matchQ i) = ⟨b, Finset.mem_insert_self b S'⟩ := by
                    simp only [matchQ, ha_eq, eQ, ↓reduceDIte]
                    exact (Equiv.ofBijective startQ hstartQ_bij).apply_symm_apply _
                  exact congrArg Subtype.val h1
                have hwP : G.IsWalk (P i) := (hP i).1.mono (fun _ _ h => edge_of_deleteEdge h)
                have hwQ : G.IsWalk (Q (matchQ i)) :=
                  (hQ (matchQ i)).1.mono (fun _ _ h => edge_of_deleteEdge h)
                have hwR : G.IsWalk (P i ++ Q (matchQ i)) :=
                  isWalk_append_edge hwP hwQ (by
                    rw [show (P i).getLast (hP i).ne_nil = a from ha_eq, hQhd]; exact hab)
                have hndR : (P i ++ Q (matchQ i)).Nodup := by
                  refine List.nodup_append.mpr ⟨(hP i).2.1, (hQ (matchQ i)).2.1, ?_⟩
                  intro u hu v hv huv
                  subst huv
                  have ⟨huS', hlast, _⟩ := hPQ_inter i (matchQ i) u hu hv
                  have : u = a := hlast.trans ha_eq
                  exact ha_not_S' (this ▸ huS')
                refine ⟨hwR, hndR, ?_, ?_⟩
                · rw [List.head_append_left (hP i).ne_nil]
                  exact (hP i).2.2.1
                · rw [List.getLast_append_right (hQ (matchQ i)).ne_nil]
                  exact (hQ (matchQ i)).2.2.2
              · -- Case `endP i ∈ S'`: `P i ++ (Q (matchQ i)).tail` spliced at `endP i`.
                have hQhd : (Q (matchQ i)).head (hQ (matchQ i)).ne_nil = (endP i).val := by
                  have h1 : startQ (matchQ i) =
                      ⟨(endP i).val, Finset.mem_insert_of_mem
                        (Finset.mem_of_mem_insert_of_ne (endP i).property ha_eq)⟩ := by
                    simp only [matchQ, ha_eq, eQ, ↓reduceDIte]
                    exact (Equiv.ofBijective startQ hstartQ_bij).apply_symm_apply _
                  exact congrArg Subtype.val h1
                have hwP : G.IsWalk (P i) := (hP i).1.mono (fun _ _ h => edge_of_deleteEdge h)
                have hwQ : G.IsWalk (Q (matchQ i)) :=
                  (hQ (matchQ i)).1.mono (fun _ _ h => edge_of_deleteEdge h)
                have hwR : G.IsWalk (P i ++ (Q (matchQ i)).tail) :=
                  isWalk_append_tail hwP hwQ hQhd.symm
                have hndR : (P i ++ (Q (matchQ i)).tail).Nodup := by
                  have hnd_tl : (Q (matchQ i)).tail.Nodup := by
                    cases hq : Q (matchQ i) with
                    | nil => simp
                    | cons x xs => exact (List.nodup_cons.mp (hq ▸ (hQ (matchQ i)).2.1)).2
                  refine List.nodup_append.mpr ⟨(hP i).2.1, hnd_tl, ?_⟩
                  intro u hu v hv huv
                  subst huv
                  have ⟨huS', _, _⟩ := hPQ_inter i (matchQ i) u hu (List.mem_of_mem_tail hv)
                  exact hQ_tl (matchQ i) u hv (Finset.mem_insert_of_mem huS')
                refine ⟨hwR, hndR, ?_, ?_⟩
                · rw [List.head_append_left (hP i).ne_nil]
                  exact (hP i).2.2.1
                · by_cases htl_nil : (Q (matchQ i)).tail = []
                  · have hlast_eq : (P i ++ (Q (matchQ i)).tail).getLast hwR.ne_nil =
                        (P i).getLast (hP i).ne_nil := by simp [htl_nil]
                    have hhd_last : (Q (matchQ i)).head (hQ (matchQ i)).ne_nil =
                        (Q (matchQ i)).getLast (hQ (matchQ i)).ne_nil :=
                      list_head_eq_getLast_of_tail_nil (hQ (matchQ i)).ne_nil htl_nil
                    rw [hlast_eq, show (P i).getLast (hP i).ne_nil = (endP i).val from rfl,
                      ← hQhd, hhd_last]
                    exact (hQ (matchQ i)).2.2.2
                  · rw [List.getLast_append_right htl_nil,
                      list_getLast_tail_eq htl_nil (hQ (matchQ i)).ne_nil]
                    exact (hQ (matchQ i)).2.2.2
            · -- Pairwise vertex-disjointness of `R i` and `R j` (`i ≠ j`).
              intro i j hij v hvi hvj
              rcases hR_sub i v hvi with hvPi | hvQi <;>
              rcases hR_sub j v hvj with hvPj | hvQj
              · exact hP_disj i j hij v hvPi hvPj
              · have ⟨hvS', hlast, hhd⟩ := hPQ_inter i (matchQ j) v hvPi hvQj
                have hva : v ≠ a := fun h => ha_not_S' (h ▸ hvS')
                have hQhd : startQ (matchQ j) = ⟨v, Finset.mem_insert_of_mem hvS'⟩ :=
                  Subtype.ext hhd.symm
                have hQhd_i : startQ (matchQ i) = ⟨v, Finset.mem_insert_of_mem hvS'⟩ := by
                  simp only [matchQ, eQ, endP, ← hlast, hva, ↓reduceDIte]
                  exact (Equiv.ofBijective startQ hstartQ_bij).apply_symm_apply _
                exact hij (hmatchQ_inj (hstartQ_inj (hQhd_i.trans hQhd.symm)))
              · have ⟨hvS', hlast, hhd⟩ := hPQ_inter j (matchQ i) v hvPj hvQi
                have hva : v ≠ a := fun h => ha_not_S' (h ▸ hvS')
                have hQhd : startQ (matchQ i) = ⟨v, Finset.mem_insert_of_mem hvS'⟩ :=
                  Subtype.ext hhd.symm
                have hQhd_j : startQ (matchQ j) = ⟨v, Finset.mem_insert_of_mem hvS'⟩ := by
                  simp only [matchQ, eQ, endP, ← hlast, hva, ↓reduceDIte]
                  exact (Equiv.ofBijective startQ hstartQ_bij).apply_symm_apply _
                exact hij (hmatchQ_inj (hstartQ_inj (hQhd.trans hQhd_j.symm)))
              · exact hQ_disj (matchQ i) (matchQ j) (fun h => hij (hmatchQ_inj h)) v hvQi hvQj

/-! ## Section 2: Bad-Vertex Matroid Closure (`Lemma 6`, Appendix §7.2 `Claims 38–40`) -/

/-- Prefix of a list `p` up to and including the first occurrence of `w`. -/
def prefixTo [DecidableEq V] (p : List V) (w : V) : List V :=
  p.take (p.idxOf w + 1)

/-- Suffix of a list `p` starting at the first occurrence of `w`. -/
def suffixFrom [DecidableEq V] (p : List V) (w : V) : List V :=
  p.drop (p.idxOf w)

/-- Splitting a list `p` at a member `w ∈ p` via `take`/`drop` gives `p.take i ++ w :: p.drop (i+1)`. -/
theorem split_idxOf [DecidableEq V] {p : List V} {w : V} (hw : w ∈ p) :
    p = p.take (p.idxOf w) ++ w :: p.drop (p.idxOf w + 1) := by
  have hi : p.idxOf w < p.length := List.idxOf_lt_length_of_mem hw
  have hget : p[p.idxOf w]'hi = w := List.getElem_idxOf hi
  conv_lhs => rw [← List.take_append_drop (p.idxOf w) p]
  rw [List.drop_eq_getElem_cons hi, hget]

/-- `prefixTo p w = p.take (p.idxOf w) ++ [w]` whenever `w ∈ p`. -/
theorem prefixTo_eq [DecidableEq V] {p : List V} {w : V} (hw : w ∈ p) :
    prefixTo p w = p.take (p.idxOf w) ++ [w] := by
  unfold prefixTo
  have hi : p.idxOf w < p.length := List.idxOf_lt_length_of_mem hw
  rw [List.take_succ_eq_append_getElem hi, List.getElem_idxOf hi]

/-- `suffixFrom p w = w :: p.drop (p.idxOf w + 1)` whenever `w ∈ p`. -/
theorem suffixFrom_eq [DecidableEq V] {p : List V} {w : V} (hw : w ∈ p) :
    suffixFrom p w = w :: p.drop (p.idxOf w + 1) := by
  unfold suffixFrom
  have hi : p.idxOf w < p.length := List.idxOf_lt_length_of_mem hw
  rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf hi]

/-- For a `Nodup` list `p` and `w ∈ p`, `x ∈ prefixTo p w` implies `x ∈ p` and
`p.idxOf x ≤ p.idxOf w`. -/
theorem idxOf_le_of_mem_prefixTo [DecidableEq V] {p : List V} {w x : V}
    (hnd : p.Nodup) (hx : x ∈ prefixTo p w) :
    x ∈ p ∧ p.idxOf x ≤ p.idxOf w := by
  unfold prefixTo at hx
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hx
  have hj_le : j ≤ p.idxOf w := by
    have h1 : j < min (p.idxOf w + 1) p.length := by simpa [List.length_take] using hj_lt
    omega
  have hj_p : j < p.length := by
    have h1 : j < min (p.idxOf w + 1) p.length := by simpa [List.length_take] using hj_lt
    omega
  have hget : p[j]'hj_p = x := by simpa [List.getElem_take] using hj_eq
  have hxp : x ∈ p := hget ▸ List.getElem_mem hj_p
  have hidx : p.idxOf x = j := by rw [← hget]; exact List.Nodup.idxOf_getElem hnd j hj_p
  exact ⟨hxp, hidx ▸ hj_le⟩

/-- For a `Nodup` list `p` and `w ∈ p`, `x ∈ suffixFrom p w` implies `x ∈ p` and
`p.idxOf w ≤ p.idxOf x`. -/
theorem le_idxOf_of_mem_suffixFrom [DecidableEq V] {p : List V} {w x : V}
    (hnd : p.Nodup) (hw : w ∈ p) (hx : x ∈ suffixFrom p w) :
    x ∈ p ∧ p.idxOf w ≤ p.idxOf x := by
  unfold suffixFrom at hx
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hx
  have hj_p : p.idxOf w + j < p.length := by
    have h1 : j < p.length - p.idxOf w := by simpa [List.length_drop] using hj_lt
    have h2 : p.idxOf w < p.length := List.idxOf_lt_length_of_mem hw
    omega
  have hget : p[p.idxOf w + j]'hj_p = x := by simpa [List.getElem_drop] using hj_eq
  have hxp : x ∈ p := hget ▸ List.getElem_mem hj_p
  have hidx : p.idxOf x = p.idxOf w + j := by
    rw [← hget]; exact List.Nodup.idxOf_getElem hnd (p.idxOf w + j) hj_p
  exact ⟨hxp, by omega⟩

/-- Splicing the prefix of an `X`-to-`Y₁` path `p₁` up to `z` with the suffix of an `X₂`-to-`Y`
path `p₂` from `z` produces a simple `X`-to-`Y` path whose vertices lie in
`prefixTo p₁ z ∪ suffixFrom p₂ z`. -/
theorem splice_xy_path [DecidableEq V] {G : DiGraph V} {X Y₁ X₂ Y : Finset V}
    {p₁ p₂ : List V} {z : V}
    (hp₁ : G.IsXYPath X Y₁ p₁) (hp₂ : G.IsXYPath X₂ Y p₂)
    (hz₁ : z ∈ p₁) (hz₂ : z ∈ p₂) :
    ∃ r : List V, G.IsXYPath X Y r ∧
      ∀ v, v ∈ r → v ∈ prefixTo p₁ z ∨ v ∈ suffixFrom p₂ z := by
  have hsp₁ := isWalk_split (split_idxOf hz₁ ▸ hp₁.1)
  have hsp₂ := isWalk_split (split_idxOf hz₂ ▸ hp₂.1)
  have hpre_w : G.IsWalk (prefixTo p₁ z) := by rw [prefixTo_eq hz₁]; exact hsp₁.1
  have hsuf_w : G.IsWalk (suffixFrom p₂ z) := by rw [suffixFrom_eq hz₂]; exact hsp₂.2
  have hEq : (prefixTo p₁ z).getLast hpre_w.ne_nil = (suffixFrom p₂ z).head hsuf_w.ne_nil := by
    simp [prefixTo_eq hz₁, suffixFrom_eq hz₂]
  have hwalk := isWalk_append_tail hpre_w hsuf_w hEq
  obtain ⟨r, hr_w, hr_nd, hr_hd, hr_last, hr_sub⟩ := walk_to_simple _ hwalk
  refine ⟨r, ⟨hr_w, hr_nd, ?_, ?_⟩, ?_⟩
  · rw [hr_hd, List.head_append_left hpre_w.ne_nil]
    have h1 : (prefixTo p₁ z).head hpre_w.ne_nil = p₁.head hp₁.ne_nil := by
      unfold prefixTo
      exact List.head_take hpre_w.ne_nil
    rw [h1]; exact hp₁.2.2.1
  · rw [hr_last]
    have hsuf_last : (suffixFrom p₂ z).getLast hsuf_w.ne_nil = p₂.getLast hp₂.ne_nil := by
      unfold suffixFrom
      exact List.getLast_drop hsuf_w.ne_nil
    by_cases htl : (suffixFrom p₂ z).tail = []
    · have h1 : (prefixTo p₁ z ++ (suffixFrom p₂ z).tail).getLast hwalk.ne_nil =
          (prefixTo p₁ z).getLast hpre_w.ne_nil := by simp [htl]
      rw [h1, hEq, list_head_eq_getLast_of_tail_nil hsuf_w.ne_nil htl, hsuf_last]
      exact hp₂.2.2.2
    · rw [List.getLast_append_right htl, list_getLast_tail_eq htl hsuf_w.ne_nil, hsuf_last]
      exact hp₂.2.2.2
  · intro v hv
    rcases List.mem_append.mp (hr_sub v hv) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)

/-- Helper: given `l` pairwise vertex-disjoint `X`-to-`Z` paths and a vertex cut `C` of size `l`
separating `X` and `Z`, every path contains a UNIQUE vertex of `C`, and every vertex of `C` lies
on a UNIQUE path in the family. -/
theorem disjointPaths_cut_unique [DecidableEq V] {G : DiGraph V} {X Z C : Finset V} {l : Nat}
    {P : Fin l → List V}
    (hP : ∀ i, G.IsXYPath X Z (P i))
    (hdisj : ∀ i j, i ≠ j → ∀ v, v ∈ P i → v ∉ P j)
    (hC : G.IsVertexCut X Z C) (hCcard : C.card = l) :
    ∃ f : Fin l → V,
      (∀ i, f i ∈ C ∧ f i ∈ P i) ∧
      (∀ i v, v ∈ C → v ∈ P i → v = f i) ∧
      (∀ c ∈ C, ∃! i : Fin l, f i = c) := by
  have hex : ∀ i : Fin l, ∃ v ∈ C, v ∈ P i := fun i => hC (P i) (hP i)
  choose f hfC hfP using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hdisj i j hne (f i) (hfP i) (hij ▸ hfP j)
  have himg : Finset.univ.image f = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      exact hfC i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hCcard]
  refine ⟨f, fun i => ⟨hfC i, hfP i⟩, ?_, ?_⟩
  · intro i v hvC hvP
    have hv_img : v ∈ Finset.univ.image f := himg.symm ▸ hvC
    rcases Finset.mem_image.mp hv_img with ⟨j, _, rfl⟩
    by_cases hij : j = i
    · subst hij; rfl
    · exact False.elim (hdisj j i hij (f j) (hfP j) hvP)
  · intro c hc
    have hc_img : c ∈ Finset.univ.image f := himg.symm ▸ hc
    rcases Finset.mem_image.mp hc_img with ⟨i, _, rfl⟩
    exact ⟨i, rfl, fun j hj => hinj hj⟩

/-- An output vertex `v` is **bad** for `Y` (with respect to inputs `X`) if adding `v` to `Y` does
not strictly increase the maximum number of pairwise vertex-disjoint `X`-to-`Y` paths. -/
def IsBadOutput [Fintype V] [DecidableEq V] (G : DiGraph V) (X Y : Finset V) (v : V) : Prop :=
  G.maxDisjointPaths X (insert v Y) ≤ G.maxDisjointPaths X Y

/-- Monotonicity of `maxDisjointPaths` in the right endpoint set `Y`. -/
theorem maxDisjointPaths_mono_right [Fintype V] (G : DiGraph V) (X : Finset V)
    {Y₁ Y₂ : Finset V} (hsub : Y₁ ⊆ Y₂) :
    G.maxDisjointPaths X Y₁ ≤ G.maxDisjointPaths X Y₂ := by
  apply le_maxDisjointPaths_of_hasDisjointPaths
  obtain ⟨P, hP, hdisj⟩ := G.hasDisjointPaths_maxDisjointPaths X Y₁
  exact ⟨P, fun i => (hP i).mono (fun _ _ h => h) subset_rfl hsub, hdisj⟩

/-- **Claim 38 (Appendix §7.2):** In the two-bad-vertex contradiction configuration, on the solid
path `P'` containing the blue star `b*`, the unique red-cut vertex `r'` appears strictly after `b*`
(`P'.idxOf b* < P'.idxOf r'`). -/
theorem claim38_blue_star_before_red [DecidableEq V] {G : DiGraph V}
    {X Y Z₁ R : Finset V} {v₂ : V} {P' R₁ : List V} {bStar r' : V}
    (hP' : G.IsXYPath X Y P')
    (hR₁_w : G.IsXYPath X Z₁ R₁)
    (hR_cut : G.IsVertexCut X (insert v₂ Y) R)
    (hb_P' : bStar ∈ P') (hb_R₁ : bStar ∈ R₁) (hr'_P' : r' ∈ P')
    (hR₁_no_R : ∀ v, v ∈ R₁ → v ∉ R)
    (hP'_uniq_R : ∀ v, v ∈ R → v ∈ P' → v = r') :
    P'.idxOf bStar < P'.idxOf r' := by
  have hne : bStar ≠ r' := by
    intro heq
    have hr'_R : r' ∈ R := by
      obtain ⟨v, hvR, hvP'⟩ := hR_cut P' (hP'.mono (fun _ _ h => h) subset_rfl (Finset.subset_insert v₂ Y))
      exact hP'_uniq_R v hvR hvP' ▸ hvR
    exact hR₁_no_R bStar hb_R₁ (heq ▸ hr'_R)
  by_contra hle
  have hlt : P'.idxOf r' < P'.idxOf bStar := by
    have hne_idx : P'.idxOf r' ≠ P'.idxOf bStar := by
      intro hidx
      have h1 := List.idxOf_lt_length_of_mem hr'_P'
      have h2 := List.idxOf_lt_length_of_mem hb_P'
      have hget1 := List.getElem_idxOf h1
      have hget2 := List.getElem_idxOf h2
      have : r' = bStar := by rw [← hget1, ← hget2]; congr 1
      exact hne this.symm
    omega
  -- Splice `prefixTo R₁ bStar` with `suffixFrom P' bStar` to get an `X`-to-`Y` path avoiding `R`.
  obtain ⟨pStar, hpStar, hpStar_sub⟩ := splice_xy_path hR₁_w hP' hb_R₁ hb_P'
  obtain ⟨u, huR, hupStar⟩ :=
    hR_cut pStar (hpStar.mono (fun _ _ h => h) subset_rfl (Finset.subset_insert v₂ Y))
  rcases hpStar_sub u hupStar with hu_pre | hu_suf
  · have ⟨huR₁, _⟩ := idxOf_le_of_mem_prefixTo hR₁_w.nodup hu_pre
    exact hR₁_no_R u huR₁ huR
  · have ⟨huP', hidx⟩ := le_idxOf_of_mem_suffixFrom hP'.nodup hb_P' hu_suf
    have hu_eq : u = r' := hP'_uniq_R u huR huP'
    subst hu_eq
    omega

/-- **Claim 39 (Appendix §7.2):** Symmetrically, on the solid path `P''` containing the red star
`r*`, the unique blue-cut vertex `b''` appears strictly after `r*`
(`P''.idxOf r* < P''.idxOf b''`). -/
theorem claim39_red_star_before_blue [DecidableEq V] {G : DiGraph V}
    {X Y Z₂ B : Finset V} {v₁ : V} {P'' R₂ : List V} {rStar b'' : V}
    (hP'' : G.IsXYPath X Y P'')
    (hR₂_w : G.IsXYPath X Z₂ R₂)
    (hB_cut : G.IsVertexCut X (insert v₁ Y) B)
    (hr_P'' : rStar ∈ P'') (hr_R₂ : rStar ∈ R₂) (hb''_P'' : b'' ∈ P'')
    (hR₂_no_B : ∀ v, v ∈ R₂ → v ∉ B)
    (hP''_uniq_B : ∀ v, v ∈ B → v ∈ P'' → v = b'') :
    P''.idxOf rStar < P''.idxOf b'' :=
  claim38_blue_star_before_red (R := B) (v₂ := v₁)
    hP'' hR₂_w hB_cut hr_P'' hr_R₂ hb''_P'' hR₂_no_B hP''_uniq_B

/-- **Claim 40 (Appendix §7.2 — Alternating Direction Step):**
Given a solid path `P` with blue vertex `b` strictly before red vertex `r`, and a dotted path `Q`
meeting `P` at `r` with unique blue vertex `b'` on `Q`, `b'` MUST appear strictly before `r` on `Q`
(so the walk traverses dotted segments backwards toward the inputs); symmetrically, entering a new
solid path `P'` at `b'` forces its red vertex `r'` to appear strictly after `b'` on `P'` (so the
walk traverses every solid segment forwards toward the outputs). -/
theorem claim40_alternating_direction_step [DecidableEq V] {G : DiGraph V}
    {X Y C : Finset V} {v_extra : V} {P Q : List V} {c_P c_Q z : V}
    (hP : G.IsXYPath X Y P) (hQ : G.IsXYPath X Y Q)
    (hC_cut : G.IsVertexCut X (insert v_extra Y) C)
    (hzP : z ∈ P) (hzQ : z ∈ Q)
    (hcP : c_P ∈ P) (hcQ : c_Q ∈ Q)
    (hP_uniq : ∀ v, v ∈ C → v ∈ P → v = c_P)
    (hQ_uniq : ∀ v, v ∈ C → v ∈ Q → v = c_Q)
    (hord_P : P.idxOf c_P < P.idxOf z)
    (hne_Q : c_Q ≠ z) :
    Q.idxOf c_Q < Q.idxOf z := by
  by_contra hle
  have hlt : Q.idxOf z < Q.idxOf c_Q := by
    have hne_idx : Q.idxOf z ≠ Q.idxOf c_Q := by
      intro hidx
      have h1 := List.idxOf_lt_length_of_mem hzQ
      have h2 := List.idxOf_lt_length_of_mem hcQ
      have : z = c_Q := by rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]; congr 1
      exact hne_Q this.symm
    omega
  -- Splice `prefixTo Q z` with `suffixFrom P z`: avoids `C`, contradicting `hC_cut`!
  obtain ⟨pStar, hpStar, hpStar_sub⟩ := splice_xy_path hQ hP hzQ hzP
  obtain ⟨u, huC, hupStar⟩ :=
    hC_cut pStar (hpStar.mono (fun _ _ h => h) subset_rfl (Finset.subset_insert v_extra Y))
  rcases hpStar_sub u hupStar with hu_pre | hu_suf
  · have ⟨huQ, hidx⟩ := idxOf_le_of_mem_prefixTo hQ.nodup hu_pre
    have hu_eq : u = c_Q := hQ_uniq u huC huQ
    subst hu_eq
    omega
  · have ⟨huP, hidx⟩ := le_idxOf_of_mem_suffixFrom hP.nodup hzP hu_suf
    have hu_eq : u = c_P := hP_uniq u huC huP
    subst hu_eq
    omega

/-- **Lemma 6 Two-Vertex Base Case (Appendix §7.2):**
If `v₁` and `v₂` are both bad for `Y`, then adding `{v₁, v₂}` to `Y` cannot increase the maximum
number of pairwise vertex-disjoint paths from `X`. -/
theorem lemma6_two_bad_vertices [Fintype V] [DecidableEq V] (G : DiGraph V)
    (X Y : Finset V) {v₁ v₂ : V}
    (hb₁ : G.IsBadOutput X Y v₁) (hb₂ : G.IsBadOutput X Y v₂) :
    G.maxDisjointPaths X (insert v₁ (insert v₂ Y)) ≤ G.maxDisjointPaths X Y := by
  unfold IsBadOutput at hb₁ hb₂
  by_cases heq : v₁ = v₂
  · subst heq; simpa using hb₁
  by_cases hv₁Y : v₁ ∈ Y
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hv₁Y)]; exact hb₂
  by_cases hv₂Y : v₂ ∈ Y
  · rw [Finset.insert_eq_of_mem hv₂Y]; exact hb₁
  set l := G.maxDisjointPaths X Y with hl_def
  by_contra hgt
  push Not at hgt
  have hhas : G.HasDisjointPaths X (insert v₁ (insert v₂ Y)) (l + 1) := by
    obtain ⟨F, hF, hFdisj⟩ := G.hasDisjointPaths_maxDisjointPaths X (insert v₁ (insert v₂ Y))
    refine ⟨fun i => F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hgt⟩,
      fun i => hF _,
      fun i j hij v hvi hvj =>
        hFdisj _ _ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) v hvi hvj⟩
  obtain ⟨F, hF, hFdisj⟩ := hhas
  -- Both `v₁` and `v₂` must appear as endpoints of paths in `F`.
  have hex₁ : ∃ i₁ : Fin (l + 1), (F i₁).getLast (hF i₁).ne_nil = v₁ := by
    by_contra hno
    push Not at hno
    have hsub : G.HasDisjointPaths X (insert v₂ Y) (l + 1) := by
      refine ⟨F, fun i => ⟨(hF i).1, (hF i).2.1, (hF i).2.2.1, ?_⟩, hFdisj⟩
      exact Finset.mem_of_mem_insert_of_ne (hF i).2.2.2 (hno i)
    have hle := le_maxDisjointPaths_of_hasDisjointPaths hsub
    omega
  have hex₂ : ∃ i₂ : Fin (l + 1), (F i₂).getLast (hF i₂).ne_nil = v₂ := by
    by_contra hno
    push Not at hno
    have hsub : G.HasDisjointPaths X (insert v₁ Y) (l + 1) := by
      refine ⟨F, fun i => ⟨(hF i).1, (hF i).2.1, (hF i).2.2.1, ?_⟩, hFdisj⟩
      rcases Finset.mem_insert.mp (hF i).2.2.2 with h1 | h2
      · exact Finset.mem_insert_self v₁ Y |> fun h => h1 ▸ h
      · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne h2 (hno i))
    have hle := le_maxDisjointPaths_of_hasDisjointPaths hsub
    omega
  obtain ⟨i₁, hi₁⟩ := hex₁
  obtain ⟨i₂, hi₂⟩ := hex₂
  have hi₁₂ : i₁ ≠ i₂ := fun h => heq (hi₁.symm.trans (h ▸ hi₂))
  -- In particular `l ≥ 1`, because `i₁ ≠ i₂` in `Fin (l + 1)` forces `l + 1 ≥ 2`.
  have hl_pos : 1 ≤ l := by
    have : 2 ≤ l + 1 := by
      have hcard : ({i₁, i₂} : Finset (Fin (l + 1))).card = 2 := Finset.card_pair hi₁₂
      have hle := Finset.card_le_univ ({i₁, i₂} : Finset (Fin (l + 1)))
      rw [hcard, Fintype.card_fin] at hle
      exact hle
    omega
  -- Solid paths `P : Fin l → List V` from `X` to `Y`.
  obtain ⟨P, hP, hPdisj⟩ := G.hasDisjointPaths_maxDisjointPaths X Y
  -- By Menger's Theorem, blue cut `B` (size `l`) for `Y ∪ {v₁}` and red cut `R` (size `l`) for `Y ∪ {v₂}`.
  have hB_min : G.minVertexCut X (insert v₁ Y) = l := by
    rw [← G.menger_vertex_theorem X (insert v₁ Y)]
    exact le_antisymm hb₁ (G.maxDisjointPaths_mono_right X (Finset.subset_insert v₁ Y))
  have hR_min : G.minVertexCut X (insert v₂ Y) = l := by
    rw [← G.menger_vertex_theorem X (insert v₂ Y)]
    exact le_antisymm hb₂ (G.maxDisjointPaths_mono_right X (Finset.subset_insert v₂ Y))
  obtain ⟨B, hBcut, hBcard⟩ := G.exists_minVertexCut X (insert v₁ Y)
  obtain ⟨R, hRcut, hRcard⟩ := G.exists_minVertexCut X (insert v₂ Y)
  rw [hB_min] at hBcard
  rw [hR_min] at hRcard
  -- Every solid path `P s` has a unique blue vertex `bP s ∈ B` and unique red vertex `rP s ∈ R`.
  obtain ⟨bP, hbP_mem, hbP_uniq, hbP_bij⟩ := disjointPaths_cut_unique
    (fun s => (hP s).mono (fun _ _ h => h) subset_rfl (Finset.subset_insert v₁ Y)) hPdisj hBcut hBcard
  obtain ⟨rP, hrP_mem, hrP_uniq, hrP_bij⟩ := disjointPaths_cut_unique
    (fun s => (hP s).mono (fun _ _ h => h) subset_rfl (Finset.subset_insert v₂ Y)) hPdisj hRcut hRcard
  -- Index the `l` paths of `F` excluding `i₂` (forming `{Q₁..Q_{l-1}, R₁}`) and excluding `i₁` (`{Q₁..Q_{l-1}, R₂}`).
  let dropIdx (j₀ : Fin (l + 1)) : Fin l ↪ Fin (l + 1) := j₀.succAboveEmb
  have hdrop_ne : ∀ j₀ t, dropIdx j₀ t ≠ j₀ := fun j₀ t => j₀.succAbove_ne t
  have hdrop_surj : ∀ j₀ (i : Fin (l + 1)), i ≠ j₀ → ∃ t : Fin l, dropIdx j₀ t = i :=
    fun j₀ i hne => Fin.exists_succAbove_eq hne
  -- Paths `FB t := F (dropIdx i₂ t)` all land in `Y ∪ {v₁}`.
  let FB : Fin l → List V := fun t => F (dropIdx i₂ t)
  have hFB : ∀ t, G.IsXYPath X (insert v₁ Y) (FB t) := by
    intro t
    have hne2 : dropIdx i₂ t ≠ i₂ := hdrop_ne i₂ t
    have hlast_ne2 : (FB t).getLast (hF _).ne_nil ≠ v₂ := by
      intro h
      exact hFdisj (dropIdx i₂ t) i₂ hne2 v₂ (h ▸ List.getLast_mem _) (hi₂ ▸ List.getLast_mem _)
    refine ⟨(hF _).1, (hF _).2.1, (hF _).2.2.1, ?_⟩
    rcases Finset.mem_insert.mp (hF _).2.2.2 with h1 | h2
    · exact h1 ▸ Finset.mem_insert_self v₁ Y
    · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne h2 hlast_ne2)
  have hFB_disj : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ v, v ∈ FB t₁ → v ∉ FB t₂ :=
    fun t₁ t₂ hne => hFdisj _ _ (fun h => hne ((dropIdx i₂).injective h))
  -- Paths `FR t := F (dropIdx i₁ t)` all land in `Y ∪ {v₂}`.
  let FR : Fin l → List V := fun t => F (dropIdx i₁ t)
  have hFR : ∀ t, G.IsXYPath X (insert v₂ Y) (FR t) := by
    intro t
    have hne1 : dropIdx i₁ t ≠ i₁ := hdrop_ne i₁ t
    have hlast_ne1 : (FR t).getLast (hF _).ne_nil ≠ v₁ := by
      intro h
      exact hFdisj (dropIdx i₁ t) i₁ hne1 v₁ (h ▸ List.getLast_mem _) (hi₁ ▸ List.getLast_mem _)
    refine ⟨(hF _).1, (hF _).2.1, (hF _).2.2.1, ?_⟩
    exact Finset.mem_of_mem_insert_of_ne (hF _).2.2.2 hlast_ne1
  have hFR_disj : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ v, v ∈ FR t₁ → v ∉ FR t₂ :=
    fun t₁ t₂ hne => hFdisj _ _ (fun h => hne ((dropIdx i₁).injective h))
  -- Unique blue vertex on each `FB t` and unique red vertex on each `FR t`.
  obtain ⟨bF, hbF_mem, hbF_uniq, hbF_bij⟩ := disjointPaths_cut_unique hFB hFB_disj hBcut hBcard
  obtain ⟨rF, hrF_mem, hrF_uniq, hrF_bij⟩ := disjointPaths_cut_unique hFR hFR_disj hRcut hRcard
  -- Locate `R₁ = F i₁` inside `FB` and `R₂ = F i₂` inside `FR`.
  obtain ⟨t₁, ht₁⟩ := hdrop_surj i₂ i₁ hi₁₂
  obtain ⟨t₂, ht₂⟩ := hdrop_surj i₁ i₂ hi₁₂.symm
  let bStar := bF t₁
  let rStar := rF t₂
  have hbStar_R₁ : bStar ∈ F i₁ := by simpa [FB, ht₁] using (hbF_mem t₁).2
  have hrStar_R₂ : rStar ∈ F i₂ := by simpa [FR, ht₂] using (hrF_mem t₂).2
  -- `R₁ = F i₁` avoids `R` completely, and `R₂ = F i₂` avoids `B` completely!
  have hR₁_no_R : ∀ v, v ∈ F i₁ → v ∉ R := by
    intro v hv1 hvR
    obtain ⟨t, ht, _⟩ := hrF_bij v hvR
    exact hFdisj i₁ (dropIdx i₁ t) (hdrop_ne i₁ t).symm v hv1 (ht ▸ (hrF_mem t).2)
  have hR₂_no_B : ∀ v, v ∈ F i₂ → v ∉ B := by
    intro v hv2 hvB
    obtain ⟨t, ht, _⟩ := hbF_bij v hvB
    exact hFdisj i₂ (dropIdx i₂ t) (hdrop_ne i₂ t).symm v hv2 (ht ▸ (hbF_mem t).2)
  -- Solid path index `s₀` containing `bStar`.
  obtain ⟨s₀, hs₀, _⟩ := hbP_bij bStar (hbF_mem t₁).1
  -- Domain `D := { s : Fin l | (P s).idxOf (bP s) < (P s).idxOf (rP s) }`.
  let D : Finset (Fin l) := Finset.univ.filter (fun s => (P s).idxOf (bP s) < (P s).idxOf (rP s))
  -- Claim 38: `s₀ ∈ D`.
  have hs₀_D : s₀ ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, ?_⟩
    rw [hs₀]
    exact claim38_blue_star_before_red (R := R) (v₂ := v₂)
      (hP s₀) (hF i₁) hRcut (hs₀ ▸ (hbP_mem s₀).2) hbStar_R₁ (hrP_mem s₀).2 hR₁_no_R (hrP_uniq s₀)
  -- Claim 39: for every `s ∈ D`, `rP s ≠ rStar`.
  have hno_rStar : ∀ s ∈ D, rP s ≠ rStar := by
    intro s hsD hEq
    have hord := (Finset.mem_filter.mp hsD).2
    have hrev : (P s).idxOf (rP s) < (P s).idxOf (bP s) := by
      rw [hEq]
      exact claim39_red_star_before_blue (B := B) (v₁ := v₁)
        (hP s) (hF i₂) hBcut (hEq ▸ (hrP_mem s).2) hrStar_R₂ (hbP_mem s).2 hR₂_no_B (hbP_uniq s)
    omega
  -- Every `s ∈ D` maps via its dotted path `Q` (`rP s ∈ Q`) to a unique next solid path `step s ∈ D \ {s₀}`!
  have hstep_ex : ∀ s ∈ D, ∃ s' ∈ D, s' ≠ s₀ ∧
      ∃ q : Fin (l + 1), q ≠ i₁ ∧ q ≠ i₂ ∧ rP s ∈ F q ∧ bP s' ∈ F q := by
    intro s hsD
    have hord_s : (P s).idxOf (bP s) < (P s).idxOf (rP s) := (Finset.mem_filter.mp hsD).2
    -- `rP s ∈ R` lies on a unique `FR t = F (dropIdx i₁ t)`.
    obtain ⟨tR, htR, _⟩ := hrF_bij (rP s) (hrP_mem s).1
    let q : Fin (l + 1) := dropIdx i₁ tR
    have hq_ne1 : q ≠ i₁ := hdrop_ne i₁ tR
    have hq_ne2 : q ≠ i₂ := by
      intro hq2
      have ht_eq : tR = t₂ := (dropIdx i₁).injective (hq2.trans ht₂.symm)
      exact hno_rStar s hsD (htR.symm.trans (ht_eq ▸ rfl))
    -- `F q` is a dotted path: its endpoint lies in `Y`!
    have hFq_Y : G.IsXYPath X Y (F q) := by
      have hne_v1 : (F q).getLast (hF q).ne_nil ≠ v₁ := fun h =>
        hFdisj q i₁ hq_ne1 v₁ (h ▸ List.getLast_mem _) (hi₁ ▸ List.getLast_mem _)
      have hne_v2 : (F q).getLast (hF q).ne_nil ≠ v₂ := fun h =>
        hFdisj q i₂ hq_ne2 v₂ (h ▸ List.getLast_mem _) (hi₂ ▸ List.getLast_mem _)
      refine ⟨(hF q).1, (hF q).2.1, (hF q).2.2.1, ?_⟩
      exact Finset.mem_of_mem_insert_of_ne (Finset.mem_of_mem_insert_of_ne (hF q).2.2.2 hne_v1) hne_v2
    -- Locate `q` inside `FB` to read off its unique blue vertex `bQ`.
    obtain ⟨tB, htB⟩ := hdrop_surj i₂ q hq_ne2
    let bQ := bF tB
    have hr_Fq : rP s ∈ F q := htR ▸ (hrF_mem tR).2
    have hbQ_Fq : bQ ∈ F q := by simpa [FB, htB] using (hbF_mem tB).2
    have hbQ_uniq : ∀ v, v ∈ B → v ∈ F q → v = bQ := by
      intro v hvB hvFq; exact hbF_uniq tB v hvB (by simpa [FB, htB] using hvFq)
    have hr_uniq_Fq : ∀ v, v ∈ R → v ∈ F q → v = rP s := by
      intro v hvR hvFq; exact (hrF_uniq tR v hvR hvFq).trans htR
    -- `rP s ≠ bQ` because `rP s ≠ bP s` and `bP s` is the unique blue vertex on `P s`!
    have hne_bQ_r : bQ ≠ rP s := by
      intro heq
      have hr_B : rP s ∈ B := heq ▸ (hbF_mem tB).1
      have : rP s = bP s := hbP_uniq s (rP s) hr_B (hrP_mem s).2
      rw [this] at hord_s
      omega
    -- Claim 40 (Step 1 — dotted segment goes backwards): `(F q).idxOf bQ < (F q).idxOf (rP s)`.
    have hord_Q : (F q).idxOf bQ < (F q).idxOf (rP s) :=
      claim40_alternating_direction_step (C := B) (v_extra := v₁)
        (hP s) hFq_Y hBcut (hrP_mem s).2 hr_Fq (hbP_mem s).2 hbQ_Fq
        (hbP_uniq s) hbQ_uniq hord_s hne_bQ_r
    -- Locate the unique solid path `P s'` containing `bQ`.
    obtain ⟨s', hs', _⟩ := hbP_bij bQ (hbF_mem tB).1
    have hs'_ne0 : s' ≠ s₀ := by
      intro heq
      have hbStar_Fq : bStar ∈ F q := (hs₀.symm.trans (heq ▸ hs')) ▸ hbQ_Fq
      exact hFdisj q i₁ hq_ne1 bStar hbStar_Fq hbStar_R₁
    -- `rP s' ≠ bQ` because `rP s` is the unique red vertex on `F q`, and `bQ ≠ rP s`.
    have hne_r'_bQ : rP s' ≠ bQ := by
      intro heq
      have hbQ_R : bQ ∈ R := heq ▸ (hrP_mem s').1
      exact hne_bQ_r (hr_uniq_Fq bQ hbQ_R hbQ_Fq)
    -- Claim 40 (Step 2 — next solid segment goes forwards): `(P s').idxOf (bP s') < (P s').idxOf (rP s')`.
    -- Apply `claim40_alternating_direction_step` with `C := R`, `P := F q`, `Q := P s'`... wait:
    -- on `F q`, `bQ` is BEFORE `rP s`, so `prefixTo (F q) bQ` avoids `R`;
    -- if `rP s'` were BEFORE `bQ` on `P s'`, then `suffixFrom (P s') bQ` would avoid `R`,
    -- and splicing `prefixTo (F q) bQ` with `suffixFrom (P s') bQ` contradicts `hRcut`!
    have hord_s' : (P s').idxOf (bP s') < (P s').idxOf (rP s') := by
      rw [hs']
      by_contra hle
      have hlt : (P s').idxOf (rP s') < (P s').idxOf bQ := by
        have hne_idx : (P s').idxOf (rP s') ≠ (P s').idxOf bQ := by
          intro hidx
          have h1 := List.idxOf_lt_length_of_mem (hrP_mem s').2
          have h2 := List.idxOf_lt_length_of_mem (hs' ▸ (hbP_mem s').2)
          have : rP s' = bQ := by rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]; congr 1
          exact hne_r'_bQ this
        omega
      obtain ⟨pStar, hpStar, hpStar_sub⟩ :=
        splice_xy_path hFq_Y (hP s') hbQ_Fq (hs' ▸ (hbP_mem s').2)
      obtain ⟨u, huR, hupStar⟩ :=
        hRcut pStar (hpStar.mono (fun _ _ h => h) subset_rfl (Finset.subset_insert v₂ Y))
      rcases hpStar_sub u hupStar with hu_pre | hu_suf
      · have ⟨huQ, hidx⟩ := idxOf_le_of_mem_prefixTo hFq_Y.nodup hu_pre
        have hu_eq : u = rP s := hr_uniq_Fq u huR huQ
        subst hu_eq
        omega
      · have ⟨huP', hidx⟩ := le_idxOf_of_mem_suffixFrom (hP s').nodup (hs' ▸ (hbP_mem s').2) hu_suf
        have hu_eq : u = rP s' := hrP_uniq s' u huR huP'
        subst hu_eq
        omega
    exact ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', hord_s'⟩, hs'_ne0,
      q, hq_ne1, hq_ne2, hr_Fq, hs' ▸ hbQ_Fq⟩
  -- Package `step : D → D \ {s₀}` and prove injectivity -> finite pigeonhole contradiction!
  let step : {s : Fin l // s ∈ D} → {s : Fin l // s ∈ D} :=
    fun x => ⟨(hstep_ex x.val x.property).choose, (hstep_ex x.val x.property).choose_spec.1⟩
  have hstep_ne0 : ∀ x, (step x).val ≠ s₀ :=
    fun x => (hstep_ex x.val x.property).choose_spec.2.1
  have hstep_inj : Function.Injective step := by
    intro x y hxy
    have hs_eq : (step x).val = (step y).val := congrArg Subtype.val hxy
    obtain ⟨qx, hqx_ne1, _, hrx, hbx⟩ := (hstep_ex x.val x.property).choose_spec.2.2
    obtain ⟨qy, _, _, hry, hby⟩ := (hstep_ex y.val y.property).choose_spec.2.2
    have hq_eq : qx = qy := by
      by_contra hne
      exact hFdisj qx qy hne (bP (step x).val) hbx (hs_eq ▸ hby)
    subst hq_eq
    have hr_eq : rP x.val = rP y.val := by
      obtain ⟨tR, htR⟩ := hdrop_surj i₁ qx hqx_ne1
      have h1 := hrF_uniq tR (rP x.val) (hrP_mem x.val).1 (by simpa [FR, htR] using hrx)
      have h2 := hrF_uniq tR (rP y.val) (hrP_mem y.val).1 (by simpa [FR, htR] using hry)
      exact h1.trans h2.symm
    have hxy_val : x.val = y.val := by
      by_contra hne
      exact hPdisj x.val y.val hne (rP x.val) (hrP_mem x.val).2 (hr_eq ▸ (hrP_mem y.val).2)
    exact Subtype.ext hxy_val
  -- An injective function from a finite type into itself excluding `⟨s₀, hs₀_D⟩` is impossible!
  have hbij : Function.Bijective step :=
    (Fintype.bijective_iff_injective_and_card step).mpr ⟨hstep_inj, rfl⟩
  obtain ⟨x, hx⟩ := hbij.2 ⟨s₀, hs₀_D⟩
  exact hstep_ne0 x (congrArg Subtype.val hx)

/-- **Lemma 6 (Bad-Vertex Matroid Closure, Gál–Hansen–Koucký–Pudlák–Viola 2012/2013):**
If `V ⊆ W \ Y` is any set of output vertices that are each individually bad for `Y` (adding any
single `v ∈ V` to `Y` does not increase `maxDisjointPaths G X`), then adding the entire set `V`
simultaneously does not increase `maxDisjointPaths G X` either. -/
theorem lemma6_bad_vertex_matroid_closure [Fintype V] [DecidableEq V] (G : DiGraph V)
    (X Y U : Finset V) (hbad : ∀ v ∈ U, G.IsBadOutput X Y v) :
    G.maxDisjointPaths X (Y ∪ U) ≤ G.maxDisjointPaths X Y := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | h n ih =>
      by_cases hn0 : n = 0
      · have hU : U = ∅ := Finset.card_eq_zero.mp (hn.trans hn0)
        simp [hU]
      · obtain ⟨v₁, hv₁U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        let U₁ := U.erase v₁
        have hU₁_card : U₁.card = n - 1 := by rw [Finset.card_erase_of_mem hv₁U, hn]
        by_cases hn1 : n = 1
        · have hU₁ : U₁ = ∅ := Finset.card_eq_zero.mp (by omega)
          have hU_eq : U = {v₁} := by
            ext x
            simp only [Finset.mem_singleton]
            constructor
            · intro hx
              by_contra hne
              have : x ∈ U₁ := Finset.mem_erase.mpr ⟨hne, hx⟩
              simp [hU₁] at this
            · rintro rfl; exact hv₁U
          rw [hU_eq, Finset.union_singleton]
          exact hbad v₁ hv₁U
        · -- `n ≥ 2`: pick a second distinct element `v₂ ∈ U₁`, let `U₀ := U₁.erase v₂`, `Y' := Y ∪ U₀`.
          obtain ⟨v₂, hv₂U₁⟩ := Finset.card_pos.mp (by omega : 0 < U₁.card)
          have hv₂U : v₂ ∈ U := Finset.mem_of_mem_erase hv₂U₁
          have hv₁₂ : v₂ ≠ v₁ := (Finset.mem_erase.mp hv₂U₁).1
          let U₀ := U₁.erase v₂
          have hU₀_lt : U₀.card < n := by
            rw [Finset.card_erase_of_mem hv₂U₁]; omega
          have hU₀_sub : U₀ ⊆ U := fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          -- By IH on `U₀` (size `n - 2`), `maxDisjointPaths G X (Y ∪ U₀) = maxDisjointPaths G X Y`.
          have hY'_eq : G.maxDisjointPaths X (Y ∪ U₀) = G.maxDisjointPaths X Y :=
            le_antisymm
              (ih U₀.card hU₀_lt U₀ (fun v hv => hbad v (hU₀_sub hv)) rfl)
              (G.maxDisjointPaths_mono_right X Finset.subset_union_left)
          -- By IH on `insert v₁ U₀` (size `n - 1`), `v₁` is bad for `Y ∪ U₀`.
          have hv₁_not_U₀ : v₁ ∉ U₀ := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
          have hv₂_not_U₀ : v₂ ∉ U₀ := fun h => (Finset.mem_erase.mp h).1 rfl
          have h1_card : (insert v₁ U₀).card < n := by
            rw [Finset.card_insert_of_notMem hv₁_not_U₀, Finset.card_erase_of_mem hv₂U₁]; omega
          have h2_card : (insert v₂ U₀).card < n := by
            rw [Finset.card_insert_of_notMem hv₂_not_U₀, Finset.card_erase_of_mem hv₂U₁]; omega
          have hbad₁ : G.IsBadOutput X (Y ∪ U₀) v₁ := by
            unfold IsBadOutput
            rw [hY'_eq, ← Finset.union_insert]
            exact ih (insert v₁ U₀).card h1_card (insert v₁ U₀)
              (fun v hv => by
                rcases Finset.mem_insert.mp hv with rfl | h0
                · exact hbad v hv₁U
                · exact hbad v (hU₀_sub h0)) rfl
          have hbad₂ : G.IsBadOutput X (Y ∪ U₀) v₂ := by
            unfold IsBadOutput
            rw [hY'_eq, ← Finset.union_insert]
            exact ih (insert v₂ U₀).card h2_card (insert v₂ U₀)
              (fun v hv => by
                rcases Finset.mem_insert.mp hv with rfl | h0
                · exact hbad v hv₂U
                · exact hbad v (hU₀_sub h0)) rfl
          have hU_eq : Y ∪ U = insert v₁ (insert v₂ (Y ∪ U₀)) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, U₀, U₁, Finset.mem_erase]
            by_cases h1 : x = v₁
            · subst h1; simp [hv₁U]
            · by_cases h2 : x = v₂
              · subst h2; simp [hv₂U]
              · simp [h1, h2]
          rw [hU_eq]
          exact (lemma6_two_bad_vertices G X (Y ∪ U₀) hbad₁ hbad₂).trans hY'_eq.le

end DiGraph

/-! ## Section 3: Unbounded-Fan-In Arbitrary-Gate Circuits and Property 2 (`Lemma 3`) -/

/-- An unbounded-fan-in directed acyclic Boolean circuit with `N` topologically ordered vertices
(`edge u v = true → u.val < v.val`), `m` designated input vertices of indegree `0`, `n` designated
output vertices, and an arbitrary Boolean gate function at every non-input vertex depending solely
on its incoming wires. -/
structure ArbitraryGateCircuit (m n N : Nat) where
  -- Directed wire adjacency matrix on `Fin N`.
  edge : Fin N → Fin N → Bool
  -- Strict topological ordering ensuring acyclicity.
  dag : ∀ u v : Fin N, edge u v = true → u.val < v.val
  -- Injection selecting the `m` input nodes.
  inputs : Fin m ↪ Fin N
  -- Injection selecting the `n` output nodes.
  outputs : Fin n ↪ Fin N
  -- Input nodes have indegree `0`.
  inputs_indeg_zero : ∀ (i : Fin m) (u : Fin N), edge u (inputs i) = false
  -- Arbitrary Boolean gate function at each vertex `v`, receiving the values on incoming wires.
  gate : (v : Fin N) → ((u : Fin N) → edge u v = true → Bool) → Bool

namespace ArbitraryGateCircuit

variable {m n N : Nat}

/-- Underlying directed graph of an arbitrary-gate circuit. -/
def toDiGraph (G : ArbitraryGateCircuit m n N) : DiGraph (Fin N) := ⟨G.edge⟩

/-- Total number of wires in `G`. -/
def wireCount (G : ArbitraryGateCircuit m n N) : Nat := G.toDiGraph.edgeCount

/-- A circuit has depth at most `d` if its vertices admit a strictly increasing layer assignment
into `{0, ..., d}`. -/
def HasDepth (G : ArbitraryGateCircuit m n N) (d : Nat) : Prop :=
  ∃ layer : Fin N → Nat,
    (∀ u v : Fin N, G.edge u v = true → layer u < layer v) ∧
    (∀ v : Fin N, layer v ≤ d)

/-- Evaluate the Boolean value carried by vertex `v` of `G` on message `x : Fin m → Bool`. -/
noncomputable def evalVal (G : ArbitraryGateCircuit m n N) (x : Fin m → Bool) (v : Fin N) : Bool :=
  by
    classical
    exact if h : ∃ i : Fin m, G.inputs i = v then x h.choose
      else G.gate v (fun u hu => G.evalVal x u)
termination_by v.val
decreasing_by exact G.dag u v hu

/-- On an input node `G.inputs i`, `evalVal` returns the `i`-th input bit `x i`. -/
theorem evalVal_input (G : ArbitraryGateCircuit m n N) (x : Fin m → Bool) (i : Fin m) :
    G.evalVal x (G.inputs i) = x i := by
  rw [evalVal]
  have hex : ∃ j : Fin m, G.inputs j = G.inputs i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : hex.choose = i := G.inputs.injective hex.choose_spec
  rw [hch]

/-- On any non-input node `v`, `evalVal` applies `G.gate v` to the incoming wire values. -/
theorem evalVal_nonInput (G : ArbitraryGateCircuit m n N) (x : Fin m → Bool) {v : Fin N}
    (hv : ∀ i : Fin m, G.inputs i ≠ v) :
    G.evalVal x v = G.gate v (fun u _ => G.evalVal x u) := by
  rw [evalVal]
  have hno : ¬ ∃ i : Fin m, G.inputs i = v := by rintro ⟨i, hi⟩; exact hv i hi
  simp only [hno, ↓reduceDIte]

/-- Output codeword computed by `G` on input `x : Fin m → Bool`. -/
noncomputable def eval (G : ArbitraryGateCircuit m n N) (x : Fin m → Bool) : Fin n → Bool :=
  fun j => G.evalVal x (G.outputs j)

/-- Along any directed walk in a DAG `G`, vertex indices are non-decreasing (`w.val ≤ last.val`). -/
theorem dag_walk_val_le (G : ArbitraryGateCircuit m n N) :
    ∀ {p : List (Fin N)} (hp : G.toDiGraph.IsWalk p) {w : Fin N},
      w ∈ p → w.val ≤ (p.getLast hp.ne_nil).val
  | [], hp, _, _ => False.elim hp
  | [u], _, w, hw => by
      have : w = u := List.mem_singleton.mp hw
      subst this; exact le_rfl
  | u :: v :: rest, hp, w, hw => by
      have hlast : (u :: v :: rest).getLast hp.ne_nil = (v :: rest).getLast hp.2.ne_nil :=
        List.getLast_cons (List.cons_ne_nil v rest)
      rw [hlast]
      rcases List.mem_cons.mp hw with rfl | hw'
      · have huv : w.val < v.val := G.dag w v hp.1
        have hvle : v.val ≤ ((v :: rest).getLast hp.2.ne_nil).val :=
          dag_walk_val_le G hp.2 List.mem_cons_self
        omega
      · exact dag_walk_val_le G hp.2 hw'

/-- **Cut Determination Lemma:** If `S` separates input subset `X` from `{v}` in `G`, and two
inputs `x₁, x₂` agree outside `X` and induce the same bit at every gate in `S`, then they induce
the same bit at `v`. -/
theorem evalVal_eq_of_cut_eq (G : ArbitraryGateCircuit m n N) (X : Finset (Fin m))
    (S : Finset (Fin N)) (x₁ x₂ : Fin m → Bool)
    (hx_out : ∀ i : Fin m, i ∉ X → x₁ i = x₂ i)
    (hS_eq : ∀ s ∈ S, G.evalVal x₁ s = G.evalVal x₂ s) :
    ∀ v : Fin N, G.toDiGraph.IsVertexCut (X.map G.inputs) {v} S →
      G.evalVal x₁ v = G.evalVal x₂ v := by
  intro v
  induction hk : v.val using Nat.strong_induction_on generalizing v with
  | h k ih =>
      intro hcut
      by_cases hvS : v ∈ S
      · exact hS_eq v hvS
      · by_cases hin : ∃ i : Fin m, G.inputs i = v
        · obtain ⟨i, hi⟩ := hin
          subst hi
          have hiX : i ∉ X := by
            intro hiX
            have hp : G.toDiGraph.IsXYPath (X.map G.inputs) {G.inputs i} [G.inputs i] :=
              ⟨trivial, List.nodup_singleton _, Finset.mem_map.mpr ⟨i, hiX, rfl⟩,
                Finset.mem_singleton_self _⟩
            obtain ⟨s, hsS, hsm⟩ := hcut [G.inputs i] hp
            exact hvS (List.mem_singleton.mp hsm ▸ hsS)
          rw [G.evalVal_input, G.evalVal_input]
          exact hx_out i hiX
        · push Not at hin
          rw [G.evalVal_nonInput x₁ hin, G.evalVal_nonInput x₂ hin]
          congr 1
          funext u hu
          have huv : u.val < k := hk ▸ G.dag u v hu
          apply ih u.val huv u rfl
          intro p hp
          -- Append `v` to `p`: since `w.val ≤ u.val < v.val` for all `w ∈ p`, `v ∉ p`.
          have hv_not_p : v ∉ p := by
            intro hvp
            have hle := G.dag_walk_val_le hp.1 hvp
            have hlu : p.getLast hp.ne_nil = u := Finset.mem_singleton.mp hp.2.2.2
            have huv' : u.val < v.val := G.dag u v hu
            rw [hlu] at hle
            omega
          have hwalk_v : G.toDiGraph.IsWalk (p ++ [v]) :=
            DiGraph.isWalk_append_edge hp.1 trivial (by
              have hlu : p.getLast hp.ne_nil = u := Finset.mem_singleton.mp hp.2.2.2
              simpa [toDiGraph, hlu] using hu)
          have hnd_v : (p ++ [v]).Nodup :=
            List.nodup_append.mpr ⟨hp.2.1, List.nodup_singleton v,
              fun a ha b hb hab => hv_not_p (by rw [← List.mem_singleton.mp hb, ← hab]; exact ha)⟩
          have hpv : G.toDiGraph.IsXYPath (X.map G.inputs) {v} (p ++ [v]) :=
            ⟨hwalk_v, hnd_v, by rw [List.head_append_left hp.ne_nil]; exact hp.2.2.1, by simp⟩
          obtain ⟨s, hsS, hspv⟩ := hcut (p ++ [v]) hpv
          rcases List.mem_append.mp hspv with hsp | hsv
          · exact ⟨s, hsS, hsp⟩
          · exact False.elim (hvS (List.mem_singleton.mp hsv ▸ hsS))

/-- **Cut-to-Collision Pigeonhole:** If `S` separates `X.map G.inputs` from `Z.map G.outputs` and
`S.card < X.card`, then there exist two distinct inputs `x₁ ≠ x₂` (both `false` outside `X`) whose
circuit outputs agree on every output coordinate in `Z`. -/
theorem exists_distinct_agree_on_outputs_of_small_cut (G : ArbitraryGateCircuit m n N)
    (X : Finset (Fin m)) (Z : Finset (Fin n)) (S : Finset (Fin N))
    (hcut : G.toDiGraph.IsVertexCut (X.map G.inputs) (Z.map G.outputs) S)
    (hlt : S.card < X.card) :
    ∃ x₁ x₂ : Fin m → Bool, x₁ ≠ x₂ ∧ ∀ j ∈ Z, G.eval x₁ j = G.eval x₂ j := by
  let ext (f : {i : Fin m // i ∈ X} → Bool) : Fin m → Bool :=
    fun i => if h : i ∈ X then f ⟨i, h⟩ else false
  let proj (f : {i : Fin m // i ∈ X} → Bool) : {s : Fin N // s ∈ S} → Bool :=
    fun s => G.evalVal (ext f) s.val
  have hcard_lt : Fintype.card ({s : Fin N // s ∈ S} → Bool) <
      Fintype.card ({i : Fin m // i ∈ X} → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_lt_pow_right (by omega : 1 < 2) hlt
  have hnot_inj : ¬ Function.Injective proj := fun hinj =>
    Nat.not_lt.mpr (Fintype.card_le_of_injective proj hinj) hcard_lt
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨f₁, f₂, hpeq, hne⟩ := hnot_inj
  refine ⟨ext f₁, ext f₂, ?_, ?_⟩
  · intro heq
    apply hne
    funext ⟨i, hi⟩
    have h1 := congrFun heq i
    simpa [ext, hi] using h1
  · intro j hjZ
    apply G.evalVal_eq_of_cut_eq X S (ext f₁) (ext f₂)
    · intro i hiX; simp [ext, hiX]
    · intro s hsS; exact congrFun hpeq ⟨s, hsS⟩
    · intro p hp
      have hpZ : G.toDiGraph.IsXYPath (X.map G.inputs) (Z.map G.outputs) p :=
        hp.mono (fun _ _ h => h) subset_rfl
          (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨j, hjZ, rfl⟩))
      exact hcut p hpZ

end ArbitraryGateCircuit

/-- Hamming distance between two binary strings of length `n`. -/
def hammingDist {n : Nat} (a b : Fin n → Bool) : Nat :=
  ((Finset.univ : Finset (Fin n)).filter (fun j => a j ≠ b j)).card

/-- A binary code `C : {0,1}^m → {0,1}^n` is `(ρ, δ)`-good if `m ≥ ρ n` and every pair of
distinct messages maps to codewords at Hamming distance at least `δ n`. -/
def IsGoodCode {m n : Nat} (C : (Fin m → Bool) → (Fin n → Bool)) (ρ δ : ℝ) : Prop :=
  ρ * (n : ℝ) ≤ (m : ℝ) ∧
  ∀ x₁ x₂ : Fin m → Bool, x₁ ≠ x₂ → δ * (n : ℝ) ≤ (hammingDist (C x₁) (C x₂) : ℝ)

/-- **Good-Output Counting Lemma:** If `G` computes a `(ρ, δ)`-good code, `X` has size `k`, and
`Y` is any subset of outputs with `|Y| < k`, then at least `δ n` output coordinates `j ∉ Y`
strictly increase `maxDisjointPaths` when added to `Y`. -/
theorem card_good_outputs_ge {m n N : Nat} (G : ArbitraryGateCircuit m n N) {ρ δ : ℝ}
    (hgood : IsGoodCode G.eval ρ δ) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (hYlt : Y.card < X.card) :
    δ * (n : ℝ) ≤
      (((Finset.univ : Finset (Fin n)).filter (fun j =>
        j ∉ Y ∧
        G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs) + 1 ≤
          G.toDiGraph.maxDisjointPaths (X.map G.inputs) ((insert j Y).map G.outputs))).card : ℝ) := by
  -- Define the set `B` of bad output indices `j ∉ Y`.
  classical
  let B : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun j =>
    j ∉ Y ∧ G.toDiGraph.IsBadOutput (X.map G.inputs) (Y.map G.outputs) (G.outputs j))
  have hbad_all : ∀ v ∈ B.map G.outputs,
      G.toDiGraph.IsBadOutput (X.map G.inputs) (Y.map G.outputs) v := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨j, hjB, rfl⟩
    exact (Finset.mem_filter.mp hjB).2.2
  -- By Lemma 6, adding all of `B.map G.outputs` does not increase `maxDisjointPaths`.
  have hlem6 := DiGraph.lemma6_bad_vertex_matroid_closure G.toDiGraph
    (X.map G.inputs) (Y.map G.outputs) (B.map G.outputs) hbad_all
  -- By Theorem 7 (Menger), there is a cut `S` separating `X` from `(Y ∪ B).map G.outputs` of size `≤ |Y| < |X|`.
  have hmap_union : (Y ∪ B).map G.outputs = Y.map G.outputs ∪ B.map G.outputs :=
    Finset.map_union Y B
  obtain ⟨S, hScut, hScard⟩ := G.toDiGraph.exists_minVertexCut (X.map G.inputs) ((Y ∪ B).map G.outputs)
  have hS_lt : S.card < X.card := by
    have h1 : S.card = G.toDiGraph.maxDisjointPaths (X.map G.inputs) ((Y ∪ B).map G.outputs) := by
      rw [hScard, ← G.toDiGraph.menger_vertex_theorem]
    have h2 : G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs) ≤ Y.card := by
      have h3 := G.toDiGraph.maxDisjointPaths_le_minVertexCut (X.map G.inputs) (Y.map G.outputs)
      have h4 := G.toDiGraph.minVertexCut_le_of_isVertexCut
        (G.toDiGraph.isVertexCut_right (X.map G.inputs) (Y.map G.outputs))
      rw [Finset.card_map] at h4
      omega
    rw [h1, hmap_union]
    omega
  -- By Cut-to-Collision Pigeonhole, two distinct inputs agree on `Y ∪ B`.
  obtain ⟨x₁, x₂, hne, hagree⟩ :=
    G.exists_distinct_agree_on_outputs_of_small_cut X (Y ∪ B) S hScut hS_lt
  have hdist_le : hammingDist (G.eval x₁) (G.eval x₂) ≤
      ((Finset.univ : Finset (Fin n)).filter (fun j =>
        j ∉ Y ∧
        G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs) + 1 ≤
          G.toDiGraph.maxDisjointPaths (X.map G.inputs) ((insert j Y).map G.outputs))).card := by
    unfold hammingDist
    apply Finset.card_le_card
    intro j hj
    have hdiff : G.eval x₁ j ≠ G.eval x₂ j := (Finset.mem_filter.mp hj).2
    have hj_not_YB : j ∉ Y ∪ B := fun h => hdiff (hagree j h)
    have hj_not_Y : j ∉ Y := fun h => hj_not_YB (Finset.mem_union_left B h)
    have hj_not_B : j ∉ B := fun h => hj_not_YB (Finset.mem_union_right Y h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_not_Y, ?_⟩
    have hnot_bad : ¬ G.toDiGraph.IsBadOutput (X.map G.inputs) (Y.map G.outputs) (G.outputs j) := by
      intro hb
      exact hj_not_B (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_not_Y, hb⟩)
    unfold DiGraph.IsBadOutput at hnot_bad
    rw [Finset.map_insert]
    omega
  have hcode := hgood.2 x₁ x₂ hne
  exact hcode.trans (by exact_mod_cast hdist_le)

/-- **Subset Double-Counting Engine for Incremental Matroid Sampling:**
If `g : Finset (Fin n) → Nat` is monotone and from every `t`-subset (`t < k`) at least `c`
remaining elements strictly increase `g` by at least `1`, then for every `t ≤ k` (with `k ≤ n`):
`t * c * Nat.choose n t ≤ n * ∑ Y ∈ powersetCard t univ, g Y`. -/
theorem sum_powersetCard_incremental_lb {n k : Nat} (g : Finset (Fin n) → Nat) (c : ℝ)
    (hc : 0 ≤ c) (hkn : k ≤ n)
    (hmono : ∀ (Y : Finset (Fin n)) (j : Fin n), j ∉ Y → g Y ≤ g (insert j Y))
    (hstep : ∀ Y : Finset (Fin n), Y.card < k →
      c ≤ (((Finset.univ : Finset (Fin n)).filter (fun j => j ∉ Y ∧ g Y + 1 ≤ g (insert j Y))).card : ℝ)) :
    ∀ t : Nat, t ≤ k →
      (t : ℝ) * c * (Nat.choose n t : ℝ) ≤
        (n : ℝ) * ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard t, (g Y : ℝ) := by
  intro t
  induction t with
  | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  | succ t ih =>
      intro htk
      have ht_lt_k : t < k := by omega
      have ht_le_n : t ≤ n := by omega
      have hih := ih (by omega)
      -- Double-count `(Y, j)` with `Y ∈ powersetCard t`, `j ∉ Y`: each `Y' ∈ powersetCard (t+1)`
      -- is counted exactly `t + 1` times.
      have hdouble :
          ((t + 1 : Nat) : ℝ) * ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard (t + 1), (g Y' : ℝ) =
          ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ Y), (g (insert j Y) : ℝ) := by
        -- Prove the exact `Nat` identity and cast to `ℝ`.
        suffices hnat :
            (t + 1) * ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard (t + 1), g Y' =
            ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
              ∑ j ∈ Finset.univ.filter (fun j => j ∉ Y), g (insert j Y) by
          exact_mod_cast hnat
        -- Rewrite LHS as `∑ Y' ∈ powersetCard (t+1), ∑ j ∈ Y', g Y'`.
        have hlhs :
            (t + 1) * ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard (t + 1), g Y' =
            ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard (t + 1), ∑ _j ∈ Y', g Y' := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro Y' hY'
          have hcard : Y'.card = t + 1 := (Finset.mem_powersetCard.mp hY').2
          simp [Finset.sum_const, hcard, smul_eq_mul]
        rw [hlhs]
        -- Bijection between `Σ Y' ∈ powersetCard (t+1), Y'` and `Σ Y ∈ powersetCard t, (univ \ Y)`:
        -- `(Y', j) ↔ (Y'.erase j, j)`.
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨Y', j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp ⊢
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase j Y'⟩
          rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega
        · intro ⟨Y₁, j₁⟩ h₁ ⟨Y₂, j₂⟩ h₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨her, rfl⟩
          simp only [Finset.mem_sigma] at h₁ h₂
          have hYeq : Y₁ = Y₂ := by
            rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, her]
          subst hYeq; rfl
        · intro ⟨Y, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp
          refine ⟨⟨insert j Y, j⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1.2], Finset.mem_insert_self j Y⟩
          · ext
            · simp [Finset.erase_insert hp.2]
            · rfl
        · intro ⟨Y', j⟩ hp
          simp only [Finset.mem_sigma] at hp
          simp [Finset.insert_erase hp.2]
      -- Lower-bound each inner sum over `j ∉ Y` by `(n - t) * g Y + c`.
      have hinner :
          ∀ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
            ((n - t : Nat) : ℝ) * (g Y : ℝ) + c ≤
              ∑ j ∈ Finset.univ.filter (fun j => j ∉ Y), (g (insert j Y) : ℝ) := by
        intro Y hY
        have hYcard : Y.card = t := (Finset.mem_powersetCard.mp hY).2
        let Sgood := Finset.univ.filter (fun j : Fin n => j ∉ Y ∧ g Y + 1 ≤ g (insert j Y))
        have h1 :
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ Y),
              ((g Y : ℝ) + if g Y + 1 ≤ g (insert j Y) then (1 : ℝ) else 0) ≤
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ Y), (g (insert j Y) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjY : j ∉ Y := (Finset.mem_filter.mp hj).2
          split_ifs with hinc
          · exact_mod_cast hinc
          · simp only [add_zero]; exact_mod_cast hmono Y j hjY
        have hcard_rem : (Finset.univ.filter (fun j : Fin n => j ∉ Y)).card = n - t := by
          have hcompl : Finset.univ.filter (fun j : Fin n => j ∉ Y) = Finset.univ \ Y := by
            ext j; simp
          rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin, hYcard]
        have hsum_split :
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ Y),
              ((g Y : ℝ) + if g Y + 1 ≤ g (insert j Y) then (1 : ℝ) else 0) =
            ((n - t : Nat) : ℝ) * (g Y : ℝ) + (Sgood.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard_rem, nsmul_eq_mul,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          exact congrArg (fun S : Finset (Fin n) => (S.card : ℝ)) (by ext j; simp [Sgood])
        have hc_le : c ≤ (Sgood.card : ℝ) := hstep Y (by omega)
        linarith
      have hsum_lb :
          ((n - t : Nat) : ℝ) * ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard t, (g Y : ℝ) +
            c * (Nat.choose n t : ℝ) ≤
          ((t + 1 : Nat) : ℝ) *
            ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard (t + 1), (g Y' : ℝ) := by
        rw [hdouble]
        have hsum := Finset.sum_le_sum hinner
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        linarith
      -- Multiply by `n`, plug in IH, and simplify via `(t + 1) * C(n, t + 1) = (n - t) * C(n, t)`.
      have hbinom : ((t + 1 : Nat) : ℝ) * (Nat.choose n (t + 1) : ℝ) =
          ((n - t : Nat) : ℝ) * (Nat.choose n t : ℝ) := by
        have hnat : Nat.choose n (t + 1) * (t + 1) = Nat.choose n t * (n - t) :=
          Nat.choose_succ_right_eq n t
        have hnat' : (t + 1) * Nat.choose n (t + 1) = (n - t) * Nat.choose n t := by
          linarith
        exact_mod_cast hnat'
      have hmul_n :
          ((n - t : Nat) : ℝ) * ((t : ℝ) * c * (Nat.choose n t : ℝ)) +
            (n : ℝ) * c * (Nat.choose n t : ℝ) ≤
          ((t + 1 : Nat) : ℝ) *
            ((n : ℝ) * ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard (t + 1), (g Y' : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_lb (Nat.cast_nonneg n)
        have h2 := mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg (n - t))
        nlinarith
      have ht_le_n_real : ((n - t : Nat) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.sub_le n t
      have hcomb :
          ((t + 1 : Nat) : ℝ) * (((t + 1 : Nat) : ℝ) * c * (Nat.choose n (t + 1) : ℝ)) ≤
          ((n - t : Nat) : ℝ) * ((t : ℝ) * c * (Nat.choose n t : ℝ)) +
            (n : ℝ) * c * (Nat.choose n t : ℝ) := by
        have hcn : 0 ≤ c * (Nat.choose n t : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
        have hrew :
            ((t + 1 : Nat) : ℝ) * (((t + 1 : Nat) : ℝ) * c * (Nat.choose n (t + 1) : ℝ)) =
            ((t + 1 : Nat) : ℝ) * (((n - t : Nat) : ℝ) * (c * (Nat.choose n t : ℝ))) := by
          calc ((t + 1 : Nat) : ℝ) * (((t + 1 : Nat) : ℝ) * c * (Nat.choose n (t + 1) : ℝ))
              = ((t + 1 : Nat) : ℝ) * (c * (((t + 1 : Nat) : ℝ) * (Nat.choose n (t + 1) : ℝ))) := by ring
            _ = ((t + 1 : Nat) : ℝ) * (c * (((n - t : Nat) : ℝ) * (Nat.choose n t : ℝ))) := by rw [hbinom]
            _ = ((t + 1 : Nat) : ℝ) * (((n - t : Nat) : ℝ) * (c * (Nat.choose n t : ℝ))) := by ring
        rw [hrew]
        push_cast
        nlinarith
      have htot :
          ((t + 1 : Nat) : ℝ) * (((t + 1 : Nat) : ℝ) * c * (Nat.choose n (t + 1) : ℝ)) ≤
          ((t + 1 : Nat) : ℝ) *
            ((n : ℝ) * ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard (t + 1), (g Y' : ℝ)) :=
        hcomb.trans hmul_n
      have ht1_pos : (0 : ℝ) < ((t + 1 : Nat) : ℝ) := by positivity
      exact le_of_mul_le_mul_left htot ht1_pos

/-- **Lemma 3 (Property 2 — Expected Disjoint Paths for Circuits Computing Good Codes):**
Let `0 < ρ, δ ≤ 1` and let `G` be any unbounded-fan-in arbitrary-gate circuit computing a
`(ρ, δ)`-good code `C : {0,1}^m → {0,1}^n`. Then for every `0 < k ≤ min m n` and every
`k`-element input subset `X`, the average of `maxDisjointPaths G X Y` over all `k`-element output
subsets `Y` is at least `δ * k`. -/
theorem lemma3_property2_expected_paths {m n N : Nat} (G : ArbitraryGateCircuit m n N)
    {ρ δ : ℝ} (hδ0 : 0 ≤ δ) (hgood : IsGoodCode G.eval ρ δ)
    {k : Nat} (hkn : k ≤ n) (X : Finset (Fin m)) (hX : X.card = k) :
    δ * (k : ℝ) * (Nat.choose n k : ℝ) ≤
      ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs) : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    let g : Finset (Fin n) → Nat :=
      fun Y => G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs)
    have hmono : ∀ (Y : Finset (Fin n)) (j : Fin n), j ∉ Y → g Y ≤ g (insert j Y) := by
      intro Y j _
      exact G.toDiGraph.maxDisjointPaths_mono_right (X.map G.inputs)
        (Finset.map_subset_map.mpr (Finset.subset_insert j Y))
    have hstep : ∀ Y : Finset (Fin n), Y.card < k →
        δ * (n : ℝ) ≤
          (((Finset.univ : Finset (Fin n)).filter (fun j => j ∉ Y ∧ g Y + 1 ≤ g (insert j Y))).card : ℝ) :=
      fun Y hY => card_good_outputs_ge G hgood X Y (hX ▸ hY)
    have hinc := sum_powersetCard_incremental_lb g (δ * (n : ℝ))
      (mul_nonneg hδ0 (Nat.cast_nonneg n)) hkn hmono hstep k le_rfl
    have hmul : (n : ℝ) * (δ * (k : ℝ) * (Nat.choose n k : ℝ)) ≤
        (n : ℝ) * ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (g Y : ℝ) := by
      calc (n : ℝ) * (δ * (k : ℝ) * (Nat.choose n k : ℝ))
          = (k : ℝ) * (δ * (n : ℝ)) * (Nat.choose n k : ℝ) := by ring
        _ ≤ (n : ℝ) * ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (g Y : ℝ) := hinc
    exact le_of_mul_le_mul_left hmul hn_pos

/-- Expectation form of **Lemma 3 (Property 2)** when `k ≤ n` (`Nat.choose n k > 0`):
the uniform average of `maxDisjointPaths G X Y` over `k`-subsets `Y` is at least `δ * k`. -/
theorem lemma3_property2_avg_ge {m n N : Nat} (G : ArbitraryGateCircuit m n N)
    {ρ δ : ℝ} (hδ0 : 0 ≤ δ) (hgood : IsGoodCode G.eval ρ δ)
    {k : Nat} (hkn : k ≤ n) (X : Finset (Fin m)) (hX : X.card = k) :
    δ * (k : ℝ) ≤
      (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs) : ℝ)) /
        (Nat.choose n k : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  rw [le_div_iff₀ hpos]
  exact lemma3_property2_expected_paths G hδ0 hgood hkn X hX

/-! ## Section 4: Iterated Inverse-Ackermann Wire Hierarchy (`gkpvLambda`) & Witnesses -/

/-- Fuel-bounded iteration counter: counts how many applications of `f` are needed starting from
`n` to reach a value `≤ 1` (terminates cleanly in at most `fuel` steps). -/
def iterStarAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + iterStarAux f fuel (f n)

/-- The `*`-operation of GKPV (2012/2013): `iterStar f n` is the number of iterations of `f`
needed to drop `n` to `≤ 1`. -/
def iterStar (f : Nat → Nat) (n : Nat) : Nat :=
  iterStarAux f n n

/-- Base-2 ceiling logarithm `⌈log₂ n⌉` (`Nat.clog 2 n`), giving `λ₁(n)`. -/
def ceilLog2 (n : Nat) : Nat := Nat.clog 2 n

/-- Strict decrease of `ceilLog2`: for every `n ≥ 2`, `ceilLog2 n < n`. -/
theorem ceilLog2_lt {n : Nat} (hn : 2 ≤ n) : ceilLog2 n < n := by
  unfold ceilLog2
  have hpow : n ≤ 2 ^ (n - 1) := by
    induction n with
    | zero => omega
    | succ k ih =>
        by_cases hk : 2 ≤ k
        · have h1 := ih hk
          have h2 : k - 1 + 1 = k := by omega
          have h3 : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [← h2]
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [show k + 1 - 1 = k by omega]
          omega
        · have hk1 : k = 1 := by omega
          subst hk1; decide
  have hle : Nat.clog 2 n ≤ n - 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hpow
  omega

/-- For any strictly decreasing function (`∀ m ≥ 2, f m < m`), `iterStarAux f fuel n` stabilizes
for all `fuel ≥ n`. -/
theorem iterStarAux_eq_of_ge {f : Nat → Nat} (hdec : ∀ m, 2 ≤ m → f m < m) :
    ∀ (n fuel₁ fuel₂ : Nat), n ≤ fuel₁ → n ≤ fuel₂ →
      iterStarAux f fuel₁ n = iterStarAux f fuel₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro fuel₁ fuel₂ h₁ h₂
      by_cases hn1 : n ≤ 1
      · cases fuel₁ with
        | zero =>
            cases fuel₂ with
            | zero => rfl
            | succ f₂ => simp [iterStarAux, hn1]
        | succ f₁ =>
            cases fuel₂ with
            | zero => simp [iterStarAux, hn1]
            | succ f₂ => simp [iterStarAux, hn1]
      · have hn2 : 2 ≤ n := by omega
        cases fuel₁ with
        | zero => omega
        | succ f₁ =>
            cases fuel₂ with
            | zero => omega
            | succ f₂ =>
                simp only [iterStarAux, hn1, ↓reduceIte]
                have hlt : f n < n := hdec n hn2
                congr 1
                exact ih (f n) hlt f₁ f₂ (by omega) (by omega)

/-- Unfolding recurrence for `iterStar f n` when `f` is strictly decreasing on `m ≥ 2`. -/
theorem iterStar_unfold {f : Nat → Nat} (hdec : ∀ m, 2 ≤ m → f m < m) {n : Nat} (hn : 2 ≤ n) :
    iterStar f n = 1 + iterStar f (f n) := by
  unfold iterStar
  cases hn_eq : n with
  | zero => omega
  | succ k =>
      simp only [iterStarAux, show ¬(k + 1 ≤ 1) by omega, ↓reduceIte]
      have hlt : f (k + 1) < k + 1 := hdec (k + 1) (hn_eq ▸ hn)
      congr 1
      exact iterStarAux_eq_of_ge hdec (f (k + 1)) k (f (k + 1)) (by omega) le_rfl

/-- Strict decrease of `iterStar f` on `n ≥ 2` whenever `f` is strictly decreasing on `m ≥ 2`. -/
theorem iterStar_lt {f : Nat → Nat} (hdec : ∀ m, 2 ≤ m → f m < m) :
    ∀ n : Nat, 2 ≤ n → iterStar f n < n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      rw [iterStar_unfold hdec hn]
      have hlt : f n < n := hdec n hn
      by_cases hfn : f n ≤ 1
      · have h0 : iterStar f (f n) = 0 := by
          unfold iterStar
          cases hfn_eq : f n with
          | zero => rfl
          | succ k => simp [iterStarAux, show k + 1 ≤ 1 by omega]
        omega
      · have hrec := ih (f n) hlt (by omega)
        omega

/-- **GKPV Inverse-Ackermann Wire Hierarchy (`λ_k(n)`):**
- `gkpvLambda 0 n = n`
- `gkpvLambda 1 n = ⌈log₂ n⌉`
- `gkpvLambda (i + 1) n = (gkpvLambda i)*(n)` for `i ≥ 1`. -/
def gkpvLambda : Nat → Nat → Nat
  | 0, n => n
  | 1, n => ceilLog2 n
  | i + 2, n => iterStar (gkpvLambda (i + 1)) n

/-- Every level `k ≥ 1` of `gkpvLambda` is strictly decreasing on `n ≥ 2`. -/
theorem gkpvLambda_lt : ∀ k : Nat, 1 ≤ k → ∀ n : Nat, 2 ≤ n → gkpvLambda k n < n
  | 0, hk, _, _ => by omega
  | 1, _, _, hn => ceilLog2_lt hn
  | i + 2, _, n, hn => iterStar_lt (gkpvLambda_lt (i + 1) (by omega)) n hn

/-- Unfolding recurrence `gkpvLambda (k + 1) n = 1 + gkpvLambda (k + 1) (gkpvLambda k n)` for
`k ≥ 1` and `n ≥ 2`. -/
theorem gkpvLambda_succ_unfold {k n : Nat} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    gkpvLambda (k + 1) n = 1 + gkpvLambda (k + 1) (gkpvLambda k n) := by
  cases k with
  | zero => omega
  | succ i =>
      exact iterStar_unfold (gkpvLambda_lt (i + 1) (by omega)) hn

/-- Verified concrete values of the GKPV `λ_k` hierarchy:
`λ₁(65536) = 16`, `λ₂(65536) = 4`, `λ₃(65536) = 3`, `λ₃(65537) = 4`, `λ₄(65536) = 3`. -/
theorem gkpvLambda_concrete_values :
    gkpvLambda 1 65536 = 16 ∧
    gkpvLambda 2 65536 = 4 ∧
    gkpvLambda 3 65536 = 3 ∧
    gkpvLambda 3 65537 = 4 ∧
    gkpvLambda 4 65536 = 3 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  -- `gkpvLambda 3 65537`: `λ₂(65537) = 5`, `λ₂(5) = 3`, `λ₂(3) = 2`, `λ₂(2) = 1` -> `4`.
  have h1 : gkpvLambda 2 65537 = 5 := by
    rw [gkpvLambda_succ_unfold (by omega) (by omega)]
    have h17 : gkpvLambda 1 65537 = 17 := by decide
    rw [h17]
    decide
  rw [gkpvLambda_succ_unfold (by omega) (by omega), h1]
  decide

/-- Explicit `[7, 4, 3]_2` Hamming encoder as a depth-1 XOR circuit witness (`n = 7, m = 4`). -/
def hamming743Encode (x : Fin 4 → Bool) : Fin 7 → Bool
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => x 3
  | ⟨4, _⟩ => xor (xor (x 0) (x 1)) (x 3)
  | ⟨5, _⟩ => xor (xor (x 0) (x 2)) (x 3)
  | ⟨6, _⟩ => xor (xor (x 1) (x 2)) (x 3)

/-- The explicit `[7, 4, 3]_2` Hamming encoder is a `(4 / 7, 3 / 7)`-good binary code. -/
theorem hamming743_isGoodCode : IsGoodCode hamming743Encode (4 / 7 : ℝ) (3 / 7 : ℝ) := by
  constructor
  · norm_num
  · intro x₁ x₂ hne
    have hnat : 3 ≤ hammingDist (hamming743Encode x₁) (hamming743Encode x₂) := by
      have hall : ∀ a b : Fin 4 → Bool, a ≠ b →
          3 ≤ hammingDist (hamming743Encode a) (hamming743Encode b) := by decide
      exact hall x₁ x₂ hne
    have hreal : (3 : ℝ) ≤ (hammingDist (hamming743Encode x₁) (hamming743Encode x₂) : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Explicit `[8, 4, 4]_2` extended Hamming encoder (adding overall parity bit) as a
`(1 / 2, 1 / 2)`-good code witness. -/
def extHamming844Encode (x : Fin 4 → Bool) : Fin 8 → Bool
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => x 3
  | ⟨4, _⟩ => xor (xor (x 0) (x 1)) (x 3)
  | ⟨5, _⟩ => xor (xor (x 0) (x 2)) (x 3)
  | ⟨6, _⟩ => xor (xor (x 1) (x 2)) (x 3)
  | ⟨7, _⟩ => xor (xor (x 0) (x 1)) (x 2)

/-- The explicit `[8, 4, 4]_2` extended Hamming encoder is a `(1 / 2, 1 / 2)`-good binary code. -/
theorem extHamming844_isGoodCode : IsGoodCode extHamming844Encode (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  constructor
  · norm_num
  · intro x₁ x₂ hne
    have hnat : 4 ≤ hammingDist (extHamming844Encode x₁) (extHamming844Encode x₂) := by
      have hall : ∀ a b : Fin 4 → Bool, a ≠ b →
          4 ≤ hammingDist (extHamming844Encode a) (extHamming844Encode b) := by decide
      exact hall x₁ x₂ hne
    have hreal : (4 : ℝ) ≤ (hammingDist (extHamming844Encode x₁) (extHamming844Encode x₂) : ℝ) := by
      exact_mod_cast hnat
    linarith

end PNP.GKPV12ArbitraryGateCodeMatroid
