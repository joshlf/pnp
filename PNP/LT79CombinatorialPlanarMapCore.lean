/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Planar Maps, Triangulations, and the Jordan Partition of a Fundamental Cycle

Foundational combinatorial planar-map infrastructure for our Lean 4 formalization of Richard J.
Lipton and Robert Endre Tarjan, *A Separator Theorem for Planar Graphs* (*SIAM J. Appl. Math.*
**36**(2):177–189, April 1979, `doi:10.1137/0136016`):

1. **Combinatorial Planar Maps (`Section 1`):** `PlanarMap V F D` (darts `D`, edge involution `α`,
   vertex rotation `σ = next`/`prev`, face permutation `φ = σ⁻¹ ∘ α`, orbit axioms, connectivity,
   and Euler's formula `2|V| + 2|F| = |D| + 4`) and the `ZMod 2` even-crossing parity lemma
   (`no_single_crossing`).
2. **Breadth-First Layering & Rooted Spanning Trees (`Sections 2–3`):** Generic BFS depth
   construction (`exists_bfs_depth`), `RootedSpanningTree`, root-path ancestors `anc`, and the
   tree-crossing climb lemma (`crossing_subset_anc`).
3. **Dual Spanning Trees (`Cotree`) & Tree–Cotree Decomposition (`Section 4`):** Dual BFS cotree
   existence (`exists_cotree`), Euler-characteristic tree–cotree dart exhaustion (`Cotree.cover`),
   dual-subtree membership (`InSub`), and two-component splitting (`Cotree.two_components`).
4. **Combinatorial Jordan Curve Theorem for Fundamental Cycles (`Section 5`):**
   `fundamental_cycle_jordan_partition` proves purely combinatorially that any non-tree edge
   splits the faces into two disconnected components with zero edges crossing directly between
   strictly inside and strictly outside vertices and every frontier vertex lying on the tree
   paths of the edge's endpoints.
5. **Planar Triangulations (`Section 6`):** `PlanarTriangulation` (`loopless` + `φ³ = id`),
   exact face/edge counts (`|F| = 2|V| - 4`, `|D| = 2|E| = 6|V| - 12`), and non-bridge edges
   (`face_α_ne`).
6. **Weights, Separations, Duality, Edge Deletion, Contraction, & Face-Table Builder
   (`Sections 7–9`):** BFS spanning trees (`exists_bfsTree`), rational vertex weights (`wt`),
   vertex separations (`IsSeparation`), face-induced separations (`isSeparation_inner_outer`),
   planar duality (`PlanarMap.dual`), planarity- and Euler-preserving edge deletion
   (`PlanarMap.deleteEdge`), edge contraction (`PlanarMap.contractEdge`, `contractWeight_sum`),
   and linear-certificate triangulation construction (`PlanarTriangulation.ofTriples`).
-/

namespace PNP.LT79

variable {V F D : Type} [Fintype V] [Fintype F] [Fintype D]

/-! ## Section 1: combinatorial planar maps -/

/-- A **combinatorial planar map** (rotation system of genus zero).

`D` is the finite set of *darts* (half-edges). `α` is the fixed-point-free edge involution pairing
the two darts of every edge, `next` (with inverse `prev`) is the vertex rotation `σ` listing the
darts leaving a vertex in cyclic order, and the face permutation is `φ = σ⁻¹ ∘ α`, i.e.
`φ d = prev (α d)`. Vertices and faces are named by the labellings `src : D → V` and
`face : D → F`, which are required to be *exactly* the orbit maps of `σ` and `φ`
(`vertex_orbit`, `face_orbit`, together with surjectivity). The map is connected (`connected`) and
has Euler characteristic two: with `|E| = |D| / 2` the field `euler` reads `|V| - |E| + |F| = 2`. -/
structure PlanarMap (V F D : Type) [Fintype V] [Fintype F] [Fintype D] where
  -- Edge involution: the opposite dart of the same edge.
  α : D → D
  -- Vertex rotation `σ`: the next dart around the same source vertex.
  next : D → D
  -- Inverse vertex rotation `σ⁻¹`.
  prev : D → D
  -- Source vertex of a dart.
  src : D → V
  -- Face lying to the side of a dart (its `φ`-orbit).
  face : D → F
  -- `α` is an involution.
  α_invol : ∀ d, α (α d) = d
  -- `α` has no fixed points: every edge has two distinct darts.
  α_ne : ∀ d, α d ≠ d
  -- `prev` is a left inverse of `next`.
  prev_next : ∀ d, prev (next d) = d
  -- `prev` is a right inverse of `next`.
  next_prev : ∀ d, next (prev d) = d
  -- The rotation stays at the same vertex.
  src_next : ∀ d, src (next d) = src d
  -- The face permutation `φ = σ⁻¹ ∘ α` stays on the same face.
  face_phi : ∀ d, face (prev (α d)) = face d
  -- Every vertex carries at least one dart.
  src_surj : ∀ v, ∃ d, src d = v
  -- Every face carries at least one dart.
  face_surj : ∀ f, ∃ d, face d = f
  -- Vertices are exactly `σ`-orbits: two darts with the same source are in one rotation cycle.
  vertex_orbit : ∀ d d', src d = src d' → ∃ k : ℕ, next^[k] d = d'
  -- Faces are exactly `φ`-orbits.
  face_orbit : ∀ d d', face d = face d' → ∃ k : ℕ, (fun x => prev (α x))^[k] d = d'
  -- Connectivity: the group generated by `α` and `σ` acts transitively on darts.
  connected : ∀ P : D → Prop, (∃ d, P d) → (∀ d, P d → P (α d)) → (∀ d, P d → P (next d)) →
    (∀ d, P d → P (prev d)) → ∀ d, P d
  -- Euler's formula `|V| - |E| + |F| = 2` with `2 |E| = |D|`.
  euler : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card D + 4

namespace PlanarMap

variable (M : PlanarMap V F D)

/-- Target vertex of a dart: the source of the opposite dart. -/
def tgt (d : D) : V := M.src (M.α d)

/-- Face permutation `φ = σ⁻¹ ∘ α`: the next dart along the boundary of the same face. -/
def phi (d : D) : D := M.prev (M.α d)

/-- Adjacency of the underlying (multi)graph: some dart runs from `u` to `v`. -/
def Adj (u v : V) : Prop := ∃ d, M.src d = u ∧ M.tgt d = v

/-- Underlying map adjacency is symmetric. -/
theorem adj_symm {u v : V} (h : M.Adj u v) : M.Adj v u := by
  obtain ⟨d, hu, hv⟩ := h
  exact ⟨M.α d, hv, by simp [tgt, M.α_invol, hu]⟩

/-- Inverse vertex rotation `prev` preserves the source vertex. -/
theorem src_prev (d : D) : M.src (M.prev d) = M.src d := by
  have h := M.src_next (M.prev d)
  rw [M.next_prev] at h
  exact h.symm

/-- The source of `φ d` is the target of `d`. -/
theorem src_phi (d : D) : M.src (M.phi d) = M.tgt d := M.src_prev _

/-- Iterating vertex rotation `next` preserves the source vertex. -/
theorem src_iterate_next (k : ℕ) (d : D) : M.src (M.next^[k] d) = M.src d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', M.src_next, ih]

/-- The face permutation `φ` preserves the incident face. -/
theorem face_phi' (d : D) : M.face (M.phi d) = M.face d := M.face_phi d

/-- The face of `σ⁻¹ d` is the face on the other side of the edge of `d`. -/
theorem face_prev (d : D) : M.face (M.prev d) = M.face (M.α d) := by
  have h := M.face_phi (M.α d)
  rwa [M.α_invol] at h

/-- The face of `d` is the face on the other side of the edge of `σ d`. -/
theorem face_α_next (d : D) : M.face (M.α (M.next d)) = M.face d := by
  have h := M.face_prev (M.next d)
  rw [M.prev_next] at h
  exact h.symm

/-- The target of the opposite dart `α d` is the source of `d`. -/
theorem tgt_α (d : D) : M.tgt (M.α d) = M.src d := by simp [tgt, M.α_invol]

/-- The edge involution `α` is injective. -/
theorem α_injective : Function.Injective M.α := fun a b h => by
  have := congrArg M.α h
  rwa [M.α_invol, M.α_invol] at this

/-- Vertex-level connectivity: a vertex property that holds at one vertex and propagates along
every dart holds everywhere. -/
theorem vertex_induction (P : V → Prop) (r : V) (hr : P r)
    (hstep : ∀ d, P (M.src d) → P (M.tgt d)) : ∀ x, P x := by
  have key : ∀ d, P (M.src d) := by
    refine M.connected (fun d => P (M.src d)) ?_ ?_ ?_ ?_
    · obtain ⟨d, hd⟩ := M.src_surj r
      exact ⟨d, by rw [hd]; exact hr⟩
    · intro d hd; exact hstep d hd
    · intro d hd; rw [M.src_next]; exact hd
    · intro d hd; rw [M.src_prev]; exact hd
  intro x
  obtain ⟨d, hd⟩ := M.src_surj x
  rw [← hd]; exact key d

/-! ### The parity (even-crossing) lemma -/

open Classical in
/-- **Even-crossing lemma.** Fix a set `S` of faces. Walking once around a vertex `x`, the
boundary of `S` is crossed an even number of times; in particular it cannot be crossed exactly
once. Formally: if every dart at `x` other than `d₀` has both of its sides on the same side of
`S`, then so does `d₀`. -/
theorem no_single_crossing (S : F → Prop) (x : V) (d₀ : D) (h₀ : M.src d₀ = x)
    (hothers : ∀ d, M.src d = x → d ≠ d₀ → (S (M.face d) ↔ S (M.face (M.α d)))) :
    S (M.face d₀) ↔ S (M.face (M.α d₀)) := by
  let χ : D → ZMod 2 := fun d => if S (M.face d) then 1 else 0
  let fib : Finset D := Finset.univ.filter (fun d => M.src d = x)
  have hperm : ∑ d ∈ fib, χ (M.prev d) = ∑ d ∈ fib, χ d := by
    refine Finset.sum_bij' (fun d _ => M.prev d) (fun d _ => M.next d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [M.src_prev]; exact hd
    · intro d hd
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [M.src_next]; exact hd
    · intro d _; exact M.next_prev d
    · intro d _; exact M.prev_next d
    · intro d _; rfl
  have hsum : ∑ d ∈ fib, (χ d + χ (M.α d)) = 0 := by
    have h1 : ∀ d, χ (M.α d) = χ (M.prev d) := by
      intro d; simp only [χ, M.face_prev]
    simp only [h1]
    rw [Finset.sum_add_distrib, hperm]
    exact CharTwo.add_self_eq_zero _
  have hsingle : ∑ d ∈ fib, (χ d + χ (M.α d)) = χ d₀ + χ (M.α d₀) := by
    refine Finset.sum_eq_single d₀ ?_ ?_
    · intro d hd hne
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      have := hothers d hd hne
      simp only [χ]
      by_cases hs : S (M.face d)
      · have hs' := this.mp hs
        simp only [hs, hs', ite_true]; exact CharTwo.add_self_eq_zero _
      · have hs' : ¬ S (M.face (M.α d)) := fun h => hs (this.mpr h)
        simp only [hs, hs', ite_false, add_zero]
    · intro hd
      exact absurd (by simp [fib, h₀]) hd
  rw [hsingle] at hsum
  simp only [χ] at hsum
  by_cases hs : S (M.face d₀) <;> by_cases hs' : S (M.face (M.α d₀))
  · exact ⟨fun _ => hs', fun _ => hs⟩
  · simp only [hs, hs', ite_true, ite_false, add_zero] at hsum; exact absurd hsum (by decide)
  · simp only [hs, hs', ite_true, ite_false, zero_add] at hsum; exact absurd hsum (by decide)
  · exact ⟨fun h => absurd h hs, fun h => absurd h hs'⟩

end PlanarMap

/-! ## Section 2: generic breadth-first layering and rooted parent structures -/

/-- `bfsReach R r k y`: the point `y` is reachable from the root `r` in at most `k` steps of the
one-step relation `R`. -/
def bfsReach {X : Type} (R : X → X → Prop) (r : X) : ℕ → X → Prop
  | 0, y => y = r
  | k + 1, y => bfsReach R r k y ∨ ∃ x, bfsReach R r k x ∧ R x y

/-- Reachability in at most `k` steps is monotone in `k`. -/
theorem bfsReach_mono {X : Type} (R : X → X → Prop) (r : X) {k k' : ℕ} (h : k ≤ k') {y : X}
    (hy : bfsReach R r k y) : bfsReach R r k' y := by
  induction h with
  | refl => exact hy
  | step _ ih => exact Or.inl ih

/-- **Generic breadth-first layering.** If every point is reachable from `r` along `R` (stated as
an induction principle), then there is a depth function with `depth r = 0`, such that every other
point has an `R`-predecessor exactly one layer closer to the root, and such that `R` never jumps
forward by more than one layer. -/
theorem exists_bfs_depth {X : Type} (R : X → X → Prop) (r : X)
    (hconn : ∀ P : X → Prop, P r → (∀ x y, P x → R x y → P y) → ∀ x, P x) :
    ∃ depth : X → ℕ, depth r = 0 ∧ (∀ y, y ≠ r → ∃ x, R x y ∧ depth x + 1 = depth y) ∧
      (∀ x y, R x y → depth y ≤ depth x + 1) := by
  classical
  have hall : ∀ y, ∃ k, bfsReach R r k y := by
    refine hconn _ ⟨0, rfl⟩ ?_
    rintro x y ⟨k, hk⟩ hxy
    exact ⟨k + 1, Or.inr ⟨x, hk, hxy⟩⟩
  refine ⟨fun y => Nat.find (hall y), ?_, ?_, ?_⟩
  · exact (Nat.find_eq_zero (hall r)).mpr rfl
  · intro y hy
    show ∃ x, R x y ∧ Nat.find (hall x) + 1 = Nat.find (hall y)
    have hspec := Nat.find_spec (hall y)
    cases hk : Nat.find (hall y) with
    | zero => rw [hk] at hspec; exact absurd hspec hy
    | succ k =>
      rw [hk] at hspec
      have hmin : ¬ bfsReach R r k y := Nat.find_min (hall y) (by omega)
      rcases hspec with h | ⟨x, hx, hxy⟩
      · exact absurd h hmin
      · refine ⟨x, hxy, ?_⟩
        have hle : Nat.find (hall x) ≤ k := Nat.find_min' (hall x) hx
        by_contra hne
        have hlt : Nat.find (hall x) + 1 ≤ k := by omega
        exact hmin (bfsReach_mono R r hlt (Or.inr ⟨x, Nat.find_spec (hall x), hxy⟩))
  · intro x y hxy
    show Nat.find (hall y) ≤ Nat.find (hall x) + 1
    exact Nat.find_min' (hall y) (Or.inr ⟨x, Nat.find_spec (hall x), hxy⟩)

/-- Iterating a parent function that lowers depth by one lowers depth by the number of steps. -/
theorem iterate_depth_sub {X : Type} (par : X → X) (depth : X → ℕ)
    (h : ∀ x, depth (par x) = depth x - 1) (k : ℕ) (x : X) :
    depth (par^[k] x) = depth x - k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, h]; omega

/-- Climbing `depth x` parent steps from `x` reaches the unique depth-zero point. -/
theorem iterate_depth_eq_root {X : Type} (par : X → X) (depth : X → ℕ) (r : X)
    (h : ∀ x, depth (par x) = depth x - 1) (h0 : ∀ x, depth x = 0 → x = r) (x : X) :
    par^[depth x] x = r :=
  h0 _ (by rw [iterate_depth_sub par depth h]; omega)

/-- **Counting parent darts.** Let `p` assign to every non-root key `x` a dart with key `x` whose
opposite dart has a key of rank exactly one less. Then the parent darts and their opposites form
two disjoint families, each of size `|X| - 1`. -/
theorem card_parentDart_pair {X E : Type} [Fintype X] [DecidableEq X] [DecidableEq E]
    (a : E → E) (ha : ∀ d, a (a d) = d) (key : E → X) (r : X) (p : X → E) (rank : X → ℕ)
    (hkey : ∀ x, x ≠ r → key (p x) = x)
    (hrank : ∀ x, x ≠ r → rank (key (a (p x))) + 1 = rank x) :
    Disjoint ((Finset.univ.erase r).image p) (((Finset.univ.erase r).image p).image a) ∧
      ((Finset.univ.erase r).image p).card = Fintype.card X - 1 ∧
      (((Finset.univ.erase r).image p).image a).card = Fintype.card X - 1 := by
  have hinj : Set.InjOn p (Finset.univ.erase r : Finset X) := by
    intro x hx y hy hxy
    have hx' : x ≠ r := Finset.ne_of_mem_erase hx
    have hy' : y ≠ r := Finset.ne_of_mem_erase hy
    rw [← hkey x hx', ← hkey y hy', hxy]
  have hainj : Function.Injective a := fun u v huv => by
    have := congrArg a huv
    rwa [ha, ha] at this
  have hc1 : ((Finset.univ.erase r).image p).card = Fintype.card X - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]
  refine ⟨?_, hc1, ?_⟩
  · rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨e, he, hed⟩ := Finset.mem_image.mp hd'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    have hx' : x ≠ r := Finset.ne_of_mem_erase hx
    have hy' : y ≠ r := Finset.ne_of_mem_erase hy
    have h1 := hrank x hx'
    have h2 := hrank y hy'
    rw [hed, hkey x hx'] at h2
    rw [← hed, ha, hkey y hy'] at h1
    omega
  · rw [Finset.card_image_of_injective _ hainj, hc1]

/-! ## Section 3: rooted spanning trees -/

/-- A **rooted spanning tree** of a planar map, presented by parent pointers: every non-root
vertex `v` owns a *parent dart* leaving `v` whose target is exactly one level closer to the root.
`depth` is then the tree distance to the root, and the tree edges are the parent darts together
with their opposite darts. Every spanning tree of the underlying graph, rooted at any vertex,
arises in this way. -/
structure RootedSpanningTree (M : PlanarMap V F D) where
  -- The root vertex.
  root : V
  -- The dart from a non-root vertex to its parent (unconstrained at the root).
  parentDart : V → D
  -- Tree distance to the root.
  depth : V → ℕ
  -- The root has depth zero.
  depth_root : depth root = 0
  -- The parent dart of `v` leaves `v`.
  src_parentDart : ∀ v, v ≠ root → M.src (parentDart v) = v
  -- The parent is exactly one level closer to the root.
  depth_parent : ∀ v, v ≠ root → depth (M.tgt (parentDart v)) + 1 = depth v

namespace RootedSpanningTree

variable {M : PlanarMap V F D} (T : RootedSpanningTree M)

/-- A dart lies on a tree edge if it is a parent dart or the opposite of one. -/
def IsTreeDart (d : D) : Prop :=
  ∃ v, v ≠ T.root ∧ (d = T.parentDart v ∨ d = M.α (T.parentDart v))

/-- Tree-edge membership is invariant under `α`. -/
theorem isTreeDart_α {d : D} (h : T.IsTreeDart d) : T.IsTreeDart (M.α d) := by
  obtain ⟨v, hv, rfl | rfl⟩ := h
  · exact ⟨v, hv, Or.inr rfl⟩
  · exact ⟨v, hv, Or.inl (M.α_invol _)⟩

/-- A dart lies on a tree edge iff its opposite dart does. -/
theorem isTreeDart_α_iff {d : D} : T.IsTreeDart (M.α d) ↔ T.IsTreeDart d :=
  ⟨fun h => by have := T.isTreeDart_α h; rwa [M.α_invol] at this, T.isTreeDart_α⟩

variable [DecidableEq V]

/-- The parent of a vertex (the root is its own parent). -/
def par (v : V) : V := if v = T.root then T.root else M.tgt (T.parentDart v)

/-- The parent of the root vertex is itself. -/
theorem par_root : T.par T.root = T.root := by simp [par]

/-- For a non-root vertex, `par v` is the target of its parent dart. -/
theorem par_of_ne {v : V} (hv : v ≠ T.root) : T.par v = M.tgt (T.parentDart v) := by
  simp [par, hv]

/-- Taking one parent step lowers vertex depth by one. -/
theorem depth_par (v : V) : T.depth (T.par v) = T.depth v - 1 := by
  by_cases hv : v = T.root
  · subst hv; rw [T.par_root, T.depth_root]
  · rw [T.par_of_ne hv]; have := T.depth_parent v hv; omega

/-- The root is the unique vertex of depth zero. -/
theorem eq_root_of_depth_eq_zero {v : V} (h : T.depth v = 0) : v = T.root := by
  by_contra hv
  have := T.depth_parent v hv
  omega

/-- Climbing `k` parent steps lowers vertex depth by `k`. -/
theorem depth_iterate_par (k : ℕ) (v : V) : T.depth (T.par^[k] v) = T.depth v - k :=
  iterate_depth_sub T.par T.depth T.depth_par k v

/-- Climbing `depth v` parent steps from `v` reaches the root. -/
theorem iterate_par_depth (v : V) : T.par^[T.depth v] v = T.root :=
  iterate_depth_eq_root T.par T.depth T.root T.depth_par (fun _ => T.eq_root_of_depth_eq_zero) v

/-- The ancestors of `u` (including `u` and the root): the vertices of the tree path from `u` to
the root. -/
def anc (u : V) : Finset V := (Finset.range (T.depth u + 1)).image (fun k => T.par^[k] u)

/-- Membership characterization for the ancestor set `T.anc u`. -/
theorem mem_anc {u x : V} : x ∈ T.anc u ↔ ∃ k, k ≤ T.depth u ∧ T.par^[k] u = x := by
  simp only [anc, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- Every vertex belongs to its own ancestor set. -/
theorem self_mem_anc (u : V) : u ∈ T.anc u := T.mem_anc.mpr ⟨0, Nat.zero_le _, rfl⟩

/-- The root belongs to every vertex's ancestor set. -/
theorem root_mem_anc (u : V) : T.root ∈ T.anc u :=
  T.mem_anc.mpr ⟨T.depth u, le_refl _, T.iterate_par_depth u⟩

/-- The ancestor set `T.anc u` is closed under taking parents. -/
theorem par_mem_anc {u x : V} (h : x ∈ T.anc u) : T.par x ∈ T.anc u := by
  obtain ⟨k, hk, rfl⟩ := T.mem_anc.mp h
  rcases Nat.lt_or_ge k (T.depth u) with hlt | hge
  · exact T.mem_anc.mpr ⟨k + 1, hlt, Function.iterate_succ_apply' _ _ _⟩
  · have hk' : k = T.depth u := le_antisymm hk hge
    subst hk'
    rw [T.iterate_par_depth, T.par_root]
    exact T.root_mem_anc u

/-- A root path from `u` has at most `T.depth u + 1` vertices. -/
theorem card_anc_le (u : V) : (T.anc u).card ≤ T.depth u + 1 := by
  unfold anc
  exact Finset.card_image_le.trans (by simp)

/-- Depth is injective along a root path. -/
theorem depth_injOn_anc (u : V) : Set.InjOn T.depth (T.anc u : Set V) := by
  intro x hx y hy hxy
  obtain ⟨k, hk, rfl⟩ := T.mem_anc.mp hx
  obtain ⟨j, hj, rfl⟩ := T.mem_anc.mp hy
  rw [T.depth_iterate_par, T.depth_iterate_par] at hxy
  have : k = j := by omega
  rw [this]

/-- **Crossings climb to the exceptional vertices.** Let `S` be a set of faces and `U` a set of
vertices such that no non-tree dart leaving a vertex outside `U` crosses the boundary of `S`. Then
every vertex incident to a boundary-crossing dart is an ancestor of some vertex of `U`.

The proof looks at a deepest offending vertex: none of its child edges cross, so its parent edge
would be the *only* crossing dart around it, contradicting the even-crossing lemma. -/
theorem crossing_subset_anc (S : F → Prop) (U : Finset V)
    (hU : ∀ d, ¬ T.IsTreeDart d → M.src d ∉ U → (S (M.face d) ↔ S (M.face (M.α d))))
    (d : D) (hcross : ¬ (S (M.face d) ↔ S (M.face (M.α d)))) :
    ∃ u ∈ U, M.src d ∈ T.anc u := by
  have key : ∀ n x, Finset.univ.sup T.depth + 1 ≤ T.depth x + n → (∀ u ∈ U, x ∉ T.anc u) →
      ∀ d, M.src d = x → (S (M.face d) ↔ S (M.face (M.α d))) := by
    intro n
    induction n with
    | zero =>
      intro x hB
      have := Finset.le_sup (f := T.depth) (Finset.mem_univ x)
      omega
    | succ n ih =>
      intro x hB hx
      have h1 : ∀ d, M.src d = x → (x ≠ T.root → d ≠ T.parentDart x) →
          (S (M.face d) ↔ S (M.face (M.α d))) := by
        intro d hd hne
        by_cases htree : T.IsTreeDart d
        · obtain ⟨v, hv, rfl | rfl⟩ := htree
          · rw [T.src_parentDart v hv] at hd
            subst hd
            exact absurd rfl (hne hv)
          · have hpar : T.par v = x := by rw [T.par_of_ne hv]; exact hd
            have hvU : ∀ u ∈ U, v ∉ T.anc u := fun u hu hv' => hx u hu (hpar ▸ T.par_mem_anc hv')
            have hdep : T.depth v = T.depth x + 1 := by
              have := T.depth_parent v hv
              rw [← hpar, T.par_of_ne hv]; omega
            have := ih v (by omega) hvU (T.parentDart v) (T.src_parentDart v hv)
            rw [M.α_invol]
            exact this.symm
        · exact hU d htree (fun hmem => hx x (hd ▸ hmem) (T.self_mem_anc x))
      intro d hd
      by_cases hroot : x = T.root
      · exact h1 d hd (fun h => absurd hroot h)
      · by_cases hdp : d = T.parentDart x
        · subst hdp
          exact M.no_single_crossing S x _ (T.src_parentDart x hroot)
            (fun d' hd' hne => h1 d' hd' (fun _ => hne))
        · exact h1 d hd (fun _ => hdp)
  by_contra hcon
  push Not at hcon
  exact hcross (key (Finset.univ.sup T.depth + 1) (M.src d) (by omega) hcon d rfl)

/-! ## Section 4: the dual spanning tree (cotree) -/

/-- **The cotree is connected.** A face property that holds at one face and propagates across
every non-tree edge holds at every face. (If it failed somewhere, the boundary of the set of faces
satisfying it would consist of tree edges only, and a nonempty set of tree edges always has a
vertex of odd degree, contradicting the even-crossing lemma.) -/
theorem cotree_connected (Q : F → Prop) (f₀ : F) (h₀ : Q f₀)
    (hstep : ∀ d, ¬ T.IsTreeDart d → Q (M.face d) → Q (M.face (M.α d))) : ∀ f, Q f := by
  have hiff : ∀ d, ¬ T.IsTreeDart d → (Q (M.face d) ↔ Q (M.face (M.α d))) := by
    intro d hd
    refine ⟨hstep d hd, fun h => ?_⟩
    have := hstep (M.α d) (fun ht => hd (T.isTreeDart_α_iff.mp ht)) h
    rwa [M.α_invol] at this
  have hnc : ∀ d, Q (M.face d) ↔ Q (M.face (M.α d)) := by
    intro d
    by_contra hcross
    obtain ⟨u, hu, _⟩ := T.crossing_subset_anc Q ∅ (fun d hd _ => hiff d hd) d hcross
    simp at hu
  have hall : ∀ d, Q (M.face d) := by
    refine M.connected (fun d => Q (M.face d)) ?_ ?_ ?_ ?_
    · obtain ⟨d, hd⟩ := M.face_surj f₀
      exact ⟨d, by rw [hd]; exact h₀⟩
    · intro d hd; exact (hnc d).mp hd
    · intro d hd
      have h1 : Q (M.face (M.α (M.next d))) := by rw [M.face_α_next]; exact hd
      exact (hnc (M.next d)).mpr h1
    · intro d hd; rw [M.face_prev]; exact (hnc d).mp hd
  intro f
  obtain ⟨d, hd⟩ := M.face_surj f
  rw [← hd]; exact hall d

end RootedSpanningTree

/-- A **rooted cotree** of a spanning tree `T`: a rooted spanning tree of the *dual* graph that
uses only non-tree edges. Every non-root face `f` owns a dual parent dart lying on `f`, on a
non-tree edge, whose other side is a face exactly one level closer to the root face. -/
structure Cotree {M : PlanarMap V F D} (T : RootedSpanningTree M) where
  -- The root face.
  rootFace : F
  -- The dart of a non-root face across which its dual parent lies.
  parentDart : F → D
  -- Dual tree distance to the root face.
  depth : F → ℕ
  -- The root face has depth zero.
  depth_root : depth rootFace = 0
  -- The dual parent dart of `f` lies on `f`.
  face_parentDart : ∀ f, f ≠ rootFace → M.face (parentDart f) = f
  -- Dual parent darts lie on non-tree edges.
  not_tree : ∀ f, f ≠ rootFace → ¬ T.IsTreeDart (parentDart f)
  -- The dual parent is exactly one level closer to the root face.
  depth_parent : ∀ f, f ≠ rootFace → depth (M.face (M.α (parentDart f))) + 1 = depth f

/-- Every spanning tree has a rooted cotree with any prescribed root face (dual breadth-first
search along non-tree edges, which reaches every face by `cotree_connected`). -/
theorem RootedSpanningTree.exists_cotree [DecidableEq V] {M : PlanarMap V F D}
    (T : RootedSpanningTree M) (f₀ : F) : ∃ K : Cotree T, K.rootFace = f₀ := by
  obtain ⟨depth, h0, hpar, _⟩ := exists_bfs_depth
    (fun f g => ∃ d, ¬ T.IsTreeDart d ∧ M.face d = f ∧ M.face (M.α d) = g) f₀
    (fun P hr hstep => T.cotree_connected P f₀ hr
      (fun d hd hq => hstep _ _ hq ⟨d, hd, rfl, rfl⟩))
  have hex : ∀ g, g ≠ f₀ →
      ∃ e, M.face e = g ∧ ¬ T.IsTreeDart e ∧ depth (M.face (M.α e)) + 1 = depth g := by
    intro g hg
    obtain ⟨x, ⟨d, hd, hx, hgd⟩, hdep⟩ := hpar g hg
    refine ⟨M.α d, hgd, fun ht => hd (T.isTreeDart_α_iff.mp ht), ?_⟩
    rw [M.α_invol, hx]; exact hdep
  obtain ⟨d₀, _⟩ := M.face_surj f₀
  have : Nonempty D := ⟨d₀⟩
  choose! pd hpd using hex
  exact ⟨⟨f₀, pd, depth, h0, fun f hf => (hpd f hf).1, fun f hf => (hpd f hf).2.1,
    fun f hf => (hpd f hf).2.2⟩, rfl⟩

namespace Cotree

variable {M : PlanarMap V F D} {T : RootedSpanningTree M} (K : Cotree T)

/-- A dual parent dart of a face other than `c` is not on the edge of `K.parentDart c`. -/
theorem parentDart_ne_of_ne {c h : F} (hc : c ≠ K.rootFace) (hh : h ≠ K.rootFace) (hne : h ≠ c) :
    K.parentDart h ≠ K.parentDart c ∧ K.parentDart h ≠ M.α (K.parentDart c) := by
  constructor
  · intro heq
    apply hne
    rw [← K.face_parentDart h hh, heq, K.face_parentDart c hc]
  · intro heq
    have h1 := K.depth_parent h hh
    have h2 := K.depth_parent c hc
    rw [heq, M.α_invol, K.face_parentDart c hc] at h1
    rw [← heq, K.face_parentDart h hh] at h2
    omega

/-- **Tree–cotree decomposition.** Every non-tree dart is a dual parent dart or the opposite of
one. This is where Euler's formula enters: the `2 (|V| - 1)` tree darts and the `2 (|F| - 1)`
cotree darts are disjoint and together number `|D|`, so they exhaust all darts. -/
theorem cover [DecidableEq V] [DecidableEq F] [DecidableEq D] (d : D) (hd : ¬ T.IsTreeDart d) :
    ∃ f, f ≠ K.rootFace ∧ (d = K.parentDart f ∨ d = M.α (K.parentDart f)) := by
  obtain ⟨hT, hT1, hT2⟩ := card_parentDart_pair M.α M.α_invol M.src T.root T.parentDart T.depth
    T.src_parentDart T.depth_parent
  obtain ⟨hC, hC1, hC2⟩ := card_parentDart_pair M.α M.α_invol M.face K.rootFace K.parentDart
    K.depth K.face_parentDart K.depth_parent
  have htree : ∀ e ∈ (Finset.univ.erase T.root).image T.parentDart ∪
      ((Finset.univ.erase T.root).image T.parentDart).image M.α, T.IsTreeDart e := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact ⟨v, Finset.ne_of_mem_erase hv, Or.inl rfl⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he'
      exact ⟨v, Finset.ne_of_mem_erase hv, Or.inr rfl⟩
  have hcot : ∀ e ∈ (Finset.univ.erase K.rootFace).image K.parentDart ∪
      ((Finset.univ.erase K.rootFace).image K.parentDart).image M.α,
      ∃ f, f ≠ K.rootFace ∧ (e = K.parentDart f ∨ e = M.α (K.parentDart f)) := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
      exact ⟨f, Finset.ne_of_mem_erase hf, Or.inl rfl⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he'
      exact ⟨f, Finset.ne_of_mem_erase hf, Or.inr rfl⟩
  have hdisj := Finset.disjoint_left.mpr (fun e he he' => by
    obtain ⟨f, hf, h⟩ := hcot e he'
    have hnt : ¬ T.IsTreeDart e := by
      rcases h with rfl | rfl
      · exact K.not_tree f hf
      · exact fun ht => K.not_tree f hf (T.isTreeDart_α_iff.mp ht)
    exact hnt (htree e he))
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [Finset.card_union_of_disjoint hT, Finset.card_union_of_disjoint hC, hT1, hT2, hC1, hC2]
    at hcard
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
  have hF : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨K.rootFace⟩
  have heuler := M.euler
  have huniv := Finset.eq_univ_of_card _ (hcard.trans (by omega))
  have hmem := Finset.mem_univ d
  rw [← huniv] at hmem
  rcases Finset.mem_union.mp hmem with h | h
  · exact absurd (htree d h) hd
  · exact hcot d h

variable [DecidableEq F]

/-- The dual parent of a face (the root face is its own parent). -/
def par (f : F) : F := if f = K.rootFace then K.rootFace else M.face (M.α (K.parentDart f))

/-- The dual parent of the root face is itself. -/
theorem par_root : K.par K.rootFace = K.rootFace := by simp [par]

/-- For a non-root face, `K.par f` is the face across its dual parent dart. -/
theorem par_of_ne {f : F} (hf : f ≠ K.rootFace) : K.par f = M.face (M.α (K.parentDart f)) := by
  simp [par, hf]

/-- Taking one dual parent step lowers face depth by one. -/
theorem depth_par (f : F) : K.depth (K.par f) = K.depth f - 1 := by
  by_cases hf : f = K.rootFace
  · subst hf; rw [K.par_root, K.depth_root]
  · rw [K.par_of_ne hf]; have := K.depth_parent f hf; omega

/-- The root face is the unique face of dual depth zero. -/
theorem eq_root_of_depth_eq_zero {f : F} (h : K.depth f = 0) : f = K.rootFace := by
  by_contra hf
  have := K.depth_parent f hf
  omega

/-- `K.InSub c g`: the face `g` lies in the dual subtree hanging below the face `c`, i.e. `c` is a
dual ancestor of `g`. For a non-root face `c` this is the region on the `c`-side of the
fundamental cycle of the non-tree edge `K.parentDart c`. -/
def InSub (c g : F) : Prop := ∃ k, K.par^[k] g = c

/-- Every face lies in its own dual subtree. -/
theorem inSub_self (c : F) : K.InSub c c := ⟨0, rfl⟩

/-- Every face lies in the dual subtree of the root face. -/
theorem inSub_root (g : F) : K.InSub K.rootFace g :=
  ⟨K.depth g, iterate_depth_eq_root K.par K.depth K.rootFace K.depth_par
    (fun _ => K.eq_root_of_depth_eq_zero) g⟩

/-- Faces in the dual subtree below `c` have depth at least `K.depth c`. -/
theorem depth_le_of_inSub {c g : F} (h : K.InSub c g) : K.depth c ≤ K.depth g := by
  obtain ⟨k, rfl⟩ := h
  rw [iterate_depth_sub K.par K.depth K.depth_par]; omega

/-- A face distinct from `c` lies below `c` iff its dual parent lies below `c`. -/
theorem inSub_par_iff {c g : F} (hne : g ≠ c) : K.InSub c g ↔ K.InSub c (K.par g) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact absurd hk hne
    | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- The dual parent of a non-root face `c` does not lie in the subtree below `c`. -/
theorem not_inSub_par {c : F} (hc : c ≠ K.rootFace) : ¬ K.InSub c (K.par c) := by
  intro h
  have h1 := K.depth_le_of_inSub h
  rw [K.depth_par] at h1
  have := K.depth_parent c hc
  omega

/-- **Deleting a cotree edge leaves exactly two components.** Any face property `Q` that is
invariant across every non-tree edge other than the edge of `K.parentDart c` is constant on the
dual subtree below `c` and constant on its complement. -/
theorem two_components {c : F} (hc : c ≠ K.rootFace) (Q : F → Prop)
    (hQ : ∀ d, ¬ T.IsTreeDart d → d ≠ K.parentDart c → d ≠ M.α (K.parentDart c) →
      (Q (M.face d) ↔ Q (M.face (M.α d)))) (g : F) :
    (K.InSub c g → (Q g ↔ Q c)) ∧ (¬ K.InSub c g → (Q g ↔ Q K.rootFace)) := by
  have hstep : ∀ h, h ≠ K.rootFace → h ≠ c → (Q h ↔ Q (K.par h)) := by
    intro h hh hne
    obtain ⟨h1, h2⟩ := K.parentDart_ne_of_ne hc hh hne
    have := hQ (K.parentDart h) (K.not_tree h hh) h1 h2
    rwa [K.face_parentDart h hh, ← K.par_of_ne hh] at this
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing g with
    | zero => rw [← hk]; rfl
    | succ k ih =>
      by_cases hgc : g = c
      · rw [hgc]
      · have hgr : g ≠ K.rootFace := by
          rintro rfl
          rw [Function.iterate_succ_apply, K.par_root] at hk
          have := K.depth_le_of_inSub ⟨k, hk⟩
          have := K.depth_parent c hc
          rw [K.depth_root] at *
          omega
        rw [Function.iterate_succ_apply] at hk
        exact (hstep g hgr hgc).trans (ih (K.par g) hk)
  · have key : ∀ n g, K.depth g ≤ n → ¬ K.InSub c g → (Q g ↔ Q K.rootFace) := by
      intro n
      induction n with
      | zero =>
        intro g hg _
        rw [K.eq_root_of_depth_eq_zero (Nat.le_zero.mp hg)]
      | succ n ih =>
        intro g hg hns
        by_cases hgr : g = K.rootFace
        · rw [hgr]
        · have hgc : g ≠ c := fun h => hns (h ▸ K.inSub_self c)
          have hd : K.depth (K.par g) ≤ n := by rw [K.depth_par]; omega
          exact (hstep g hgr hgc).trans
            (ih (K.par g) hd (fun h => hns ((K.inSub_par_iff hgc).mpr h)))
    exact key (K.depth g) g (le_refl _)

variable [DecidableEq V] [DecidableEq D]

/-- Apart from the edge of `K.parentDart c` itself, no non-tree edge leaves the dual subtree
below `c`. -/
theorem inSub_iff_of_not_tree {c : F} {d : D} (hd : ¬ T.IsTreeDart d)
    (h1 : d ≠ K.parentDart c) (h2 : d ≠ M.α (K.parentDart c)) :
    K.InSub c (M.face d) ↔ K.InSub c (M.face (M.α d)) := by
  obtain ⟨g, hg, rfl | rfl⟩ := K.cover d hd
  · have hgc : g ≠ c := fun h => h1 (h ▸ rfl)
    rw [K.face_parentDart g hg, K.inSub_par_iff hgc, K.par_of_ne hg]
  · have hgc : g ≠ c := fun h => h2 (h ▸ rfl)
    rw [M.α_invol, K.face_parentDart g hg, K.inSub_par_iff hgc, K.par_of_ne hg]

/-- **Boundary vertices lie on the fundamental cycle's root paths.** A vertex that touches both a
face inside the dual subtree below `c` and a face outside it lies on the tree path from one of
the two endpoints of the non-tree edge `K.parentDart c` to the root. -/
theorem boundary_subset_anc {c : F} (x : V)
    (hin : ∃ d, M.src d = x ∧ K.InSub c (M.face d))
    (hout : ∃ d, M.src d = x ∧ ¬ K.InSub c (M.face d)) :
    x ∈ T.anc (M.src (K.parentDart c)) ∪ T.anc (M.tgt (K.parentDart c)) := by
  have hcross : ∃ d, M.src d = x ∧
      ¬ (K.InSub c (M.face d) ↔ K.InSub c (M.face (M.α d))) := by
    by_contra hno
    have hno' : ∀ d, M.src d = x → (K.InSub c (M.face d) ↔ K.InSub c (M.face (M.α d))) :=
      fun d hd => by
        by_contra h
        exact hno ⟨d, hd, h⟩
    obtain ⟨d₁, hd₁, hs₁⟩ := hin
    obtain ⟨d₂, hd₂, hs₂⟩ := hout
    obtain ⟨k, hk⟩ := M.vertex_orbit d₁ d₂ (hd₁.trans hd₂.symm)
    have hall : ∀ k, K.InSub c (M.face (M.next^[k] d₁)) := by
      intro k
      induction k with
      | zero => exact hs₁
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hsrc : M.src (M.next (M.next^[k] d₁)) = x := by
          rw [M.src_next, M.src_iterate_next, hd₁]
        have := hno' _ hsrc
        rw [M.face_α_next] at this
        exact this.mpr ih
    exact hs₂ (hk ▸ hall k)
  obtain ⟨d, hdx, hd⟩ := hcross
  obtain ⟨u, hu, hmem⟩ := T.crossing_subset_anc (K.InSub c)
    {M.src (K.parentDart c), M.tgt (K.parentDart c)} (fun e he hsrc => by
      apply K.inSub_iff_of_not_tree he
      · rintro rfl; exact hsrc (by simp)
      · rintro rfl; exact hsrc (by simp [PlanarMap.tgt])) d hd
  rw [hdx] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact Finset.mem_union_left _ hmem
  · exact Finset.mem_union_right _ hmem

end Cotree

/-! ## Section 5: the Jordan partition of a fundamental cycle -/

/-- **Combinatorial Jordan curve theorem for fundamental cycles.** Let `T` be any rooted spanning
tree of a planar map and `e` any dart on a non-tree edge, running from `u = src e` to
`v = tgt e`. Then there is a set `Inside` of faces such that:

1. the edge of `e` has one side inside and one side outside;
2. no other non-tree edge has its two sides in different regions, so the fundamental cycle
   `C(T, e)` (the tree path from `u` to `v` closed up by `e`) is the whole frontier;
3. `Inside` and its complement are exactly the two connected components obtained by deleting the
   dual edge of `e` from the cotree: any face property invariant across the remaining non-tree
   edges is constant on each region;
4. **zero edges cross directly** from a vertex all of whose faces are inside to a vertex all of
   whose faces are outside;
5. every vertex touching both regions lies on the tree path from `u` or from `v` to the root
   (these two root paths contain the fundamental cycle `C(T, e)`).

The proof is purely combinatorial: Euler's formula makes the non-tree edges a spanning tree of
the dual graph, and `Inside` is one side of that dual tree after removing the dual edge of `e`. -/
theorem fundamental_cycle_jordan_partition [DecidableEq V] [DecidableEq F] [DecidableEq D]
    {M : PlanarMap V F D} (T : RootedSpanningTree M) (e : D) (he : ¬ T.IsTreeDart e) :
    ∃ Inside : F → Prop,
      (Inside (M.face e) ↔ ¬ Inside (M.face (M.α e))) ∧
      (∀ d, ¬ T.IsTreeDart d → d ≠ e → d ≠ M.α e →
        (Inside (M.face d) ↔ Inside (M.face (M.α d)))) ∧
      (∀ Q : F → Prop, (∀ d, ¬ T.IsTreeDart d → d ≠ e → d ≠ M.α e →
        (Q (M.face d) ↔ Q (M.face (M.α d)))) → ∀ g g', (Inside g ↔ Inside g') → (Q g ↔ Q g')) ∧
      (∀ d, (∀ d', M.src d' = M.src d → Inside (M.face d')) →
        ¬ (∀ d', M.src d' = M.tgt d → ¬ Inside (M.face d'))) ∧
      (∀ x, (∃ d, M.src d = x ∧ Inside (M.face d)) → (∃ d, M.src d = x ∧ ¬ Inside (M.face d)) →
        x ∈ T.anc (M.src e) ∪ T.anc (M.tgt e)) := by
  obtain ⟨K, -⟩ := T.exists_cotree (M.face e)
  obtain ⟨c, hc, hce⟩ := K.cover e he
  have hα : ∀ d, d ≠ e → d ≠ M.α e → d ≠ K.parentDart c ∧ d ≠ M.α (K.parentDart c) := by
    intro d h1 h2
    rcases hce with rfl | rfl
    · exact ⟨h1, h2⟩
    · rw [M.α_invol] at h2; exact ⟨h2, h1⟩
  refine ⟨K.InSub c, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : K.InSub c (M.face (K.parentDart c)) := by
      rw [K.face_parentDart c hc]; exact K.inSub_self c
    have h2 : ¬ K.InSub c (M.face (M.α (K.parentDart c))) := by
      rw [← K.par_of_ne hc]; exact K.not_inSub_par hc
    rcases hce with rfl | rfl
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [M.α_invol]
      exact ⟨fun h => absurd h h2, fun h => absurd h1 h⟩
  · intro d hd h1 h2
    exact K.inSub_iff_of_not_tree hd (hα d h1 h2).1 (hα d h1 h2).2
  · intro Q hQ g g' hgg'
    have h2 := fun g => K.two_components hc Q
      (fun d hd h1 h2 => hQ d hd
        (by rcases hce with rfl | rfl
            · exact h1
            · exact h2)
        (by rcases hce with rfl | rfl
            · exact h2
            · rw [M.α_invol]; exact h1)) g
    by_cases hg : K.InSub c g
    · exact ((h2 g).1 hg).trans ((h2 g').1 (hgg'.mp hg)).symm
    · exact ((h2 g).2 hg).trans ((h2 g').2 (fun h => hg (hgg'.mpr h))).symm
  · intro d hin hout
    exact hout (M.phi d) (M.src_phi d) (by rw [M.face_phi']; exact hin d rfl)
  · intro x hin hout
    have := K.boundary_subset_anc (c := c) x hin hout
    rcases hce with rfl | rfl
    · exact this
    · rw [Finset.union_comm]
      simpa [PlanarMap.tgt, M.α_invol] using this

/-! ## Section 6: planar triangulations -/

/-- A **planar triangulation**: a combinatorial planar map without loops in which every face is
bounded by exactly three darts (`φ³ = id`; looplessness makes the three darts and their three
corner vertices pairwise distinct). -/
structure PlanarTriangulation (V F D : Type) [Fintype V] [Fintype F] [Fintype D] extends
    PlanarMap V F D where
  -- No edge is a loop.
  loopless : ∀ d, src (α d) ≠ src d
  -- Every face has degree three: the face permutation `φ = σ⁻¹ ∘ α` has order three.
  phi_cube : ∀ d, prev (α (prev (α (prev (α d))))) = d

namespace PlanarTriangulation

variable (M : PlanarTriangulation V F D)

/-- In a triangulation, `φ³ = id`. -/
theorem phi_phi_phi (d : D) : M.phi (M.phi (M.phi d)) = d := M.phi_cube d

/-- Two darts on the same face are related by at most two steps of the face permutation. -/
theorem face_eq_cases {d d' : D} (h : M.face d = M.face d') :
    d' = d ∨ d' = M.phi d ∨ d' = M.phi (M.phi d) := by
  obtain ⟨k, hk⟩ := M.face_orbit d d' h
  have key : ∀ k, (fun x => M.prev (M.α x))^[k] d = d ∨
      (fun x => M.prev (M.α x))^[k] d = M.phi d ∨
      (fun x => M.prev (M.α x))^[k] d = M.phi (M.phi d) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (M.phi_phi_phi d)
  rw [← hk]
  exact key k

/-- **Every edge of a triangulation separates two distinct faces.** -/
theorem face_α_ne (d : D) : M.face (M.α d) ≠ M.face d := by
  intro h
  rcases M.face_eq_cases h.symm with h1 | h1 | h1
  · exact M.α_ne d h1
  · have h1' : M.prev (M.α d) = M.α d := h1.symm
    have h2 := M.phi_cube d
    rw [h1', M.α_invol] at h2
    have h3 : M.α (M.prev d) = M.next d := by rw [← h2, M.next_prev, h2]
    apply M.loopless (M.prev d)
    rw [h3, M.src_next, M.toPlanarMap.src_prev]
  · have h3 : M.α (M.prev (M.α d)) = M.next (M.α d) := by
      have : M.α d = M.prev (M.α (M.prev (M.α d))) := h1
      rw [this, M.next_prev, ← this]
    apply M.loopless (M.prev (M.α d))
    rw [h3, M.src_next, M.toPlanarMap.src_prev]

/-- Every vertex of a triangulation touches a face different from any prescribed face. -/
theorem exists_dart_face_ne (x : V) (f : F) : ∃ d, M.src d = x ∧ M.face d ≠ f := by
  obtain ⟨d, hd⟩ := M.src_surj x
  by_cases hf : M.face d = f
  · refine ⟨M.prev d, by rw [M.toPlanarMap.src_prev, hd], ?_⟩
    rw [M.toPlanarMap.face_prev, ← hf]
    exact M.face_α_ne d
  · exact ⟨d, hd, hf⟩

/-- In a loopless triangulation, `φ` has no fixed points. -/
theorem phi_ne (d : D) : M.phi d ≠ d := fun h => by
  have := M.toPlanarMap.src_phi d
  rw [h] at this
  exact M.loopless d this.symm

variable [DecidableEq F] [DecidableEq D]

/-- Every face of a triangulation is bounded by exactly three darts. -/
theorem card_face_fiber (f : F) : (Finset.univ.filter (fun d => M.face d = f)).card = 3 := by
  obtain ⟨d, hd⟩ := M.face_surj f
  rw [Finset.card_eq_three]
  refine ⟨d, M.phi d, M.phi (M.phi d), (M.phi_ne d).symm, ?_, (M.phi_ne (M.phi d)).symm, ?_⟩
  · intro h
    have h3 := M.phi_phi_phi d
    rw [← h] at h3
    exact M.phi_ne d h3
  · ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      exact M.face_eq_cases (hd.trans h.symm)
    · rintro (rfl | rfl | rfl)
      · exact hd
      · rw [M.toPlanarMap.face_phi', hd]
      · rw [M.toPlanarMap.face_phi', M.toPlanarMap.face_phi', hd]

/-- In a triangulation `|D| = 2 |E| = 3 |F|`. -/
theorem card_darts (M : PlanarTriangulation V F D) : Fintype.card D = 3 * Fintype.card F := by
  have h := Finset.card_eq_sum_card_fiberwise (f := M.face) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl (fun f _ => M.card_face_fiber f)]
  simp [Finset.card_univ, mul_comm]

/-- **Face count of a triangulation:** `|F| = 2 |V| - 4`. -/
theorem card_faces (M : PlanarTriangulation V F D) : Fintype.card F + 4 = 2 * Fintype.card V := by
  have h1 := M.card_darts
  have h2 := M.euler
  omega

/-- **Edge count of a triangulation:** `|E| = 3 |V| - 6`, stated for darts as
`|D| = 2 |E| = 6 |V| - 12`. -/
theorem card_darts_eq (M : PlanarTriangulation V F D) : Fintype.card D + 12 = 6 * Fintype.card V := by
  have h1 := M.card_darts
  have h2 := M.euler
  omega

/-- A triangulation has at least three vertices. -/
theorem three_le_card (M : PlanarTriangulation V F D) : 3 ≤ Fintype.card V := by
  have h1 := M.card_faces
  have hV : 0 < Fintype.card V := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hV
  obtain ⟨d, _⟩ := M.src_surj x
  have hF : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨M.face d⟩
  omega

end PlanarTriangulation

/-! ## Section 7: breadth-first spanning trees, weights, and separations -/

/-- **Breadth-first spanning trees exist.** Every planar map has, for any root, a rooted spanning
tree whose depth function is a breadth-first layering `L₀, L₁, …, L_d`: no dart jumps forward by
more than one level. -/
theorem PlanarMap.exists_bfsTree (M : PlanarMap V F D) (r : V) :
    ∃ T : RootedSpanningTree M, T.root = r ∧
      ∀ d, T.depth (M.tgt d) ≤ T.depth (M.src d) + 1 := by
  obtain ⟨depth, h0, hpar, hlip⟩ := exists_bfs_depth (fun u v => M.Adj u v) r
    (fun P hr hstep => M.vertex_induction P r hr (fun d hd => hstep _ _ hd ⟨d, rfl, rfl⟩))
  have hex : ∀ v, v ≠ r → ∃ e, M.src e = v ∧ depth (M.tgt e) + 1 = depth v := by
    intro v hv
    obtain ⟨x, ⟨d, hx, hd⟩, hdep⟩ := hpar v hv
    exact ⟨M.α d, hd, by rw [M.tgt_α, hx]; exact hdep⟩
  obtain ⟨d₀, _⟩ := M.src_surj r
  have : Nonempty D := ⟨d₀⟩
  choose! pd hpd using hex
  exact ⟨⟨r, pd, depth, h0, fun v hv => (hpd v hv).1, fun v hv => (hpd v hv).2⟩, rfl,
    fun d => hlip _ _ ⟨d, rfl, rfl⟩⟩

/-- Total weight of a set of vertices. -/
def wt {U : Type} (w : U → ℚ) (S : Finset U) : ℚ := ∑ v ∈ S, w v

/-- Nonnegative vertex weights have nonnegative subset weight. -/
theorem wt_nonneg {U : Type} {w : U → ℚ} (hw : ∀ v, 0 ≤ w v) (S : Finset U) : 0 ≤ wt w S :=
  Finset.sum_nonneg (fun v _ => hw v)

/-- Subset weight is monotone for nonnegative weights. -/
theorem wt_mono {U : Type} {w : U → ℚ} (hw : ∀ v, 0 ≤ w v) {S S' : Finset U} (h : S ⊆ S') :
    wt w S ≤ wt w S' :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => hw v)

/-- Subset weight is additive on disjoint vertex sets. -/
theorem wt_union {U : Type} [DecidableEq U] (w : U → ℚ) {S S' : Finset U} (h : Disjoint S S') :
    wt w (S ∪ S') = wt w S + wt w S' :=
  Finset.sum_union h

/-- A **vertex separation** `(A, B, C)` of a graph with adjacency relation `adj`: the three sets
partition the vertex set and no edge joins `A` directly to `B`. The set `C` is the separator. -/
structure IsSeparation {U : Type} [Fintype U] [DecidableEq U] (adj : U → U → Prop)
    (A B C : Finset U) : Prop where
  -- `A` and `B` are disjoint.
  disjAB : Disjoint A B
  -- `A` and `C` are disjoint.
  disjAC : Disjoint A C
  -- `B` and `C` are disjoint.
  disjBC : Disjoint B C
  -- The three parts cover all vertices.
  cover : A ∪ B ∪ C = Finset.univ
  -- No edge joins `A` to `B`.
  noEdge : ∀ a ∈ A, ∀ b ∈ B, ¬ adj a b

namespace IsSeparation

variable {U : Type} [Fintype U] [DecidableEq U] {adj : U → U → Prop} {A B C : Finset U}

/-- Swapping `A` and `B` preserves a separation when adjacency is symmetric. -/
theorem symm (h : IsSeparation adj A B C) (hadj : ∀ u v, adj u v → adj v u) :
    IsSeparation adj B A C :=
  ⟨h.disjAB.symm, h.disjBC, h.disjAC, by rw [Finset.union_comm B A]; exact h.cover,
    fun b hb a ha hba => h.noEdge a ha b hb (hadj b a hba)⟩

/-- A separation of a graph remains a separation of any subgraph. -/
theorem mono (h : IsSeparation adj A B C) {adj' : U → U → Prop}
    (hadj : ∀ u v, adj' u v → adj u v) : IsSeparation adj' A B C :=
  ⟨h.disjAB, h.disjAC, h.disjBC, h.cover, fun a ha b hb hab => h.noEdge a ha b hb (hadj a b hab)⟩

/-- The cardinalities of `A`, `B`, and `C` sum to `|U|`. -/
theorem card_add (h : IsSeparation adj A B C) : A.card + B.card + C.card = Fintype.card U := by
  rw [← Finset.card_univ, ← h.cover, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint h.disjAB]
  exact Finset.disjoint_union_left.mpr ⟨h.disjAC, h.disjBC⟩

/-- The weights of `A`, `B`, and `C` sum to the total weight. -/
theorem wt_add (h : IsSeparation adj A B C) (w : U → ℚ) :
    wt w A + wt w B + wt w C = ∑ v, w v := by
  rw [← h.cover, ← wt_union w h.disjAB, ← wt_union w
    (Finset.disjoint_union_left.mpr ⟨h.disjAC, h.disjBC⟩)]
  rfl

/-- Every vertex lies in `A`, `B`, or `C`. -/
theorem mem_cases (h : IsSeparation adj A B C) (x : U) : x ∈ A ∨ x ∈ B ∨ x ∈ C := by
  have := Finset.mem_univ x
  rw [← h.cover] at this
  simp only [Finset.mem_union] at this
  tauto

end IsSeparation

namespace PlanarMap

variable (M : PlanarMap V F D)

open Classical in
/-- Vertices strictly inside a set `S` of faces: all incident faces belong to `S`. -/
noncomputable def inner (S : F → Prop) : Finset V :=
  Finset.univ.filter (fun x => ∀ d, M.src d = x → S (M.face d))

/-- Vertices strictly outside a set `S` of faces: no incident face belongs to `S`. -/
noncomputable def outer (S : F → Prop) : Finset V := M.inner (fun f => ¬ S f)

/-- Membership characterization for strictly-inside vertices `M.inner S`. -/
theorem mem_inner {S : F → Prop} {x : V} : x ∈ M.inner S ↔ ∀ d, M.src d = x → S (M.face d) := by
  simp [inner]

/-- Membership characterization for strictly-outside vertices `M.outer S`. -/
theorem mem_outer {S : F → Prop} {x : V} :
    x ∈ M.outer S ↔ ∀ d, M.src d = x → ¬ S (M.face d) := by
  simp [outer, inner]

variable [DecidableEq V]

/-- Vertices on the frontier of a set `S` of faces: they touch `S` and its complement. -/
noncomputable def frontier (S : F → Prop) : Finset V := Finset.univ \ (M.inner S ∪ M.outer S)

/-- For any set `S` of faces, the strictly-inside vertices, the strictly-outside vertices and the
frontier vertices form a vertex separation: no edge joins a strictly-inside vertex to a
strictly-outside vertex, because both endpoints of an edge lie on a common face. -/
theorem isSeparation_inner_outer (S : F → Prop) :
    IsSeparation M.Adj (M.inner S) (M.outer S) (M.frontier S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨d, hd⟩ := M.src_surj x
    exact (M.mem_outer.mp hx') d hd ((M.mem_inner.mp hx) d hd)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [frontier, Finset.mem_sdiff, Finset.mem_union, not_or] at hx'
    exact hx'.2.1 hx
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [frontier, Finset.mem_sdiff, Finset.mem_union, not_or] at hx'
    exact hx'.2.2 hx
  · ext x
    simp only [frontier, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  · rintro a ha b hb ⟨d, hda, hdb⟩
    have h1 := (M.mem_inner.mp ha) d hda
    have h2 := (M.mem_outer.mp hb) (M.phi d) ((M.src_phi d).trans hdb)
    rw [M.face_phi'] at h2
    exact h2 h1

/-- Frontier vertices touch at least one face in `S` and one face outside `S`. -/
theorem mem_frontier {S : F → Prop} {x : V} (hx : x ∈ M.frontier S) :
    (∃ d, M.src d = x ∧ S (M.face d)) ∧ (∃ d, M.src d = x ∧ ¬ S (M.face d)) := by
  simp only [frontier, Finset.mem_sdiff, Finset.mem_union, not_or, Finset.mem_univ, true_and,
    mem_inner, mem_outer] at hx
  obtain ⟨h1, h2⟩ := hx
  constructor
  · by_contra h
    exact h2 (fun d hd hs => h ⟨d, hd, hs⟩)
  · by_contra h
    exact h1 (fun d hd => by
      by_contra hs
      exact h ⟨d, hd, hs⟩)

end PlanarMap


/-! ## Section 8: planar duality, edge deletion, and edge contraction -/

namespace PlanarMap

variable (M : PlanarMap V F D)

/-- Helper: iterating the conjugate `α ∘ next ∘ α` equals conjugating `next^[k]`. -/
theorem iterate_conj_α (k : ℕ) (d : D) :
    (fun x => M.α (M.next (M.α x)))^[k] d = M.α (M.next^[k] (M.α d)) := by
  induction k with
  | zero => simp [M.α_invol]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, M.α_invol]

/-- **The combinatorial dual map `M*`.** Vertices and faces swap roles (`V* = F`, `F* = V`), darts
and the edge involution `α` stay unchanged, the dual vertex rotation is `σ* = φ = σ⁻¹ ∘ α`, and
the dual face permutation is `φ* = α ∘ σ ∘ α` (whose orbits are the target-vertex fibres `M.tgt`).
Euler's formula `2|F| + 2|V| = |D| + 4` holds immediately by symmetry. -/
def dual : PlanarMap F V D where
  α := M.α
  next := M.phi
  prev := fun d => M.α (M.next d)
  src := M.face
  face := M.tgt
  α_invol := M.α_invol
  α_ne := M.α_ne
  prev_next := fun d => by simp [phi, M.next_prev, M.α_invol]
  next_prev := fun d => by simp [phi, M.α_invol, M.prev_next]
  src_next := M.face_phi
  face_phi := fun d => by simp [tgt, M.α_invol, M.src_next]
  src_surj := M.face_surj
  face_surj := fun v => by
    obtain ⟨d, hd⟩ := M.src_surj v
    exact ⟨M.α d, by simp [tgt, M.α_invol, hd]⟩
  vertex_orbit := M.face_orbit
  face_orbit := fun d d' h => by
    obtain ⟨k, hk⟩ := M.vertex_orbit (M.α d) (M.α d') h
    refine ⟨k, ?_⟩
    rw [M.iterate_conj_α, hk, M.α_invol]
  connected := fun P h0 hα hnext hprev =>
    M.connected P h0 hα
      (fun d hd => by
        have h1 := hprev d hd
        have h2 := hα _ h1
        rwa [M.α_invol] at h2)
      (fun d hd => by
        have h1 := hnext (M.α d) (hα d hd)
        simpa [phi, M.α_invol] using h1)
  euler := by have := M.euler; omega

/-- Helper: given a bijection `f` on a finite set whose orbits are connected, skipping a single
element `b` in an orbit of size ≥ 2 keeps all other elements in the same orbit. -/
private theorem skip_orbit_reach {X : Type} [DecidableEq X] (f : X → X)
    (b : X) (hb : f b ≠ b) (g : X → X)
    (hg : ∀ x, x ≠ b → g x = if f x = b then f b else f x)
    (x y : X) (hx : x ≠ b) (hy : y ≠ b) (hxy : ∃ k, f^[k] x = y) :
    ∃ k, g^[k] x = y := by
  obtain ⟨k, hk⟩ := hxy
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    cases k with
    | zero => exact ⟨0, hk⟩
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      by_cases hfx : f x = b
      · have hgx : g x = f b := by simp only [hg x hx, hfx, ↓reduceIte]
        cases k with
        | zero => rw [Function.iterate_zero_apply] at hk; exact absurd (hfx.symm.trans hk) hy.symm
        | succ k' =>
          rw [Function.iterate_succ_apply, hfx] at hk
          obtain ⟨m, hm⟩ := ih k' (by omega) (f b) hb hk
          exact ⟨m + 1, by rw [Function.iterate_succ_apply, hgx]; exact hm⟩
      · have hgx : g x = f x := by simp only [hg x hx, hfx, ↓reduceIte]
        obtain ⟨m, hm⟩ := ih k (by omega) (f x) hfx hk
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hgx]; exact hm⟩

/-- **Edge deletion in a combinatorial planar map.** Deleting a non-loop, non-bridge edge `e`
whose endpoints have degree at least two removes its two darts `{e, α e}` and merges the two
distinct faces `face e` and `face (α e)` into one, preserving combinatorial planarity and
Euler's formula `|V| - (|E| - 1) + (|F| - 1) = 2`. -/
def deleteEdge [DecidableEq F] [DecidableEq D] (e : D)
    (hloop : M.src (M.α e) ≠ M.src e)
    (hdeg1 : M.next e ≠ e) (hdeg2 : M.next (M.α e) ≠ M.α e)
    (hface : M.face (M.α e) ≠ M.face e) :
    PlanarMap V {f : F // f ≠ M.face (M.α e)} {d : D // d ≠ e ∧ d ≠ M.α e} :=
  let skipN : D → D := fun d =>
    if M.next d = e then M.next e else if M.next d = M.α e then M.next (M.α e) else M.next d
  let skipP : D → D := fun d =>
    if M.prev d = e then M.prev e else if M.prev d = M.α e then M.prev (M.α e) else M.prev d
  have hnext_ne_other : M.next e ≠ M.α e := fun h => hloop (by rw [← h, M.src_next])
  have hnextα_ne_other : M.next (M.α e) ≠ e := fun h => hloop (by rw [← M.src_next (M.α e), h])
  have hprev_ne : M.prev e ≠ e := fun h => hdeg1 (by have := M.next_prev e; rw [h] at this; exact this)
  have hprevα_ne : M.prev (M.α e) ≠ M.α e :=
    fun h => hdeg2 (by have := M.next_prev (M.α e); rw [h] at this; exact this)
  have hprev_ne_other : M.prev e ≠ M.α e := fun h => hloop (by rw [← h, M.src_prev])
  have hprevα_ne_other : M.prev (M.α e) ≠ e := fun h => hloop (by rw [← M.src_prev (M.α e), h])
  have hskipN_mem : ∀ d, d ≠ e → d ≠ M.α e → skipN d ≠ e ∧ skipN d ≠ M.α e := by
    intro d h1 h2
    simp only [skipN]
    split_ifs with c1 c2
    · exact ⟨hdeg1, hnext_ne_other⟩
    · exact ⟨hnextα_ne_other, hdeg2⟩
    · exact ⟨c1, c2⟩
  have hskipP_mem : ∀ d, d ≠ e → d ≠ M.α e → skipP d ≠ e ∧ skipP d ≠ M.α e := by
    intro d h1 h2
    simp only [skipP]
    split_ifs with c1 c2
    · exact ⟨hprev_ne, hprev_ne_other⟩
    · exact ⟨hprevα_ne_other, hprevα_ne⟩
    · exact ⟨c1, c2⟩
  have hprev_next : ∀ d, d ≠ e → d ≠ M.α e → skipP (skipN d) = d := by
    intro d h1 h2
    simp only [skipN, skipP]
    by_cases c1 : M.next d = e
    · simp only [c1, ↓reduceIte, M.prev_next]
      rw [← c1, M.prev_next]
    · by_cases c2 : M.next d = M.α e
      · simp only [c2, ↓reduceIte, M.prev_next, M.α_ne e]
        rw [← c2, M.prev_next]
      · simp only [c1, c2, ↓reduceIte, M.prev_next, h1, h2]
  have hnext_prev : ∀ d, d ≠ e → d ≠ M.α e → skipN (skipP d) = d := by
    intro d h1 h2
    simp only [skipN, skipP]
    by_cases c1 : M.prev d = e
    · simp only [c1, ↓reduceIte, M.next_prev]
      rw [← c1, M.next_prev]
    · by_cases c2 : M.prev d = M.α e
      · simp only [c2, ↓reduceIte, M.next_prev, M.α_ne e]
        rw [← c2, M.next_prev]
      · simp only [c1, c2, ↓reduceIte, M.next_prev, h1, h2]
  have hsrc_skipN : ∀ d, M.src (skipN d) = M.src d := by
    intro d
    simp only [skipN]
    split_ifs with c1 c2
    · rw [M.src_next, ← c1, M.src_next]
    · rw [M.src_next, ← c2, M.src_next]
    · exact M.src_next d
  have hphi_skip : ∀ d, skipP (M.α d) =
      if M.phi d = e then M.phi (M.α e)
      else if M.phi d = M.α e then M.phi e
      else M.phi d := by
    intro d
    simp only [skipP, phi, M.α_invol]
    rfl
  have hphi_e_mem : M.phi e ≠ e ∧ M.phi e ≠ M.α e :=
    ⟨fun h => hloop (by have := M.src_phi e; rw [h] at this; exact this.symm),
      fun h => hface (by rw [← h, M.face_phi'])⟩
  have hphiα_e_mem : M.phi (M.α e) ≠ e ∧ M.phi (M.α e) ≠ M.α e :=
    ⟨fun h => hface (by rw [← M.face_phi' (M.α e), h]),
      fun h => hloop.symm (by have := M.src_phi (M.α e); rw [h, M.tgt_α] at this; exact this.symm)⟩
  let mergeF : F → {f : F // f ≠ M.face (M.α e)} := fun f =>
    if h : f = M.face (M.α e) then ⟨M.face e, hface.symm⟩ else ⟨f, h⟩
  have hmergeF_eq : ∀ f g, mergeF f = mergeF g ↔
      f = g ∨ (f = M.face e ∧ g = M.face (M.α e)) ∨ (f = M.face (M.α e) ∧ g = M.face e) := by
    intro f g
    simp only [mergeF]
    by_cases hf : f = M.face (M.α e) <;> by_cases hg : g = M.face (M.α e)
    · simp [hf, hg]
    · simp [hf, hg, Subtype.mk.injEq, hface, eq_comm]
    · simp [hf, hg, Subtype.mk.injEq]
    · simp [hf, hg, Subtype.mk.injEq]
  have hface_phi' : ∀ d, mergeF (M.face (skipP (M.α d))) = mergeF (M.face d) := by
    intro d
    rw [hphi_skip]
    split_ifs with c1 c2
    · have hd : M.face d = M.face e := by rw [← M.face_phi' d, c1]
      rw [M.face_phi', hd]
      exact (hmergeF_eq _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · have hd : M.face d = M.face (M.α e) := by rw [← M.face_phi' d, c2]
      rw [M.face_phi', hd]
      exact (hmergeF_eq _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rw [M.face_phi']
  let phi' : {d : D // d ≠ e ∧ d ≠ M.α e} → {d : D // d ≠ e ∧ d ≠ M.α e} :=
    fun d => ⟨skipP (M.α d.1), hskipP_mem (M.α d.1)
      (fun h => d.2.2 (by have h' := congrArg M.α h; rwa [M.α_invol] at h')) (fun h => d.2.1 (M.α_injective h))⟩
  have hphi'_val : ∀ d, (phi' d).1 =
      if M.phi d.1 = e then M.phi (M.α e)
      else if M.phi d.1 = M.α e then M.phi e
      else M.phi d.1 := fun d => hphi_skip d.1
  have hphi_reach_on_other : ∀ (x y : {d : D // d ≠ e ∧ d ≠ M.α e}),
      M.face x.1 ≠ M.face e → M.face x.1 ≠ M.face (M.α e) → M.face x.1 = M.face y.1 →
      ∃ k, phi'^[k] x = y := by
    intro x y h1 h2 hxy
    obtain ⟨k, hk⟩ := M.face_orbit x.1 y.1 hxy
    refine ⟨k, Subtype.ext ?_⟩
    have key : ∀ j, (phi'^[j] x).1 = M.phi^[j] x.1 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hphi'_val, ih]
        have hf : M.face (M.phi^[j] x.1) = M.face x.1 := by
          clear ih hk
          induction j with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', M.face_phi', ihm]
        have hne1 : M.phi (M.phi^[j] x.1) ≠ e := fun h => h1 (by rw [← hf, ← M.face_phi', h])
        have hne2 : M.phi (M.phi^[j] x.1) ≠ M.α e := fun h => h2 (by rw [← hf, ← M.face_phi', h])
        simp [hne1, hne2]
    rw [key k]; exact hk
  have hphi_avoid : ∀ (a b : D) (k : ℕ), M.phi^[k] a = b →
      (∀ i < k, M.phi^[i] a ≠ e ∧ M.phi^[i] a ≠ M.α e) →
      ∀ (ha : a ≠ e ∧ a ≠ M.α e) (hb : b ≠ e ∧ b ≠ M.α e),
        phi'^[k] ⟨a, ha⟩ = ⟨b, hb⟩ := by
    intro a b k hk havoid ha hb
    apply Subtype.ext
    suffices h : (phi'^[k] ⟨a, ha⟩).1 = M.phi^[k] a by rw [h, hk]
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h0 := havoid 0 (Nat.zero_lt_succ k)
      have h1 : M.phi a ≠ e ∧ M.phi a ≠ M.α e := by
        cases k with
        | zero => rw [Function.iterate_succ_apply, Function.iterate_zero_apply] at hk; rw [hk]; exact hb
        | succ k' => exact havoid 1 (Nat.succ_lt_succ (Nat.zero_lt_succ k'))
      have hstep : phi' ⟨a, ha⟩ = ⟨M.phi a, h1⟩ := by
        apply Subtype.ext
        rw [hphi'_val]
        simp [h1.1, h1.2]
      rw [hstep]
      exact ih (M.phi a) (by rwa [Function.iterate_succ_apply] at hk)
        (fun i hi => by
          have := havoid (i + 1) (Nat.succ_lt_succ hi)
          rwa [Function.iterate_succ_apply] at this) h1
  have hreach_to_jump : ∀ (x : {d : D // d ≠ e ∧ d ≠ M.α e}) (t s : D)
      (ht : M.face x.1 = M.face t) (hts : t = e ∧ s = M.phi (M.α e) ∨ t = M.α e ∧ s = M.phi e)
      (hs : s ≠ e ∧ s ≠ M.α e),
      ∃ k, phi'^[k] x = ⟨s, hs⟩ := by
    intro x t s ht hts hs
    obtain ⟨k, hk⟩ := M.face_orbit x.1 t ht
    have hex : ∃ m, M.phi^[m] x.1 = t := ⟨k, hk⟩
    classical
    let m := Nat.find hex
    have hm : M.phi^[m] x.1 = t := Nat.find_spec hex
    have hmpos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm
      rcases hts with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact x.2.1 hm
      · exact x.2.2 hm
    have hprev_ne : ∀ i < m, M.phi^[i] x.1 ≠ e ∧ M.phi^[i] x.1 ≠ M.α e := by
      intro i hi
      have hnt : M.phi^[i] x.1 ≠ t := Nat.find_min hex hi
      have hfi : M.face (M.phi^[i] x.1) = M.face t := by
        rw [← ht]
        clear hnt hi
        induction i with
        | zero => rfl
        | succ j ihj => rw [Function.iterate_succ_apply', M.face_phi', ihj]
      rcases hts with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨hnt, fun h => hface (by rw [← h, hfi])⟩
      · exact ⟨fun h => hface (by rw [← hfi, h]), hnt⟩
    have hm1 := hprev_ne (m - 1) (by omega)
    have hstep1 := hphi_avoid x.1 (M.phi^[m - 1] x.1) (m - 1) rfl
      (fun i hi => hprev_ne i (by omega)) x.2 hm1
    have hstep2 : phi' ⟨M.phi^[m - 1] x.1, hm1⟩ = ⟨s, hs⟩ := by
      apply Subtype.ext
      rw [hphi'_val]
      have hmp : M.phi (M.phi^[m - 1] x.1) = t := by
        rw [← Function.iterate_succ_apply' M.phi (m - 1) x.1]; exact (Nat.sub_add_cancel hmpos).symm ▸ hm
      rw [hmp]
      rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [M.α_ne e]
    exact ⟨m, by
      rw [← Nat.sub_add_cancel hmpos, Function.iterate_succ_apply', hstep1, hstep2]⟩
  have hreach_from_start : ∀ (y : {d : D // d ≠ e ∧ d ≠ M.α e}) (t : D)
      (ht : M.face y.1 = M.face t) (hcase : t = e ∨ t = M.α e)
      (hpt : M.phi t ≠ e ∧ M.phi t ≠ M.α e),
      ∃ k, phi'^[k] ⟨M.phi t, hpt⟩ = y := by
    intro y t ht hcase hpt
    obtain ⟨k, hk⟩ := M.face_orbit (M.phi t) y.1 (by rw [M.face_phi', ht])
    have hex : ∃ m, M.phi^[m] (M.phi t) = y.1 := ⟨k, hk⟩
    classical
    let m := Nat.find hex
    have hm : M.phi^[m] (M.phi t) = y.1 := Nat.find_spec hex
    have havoid : ∀ i < m, M.phi^[i] (M.phi t) ≠ e ∧ M.phi^[i] (M.phi t) ≠ M.α e := by
      intro i hi
      have hnt : M.phi^[i] (M.phi t) ≠ t := by
        intro hhit
        have hlt : m - (i + 1) < m := by omega
        have hback : M.phi^[m - (i + 1)] (M.phi t) = y.1 := by
          have h1 : M.phi^[m - (i + 1)] (M.phi (M.phi^[i] (M.phi t))) = y.1 := by
            rw [← Function.iterate_succ_apply' M.phi i (M.phi t),
              ← Function.iterate_add_apply M.phi (m - (i + 1)) (i + 1) (M.phi t),
              Nat.sub_add_cancel (by omega)]
            exact hm
          rwa [hhit] at h1
        exact Nat.find_min hex hlt hback
      have hfi : M.face (M.phi^[i] (M.phi t)) = M.face t := by
        clear hnt hi
        induction i with
        | zero => exact M.face_phi' t
        | succ j ihj => rw [Function.iterate_succ_apply', M.face_phi', ihj]
      rcases hcase with rfl | rfl
      · exact ⟨hnt, fun h => hface (by rw [← h, hfi])⟩
      · exact ⟨fun h => hface (by rw [← hfi, h]), hnt⟩
    exact ⟨m, hphi_avoid (M.phi t) y.1 m hm havoid hpt y.2⟩
  { α := fun d => ⟨M.α d.1, fun h => d.2.2 (by have h' := congrArg M.α h; rwa [M.α_invol] at h'),
      fun h => d.2.1 (M.α_injective h)⟩
    next := fun d => ⟨skipN d.1, hskipN_mem d.1 d.2.1 d.2.2⟩
    prev := fun d => ⟨skipP d.1, hskipP_mem d.1 d.2.1 d.2.2⟩
    src := fun d => M.src d.1
    face := fun d => mergeF (M.face d.1)
    α_invol := fun d => Subtype.ext (M.α_invol d.1)
    α_ne := fun d h => M.α_ne d.1 (congrArg Subtype.val h)
    prev_next := fun d => Subtype.ext (hprev_next d.1 d.2.1 d.2.2)
    next_prev := fun d => Subtype.ext (hnext_prev d.1 d.2.1 d.2.2)
    src_next := fun d => hsrc_skipN d.1
    face_phi := fun d => hface_phi' d.1
    src_surj := fun v => by
      obtain ⟨d, hd⟩ := M.src_surj v
      by_cases h1 : d = e
      · rw [h1] at hd; exact ⟨⟨M.next e, hdeg1, hnext_ne_other⟩, by rw [M.src_next, hd]⟩
      · by_cases h2 : d = M.α e
        · rw [h2] at hd; exact ⟨⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩, by rw [M.src_next, hd]⟩
        · exact ⟨⟨d, h1, h2⟩, hd⟩
    face_surj := fun ⟨f, hf⟩ => by
      obtain ⟨d, hd⟩ := M.face_surj f
      by_cases h1 : d = e
      · rw [h1] at hd
        refine ⟨⟨M.phi e, hphi_e_mem⟩, ?_⟩
        simp only [mergeF, M.face_phi', hd, hf, ↓reduceDIte]
      · have h2 : d ≠ M.α e := fun h => hf (by rw [← hd, h])
        refine ⟨⟨d, h1, h2⟩, ?_⟩
        simp only [mergeF, hd, hf, ↓reduceDIte]
    vertex_orbit := fun d d' h => by
      by_cases hsrc : M.src d.1 = M.src e
      · have hg : ∀ x, x ≠ e → M.src x = M.src e →
            skipN x = if M.next x = e then M.next e else M.next x := by
          intro x _ hx
          have hneα : M.next x ≠ M.α e := fun h => hloop (by rw [← h, M.src_next, hx])
          simp [skipN, hneα]
        have horb := skip_orbit_reach M.next e hdeg1
          (fun x => if M.next x = e then M.next e else M.next x)
          (fun _ _ => rfl) d.1 d'.1 d.2.1 d'.2.1 (M.vertex_orbit d.1 d'.1 h)
        obtain ⟨k, hk⟩ := horb
        refine ⟨k, Subtype.ext ?_⟩
        have key2 : ∀ j, ((fun x : {d : D // d ≠ e ∧ d ≠ M.α e} =>
            (⟨skipN x.1, hskipN_mem x.1 x.2.1 x.2.2⟩ : {d : D // d ≠ e ∧ d ≠ M.α e}))^[j] d).1 =
            (fun x => if M.next x = e then M.next e else M.next x)^[j] d.1 := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; dsimp only; rw [ih]
            have hxne : ((fun x : {d : D // d ≠ e ∧ d ≠ M.α e} =>
                (⟨skipN x.1, hskipN_mem x.1 x.2.1 x.2.2⟩ :
                  {d : D // d ≠ e ∧ d ≠ M.α e}))^[j] d).1 ≠ e :=
              ((fun x : {d : D // d ≠ e ∧ d ≠ M.α e} =>
                (⟨skipN x.1, hskipN_mem x.1 x.2.1 x.2.2⟩ :
                  {d : D // d ≠ e ∧ d ≠ M.α e}))^[j] d).2.1
            have hxsrc : M.src ((fun x : {d : D // d ≠ e ∧ d ≠ M.α e} =>
                (⟨skipN x.1, hskipN_mem x.1 x.2.1 x.2.2⟩ :
                  {d : D // d ≠ e ∧ d ≠ M.α e}))^[j] d).1 = M.src e := by
              rw [← hsrc]
              clear ih hxne hk
              induction j with
              | zero => rfl
              | succ m ihm => rw [Function.iterate_succ_apply', hsrc_skipN, ihm]
            rw [ih] at hxne hxsrc
            exact hg _ hxne hxsrc
        rw [key2 k]; exact hk
      · by_cases hsrc2 : M.src d.1 = M.src (M.α e)
        · have hg : ∀ x, x ≠ M.α e → M.src x = M.src (M.α e) →
              skipN x = if M.next x = M.α e then M.next (M.α e) else M.next x := by
            intro x _ hx
            have hnee : M.next x ≠ e := fun h => hloop (by rw [← hx, ← M.src_next x, h])
            simp [skipN, hnee]
          obtain ⟨k, hk⟩ := skip_orbit_reach M.next (M.α e) hdeg2
            (fun x => if M.next x = M.α e then M.next (M.α e) else M.next x)
            (fun _ _ => rfl) d.1 d'.1 d.2.2 d'.2.2 (M.vertex_orbit d.1 d'.1 h)
          refine ⟨k, Subtype.ext ?_⟩
          have key2 : ∀ j, ((fun x : {d : D // d ≠ e ∧ d ≠ M.α e} =>
              (⟨skipN x.1, hskipN_mem x.1 x.2.1 x.2.2⟩ : {d : D // d ≠ e ∧ d ≠ M.α e}))^[j] d).1 =
              (fun x => if M.next x = M.α e then M.next (M.α e) else M.next x)^[j] d.1 := by
            intro j
            induction j with
            | zero => rfl
            | succ j ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; dsimp only; rw [ih]
              have hxne : ((fun x : {d : D // d ≠ e ∧ d ≠ M.α e} =>
                  (⟨skipN x.1, hskipN_mem x.1 x.2.1 x.2.2⟩ :
                    {d : D // d ≠ e ∧ d ≠ M.α e}))^[j] d).1 ≠ M.α e :=
                ((fun x : {d : D // d ≠ e ∧ d ≠ M.α e} =>
                  (⟨skipN x.1, hskipN_mem x.1 x.2.1 x.2.2⟩ :
                    {d : D // d ≠ e ∧ d ≠ M.α e}))^[j] d).2.2
              have hxsrc : M.src ((fun x : {d : D // d ≠ e ∧ d ≠ M.α e} =>
                  (⟨skipN x.1, hskipN_mem x.1 x.2.1 x.2.2⟩ :
                    {d : D // d ≠ e ∧ d ≠ M.α e}))^[j] d).1 = M.src (M.α e) := by
                rw [← hsrc2]
                clear ih hxne hk
                induction j with
                | zero => rfl
                | succ m ihm => rw [Function.iterate_succ_apply', hsrc_skipN, ihm]
              rw [ih] at hxne hxsrc
              exact hg _ hxne hxsrc
          rw [key2 k]; exact hk
        · obtain ⟨k, hk⟩ := M.vertex_orbit d.1 d'.1 h
          refine ⟨k, Subtype.ext ?_⟩
          have key2 : ∀ j, ((fun x : {d : D // d ≠ e ∧ d ≠ M.α e} =>
              (⟨skipN x.1, hskipN_mem x.1 x.2.1 x.2.2⟩ : {d : D // d ≠ e ∧ d ≠ M.α e}))^[j] d).1 =
              M.next^[j] d.1 := by
            intro j
            induction j with
            | zero => rfl
            | succ j ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; dsimp only; rw [ih]
              have hjsrc : M.src (M.next^[j] d.1) = M.src d.1 := M.src_iterate_next j d.1
              simp only [skipN]
              have c1 : M.next (M.next^[j] d.1) ≠ e :=
                fun h => hsrc (by rw [← hjsrc, ← M.src_next, h])
              have c2 : M.next (M.next^[j] d.1) ≠ M.α e :=
                fun h => hsrc2 (by rw [← hjsrc, ← M.src_next, h])
              simp [c1, c2]
          rw [key2 k]; exact hk
    face_orbit := fun x y h => by
      have hcases := (hmergeF_eq (M.face x.1) (M.face y.1)).mp h
      by_cases hfe : M.face x.1 = M.face e
      · have hfy : M.face y.1 = M.face e ∨ M.face y.1 = M.face (M.α e) := by
          rcases hcases with heq | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl (heq.symm.trans hfe)
          · exact Or.inr h2
          · exact absurd (hfe.symm.trans h1) hface.symm
        obtain ⟨k₁, hk₁⟩ := hreach_to_jump x e (M.phi (M.α e)) hfe (Or.inl ⟨rfl, rfl⟩) hphiα_e_mem
        rcases hfy with hy1 | hy2
        · obtain ⟨k₂, hk₂⟩ := hreach_to_jump ⟨M.phi (M.α e), hphiα_e_mem⟩ (M.α e) (M.phi e)
            (M.face_phi' (M.α e)) (Or.inr ⟨rfl, rfl⟩) hphi_e_mem
          obtain ⟨k₃, hk₃⟩ := hreach_from_start y e hy1 (Or.inl rfl) hphi_e_mem
          exact ⟨k₃ + k₂ + k₁, by
            rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hk₂, hk₃]⟩
        · obtain ⟨k₂, hk₂⟩ := hreach_from_start y (M.α e) hy2 (Or.inr rfl) hphiα_e_mem
          exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂]⟩
      · by_cases hfe2 : M.face x.1 = M.face (M.α e)
        · have hfy : M.face y.1 = M.face e ∨ M.face y.1 = M.face (M.α e) := by
            rcases hcases with heq | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inr (heq.symm.trans hfe2)
            · exact absurd (hfe2.symm.trans h1) hface
            · exact Or.inl h2
          obtain ⟨k₁, hk₁⟩ := hreach_to_jump x (M.α e) (M.phi e) hfe2 (Or.inr ⟨rfl, rfl⟩) hphi_e_mem
          rcases hfy with hy1 | hy2
          · obtain ⟨k₂, hk₂⟩ := hreach_from_start y e hy1 (Or.inl rfl) hphi_e_mem
            exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂]⟩
          · obtain ⟨k₂, hk₂⟩ := hreach_to_jump ⟨M.phi e, hphi_e_mem⟩ e (M.phi (M.α e))
              (M.face_phi' e) (Or.inl ⟨rfl, rfl⟩) hphiα_e_mem
            obtain ⟨k₃, hk₃⟩ := hreach_from_start y (M.α e) hy2 (Or.inr rfl) hphiα_e_mem
            exact ⟨k₃ + k₂ + k₁, by
              rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hk₂, hk₃]⟩
        · rcases hcases with heq | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hphi_reach_on_other x y hfe hfe2 heq
          · exact absurd h1 hfe
          · exact absurd h1 hfe2
    connected := fun P ⟨d₀, hd₀⟩ hα hnext hprev d => by
      let Q : D → Prop := fun x =>
        if hx : x ≠ e ∧ x ≠ M.α e then P ⟨x, hx⟩
        else if x = e then P ⟨M.next e, hdeg1, hnext_ne_other⟩
        else P ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩
      have hQ_mem : ∀ (x : {d : D // d ≠ e ∧ d ≠ M.α e}), Q x.1 ↔ P x := fun x => by
        simp [Q, x.2]
      have hQ_e : Q e ↔ P ⟨M.next e, hdeg1, hnext_ne_other⟩ := by simp [Q]
      have hQ_αe : Q (M.α e) ↔ P ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ := by
        simp [Q, M.α_ne e]
      have hQ_phi' : ∀ (x : {d : D // d ≠ e ∧ d ≠ M.α e}), P x → P (phi' x) := fun x hx =>
        hprev ⟨M.α x.1, fun h => x.2.2 (by have h' := congrArg M.α h; rwa [M.α_invol] at h'),
          fun h => x.2.1 (M.α_injective h)⟩ (hα x hx)
      have hQ_iter_phi' : ∀ k (x : {d : D // d ≠ e ∧ d ≠ M.α e}), P x → P (phi'^[k] x) := by
        intro k x hx
        induction k with
        | zero => exact hx
        | succ k ih => rw [Function.iterate_succ_apply']; exact hQ_phi' _ ih
      have hP_bridge : P ⟨M.next e, hdeg1, hnext_ne_other⟩ ↔
          P ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ := by
        have hstep_to_phi_e : P ⟨M.next e, hdeg1, hnext_ne_other⟩ →
            P ⟨M.phi (M.α e), hphiα_e_mem⟩ := by
          intro h
          have h1 := hprev ⟨M.next e, hdeg1, hnext_ne_other⟩ h
          have heq : (⟨skipP (M.next e), hskipP_mem _ hdeg1 hnext_ne_other⟩ :
              {d : D // d ≠ e ∧ d ≠ M.α e}) = ⟨M.phi (M.α e), hphiα_e_mem⟩ := by
            apply Subtype.ext; simp [skipP, M.prev_next, phi, M.α_invol]
          rwa [heq] at h1
        have hstep_from_phi_e : P ⟨M.phi (M.α e), hphiα_e_mem⟩ →
            P ⟨M.next e, hdeg1, hnext_ne_other⟩ := by
          intro h
          have h1 := hnext ⟨M.phi (M.α e), hphiα_e_mem⟩ h
          have heq : (⟨skipN (M.phi (M.α e)), hskipN_mem _ hphiα_e_mem.1 hphiα_e_mem.2⟩ :
              {d : D // d ≠ e ∧ d ≠ M.α e}) = ⟨M.next e, hdeg1, hnext_ne_other⟩ := by
            apply Subtype.ext; simp [skipN, phi, M.α_invol, M.next_prev]
          rwa [heq] at h1
        have hstep_to_phiα_e : P ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ →
            P ⟨M.phi e, hphi_e_mem⟩ := by
          intro h
          have h1 := hprev ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ h
          have heq : (⟨skipP (M.next (M.α e)), hskipP_mem _ hnextα_ne_other hdeg2⟩ :
              {d : D // d ≠ e ∧ d ≠ M.α e}) = ⟨M.phi e, hphi_e_mem⟩ := by
            apply Subtype.ext; simp [skipP, M.prev_next, phi, M.α_ne e]
          rwa [heq] at h1
        have hstep_from_phiα_e : P ⟨M.phi e, hphi_e_mem⟩ →
            P ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ := by
          intro h
          have h1 := hnext ⟨M.phi e, hphi_e_mem⟩ h
          have heq : (⟨skipN (M.phi e), hskipN_mem _ hphi_e_mem.1 hphi_e_mem.2⟩ :
              {d : D // d ≠ e ∧ d ≠ M.α e}) = ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ := by
            apply Subtype.ext; simp [skipN, phi, M.next_prev, M.α_ne e]
          rwa [heq] at h1
        obtain ⟨k₁, hk₁⟩ := hreach_to_jump ⟨M.phi (M.α e), hphiα_e_mem⟩ (M.α e) (M.phi e)
          (M.face_phi' (M.α e)) (Or.inr ⟨rfl, rfl⟩) hphi_e_mem
        obtain ⟨k₂, hk₂⟩ := hreach_to_jump ⟨M.phi e, hphi_e_mem⟩ e (M.phi (M.α e))
          (M.face_phi' e) (Or.inl ⟨rfl, rfl⟩) hphiα_e_mem
        exact ⟨fun h => hstep_from_phiα_e (hk₁ ▸ hQ_iter_phi' k₁ _ (hstep_to_phi_e h)),
          fun h => hstep_from_phi_e (hk₂ ▸ hQ_iter_phi' k₂ _ (hstep_to_phiα_e h))⟩
      have hall : ∀ x, Q x := by
        refine M.connected Q ⟨d₀.1, (hQ_mem d₀).mpr hd₀⟩ ?_ ?_ ?_
        · intro x hx
          by_cases h1 : x = e
          · rw [h1] at hx ⊢; exact hQ_αe.mpr (hP_bridge.mp (hQ_e.mp hx))
          · by_cases h2 : x = M.α e
            · rw [h2] at hx ⊢; rw [M.α_invol]; exact hQ_e.mpr (hP_bridge.mpr (hQ_αe.mp hx))
            · have hαx : M.α x ≠ e ∧ M.α x ≠ M.α e :=
                ⟨fun h => h2 (by rw [← h, M.α_invol]), fun h => h1 (M.α_injective h)⟩
              exact (hQ_mem ⟨M.α x, hαx⟩).mpr (hα ⟨x, h1, h2⟩ ((hQ_mem ⟨x, h1, h2⟩).mp hx))
        · intro x hx
          by_cases h1 : x = e
          · rw [h1] at hx ⊢; exact (hQ_mem ⟨M.next e, hdeg1, hnext_ne_other⟩).mpr (hQ_e.mp hx)
          · by_cases h2 : x = M.α e
            · rw [h2] at hx ⊢; exact (hQ_mem ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩).mpr (hQ_αe.mp hx)
            · have hpx : P ⟨x, h1, h2⟩ := (hQ_mem ⟨x, h1, h2⟩).mp hx
              have hn := hnext ⟨x, h1, h2⟩ hpx
              by_cases c1 : M.next x = e
              · rw [c1]; apply hQ_e.mpr
                have heq : (⟨skipN x, hskipN_mem x h1 h2⟩ : {d : D // d ≠ e ∧ d ≠ M.α e}) =
                    ⟨M.next e, hdeg1, hnext_ne_other⟩ := Subtype.ext (by simp [skipN, c1])
                rwa [heq] at hn
              · by_cases c2 : M.next x = M.α e
                · rw [c2]; apply hQ_αe.mpr
                  have heq : (⟨skipN x, hskipN_mem x h1 h2⟩ : {d : D // d ≠ e ∧ d ≠ M.α e}) =
                      ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ :=
                    Subtype.ext (by simp [skipN, c2, M.α_ne e])
                  rwa [heq] at hn
                · apply (hQ_mem ⟨M.next x, c1, c2⟩).mpr
                  have heq : (⟨skipN x, hskipN_mem x h1 h2⟩ : {d : D // d ≠ e ∧ d ≠ M.α e}) =
                      ⟨M.next x, c1, c2⟩ := Subtype.ext (by simp [skipN, c1, c2])
                  rwa [heq] at hn
        · intro x hx
          by_cases h1 : x = e
          · rw [h1] at hx ⊢
            have hpx : P ⟨M.next e, hdeg1, hnext_ne_other⟩ := hQ_e.mp hx
            have hp := hprev ⟨M.next e, hdeg1, hnext_ne_other⟩ hpx
            have heq : (⟨skipP (M.next e), hskipP_mem _ hdeg1 hnext_ne_other⟩ :
                {d : D // d ≠ e ∧ d ≠ M.α e}) = ⟨M.prev e, hprev_ne, hprev_ne_other⟩ :=
              Subtype.ext (by simp [skipP, M.prev_next])
            rw [heq] at hp
            exact (hQ_mem ⟨M.prev e, hprev_ne, hprev_ne_other⟩).mpr hp
          · by_cases h2 : x = M.α e
            · rw [h2] at hx ⊢
              have hpx : P ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ := hQ_αe.mp hx
              have hp := hprev ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ hpx
              have heq : (⟨skipP (M.next (M.α e)), hskipP_mem _ hnextα_ne_other hdeg2⟩ :
                  {d : D // d ≠ e ∧ d ≠ M.α e}) = ⟨M.prev (M.α e), hprevα_ne_other, hprevα_ne⟩ :=
                Subtype.ext (by simp [skipP, M.prev_next, M.α_ne e])
              rw [heq] at hp
              exact (hQ_mem ⟨M.prev (M.α e), hprevα_ne_other, hprevα_ne⟩).mpr hp
            · have hpx : P ⟨x, h1, h2⟩ := (hQ_mem ⟨x, h1, h2⟩).mp hx
              have hp := hprev ⟨x, h1, h2⟩ hpx
              by_cases c1 : M.prev x = e
              · rw [c1]; apply hQ_e.mpr
                have heq : (⟨skipP x, hskipP_mem x h1 h2⟩ : {d : D // d ≠ e ∧ d ≠ M.α e}) =
                    ⟨M.prev e, hprev_ne, hprev_ne_other⟩ := Subtype.ext (by simp [skipP, c1])
                rw [heq] at hp
                have hn := hnext ⟨M.prev e, hprev_ne, hprev_ne_other⟩ hp
                have heq2 : (⟨skipN (M.prev e), hskipN_mem _ hprev_ne hprev_ne_other⟩ :
                    {d : D // d ≠ e ∧ d ≠ M.α e}) = ⟨M.next e, hdeg1, hnext_ne_other⟩ :=
                  Subtype.ext (by simp [skipN, M.next_prev])
                rwa [heq2] at hn
              · by_cases c2 : M.prev x = M.α e
                · rw [c2]; apply hQ_αe.mpr
                  have heq : (⟨skipP x, hskipP_mem x h1 h2⟩ : {d : D // d ≠ e ∧ d ≠ M.α e}) =
                      ⟨M.prev (M.α e), hprevα_ne_other, hprevα_ne⟩ :=
                    Subtype.ext (by simp [skipP, c2, M.α_ne e])
                  rw [heq] at hp
                  have hn := hnext ⟨M.prev (M.α e), hprevα_ne_other, hprevα_ne⟩ hp
                  have heq2 : (⟨skipN (M.prev (M.α e)), hskipN_mem _ hprevα_ne_other hprevα_ne⟩ :
                      {d : D // d ≠ e ∧ d ≠ M.α e}) =
                      ⟨M.next (M.α e), hnextα_ne_other, hdeg2⟩ :=
                    Subtype.ext (by simp [skipN, M.next_prev, M.α_ne e])
                  rwa [heq2] at hn
                · apply (hQ_mem ⟨M.prev x, c1, c2⟩).mpr
                  have heq : (⟨skipP x, hskipP_mem x h1 h2⟩ : {d : D // d ≠ e ∧ d ≠ M.α e}) =
                      ⟨M.prev x, c1, c2⟩ := Subtype.ext (by simp [skipP, c1, c2])
                  rwa [heq] at hp
      exact (hQ_mem d).mp (hall d.1)
    euler := by
      have hF : Fintype.card {f : F // f ≠ M.face (M.α e)} + 1 = Fintype.card F := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨M.face e⟩
        omega
      have hD : Fintype.card {d : D // d ≠ e ∧ d ≠ M.α e} + 2 = Fintype.card D := by
        have hsub : (Finset.univ.filter (fun d : D => d ≠ e ∧ d ≠ M.α e)) =
            (Finset.univ.erase e).erase (M.α e) := by
          ext x; simp [and_comm]
        rw [Fintype.card_subtype, hsub,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨M.α_ne e, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
        have h2 : 2 ≤ Fintype.card D := by
          have : ({e, M.α e} : Finset D).card ≤ Fintype.card D := Finset.card_le_univ _
          rw [Finset.card_pair (M.α_ne e).symm] at this
          exact this
        omega
      have heu := M.euler
      omega }

/-- **Edge contraction in a combinatorial planar map** (dual to edge deletion). Contracting a
non-loop, non-bridge edge `e` whose incident faces have degree at least two removes `{e, α e}` and
merges the vertex `src e` into `tgt e`, preserving combinatorial planarity and Euler's formula
`(|V| - 1) - (|E| - 1) + |F| = 2`. -/
def contractEdge [DecidableEq V] [DecidableEq D] (e : D)
    (hface : M.face (M.α e) ≠ M.face e)
    (hphi1 : M.phi e ≠ e) (hphi2 : M.phi (M.α e) ≠ M.α e)
    (hloop : M.src (M.α e) ≠ M.src e) :
    PlanarMap {v : V // v ≠ M.src e} F {d : D // d ≠ e ∧ d ≠ M.α e} :=
  have hsrc : M.dual.face (M.dual.α e) = M.src e := by simp [dual, tgt, M.α_invol]
  let hloop' : M.dual.face (M.dual.α e) ≠ M.dual.face e := by
    rw [hsrc]; exact hloop.symm
  hsrc ▸ (M.dual.deleteEdge e hface hphi1 hphi2 hloop').dual

/-- Weight function induced by contracting a non-loop edge `e` (merging `src e` into `tgt e`):
the merged vertex receives `w (tgt e) + w (src e)` and all other vertices keep their weights. -/
def contractWeight [DecidableEq V] (e : D) (w : V → ℚ) : {v : V // v ≠ M.src e} → ℚ :=
  fun v => if v.1 = M.tgt e then w (M.tgt e) + w (M.src e) else w v.1

/-- Contracted vertex weights remain nonnegative. -/
theorem contractWeight_nonneg [DecidableEq V] (e : D) {w : V → ℚ} (hw : ∀ v, 0 ≤ w v) :
    ∀ v, 0 ≤ M.contractWeight e w v := by
  intro v
  simp only [contractWeight]
  split_ifs
  · linarith [hw (M.tgt e), hw (M.src e)]
  · exact hw v.1

/-- **Exact weight conservation under edge contraction:** `∑ v', w'(v') = ∑ v, w(v)`. -/
theorem contractWeight_sum [DecidableEq V] (e : D) (hloop : M.src (M.α e) ≠ M.src e)
    (w : V → ℚ) :
    ∑ v : {v : V // v ≠ M.src e}, M.contractWeight e w v = ∑ v : V, w v := by
  have hne : M.tgt e ≠ M.src e := hloop
  let t : {v : V // v ≠ M.src e} := ⟨M.tgt e, hne⟩
  have h1 : ∑ v : {v : V // v ≠ M.src e}, M.contractWeight e w v =
      (∑ v : {v : V // v ≠ M.src e}, w v.1) + w (M.src e) := by
    have hsplit : ∀ v : {v : V // v ≠ M.src e},
        M.contractWeight e w v = w v.1 + if v = t then w (M.src e) else 0 := by
      intro v
      simp only [contractWeight, t, Subtype.ext_iff]
      split_ifs with h
      · rw [h]
      · simp
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1]
  have h2 : ∑ v : {v : V // v ≠ M.src e}, w v.1 =
      ∑ v ∈ Finset.univ.erase (M.src e), w v := by
    refine Finset.sum_bij (fun (v : {v : V // v ≠ M.src e}) _ => v.1) ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro v hv; exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [h2, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ (M.src e))]

end PlanarMap

/-- Every edge of a planar triangulation can be contracted while preserving combinatorial
planarity and Euler's formula. -/
def PlanarTriangulation.contractEdge [DecidableEq V] [DecidableEq D]
    (M : PlanarTriangulation V F D) (e : D) :
    PlanarMap {v : V // v ≠ M.src e} F {d : D // d ≠ e ∧ d ≠ M.α e} :=
  M.toPlanarMap.contractEdge e (M.face_α_ne e) (M.phi_ne e) (M.phi_ne (M.α e)) (M.loopless e)


/-! ## Section 9: building concrete triangulations from oriented face tables -/

/-- Helper: in any finite type, a bijection `f` has a finite positive period at every point, so
every point reached forward from `x` can also reach `x` forward. -/
private theorem fin_bijection_reach_symm {X : Type} [Fintype X] (f : X → X)
    (hf : Function.Injective f) (x y : X) (h : ∃ k, f^[k] x = y) : ∃ m, f^[m] y = x := by
  obtain ⟨k, rfl⟩ := h
  have hnotinj : ¬ Function.Injective (fun n : Fin (Fintype.card X + 1) => f^[n.1] x) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  have hex : ∃ a b : Fin (Fintype.card X + 1), a ≠ b ∧ f^[a.1] x = f^[b.1] x := by
    by_contra hno
    push Not at hno
    exact hnotinj (fun a b hab => by by_contra hne; exact hno a b hne hab)
  obtain ⟨a, b, hab, heq⟩ := hex
  have hper : ∃ p, 0 < p ∧ f^[p] x = x := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · refine ⟨b.1 - a.1, by omega, ?_⟩
      have h1 : f^[a.1] (f^[b.1 - a.1] x) = f^[a.1] x := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq.symm
      exact (hf.iterate a.1) h1
    · refine ⟨a.1 - b.1, by omega, ?_⟩
      have h1 : f^[b.1] (f^[a.1 - b.1] x) = f^[b.1] x := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]; exact heq
      exact (hf.iterate b.1) h1
  obtain ⟨p, hp, hpx⟩ := hper
  have hmul : ∀ q, f^[q * p] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpx, ih]
  refine ⟨(k + 1) * p - k, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith), hmul]

/-- Construct a `PlanarTriangulation` from an oriented face table on `D = F × Fin 3` (where
`phi (f, i) = (f, i + 1)`, `prev d = phi (α d)`, `next d = α (phi (phi d))`), using linear-size
certificates (`vroot`/`vstep` for vertex orbits and `d₀`/`dist` for connectivity) that are
kernel-checkable by `decide`. -/
def PlanarTriangulation.ofTriples {V F : Type} [Fintype V] [Fintype F]
    (src : F × Fin 3 → V) (α : F × Fin 3 → F × Fin 3)
    (vroot : V → F × Fin 3) (vstep : F × Fin 3 → ℕ)
    (d₀ : F × Fin 3) (dist : F × Fin 3 → ℕ)
    (hα_invol : ∀ d, α (α d) = d)
    (hα_ne : ∀ d, α d ≠ d)
    (hsrc_compat : ∀ d, src (α d) = src (d.1, d.2 + 1))
    (hloopless : ∀ d, src (α d) ≠ src d)
    (hvroot : ∀ v, src (vroot v) = v)
    (hvstep : ∀ d, (fun x => α (x.1, x.2 + 1 + 1))^[vstep d] (vroot (src d)) = d)
    (hdist : ∀ d, d = d₀ ∨ dist (α d) < dist d ∨
      dist (α (d.1, d.2 + 1 + 1)) < dist d ∨ dist ((α d).1, (α d).2 + 1) < dist d)
    (heuler : Fintype.card F + 4 = 2 * Fintype.card V) :
    PlanarTriangulation V F (F × Fin 3) :=
  let phi : F × Fin 3 → F × Fin 3 := fun d => (d.1, d.2 + 1)
  have hphi3 : ∀ d, phi (phi (phi d)) = d := fun ⟨f, i⟩ => by
    simp only [phi, Prod.mk.injEq, true_and]
    fin_cases i <;> decide
  let prev : F × Fin 3 → F × Fin 3 := fun d => phi (α d)
  let next : F × Fin 3 → F × Fin 3 := fun d => α (phi (phi d))
  have hprev_next : ∀ d, prev (next d) = d := fun d => by
    simp only [prev, next, hα_invol]; exact hphi3 d
  have hnext_prev : ∀ d, next (prev d) = d := fun d => by
    simp only [prev, next]; rw [hphi3, hα_invol]
  have hsrc_prev : ∀ d, src (prev d) = src d := fun d => by
    simp only [prev, phi]; rw [← hsrc_compat, hα_invol]
  have hsrc_next : ∀ d, src (next d) = src d := fun d => by
    have := hsrc_prev (next d)
    rw [hprev_next] at this
    exact this.symm
  have hnext_inj : Function.Injective next := fun a b h => by
    have := congrArg prev h; rwa [hprev_next, hprev_next] at this
  { α := α
    next := next
    prev := prev
    src := src
    face := Prod.fst
    α_invol := hα_invol
    α_ne := hα_ne
    prev_next := hprev_next
    next_prev := hnext_prev
    src_next := hsrc_next
    face_phi := fun d => by simp only [prev, phi, hα_invol]
    src_surj := fun v => ⟨vroot v, hvroot v⟩
    face_surj := fun f => ⟨(f, 0), rfl⟩
    vertex_orbit := fun d d' h => by
      have h1 : ∃ m, next^[m] d = vroot (src d) :=
        fin_bijection_reach_symm next hnext_inj (vroot (src d)) d ⟨vstep d, hvstep d⟩
      obtain ⟨m, hm⟩ := h1
      refine ⟨vstep d' + m, ?_⟩
      rw [Function.iterate_add_apply, hm, h]
      exact hvstep d'
    face_orbit := fun ⟨f, i⟩ ⟨f', j⟩ h => by
      dsimp only at h
      subst h
      have hstep : ∀ k (x : F × Fin 3), (fun y => prev (α y))^[k] x = phi^[k] x := fun k x => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          simp only [prev, hα_invol]
      fin_cases i <;> fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, by rw [hstep]; rfl⟩
      · exact ⟨2, by rw [hstep]; rfl⟩
      · exact ⟨2, by rw [hstep]; rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, by rw [hstep]; rfl⟩
      · exact ⟨1, by rw [hstep]; rfl⟩
      · exact ⟨2, by rw [hstep]; rfl⟩
      · exact ⟨0, rfl⟩
    connected := fun P ⟨d₁, hd₁⟩ hα hnext hprev d => by
      have hto0 : ∀ n x, dist x ≤ n → P x → P d₀ := by
        intro n
        induction n with
        | zero =>
          intro x hx hpx
          rcases hdist x with rfl | h1 | h2 | h3
          · exact hpx
          · omega
          · omega
          · omega
        | succ n ih =>
          intro x hx hpx
          rcases hdist x with rfl | h1 | h2 | h3
          · exact hpx
          · exact ih (α x) (by omega) (hα x hpx)
          · exact ih (next x) (by dsimp only [next, phi]; omega) (hnext x hpx)
          · exact ih (prev x) (by dsimp only [prev, phi]; omega) (hprev x hpx)
      have hfrom0 : ∀ n x, dist x ≤ n → P d₀ → P x := by
        intro n
        induction n with
        | zero =>
          intro x hx hp0
          rcases hdist x with rfl | h1 | h2 | h3
          · exact hp0
          · omega
          · omega
          · omega
        | succ n ih =>
          intro x hx hp0
          rcases hdist x with rfl | h1 | h2 | h3
          · exact hp0
          · have := hα (α x) (ih (α x) (by omega) hp0); rwa [hα_invol] at this
          · have := hprev (next x) (ih (next x) (by dsimp only [next, phi]; omega) hp0); rwa [hprev_next] at this
          · have := hnext (prev x) (ih (prev x) (by dsimp only [prev, phi]; omega) hp0); rwa [hnext_prev] at this
      exact hfrom0 (dist d) d (le_refl _) (hto0 (dist d₁) d₁ (le_refl _) hd₁)
    euler := by
      have hcard : Fintype.card (F × Fin 3) = 3 * Fintype.card F := by
        rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
      omega
    loopless := hloopless
    phi_cube := fun d => by
      simp only [prev, hα_invol]
      exact hphi3 d }

end PNP.LT79
