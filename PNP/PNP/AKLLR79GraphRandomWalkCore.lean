/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# AKLLR (1979) Graph Random Walks, Kac's First-Return Identity, and Edge Commute Bounds

This module formalizes the finite graph, Markov chain, and exact hitting/commute-time foundations
of Romas Aleliunas, Richard M. Karp, Richard J. Lipton, László Lovász, and Charles Rackoff,
*Random walks, universal traversal sequences, and the complexity of maze problems*,
*20th Annual Symposium on Foundations of Computer Science (FOCS 1979)*, pp. 218–223, 1979
(`doi:10.1109/sfcs.1979.34`).

## Main Components

1. **Undirected Multigraphs & Rotation-Labeled Port Graphs (`Section 1`):**
   - `UndirGraph n`: finite `n`-vertex undirected multigraph represented by vertex degrees `deg`
     and an involutive half-edge (dart) pairing `rot : Dart G → Dart G`, `rot (rot e) = e`,
     automatically validating handshaking (`card_dart_eq_numDarts`, `two_mul_numEdges_eq_numDarts`).
   - `PortGraph n d`: finite `d`-regular `n`-vertex rotation-labeled graph (`rot : Fin n × Fin d →
     Fin n × Fin d`, `rot (rot x) = x`) with deterministic port-sequence traversal `walkPort` and
     visited vertex set `visitedPort`, together with the cardinality bound
     `card_portGraph_le : Fintype.card (PortGraph n d) ≤ (n * d) ^ (n * d)`.
2. **Finite Markov Chains, Maximum Principle, & Kac's Identity (`Section 2`):**
   - `MarkovChain α` over exact `ℚ`, reachability (`ChainReach`), irreducibility (`IsIrreducible`),
     the discrete maximum principle (`subharmonic_le_zero_of_leak`), existence and uniqueness of
     linear harmonic/hitting-time systems (`exists_unique_harmonic_solution`), exact hitting times
     (`chainHitTime`), and **Kac's Exact First-Return Identity** (`kac_first_return_identity`:
     `π x₀ * R⁺(x₀) = 1`) proved purely by finite summation over `ℚ`.
3. **Simple Random Walk, Doubly-Stochastic Dart Chain, & Edge Commute Bounds (`Section 3`):**
   - Simple random walk `rwChain` on `UndirGraph n` with exact reversible stationary distribution
     `stationaryDist G v = deg(v) / |Dart G|` (`stationary_reversible`, `stationaryDist_isStationary`).
   - Doubly-stochastic directed-edge (dart) Markov chain `dartChain` with exact uniform stationary
     distribution `1 / |Dart G|`, exact return time `|Dart G|` (`dartChain_first_return_eq_numDarts`),
     and AKLLR's direct adjacent-edge hitting bound (`akllr79_edge_hitting_le_numDarts_sub_one`:
     `H(v, u) ≤ |Dart G| - 1`).
   - Discrete Green's identity (`discrete_greens_identity`) yielding the sharp adjacent-edge
     commute-time upper bound (`akllr79_edge_commute_le_two_m`: `H(u, v) + H(v, u) ≤ |Dart G|`,
     i.e. `≤ 2 |E|` for loopless/fixed-point-free graphs and `≤ d n` for `PortGraph n d`), together
     with exact equality `bridge_commute_eq_two_m` (`C(u, v) = |Dart G| = 2 |E|`) on every bridge.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKLLR79GraphRandomWalkCore

open scoped BigOperators

/-! ## Section 1: Finite Undirected Multigraphs and Rotation-Labeled Port Graphs -/

section Graphs

/-- Finite `n`-vertex undirected multigraph represented by vertex degrees and an involutive
half-edge (dart) pairing `rot`. Every dart `⟨u, p⟩` is a directed edge leaving `u` through port
`p` and arriving at `(rot ⟨u, p⟩).1`. -/
structure UndirGraph (n : Nat) where
  -- Degree (number of incident half-edges / ports) of each vertex.
  deg : Fin n → Nat
  -- Involution pairing each outgoing half-edge with its opposite half-edge.
  rot : (Σ v : Fin n, Fin (deg v)) → (Σ v : Fin n, Fin (deg v))
  -- Involution law: reversing a half-edge twice yields the original half-edge.
  rot_invol : ∀ e, rot (rot e) = e

/-- The finite type of directed half-edges (darts) of `G`. -/
abbrev Dart {n : Nat} (G : UndirGraph n) : Type := Σ v : Fin n, Fin (G.deg v)

/-- Target vertex reached by traversing dart `e`. -/
def dartTarget {n : Nat} (G : UndirGraph n) (e : Dart G) : Fin n := (G.rot e).1

/-- Total number of darts `∑ v, deg v` (equal to `2 |E|` for fixed-point-free graphs). -/
def numDarts {n : Nat} (G : UndirGraph n) : Nat := ∑ v : Fin n, G.deg v

/-- The cardinality of `Dart G` equals `numDarts G`. -/
theorem card_dart_eq_numDarts {n : Nat} (G : UndirGraph n) :
    Fintype.card (Dart G) = numDarts G := by
  simp [Dart, numDarts, Fintype.card_sigma, Fintype.card_fin]

/-- Equivalence on `Dart G` induced by the involution `G.rot`. -/
def rotEquiv {n : Nat} (G : UndirGraph n) : Dart G ≃ Dart G where
  toFun := G.rot
  invFun := G.rot
  left_inv := G.rot_invol
  right_inv := G.rot_invol

/-- A graph is fixed-point-free (no half-loops) if every dart pairs with a distinct dart. -/
def IsFixedPointFree {n : Nat} (G : UndirGraph n) : Prop :=
  ∀ e : Dart G, G.rot e ≠ e

/-- Number of undirected edges `|E| = |Dart G| / 2`. -/
def numEdges {n : Nat} (G : UndirGraph n) : Nat := numDarts G / 2

/-- Handshaking parity: every fixed-point-free involution on a finite type has even cardinality. -/
theorem even_card_of_fpf_invol {α : Type} [Fintype α] [DecidableEq α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) (hfpf : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  have haux : ∀ (S : Finset α), (∀ x ∈ S, f x ∈ S) → Even S.card := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hclosed
      by_cases hE : S = ∅
      · simp [hE]
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have hfx : f x ∈ S := hclosed x hx
        have hne : f x ≠ x := hfpf x
        let S' : Finset α := (S.erase x).erase (f x)
        have hsub : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro y hy
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
          · intro heq
            have : x ∈ S' := heq ▸ hx
            exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
        have hclosed' : ∀ y ∈ S', f y ∈ S' := by
          intro y hy
          have h1 := Finset.mem_erase.mp hy
          have h2 := Finset.mem_erase.mp h1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed y h2.2⟩⟩
          · intro hfy
            apply h2.1
            have := congrArg f hfy
            simpa [hinv] using this
          · intro hfy
            apply h1.1
            have := congrArg f hfy
            simpa [hinv] using this
        have heven' : Even S'.card := ih S' hsub hclosed'
        have hfx_in : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
        have hcard : S.card = S'.card + 2 := by
          have hc1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
          have hc2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_in
          omega
        rcases heven' with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
  simpa [Finset.card_univ] using haux Finset.univ (fun _ _ => Finset.mem_univ _)

/-- Handshaking lemma: for a fixed-point-free undirected graph, `2 * numEdges G = numDarts G`. -/
theorem two_mul_numEdges_eq_numDarts {n : Nat} (G : UndirGraph n) (hfpf : IsFixedPointFree G) :
    2 * numEdges G = numDarts G := by
  have hev : Even (numDarts G) := by
    rw [← card_dart_eq_numDarts]
    exact even_card_of_fpf_invol G.rot G.rot_invol hfpf
  rcases hev with ⟨k, hk⟩
  unfold numEdges
  omega

/-- A graph is simple if it has no self-loops and no parallel edges between the same ordered pair
of vertices. -/
def IsSimple {n : Nat} (G : UndirGraph n) : Prop :=
  (∀ e : Dart G, (G.rot e).1 ≠ e.1) ∧
  (∀ e₁ e₂ : Dart G, e₁.1 = e₂.1 → (G.rot e₁).1 = (G.rot e₂).1 → e₁ = e₂)

/-- Every simple graph is fixed-point-free. -/
theorem isFixedPointFree_of_isSimple {n : Nat} (G : UndirGraph n) (hs : IsSimple G) :
    IsFixedPointFree G := by
  intro e heq
  exact hs.1 e (congrArg Sigma.fst heq)

/-- In a simple `n`-vertex graph, every vertex has degree at most `n - 1`. -/
theorem deg_le_sub_one_of_isSimple {n : Nat} (G : UndirGraph n) (hs : IsSimple G) (v : Fin n) :
    G.deg v ≤ n - 1 := by
  let f : Fin (G.deg v) → {w : Fin n // w ≠ v} := fun p =>
    ⟨(G.rot ⟨v, p⟩).1, hs.1 ⟨v, p⟩⟩
  have hinj : Function.Injective f := by
    intro p₁ p₂ h
    have ht : (G.rot ⟨v, p₁⟩).1 = (G.rot ⟨v, p₂⟩).1 := congrArg Subtype.val h
    have heq := hs.2 ⟨v, p₁⟩ ⟨v, p₂⟩ rfl ht
    exact eq_of_heq (Sigma.mk.inj heq).2
  have hle := Fintype.card_le_of_injective f hinj
  have hcard : Fintype.card {w : Fin n // w ≠ v} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simpa [Fintype.card_fin, hcard] using hle

/-- In a simple `n`-vertex graph, `numDarts G ≤ n * (n - 1)`. -/
theorem numDarts_le_of_isSimple {n : Nat} (G : UndirGraph n) (hs : IsSimple G) :
    numDarts G ≤ n * (n - 1) := by
  calc
    numDarts G = ∑ v : Fin n, G.deg v := rfl
    _ ≤ ∑ _v : Fin n, (n - 1) := Finset.sum_le_sum (fun v _ => deg_le_sub_one_of_isSimple G hs v)
    _ = n * (n - 1) := by simp

/-- Vertex adjacency in `G`: there exists a dart leaving `u` whose partner lies at `v`. -/
def Adj {n : Nat} (G : UndirGraph n) (u v : Fin n) : Prop :=
  ∃ p : Fin (G.deg u), (G.rot ⟨u, p⟩).1 = v

private theorem sigma_cast_eq {n : Nat} {G : UndirGraph n} {v : Fin n} (d : Dart G)
    (hd : d.1 = v) : (⟨v, hd ▸ d.2⟩ : Dart G) = d := by
  cases d with
  | mk w q =>
    dsimp only at hd
    subst hd
    rfl

private theorem sigma_snd_cast_eq {n : Nat} {G : UndirGraph n} {v : Fin n} {q : Fin (G.deg v)}
    (d : Dart G) (hd : d = ⟨v, q⟩) (ht : d.1 = v) : ht ▸ d.2 = q := by
  subst hd
  rfl

/-- Adjacency is symmetric by the dart involution. -/
theorem adj_symm {n : Nat} (G : UndirGraph n) {u v : Fin n} (h : Adj G u v) : Adj G v u := by
  rcases h with ⟨p, hp⟩
  refine ⟨hp ▸ (G.rot ⟨u, p⟩).2, ?_⟩
  rw [sigma_cast_eq (G.rot ⟨u, p⟩) hp, G.rot_invol]

/-- `ReachableIn G u v k` means there is a walk of exact length `k` from `u` to `v` in `G`. -/
inductive ReachableIn {n : Nat} (G : UndirGraph n) : Fin n → Fin n → Nat → Prop
  | refl (u : Fin n) : ReachableIn G u u 0
  | step {u v w : Fin n} {k : Nat} : Adj G u v → ReachableIn G v w k → ReachableIn G u w (k + 1)

/-- Concatenation of finite walks in `UndirGraph`. -/
theorem reachableIn_trans {n : Nat} (G : UndirGraph n) {u v w : Fin n} {k₁ k₂ : Nat}
    (h₁ : ReachableIn G u v k₁) (h₂ : ReachableIn G v w k₂) :
    ReachableIn G u w (k₁ + k₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hadj _ ih =>
    simpa [Nat.succ_add] using ReachableIn.step hadj (ih h₂)

/-- Reversal of a finite walk in `UndirGraph`. -/
theorem reachableIn_symm {n : Nat} (G : UndirGraph n) {u v : Fin n} {k : Nat}
    (h : ReachableIn G u v k) : ReachableIn G v u k := by
  induction h with
  | refl _ => exact ReachableIn.refl _
  | @step u₁ v₁ w₁ k₁ hadj _ ih =>
    simpa [Nat.add_comm] using
      reachableIn_trans G ih (ReachableIn.step (adj_symm G hadj) (ReachableIn.refl u₁))

/-- Vertex reachability in `UndirGraph`. -/
def Reachable {n : Nat} (G : UndirGraph n) (u v : Fin n) : Prop :=
  ∃ k : Nat, ReachableIn G u v k

/-- Reflexivity of `Reachable`. -/
theorem reachable_refl {n : Nat} (G : UndirGraph n) (u : Fin n) : Reachable G u u :=
  ⟨0, ReachableIn.refl u⟩

/-- Symmetry of `Reachable`. -/
theorem reachable_symm {n : Nat} (G : UndirGraph n) {u v : Fin n} (h : Reachable G u v) :
    Reachable G v u :=
  let ⟨k, hk⟩ := h; ⟨k, reachableIn_symm G hk⟩

/-- Transitivity of `Reachable`. -/
theorem reachable_trans {n : Nat} (G : UndirGraph n) {u v w : Fin n}
    (h₁ : Reachable G u v) (h₂ : Reachable G v w) : Reachable G u w :=
  let ⟨k₁, hk₁⟩ := h₁; let ⟨k₂, hk₂⟩ := h₂; ⟨k₁ + k₂, reachableIn_trans G hk₁ hk₂⟩

/-- Connectedness of `UndirGraph`: every vertex can reach every other vertex. -/
def IsConnected {n : Nat} (G : UndirGraph n) : Prop :=
  ∀ u v : Fin n, Reachable G u v

/-- Every vertex of a connected graph on `n ≥ 2` vertices has positive degree. -/
theorem deg_pos_of_connected {n : Nat} (G : UndirGraph n) (hn : 2 ≤ n)
    (hconn : IsConnected G) (v : Fin n) : 0 < G.deg v := by
  have hother : ∃ w : Fin n, w ≠ v := by
    by_cases hv : v.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have hval : (1 : Nat) = v.1 := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have hval : (0 : Nat) = v.1 := congrArg Fin.val h
      omega
  obtain ⟨w, hw⟩ := hother
  obtain ⟨k, hk⟩ := hconn v w
  cases hk with
  | refl => exact absurd rfl hw
  | step hadj _ =>
    rcases hadj with ⟨p, _⟩
    exact Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ p))

/-- Finite `d`-regular `n`-vertex rotation-labeled port graph: each vertex `v : Fin n` has `d`
ports `Fin d` paired by an involution `rot : Fin n × Fin d → Fin n × Fin d`. -/
@[ext]
structure PortGraph (n d : Nat) where
  -- Involution pairing each `(vertex, port)` pair with its opposite endpoint.
  rot : Fin n × Fin d → Fin n × Fin d
  -- Involution law: applying `rot` twice is the identity.
  rot_invol : ∀ x, rot (rot x) = x

/-- Decidable equality on `PortGraph n d` via equality of finite `rot` maps. -/
instance instDecidableEqPortGraph (n d : Nat) : DecidableEq (PortGraph n d) := fun G₁ G₂ =>
  if h : G₁.rot = G₂.rot then isTrue (PortGraph.ext h)
  else isFalse (fun heq => h (congrArg PortGraph.rot heq))

/-- `Fintype` instance on `PortGraph n d` via equivalence with the subtype of involutions on
`Fin n × Fin d`. -/
instance instFintypePortGraph (n d : Nat) : Fintype (PortGraph n d) :=
  Fintype.ofEquiv
    { f : Fin n × Fin d → Fin n × Fin d // ∀ x, f (f x) = x }
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun G => ⟨G.rot, G.rot_invol⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Upper bound on the number of labeled `d`-regular `n`-vertex port graphs:
`Fintype.card (PortGraph n d) ≤ (n * d) ^ (n * d)`. -/
theorem card_portGraph_le (n d : Nat) :
    Fintype.card (PortGraph n d) ≤ (n * d) ^ (n * d) := by
  have hinj : Function.Injective (PortGraph.rot (n := n) (d := d)) :=
    fun _ _ h => PortGraph.ext h
  have hle := Fintype.card_le_of_injective PortGraph.rot hinj
  simpa [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using hle

/-- Underlying `d`-regular `UndirGraph n` of a `PortGraph n d`. -/
def PortGraph.toUndirGraph {n d : Nat} (G : PortGraph n d) : UndirGraph n where
  deg := fun _ => d
  rot := fun e => ⟨(G.rot (e.1, e.2)).1, (G.rot (e.1, e.2)).2⟩
  rot_invol := fun ⟨v, p⟩ => by
    have h := G.rot_invol (v, p)
    exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))

/-- Total darts of `G.toUndirGraph` equal `n * d`. -/
theorem PortGraph.numDarts_toUndirGraph {n d : Nat} (G : PortGraph n d) :
    numDarts G.toUndirGraph = n * d := by
  simp [numDarts, PortGraph.toUndirGraph]

/-- Single deterministic step along port `p` from vertex `v` in a `PortGraph n d`. -/
def PortGraph.stepPort {n d : Nat} (G : PortGraph n d) (v : Fin n) (p : Fin d) : Fin n :=
  (G.rot (v, p)).1

/-- Deterministic traversal of a `PortGraph n d` along a port sequence `w : List (Fin d)`. -/
def PortGraph.walkPort {n d : Nat} (G : PortGraph n d) : Fin n → List (Fin d) → Fin n
  | v, [] => v
  | v, p :: ps => G.walkPort (G.stepPort v p) ps

/-- Set of all vertices visited (including the start vertex `v`) while following port sequence
`w : List (Fin d)` in `G`. -/
def PortGraph.visitedPort {n d : Nat} (G : PortGraph n d) :
    Fin n → List (Fin d) → Finset (Fin n)
  | v, [] => {v}
  | v, p :: ps => insert v (G.visitedPort (G.stepPort v p) ps)

/-- Endpoint composition law for `walkPort` over list append. -/
theorem PortGraph.walkPort_append {n d : Nat} (G : PortGraph n d) (v : Fin n)
    (w₁ w₂ : List (Fin d)) :
    G.walkPort v (w₁ ++ w₂) = G.walkPort (G.walkPort v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil => rfl
  | cons p ps ih => simpa [PortGraph.walkPort] using ih (G.stepPort v p)

/-- Visited-set union law for `visitedPort` over list append. -/
theorem PortGraph.visitedPort_append {n d : Nat} (G : PortGraph n d) (v : Fin n)
    (w₁ w₂ : List (Fin d)) :
    G.visitedPort v (w₁ ++ w₂) =
      G.visitedPort v w₁ ∪ G.visitedPort (G.walkPort v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil =>
    cases w₂ with
    | nil => simp [PortGraph.visitedPort, PortGraph.walkPort]
    | cons p ps =>
      ext x
      simp [PortGraph.visitedPort, PortGraph.walkPort]
  | cons p ps ih =>
    simp only [List.cons_append, PortGraph.visitedPort, PortGraph.walkPort,
      ih (G.stepPort v p), Finset.insert_union]

/-- The start vertex always belongs to `visitedPort`. -/
theorem PortGraph.self_mem_visitedPort {n d : Nat} (G : PortGraph n d) (v : Fin n)
    (w : List (Fin d)) : v ∈ G.visitedPort v w := by
  cases w <;> simp [PortGraph.visitedPort]

/-- The final endpoint `walkPort G v w` belongs to `visitedPort G v w`. -/
theorem PortGraph.walkPort_mem_visitedPort {n d : Nat} (G : PortGraph n d) (v : Fin n)
    (w : List (Fin d)) : G.walkPort v w ∈ G.visitedPort v w := by
  induction w generalizing v with
  | nil => simp [PortGraph.walkPort, PortGraph.visitedPort]
  | cons p ps ih =>
    simp only [PortGraph.walkPort, PortGraph.visitedPort]
    exact Finset.mem_insert_of_mem (ih (G.stepPort v p))

/-- Every vertex visited by `visitedPort G v w` is reachable from `v` in `G.toUndirGraph`. -/
theorem PortGraph.reachable_of_mem_visitedPort {n d : Nat} (G : PortGraph n d) (v : Fin n)
    (w : List (Fin d)) {u : Fin n} (hu : u ∈ G.visitedPort v w) :
    Reachable G.toUndirGraph v u := by
  induction w generalizing v with
  | nil =>
    simp only [PortGraph.visitedPort, Finset.mem_singleton] at hu
    subst hu
    exact reachable_refl _ _
  | cons p ps ih =>
    simp only [PortGraph.visitedPort, Finset.mem_insert] at hu
    rcases hu with rfl | hu'
    · exact reachable_refl _ _
    · have hadj : Adj G.toUndirGraph v (G.stepPort v p) := ⟨p, rfl⟩
      have hreach := ih (G.stepPort v p) hu'
      exact reachable_trans G.toUndirGraph ⟨1, ReachableIn.step hadj (ReachableIn.refl _)⟩ hreach

/-- Connectedness predicate for a `PortGraph n d`, defined via `G.toUndirGraph`. -/
def PortGraph.IsConnected {n d : Nat} (G : PortGraph n d) : Prop :=
  PNP.AKLLR79GraphRandomWalkCore.IsConnected G.toUndirGraph

/-- A port sequence `U : List (Fin d)` is a Universal Traversal Sequence (`UTS`) for `(n, d)` if it
visits every vertex of every connected `PortGraph n d` starting from every start vertex. -/
def IsUniversalTraversalSeq (n d : Nat) (U : List (Fin d)) : Prop :=
  ∀ (G : PortGraph n d), G.IsConnected → ∀ s : Fin n, G.visitedPort s U = Finset.univ

end Graphs

/-! ## Section 2: Finite Markov Chains, Maximum Principle, and Kac's First-Return Identity -/

section MarkovChains

/-- Finite-state discrete-time Markov chain with exact rational transition matrix `P`. -/
structure MarkovChain (α : Type) [Fintype α] where
  -- One-step transition probability `P x y`.
  P : α → α → ℚ
  -- Nonnegativity of transition probabilities.
  nonneg : ∀ x y, 0 ≤ P x y
  -- Row-stochasticity: outgoing probabilities from every state sum to `1`.
  row_sum : ∀ x, ∑ y : α, P x y = 1

/-- Directed `k`-step positive-probability path in a Markov chain. -/
inductive ChainReachIn {α : Type} [Fintype α] (M : MarkovChain α) : α → α → Nat → Prop
  | refl (x : α) : ChainReachIn M x x 0
  | step {x y z : α} {k : Nat} :
      0 < M.P x y → ChainReachIn M y z k → ChainReachIn M x z (k + 1)

/-- Directed positive-probability reachability in a Markov chain. -/
def ChainReach {α : Type} [Fintype α] (M : MarkovChain α) (x y : α) : Prop :=
  ∃ k : Nat, ChainReachIn M x y k

/-- Transitivity of `ChainReachIn`. -/
theorem chainReachIn_trans {α : Type} [Fintype α] (M : MarkovChain α) {x y z : α} {k₁ k₂ : Nat}
    (h₁ : ChainReachIn M x y k₁) (h₂ : ChainReachIn M y z k₂) :
    ChainReachIn M x z (k₁ + k₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hp _ ih => simpa [Nat.succ_add] using ChainReachIn.step hp (ih h₂)

/-- Transitivity of `ChainReach`. -/
theorem chainReach_trans {α : Type} [Fintype α] (M : MarkovChain α) {x y z : α}
    (h₁ : ChainReach M x y) (h₂ : ChainReach M y z) : ChainReach M x z :=
  let ⟨k₁, hk₁⟩ := h₁; let ⟨k₂, hk₂⟩ := h₂; ⟨k₁ + k₂, chainReachIn_trans M hk₁ hk₂⟩

/-- Irreducibility of a finite Markov chain: every state reaches every other state. -/
def IsIrreducible {α : Type} [Fintype α] (M : MarkovChain α) : Prop :=
  ∀ x y : α, ChainReach M x y

/-- **Discrete Maximum Principle with Boundary Leakage (`subharmonic_le_zero_of_leak`):**
If `f : α → ℚ` is nonpositive outside `S`, subharmonic on `S` (`f x ≤ ∑ y, P x y * f y`), and
every state in `S` can reach a state outside `S` via positive-probability steps, then `f ≤ 0`
everywhere. -/
theorem subharmonic_le_zero_of_leak {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) (S : Finset α)
    (hleak : ∀ x ∈ S, ∃ y, y ∉ S ∧ ChainReach M x y)
    (f : α → ℚ)
    (hbdy : ∀ x, x ∉ S → f x ≤ 0)
    (hsub : ∀ x ∈ S, f x ≤ ∑ y : α, M.P x y * f y) :
    ∀ x : α, f x ≤ 0 := by
  intro x₀
  by_cases hS : S.Nonempty
  · obtain ⟨xm, hxmS, hxm_max⟩ := S.exists_max_image f hS
    by_cases hpos : f xm ≤ 0
    · by_cases hx₀ : x₀ ∈ S
      · exact le_trans (hxm_max x₀ hx₀) hpos
      · exact hbdy x₀ hx₀
    · exfalso
      have hMpos : 0 < f xm := lt_of_not_ge hpos
      have hall_le : ∀ z : α, f z ≤ f xm := by
        intro z
        by_cases hz : z ∈ S
        · exact hxm_max z hz
        · exact le_trans (hbdy z hz) (le_of_lt hMpos)
      -- Along any positive-probability path from a maximizer, every visited vertex stays a maximizer.
      have hprop : ∀ {a b : α} {k : Nat}, ChainReachIn M a b k → f a = f xm → f b = f xm := by
        intro a b k hpath
        induction hpath with
        | refl _ => intro ha; exact ha
        | @step a₁ b₁ c₁ k₁ hp _ ih =>
          intro ha₁
          apply ih
          have ha₁S : a₁ ∈ S := by
            by_contra hnot
            linarith [hbdy a₁ hnot]
          have hle_sum : f xm ≤ ∑ y : α, M.P a₁ y * f y := ha₁ ▸ hsub a₁ ha₁S
          by_contra hfb_ne
          have hfb_lt : f b₁ < f xm := lt_of_le_of_ne (hall_le b₁) hfb_ne
          have hstrict : ∑ y : α, M.P a₁ y * f y < ∑ y : α, M.P a₁ y * f xm := by
            refine Finset.sum_lt_sum (fun y _ => ?_) ⟨b₁, Finset.mem_univ b₁, ?_⟩
            · exact mul_le_mul_of_nonneg_left (hall_le y) (M.nonneg a₁ y)
            · exact mul_lt_mul_of_pos_left hfb_lt hp
          have hsum_eq : ∑ y : α, M.P a₁ y * f xm = f xm := by
            rw [← Finset.sum_mul, M.row_sum a₁, one_mul]
          linarith
      obtain ⟨y, hyNotS, k, hpath⟩ := hleak xm hxmS
      have hfy : f y = f xm := hprop hpath rfl
      linarith [hbdy y hyNotS]
  · have hx₀ : x₀ ∉ S := fun h => hS ⟨x₀, h⟩
    exact hbdy x₀ hx₀

/-- **Unique Existence of Harmonic / Hitting-Time Linear Systems (`exists_unique_harmonic_solution`):**
For any subset `S` from which every state can reach outside `S`, and any interior forcing `b` and
boundary values `g`, there exists a unique `h : α → ℚ` satisfying `h x = g x` outside `S` and
`h x = b x + ∑ y, M.P x y * h y` on `S`. -/
theorem exists_unique_harmonic_solution {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) (S : Finset α)
    (hleak : ∀ x ∈ S, ∃ y, y ∉ S ∧ ChainReach M x y)
    (b g : α → ℚ) :
    ∃! h : α → ℚ, (∀ x, x ∉ S → h x = g x) ∧
      (∀ x ∈ S, h x = b x + ∑ y : α, M.P x y * h y) := by
  let T : (α → ℚ) →ₗ[ℚ] (α → ℚ) :=
    { toFun := fun h x => if x ∈ S then h x - ∑ y : α, M.P x y * h y else h x
      map_add' := fun h₁ h₂ => by
        funext x
        simp only [Pi.add_apply]
        split_ifs
        · simp only [mul_add, Finset.sum_add_distrib]
          ring
        · rfl
      map_smul' := fun c h => by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · have : ∑ y : α, M.P x y * (c * h y) = c * ∑ y : α, M.P x y * h y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [this]
          ring
        · rfl }
  have hinj : Function.Injective T := by
    intro h₁ h₂ heq
    have hdiff : ∀ x : α, T (h₁ - h₂) x = 0 := by
      intro x
      have : T (h₁ - h₂) = 0 := by rw [map_sub, heq, sub_self]
      simpa using congrFun this x
    have hle : ∀ x : α, (h₁ - h₂) x ≤ 0 := by
      refine subharmonic_le_zero_of_leak M S hleak (h₁ - h₂) (fun x hx => ?_) (fun x hx => ?_)
      · have := hdiff x; simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte] at this
        linarith
      · have := hdiff x; simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte] at this
        linarith
    have hge : ∀ x : α, (h₂ - h₁) x ≤ 0 := by
      refine subharmonic_le_zero_of_leak M S hleak (h₂ - h₁) (fun x hx => ?_) (fun x hx => ?_)
      · have := hdiff x; simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte] at this
        simp only [Pi.sub_apply] at this ⊢; linarith
      · have := hdiff x; simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte] at this
        have hneg : ∑ y : α, M.P x y * (h₂ - h₁) y = -(∑ y : α, M.P x y * (h₁ - h₂) y) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => by simp only [Pi.sub_apply]; ring
        rw [hneg]
        simp only [Pi.sub_apply] at this ⊢
        linarith
    funext x
    have h1 := hle x
    have h2 := hge x
    simp only [Pi.sub_apply] at h1 h2
    linarith
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  let rhs : α → ℚ := fun x => if x ∈ S then b x else g x
  obtain ⟨h, hh⟩ := hsurj rhs
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have := congrFun hh x
    simpa [T, rhs, hx] using this
  · intro x hx
    have := congrFun hh x
    simp only [T, rhs, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte] at this
    linarith
  · intro h' ⟨hg', hb'⟩
    apply hinj
    rw [hh]
    funext x
    by_cases hx : x ∈ S
    · simp only [T, rhs, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte]
      linarith [hb' x hx]
    · simp only [T, rhs, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte]
      exact hg' x hx

/-- Exact expected hitting time `chainHitTime M hreach x t` to reach target state `t` from `x`
in a finite Markov chain where every state can reach `t`. -/
noncomputable def chainHitTime {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) {t : α} (hreach : ∀ x : α, ChainReach M x t) : α → ℚ :=
  Classical.choose <|
    exists_unique_harmonic_solution M (Finset.univ.erase t)
      (fun x _ => ⟨t, Finset.notMem_erase t Finset.univ, hreach x⟩)
      (fun _ => 1) (fun _ => 0)

/-- Boundary condition: hitting time from `t` to `t` is `0`. -/
theorem chainHitTime_self {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) {t : α} (hreach : ∀ x : α, ChainReach M x t) :
    chainHitTime M hreach t = 0 := by
  have hspec := (Classical.choose_spec <|
    exists_unique_harmonic_solution M (Finset.univ.erase t)
      (fun x _ => ⟨t, Finset.notMem_erase t Finset.univ, hreach x⟩)
      (fun _ => 1) (fun _ => 0)).1
  exact hspec.1 t (Finset.notMem_erase t Finset.univ)

/-- One-step Markov recurrence for hitting time from any `x ≠ t`. -/
theorem chainHitTime_step {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) {t : α} (hreach : ∀ x : α, ChainReach M x t) {x : α} (hx : x ≠ t) :
    chainHitTime M hreach x = 1 + ∑ y : α, M.P x y * chainHitTime M hreach y := by
  have hspec := (Classical.choose_spec <|
    exists_unique_harmonic_solution M (Finset.univ.erase t)
      (fun u _ => ⟨t, Finset.notMem_erase t Finset.univ, hreach u⟩)
      (fun _ => 1) (fun _ => 0)).1
  exact hspec.2 x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)

/-- Uniqueness of the hitting-time vector solving the one-step recurrence with `h t = 0`. -/
theorem chainHitTime_unique {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) {t : α} (hreach : ∀ x : α, ChainReach M x t)
    (h : α → ℚ) (h0 : h t = 0) (hstep : ∀ x, x ≠ t → h x = 1 + ∑ y : α, M.P x y * h y) :
    h = chainHitTime M hreach := by
  have huniq := (Classical.choose_spec <|
    exists_unique_harmonic_solution M (Finset.univ.erase t)
      (fun u _ => ⟨t, Finset.notMem_erase t Finset.univ, hreach u⟩)
      (fun _ => 1) (fun _ => 0)).2
  refine huniq h ⟨?_, ?_⟩
  · intro x hx
    have hxt : x = t := by
      by_contra hne
      exact hx (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
    simpa [hxt] using h0
  · intro x hx
    exact hstep x (Finset.mem_erase.mp hx).1

/-- Nonnegativity of `chainHitTime`. -/
theorem chainHitTime_nonneg {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) {t : α} (hreach : ∀ x : α, ChainReach M x t) (x : α) :
    0 ≤ chainHitTime M hreach x := by
  have hneg : ∀ u : α, -chainHitTime M hreach u ≤ 0 := by
    refine subharmonic_le_zero_of_leak M (Finset.univ.erase t)
      (fun u _ => ⟨t, Finset.notMem_erase t Finset.univ, hreach u⟩)
      (fun u => -chainHitTime M hreach u) ?_ ?_
    · intro u hu
      have hut : u = t := by
        by_contra hne
        exact hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩)
      simp [hut, chainHitTime_self]
    · intro u hu
      have hne : u ≠ t := (Finset.mem_erase.mp hu).1
      have hst := chainHitTime_step M hreach hne
      have hsum : ∑ y : α, M.P u y * (-chainHitTime M hreach y) =
          -(∑ y : α, M.P u y * chainHitTime M hreach y) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsum]
      linarith
  linarith [hneg x]

/-- For `x ≠ t`, the expected hitting time is at least `1`. -/
theorem chainHitTime_ge_one {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) {t : α} (hreach : ∀ x : α, ChainReach M x t) {x : α} (hx : x ≠ t) :
    1 ≤ chainHitTime M hreach x := by
  rw [chainHitTime_step M hreach hx]
  have hsum : 0 ≤ ∑ y : α, M.P x y * chainHitTime M hreach y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (M.nonneg x y) (chainHitTime_nonneg M hreach y)
  linarith

/-- Stationary probability distribution of a finite Markov chain. -/
def IsStationary {α : Type} [Fintype α] (M : MarkovChain α) (π : α → ℚ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ (∑ x : α, π x = 1) ∧ (∀ y, ∑ x : α, π x * M.P x y = π y)

/-- Expected first-return time `R⁺(x₀) = 1 + ∑ y, P x₀ y * H(y, x₀)` to state `x₀`. -/
noncomputable def chainFirstReturn {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) (hirr : IsIrreducible M) (x₀ : α) : ℚ :=
  1 + ∑ y : α, M.P x₀ y * chainHitTime M (fun u => hirr u x₀) y

/-- **Kac's Exact First-Return Identity (`kac_first_return_identity`):**
For every finite irreducible Markov chain `M` with stationary distribution `π` and every state
`x₀`, `π x₀ * R⁺(x₀) = 1`. -/
theorem kac_first_return_identity {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) (hirr : IsIrreducible M)
    (π : α → ℚ) (hπ : IsStationary M π) (x₀ : α) :
    π x₀ * chainFirstReturn M hirr x₀ = 1 := by
  let h : α → ℚ := chainHitTime M (fun u => hirr u x₀)
  have h_self : h x₀ = 0 := chainHitTime_self M (fun u => hirr u x₀)
  have h_step : ∀ x, x ≠ x₀ → h x = 1 + ∑ y : α, M.P x y * h y :=
    fun x hx => chainHitTime_step M (fun u => hirr u x₀) hx
  -- Way 1: separate `x = x₀` from `x ≠ x₀`.
  have hway1 :
      ∑ x : α, π x * (1 + ∑ y : α, M.P x y * h y) =
        π x₀ * chainFirstReturn M hirr x₀ + ∑ x : α, π x * h x := by
    have hsplit_lhs := (Finset.add_sum_erase Finset.univ
      (fun x => π x * (1 + ∑ y : α, M.P x y * h y)) (Finset.mem_univ x₀)).symm
    have hsplit_rhs := (Finset.add_sum_erase Finset.univ
      (fun x => π x * h x) (Finset.mem_univ x₀)).symm
    rw [hsplit_lhs, hsplit_rhs, h_self, mul_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← h_step x (Finset.mem_erase.mp hx).1]
  -- Way 2: expand and swap sums using `∑ x, π x = 1` and `∑ x, π x * P x y = π y`.
  have hway2 :
      ∑ x : α, π x * (1 + ∑ y : α, M.P x y * h y) = 1 + ∑ y : α, π y * h y := by
    calc
      ∑ x : α, π x * (1 + ∑ y : α, M.P x y * h y)
          = ∑ x : α, (π x + ∑ y : α, π x * (M.P x y * h y)) := by
            refine Finset.sum_congr rfl fun x _ => by rw [mul_add, mul_one, Finset.mul_sum]
      _ = (∑ x : α, π x) + ∑ x : α, ∑ y : α, π x * (M.P x y * h y) := Finset.sum_add_distrib
      _ = 1 + ∑ y : α, ∑ x : α, (π x * M.P x y) * h y := by
            rw [hπ.2.1, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      _ = 1 + ∑ y : α, (∑ x : α, π x * M.P x y) * h y := by
            congr 1
            refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
      _ = 1 + ∑ y : α, π y * h y := by
            congr 1
            refine Finset.sum_congr rfl fun y _ => by rw [hπ.2.2 y]
  linarith

/-- Every state in an irreducible Markov chain has strictly positive stationary probability. -/
theorem stationary_pos_of_irreducible {α : Type} [Fintype α] [DecidableEq α]
    (M : MarkovChain α) (hirr : IsIrreducible M)
    (π : α → ℚ) (hπ : IsStationary M π) (x : α) : 0 < π x := by
  have hkac := kac_first_return_identity M hirr π hπ x
  have hne : π x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hkac
    norm_num at hkac
  exact lt_of_le_of_ne (hπ.1 x) (Ne.symm hne)

end MarkovChains

/-! ## Section 3: Simple Random Walk, Dart Chain, and Exact Edge Commute Bounds -/

section SimpleRandomWalk

/-- Number of darts leaving `u` whose partner lies at `v`. -/
def edgeMult {n : Nat} (G : UndirGraph n) (u v : Fin n) : Nat :=
  (Finset.univ.filter (fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1 = v)).card

/-- Symmetry of directed edge multiplicity via the dart involution `G.rot`. -/
theorem edgeMult_symm {n : Nat} (G : UndirGraph n) (u v : Fin n) :
    edgeMult G u v = edgeMult G v u := by
  unfold edgeMult
  refine Finset.card_bij
    (fun p hp => by
      have htarget : (G.rot ⟨u, p⟩).1 = v := (Finset.mem_filter.mp hp).2
      exact htarget ▸ (G.rot ⟨u, p⟩).2)
    ?_ ?_ ?_
  · intro p hp
    have htarget : (G.rot ⟨u, p⟩).1 = v := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [sigma_cast_eq (G.rot ⟨u, p⟩) htarget, G.rot_invol]
  · intro p₁ hp₁ p₂ hp₂ heq
    have ht₁ : (G.rot ⟨u, p₁⟩).1 = v := (Finset.mem_filter.mp hp₁).2
    have ht₂ : (G.rot ⟨u, p₂⟩).1 = v := (Finset.mem_filter.mp hp₂).2
    have hsig₁ := sigma_cast_eq (G.rot ⟨u, p₁⟩) ht₁
    have hsig₂ := sigma_cast_eq (G.rot ⟨u, p₂⟩) ht₂
    have hrot_eq : G.rot ⟨u, p₁⟩ = G.rot ⟨u, p₂⟩ := by
      rw [← hsig₁, ← hsig₂, heq]
    have hpair := congrArg G.rot hrot_eq
    rw [G.rot_invol, G.rot_invol] at hpair
    exact eq_of_heq (Sigma.mk.inj hpair).2
  · intro q hq
    have htarget : (G.rot ⟨v, q⟩).1 = u := (Finset.mem_filter.mp hq).2
    refine ⟨htarget ▸ (G.rot ⟨v, q⟩).2, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [sigma_cast_eq (G.rot ⟨v, q⟩) htarget, G.rot_invol]
    · have hrot2 : G.rot ⟨u, htarget ▸ (G.rot ⟨v, q⟩).2⟩ = ⟨v, q⟩ := by
        rw [sigma_cast_eq (G.rot ⟨v, q⟩) htarget, G.rot_invol]
      exact sigma_snd_cast_eq _ hrot2 _

/-- Summing outgoing edge multiplicities at `u` recovers `G.deg u`. -/
theorem sum_edgeMult {n : Nat} (G : UndirGraph n) (u : Fin n) :
    ∑ v : Fin n, edgeMult G u v = G.deg u := by
  unfold edgeMult
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion
        (fun v : Fin n => Finset.univ.filter (fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1 = v)) =
        Finset.univ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨(G.rot ⟨u, p⟩).1, rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Simple random walk one-step transition probability `P(u, v) = edgeMult G u v / deg u`. -/
def rwProb {n : Nat} (G : UndirGraph n) (u v : Fin n) : ℚ :=
  (edgeMult G u v : ℚ) / (G.deg u : ℚ)

/-- Averaging a vertex function over uniform outgoing ports equals the `rwProb`-weighted sum. -/
theorem sum_rwProb_mul {n : Nat} (G : UndirGraph n) (u : Fin n) (f : Fin n → ℚ) :
    ∑ v : Fin n, rwProb G u v * f v =
      (∑ p : Fin (G.deg u), f (G.rot ⟨u, p⟩).1) / (G.deg u : ℚ) := by
  unfold rwProb edgeMult
  have hfiber :
      ∑ p : Fin (G.deg u), f (G.rot ⟨u, p⟩).1 =
        ∑ v : Fin n,
          ((Finset.univ.filter (fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1 = v)).card : ℚ) * f v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc
      ∑ p ∈ Finset.univ.filter (fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1 = v),
          f (G.rot ⟨u, p⟩).1
          = ∑ _p ∈ Finset.univ.filter (fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1 = v), f v := by
            refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      _ = ((Finset.univ.filter (fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1 = v)).card : ℚ) *
            f v := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- Simple random walk Markov chain on an undirected graph with all degrees positive. -/
def rwChain {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v) : MarkovChain (Fin n) where
  P := rwProb G
  nonneg := fun u v => by unfold rwProb; positivity
  row_sum := fun u => by
    have hpos : (G.deg u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg u))
    unfold rwProb
    rw [← Finset.sum_div]
    have hsum : (∑ v : Fin n, (edgeMult G u v : ℚ)) = (G.deg u : ℚ) := by
      exact_mod_cast sum_edgeMult G u
    rw [hsum, div_self hpos]

/-- Positive transition probability in `rwChain` coincides with graph adjacency `Adj G`. -/
theorem rwChain_pos_iff_adj {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (u v : Fin n) : 0 < (rwChain G hdeg).P u v ↔ Adj G u v := by
  have hd : (0 : ℚ) < (G.deg u : ℚ) := Nat.cast_pos.mpr (hdeg u)
  change 0 < (edgeMult G u v : ℚ) / (G.deg u : ℚ) ↔ Adj G u v
  rw [div_pos_iff_of_pos_right hd, Nat.cast_pos]
  unfold edgeMult Adj
  rw [Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨p, hp⟩; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩

/-- Connectedness of `G` implies irreducibility of `rwChain G hdeg`. -/
theorem rwChain_irreducible_of_connected {n : Nat} (G : UndirGraph n)
    (hdeg : ∀ v, 0 < G.deg v) (hconn : IsConnected G) :
    IsIrreducible (rwChain G hdeg) := by
  intro u v
  obtain ⟨k, hk⟩ := hconn u v
  refine ⟨k, ?_⟩
  induction hk with
  | refl _ => exact ChainReachIn.refl _
  | step hadj _ ih =>
    exact ChainReachIn.step ((rwChain_pos_iff_adj G hdeg _ _).mpr hadj) ih

/-- Stationary distribution `π(v) = deg(v) / numDarts G` of the simple random walk. -/
def stationaryDist {n : Nat} (G : UndirGraph n) (v : Fin n) : ℚ :=
  (G.deg v : ℚ) / (numDarts G : ℚ)

/-- Detailed balance (reversibility): `π(u) P(u, v) = π(v) P(v, u)` for every `u, v`. -/
theorem stationary_reversible {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (u v : Fin n) :
    stationaryDist G u * rwProb G u v = stationaryDist G v * rwProb G v u := by
  have hu : (G.deg u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg u))
  have hv : (G.deg v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg v))
  unfold stationaryDist rwProb
  rw [edgeMult_symm G u v]
  field_simp [hu, hv]

/-- Positivity of `numDarts G` when `0 < n` and all degrees are positive. -/
theorem numDarts_pos {n : Nat} (G : UndirGraph n) (hn : 0 < n) (hdeg : ∀ v, 0 < G.deg v) :
    0 < numDarts G := by
  have hle : G.deg ⟨0, hn⟩ ≤ ∑ v : Fin n, G.deg v :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  exact lt_of_lt_of_le (hdeg ⟨0, hn⟩) hle

/-- `stationaryDist G` is a stationary distribution of `rwChain G hdeg`. -/
theorem stationaryDist_isStationary {n : Nat} (G : UndirGraph n) (hn : 0 < n)
    (hdeg : ∀ v, 0 < G.deg v) :
    IsStationary (rwChain G hdeg) (stationaryDist G) := by
  have hD : (numDarts G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numDarts_pos G hn hdeg))
  refine ⟨fun v => by unfold stationaryDist; positivity, ?_, ?_⟩
  · unfold stationaryDist
    rw [← Finset.sum_div]
    have hsum : (∑ v : Fin n, (G.deg v : ℚ)) = (numDarts G : ℚ) := by
      unfold numDarts; push_cast; rfl
    rw [hsum, div_self hD]
  · intro v
    calc
      ∑ u : Fin n, stationaryDist G u * (rwChain G hdeg).P u v
          = ∑ u : Fin n, stationaryDist G v * (rwChain G hdeg).P v u := by
            refine Finset.sum_congr rfl fun u _ => stationary_reversible G hdeg u v
      _ = stationaryDist G v * ∑ u : Fin n, (rwChain G hdeg).P v u := (Finset.mul_sum _ _ _).symm
      _ = stationaryDist G v := by rw [(rwChain G hdeg).row_sum v, mul_one]

/-- Exact expected vertex hitting time `H(u, v)` for the simple random walk on a connected
undirected graph. -/
noncomputable def hitTime {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (u v : Fin n) : ℚ :=
  chainHitTime (rwChain G hdeg) (fun x => rwChain_irreducible_of_connected G hdeg hconn x v) u

/-- Boundary identity `H(v, v) = 0`. -/
theorem hitTime_self {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (v : Fin n) : hitTime G hdeg hconn v v = 0 :=
  chainHitTime_self _ _

/-- One-step recurrence `H(u, v) = 1 + ∑ w, P(u, w) H(w, v)` for `u ≠ v`. -/
theorem hitTime_step {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) {u v : Fin n} (hne : u ≠ v) :
    hitTime G hdeg hconn u v =
      1 + ∑ w : Fin n, rwProb G u w * hitTime G hdeg hconn w v :=
  chainHitTime_step _ _ hne

/-- Nonnegativity `0 ≤ H(u, v)`. -/
theorem hitTime_nonneg {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (u v : Fin n) : 0 ≤ hitTime G hdeg hconn u v :=
  chainHitTime_nonneg _ _ u

/-- Exact expected commute time `C(u, v) = H(u, v) + H(v, u)`. -/
noncomputable def commuteTime {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (u v : Fin n) : ℚ :=
  hitTime G hdeg hconn u v + hitTime G hdeg hconn v u

/-- Symmetry of commute time `C(u, v) = C(v, u)`. -/
theorem commuteTime_symm {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (u v : Fin n) :
    commuteTime G hdeg hconn u v = commuteTime G hdeg hconn v u :=
  add_comm _ _

/-- Kac's vertex first-return formula for the simple random walk:
`1 + ∑ w, P(u, w) H(w, u) = numDarts G / deg(u)`. -/
theorem vertex_first_return_eq {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (u : Fin n) :
    1 + ∑ w : Fin n, rwProb G u w * hitTime G hdeg hconn w u =
      (numDarts G : ℚ) / (G.deg u : ℚ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ u))
  have hirr := rwChain_irreducible_of_connected G hdeg hconn
  have hstat := stationaryDist_isStationary G hn hdeg
  have hkac := kac_first_return_identity (rwChain G hdeg) hirr (stationaryDist G) hstat u
  have hdeg_ne : (G.deg u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg u))
  have hD_ne : (numDarts G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numDarts_pos G hn hdeg))
  change (G.deg u : ℚ) / (numDarts G : ℚ) *
      (1 + ∑ w : Fin n, rwProb G u w * hitTime G hdeg hconn w u) = 1 at hkac
  field_simp [hdeg_ne, hD_ne] at hkac ⊢
  linarith

/-! ### Doubly-Stochastic Directed-Edge (Dart) Markov Chain & AKLLR's Return-Time Bound -/

/-- The directed-edge (dart) Markov chain `Q` on `Dart G`: from dart `e`, step to its target
vertex `v = (G.rot e).1` and pick a uniformly random outgoing dart leaving `v`. -/
def dartChain {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v) : MarkovChain (Dart G) where
  P := fun e e' => if e'.1 = (G.rot e).1 then 1 / (G.deg (G.rot e).1 : ℚ) else 0
  nonneg := fun e e' => by split_ifs <;> positivity
  row_sum := fun e => by
    let v : Fin n := (G.rot e).1
    have hv : (G.deg v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg v))
    calc
      ∑ e' : Dart G, (if e'.1 = v then 1 / (G.deg v : ℚ) else 0)
          = ∑ w : Fin n, ∑ _q : Fin (G.deg w), (if w = v then 1 / (G.deg v : ℚ) else 0) := by
            rw [Fintype.sum_sigma]
      _ = ∑ w : Fin n, (if w = v then (G.deg w : ℚ) * (1 / (G.deg v : ℚ)) else 0) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
      _ = (G.deg v : ℚ) * (1 / (G.deg v : ℚ)) := by simp
      _ = 1 := by field_simp [hv]

/-- Doubly-stochastic property of `dartChain`: every column sums to `1`. -/
theorem dartChain_col_sum {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v) (e' : Dart G) :
    ∑ e : Dart G, (dartChain G hdeg).P e e' = 1 := by
  let v : Fin n := e'.1
  have hv : (G.deg v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg v))
  have hreidx :
      ∑ e : Dart G, (dartChain G hdeg).P e e' =
        ∑ d : Dart G, (if v = d.1 then 1 / (G.deg d.1 : ℚ) else 0) := by
    refine Fintype.sum_equiv (rotEquiv G) _ _ fun e => ?_
    rfl
  rw [hreidx, Fintype.sum_sigma]
  calc
    ∑ w : Fin n, ∑ _q : Fin (G.deg w), (if v = w then 1 / (G.deg w : ℚ) else 0)
        = ∑ w : Fin n, (if v = w then (G.deg w : ℚ) * (1 / (G.deg w : ℚ)) else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
    _ = (G.deg v : ℚ) * (1 / (G.deg v : ℚ)) := by simp
    _ = 1 := by field_simp [hv]

/-- Exact uniform stationary distribution `1 / numDarts G` for the doubly-stochastic dart chain. -/
theorem dartChain_uniform_stationary {n : Nat} (G : UndirGraph n) (hn : 0 < n)
    (hdeg : ∀ v, 0 < G.deg v) :
    IsStationary (dartChain G hdeg) (fun _ => 1 / (numDarts G : ℚ)) := by
  have hD : (numDarts G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numDarts_pos G hn hdeg))
  refine ⟨fun _ => by positivity, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, card_dart_eq_numDarts, nsmul_eq_mul]
    field_simp [hD]
  · intro e'
    rw [← Finset.mul_sum, dartChain_col_sum G hdeg e', mul_one]

/-- Irreducibility of the dart Markov chain on any connected undirected graph. -/
theorem dartChain_irreducible {n : Nat} (G : UndirGraph n)
    (hdeg : ∀ v, 0 < G.deg v) (hconn : IsConnected G) :
    IsIrreducible (dartChain G hdeg) := by
  intro e₁ e₂
  have hstep_pos : ∀ (a b : Dart G), b.1 = (G.rot a).1 → 0 < (dartChain G hdeg).P a b := by
    intro a b hab
    change 0 < if b.1 = (G.rot a).1 then 1 / (G.deg (G.rot a).1 : ℚ) else 0
    simp only [hab, ↓reduceIte]
    have hd : (0 : ℚ) < (G.deg (G.rot a).1 : ℚ) := Nat.cast_pos.mpr (hdeg _)
    positivity
  obtain ⟨k, hk⟩ := hconn (G.rot e₁).1 e₂.1
  have haux : ∀ {u : Fin n} {k : Nat} (a : Dart G),
      (G.rot a).1 = u → ReachableIn G u e₂.1 k → ChainReach (dartChain G hdeg) a e₂ := by
    intro u k
    induction k generalizing u with
    | zero =>
      intro a ha hwalk
      cases hwalk with
      | refl =>
        exact ⟨1, ChainReachIn.step (hstep_pos a e₂ ha.symm) (ChainReachIn.refl e₂)⟩
    | succ k ih =>
      intro a ha hwalk
      cases hwalk with
      | @step _ w _ _ hadj hrest =>
        rcases hadj with ⟨p, hp⟩
        let d : Dart G := ⟨u, p⟩
        have had : 0 < (dartChain G hdeg).P a d := hstep_pos a d ha.symm
        have htail : ChainReach (dartChain G hdeg) d e₂ := ih d hp hrest
        exact chainReach_trans (dartChain G hdeg)
          ⟨1, ChainReachIn.step had (ChainReachIn.refl d)⟩ htail
  exact haux e₁ rfl hk

/-- Exact Kac first-return time on the dart chain: every directed edge returns to itself in
expected time strictly equal to `numDarts G` (`= 2 |E|` for fixed-point-free graphs). -/
theorem dartChain_first_return_eq_numDarts {n : Nat} (G : UndirGraph n)
    (hdeg : ∀ v, 0 < G.deg v) (hconn : IsConnected G) (e₀ : Dart G) :
    chainFirstReturn (dartChain G hdeg) (dartChain_irreducible G hdeg hconn) e₀ =
      (numDarts G : ℚ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ e₀.1))
  have hirr := dartChain_irreducible G hdeg hconn
  have hstat := dartChain_uniform_stationary G hn hdeg
  have hkac := kac_first_return_identity (dartChain G hdeg) hirr _ hstat e₀
  have hD : (numDarts G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numDarts_pos G hn hdeg))
  field_simp [hD] at hkac
  linarith

/-- **AKLLR (1979) Direct Edge-Hitting Bound (`akllr79_edge_hitting_le_numDarts_sub_one`):**
For every dart `e₀ = ⟨u, p⟩` reaching `v = (G.rot e₀).1`, the expected hitting time from `v` back
to `u` satisfies `H(v, u) ≤ numDarts G - 1`. Proved directly via Kac's exact dart return time
`R⁺(e₀) = numDarts G`. -/
theorem akllr79_edge_hitting_le_numDarts_sub_one {n : Nat} (G : UndirGraph n)
    (hdeg : ∀ v, 0 < G.deg v) (hconn : IsConnected G) (e₀ : Dart G) :
    hitTime G hdeg hconn (G.rot e₀).1 e₀.1 ≤ (numDarts G : ℚ) - 1 := by
  have hirrQ := dartChain_irreducible G hdeg hconn
  let hQ : Dart G → ℚ := chainHitTime (dartChain G hdeg) (fun e => hirrQ e e₀)
  -- Vertex-level summary `f w = 1 + avg_{q} hQ ⟨w, q⟩`.
  let f : Fin n → ℚ := fun w =>
    1 + (∑ q : Fin (G.deg w), hQ ⟨w, q⟩) / (G.deg w : ℚ)
  have hQ_step_eq_f : ∀ e : Dart G, 1 + ∑ e' : Dart G, (dartChain G hdeg).P e e' * hQ e' =
      f (G.rot e).1 := by
    intro e
    let w : Fin n := (G.rot e).1
    have hw : (G.deg w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg w))
    dsimp only [f]
    congr 1
    rw [Fintype.sum_sigma]
    calc
      ∑ z : Fin n, ∑ q : Fin (G.deg z), (dartChain G hdeg).P e ⟨z, q⟩ * hQ ⟨z, q⟩
          = ∑ z : Fin n, if z = w then
              ∑ q : Fin (G.deg z), (1 / (G.deg w : ℚ)) * hQ ⟨z, q⟩
            else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            split_ifs with hzw
            · refine Finset.sum_congr rfl fun q _ => by
                change (if z = w then 1 / (G.deg w : ℚ) else 0) * hQ ⟨z, q⟩ = _
                simp only [hzw, ↓reduceIte]
            · refine Finset.sum_eq_zero fun q _ => by
                change (if z = w then 1 / (G.deg w : ℚ) else 0) * hQ ⟨z, q⟩ = 0
                simp only [hzw, ↓reduceIte, zero_mul]
      _ = ∑ q : Fin (G.deg w), (1 / (G.deg w : ℚ)) * hQ ⟨w, q⟩ := by simp
      _ = (∑ q : Fin (G.deg w), hQ ⟨w, q⟩) / (G.deg w : ℚ) := by
            rw [← Finset.mul_sum]; ring
  have hQ_eq_f : ∀ e : Dart G, e ≠ e₀ → hQ e = f (G.rot e).1 := fun e he => by
    dsimp only [hQ]
    rw [chainHitTime_step (dartChain G hdeg) (fun d => hirrQ d e₀) he]
    exact hQ_step_eq_f e
  have hf_v : f (G.rot e₀).1 = (numDarts G : ℚ) := by
    rw [← hQ_step_eq_f e₀]
    exact dartChain_first_return_eq_numDarts G hdeg hconn e₀
  have hf_u_ge_one : 1 ≤ f e₀.1 := by
    dsimp only [f]
    have hsum : 0 ≤ ∑ q : Fin (G.deg e₀.1), hQ ⟨e₀.1, q⟩ :=
      Finset.sum_nonneg fun q _ => chainHitTime_nonneg _ _ _
    have hd : (0 : ℚ) ≤ (G.deg e₀.1 : ℚ) := by positivity
    have hdiv : 0 ≤ (∑ q : Fin (G.deg e₀.1), hQ ⟨e₀.1, q⟩) / (G.deg e₀.1 : ℚ) :=
      div_nonneg hsum hd
    linarith
  -- Show `g w := f w - f e₀.1` satisfies the unique hitting-time recurrence for target `e₀.1`.
  let g : Fin n → ℚ := fun w => f w - f e₀.1
  have hg_eq : g = fun w => hitTime G hdeg hconn w e₀.1 := by
    refine chainHitTime_unique (rwChain G hdeg)
      (fun x => rwChain_irreducible_of_connected G hdeg hconn x e₀.1) g (sub_self _) ?_
    intro w hwu
    have hne : ∀ q : Fin (G.deg w), (⟨w, q⟩ : Dart G) ≠ e₀ := fun q hq =>
      hwu (congrArg Sigma.fst hq)
    have hfw : f w = 1 + ∑ z : Fin n, rwProb G w z * f z := by
      rw [sum_rwProb_mul G w f]
      dsimp only [f]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun q _ => hQ_eq_f ⟨w, q⟩ (hne q)
    dsimp only [g]
    have hsub : ∑ z : Fin n, rwProb G w z * (f z - f e₀.1) =
        (∑ z : Fin n, rwProb G w z * f z) - f e₀.1 := by
      have hrow : ∑ z : Fin n, rwProb G w z = 1 := (rwChain G hdeg).row_sum w
      calc
        ∑ z : Fin n, rwProb G w z * (f z - f e₀.1)
            = ∑ z : Fin n, (rwProb G w z * f z - rwProb G w z * f e₀.1) := by
              refine Finset.sum_congr rfl fun z _ => by ring
        _ = (∑ z : Fin n, rwProb G w z * f z) - ∑ z : Fin n, rwProb G w z * f e₀.1 := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ z : Fin n, rwProb G w z * f z) - (∑ z : Fin n, rwProb G w z) * f e₀.1 := by
              rw [Finset.sum_mul]
        _ = (∑ z : Fin n, rwProb G w z * f z) - f e₀.1 := by
              rw [hrow, one_mul]
    change f w - f e₀.1 = 1 + ∑ z : Fin n, rwProb G w z * (f z - f e₀.1)
    rw [hsub]
    linarith
  have hv_hit : hitTime G hdeg hconn (G.rot e₀).1 e₀.1 = f (G.rot e₀).1 - f e₀.1 :=
    (congrFun hg_eq (G.rot e₀).1).symm
  linarith

/-! ### Discrete Green's Identity, Exact Commute-Time Upper Bound, and Bridge Equality -/

/-- Unnormalized graph Laplacian `(L φ)(u) = ∑ p : Fin (deg u), (φ u - φ (rot ⟨u, p⟩).1)`. -/
def graphLaplacian {n : Nat} (G : UndirGraph n) (φ : Fin n → ℚ) (u : Fin n) : ℚ :=
  ∑ p : Fin (G.deg u), (φ u - φ (G.rot ⟨u, p⟩).1)

/-- **Discrete Green's Identity (`discrete_greens_identity`):**
`∑ u, φ u * (L φ) u = (1/2) * ∑ e : Dart G, (φ e.1 - φ (G.rot e).1)^2`. -/
theorem discrete_greens_identity {n : Nat} (G : UndirGraph n) (φ : Fin n → ℚ) :
    ∑ u : Fin n, φ u * graphLaplacian G φ u =
      (1 / 2 : ℚ) * ∑ e : Dart G, (φ e.1 - φ (G.rot e).1) ^ 2 := by
  have h1 : ∑ u : Fin n, φ u * graphLaplacian G φ u =
      ∑ e : Dart G, φ e.1 * (φ e.1 - φ (G.rot e).1) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => by rw [graphLaplacian, Finset.mul_sum]
  have h2 : ∑ e : Dart G, φ e.1 * (φ e.1 - φ (G.rot e).1) =
      ∑ e : Dart G, φ (G.rot e).1 * (φ (G.rot e).1 - φ e.1) := by
    refine Fintype.sum_equiv (rotEquiv G) _ _ fun e => ?_
    simp [rotEquiv, G.rot_invol]
  have hsum :
      (∑ e : Dart G, φ e.1 * (φ e.1 - φ (G.rot e).1)) +
        (∑ e : Dart G, φ (G.rot e).1 * (φ (G.rot e).1 - φ e.1)) =
      ∑ e : Dart G, (φ e.1 - φ (G.rot e).1) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  linarith

/-- Expressing the Laplacian via the simple random walk transition operator. -/
theorem graphLaplacian_eq_deg_mul {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (φ : Fin n → ℚ) (u : Fin n) :
    graphLaplacian G φ u = (G.deg u : ℚ) * (φ u - ∑ w : Fin n, rwProb G u w * φ w) := by
  have hu : (G.deg u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg u))
  rw [sum_rwProb_mul G u φ, graphLaplacian, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hu]

/-- Laplacian evaluation of the hitting-time potential `φ w := H(w, v) - H(w, u)` (`u ≠ v`):
`(L φ) u = numDarts G`, `(L φ) v = -numDarts G`, and `(L φ) w = 0` for all `w ∉ {u, v}`. -/
theorem laplacian_commute_potential {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) {u v : Fin n} (huv : u ≠ v) :
    let φ : Fin n → ℚ := fun w => hitTime G hdeg hconn w v - hitTime G hdeg hconn w u
    graphLaplacian G φ u = (numDarts G : ℚ) ∧
    graphLaplacian G φ v = -(numDarts G : ℚ) ∧
    (∀ w : Fin n, w ≠ u → w ≠ v → graphLaplacian G φ w = 0) := by
  intro φ
  have hdiff : ∀ x : Fin n,
      φ x - ∑ z : Fin n, rwProb G x z * φ z =
        (hitTime G hdeg hconn x v - ∑ z : Fin n, rwProb G x z * hitTime G hdeg hconn z v) -
        (hitTime G hdeg hconn x u - ∑ z : Fin n, rwProb G x z * hitTime G hdeg hconn z u) := by
    intro x
    have hsplit : ∑ z : Fin n, rwProb G x z * φ z =
        (∑ z : Fin n, rwProb G x z * hitTime G hdeg hconn z v) -
        (∑ z : Fin n, rwProb G x z * hitTime G hdeg hconn z u) := by
      dsimp only [φ]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    dsimp only [φ]
    linarith
  have hret_u := vertex_first_return_eq G hdeg hconn u
  have hret_v := vertex_first_return_eq G hdeg hconn v
  have hdu : (G.deg u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg u))
  have hdv : (G.deg v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg v))
  refine ⟨?_, ?_, ?_⟩
  · rw [graphLaplacian_eq_deg_mul G hdeg φ u, hdiff u]
    have hstep_uv := hitTime_step G hdeg hconn huv
    have hself_u := hitTime_self G hdeg hconn u
    have h1 : hitTime G hdeg hconn u v - ∑ z : Fin n, rwProb G u z * hitTime G hdeg hconn z v = 1 :=
      by linarith
    have h2 : hitTime G hdeg hconn u u - ∑ z : Fin n, rwProb G u z * hitTime G hdeg hconn z u =
        1 - (numDarts G : ℚ) / (G.deg u : ℚ) := by linarith
    rw [h1, h2]
    field_simp [hdu]
    ring
  · rw [graphLaplacian_eq_deg_mul G hdeg φ v, hdiff v]
    have hstep_vu := hitTime_step G hdeg hconn huv.symm
    have hself_v := hitTime_self G hdeg hconn v
    have h1 : hitTime G hdeg hconn v v - ∑ z : Fin n, rwProb G v z * hitTime G hdeg hconn z v =
        1 - (numDarts G : ℚ) / (G.deg v : ℚ) := by linarith
    have h2 : hitTime G hdeg hconn v u - ∑ z : Fin n, rwProb G v z * hitTime G hdeg hconn z u = 1 :=
      by linarith
    rw [h1, h2]
    field_simp [hdv]
    ring
  · intro w hwu hwv
    rw [graphLaplacian_eq_deg_mul G hdeg φ w, hdiff w]
    have h1 := hitTime_step G hdeg hconn hwv
    have h2 := hitTime_step G hdeg hconn hwu
    have ha : hitTime G hdeg hconn w v - ∑ z : Fin n, rwProb G w z * hitTime G hdeg hconn z v = 1 :=
      by linarith
    have hb : hitTime G hdeg hconn w u - ∑ z : Fin n, rwProb G w z * hitTime G hdeg hconn z u = 1 :=
      by linarith
    rw [ha, hb]
    ring

/-- **AKLLR (1979) Exact Adjacent-Edge Commute-Time Upper Bound (`akllr79_edge_commute_le_two_m`):**
For every adjacent pair of vertices `u, v` in a connected undirected graph `G`,
`commuteTime G hdeg hconn u v = H(u, v) + H(v, u) ≤ numDarts G` (`= 2 |E|` for fixed-point-free
graphs, `= d n` for `PortGraph n d`). -/
theorem akllr79_edge_commute_le_two_m {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) {u v : Fin n} (hadj : Adj G u v) :
    commuteTime G hdeg hconn u v ≤ (numDarts G : ℚ) := by
  by_cases huv : u = v
  · subst huv
    simp only [commuteTime, hitTime_self, add_zero]
    positivity
  · let φ : Fin n → ℚ := fun w => hitTime G hdeg hconn w v - hitTime G hdeg hconn w u
    obtain ⟨hLu, hLv, hLw⟩ := laplacian_commute_potential G hdeg hconn huv
    -- Evaluate LHS of Green's identity.
    have hlhs : ∑ w : Fin n, φ w * graphLaplacian G φ w =
        (numDarts G : ℚ) * commuteTime G hdeg hconn u v := by
      have hpair : ∑ w : Fin n, φ w * graphLaplacian G φ w =
          φ u * graphLaplacian G φ u + φ v * graphLaplacian G φ v := by
        rw [← Finset.sum_subset (s₁ := ({u, v} : Finset (Fin n))) (Finset.subset_univ _)]
        · rw [Finset.sum_pair huv]
        · intro w _ hnot
          have hwu : w ≠ u := fun h => hnot (by simp [h])
          have hwv : w ≠ v := fun h => hnot (by simp [h])
          rw [hLw w hwu hwv, mul_zero]
      rw [hpair, hLu, hLv]
      dsimp only [φ, commuteTime]
      rw [hitTime_self G hdeg hconn u, hitTime_self G hdeg hconn v]
      ring
    -- Retain only the two opposite darts `e₀` (u → v) and `G.rot e₀` (v → u) on the RHS.
    rcases hadj with ⟨p, hp⟩
    let e₀ : Dart G := ⟨u, p⟩
    have he_ne : e₀ ≠ G.rot e₀ := fun heq => huv (by rw [← hp]; exact congrArg Sigma.fst heq)
    have hrhs_ge : (commuteTime G hdeg hconn u v) ^ 2 ≤
        (1 / 2 : ℚ) * ∑ e : Dart G, (φ e.1 - φ (G.rot e).1) ^ 2 := by
      have hsub : ∑ e ∈ ({e₀, G.rot e₀} : Finset (Dart G)), (φ e.1 - φ (G.rot e).1) ^ 2 ≤
          ∑ e : Dart G, (φ e.1 - φ (G.rot e).1) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun e => sq_nonneg _)
      rw [Finset.sum_pair he_ne] at hsub
      have ht1 : (φ e₀.1 - φ (G.rot e₀).1) ^ 2 = (commuteTime G hdeg hconn u v) ^ 2 := by
        have h1 : e₀.1 = u := rfl
        have h2 : (G.rot e₀).1 = v := hp
        rw [h1, h2]
        dsimp only [φ, commuteTime]
        rw [hitTime_self G hdeg hconn u, hitTime_self G hdeg hconn v]
        ring
      have ht2 : (φ (G.rot e₀).1 - φ (G.rot (G.rot e₀)).1) ^ 2 =
          (commuteTime G hdeg hconn u v) ^ 2 := by
        rw [G.rot_invol]
        have h1 : e₀.1 = u := rfl
        have h2 : (G.rot e₀).1 = v := hp
        rw [h1, h2]
        dsimp only [φ, commuteTime]
        rw [hitTime_self G hdeg hconn u, hitTime_self G hdeg hconn v]
        ring
      rw [ht1, ht2] at hsub
      linarith
    have hgreen := discrete_greens_identity G φ
    have hineq : (commuteTime G hdeg hconn u v) ^ 2 ≤
        (numDarts G : ℚ) * commuteTime G hdeg hconn u v := by
      linarith
    have hCpos : 0 < commuteTime G hdeg hconn u v := by
      unfold commuteTime
      have h1 : 1 ≤ hitTime G hdeg hconn u v := chainHitTime_ge_one _ _ huv
      have h2 : 0 ≤ hitTime G hdeg hconn v u := hitTime_nonneg G hdeg hconn v u
      linarith
    nlinarith

/-- Fixed-point-free corollary: `commuteTime G u v ≤ 2 * |E|`. -/
theorem akllr79_edge_commute_le_two_mul_numEdges {n : Nat} (G : UndirGraph n)
    (hdeg : ∀ v, 0 < G.deg v) (hconn : IsConnected G) (hfpf : IsFixedPointFree G)
    {u v : Fin n} (hadj : Adj G u v) :
    commuteTime G hdeg hconn u v ≤ 2 * (numEdges G : ℚ) := by
  have h := akllr79_edge_commute_le_two_m G hdeg hconn hadj
  have he : (2 * (numEdges G : ℚ)) = (numDarts G : ℚ) := by
    exact_mod_cast two_mul_numEdges_eq_numDarts G hfpf
  linarith

/-- `PortGraph n d` corollary: `commuteTime G.toUndirGraph u v ≤ d * n`. -/
theorem portGraph_edge_commute_le_d_mul_n {n d : Nat} (G : PortGraph n d) (hd : 0 < d)
    (hconn : G.IsConnected) {u v : Fin n} (hadj : Adj G.toUndirGraph u v) :
    commuteTime G.toUndirGraph (fun _ => hd) hconn u v ≤ (d : ℚ) * (n : ℚ) := by
  have h := akllr79_edge_commute_le_two_m G.toUndirGraph (fun _ => hd) hconn hadj
  have hD : (numDarts G.toUndirGraph : ℚ) = (d : ℚ) * (n : ℚ) := by
    rw [PortGraph.numDarts_toUndirGraph]
    push_cast
    ring
  linarith

/-- A dart `e₀` is a bridge across cut `A : Finset (Fin n)` if `e₀` crosses from `A` to `Aᶜ` and
every dart crossing between `A` and `Aᶜ` is either `e₀` or `G.rot e₀`. -/
def IsBridgeCut {n : Nat} (G : UndirGraph n) (e₀ : Dart G) (A : Finset (Fin n)) : Prop :=
  e₀.1 ∈ A ∧ (G.rot e₀).1 ∉ A ∧
  ∀ e : Dart G, (e.1 ∈ A ↔ (G.rot e).1 ∉ A) → e = e₀ ∨ e = G.rot e₀

/-- **Exact Bridge Commute-Time Equality (`bridge_commute_eq_two_m`):**
For every bridge dart `e₀` between `u = e₀.1` and `v = (G.rot e₀).1`, the commute time attains
the AKLLR upper bound with exact equality: `C(u, v) = numDarts G` (`= 2 |E|`). -/
theorem bridge_commute_eq_two_m {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
    (hconn : IsConnected G) (e₀ : Dart G) (A : Finset (Fin n)) (hbr : IsBridgeCut G e₀ A) :
    commuteTime G hdeg hconn e₀.1 (G.rot e₀).1 = (numDarts G : ℚ) := by
  let u : Fin n := e₀.1
  let v : Fin n := (G.rot e₀).1
  have huv : u ≠ v := fun h => hbr.2.1 (by simpa [u, v, h] using hbr.1)
  let φ : Fin n → ℚ := fun w => hitTime G hdeg hconn w v - hitTime G hdeg hconn w u
  let ψ : Fin n → ℚ := fun w => if w ∈ A then (numDarts G : ℚ) else 0
  obtain ⟨hLu, hLv, hLw⟩ := laplacian_commute_potential G hdeg hconn huv
  -- Compute `(L ψ) w` at every vertex `w`.
  have hLψ_term : ∀ e : Dart G,
      ψ e.1 - ψ (G.rot e).1 =
        if e = e₀ then (numDarts G : ℚ)
        else if e = G.rot e₀ then -(numDarts G : ℚ)
        else 0 := by
    intro e
    by_cases h1 : e = e₀
    · subst h1
      simp only [↓reduceIte, ψ, hbr.1, hbr.2.1]
      ring
    · by_cases h2 : e = G.rot e₀
      · subst h2
        simp only [h1, ↓reduceIte, ψ, G.rot_invol, hbr.1, hbr.2.1]
        ring
      · simp only [h1, h2, ↓reduceIte]
        have hsame : e.1 ∈ A ↔ (G.rot e).1 ∈ A := by
          by_contra hdiff
          have hcross : e.1 ∈ A ↔ (G.rot e).1 ∉ A := by tauto
          rcases hbr.2.2 e hcross with rfl | rfl
          · exact h1 rfl
          · exact h2 rfl
        dsimp only [ψ]
        by_cases ha : e.1 ∈ A
        · simp [ha, hsame.mp ha]
        · simp [ha, mt hsame.mpr ha]
  have hLψ_eq_Lφ : ∀ w : Fin n, graphLaplacian G ψ w = graphLaplacian G φ w := by
    intro w
    have hrew : graphLaplacian G ψ w =
        ∑ p : Fin (G.deg w),
          if (⟨w, p⟩ : Dart G) = e₀ then (numDarts G : ℚ)
          else if (⟨w, p⟩ : Dart G) = G.rot e₀ then -(numDarts G : ℚ)
          else 0 :=
      Finset.sum_congr rfl fun p _ => hLψ_term ⟨w, p⟩
    rw [hrew]
    by_cases hwu : w = u
    · subst hwu
      rw [show graphLaplacian G φ u = (numDarts G : ℚ) from hLu]
      have hne_rev : ∀ p : Fin (G.deg u), (⟨u, p⟩ : Dart G) ≠ G.rot e₀ := by
        intro p heq
        exact huv (by simpa [u, v] using congrArg Sigma.fst heq)
      have hsum : ∑ p : Fin (G.deg u),
            (if (⟨u, p⟩ : Dart G) = e₀ then (numDarts G : ℚ)
             else if (⟨u, p⟩ : Dart G) = G.rot e₀ then -(numDarts G : ℚ)
             else 0) =
          ∑ p : Fin (G.deg u), if p = e₀.2 then (numDarts G : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hne_rev p, ↓reduceIte]
        have hiff : (⟨u, p⟩ : Dart G) = e₀ ↔ p = e₀.2 :=
          ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => Sigma.ext rfl (heq_of_eq h)⟩
        simp only [hiff]
      rw [hsum, Finset.sum_ite_eq']
      simp
    · by_cases hwv : w = v
      · subst hwv
        rw [show graphLaplacian G φ v = -(numDarts G : ℚ) from hLv]
        have hne_e0 : ∀ p : Fin (G.deg v), (⟨v, p⟩ : Dart G) ≠ e₀ := by
          intro p heq
          exact hwu (by simpa [u, v] using congrArg Sigma.fst heq)
        have hsum : ∑ p : Fin (G.deg v),
              (if (⟨v, p⟩ : Dart G) = e₀ then (numDarts G : ℚ)
               else if (⟨v, p⟩ : Dart G) = G.rot e₀ then -(numDarts G : ℚ)
               else 0) =
            ∑ p : Fin (G.deg v), if p = (G.rot e₀).2 then -(numDarts G : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hne_e0 p, ↓reduceIte]
          have hiff : (⟨v, p⟩ : Dart G) = G.rot e₀ ↔ p = (G.rot e₀).2 :=
            ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => Sigma.ext rfl (heq_of_eq h)⟩
          simp only [hiff]
        rw [hsum, Finset.sum_ite_eq']
        simp
      · rw [show graphLaplacian G φ w = 0 from hLw w hwu hwv]
        refine Finset.sum_eq_zero fun p _ => ?_
        have h1 : (⟨w, p⟩ : Dart G) ≠ e₀ := fun heq => hwu (congrArg (fun d : Dart G => d.1) heq)
        have h2 : (⟨w, p⟩ : Dart G) ≠ G.rot e₀ := fun heq =>
          hwv (congrArg (fun d : Dart G => d.1) heq)
        simp [h1, h2]
  -- Now `δ := φ - ψ` has zero Laplacian everywhere, hence zero Dirichlet energy!
  let δ : Fin n → ℚ := fun w => φ w - ψ w
  have hLδ : ∀ w : Fin n, graphLaplacian G δ w = 0 := by
    intro w
    have hlin : graphLaplacian G δ w = graphLaplacian G φ w - graphLaplacian G ψ w := by
      unfold graphLaplacian
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp only [δ]; ring
    rw [hlin, hLψ_eq_Lφ w, sub_self]
  have henergy : ∑ e : Dart G, (δ e.1 - δ (G.rot e).1) ^ 2 = 0 := by
    have hg := discrete_greens_identity G δ
    have hlhs0 : ∑ w : Fin n, δ w * graphLaplacian G δ w = 0 :=
      Finset.sum_eq_zero fun w _ => by rw [hLδ w, mul_zero]
    linarith
  have hzero_edge : ∀ e : Dart G, δ e.1 = δ (G.rot e).1 := by
    intro e
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => sq_nonneg (δ d.1 - δ (G.rot d).1))).mp
      henergy e (Finset.mem_univ e)
    have hsub := sq_eq_zero_iff.mp hsq
    linarith
  have hδ_eq : δ u = δ v := hzero_edge e₀
  dsimp only [δ, φ, ψ, u, v] at hδ_eq
  simp only [hbr.1, hbr.2.1, ↓reduceIte, hitTime_self G hdeg hconn e₀.1,
    hitTime_self G hdeg hconn (G.rot e₀).1] at hδ_eq
  unfold commuteTime
  linarith

end SimpleRandomWalk

end PNP.AKLLR79GraphRandomWalkCore
