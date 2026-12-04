/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Urquhart (1987) Expander & Tseitin Formula Core

This module establishes the graph-theoretic and propositional foundation for Alasdair Urquhart,
*Hard examples for resolution*, Journal of the ACM 34(1):209–219 (1987),
`doi:10.1145/7531.8928`:

1. **Finite Bounded-Degree & Regular Multigraphs (`UrqGraph`):**
   - Loopless undirected multigraphs `G = (V, E)` over `Fin numV` and `Fin numE`, incident edge
     sets `incEdges`, degrees `degree`, bounded-degree `IsBoundedDeg`, regularity `IsRegular`,
     the handshaking degree-sum identity `sum_degrees_eq_two_mul_numE`, and edge boundaries
     `edgeBoundary` with complement symmetry.
2. **Vertex Parity Charges, Explicit Tseitin CNF (`tseitinCNF`), & Unsatisfiability:**
   - Vertex charges `σ : Fin G.numV → ZMod 2`, odd total charge `IsOddCharge`, edge assignments
     `EdgeAssign`, and vertex parities `vertexParity`.
   - Exact cut-parity identity `sum_vertexParity_eq_edgeBoundary` and global handshaking
     cancellation `sum_vertexParity_univ`.
   - Explicit Tseitin CNF formula `tseitinCNF G σ` with `≤ |V| · 2^(d - 1)` clauses of width
     `≤ d` over `|E|` edge variables, semantic equivalence `tseitinCNF_eval_iff`, and the
     **Handshaking Unsatisfiability Theorem** (`tseitin_unsat_of_odd_charge`).
3. **Walks, Charge-Shifting Symmetry, & Critical Truth Assignments:**
   - Explicit walks `EdgeWalk G u v` (with edge-avoidance predicates for subgraph components).
   - **Connected-Component Charge-Shifting Symmetry Lemma**
     (`tseitin_flip_path_satisfies_except_endpoints`): flipping all edges along any walk `u ⇝ v`
     toggles parity strictly at `u` and `v` while preserving every intermediate vertex.
   - Even-charge satisfiability on connected graphs (`tseitin_sat_of_connected_even_charge`) and
     existence & charge-shifting of **Urquhart Critical Truth Assignments** (`IsCriticalFor`,
     `exists_critical_assignment`, `isCriticalFor_flip_walk`).
4. **Urquhart's Expansion Parameter `e(G)` & Balanced Edge Separators:**
   - Balanced subsets `IsBalancedSubset`, linear `α`-edge-expansion `HasEdgeExpansion`, Urquhart's
     expansion parameter `urquhartExpansion`, and the proof that every `α`-edge-expander admits no
     small balanced edge separator (`no_small_balanced_edge_separator`).
-/

set_option autoImplicit false

namespace PNP.Urquhart87ExpanderTseitinCore

/-! ## Section 1: `ZMod 2` Parity & Local Assignment Counting Utilities -/

/-- In `ZMod 2`, every element added to itself vanishes. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- In `ZMod 2`, `x ≠ y` holds iff `x = y + 1`. -/
theorem zmod2_ne_iff_eq_add_one (x y : ZMod 2) : x ≠ y ↔ x = y + 1 := by
  revert x y; decide

/-- Adding `1` twice in `ZMod 2` is the identity. -/
theorem zmod2_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  revert x; decide

/-- Adding `1` in `ZMod 2` produces a distinct element. -/
theorem zmod2_add_one_ne (x : ZMod 2) : x + 1 ≠ x := by
  revert x; decide

/-- On any nonempty finite index set `I`, the number of `ZMod 2`-valued assignments on `I` whose
sum differs from `t` is exactly `2 ^ (I.card - 1)`. -/
theorem card_parity_ne_eq_two_pow_pred {α : Type*} [DecidableEq α] (I : Finset α)
    (hne : I.Nonempty) (t : ZMod 2) :
    (Finset.univ.filter fun β : I → ZMod 2 => (∑ e : I, β e) ≠ t).card = 2 ^ (I.card - 1) := by
  obtain ⟨e₀, he₀⟩ := hne
  let J : Finset α := I.erase e₀
  let e₀' : I := ⟨e₀, he₀⟩
  let toFun : (J → ZMod 2) → (I → ZMod 2) := fun g x =>
    if hx : x.1 = e₀ then t + 1 + ∑ y : J, g y
    else g ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
  have hsum : ∀ g : J → ZMod 2, (∑ x : I, toFun g x) = t + 1 := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀')]
    have hfirst : toFun g e₀' = t + 1 + ∑ y : J, g y := by
      simp [toFun, e₀']
    have hrest : (∑ x ∈ Finset.univ.erase e₀', toFun g x) = ∑ y : J, g y := by
      refine Finset.sum_bij (fun x hx => ⟨x.1, Finset.mem_erase.mpr ⟨fun h => ?_, x.2⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · exact (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      · intro a₁ _ a₂ _ h
        exact Subtype.ext (by simpa using congrArg (fun z : J => z.1) h)
      · intro y _
        have hy : y.1 ≠ e₀ := (Finset.mem_erase.mp y.2).1
        have hyI : y.1 ∈ I := (Finset.mem_erase.mp y.2).2
        refine ⟨⟨y.1, hyI⟩, Finset.mem_erase.mpr ⟨fun h => hy (congrArg Subtype.val h),
          Finset.mem_univ _⟩, Subtype.ext rfl⟩
      · intro x hx
        have hne' : x.1 ≠ e₀ := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
        simp [toFun, hne']
    rw [hfirst, hrest, add_assoc, zmod2_add_self, add_zero]
  have hcard :
      (Finset.univ : Finset (J → ZMod 2)).card =
        (Finset.univ.filter fun β : I → ZMod 2 => (∑ e : I, β e) ≠ t).card := by
    refine Finset.card_bij (fun g _ => toFun g) ?_ ?_ ?_
    · intro g _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsum g]
      exact zmod2_add_one_ne t
    · intro g₁ _ g₂ _ h
      funext y
      have hy : y.1 ≠ e₀ := (Finset.mem_erase.mp y.2).1
      have hyI : y.1 ∈ I := (Finset.mem_erase.mp y.2).2
      have hval := congrFun h ⟨y.1, hyI⟩
      simpa [toFun, hy] using hval
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      let g : J → ZMod 2 := fun y => β ⟨y.1, (Finset.mem_erase.mp y.2).2⟩
      refine ⟨g, Finset.mem_univ g, ?_⟩
      funext x
      by_cases hx : x.1 = e₀
      · have hx' : x = e₀' := Subtype.ext hx
        subst hx'
        have hβsum : (∑ e : I, β e) = t + 1 := (zmod2_ne_iff_eq_add_one _ _).mp hβ
        have hsplit : β e₀' + ∑ y : J, g y = t + 1 := by
          rw [← hβsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀')]
          congr 1
          refine Finset.sum_bij (fun y _ => ⟨y.1, (Finset.mem_erase.mp y.2).2⟩) ?_ ?_ ?_ ?_
          · intro y _
            exact Finset.mem_erase.mpr
              ⟨fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
          · intro y₁ _ y₂ _ h
            exact Subtype.ext (by simpa using congrArg (fun z : I => z.1) h)
          · intro z hz
            have hzne : z.1 ≠ e₀ := fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h)
            exact ⟨⟨z.1, Finset.mem_erase.mpr ⟨hzne, z.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          · intro _ _
            rfl
        have hsolve : β e₀' = t + 1 + ∑ y : J, g y := by
          calc
            β e₀' = β e₀' + (∑ y : J, g y) + (∑ y : J, g y) := by
              rw [add_assoc, zmod2_add_self, add_zero]
            _ = t + 1 + ∑ y : J, g y := by rw [hsplit]
        simp [toFun, e₀', hsolve]
      · simp [toFun, hx, g]
  rw [← hcard, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    Finset.card_erase_of_mem he₀]

/-! ## Section 2: Finite Undirected Loopless Multigraphs & Edge Boundaries -/

/-- A finite undirected loopless multigraph `G = (V, E)` over vertex set `Fin numV` and edge set
`Fin numE`. Multiedges are allowed (needed for random regular bipartite expanders), while
self-loops are forbidden so every edge has two distinct endpoints. -/
structure UrqGraph where
  -- Number of vertices `|V|`.
  numV : ℕ
  -- Number of edges `|E|`.
  numE : ℕ
  -- Ordered pair of distinct endpoints for each edge `e : Fin numE`.
  endpoints : Fin numE → Fin numV × Fin numV
  -- Looplessness: every edge connects two distinct vertices.
  no_loop : ∀ e : Fin numE, (endpoints e).1 ≠ (endpoints e).2

/-- Predicate stating that edge `e` is incident to vertex `v` in `G`. -/
abbrev UrqGraph.incident (G : UrqGraph) (v : Fin G.numV) (e : Fin G.numE) : Prop :=
  (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v

/-- The finite set of edges incident to vertex `v` in `G`. -/
def UrqGraph.incEdges (G : UrqGraph) (v : Fin G.numV) : Finset (Fin G.numE) :=
  Finset.univ.filter fun e => G.incident v e

/-- Membership characterization for `UrqGraph.incEdges`. -/
@[simp]
theorem UrqGraph.mem_incEdges (G : UrqGraph) (v : Fin G.numV) (e : Fin G.numE) :
    e ∈ G.incEdges v ↔ (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v := by
  rw [UrqGraph.incEdges, Finset.mem_filter]
  simp [UrqGraph.incident]

/-- The degree of vertex `v` in `G`. -/
def UrqGraph.degree (G : UrqGraph) (v : Fin G.numV) : ℕ :=
  (G.incEdges v).card

/-- `G` has maximum degree at most `d`. -/
def UrqGraph.IsBoundedDeg (G : UrqGraph) (d : ℕ) : Prop :=
  ∀ v : Fin G.numV, G.degree v ≤ d

/-- `G` is `d`-regular: every vertex has degree exactly `d`. -/
def UrqGraph.IsRegular (G : UrqGraph) (d : ℕ) : Prop :=
  ∀ v : Fin G.numV, G.degree v = d

/-- Every `d`-regular graph has maximum degree at most `d`. -/
theorem UrqGraph.IsRegular.isBoundedDeg {G : UrqGraph} {d : ℕ} (h : G.IsRegular d) :
    G.IsBoundedDeg d := fun v => (h v).le

/-- **Handshaking Lemma:** the sum of all vertex degrees equals `2 * |E|`. -/
theorem UrqGraph.sum_degrees_eq_two_mul_numE (G : UrqGraph) :
    ∑ v : Fin G.numV, G.degree v = 2 * G.numE := by
  have h1 :
      ∑ v : Fin G.numV, G.degree v =
        ∑ v : Fin G.numV, ∑ e : Fin G.numE, if G.incident v e then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [UrqGraph.degree, UrqGraph.incEdges, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ e : Fin G.numE,
      (∑ v : Fin G.numV, if G.incident v e then (1 : ℕ) else 0) = 2 := by
    intro e
    have hsplit :
        (∑ v : Fin G.numV, if G.incident v e then (1 : ℕ) else 0) =
          (Finset.univ.filter fun v : Fin G.numV => G.incident v e).card := by
      rw [Finset.card_filter]
    rw [hsplit]
    have hset :
        (Finset.univ.filter fun v : Fin G.numV => G.incident v e) =
          {(G.endpoints e).1, (G.endpoints e).2} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, UrqGraph.incident,
        Finset.mem_insert, Finset.mem_singleton, eq_comm]
    rw [hset, Finset.card_pair (G.no_loop e)]
  simp [h2, mul_comm]

/-- A graph of maximum degree at most `d` satisfies `2 * |E| ≤ d * |V|`. -/
theorem UrqGraph.two_mul_numE_le_of_isBoundedDeg {G : UrqGraph} {d : ℕ} (h : G.IsBoundedDeg d) :
    2 * G.numE ≤ d * G.numV := by
  rw [← G.sum_degrees_eq_two_mul_numE]
  calc
    ∑ v : Fin G.numV, G.degree v ≤ ∑ _v : Fin G.numV, d :=
      Finset.sum_le_sum fun v _ => h v
    _ = d * G.numV := by simp [mul_comm]

/-- A `d`-regular graph satisfies `2 * |E| = d * |V|`. -/
theorem UrqGraph.two_mul_numE_eq_of_isRegular {G : UrqGraph} {d : ℕ} (h : G.IsRegular d) :
    2 * G.numE = d * G.numV := by
  rw [← G.sum_degrees_eq_two_mul_numE]
  have hsum : ∑ v : Fin G.numV, G.degree v = ∑ _v : Fin G.numV, d :=
    Finset.sum_congr rfl fun v _ => h v
  rw [hsum]
  simp [mul_comm]

/-- The edge boundary `∂(U)` of a vertex subset `U ⊆ V`: all edges with exactly one endpoint
in `U`. -/
def UrqGraph.edgeBoundary (G : UrqGraph) (U : Finset (Fin G.numV)) : Finset (Fin G.numE) :=
  Finset.univ.filter fun e =>
    ((G.endpoints e).1 ∈ U ∧ (G.endpoints e).2 ∉ U) ∨
      ((G.endpoints e).1 ∉ U ∧ (G.endpoints e).2 ∈ U)

/-- Membership characterization for `UrqGraph.edgeBoundary`. -/
@[simp]
theorem UrqGraph.mem_edgeBoundary (G : UrqGraph) (U : Finset (Fin G.numV)) (e : Fin G.numE) :
    e ∈ G.edgeBoundary U ↔
      ((G.endpoints e).1 ∈ U ∧ (G.endpoints e).2 ∉ U) ∨
        ((G.endpoints e).1 ∉ U ∧ (G.endpoints e).2 ∈ U) := by
  simp [UrqGraph.edgeBoundary]

/-- The empty vertex set has empty edge boundary. -/
@[simp]
theorem UrqGraph.edgeBoundary_empty (G : UrqGraph) : G.edgeBoundary ∅ = ∅ := by
  ext e
  simp

/-- The full vertex set `V` has empty edge boundary. -/
@[simp]
theorem UrqGraph.edgeBoundary_univ (G : UrqGraph) : G.edgeBoundary Finset.univ = ∅ := by
  ext e
  simp

/-- Complement symmetry of edge boundaries: `∂(Uᶜ) = ∂(U)`. -/
theorem UrqGraph.edgeBoundary_compl (G : UrqGraph) (U : Finset (Fin G.numV)) :
    G.edgeBoundary Uᶜ = G.edgeBoundary U := by
  ext e
  simp only [UrqGraph.mem_edgeBoundary, Finset.mem_compl]
  tauto

/-- The edge boundary of a singleton `{v}` is precisely `G.incEdges v`. -/
theorem UrqGraph.edgeBoundary_singleton (G : UrqGraph) (v : Fin G.numV) :
    G.edgeBoundary {v} = G.incEdges v := by
  ext e
  simp only [UrqGraph.mem_edgeBoundary, Finset.mem_singleton, UrqGraph.mem_incEdges]
  have hne := G.no_loop e
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl ⟨h1, fun h2 => hne (h1.trans h2.symm)⟩
    · exact Or.inr ⟨fun h1 => hne (h1.trans h2.symm), h2⟩

/-! ## Section 3: Vertex Parity Charges, Explicit Tseitin CNF, & Handshaking Unsatisfiability -/

/-- A Boolean/mod-2 assignment to the `m` edge variables. -/
abbrev EdgeAssign (m : ℕ) := Fin m → ZMod 2

/-- A mod-2 vertex charge function `σ : V → ZMod 2`. -/
abbrev VertexCharge (n : ℕ) := Fin n → ZMod 2

/-- Total parity charge `∑_{v ∈ V} σ(v)` in `ZMod 2`. -/
def totalCharge (G : UrqGraph) (σ : VertexCharge G.numV) : ZMod 2 :=
  ∑ v : Fin G.numV, σ v

/-- Predicate asserting that the graph charge `σ` is odd (`∑_{v ∈ V} σ(v) = 1`). -/
def IsOddCharge (G : UrqGraph) (σ : VertexCharge G.numV) : Prop :=
  totalCharge G σ = 1

/-- Parity sum `∑_{e ∈ incEdges v} α(e)` of assignment `α` at vertex `v`. -/
def vertexParity (G : UrqGraph) (α : EdgeAssign G.numE) (v : Fin G.numV) : ZMod 2 :=
  ∑ e ∈ G.incEdges v, α e

/-- `vertexParity` is additive in the edge assignment over `ZMod 2`. -/
theorem vertexParity_add (G : UrqGraph) (α β : EdgeAssign G.numE) (v : Fin G.numV) :
    vertexParity G (α + β) v = vertexParity G α v + vertexParity G β v := by
  simp [vertexParity, Finset.sum_add_distrib]

/-- The all-zero edge assignment has parity `0` at every vertex. -/
@[simp]
theorem vertexParity_zero (G : UrqGraph) (v : Fin G.numV) :
    vertexParity G 0 v = 0 := by
  simp [vertexParity]

/-- Indicator assignment flipping a single edge `e₀` (value `1` at `e₀`, `0` elsewhere). -/
def singleEdgeAssign {m : ℕ} (e₀ : Fin m) : EdgeAssign m :=
  fun e => if e = e₀ then 1 else 0

/-- Flipping a single edge `e₀` toggles parity strictly at its two endpoints. -/
theorem vertexParity_singleEdge (G : UrqGraph) (e₀ : Fin G.numE) (v : Fin G.numV) :
    vertexParity G (singleEdgeAssign e₀) v =
      (if v = (G.endpoints e₀).1 then 1 else 0) + (if v = (G.endpoints e₀).2 then 1 else 0) := by
  have hne := G.no_loop e₀
  unfold vertexParity singleEdgeAssign
  by_cases h1 : v = (G.endpoints e₀).1
  · subst h1
    have hmem : e₀ ∈ G.incEdges (G.endpoints e₀).1 := by simp
    rw [Finset.sum_eq_single e₀ (fun e _ he => by simp [he]) (fun h => absurd hmem h)]
    simp [hne]
  · by_cases h2 : v = (G.endpoints e₀).2
    · subst h2
      have hmem : e₀ ∈ G.incEdges (G.endpoints e₀).2 := by simp
      rw [Finset.sum_eq_single e₀ (fun e _ he => by simp [he]) (fun h => absurd hmem h)]
      simp [h1]
    · have hnot : e₀ ∉ G.incEdges v := by
        simp [eq_comm, h1, h2]
      rw [Finset.sum_eq_zero]
      · simp [h1, h2]
      · intro e he
        have : e ≠ e₀ := fun h => hnot (h ▸ he)
        simp [this]

/-- Adding `singleEdgeAssign e₀` flips parity strictly at the two endpoints of `e₀`. -/
theorem vertexParity_flip_edge (G : UrqGraph) (α : EdgeAssign G.numE) (e₀ : Fin G.numE)
    (v : Fin G.numV) :
    vertexParity G (α + singleEdgeAssign e₀) v =
      vertexParity G α v +
        (if v = (G.endpoints e₀).1 then 1 else 0) +
        (if v = (G.endpoints e₀).2 then 1 else 0) := by
  rw [vertexParity_add, vertexParity_singleEdge, add_assoc]

/-- **Cut-Parity Identity:** for any vertex subset `U ⊆ V`, the mod-2 sum of vertex parities over
`U` equals the mod-2 sum of edge values crossing the edge boundary `∂(U)`. -/
theorem sum_vertexParity_eq_edgeBoundary (G : UrqGraph) (U : Finset (Fin G.numV))
    (α : EdgeAssign G.numE) :
    ∑ v ∈ U, vertexParity G α v = ∑ e ∈ G.edgeBoundary U, α e := by
  have h1 :
      ∑ v ∈ U, vertexParity G α v =
        ∑ v ∈ U, ∑ e : Fin G.numE, if G.incident v e then α e else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [vertexParity, UrqGraph.incEdges, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  have hinner : ∀ e : Fin G.numE,
      (∑ v ∈ U, if G.incident v e then α e else 0) =
        if e ∈ G.edgeBoundary U then α e else 0 := by
    intro e
    have hne := G.no_loop e
    set u := (G.endpoints e).1
    set w := (G.endpoints e).2
    have hsum :
        (∑ v ∈ U, if G.incident v e then α e else 0) =
          (if u ∈ U then α e else 0) + (if w ∈ U then α e else 0) := by
      have hfilt :
          (∑ v ∈ U, if G.incident v e then α e else 0) =
            ∑ v ∈ U.filter (fun v => G.incident v e), α e := by
        rw [Finset.sum_filter]
      rw [hfilt]
      by_cases hu : u ∈ U <;> by_cases hw : w ∈ U
      · have hs : U.filter (fun v => G.incident v e) = {u, w} := by
          ext v
          simp only [Finset.mem_filter, UrqGraph.incident, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hu, Or.inl rfl⟩
            · exact ⟨hw, Or.inr rfl⟩
        rw [hs, Finset.sum_pair hne]
        simp [hu, hw]
      · have hs : U.filter (fun v => G.incident v e) = {u} := by
          ext v
          simp only [Finset.mem_filter, UrqGraph.incident, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩
            · rfl
            · exact absurd hv hw
          · rintro rfl
            exact ⟨hu, Or.inl rfl⟩
        rw [hs, Finset.sum_singleton]
        simp [hu, hw]
      · have hs : U.filter (fun v => G.incident v e) = {w} := by
          ext v
          simp only [Finset.mem_filter, UrqGraph.incident, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩
            · exact absurd hv hu
            · rfl
          · rintro rfl
            exact ⟨hw, Or.inr rfl⟩
        rw [hs, Finset.sum_singleton]
        simp [hu, hw]
      · have hs : U.filter (fun v => G.incident v e) = ∅ := by
          ext v
          simp only [Finset.mem_filter, UrqGraph.incident, Finset.notMem_empty, iff_false, not_and]
          rintro hv (rfl | rfl)
          · exact hu hv
          · exact hw hv
        rw [hs, Finset.sum_empty]
        simp [hu, hw]
    rw [hsum]
    by_cases hu : u ∈ U <;> by_cases hw : w ∈ U <;>
      simp [hu, hw, u, w, zmod2_add_self]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Global Handshaking Parity Cancellation:** the mod-2 sum of vertex parities over all vertices
in `G` is identically `0`. -/
theorem sum_vertexParity_univ (G : UrqGraph) (α : EdgeAssign G.numE) :
    ∑ v : Fin G.numV, vertexParity G α v = 0 := by
  have h := sum_vertexParity_eq_edgeBoundary G Finset.univ α
  simpa using h

/-- A propositional literal `(var, val)` over `Fin m`, satisfied by `α` when `α var = val`. -/
structure Lit (m : ℕ) where
  -- Variable index in `Fin m`.
  var : Fin m
  -- Required value in `ZMod 2` (`0` = negative literal, `1` = positive literal).
  val : ZMod 2
deriving DecidableEq

instance (m : ℕ) : Fintype (Lit m) :=
  Fintype.ofEquiv (Fin m × ZMod 2)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun l => (l.var, l.val)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Exact cardinality of the literal space `Lit m` is `2 * m`. -/
theorem card_lit (m : ℕ) : Fintype.card (Lit m) = 2 * m := by
  let e : Lit m ≃ Fin m × ZMod 2 :=
    { toFun := fun l => (l.var, l.val)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]

/-- Negation of a literal: flips its required `ZMod 2` value. -/
def Lit.neg {m : ℕ} (l : Lit m) : Lit m :=
  ⟨l.var, l.val + 1⟩

/-- Negating a literal twice returns the original literal. -/
@[simp]
theorem Lit.neg_neg {m : ℕ} (l : Lit m) : l.neg.neg = l := by
  cases l with
  | mk v b => simp [Lit.neg, zmod2_add_one_add_one]

/-- A literal is never equal to its own negation. -/
theorem Lit.neg_ne_self {m : ℕ} (l : Lit m) : l.neg ≠ l := by
  intro h
  have hv := congrArg Lit.val h
  exact zmod2_add_one_ne l.val hv

/-- Semantics of a literal under an edge assignment `α`. -/
def Lit.eval {m : ℕ} (α : EdgeAssign m) (l : Lit m) : Prop :=
  α l.var = l.val

instance {m : ℕ} (α : EdgeAssign m) (l : Lit m) : Decidable (l.eval α) :=
  inferInstanceAs (Decidable (α l.var = l.val))

/-- A literal's negation holds under `α` iff the literal itself fails. -/
theorem Lit.eval_neg_iff {m : ℕ} (α : EdgeAssign m) (l : Lit m) :
    l.neg.eval α ↔ ¬ l.eval α := by
  simp only [Lit.eval, Lit.neg]
  exact (zmod2_ne_iff_eq_add_one (α l.var) l.val).symm

/-- A clause over `m` variables is a finite set of literals (disjunction). -/
abbrev Clause (m : ℕ) := Finset (Lit m)

/-- Semantics of a clause under an assignment `α`: satisfied iff at least one literal holds. -/
def Clause.eval {m : ℕ} (α : EdgeAssign m) (C : Clause m) : Prop :=
  ∃ l ∈ C, l.eval α

instance {m : ℕ} (α : EdgeAssign m) (C : Clause m) : Decidable (C.eval α) :=
  inferInstanceAs (Decidable (∃ l ∈ C, l.eval α))

/-- The empty clause is never satisfied. -/
@[simp]
theorem Clause.eval_empty {m : ℕ} (α : EdgeAssign m) : ¬ (∅ : Clause m).eval α := by
  simp [Clause.eval]

/-- Set of distinct edge variables appearing in a clause `C`. -/
def Clause.vars {m : ℕ} (C : Clause m) : Finset (Fin m) :=
  C.image Lit.var

/-- Width (number of literals) of a clause `C`. -/
def Clause.width {m : ℕ} (C : Clause m) : ℕ :=
  C.card

/-- The number of distinct variables in a clause is at most its width. -/
theorem Clause.card_vars_le_width {m : ℕ} (C : Clause m) : C.vars.card ≤ C.width :=
  Finset.card_image_le

/-- A clause's evaluation depends only on the variables in `C.vars`. -/
theorem Clause.eval_congr {m : ℕ} {C : Clause m} {α β : EdgeAssign m}
    (h : ∀ e ∈ C.vars, α e = β e) : C.eval α ↔ C.eval β := by
  constructor
  · rintro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    have hmem : l.var ∈ C.vars := Finset.mem_image.mpr ⟨l, hl, rfl⟩
    simpa [Lit.eval, h l.var hmem] using hev
  · rintro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    have hmem : l.var ∈ C.vars := Finset.mem_image.mpr ⟨l, hl, rfl⟩
    simpa [Lit.eval, h l.var hmem] using hev

/-- A CNF formula over `m` variables is a finite set of clauses (conjunction). -/
abbrev CNF (m : ℕ) := Finset (Clause m)

/-- Semantics of a CNF formula under an assignment `α`: every clause must be satisfied. -/
def CNF.eval {m : ℕ} (α : EdgeAssign m) (F : CNF m) : Prop :=
  ∀ C ∈ F, C.eval α

/-- Unsatisfiability of a CNF formula `F`. -/
def CNF.Unsat {m : ℕ} (F : CNF m) : Prop :=
  ∀ α : EdgeAssign m, ¬ F.eval α

/-- Clause forbidding a specific local assignment `β` on the incident edges of vertex `v`:
`⋁_{e ∈ incEdges v} (x_e ≠ β(e))`. -/
def localParityClause (G : UrqGraph) (v : Fin G.numV) (β : G.incEdges v → ZMod 2) :
    Clause G.numE :=
  Finset.univ.image fun e : G.incEdges v => ⟨e.1, β e + 1⟩

/-- Width of `localParityClause` is at most `G.degree v`. -/
theorem localParityClause_width_le (G : UrqGraph) (v : Fin G.numV) (β : G.incEdges v → ZMod 2) :
    (localParityClause G v β).width ≤ G.degree v := by
  calc
    (localParityClause G v β).width ≤ (Finset.univ : Finset (G.incEdges v)).card :=
      Finset.card_image_le
    _ = G.degree v := by simp [UrqGraph.degree]

/-- `localParityClause G v β` is satisfied by `α` iff `α` differs from `β` on at least one edge
incident to `v`. -/
theorem localParityClause_eval_iff (G : UrqGraph) (v : Fin G.numV) (β : G.incEdges v → ZMod 2)
    (α : EdgeAssign G.numE) :
    (localParityClause G v β).eval α ↔ ∃ e : G.incEdges v, α e.1 ≠ β e := by
  simp only [Clause.eval, localParityClause, Finset.mem_image, Finset.mem_univ, true_and,
    Lit.eval]
  constructor
  · rintro ⟨l, ⟨e, rfl⟩, h⟩
    exact ⟨e, (zmod2_ne_iff_eq_add_one (α e.1) (β e)).mpr h⟩
  · rintro ⟨e, h⟩
    exact ⟨⟨e.1, β e + 1⟩, ⟨e, rfl⟩, (zmod2_ne_iff_eq_add_one (α e.1) (β e)).mp h⟩

/-- The set of Tseitin CNF clauses encoding `vertexParity G α v = σ v` at vertex `v`. -/
def vertexTseitinClauses (G : UrqGraph) (σ : VertexCharge G.numV) (v : Fin G.numV) :
    CNF G.numE :=
  (Finset.univ.filter fun β : G.incEdges v → ZMod 2 => (∑ e : G.incEdges v, β e) ≠ σ v).image
    (localParityClause G v)

/-- `vertexTseitinClauses G σ v` is satisfied by `α` iff `vertexParity G α v = σ v`. -/
theorem vertexTseitinClauses_eval_iff (G : UrqGraph) (σ : VertexCharge G.numV) (v : Fin G.numV)
    (α : EdgeAssign G.numE) :
    (vertexTseitinClauses G σ v).eval α ↔ vertexParity G α v = σ v := by
  simp only [CNF.eval, vertexTseitinClauses, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro h
    by_contra hne
    let β : G.incEdges v → ZMod 2 := fun e => α e.1
    have hsum : (∑ e : G.incEdges v, β e) = vertexParity G α v := by
      exact Finset.sum_coe_sort (G.incEdges v) α
    have hβ : (∑ e : G.incEdges v, β e) ≠ σ v := hsum ▸ hne
    have hev := h (localParityClause G v β) ⟨β, hβ, rfl⟩
    rw [localParityClause_eval_iff] at hev
    obtain ⟨e, he⟩ := hev
    exact he rfl
  · intro h C hC
    obtain ⟨β, hβ, rfl⟩ := hC
    rw [localParityClause_eval_iff]
    by_contra hall
    push Not at hall
    have hsum : (∑ e : G.incEdges v, β e) = vertexParity G α v := by
      have : (∑ e : G.incEdges v, β e) = ∑ e : G.incEdges v, α e.1 :=
        Finset.sum_congr rfl fun e _ => (hall e).symm
      rw [this]
      exact Finset.sum_coe_sort (G.incEdges v) α
    exact hβ (hsum.trans h)

/-- Upper bound on the number of clauses emitted for a single vertex `v`: at most `2 ^ (d - 1)`
whenever `G.degree v ≤ d`. -/
theorem vertexTseitinClauses_card_le (G : UrqGraph) (σ : VertexCharge G.numV) (v : Fin G.numV)
    {d : ℕ} (hdeg : G.degree v ≤ d) :
    (vertexTseitinClauses G σ v).card ≤ 2 ^ (d - 1) := by
  by_cases hne : (G.incEdges v).Nonempty
  · calc
      (vertexTseitinClauses G σ v).card ≤
          (Finset.univ.filter fun β : G.incEdges v → ZMod 2 =>
            (∑ e : G.incEdges v, β e) ≠ σ v).card := Finset.card_image_le
      _ = 2 ^ (G.degree v - 1) := card_parity_ne_eq_two_pow_pred (G.incEdges v) hne (σ v)
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hdeg 1)
  · have hemp : G.incEdges v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    calc
      (vertexTseitinClauses G σ v).card ≤
          (Finset.univ.filter fun β : G.incEdges v → ZMod 2 =>
            (∑ e : G.incEdges v, β e) ≠ σ v).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (G.incEdges v → ZMod 2)).card := Finset.card_filter_le _ _
      _ = 1 := by simp [hemp]
      _ ≤ 2 ^ (d - 1) := Nat.one_le_two_pow

/-- The full **Tseitin CNF formula** `Tseitin(G, σ)` over `G.numE` edge variables. -/
def tseitinCNF (G : UrqGraph) (σ : VertexCharge G.numV) : CNF G.numE :=
  Finset.univ.biUnion (vertexTseitinClauses G σ)

/-- Exact semantic characterization of `tseitinCNF G σ`: satisfied by `α` iff every vertex `v`
meets its parity charge `vertexParity G α v = σ v`. -/
theorem tseitinCNF_eval_iff (G : UrqGraph) (σ : VertexCharge G.numV) (α : EdgeAssign G.numE) :
    (tseitinCNF G σ).eval α ↔ ∀ v : Fin G.numV, vertexParity G α v = σ v := by
  simp only [CNF.eval, tseitinCNF, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro h v
    rw [← vertexTseitinClauses_eval_iff]
    intro C hC
    exact h C ⟨v, hC⟩
  · intro h C ⟨v, hC⟩
    have hv := (vertexTseitinClauses_eval_iff G σ v α).mpr (h v)
    exact hv C hC

/-- Every clause of `tseitinCNF G σ` has width at most `d` when `G.IsBoundedDeg d`. -/
theorem tseitinCNF_clause_width_le {G : UrqGraph} {σ : VertexCharge G.numV} {d : ℕ}
    (hdeg : G.IsBoundedDeg d) {C : Clause G.numE} (hC : C ∈ tseitinCNF G σ) :
    C.width ≤ d := by
  simp only [tseitinCNF, Finset.mem_biUnion, Finset.mem_univ, true_and, vertexTseitinClauses,
    Finset.mem_image] at hC
  obtain ⟨v, β, _, rfl⟩ := hC
  exact (localParityClause_width_le G v β).trans (hdeg v)

/-- The total clause count of `tseitinCNF G σ` is at most `|V| · 2 ^ (d - 1)` when
`G.IsBoundedDeg d`. -/
theorem tseitinCNF_card_le {G : UrqGraph} {σ : VertexCharge G.numV} {d : ℕ}
    (hdeg : G.IsBoundedDeg d) :
    (tseitinCNF G σ).card ≤ G.numV * 2 ^ (d - 1) := by
  calc
    (tseitinCNF G σ).card ≤ ∑ v : Fin G.numV, (vertexTseitinClauses G σ v).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v : Fin G.numV, 2 ^ (d - 1) :=
      Finset.sum_le_sum fun v _ => vertexTseitinClauses_card_le G σ v (hdeg v)
    _ = G.numV * 2 ^ (d - 1) := by simp

/-- **Handshaking Unsatisfiability Theorem:** for every graph `G` and every odd vertex charge `σ`,
the Tseitin CNF `tseitinCNF G σ` is unsatisfiable. -/
theorem tseitin_unsat_of_odd_charge (G : UrqGraph) (σ : VertexCharge G.numV)
    (hodd : IsOddCharge G σ) :
    (tseitinCNF G σ).Unsat := by
  intro α hsat
  have hall := (tseitinCNF_eval_iff G σ α).mp hsat
  have h0 : ∑ v : Fin G.numV, σ v = 0 := by
    calc
      ∑ v : Fin G.numV, σ v = ∑ v : Fin G.numV, vertexParity G α v :=
        Finset.sum_congr rfl fun v _ => (hall v).symm
      _ = 0 := sum_vertexParity_univ G α
  have h1 : (0 : ZMod 2) = 1 := h0.symm.trans hodd
  exact absurd h1 (by decide)

/-! ## Section 4: Walks, Charge-Shifting Symmetry, & Critical Truth Assignments -/

/-- An undirected walk in `G` from vertex `u` to vertex `v`, represented explicitly as a sequence
of traversed edges with endpoint incidence proofs. -/
inductive EdgeWalk (G : UrqGraph) : Fin G.numV → Fin G.numV → Type where
  -- The empty walk from `v` to `v`.
  | nil (v : Fin G.numV) : EdgeWalk G v v
  -- Prepend an edge `e` connecting `u` and `w` to a walk from `w` to `v`.
  | cons {u w v : Fin G.numV} (e : Fin G.numE)
      (he : ((G.endpoints e).1 = u ∧ (G.endpoints e).2 = w) ∨
        ((G.endpoints e).1 = w ∧ (G.endpoints e).2 = u))
      (rest : EdgeWalk G w v) : EdgeWalk G u v

/-- Concatenation of two walks `u ⇝ w` and `w ⇝ v`. -/
def EdgeWalk.append {G : UrqGraph} {u w v : Fin G.numV} :
    EdgeWalk G u w → EdgeWalk G w v → EdgeWalk G u v
  | .nil _, q => q
  | .cons e he rest, q => .cons e he (rest.append q)

/-- Reversal of a walk `u ⇝ v` to a walk `v ⇝ u`. -/
def EdgeWalk.reverse {G : UrqGraph} {u v : Fin G.numV} :
    EdgeWalk G u v → EdgeWalk G v u
  | .nil v => .nil v
  | .cons e he rest =>
      rest.reverse.append (.cons e (he.elim Or.inr Or.inl) (.nil _))

/-- Predicate asserting that no edge traversed by walk `p` lies in the forbidden edge set `S`. -/
def EdgeWalk.Avoids {G : UrqGraph} {u v : Fin G.numV} (S : Finset (Fin G.numE)) :
    EdgeWalk G u v → Prop
  | .nil _ => True
  | .cons e _ rest => e ∉ S ∧ rest.Avoids S

/-- Concatenation preserves edge avoidance. -/
theorem EdgeWalk.Avoids.append {G : UrqGraph} {u w v : Fin G.numV} {S : Finset (Fin G.numE)}
    {p : EdgeWalk G u w} {q : EdgeWalk G w v} (hp : p.Avoids S) (hq : q.Avoids S) :
    (p.append q).Avoids S := by
  induction p with
  | nil _ => exact hq
  | cons e he rest ih => exact ⟨hp.1, ih hp.2 hq⟩

/-- Reversal preserves edge avoidance. -/
theorem EdgeWalk.Avoids.reverse {G : UrqGraph} {u v : Fin G.numV} {S : Finset (Fin G.numE)}
    {p : EdgeWalk G u v} (hp : p.Avoids S) : p.reverse.Avoids S := by
  induction p with
  | nil _ => trivial
  | cons e he rest ih => exact (ih hp.2).append ⟨hp.1, trivial⟩

/-- Mod-2 edge indicator of a walk `p`: sums `singleEdgeAssign e` over all edges traversed by `p`. -/
def EdgeWalk.indicator {G : UrqGraph} {u v : Fin G.numV} :
    EdgeWalk G u v → EdgeAssign G.numE
  | .nil _ => 0
  | .cons e _ rest => singleEdgeAssign e + rest.indicator

/-- If a walk `p` avoids `S`, its indicator vanishes on every edge in `S`. -/
theorem EdgeWalk.indicator_eq_zero_of_avoids {G : UrqGraph} {u v : Fin G.numV}
    {S : Finset (Fin G.numE)} {p : EdgeWalk G u v} (hp : p.Avoids S) {e : Fin G.numE}
    (he : e ∈ S) : p.indicator e = 0 := by
  induction p with
  | nil _ => rfl
  | cons e' _ rest ih =>
      have hne : e ≠ e' := fun h => hp.1 (h ▸ he)
      simp [EdgeWalk.indicator, singleEdgeAssign, hne, ih hp.2]

/-- **Connected-Component Charge-Shifting Symmetry Lemma:** flipping all edges along a walk
`p : EdgeWalk G u v` adds `1` to `vertexParity` at `u` and `v` (canceling if `u = v`) and leaves
every other vertex's parity completely unchanged. -/
theorem tseitin_flip_path_satisfies_except_endpoints {G : UrqGraph} {u v : Fin G.numV}
    (p : EdgeWalk G u v) (α : EdgeAssign G.numE) (x : Fin G.numV) :
    vertexParity G (α + p.indicator) x =
      vertexParity G α x + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  induction p generalizing α with
  | nil w =>
      simp only [EdgeWalk.indicator, add_zero]
      by_cases hx : x = w <;> simp [hx, add_assoc, zmod2_add_self]
  | @cons u' w' v' e he rest ih =>
      have hassoc : α + (singleEdgeAssign e + rest.indicator) =
          (α + singleEdgeAssign e) + rest.indicator := by
        ext e'; simp [add_assoc]
      rw [EdgeWalk.indicator, hassoc, ih (α + singleEdgeAssign e), vertexParity_flip_edge]
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        have htwo : (2 : ZMod 2) = 0 := rfl
        by_cases hxu : x = u' <;> by_cases hxw : x = w' <;> by_cases hxv : x = v' <;>
          simp [hxu, hxw, hxv] <;> ring_nf <;> simp [htwo]
      · rw [h1, h2]
        have htwo : (2 : ZMod 2) = 0 := rfl
        by_cases hxu : x = u' <;> by_cases hxw : x = w' <;> by_cases hxv : x = v' <;>
          simp [hxu, hxw, hxv] <;> ring_nf <;> simp [htwo]

/-- Graph connectivity: every pair of vertices is joined by a walk. -/
def UrqGraph.IsConnected (G : UrqGraph) : Prop :=
  ∀ u v : Fin G.numV, Nonempty (EdgeWalk G u v)

/-- A graph in which every nonempty proper vertex subset has nonempty edge boundary is connected. -/
theorem UrqGraph.isConnected_of_pos_edgeBoundary (G : UrqGraph)
    (h : ∀ U : Finset (Fin G.numV), U.Nonempty → U ≠ Finset.univ → (G.edgeBoundary U).Nonempty) :
    G.IsConnected := by
  classical
  intro u v
  let U : Finset (Fin G.numV) := Finset.univ.filter fun w => Nonempty (EdgeWalk G u w)
  have hu : u ∈ U := by
    simp [U]
    exact ⟨.nil u⟩
  have hne : U.Nonempty := ⟨u, hu⟩
  by_contra hnot
  have hvnot : v ∉ U := by
    simp [U, hnot]
  have hproper : U ≠ Finset.univ := fun heq => hvnot (heq ▸ Finset.mem_univ v)
  obtain ⟨e, he⟩ := h U hne hproper
  rw [UrqGraph.mem_edgeBoundary] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨p⟩ := h1
    exact h2 ⟨p.append (.cons e (Or.inl ⟨rfl, rfl⟩) (.nil _))⟩
  · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨p⟩ := h2
    exact h1 ⟨p.append (.cons e (Or.inr ⟨rfl, rfl⟩) (.nil _))⟩

/-- **Even-Charge Satisfiability on Connected Graphs:** if `G` is connected and `totalCharge G σ = 0`,
then `tseitinCNF G σ` is satisfiable. -/
theorem tseitin_sat_of_connected_even_charge (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (heven : totalCharge G σ = 0) :
    ∃ α : EdgeAssign G.numE, (tseitinCNF G σ).eval α := by
  -- Induct on the number of vertices with `σ v = 1`.
  suffices hgen : ∀ k : ℕ, ∀ τ : VertexCharge G.numV,
      totalCharge G τ = 0 →
      (Finset.univ.filter fun v : Fin G.numV => τ v = 1).card = k →
      ∃ α : EdgeAssign G.numE, ∀ v : Fin G.numV, vertexParity G α v = τ v by
    obtain ⟨α, hα⟩ := hgen _ σ heven rfl
    exact ⟨α, (tseitinCNF_eval_iff G σ α).mpr hα⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro τ htot hcard
    set S := Finset.univ.filter fun v : Fin G.numV => τ v = 1
    by_cases hS : S = ∅
    · refine ⟨0, fun v => ?_⟩
      simp only [vertexParity_zero]
      rcases zmod2_eq_zero_or_one (τ v) with h0 | h1
      · exact h0.symm
      · exfalso
        have hv : v ∈ S := by simp [S, h1]
        rw [hS] at hv
        exact Finset.notMem_empty v hv
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hτu : τ u = 1 := (Finset.mem_filter.mp hu).2
      have hcard_ge2 : ∃ w ∈ S, w ≠ u := by
        by_contra hno
        push Not at hno
        have hSeq : S = {u} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx => hno x hx, fun hxu => hxu ▸ hu⟩
        have hsum1 : totalCharge G τ = 1 := by
          unfold totalCharge
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [hSeq, Finset.sum_singleton, hτu]
          · intro x _ hx
            rcases zmod2_eq_zero_or_one (τ x) with h0 | h1
            · exact h0
            · exact absurd (by simp [S, h1]) hx
        have : (0 : ZMod 2) = 1 := htot.symm.trans hsum1
        exact absurd this (by decide)
      obtain ⟨w, hw, hwu⟩ := hcard_ge2
      have hτw : τ w = 1 := (Finset.mem_filter.mp hw).2
      let τ' : VertexCharge G.numV :=
        fun x => τ x + (if x = u then 1 else 0) + (if x = w then 1 else 0)
      have htot' : totalCharge G τ' = 0 := by
        unfold totalCharge
        simp only [τ', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [show ∑ x : Fin G.numV, τ x = 0 from htot]
        decide
      let S' := Finset.univ.filter fun v : Fin G.numV => τ' v = 1
      have hS'_eq : S' = (S.erase u).erase w := by
        ext x
        simp only [S', S, τ', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hxu : x = u
        · subst hxu
          have hne : x ≠ w := hwu.symm
          simp [hne, hτu, zmod2_add_self]
        · by_cases hxw : x = w
          · subst hxw
            simp [hwu, hτw, zmod2_add_self]
          · simp [hxu, hxw]
      have hw_in : w ∈ S.erase u := Finset.mem_erase.mpr ⟨hwu, hw⟩
      have hcard' : S'.card < k := by
        rw [← hcard, hS'_eq, Finset.card_erase_of_mem hw_in, Finset.card_erase_of_mem hu]
        have hpos : 2 ≤ S.card := by
          have : ({u, w} : Finset (Fin G.numV)) ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu
            · rw [Finset.mem_singleton.mp hx']; exact hw
          calc
            2 = ({u, w} : Finset (Fin G.numV)).card := (Finset.card_pair hwu.symm).symm
            _ ≤ S.card := Finset.card_le_card this
        omega
      obtain ⟨α', hα'⟩ := ih S'.card hcard' τ' htot' rfl
      obtain ⟨p⟩ := hconn u w
      refine ⟨α' + p.indicator, fun x => ?_⟩
      rw [tseitin_flip_path_satisfies_except_endpoints, hα' x]
      simp only [τ']
      have htwo : (2 : ZMod 2) = 0 := rfl
      by_cases hxu : x = u <;> by_cases hxw : x = w <;>
        simp [hxu, hxw] <;> ring_nf <;> simp [htwo]

/-- **Urquhart's Critical Truth Assignment:** an edge assignment `α` is critical for vertex `v`
with respect to `(G, σ)` if it satisfies every vertex parity constraint except `v` itself. -/
def IsCriticalFor (G : UrqGraph) (σ : VertexCharge G.numV) (α : EdgeAssign G.numE)
    (v : Fin G.numV) : Prop :=
  (∀ w : Fin G.numV, w ≠ v → vertexParity G α w = σ w) ∧ vertexParity G α v ≠ σ v

/-- On an odd-charge graph, satisfying all vertices other than `v` automatically forces vertex
`v` to be violated. -/
theorem isCriticalFor_of_all_other (G : UrqGraph) (σ : VertexCharge G.numV)
    (hodd : IsOddCharge G σ) (α : EdgeAssign G.numE) (v : Fin G.numV)
    (hall : ∀ w : Fin G.numV, w ≠ v → vertexParity G α w = σ w) :
    IsCriticalFor G σ α v := by
  refine ⟨hall, fun hv => ?_⟩
  have hsat : (tseitinCNF G σ).eval α := (tseitinCNF_eval_iff G σ α).mpr fun w => by
    by_cases h : w = v
    · exact h ▸ hv
    · exact hall w h
  exact tseitin_unsat_of_odd_charge G σ hodd α hsat

/-- **Existence of Critical Truth Assignments:** on any connected odd-charge graph, every vertex
`v` admits a critical truth assignment violating strictly `v`. -/
theorem exists_critical_assignment (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ) (v : Fin G.numV) :
    ∃ α : EdgeAssign G.numE, IsCriticalFor G σ α v := by
  let σ' : VertexCharge G.numV := fun w => σ w + if w = v then 1 else 0
  have heven : totalCharge G σ' = 0 := by
    unfold totalCharge
    simp only [σ', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show ∑ w : Fin G.numV, σ w = 1 from hodd]
    decide
  obtain ⟨α, hα⟩ := tseitin_sat_of_connected_even_charge G hconn σ' heven
  have hall := (tseitinCNF_eval_iff G σ' α).mp hα
  refine ⟨α, isCriticalFor_of_all_other G σ hodd α v fun w hw => ?_⟩
  simpa [σ', hw] using hall w

/-- Flipping along any walk `p : EdgeWalk G u v` transforms a `u`-critical truth assignment into a
`v`-critical truth assignment. -/
theorem isCriticalFor_flip_walk {G : UrqGraph} {σ : VertexCharge G.numV}
    (hodd : IsOddCharge G σ) {α : EdgeAssign G.numE} {u v : Fin G.numV}
    (hcrit : IsCriticalFor G σ α u) (p : EdgeWalk G u v) :
    IsCriticalFor G σ (α + p.indicator) v := by
  refine isCriticalFor_of_all_other G σ hodd (α + p.indicator) v fun w hw => ?_
  rw [tseitin_flip_path_satisfies_except_endpoints]
  by_cases hwu : w = u
  · subst hwu
    have hneq := (zmod2_ne_iff_eq_add_one (vertexParity G α w) (σ w)).mp hcrit.2
    simp [hw, hneq, zmod2_add_one_add_one]
  · simp [hw, hwu, hcrit.1 w hwu]

/-! ## Section 5: Urquhart's Expansion Parameter `e(G)` & Edge-Expansion -/

/-- A vertex subset `U ⊆ V` is balanced in Urquhart's sense if `|V|/3 ≤ |U| ≤ 2|V|/3`. -/
def IsBalancedSubset (G : UrqGraph) (U : Finset (Fin G.numV)) : Prop :=
  G.numV / 3 ≤ U.card ∧ U.card ≤ 2 * G.numV / 3

/-- A vertex subset `U ⊆ V` is strictly balanced if `|V|/3 < |U| ≤ 2 * (|V|/3)`. Every strictly
balanced subset is balanced and satisfies `|V| ≤ 3 * min(|U|, |V| - |U|)`. -/
def IsStrictlyBalancedSubset (G : UrqGraph) (U : Finset (Fin G.numV)) : Prop :=
  G.numV / 3 < U.card ∧ U.card ≤ 2 * (G.numV / 3)

/-- Every strictly balanced subset is balanced. -/
theorem IsStrictlyBalancedSubset.isBalanced {G : UrqGraph} {U : Finset (Fin G.numV)}
    (h : IsStrictlyBalancedSubset G U) : IsBalancedSubset G U := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, ?_⟩
  have h3 : 2 * (G.numV / 3) ≤ 2 * G.numV / 3 := by omega
  omega

/-- Every strictly balanced subset satisfies `G.numV ≤ 3 * U.card` and
`G.numV ≤ 3 * (G.numV - U.card)`. -/
theorem IsStrictlyBalancedSubset.three_mul_min_ge {G : UrqGraph} {U : Finset (Fin G.numV)}
    (h : IsStrictlyBalancedSubset G U) :
    G.numV ≤ 3 * U.card ∧ G.numV ≤ 3 * (G.numV - U.card) := by
  obtain ⟨h1, h2⟩ := h
  have hle : U.card ≤ G.numV := by
    simpa using Finset.card_le_univ U
  omega

/-- Linear `α`-edge-expansion: every vertex subset `U` of size at most `|V|/2` has edge boundary
at least `α · |U|`. -/
def HasEdgeExpansion (G : UrqGraph) (α : ℝ) : Prop :=
  ∀ U : Finset (Fin G.numV), 2 * U.card ≤ G.numV →
    α * (U.card : ℝ) ≤ ((G.edgeBoundary U).card : ℝ)

/-- **Urquhart's Expansion Parameter `e(G)`:** the minimum edge-boundary size `|∂(U)|` over all
balanced subsets `U ⊆ V` (`|V|/3 ≤ |U| ≤ 2|V|/3`), or `0` if no balanced subset exists. -/
noncomputable def urquhartExpansion (G : UrqGraph) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ U : Finset (Fin G.numV),
      IsBalancedSubset G U ∧ (G.edgeBoundary U).card = k
    then Nat.find h else 0

/-- For every balanced subset `U`, `urquhartExpansion G ≤ |∂(U)|`. -/
theorem urquhartExpansion_le_boundary {G : UrqGraph} {U : Finset (Fin G.numV)}
    (hbal : IsBalancedSubset G U) :
    urquhartExpansion G ≤ (G.edgeBoundary U).card := by
  classical
  have hex : ∃ k : ℕ, ∃ U' : Finset (Fin G.numV),
      IsBalancedSubset G U' ∧ (G.edgeBoundary U').card = k :=
    ⟨(G.edgeBoundary U).card, U, hbal, rfl⟩
  dsimp only [urquhartExpansion]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨U, hbal, rfl⟩

/-- When `3 ≤ G.numV`, a balanced subset always exists, so `urquhartExpansion G` is attained by some
balanced subset `U`. -/
theorem exists_balanced_attaining_urquhartExpansion {G : UrqGraph} (hn : 3 ≤ G.numV) :
    ∃ U : Finset (Fin G.numV),
      IsBalancedSubset G U ∧ (G.edgeBoundary U).card = urquhartExpansion G := by
  classical
  have hle : G.numV / 3 ≤ (Finset.univ : Finset (Fin G.numV)).card := by
    simp; omega
  obtain ⟨U₀, _, hU₀card⟩ := Finset.exists_subset_card_eq hle
  have hbal₀ : IsBalancedSubset G U₀ := ⟨by omega, by omega⟩
  have hex : ∃ k : ℕ, ∃ U' : Finset (Fin G.numV),
      IsBalancedSubset G U' ∧ (G.edgeBoundary U').card = k :=
    ⟨(G.edgeBoundary U₀).card, U₀, hbal₀, rfl⟩
  have hdef : urquhartExpansion G = Nat.find hex := by
    dsimp only [urquhartExpansion]
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  exact Nat.find_spec hex

/-- On an `α`-edge-expander (`0 ≤ α`), every balanced subset `U` satisfies
`α * (|V| / 3 : ℕ) ≤ |∂(U)|`. -/
theorem boundary_ge_of_balanced_and_edgeExpansion {G : UrqGraph} {α : ℝ}
    (hα : 0 ≤ α) (hexp : HasEdgeExpansion G α) {U : Finset (Fin G.numV)}
    (hbal : IsBalancedSubset G U) :
    α * ((G.numV / 3 : ℕ) : ℝ) ≤ ((G.edgeBoundary U).card : ℝ) := by
  obtain ⟨hbal1, hbal2⟩ := hbal
  by_cases hhalf : 2 * U.card ≤ G.numV
  · have h1 := hexp U hhalf
    have h2 : ((G.numV / 3 : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hbal1
    nlinarith
  · have hcompl_card : Uᶜ.card = G.numV - U.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hle : U.card ≤ G.numV := by
      simpa using Finset.card_le_univ U
    have hhalf' : 2 * Uᶜ.card ≤ G.numV := by omega
    have hge : G.numV / 3 ≤ Uᶜ.card := by omega
    have h1 := hexp Uᶜ hhalf'
    rw [G.edgeBoundary_compl] at h1
    have h2 : ((G.numV / 3 : ℕ) : ℝ) ≤ (Uᶜ.card : ℝ) := by exact_mod_cast hge
    nlinarith

/-- On an `α`-edge-expander (`0 ≤ α`), every strictly balanced subset `U` satisfies the exact real
bound `α * |V| / 3 ≤ |∂(U)|` (with no integer-division floor loss). -/
theorem boundary_ge_of_strictlyBalanced_and_edgeExpansion {G : UrqGraph} {α : ℝ}
    (hα : 0 ≤ α) (hexp : HasEdgeExpansion G α) {U : Finset (Fin G.numV)}
    (hbal : IsStrictlyBalancedSubset G U) :
    α * (G.numV : ℝ) / 3 ≤ ((G.edgeBoundary U).card : ℝ) := by
  have hmin := hbal.three_mul_min_ge
  by_cases hhalf : 2 * U.card ≤ G.numV
  · have h1 := hexp U hhalf
    have h2 : (G.numV : ℝ) ≤ 3 * (U.card : ℝ) := by exact_mod_cast hmin.1
    nlinarith
  · have hcompl_card : Uᶜ.card = G.numV - U.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hle : U.card ≤ G.numV := by
      simpa using Finset.card_le_univ U
    have hhalf' : 2 * Uᶜ.card ≤ G.numV := by omega
    have h1 := hexp Uᶜ hhalf'
    rw [G.edgeBoundary_compl] at h1
    have h2 : (G.numV : ℝ) ≤ 3 * (Uᶜ.card : ℝ) := by
      rw [hcompl_card]
      exact_mod_cast hmin.2
    nlinarith

/-- **No Small Balanced Edge Separator:** every `m`-vertex graph (`3 ≤ m`) with linear
edge-expansion `α ≥ 0` satisfies `α * (m / 3 : ℕ) ≤ urquhartExpansion G`, so no balanced vertex
partition can be separated by fewer than `α * (m / 3)` edges. -/
theorem no_small_balanced_edge_separator {G : UrqGraph} {α : ℝ}
    (hn : 3 ≤ G.numV) (hα : 0 ≤ α) (hexp : HasEdgeExpansion G α) :
    α * ((G.numV / 3 : ℕ) : ℝ) ≤ (urquhartExpansion G : ℝ) := by
  obtain ⟨U, hbal, heq⟩ := exists_balanced_attaining_urquhartExpansion hn
  rw [← heq]
  exact boundary_ge_of_balanced_and_edgeExpansion hα hexp hbal

end PNP.Urquhart87ExpanderTseitinCore
