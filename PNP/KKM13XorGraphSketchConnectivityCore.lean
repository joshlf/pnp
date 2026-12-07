/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `𝔽₂`-Linear (`⊕`) Graph Sketching for Dynamic Connectivity (Kapron–King–Mountjoy 2013)

This module formalizes the algebraic core of the randomized worst-case polylogarithmic dynamic
connectivity structure of Bruce M. Kapron, Valerie King, and Ben Mountjoy (*Dynamic Graph
Connectivity in Polylogarithmic Worst Case Time*, *SODA 2013*,
`doi:10.1137/1.9781611973105.81`), built on the linear graph sketches of Kook Jin Ahn, Sudipto
Guha, and Andrew McGregor (*Analyzing Graph Structure via Linear Measurements*, *SODA 2012*,
`doi:10.1137/1.9781611973099.40`).

## Contents

1. **Boundary identity (Section 1).** For a loopless edge-labelled multigraph, the `𝔽₂`-sum of
   the incidence vectors of a vertex set `S` is the indicator of its edge boundary
   (`sum_incVec_eq_boundary`); hence every `⊕`-linear sketch of a supernode is the XOR of the
   node sketches (`linear_sketch_of_supernode`), and insertions and deletions are the same XOR
   update (`incVec_insert`, `incVec_erase`).
2. **The simple-graph / unique-identifier precondition (Section 2).** When parallel edges share
   a sketch slot, the identity only holds modulo `2` per slot (`sum_slotVec_eq`); it is restored
   exactly when the slot key is injective on the present edges
   (`slot_sketch_zero_iff_of_injOn`). The doubled-bridge multigraph is a counterexample without
   the precondition: two parallel crossing edges cancel, `e ⊕ e = 0`
   (`parallel_edge_erasure_counterexample`).
3. **Component test and Borůvka progress (Section 3).** The XOR of incidence vectors vanishes
   exactly on unions of connected components (`xor_incVec_zero_iff_component_union`), each
   round at least halves the number of active supernodes (`boruvka_halving`), and `O(log n)`
   rounds suffice (`boruvka_rounds`).
4. **Sampling (Section 4).** One-sparse recovery over `𝔽₂` (`one_sparse_recovery`), sub-sampled
   supernode sketches (`sum_nodeSketch_eq`, `kkm13_sampled_recovery`), the ghost-edge false
   positive that motivates per-sketch verification (`ghost_edge_false_positive`), the
   bitwise-OR leak (`orSupport_eq_boundary_union_internal`, `k4_or_leak`), and the
   adaptive-adversary sketch-reuse failure (`adaptive_reuse_failure`).

## Honest Scope Notes

- **What is proved.** The linear-algebraic identities, the precondition and its necessity, the
  combinatorial progress of Borůvka rounds, and exact recovery when a sample isolates one
  boundary edge.
- **What is not proved.** The probabilistic analysis (constant isolation probability of the
  geometric sampling levels, the union bound over rounds, and the error probability of the
  verification hash) and the worst-case `O(polylog n)` time bound are not mechanized; a single
  concrete isolation count is given in `oblivious_isolation_count`.
- **Adversary model.** The guarantee of the paper is against oblivious update sequences;
  `adaptive_reuse_failure` records why a sketch cannot be reused against an adaptive adversary.

## Prior-Art Credit

`google-deepmind/formal-papers` (`PaperLib/Computability/Complexity/L0Sampler/`) formalizes an
`ℓ₀`-sampler over prime fields `𝔽_p`, and its
`PaperLib/Computability/QueryComplexity/CellProbe.lean` a cell-probe model; this module treats
the `𝔽₂` graph-sketching identities and duplicates neither.
-/

set_option autoImplicit false

namespace PNP.KKM13XorGraphSketchConnectivityCore

open scoped BigOperators

/-! ## Section 1: Edge-Labelled Multigraphs and `𝔽₂` Incidence Vectors -/

/-- `𝔽₂` incidence vector of vertex `v` in the edge-labelled multigraph with edge identifiers
`E`, whose edge `i` joins `src i` and `dst i`: coordinate `i` is `1` exactly when `i` is a
present edge touching `v`. -/
def incVec {V ι : Type} [DecidableEq V] [DecidableEq ι] (E : Finset ι) (src dst : ι → V)
    (v : V) : ι → ZMod 2 :=
  fun i => if i ∈ E ∧ (src i = v ∨ dst i = v) then 1 else 0

/-- Edge boundary `∂S`: the present edges with exactly one endpoint in `S`. -/
def boundary {V ι : Type} [DecidableEq V] (E : Finset ι) (src dst : ι → V) (S : Finset V) :
    Finset ι :=
  E.filter fun i => (src i ∈ S ∧ dst i ∉ S) ∨ (src i ∉ S ∧ dst i ∈ S)

/-- Membership in the edge boundary. -/
theorem mem_boundary {V ι : Type} [DecidableEq V] {E : Finset ι} {src dst : ι → V}
    {S : Finset V} {i : ι} :
    i ∈ boundary E src dst S ↔
      i ∈ E ∧ ((src i ∈ S ∧ dst i ∉ S) ∨ (src i ∉ S ∧ dst i ∈ S)) :=
  Finset.mem_filter

/-- **Boundary identity `⨁_{v ∈ S} inc(v) = 𝟙_{∂S}`.** In a loopless edge-labelled multigraph
(every edge has its own identifier), the `𝔽₂`-sum of the incidence vectors of the vertices of
`S` is the indicator vector of the edge boundary of `S`: edges inside `S` are counted twice and
cancel, edges outside `S` are never counted. -/
theorem sum_incVec_eq_boundary {V ι : Type} [DecidableEq V] [DecidableEq ι] (E : Finset ι)
    (src dst : ι → V) (hloop : ∀ i ∈ E, src i ≠ dst i) (S : Finset V) (i : ι) :
    ∑ v ∈ S, incVec E src dst v i = if i ∈ boundary E src dst S then 1 else 0 := by
  unfold incVec
  by_cases hi : i ∈ E
  · have hne := hloop i hi
    have hsplit : ∀ v, (if i ∈ E ∧ (src i = v ∨ dst i = v) then (1 : ZMod 2) else 0) =
        (if src i = v then 1 else 0) + (if dst i = v then 1 else 0) := by
      intro v
      by_cases h1 : src i = v
      · have h2 : dst i ≠ v := fun h2 => hne (h1.trans h2.symm)
        simp [hi, h1, h2]
      · by_cases h2 : dst i = v
        · simp [hi, h1, h2]
        · simp [hi, h1, h2]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases hs : src i ∈ S
    · by_cases hd : dst i ∈ S
      · have hb : i ∉ boundary E src dst S := fun h => by
          rcases (mem_boundary.mp h).2 with ⟨_, h2⟩ | ⟨h2, _⟩
          · exact h2 hd
          · exact h2 hs
        simp [hs, hd, hb, h11]
      · have hb : i ∈ boundary E src dst S := mem_boundary.mpr ⟨hi, Or.inl ⟨hs, hd⟩⟩
        simp [hs, hd, hb]
    · by_cases hd : dst i ∈ S
      · have hb : i ∈ boundary E src dst S := mem_boundary.mpr ⟨hi, Or.inr ⟨hs, hd⟩⟩
        simp [hs, hd, hb]
      · have hb : i ∉ boundary E src dst S := fun h => by
          rcases (mem_boundary.mp h).2 with ⟨h2, _⟩ | ⟨_, h2⟩
          · exact hs h2
          · exact hd h2
        simp [hs, hd, hb]
  · have hb : i ∉ boundary E src dst S := fun h => hi (mem_boundary.mp h).1
    simp [hi, hb]

/-- Indicator vector of an edge set. -/
def indVec {ι : Type} [DecidableEq ι] (A : Finset ι) : ι → ZMod 2 :=
  fun i => if i ∈ A then 1 else 0

/-- Vector form of the boundary identity. -/
theorem sum_incVec_eq_indVec {V ι : Type} [DecidableEq V] [DecidableEq ι] (E : Finset ι)
    (src dst : ι → V) (hloop : ∀ i ∈ E, src i ≠ dst i) (S : Finset V) :
    ∑ v ∈ S, incVec E src dst v = indVec (boundary E src dst S) := by
  funext i
  rw [Finset.sum_apply]
  exact sum_incVec_eq_boundary E src dst hloop S i

/-- **Supernode sketches by linearity.** For every `⊕`-linear sketch (an additive map out of
`𝔽₂ ^ ι`), the sum of the node sketches of a vertex set `S` equals the sketch of the indicator
of its edge boundary: merging supernodes is a coordinate-wise XOR of their sketches. -/
theorem linear_sketch_of_supernode {V ι W : Type} [DecidableEq V] [DecidableEq ι]
    [AddCommMonoid W] (M : (ι → ZMod 2) →+ W) (E : Finset ι) (src dst : ι → V)
    (hloop : ∀ i ∈ E, src i ≠ dst i) (S : Finset V) :
    ∑ v ∈ S, M (incVec E src dst v) = M (indVec (boundary E src dst S)) := by
  rw [← map_sum, sum_incVec_eq_indVec E src dst hloop S]

/-- The update vector of edge `i` at vertex `v`: the unit vector `e_i` if `i` touches `v`. -/
def touchVec {V ι : Type} [DecidableEq V] [DecidableEq ι] (src dst : ι → V) (i : ι) (v : V) :
    ι → ZMod 2 :=
  fun j => if j = i ∧ (src i = v ∨ dst i = v) then 1 else 0

/-- **Insertions are XOR updates:** inserting an absent edge adds its update vector. -/
theorem incVec_insert {V ι : Type} [DecidableEq V] [DecidableEq ι] (E : Finset ι)
    (src dst : ι → V) (i : ι) (hi : i ∉ E) (v : V) :
    incVec (insert i E) src dst v = incVec E src dst v + touchVec src dst i v := by
  funext j
  unfold incVec touchVec
  by_cases hj : j = i
  · subst hj
    by_cases ht : src j = v ∨ dst j = v
    · simp [hi, ht]
    · simp [hi, ht]
  · simp [hj]

/-- **Deletions are the same XOR updates:** deleting a present edge adds the very same update
vector, since `1 + 1 = 0` over `𝔽₂`. Sketch maintenance is oblivious to the update type. -/
theorem incVec_erase {V ι : Type} [DecidableEq V] [DecidableEq ι] (E : Finset ι)
    (src dst : ι → V) (i : ι) (hi : i ∈ E) (v : V) :
    incVec (E.erase i) src dst v = incVec E src dst v + touchVec src dst i v := by
  funext j
  unfold incVec touchVec
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hj : j = i
  · subst hj
    by_cases ht : src j = v ∨ dst j = v
    · simp [hi, ht, h11]
    · simp [hi, ht]
  · simp [hj]

/-! ## Section 2: The Simple-Graph / Unique-Edge-Identifier Precondition -/

/-- **Slot sketch (identifier-free).** When edges are addressed by a slot key `key i` (for
instance the unordered endpoint pair) rather than by a unique identifier, the incidence vector
of `v` lives in `𝔽₂ ^ κ`: coordinate `k` is the parity of the present edges with key `k`
touching `v`. Parallel edges share a slot. -/
def slotVec {V ι κ : Type} [DecidableEq V] [DecidableEq κ] (E : Finset ι) (src dst : ι → V)
    (key : ι → κ) (v : V) : κ → ZMod 2 :=
  fun k => ∑ i ∈ E.filter (fun i => key i = k), if src i = v ∨ dst i = v then 1 else 0

/-- The slot sketch of a vertex set counts, in every slot, the parity of the boundary edges
with that key. -/
theorem sum_slotVec_eq {V ι κ : Type} [DecidableEq V] [DecidableEq ι] [DecidableEq κ]
    (E : Finset ι) (src dst : ι → V) (key : ι → κ) (hloop : ∀ i ∈ E, src i ≠ dst i)
    (S : Finset V) (k : κ) :
    ∑ v ∈ S, slotVec E src dst key v k =
      ∑ i ∈ E.filter (fun i => key i = k), if i ∈ boundary E src dst S then (1 : ZMod 2) else 0 :=
          by
  unfold slotVec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiE : i ∈ E := (Finset.mem_filter.mp hi).1
  have h := sum_incVec_eq_boundary E src dst hloop S i
  unfold incVec at h
  rw [← h]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [hiE]

/-- **Simple-graph precondition restores the boundary identity.** If the slot key is injective
on the present edges (no parallel edges, or unique edge identifiers), then the slot sketch of
`S` vanishes in every slot if and only if the edge boundary of `S` is empty. -/
theorem slot_sketch_zero_iff_of_injOn {V ι κ : Type} [DecidableEq V] [DecidableEq ι]
    [DecidableEq κ] (E : Finset ι) (src dst : ι → V) (key : ι → κ)
    (hloop : ∀ i ∈ E, src i ≠ dst i) (hinj : ∀ i ∈ E, ∀ j ∈ E, key i = key j → i = j)
    (S : Finset V) :
    (∀ k, ∑ v ∈ S, slotVec E src dst key v k = 0) ↔ boundary E src dst S = ∅ := by
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hiE : i ∈ E := (mem_boundary.mp hi).1
    have hk := h (key i)
    rw [sum_slotVec_eq E src dst key hloop S (key i), Finset.sum_eq_single i] at hk
    · simp [hi] at hk
    · intro j hj hji
      have hjE := (Finset.mem_filter.mp hj).1
      exact absurd (hinj j hjE i hiE (Finset.mem_filter.mp hj).2) hji
    · intro hni
      exact (hni (Finset.mem_filter.mpr ⟨hiE, rfl⟩)).elim
  · intro h k
    rw [sum_slotVec_eq E src dst key hloop S k]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [h]

/-- The doubled-bridge multigraph on four vertices: edges `0 : 0–1`, `1 : 2–3`, and two parallel
bridge edges `2, 3 : 1–2`. Source endpoints. -/
def bridgeSrc : Fin 4 → Fin 4 := ![0, 2, 1, 1]

/-- Destination endpoints of the doubled-bridge multigraph. -/
def bridgeDst : Fin 4 → Fin 4 := ![1, 3, 2, 2]

/-- Slot keys of the doubled-bridge multigraph: both bridge copies share slot `2`. -/
def bridgeKey : Fin 4 → Fin 3 := ![0, 1, 2, 2]

/-- **Parallel-edge erasure counterexample (`e ⊕ e = 0`).** In the doubled-bridge multigraph the
side `S = {0, 1}` has two crossing edges, yet its identifier-free slot sketch vanishes in every
slot: the two parallel copies of the bridge cancel, and a Borůvka step would wrongly declare `S`
a full connected component. With unique edge identifiers the sketch is nonzero. -/
theorem parallel_edge_erasure_counterexample :
    (boundary Finset.univ bridgeSrc bridgeDst ({0, 1} : Finset (Fin 4))).card = 2 ∧
    (∀ k : Fin 3,
      ∑ v ∈ ({0, 1} : Finset (Fin 4)), slotVec Finset.univ bridgeSrc bridgeDst bridgeKey v k = 0) ∧
    (∑ v ∈ ({0, 1} : Finset (Fin 4)), incVec Finset.univ bridgeSrc bridgeDst v) ≠ 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have h2 := congrFun h 2
  revert h2
  decide

/-! ## Section 3: Connectivity, Component Unions, and Borůvka Progress -/

/-- Adjacency in an edge-labelled multigraph. -/
def Adj {V ι : Type} (E : Finset ι) (src dst : ι → V) (u v : V) : Prop :=
  ∃ i ∈ E, (src i = u ∧ dst i = v) ∨ (src i = v ∧ dst i = u)

/-- Connectivity: the reflexive–transitive closure of adjacency. -/
def Conn {V ι : Type} (E : Finset ι) (src dst : ι → V) (u v : V) : Prop :=
  Relation.ReflTransGen (Adj E src dst) u v

/-- **An empty boundary means a union of components.** The edge boundary of `S` is empty if and
only if `S` is closed under connectivity. -/
theorem boundary_empty_iff_closed {V ι : Type} [DecidableEq V] (E : Finset ι)
    (src dst : ι → V) (S : Finset V) :
    boundary E src dst S = ∅ ↔ ∀ u ∈ S, ∀ v, Conn E src dst u v → v ∈ S := by
  constructor
  · intro h u hu v huv
    induction huv with
    | refl => exact hu
    | tail _ hbc ih =>
      obtain ⟨i, hi, hcase⟩ := hbc
      by_contra hc
      have hmem : i ∈ boundary E src dst S := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_boundary.mpr ⟨hi, Or.inl ⟨h1 ▸ ih, h2 ▸ hc⟩⟩
        · exact mem_boundary.mpr ⟨hi, Or.inr ⟨h1 ▸ hc, h2 ▸ ih⟩⟩
      rw [h] at hmem
      exact absurd hmem (Finset.notMem_empty i)
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨hiE, hcase⟩ := mem_boundary.mp hi
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (h _ h1 _ (Relation.ReflTransGen.single ⟨i, hiE, Or.inl ⟨rfl, rfl⟩⟩))
    · exact h1 (h _ h2 _ (Relation.ReflTransGen.single ⟨i, hiE, Or.inr ⟨rfl, rfl⟩⟩))

/-- **Component test by XOR.** In a loopless edge-labelled multigraph, the XOR of the incidence
vectors of `S` vanishes if and only if `S` is a union of connected components. This is the test
used by every Borůvka round on sketches. -/
theorem xor_incVec_zero_iff_component_union {V ι : Type} [DecidableEq V] [DecidableEq ι]
    (E : Finset ι) (src dst : ι → V) (hloop : ∀ i ∈ E, src i ≠ dst i) (S : Finset V) :
    (∑ v ∈ S, incVec E src dst v) = 0 ↔ ∀ u ∈ S, ∀ v, Conn E src dst u v → v ∈ S := by
  rw [← boundary_empty_iff_closed, sum_incVec_eq_indVec E src dst hloop S]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hi0 := congrFun h i
    simp [indVec, hi] at hi0
  · intro h
    funext i
    simp [indVec, h]

/-- A vertex set that separates two connected vertices has a nonempty boundary: the sketch of a
proper part of a component always exposes an outgoing edge. -/
theorem boundary_nonempty_of_separates {V ι : Type} [DecidableEq V] (E : Finset ι)
    (src dst : ι → V) (S : Finset V) {u v : V} (hu : u ∈ S) (hv : v ∉ S)
    (huv : Conn E src dst u v) : (boundary E src dst S).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  exact hv ((boundary_empty_iff_closed E src dst S).mp h u hu v huv)

/-- **Soundness of a recovered edge.** Every boundary edge of `S` is a present edge that joins
a vertex of `S` to a vertex outside `S` within one connected component, so merging along it
never joins distinct components. -/
theorem boundary_edge_sound {V ι : Type} [DecidableEq V] (E : Finset ι) (src dst : ι → V)
    (S : Finset V) {i : ι} (hi : i ∈ boundary E src dst S) :
    i ∈ E ∧ Conn E src dst (src i) (dst i) ∧
      ((src i ∈ S ∧ dst i ∉ S) ∨ (src i ∉ S ∧ dst i ∈ S)) :=
  ⟨(mem_boundary.mp hi).1,
   Relation.ReflTransGen.single ⟨i, (mem_boundary.mp hi).1, Or.inl ⟨rfl, rfl⟩⟩,
   (mem_boundary.mp hi).2⟩

/-- **Borůvka halving.** Let `X` be the active supernodes, let every active supernode `x` select
a partner `f x ≠ x` (the other side of a recovered outgoing edge), and let `r` be any merging
equivalence that identifies each `x` with `f x`. Then at most half as many supernodes remain. -/
theorem boruvka_halving {X : Type} [Fintype X] (r : Setoid X) [Fintype (Quotient r)]
    (f : X → X) (hne : ∀ x, f x ≠ x) (hrel : ∀ x, r.r x (f x)) :
    2 * Fintype.card (Quotient r) ≤ Fintype.card X := by
  classical
  have hfib : ∀ q : Quotient r,
      2 ≤ (Finset.univ.filter fun x : X => Quotient.mk r x = q).card := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hsub : ({x, f x} : Finset X) ⊆
        Finset.univ.filter fun y : X => Quotient.mk r y = Quotient.mk r x := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton] at hy'
        rw [hy']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Quotient.sound (hrel x)).symm⟩
    calc 2 = ({x, f x} : Finset X).card := (Finset.card_pair (hne x).symm).symm
      _ ≤ _ := Finset.card_le_card hsub
  calc 2 * Fintype.card (Quotient r) = ∑ _q : Quotient r, 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ q : Quotient r, (Finset.univ.filter fun x : X => Quotient.mk r x = q).card :=
        Finset.sum_le_sum fun q _ => hfib q
    _ = Fintype.card X := by
        rw [← Finset.card_univ (α := X)]
        exact (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)).symm

/-- Geometric decay of the number of active supernodes under repeated halving. -/
theorem halving_decay (a : ℕ → ℕ) (h : ∀ r, 2 * a (r + 1) ≤ a r) (r : ℕ) :
    a r * 2 ^ r ≤ a 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc a (r + 1) * 2 ^ (r + 1) = 2 * a (r + 1) * 2 ^ r := by ring
      _ ≤ a r * 2 ^ r := Nat.mul_le_mul_right _ (h r)
      _ ≤ a 0 := ih

/-- **`O(log n)` Borůvka rounds.** If the number of active supernodes at least halves in every
round, none is left after any number `r` of rounds with `a 0 < 2 ^ r`; in particular after
`⌊log₂ n⌋ + 1` rounds when `a 0 ≤ n`. -/
theorem boruvka_rounds (a : ℕ → ℕ) (h : ∀ r, 2 * a (r + 1) ≤ a r) (r : ℕ) (hr : a 0 < 2 ^ r) :
    a r = 0 := by
  by_contra hne
  have h1 := halving_decay a h r
  have h2 : 1 * 2 ^ r ≤ a r * 2 ^ r := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hne)
  omega

/-! ## Section 4: `𝔽₂` One-Sparse Recovery and Sub-Sampled Sketches -/

/-- XOR of the codewords (unique `m`-bit edge identifiers) of an edge set. -/
def xorCode {ι : Type} {m : ℕ} (code : ι → Fin m → ZMod 2) (A : Finset ι) : Fin m → ZMod 2 :=
  ∑ i ∈ A, code i

/-- **One-sparse recovery over `𝔽₂`.** If exactly one edge survives, the XOR of the surviving
codewords is that edge's codeword, and injectivity of the code decodes it uniquely. -/
theorem one_sparse_recovery {ι : Type} {m : ℕ} (code : ι → Fin m → ZMod 2)
    (hinj : Function.Injective code) (A : Finset ι) (hA : A.card = 1) :
    ∃ i ∈ A, xorCode code A = code i ∧ ∀ j, code j = xorCode code A → j = i := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA
  have hx : xorCode code {i} = code i := Finset.sum_singleton _ _
  exact ⟨i, Finset.mem_singleton_self i, hx, fun j hj => hinj (hj.trans hx)⟩

/-- Level-`R` node sketch: the XOR of the codewords of the sampled (`i ∈ R`) present edges
touching `v`, written coordinate-wise through the incidence vector. -/
def nodeSketch {V ι : Type} [DecidableEq V] [DecidableEq ι] {m : ℕ} (E : Finset ι)
    (src dst : ι → V) (code : ι → Fin m → ZMod 2) (R : Finset ι) (v : V) : Fin m → ZMod 2 :=
  fun t => ∑ i ∈ R, incVec E src dst v i * code i t

/-- **Sub-sampled supernode sketch.** The XOR of the level-`R` node sketches of `S` is the XOR
of the codewords of the sampled boundary edges `∂S ∩ R`. -/
theorem sum_nodeSketch_eq {V ι : Type} [DecidableEq V] [DecidableEq ι] {m : ℕ} (E : Finset ι)
    (src dst : ι → V) (hloop : ∀ i ∈ E, src i ≠ dst i) (code : ι → Fin m → ZMod 2)
    (R : Finset ι) (S : Finset V) :
    ∑ v ∈ S, nodeSketch E src dst code R v = xorCode code (boundary E src dst S ∩ R) := by
  funext t
  unfold nodeSketch xorCode
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_comm]
  have hstep : ∀ i ∈ R, (∑ v ∈ S, incVec E src dst v i * code i t) =
      if i ∈ boundary E src dst S then code i t else 0 := by
    intro i _
    rw [← Finset.sum_mul, sum_incVec_eq_boundary E src dst hloop S i]
    by_cases hb : i ∈ boundary E src dst S
    · simp [hb]
    · simp [hb]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_comm]

/-- **`ℓ₀`-sampling step of a Borůvka round.** If exactly one boundary edge of `S` is sampled,
the XOR of the level-`R` node sketches of `S` decodes to an outgoing edge of `S`. -/
theorem kkm13_sampled_recovery {V ι : Type} [DecidableEq V] [DecidableEq ι] {m : ℕ}
    (E : Finset ι) (src dst : ι → V) (hloop : ∀ i ∈ E, src i ≠ dst i)
    (code : ι → Fin m → ZMod 2) (hinj : Function.Injective code) (R : Finset ι)
    (S : Finset V) (hone : (boundary E src dst S ∩ R).card = 1) :
    ∃ i ∈ boundary E src dst S, i ∈ R ∧ ∑ v ∈ S, nodeSketch E src dst code R v = code i ∧
      ∀ j, code j = ∑ v ∈ S, nodeSketch E src dst code R v → j = i := by
  obtain ⟨i, hi, hx, huniq⟩ := one_sparse_recovery code hinj _ hone
  rw [← sum_nodeSketch_eq E src dst hloop code R S] at hx huniq
  exact ⟨i, (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2, hx, huniq⟩

/-- Codewords `100, 010, 001, 111` of four edges. -/
def ghostCode : Fin 4 → Fin 3 → ZMod 2 :=
  fun i t => if i.val = 3 then 1 else if i.val = t.val then 1 else 0

/-- **Ghost-edge false positive.** The XOR of the three codewords `100 ⊕ 010 ⊕ 001 = 111` is the
valid codeword of a fourth edge that is not in the set: "the sketch decodes to a valid
identifier" does not certify one-sparsity, which is why the sampler carries an extra
verification (parity / random hash) per sketch. -/
theorem ghost_edge_false_positive :
    xorCode ghostCode ({0, 1, 2} : Finset (Fin 4)) = ghostCode 3 ∧
    (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) ∧ Function.Injective ghostCode := by
  refine ⟨by decide, by decide, ?_⟩
  intro i j hij
  have h0 := congrFun hij 0
  have h1 := congrFun hij 1
  have h2 := congrFun hij 2
  revert h0 h1 h2
  revert i j
  decide

/-- Support of the bitwise-OR combination of the incidence vectors of `S`: every present edge
touching `S`. -/
def orSupport {V ι : Type} [DecidableEq V] (E : Finset ι) (src dst : ι → V) (S : Finset V) :
    Finset ι :=
  E.filter fun i => src i ∈ S ∨ dst i ∈ S

/-- **Bitwise-OR leak.** OR-combining incidence vectors never cancels: its support is the
boundary together with every internal edge of `S`. -/
theorem orSupport_eq_boundary_union_internal {V ι : Type} [DecidableEq V] [DecidableEq ι]
    (E : Finset ι) (src dst : ι → V) (S : Finset V) :
    orSupport E src dst S =
      boundary E src dst S ∪ E.filter (fun i => src i ∈ S ∧ dst i ∈ S) := by
  ext i
  simp only [orSupport, boundary, Finset.mem_filter, Finset.mem_union]
  tauto

/-- Source endpoints of the six edges of the complete graph `K₄`. -/
def k4Src : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- Destination endpoints of the six edges of the complete graph `K₄`. -/
def k4Dst : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- **`K₄` witness of the OR leak.** For `S = V(K₄)` the boundary is empty and the XOR of all
incidence vectors vanishes, while the OR combination retains all `6` internal edges. -/
theorem k4_or_leak :
    boundary Finset.univ k4Src k4Dst (Finset.univ : Finset (Fin 4)) = ∅ ∧
    (∑ v : Fin 4, incVec Finset.univ k4Src k4Dst v) = 0 ∧
    (orSupport Finset.univ k4Src k4Dst (Finset.univ : Finset (Fin 4))).card = 6 := by
  refine ⟨by decide, ?_, by decide⟩
  have hloop : ∀ i ∈ (Finset.univ : Finset (Fin 6)), k4Src i ≠ k4Dst i := by decide
  rw [sum_incVec_eq_indVec Finset.univ k4Src k4Dst hloop Finset.univ]
  funext i
  have hb : boundary Finset.univ k4Src k4Dst (Finset.univ : Finset (Fin 4)) = ∅ := by decide
  simp [indVec, hb]

/-- **Adaptive-adversary sketch-reuse failure.** Suppose a sketch with fixed sample `R` isolates
the single boundary edge `e₀` (`A ∩ R = {e₀}`) of a cut `A` with at least two edges, and the
answer `e₀` is revealed. An adaptive adversary deletes `e₀`: the cut `A \ {e₀}` is still
nonempty, but no edge of it is sampled, so the same sketch now reports an empty boundary. A
sketch therefore cannot be reused against updates that depend on its earlier answers; the
guarantee is for oblivious update sequences (fresh randomness per level). -/
theorem adaptive_reuse_failure {ι : Type} [DecidableEq ι] {m : ℕ} (code : ι → Fin m → ZMod 2)
    (A R : Finset ι) (e₀ : ι) (hsample : A ∩ R = {e₀}) (hA : 2 ≤ A.card) :
    (A.erase e₀).Nonempty ∧ A.erase e₀ ∩ R = ∅ ∧ xorCode code (A.erase e₀ ∩ R) = 0 := by
  have he₀ : e₀ ∈ A ∩ R := by
    rw [hsample]
    exact Finset.mem_singleton_self e₀
  have heA : e₀ ∈ A := (Finset.mem_inter.mp he₀).1
  have hempty : A.erase e₀ ∩ R = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨hne, hxA⟩ := Finset.mem_erase.mp hx1
    have hxs : x ∈ A ∩ R := Finset.mem_inter.mpr ⟨hxA, hx2⟩
    rw [hsample, Finset.mem_singleton] at hxs
    exact hne hxs
  refine ⟨?_, hempty, ?_⟩
  · rw [← Finset.card_pos, Finset.card_erase_of_mem heA]
    omega
  · rw [hempty]
    exact Finset.sum_empty

/-- **Oblivious contrast (concrete count).** Against a cut fixed in advance, a uniformly random
sample isolates a single edge with constant probability: for a `2`-edge cut inside a `3`-edge
universe, exactly `4` of the `8` samples `R` satisfy `|A ∩ R| = 1`. -/
theorem oblivious_isolation_count :
    ((Finset.univ : Finset (Fin 3)).powerset.filter
      fun R => (({0, 1} : Finset (Fin 3)) ∩ R).card = 1).card = 4 ∧
    (Finset.univ : Finset (Fin 3)).powerset.card = 8 := by
  decide

end PNP.KKM13XorGraphSketchConnectivityCore
