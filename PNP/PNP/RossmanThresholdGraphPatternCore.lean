/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedDepthFregeAndInterpolation
import PNP.MonotoneKWAndRazborovBarrier
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Threshold Erdős–Rényi Random Graphs, Janson's Inequality, & Rossman Pattern Potentials

This module builds the finite probabilistic and graph-pattern foundations for Benjamin Rossman's
average-case monotone circuit lower bound for `k`-Clique on Erdős–Rényi random graphs
(*FOCS 2010*, `doi:10.1109/focs.2010.26`; *SIAM J. Comput.* **43**(1):256–279, 2014,
`doi:10.1137/110839059`):

1. **Undirected Finite Graphs & `MonotoneCircuit (n * n)` Bridge (Section 1):**
   Defines undirected edges `UndirEdge n`, finite graphs `UGraph n := UndirEdge n → Bool`, the
   canonical symmetric embedding `graphToAssign : UGraph n → Assignment (n * n)`, and the
   decidable `k`-clique Boolean function `kCliqueBool n k`, proving exact equivalence with
   `PNP.MonotoneKWAndRazborovBarrier.hasClique` and `cliqueAssign`.

2. **Product Bernoulli Measure, Harris–FKG, & Janson's Extended Inequality (Section 2):**
   Defines exact finite product Bernoulli probabilities `bernoulliProb` and expectations
   `bernoulliExpect` over arbitrary `Fintype` coordinate sets, instantiates Erdős–Rényi random
   graphs `erProb n p` and `erExpect n p`, proves exact union coupling
   `G₁ ∪ G₂ ~ G(n, p₁ + p₂ - p₁ p₂)` and conditioning `Pr[H ⊆ G ∧ E(G)] = p^|H| · Pr[E(G ∪ H)]`,
   proves the Harris–FKG inequality for decreasing events on finite Boolean cubes, and proves
   both Janson's basic inequality and Janson's extended exponential inequality
   `Pr[∀ A ∈ F, ¬(A ⊆ G)] ≤ exp(-μ² / (2 (μ + Δ_off)))` via finite subsampling.

3. **Small/Medium/Large Graph Patterns, Balanced Density, & Threshold Potentials (Section 3):**
   Defines non-isolated vertex support `patternVerts H`, edge density `edgeDensity H`, maximum
   subgraph density `maxSubgraphDensity H` (proving `maxSubgraphDensity (cliqueEdges S) = (k-1)/2`
   for `k`-cliques), Rossman's threshold potential `thresholdPotential k H = v(H) - (2/(k-1)) e(H)`,
   and Rossman's small/medium/large pattern classification (`IsSmallPattern`, `IsMediumPattern`,
   `IsSmallOrMedium`). Proves downward closure of `IsSmallOrMedium`, the exact parabola bounds
   `thresholdPotential k H ≥ 4/3` for nonempty small patterns and
   `thresholdPotential k H ≥ (k + 1) / 4` for all medium patterns (`k ≥ 4`), and an explicit upper
   bound on the total number of small-or-medium patterns.

4. **Threshold `k`-Clique First/Second Moments & Planted-Clique Bridge (Section 4):**
   Computes the exact first moment `E[X_k] = C(n, k) p^{C(k, 2)}` and intersection-stratified
   second moment `E[X_k²]`, proves the Paley–Zygmund lower bound `Pr[X_k ≥ 1] ≥ E[X_k]² / E[X_k²]`,
   establishes `Θ(1)` clique-existence and clique-absence probabilities at the threshold
   `p = c · n^{-2/(k-1)}`, and proves the exact finite Cauchy–Schwarz planted-clique bridge
   relating false negatives on `G(n, p)` to false negatives on `G(n, p) ∪ K`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RossmanThresholdGraphPatternCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier

/-! ## Section 1: Undirected Graphs & `MonotoneCircuit (n * n)` Bridge -/

/-- An undirected edge on `Fin n`, represented canonically as an ordered pair `(u, v)` with `u < v`. -/
abbrev UndirEdge (n : Nat) := { e : Fin n × Fin n // e.1 < e.2 }

/-- Construct an `UndirEdge n` from two distinct vertices `u ≠ v` by sorting endpoints. -/
def mkUndirEdge {n : Nat} (u v : Fin n) (h : u ≠ v) : UndirEdge n :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩

/-- `mkUndirEdge` is symmetric in its two distinct endpoints. -/
theorem mkUndirEdge_symm {n : Nat} (u v : Fin n) (h : u ≠ v) :
    mkUndirEdge u v h = mkUndirEdge v u (Ne.symm h) := by
  unfold mkUndirEdge
  by_cases hlt : u < v
  · have hng : ¬ v < u := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hng]
  · have hvlt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)
    simp [hlt, hvlt]

/-- `mkUndirEdge` recovers an existing `UndirEdge` from its endpoints. -/
@[simp] theorem mkUndirEdge_endpoints {n : Nat} (e : UndirEdge n) :
    mkUndirEdge e.val.1 e.val.2 (ne_of_lt e.property) = e := by
  unfold mkUndirEdge
  simp [e.property]

/-- An undirected simple graph on `Fin n` as a Boolean indicator on `UndirEdge n`. -/
abbrev UGraph (n : Nat) := UndirEdge n → Bool

/-- Pointwise partial order on `UGraph n` (subgraph containment). -/
def graphLe {n : Nat} (G₁ G₂ : UGraph n) : Prop :=
  ∀ e : UndirEdge n, G₁ e = true → G₂ e = true

/-- Edgewise union of two undirected graphs. -/
def graphUnion {n : Nat} (G₁ G₂ : UGraph n) : UGraph n :=
  fun e => G₁ e || G₂ e

/-- Convert an edge set `H : Finset (UndirEdge n)` into its indicator graph `UGraph n`. -/
def edgesToGraph {n : Nat} (H : Finset (UndirEdge n)) : UGraph n :=
  fun e => decide (e ∈ H)

/-- Extract the edge set of a graph `G : UGraph n`. -/
def graphEdges {n : Nat} (G : UGraph n) : Finset (UndirEdge n) :=
  Finset.univ.filter fun e => G e = true

/-- `edgesToGraph` and `graphEdges` are inverses (`graphEdges (edgesToGraph H) = H`). -/
@[simp] theorem graphEdges_edgesToGraph {n : Nat} (H : Finset (UndirEdge n)) :
    graphEdges (edgesToGraph H) = H := by
  ext e
  simp [graphEdges, edgesToGraph]

/-- `edgesToGraph` and `graphEdges` are inverses (`edgesToGraph (graphEdges G) = G`). -/
@[simp] theorem edgesToGraph_graphEdges {n : Nat} (G : UGraph n) :
    edgesToGraph (graphEdges G) = G := by
  funext e
  cases h : G e <;> simp [edgesToGraph, graphEdges, h]

/-- Predicate asserting that all edges of `H` are present in graph `G`. -/
def containsEdges {n : Nat} (H : Finset (UndirEdge n)) (G : UGraph n) : Prop :=
  ∀ e ∈ H, G e = true

instance instDecidableContainsEdges {n : Nat} (H : Finset (UndirEdge n)) (G : UGraph n) :
    Decidable (containsEdges H G) :=
  inferInstanceAs (Decidable (∀ e ∈ H, G e = true))

/-- `containsEdges H G` is equivalent to `H ⊆ graphEdges G`. -/
theorem containsEdges_iff_subset {n : Nat} (H : Finset (UndirEdge n)) (G : UGraph n) :
    containsEdges H G ↔ H ⊆ graphEdges G := by
  simp [containsEdges, graphEdges, Finset.subset_iff]

/-- `graphLe (edgesToGraph H) G` is equivalent to `containsEdges H G`. -/
theorem graphLe_edgesToGraph_iff {n : Nat} (H : Finset (UndirEdge n)) (G : UGraph n) :
    graphLe (edgesToGraph H) G ↔ containsEdges H G := by
  simp [graphLe, edgesToGraph, containsEdges]

/-- `graphLe` on `edgesToGraph` corresponds to `Finset` subset. -/
theorem graphLe_edgesToGraph_edgesToGraph {n : Nat} (H₁ H₂ : Finset (UndirEdge n)) :
    graphLe (edgesToGraph H₁) (edgesToGraph H₂) ↔ H₁ ⊆ H₂ := by
  simp [graphLe, edgesToGraph, Finset.subset_iff]

/-- `graphUnion` of edge-set indicators equals the indicator of the edge union. -/
theorem graphUnion_edgesToGraph {n : Nat} (H₁ H₂ : Finset (UndirEdge n)) :
    graphUnion (edgesToGraph H₁) (edgesToGraph H₂) = edgesToGraph (H₁ ∪ H₂) := by
  funext e
  simp [graphUnion, edgesToGraph]

/-- Canonical symmetric embedding of an undirected graph `G : UGraph n` into `Assignment (n * n)`. -/
def graphToAssign {n : Nat} (G : UGraph n) : Assignment (n * n) :=
  fun x =>
    let u := edgeSrc x
    let v := edgeDst x
    if h : u = v then false else G (mkUndirEdge u v h)

/-- Evaluating `graphToAssign G` on `edgeVar n u v` for `u ≠ v`. -/
theorem graphToAssign_edgeVar {n : Nat} (G : UGraph n) {u v : Fin n} (h : u ≠ v) :
    graphToAssign G (edgeVar n u v) = G (mkUndirEdge u v h) := by
  simp [graphToAssign, edgeSrc_edgeVar, edgeDst_edgeVar, h]

/-- Evaluating `graphToAssign G` on a diagonal pair `edgeVar n u u` yields `false`. -/
theorem graphToAssign_diag {n : Nat} (G : UGraph n) (u : Fin n) :
    graphToAssign G (edgeVar n u u) = false := by
  simp [graphToAssign, edgeSrc_edgeVar, edgeDst_edgeVar]

/-- `graphToAssign` is monotone with respect to `graphLe`. -/
theorem graphToAssign_mono {n : Nat} {G₁ G₂ : UGraph n} (hle : graphLe G₁ G₂) :
    ∀ x : Fin (n * n), graphToAssign G₁ x = true → graphToAssign G₂ x = true := by
  intro x hx
  unfold graphToAssign at hx ⊢
  by_cases h : edgeSrc x = edgeDst x
  · simp [h] at hx
  · simp [h] at hx ⊢
    exact hle _ hx

/-- `graphToAssign` commutes with edgewise graph union. -/
theorem graphToAssign_union {n : Nat} (G₁ G₂ : UGraph n) (x : Fin (n * n)) :
    graphToAssign (graphUnion G₁ G₂) x = (graphToAssign G₁ x || graphToAssign G₂ x) := by
  unfold graphToAssign graphUnion
  by_cases h : edgeSrc x = edgeDst x
  · simp [h]
  · simp [h]

/-- The edge set of the complete clique on vertex subset `S : Finset (Fin n)`. -/
def cliqueEdges {n : Nat} (S : Finset (Fin n)) : Finset (UndirEdge n) :=
  Finset.univ.filter fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S

/-- Membership characterization for `cliqueEdges S`. -/
@[simp] theorem mem_cliqueEdges {n : Nat} (S : Finset (Fin n)) (e : UndirEdge n) :
    e ∈ cliqueEdges S ↔ e.val.1 ∈ S ∧ e.val.2 ∈ S := by
  simp [cliqueEdges]

/-- Cardinality of `cliqueEdges S` equals `S.card.choose 2`. -/
theorem card_cliqueEdges {n : Nat} (S : Finset (Fin n)) :
    (cliqueEdges S).card = S.card.choose 2 := by
  have hbij : (cliqueEdges S).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => ({e.val.1, e.val.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro e he
      rw [mem_cliqueEdges] at he
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt e.property)⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact he.1
      · rw [Finset.mem_singleton.mp hx2]; exact he.2
    · intro e₁ _ e₂ _ heq
      have h1 : e₁.val.1 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have h2 : e₁.val.2 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp h1 with h1a | h1b <;>
      rcases Finset.mem_insert.mp h2 with h2a | h2b
      · exfalso; exact ne_of_lt e₁.property (h1a.trans h2a.symm)
      · rw [Finset.mem_singleton] at h2b
        exact Subtype.ext (Prod.ext h1a h2b)
      · rw [Finset.mem_singleton] at h1b
        exfalso
        have : e₂.val.2 < e₂.val.1 := by rw [← h1b, ← h2a]; exact e₁.property
        exact lt_asymm e₂.property this
      · rw [Finset.mem_singleton] at h1b h2b
        exfalso; exact ne_of_lt e₁.property (h1b.trans h2b.symm)
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
      have ha : a ∈ S := hT.1 (Finset.mem_insert_self _ _)
      have hb : b ∈ S := hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hlt : a < b
      · refine ⟨⟨(a, b), hlt⟩, by simp [mem_cliqueEdges, ha, hb], rfl⟩
      · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
        refine ⟨⟨(b, a), hba⟩, by simp [mem_cliqueEdges, ha, hb], Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard]

/-- Total number of undirected edges on `Fin n` is `n.choose 2`. -/
theorem card_undirEdge (n : Nat) : Fintype.card (UndirEdge n) = n.choose 2 := by
  have huniv : (Finset.univ : Finset (UndirEdge n)) = cliqueEdges Finset.univ := by
    ext e; simp [cliqueEdges]
  rw [Fintype.card, huniv, card_cliqueEdges, Finset.card_univ, Fintype.card_fin]

/-- Pure clique graph on vertex subset `S`. -/
def cliqueGraph {n : Nat} (S : Finset (Fin n)) : UGraph n :=
  edgesToGraph (cliqueEdges S)

/-- `graphToAssign (cliqueGraph S)` coincides identically with `cliqueAssign S`. -/
theorem graphToAssign_cliqueGraph {n : Nat} (S : Finset (Fin n)) :
    graphToAssign (cliqueGraph S) = cliqueAssign S := by
  funext x
  unfold graphToAssign cliqueGraph edgesToGraph cliqueAssign
  by_cases h : edgeSrc x = edgeDst x
  · simp [h]
  · simp only [h, ↓reduceDIte, mem_cliqueEdges, ne_eq, not_false_eq_true, and_true]
    unfold mkUndirEdge
    by_cases hlt : edgeSrc x < edgeDst x
    · simp [hlt]
    · simp [hlt, and_comm]

/-- Decidable `k`-clique Boolean function on `UGraph n`. -/
def kCliqueBool (n k : Nat) (G : UGraph n) : Bool :=
  decide (∃ S : Finset (Fin n), S.card = k ∧ containsEdges (cliqueEdges S) G)

/-- `kCliqueBool n k G = true` iff `hasClique n k (graphToAssign G)`. -/
theorem kCliqueBool_eq_true_iff_hasClique (n k : Nat) (G : UGraph n) :
    kCliqueBool n k G = true ↔ hasClique n k (graphToAssign G) := by
  simp only [kCliqueBool, decide_eq_true_eq, hasClique]
  constructor
  · rintro ⟨S, hScard, hcl⟩
    refine ⟨S, hScard, fun u hu v hv huv => ?_⟩
    rw [graphToAssign_edgeVar G huv]
    apply hcl
    rw [mem_cliqueEdges]
    unfold mkUndirEdge
    by_cases hlt : u < v <;> simp [hlt, hu, hv]
  · rintro ⟨S, hScard, hcl⟩
    refine ⟨S, hScard, fun e he => ?_⟩
    rw [mem_cliqueEdges] at he
    have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
    have h := hcl e.val.1 he.1 e.val.2 he.2 hne
    rw [graphToAssign_edgeVar G hne, mkUndirEdge_endpoints] at h
    exact h

/-- `kCliqueBool` is monotone under `graphLe`. -/
theorem kCliqueBool_mono {n k : Nat} {G₁ G₂ : UGraph n} (hle : graphLe G₁ G₂)
    (h1 : kCliqueBool n k G₁ = true) : kCliqueBool n k G₂ = true := by
  rw [kCliqueBool, decide_eq_true_eq] at h1 ⊢
  obtain ⟨S, hScard, hcl⟩ := h1
  exact ⟨S, hScard, fun e he => hle e (hcl e he)⟩

/-- Monotonicity of `MonotoneCircuit` evaluated via `graphToAssign`. -/
theorem monotoneCircuit_eval_graph_mono {n : Nat} (C : MonotoneCircuit (n * n))
    {G₁ G₂ : UGraph n} (hle : graphLe G₁ G₂)
    (h1 : C.eval (graphToAssign G₁) = true) : C.eval (graphToAssign G₂) = true :=
  C.eval_monotone (graphToAssign_mono hle) h1

/-- Fix a background graph `G₀` inside a monotone circuit by hardcoding edges of `G₀` to `true`,
preserving exact circuit size and well-formedness. -/
def restrictWireWithGraph {n : Nat} (G₀ : UGraph n) : MonoWire (n * n) → MonoWire (n * n)
  | .const b => .const b
  | .var x => if graphToAssign G₀ x = true then .const true else .var x
  | .gate idx => .gate idx

/-- Apply `restrictWireWithGraph` to both inputs of a `MonoGate`. -/
def restrictGateWithGraph {n : Nat} (G₀ : UGraph n) : MonoGate (n * n) → MonoGate (n * n)
  | .and l r => .and (restrictWireWithGraph G₀ l) (restrictWireWithGraph G₀ r)
  | .or l r => .or (restrictWireWithGraph G₀ l) (restrictWireWithGraph G₀ r)

/-- Restrict a `MonotoneCircuit (n * n)` by fixing every edge present in `G₀` to `true`,
so that `(restrictCircuitWithGraph G₀ C).eval (graphToAssign X) = C.eval (graphToAssign (G₀ ∪ X))`. -/
def restrictCircuitWithGraph {n : Nat} (G₀ : UGraph n) (C : MonotoneCircuit (n * n)) :
    MonotoneCircuit (n * n) where
  gates := C.gates.map (restrictGateWithGraph G₀)
  output := restrictWireWithGraph G₀ C.output

/-- Size invariance of `restrictCircuitWithGraph`. -/
theorem restrictCircuitWithGraph_size {n : Nat} (G₀ : UGraph n) (C : MonotoneCircuit (n * n)) :
    (restrictCircuitWithGraph G₀ C).size = C.size := by
  simp [restrictCircuitWithGraph, MonotoneCircuit.size]

private theorem restrictWireWithGraph_valid {n : Nat} (G₀ : UGraph n) (b : Nat)
    (w : MonoWire (n * n)) (hw : w.valid b = true) :
    (restrictWireWithGraph G₀ w).valid b = true := by
  cases w with
  | const c => exact hw
  | var x =>
      unfold restrictWireWithGraph
      by_cases h : graphToAssign G₀ x = true <;> simp [h, MonoWire.valid]
  | gate idx => exact hw

/-- Well-formedness preservation of `restrictCircuitWithGraph`. -/
theorem restrictCircuitWithGraph_wellFormed {n : Nat} (G₀ : UGraph n)
    {C : MonotoneCircuit (n * n)} (hWF : C.WellFormed) :
    (restrictCircuitWithGraph G₀ C).WellFormed := by
  refine ⟨?_, ?_⟩
  · simpa [restrictCircuitWithGraph] using
      restrictWireWithGraph_valid G₀ C.gates.length C.output hWF.1
  · intro i hi
    simp only [restrictCircuitWithGraph, List.length_map] at hi
    simp only [restrictCircuitWithGraph, List.getElem_map]
    have hg := hWF.2 i hi
    cases hgi : C.gates[i] with
    | and l r =>
        rw [hgi] at hg
        simp only [MonoGate.valid, Bool.and_eq_true] at hg
        simp only [restrictGateWithGraph, MonoGate.valid, Bool.and_eq_true]
        exact ⟨restrictWireWithGraph_valid G₀ i l hg.1, restrictWireWithGraph_valid G₀ i r hg.2⟩
    | or l r =>
        rw [hgi] at hg
        simp only [MonoGate.valid, Bool.and_eq_true] at hg
        simp only [restrictGateWithGraph, MonoGate.valid, Bool.and_eq_true]
        exact ⟨restrictWireWithGraph_valid G₀ i l hg.1, restrictWireWithGraph_valid G₀ i r hg.2⟩

private theorem restrictWireWithGraph_eval {n : Nat} (G₀ X : UGraph n)
    (vals : List Bool) (w : MonoWire (n * n)) :
    (restrictWireWithGraph G₀ w).eval (graphToAssign X) vals =
      w.eval (graphToAssign (graphUnion G₀ X)) vals := by
  cases w with
  | const b => rfl
  | var x =>
      simp only [restrictWireWithGraph, MonoWire.eval]
      rw [graphToAssign_union]
      cases h : graphToAssign G₀ x <;> simp [MonoWire.eval, h]
  | gate idx => rfl

private theorem evalMonoGates_restrict {n : Nat} (G₀ X : UGraph n)
    (gs : List (MonoGate (n * n))) (acc : List Bool) :
    evalMonoGates (graphToAssign X) (gs.map (restrictGateWithGraph G₀)) acc =
      evalMonoGates (graphToAssign (graphUnion G₀ X)) gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalMonoGates, List.foldl_cons] at ih ⊢
      have hg : (restrictGateWithGraph G₀ g).eval (graphToAssign X) acc =
          g.eval (graphToAssign (graphUnion G₀ X)) acc := by
        cases g with
        | and l r =>
            simp [restrictGateWithGraph, MonoGate.eval, restrictWireWithGraph_eval]
        | or l r =>
            simp [restrictGateWithGraph, MonoGate.eval, restrictWireWithGraph_eval]
      rw [hg, ih]

/-- Semantic equivalence of `restrictCircuitWithGraph`: evaluating the restricted circuit on `X`
equals evaluating `C` on `G₀ ∪ X`. -/
theorem restrictCircuitWithGraph_eval {n : Nat} (G₀ X : UGraph n) (C : MonotoneCircuit (n * n)) :
    (restrictCircuitWithGraph G₀ C).eval (graphToAssign X) =
      C.eval (graphToAssign (graphUnion G₀ X)) := by
  simp only [MonotoneCircuit.eval, restrictCircuitWithGraph, evalMonoGates_restrict,
    restrictWireWithGraph_eval]

/-! ## Section 2: Product Bernoulli Measure, Harris–FKG, & Janson's Extended Inequality -/

/-- Exact product Bernoulli weight of a Boolean assignment `x : ι → Bool` with edge probability `p`. -/
def bernoulliWeight {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then p else 1 - p

/-- Product Bernoulli probability of a predicate `E : (ι → Bool) → Prop`. -/
noncomputable def bernoulliProb {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (E : (ι → Bool) → Prop) : ℝ := by
  classical
  exact ∑ x : ι → Bool, if E x then bernoulliWeight p x else 0

/-- Product Bernoulli expectation of a real-valued random variable `X : (ι → Bool) → ℝ`. -/
def bernoulliExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (X : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, bernoulliWeight p x * X x

/-- Nonnegativity of `bernoulliWeight` for `0 ≤ p ≤ 1`. -/
theorem bernoulliWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ι → Bool) : 0 ≤ bernoulliWeight p x := by
  unfold bernoulliWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases x i <;> simp [hp0, sub_nonneg.mpr hp1]

/-- Product Bernoulli weights sum to `1` over the full cube `ι → Bool`. -/
theorem sum_bernoulliWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ x : ι → Bool, bernoulliWeight p x = 1 := by
  classical
  have h := (Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1 - p)).symm
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
    Finset.prod_const_one] at h
  exact h

/-- `bernoulliProb` of the always-true event equals `1`. -/
theorem bernoulliProb_true {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    bernoulliProb p (fun _ : ι → Bool => True) = 1 := by
  classical
  simp [bernoulliProb, sum_bernoulliWeight]

/-- `bernoulliProb` of the always-false event equals `0`. -/
theorem bernoulliProb_false {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    bernoulliProb p (fun _ : ι → Bool => False) = 0 := by
  classical
  simp [bernoulliProb]

/-- Nonnegativity of `bernoulliProb`. -/
theorem bernoulliProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : (ι → Bool) → Prop) : 0 ≤ bernoulliProb p E := by
  classical
  unfold bernoulliProb
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases h : E x <;> simp [h, bernoulliWeight_nonneg hp0 hp1]

/-- Monotonicity of `bernoulliProb` under pointwise implication. -/
theorem bernoulliProb_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {E₁ E₂ : (ι → Bool) → Prop} (himp : ∀ x, E₁ x → E₂ x) :
    bernoulliProb p E₁ ≤ bernoulliProb p E₂ := by
  classical
  unfold bernoulliProb
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : E₁ x
  · simp [h1, himp x h1]
  · by_cases h2 : E₂ x <;> simp [h1, h2, bernoulliWeight_nonneg hp0 hp1]

/-- `bernoulliProb` is bounded above by `1`. -/
theorem bernoulliProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : (ι → Bool) → Prop) : bernoulliProb p E ≤ 1 := by
  calc bernoulliProb p E
      ≤ bernoulliProb p (fun _ => True) := bernoulliProb_mono hp0 hp1 (fun _ _ => trivial)
    _ = 1 := bernoulliProb_true p

/-- Complement rule for `bernoulliProb`. -/
theorem bernoulliProb_not {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (E : (ι → Bool) → Prop) :
    bernoulliProb p (fun x => ¬ E x) = 1 - bernoulliProb p E := by
  classical
  have hsum : bernoulliProb p E + bernoulliProb p (fun x => ¬ E x) = 1 := by
    unfold bernoulliProb
    rw [← Finset.sum_add_distrib]
    trans ∑ x : ι → Bool, bernoulliWeight p x
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : E x <;> simp [h]
    · exact sum_bernoulliWeight p
  linarith

/-- Binary union bound for `bernoulliProb`. -/
theorem bernoulliProb_or_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E₁ E₂ : (ι → Bool) → Prop) :
    bernoulliProb p (fun x => E₁ x ∨ E₂ x) ≤ bernoulliProb p E₁ + bernoulliProb p E₂ := by
  classical
  unfold bernoulliProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw := bernoulliWeight_nonneg hp0 hp1 x
  by_cases h1 : E₁ x <;> by_cases h2 : E₂ x
  · simp [h1, h2]; linarith
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Finite union bound over a `Finset` of indices for `bernoulliProb`. -/
theorem bernoulliProb_exists_le {ι α : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (E : α → (ι → Bool) → Prop) :
    bernoulliProb p (fun x => ∃ a ∈ S, E a x) ≤ ∑ a ∈ S, bernoulliProb p (E a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bernoulliProb_false]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsub : ∀ x, (∃ b ∈ insert a s, E b x) → E a x ∨ ∃ b ∈ s, E b x := by
        intro x ⟨b, hb, hbx⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl hbx
        · exact Or.inr ⟨b, hbs, hbx⟩
      calc bernoulliProb p (fun x => ∃ b ∈ insert a s, E b x)
          ≤ bernoulliProb p (fun x => E a x ∨ ∃ b ∈ s, E b x) := bernoulliProb_mono hp0 hp1 hsub
        _ ≤ bernoulliProb p (E a) + bernoulliProb p (fun x => ∃ b ∈ s, E b x) :=
            bernoulliProb_or_le hp0 hp1 _ _
        _ ≤ bernoulliProb p (E a) + ∑ b ∈ s, bernoulliProb p (E b) := add_le_add_right ih _

/-- Probabilistic method for `bernoulliExpect`: if `E[X] ≥ c`, some assignment achieves `X x ≥ c`. -/
theorem exists_ge_of_bernoulliExpect_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {p c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : (ι → Bool) → ℝ}
    (hge : c ≤ bernoulliExpect p X) : ∃ x : ι → Bool, c ≤ X x := by
  by_contra h
  push Not at h
  have hlt : bernoulliExpect p X < c := by
    have hsum1 : ∑ x : ι → Bool, bernoulliWeight p x = 1 := sum_bernoulliWeight p
    have hlt1 : ∑ x : ι → Bool, bernoulliWeight p x * X x <
        ∑ x : ι → Bool, bernoulliWeight p x * c := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro x _
        exact mul_le_mul_of_nonneg_left (le_of_lt (h x)) (bernoulliWeight_nonneg hp0 hp1 x)
      · have hex : ∃ x : ι → Bool, 0 < bernoulliWeight p x := by
          by_contra hzero
          push Not at hzero
          have hz : ∑ x : ι → Bool, bernoulliWeight p x ≤ 0 :=
            Finset.sum_nonpos fun x _ => hzero x
          linarith
        obtain ⟨x0, hx0⟩ := hex
        exact ⟨x0, Finset.mem_univ _, mul_lt_mul_of_pos_left (h x0) hx0⟩
    rw [← Finset.sum_mul, hsum1, one_mul] at hlt1
    exact hlt1
  linarith

/-- Decomposition of `bernoulliProb` along an equivalence `ι ≃ ι₁ ⊕ ι₂` (splitting coordinates). -/
theorem bernoulliProb_sum_equiv {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι ≃ ι₁ ⊕ ι₂) (p : ℝ) (E : (ι → Bool) → Prop) :
    bernoulliProb p E =
      ∑ x₁ : ι₁ → Bool, bernoulliWeight p x₁ *
        bernoulliProb p (fun x₂ : ι₂ → Bool => E (fun i => Sum.elim x₁ x₂ (e i))) := by
  classical
  let φ : ((ι₁ → Bool) × (ι₂ → Bool)) ≃ (ι → Bool) :=
    (Equiv.sumArrowEquivProdArrow ι₁ ι₂ Bool).symm.trans (Equiv.arrowCongr e.symm (Equiv.refl Bool))
  unfold bernoulliProb
  rw [← Equiv.sum_comp φ]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  have hφ : φ (x₁, x₂) = fun i => Sum.elim x₁ x₂ (e i) := by
    funext i
    simp [φ, Equiv.sumArrowEquivProdArrow]
  have hw : bernoulliWeight p (φ (x₁, x₂)) = bernoulliWeight p x₁ * bernoulliWeight p x₂ := by
    unfold bernoulliWeight
    rw [← Equiv.prod_comp e.symm]
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i₁ _ => ?_
      simp [hφ]
    · refine Finset.prod_congr rfl fun i₂ _ => ?_
      simp [hφ]
  rw [hφ]
  by_cases hE : E (fun i => Sum.elim x₁ x₂ (e i))
  · simp [hE, ← hφ, hw]
  · simp [hE]

/-- Exact probability that all coordinates in a subset `A : Finset ι` are `true` equals `p ^ A.card`. -/
theorem bernoulliProb_contains {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (A : Finset ι) :
    bernoulliProb p (fun x : ι → Bool => ∀ i ∈ A, x i = true) = p ^ A.card := by
  classical
  let e : ι ≃ { i : ι // i ∈ A } ⊕ { i : ι // i ∉ A } :=
    (Equiv.sumCompl (· ∈ A)).symm
  rw [bernoulliProb_sum_equiv e p]
  have h1 : ∀ x₁ : { i : ι // i ∈ A } → Bool,
      bernoulliProb p (fun x₂ : { i : ι // i ∉ A } → Bool =>
        ∀ i ∈ A, Sum.elim x₁ x₂ (e i) = true) =
      if (∀ j : { i : ι // i ∈ A }, x₁ j = true) then 1 else 0 := by
    intro x₁
    by_cases hall : ∀ j : { i : ι // i ∈ A }, x₁ j = true
    · have htr : ∀ x₂ : { i : ι // i ∉ A } → Bool,
          ∀ i ∈ A, Sum.elim x₁ x₂ (e i) = true := by
        intro x₂ i hi
        have he : e i = Sum.inl ⟨i, hi⟩ := by simp [e, hi]
        rw [he]; exact hall ⟨i, hi⟩
      split_ifs
      trans bernoulliProb p (fun _ : { i : ι // i ∉ A } → Bool => True)
      · unfold bernoulliProb
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        have htr2 := htr x₂
        split_ifs <;> simp_all
      · exact bernoulliProb_true p
    · have hfl : ∀ x₂ : { i : ι // i ∉ A } → Bool,
          ¬ (∀ i ∈ A, Sum.elim x₁ x₂ (e i) = true) := by
        intro x₂ h
        apply hall
        intro ⟨i, hi⟩
        have he : e i = Sum.inl ⟨i, hi⟩ := by simp [e, hi]
        have := h i hi
        rwa [he] at this
      split_ifs
      trans bernoulliProb p (fun _ : { i : ι // i ∉ A } → Bool => False)
      · unfold bernoulliProb
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        have hfl2 := hfl x₂
        split_ifs <;> first | rfl | contradiction
      · exact bernoulliProb_false p
  simp_rw [h1]
  rw [Finset.sum_eq_single (fun _ : { i : ι // i ∈ A } => true)]
  · simp [bernoulliWeight, Fintype.card_coe]
  · intro x₁ _ hne
    have hnot : ¬ ∀ j, x₁ j = true := by
      intro hall; apply hne; funext j; exact hall j
    split_ifs
    ring
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Exact conditioning identity on a subset `A : Finset ι`:
`Pr[(∀ i ∈ A, x i = true) ∧ E x] = p ^ A.card * Pr[E (fun i => x i || decide (i ∈ A))]`. -/
theorem bernoulliProb_cond_contains {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (A : Finset ι) (E : (ι → Bool) → Prop) :
    bernoulliProb p (fun x => (∀ i ∈ A, x i = true) ∧ E x) =
      p ^ A.card * bernoulliProb p (fun x => E (fun i => x i || decide (i ∈ A))) := by
  classical
  let e : ι ≃ { i : ι // i ∈ A } ⊕ { i : ι // i ∉ A } :=
    (Equiv.sumCompl (· ∈ A)).symm
  rw [bernoulliProb_sum_equiv e p (fun x => (∀ i ∈ A, x i = true) ∧ E x)]
  rw [bernoulliProb_sum_equiv e p (fun x => E (fun i => x i || decide (i ∈ A)))]
  have hR : ∀ x₁ : { i : ι // i ∈ A } → Bool,
      bernoulliProb p (fun x₂ : { i : ι // i ∉ A } → Bool =>
        E (fun i => Sum.elim x₁ x₂ (e i) || decide (i ∈ A))) =
      bernoulliProb p (fun x₂ : { i : ι // i ∉ A } → Bool =>
        E (fun i => Sum.elim (fun _ => true) x₂ (e i))) := by
    intro x₁
    congr 1; funext x₂; congr 1; funext i
    by_cases hi : i ∈ A
    · have he : e i = Sum.inl ⟨i, hi⟩ := by simp [e, hi]
      simp [he, hi]
    · have he : e i = Sum.inr ⟨i, hi⟩ := by simp [e, hi]
      simp [he, hi]
  simp_rw [hR, ← Finset.sum_mul, sum_bernoulliWeight, one_mul]
  rw [Finset.sum_eq_single (fun _ : { i : ι // i ∈ A } => true)]
  · have hleft : bernoulliWeight p (fun _ : { i : ι // i ∈ A } => true) = p ^ A.card := by
      simp [bernoulliWeight, Fintype.card_coe]
    rw [hleft]
    congr 1
    unfold bernoulliProb
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    have hall : ∀ i ∈ A, Sum.elim (fun _ : { i : ι // i ∈ A } => true) x₂ (e i) = true := by
      intro i hi
      have he : e i = Sum.inl ⟨i, hi⟩ := by simp [e, hi]
      simp [he]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 h1.2)
    · exact False.elim (h1 ⟨hall, h2⟩)
    · rfl
  · intro x₁ _ hne
    have hnot : ¬ ∀ j, x₁ j = true := by
      intro hall; apply hne; funext j; exact hall j
    have hzero : bernoulliProb p (fun x₂ : { i : ι // i ∉ A } → Bool =>
        (∀ i ∈ A, Sum.elim x₁ x₂ (e i) = true) ∧ E (fun i => Sum.elim x₁ x₂ (e i))) = 0 := by
      unfold bernoulliProb
      refine Finset.sum_eq_zero fun x₂ _ => ?_
      have hfalse : ¬ (∀ i ∈ A, Sum.elim x₁ x₂ (e i) = true) := by
        intro h; apply hnot; intro ⟨i, hi⟩
        have he : e i = Sum.inl ⟨i, hi⟩ := by simp [e, hi]
        have := h i hi; rwa [he] at this
      split_ifs with h1
      · exact False.elim (hfalse h1.1)
      · rfl
    rw [hzero, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Pointwise order on Boolean cubes `ι → Bool`. -/
def cubeLe {ι : Type*} (x y : ι → Bool) : Prop :=
  ∀ i, x i = true → y i = true

/-- A predicate on `ι → Bool` is decreasing if flipping bits from `true` to `false` preserves it. -/
def IsDecreasing {ι : Type*} (E : (ι → Bool) → Prop) : Prop :=
  ∀ x y, cubeLe x y → E y → E x

/-- A predicate on `ι → Bool` is increasing if flipping bits from `false` to `true` preserves it. -/
def IsIncreasing {ι : Type*} (E : (ι → Bool) → Prop) : Prop :=
  ∀ x y, cubeLe x y → E x → E y

/-- Product Bernoulli measure on `Fin m → Bool` satisfies the Harris–FKG inequality for
decreasing events: `Pr[E₁ ∧ E₂] ≥ Pr[E₁] * Pr[E₂]`. -/
theorem fkg_decreasing_fin (m : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : (Fin m → Bool) → Prop}
    (h1 : IsDecreasing E₁) (h2 : IsDecreasing E₂) :
    bernoulliProb p E₁ * bernoulliProb p E₂ ≤ bernoulliProb p (fun x => E₁ x ∧ E₂ x) := by
  induction m with
  | zero =>
      classical
      have hval : ∀ (E : (Fin 0 → Bool) → Prop),
          bernoulliProb p E = if E Fin.elim0 then 1 else 0 := by
        intro E
        unfold bernoulliProb bernoulliWeight
        rw [Finset.sum_eq_single Fin.elim0]
        · simp
        · intro x _ hne; exfalso; apply hne; funext i; exact Fin.elim0 i
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hval E₁, hval E₂, hval (fun x => E₁ x ∧ E₂ x)]
      by_cases a : E₁ Fin.elim0 <;> by_cases b : E₂ Fin.elim0 <;> simp [a, b]
  | succ m ih =>
      classical
      let e : Fin (m + 1) ≃ Unit ⊕ Fin m :=
        { toFun := fun i => Fin.cases (Sum.inl ()) Sum.inr i
          invFun := Sum.elim (fun _ => 0) Fin.succ
          left_inv := fun i => by refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun s => by rcases s with ⟨⟩ | j <;> rfl }
      let extB : Bool → (Fin m → Bool) → (Fin (m + 1) → Bool) :=
        fun b y i => Sum.elim (fun _ => b) y (e i)
      let a0 := bernoulliProb p (fun y => E₁ (extB false y))
      let a1 := bernoulliProb p (fun y => E₁ (extB true y))
      let b0 := bernoulliProb p (fun y => E₂ (extB false y))
      let b1 := bernoulliProb p (fun y => E₂ (extB true y))
      have hsplit : ∀ (E : (Fin (m + 1) → Bool) → Prop),
          bernoulliProb p E =
            (1 - p) * bernoulliProb p (fun y => E (extB false y)) +
              p * bernoulliProb p (fun y => E (extB true y)) := by
        intro E
        rw [bernoulliProb_sum_equiv e p E]
        let fFalse : Unit → Bool := fun _ => false
        let fTrue : Unit → Bool := fun _ => true
        have huniv : (Finset.univ : Finset (Unit → Bool)) = {fFalse, fTrue} := by
          ext f
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          cases hf : f () with
          | false => left; funext ⟨⟩; exact hf
          | true => right; funext ⟨⟩; exact hf
        have hne : fFalse ≠ fTrue := by
          intro h; have := congrFun h (); simp [fFalse, fTrue] at this
        rw [huniv, Finset.sum_pair hne]
        have hw0 : bernoulliWeight p fFalse = 1 - p := by simp [bernoulliWeight, fFalse]
        have hw1 : bernoulliWeight p fTrue = p := by simp [bernoulliWeight, fTrue]
        rw [hw0, hw1]
      have hdec1 : ∀ b, IsDecreasing (fun y => E₁ (extB b y)) := by
        intro b y₁ y₂ hle hy₂
        apply h1 (extB b y₁) (extB b y₂) _ hy₂
        intro i hi
        refine Fin.cases ?_ ?_ i hi
        · intro h; exact h
        · intro j hj; exact hle j hj
      have hdec2 : ∀ b, IsDecreasing (fun y => E₂ (extB b y)) := by
        intro b y₁ y₂ hle hy₂
        apply h2 (extB b y₁) (extB b y₂) _ hy₂
        intro i hi
        refine Fin.cases ?_ ?_ i hi
        · intro h; exact h
        · intro j hj; exact hle j hj
      have ha : a1 ≤ a0 := by
        apply bernoulliProb_mono hp0 hp1
        intro y hy
        apply h1 (extB false y) (extB true y) _ hy
        intro i hi
        refine Fin.cases ?_ ?_ i hi
        · intro h; simp [extB, e] at h
        · intro j hj; exact hj
      have hb : b1 ≤ b0 := by
        apply bernoulliProb_mono hp0 hp1
        intro y hy
        apply h2 (extB false y) (extB true y) _ hy
        intro i hi
        refine Fin.cases ?_ ?_ i hi
        · intro h; simp [extB, e] at h
        · intro j hj; exact hj
      have hih0 := ih (hdec1 false) (hdec2 false)
      have hih1 := ih (hdec1 true) (hdec2 true)
      rw [hsplit E₁, hsplit E₂, hsplit (fun x => E₁ x ∧ E₂ x)]
      have hdiff : 0 ≤ p * (1 - p) * (a0 - a1) * (b0 - b1) :=
        mul_nonneg (mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (sub_nonneg.mpr ha))
          (sub_nonneg.mpr hb)
      have hcomb : (1 - p) * (a0 * b0) + p * (a1 * b1) ≤
          (1 - p) * bernoulliProb p (fun y => E₁ (extB false y) ∧ E₂ (extB false y)) +
            p * bernoulliProb p (fun y => E₁ (extB true y) ∧ E₂ (extB true y)) :=
        add_le_add (mul_le_mul_of_nonneg_left hih0 (sub_nonneg.mpr hp1))
          (mul_le_mul_of_nonneg_left hih1 hp0)
      nlinarith

/-- General Harris–FKG inequality for decreasing events on any finite coordinate type `ι`. -/
theorem fkg_decreasing {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {E₁ E₂ : (ι → Bool) → Prop}
    (h1 : IsDecreasing E₁) (h2 : IsDecreasing E₂) :
    bernoulliProb p E₁ * bernoulliProb p E₂ ≤ bernoulliProb p (fun x => E₁ x ∧ E₂ x) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have htrans : ∀ (E : (ι → Bool) → Prop),
      bernoulliProb p E = bernoulliProb p (fun y : Fin (Fintype.card ι) → Bool => E (φ y)) := by
    intro E
    unfold bernoulliProb
    rw [← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hw : bernoulliWeight p (φ y) = bernoulliWeight p y := by
      unfold bernoulliWeight
      rw [← Equiv.prod_comp e.symm]
      refine Finset.prod_congr rfl fun j _ => by simp [φ]
    rw [hw]
  rw [htrans E₁, htrans E₂, htrans (fun x => E₁ x ∧ E₂ x)]
  refine fkg_decreasing_fin (Fintype.card ι) hp0 hp1 ?_ ?_
  · intro y₁ y₂ hle hy₂
    exact h1 (φ y₁) (φ y₂) (fun i hi => hle (e i) hi) hy₂
  · intro y₁ y₂ hle hy₂
    exact h2 (φ y₁) (φ y₂) (fun i hi => hle (e i) hi) hy₂

/-- Conditioning on a subset `A` commutes with any event `C` that ignores coordinates in `A`. -/
private theorem bernoulliProb_indep_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (A : Finset ι) (C : (ι → Bool) → Prop)
    (hC : ∀ x y : ι → Bool, (∀ i ∉ A, x i = y i) → (C x ↔ C y)) :
    bernoulliProb p (fun x => C (fun i => x i || decide (i ∈ A))) = bernoulliProb p C := by
  classical
  unfold bernoulliProb
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : C (fun i => x i || decide (i ∈ A)) ↔ C x := by
    apply hC
    intro i hi
    simp [hi]
  by_cases h : C x <;> simp [heq, h]

/-- Janson's Basic Inequality for finite families of subsets `A_i ⊆ ι` under `bernoulliProb p`:
`Pr[∀ A ∈ F, ¬(A ⊆ x)] ≤ exp(-(μ - Δ_off / 2))`, where `μ = ∑_{A ∈ F} p^|A|` and
`Δ_off = ∑_{A ≠ B ∈ F, (A ∩ B).Nonempty} p^|A ∪ B|`. -/
theorem janson_basic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset ι)) :
    let μ := ∑ A ∈ F, p ^ A.card
    let Δoff := ∑ A ∈ F, ∑ B ∈ F.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty), p ^ (A ∪ B).card
    bernoulliProb p (fun x => ∀ A ∈ F, ¬ ∀ i ∈ A, x i = true) ≤
      Real.exp (-(μ - Δoff / 2)) := by
  classical
  intro μ Δoff
  -- Order `F` as a list `L` with no duplicates.
  obtain ⟨L, hLnodup, hLmem⟩ : ∃ L : List (Finset ι), L.Nodup ∧ ∀ A, A ∈ L ↔ A ∈ F :=
    ⟨F.toList, Finset.nodup_toList F, fun A => Finset.mem_toList⟩
  -- Define prefix avoidance events `P k` for `k ≤ L.length`.
  let Avoid (k : Nat) (x : ι → Bool) : Prop :=
    ∀ j : Nat, (hj : j < k) → (hjL : j < L.length) → ¬ ∀ i ∈ L[j], x i = true
  let Hit (A : Finset ι) (x : ι → Bool) : Prop := ∀ i ∈ A, x i = true
  -- Key per-step bound: for `j < L.length`, letting `A = L[j]`,
  -- `Pr[Avoid (j+1)] ≤ Pr[Avoid j] * exp(-(p^|A| - ∑_{r < j, (A ∩ L[r]).Nonempty} p^|A ∪ L[r]|))`.
  have hstep : ∀ (j : Nat) (hj : j < L.length),
      bernoulliProb p (Avoid (j + 1)) ≤
        bernoulliProb p (Avoid j) *
          Real.exp (-(p ^ L[j].card -
            ∑ r ∈ (Finset.range j).filter (fun r => ∃ hr : r < L.length, (L[j] ∩ L[r]).Nonempty),
              if hr : r < L.length then p ^ (L[j] ∪ L[r]).card else 0)) := by
    intro j hj
    let A := L[j]
    let Nidx := (Finset.range j).filter (fun r => ∃ hr : r < L.length, (A ∩ L[r]).Nonempty)
    let Didx := (Finset.range j).filter (fun r => ∃ hr : r < L.length, ¬ (A ∩ L[r]).Nonempty)
    let B (x : ι → Bool) : Prop :=
      ∀ r ∈ Nidx, ∀ hr : r < L.length, ¬ Hit L[r] x
    let C (x : ι → Bool) : Prop :=
      ∀ r ∈ Didx, ∀ hr : r < L.length, ¬ Hit L[r] x
    have hAvoid_eq : ∀ x, Avoid j x ↔ B x ∧ C x := by
      intro x
      constructor
      · intro h
        refine ⟨fun r hr hrL => h r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hrL,
                fun r hr hrL => h r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hrL⟩
      · rintro ⟨hB, hC⟩ r hrj hrL
        by_cases hne : (A ∩ L[r]).Nonempty
        · exact hB r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrj, ⟨hrL, hne⟩⟩) hrL
        · exact hC r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrj, ⟨hrL, hne⟩⟩) hrL
    have hSplit1 : bernoulliProb p (Avoid j) =
        bernoulliProb p (Avoid (j + 1)) + bernoulliProb p (fun x => Hit A x ∧ Avoid j x) := by
      unfold bernoulliProb
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsucc : Avoid (j + 1) x ↔ ¬ Hit A x ∧ Avoid j x := by
        constructor
        · intro h
          refine ⟨h j (Nat.lt_succ_self j) hj, fun r hr hrL => h r (Nat.lt_succ_of_lt hr) hrL⟩
        · rintro ⟨hnotA, hprev⟩ r hr hrL
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact hprev r hlt hrL
          · exact hnotA
      by_cases hA : Hit A x <;> by_cases hP : Avoid j x <;> simp [hsucc, hA, hP]
    -- Lower-bound `Pr[Hit A ∧ Avoid j]`.
    let qSum := ∑ r ∈ Nidx, if hr : r < L.length then p ^ (A ∪ L[r]).card else 0
    have hHit_lb : bernoulliProb p (Avoid j) * (p ^ A.card - qSum) ≤
        bernoulliProb p (fun x => Hit A x ∧ Avoid j x) := by
      -- First rewrite `Pr[Hit A ∧ Avoid j] = p^|A| * Pr[B(x ∪ A) ∧ C(x ∪ A)]`.
      have hcond : bernoulliProb p (fun x => Hit A x ∧ Avoid j x) =
          p ^ A.card * bernoulliProb p (fun x =>
            B (fun i => x i || decide (i ∈ A)) ∧ C (fun i => x i || decide (i ∈ A))) := by
        have heq : (fun x => Hit A x ∧ Avoid j x) = (fun x => (∀ i ∈ A, x i = true) ∧ (B x ∧ C x)) := by
          funext x; exact propext (and_congr_right fun _ => hAvoid_eq x)
        rw [heq, bernoulliProb_cond_contains p A (fun x => B x ∧ C x)]
      -- Both `B(x ∪ A)` and `C(x ∪ A)` are decreasing in `x`!
      have hBdec : IsDecreasing (fun x => B (fun i => x i || decide (i ∈ A))) := by
        intro x y hle hy r hr hrL hhit
        apply hy r hr hrL
        intro i hi
        have hx := hhit i hi
        by_cases hiA : i ∈ A
        · simp [hiA]
        · simp only [hiA, decide_false, Bool.or_false] at hx ⊢
          exact hle i hx
      have hCdec : IsDecreasing (fun x => C (fun i => x i || decide (i ∈ A))) := by
        intro x y hle hy r hr hrL hhit
        apply hy r hr hrL
        intro i hi
        have hx := hhit i hi
        by_cases hiA : i ∈ A
        · simp [hiA]
        · simp only [hiA, decide_false, Bool.or_false] at hx ⊢
          exact hle i hx
      have hfkg := fkg_decreasing hp0 hp1 hBdec hCdec
      -- `C` ignores all coordinates in `A`, so `Pr[C(x ∪ A)] = Pr[C]`.
      have hCindep : bernoulliProb p (fun x => C (fun i => x i || decide (i ∈ A))) =
          bernoulliProb p C := by
        apply bernoulliProb_indep_disjoint p A C
        intro x y hxy
        refine forall_congr' fun r => forall_congr' fun hr => forall_congr' fun hrL => not_congr ?_
        have hdisj : Disjoint A L[r] := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
          exact (Finset.mem_filter.mp hr).2.2
        refine forall_congr' fun i => forall_congr' fun hi => ?_
        have hiA : i ∉ A := Finset.disjoint_right.mp hdisj hi
        rw [hxy i hiA]
      -- `Pr[Avoid j] ≤ Pr[C]` since `Avoid j ↔ B ∧ C`.
      have hAvoid_le_C : bernoulliProb p (Avoid j) ≤ bernoulliProb p C :=
        bernoulliProb_mono hp0 hp1 fun x hx => (hAvoid_eq x).mp hx |>.2
      -- Lower bound `p^|A| * Pr[B(x ∪ A)] = Pr[Hit A ∧ B] ≥ p^|A| - qSum`.
      have hHitB : p ^ A.card - qSum ≤ p ^ A.card * bernoulliProb p (fun x => B (fun i => x i || decide (i ∈ A))) := by
        rw [← bernoulliProb_cond_contains p A B]
        have hcompl : bernoulliProb p (fun x => Hit A x) ≤
            bernoulliProb p (fun x => Hit A x ∧ B x) +
              bernoulliProb p (fun x => ∃ r ∈ Nidx, ∃ hr : r < L.length, Hit A x ∧ Hit L[r] x) := by
          have hsub : ∀ x, Hit A x → (Hit A x ∧ B x) ∨
              (∃ r ∈ Nidx, ∃ hr : r < L.length, Hit A x ∧ Hit L[r] x) := by
            intro x hAx
            by_cases hBx : B x
            · exact Or.inl ⟨hAx, hBx⟩
            · right
              unfold B at hBx
              push Not at hBx
              obtain ⟨r, hr, hrL, hhit⟩ := hBx
              exact ⟨r, hr, hrL, hAx, hhit⟩
          calc bernoulliProb p (fun x => Hit A x)
              ≤ bernoulliProb p (fun x => (Hit A x ∧ B x) ∨
                  (∃ r ∈ Nidx, ∃ hr : r < L.length, Hit A x ∧ Hit L[r] x)) :=
                bernoulliProb_mono hp0 hp1 hsub
            _ ≤ bernoulliProb p (fun x => Hit A x ∧ B x) +
                bernoulliProb p (fun x => ∃ r ∈ Nidx, ∃ hr : r < L.length, Hit A x ∧ Hit L[r] x) :=
                bernoulliProb_or_le hp0 hp1 _ _
        have hunion : bernoulliProb p (fun x => ∃ r ∈ Nidx, ∃ hr : r < L.length, Hit A x ∧ Hit L[r] x) ≤ qSum := by
          calc bernoulliProb p (fun x => ∃ r ∈ Nidx, ∃ hr : r < L.length, Hit A x ∧ Hit L[r] x)
              ≤ ∑ r ∈ Nidx, bernoulliProb p (fun x => ∃ hr : r < L.length, Hit A x ∧ Hit L[r] x) :=
                bernoulliProb_exists_le hp0 hp1 Nidx _
            _ ≤ ∑ r ∈ Nidx, (if hr : r < L.length then p ^ (A ∪ L[r]).card else 0) := by
                refine Finset.sum_le_sum fun r _ => ?_
                by_cases hr : r < L.length
                · have heq : (fun x => ∃ _ : r < L.length, Hit A x ∧ Hit L[r] x) =
                      (fun x => ∀ i ∈ A ∪ L[r], x i = true) := by
                    funext x
                    refine propext ⟨?_, ?_⟩
                    · rintro ⟨_, h1, h2⟩ i hi
                      rcases Finset.mem_union.mp hi with hiA | hiR
                      · exact h1 i hiA
                      · exact h2 i hiR
                    · intro h
                      exact ⟨hr, fun i hi => h i (Finset.mem_union_left _ hi),
                        fun i hi => h i (Finset.mem_union_right _ hi)⟩
                  rw [heq, bernoulliProb_contains]
                  split_ifs; exact le_refl _
                · have heq : (fun x => ∃ _ : r < L.length, Hit A x ∧ Hit L[r] x) = (fun _ => False) := by
                    funext x; simp [hr]
                  rw [heq, bernoulliProb_false]
                  split_ifs; exact le_refl _
        have hHitA : bernoulliProb p (fun x => Hit A x) = p ^ A.card := bernoulliProb_contains p A
        linarith
      -- Combine!
      have hpA0 : 0 ≤ p ^ A.card := pow_nonneg hp0 _
      have hC0 : 0 ≤ bernoulliProb p C := bernoulliProb_nonneg hp0 hp1 C
      have hAvoid0 : 0 ≤ bernoulliProb p (Avoid j) := bernoulliProb_nonneg hp0 hp1 _
      rw [hcond]
      by_cases hpos : 0 ≤ p ^ A.card - qSum
      · calc bernoulliProb p (Avoid j) * (p ^ A.card - qSum)
            ≤ bernoulliProb p C * (p ^ A.card - qSum) :=
              mul_le_mul_of_nonneg_right hAvoid_le_C hpos
          _ ≤ bernoulliProb p C *
                (p ^ A.card * bernoulliProb p (fun x => B (fun i => x i || decide (i ∈ A)))) :=
              mul_le_mul_of_nonneg_left hHitB hC0
          _ = p ^ A.card *
                (bernoulliProb p (fun x => B (fun i => x i || decide (i ∈ A))) *
                  bernoulliProb p (fun x => C (fun i => x i || decide (i ∈ A)))) := by
              rw [hCindep]; ring
          _ ≤ p ^ A.card * bernoulliProb p (fun x =>
                B (fun i => x i || decide (i ∈ A)) ∧ C (fun i => x i || decide (i ∈ A))) :=
              mul_le_mul_of_nonneg_left hfkg hpA0
      · have hneg : p ^ A.card - qSum ≤ 0 := le_of_not_ge hpos
        have hLHS : bernoulliProb p (Avoid j) * (p ^ A.card - qSum) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hAvoid0 hneg
        have hRHS : 0 ≤ p ^ A.card * bernoulliProb p (fun x =>
            B (fun i => x i || decide (i ∈ A)) ∧ C (fun i => x i || decide (i ∈ A))) :=
          mul_nonneg hpA0 (bernoulliProb_nonneg hp0 hp1 _)
        linarith
    -- Now use `1 - t ≤ exp(-t)`!
    have h1 : bernoulliProb p (Avoid (j + 1)) ≤ bernoulliProb p (Avoid j) * (1 - (p ^ A.card - qSum)) := by
      linarith
    have hexp : 1 - (p ^ A.card - qSum) ≤ Real.exp (-(p ^ A.card - qSum)) := by
      have := Real.add_one_le_exp (-(p ^ A.card - qSum))
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hexp (bernoulliProb_nonneg hp0 hp1 _))
  -- Induct `m` from `0` to `L.length`!
  have hind : ∀ (m : Nat) (hm : m ≤ L.length),
      bernoulliProb p (Avoid m) ≤
        Real.exp (-∑ j ∈ Finset.range m,
          if hj : j < L.length then
            p ^ L[j].card -
              ∑ r ∈ (Finset.range j).filter (fun r => ∃ hr : r < L.length, (L[j] ∩ L[r]).Nonempty),
                if hr : r < L.length then p ^ (L[j] ∪ L[r]).card else 0
          else 0) := by
    intro m hm
    induction m with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero]
        exact bernoulliProb_le_one hp0 hp1 _
    | succ m ih =>
        have hm' : m < L.length := Nat.lt_of_succ_le hm
        have hprev := ih (Nat.le_of_lt hm')
        have hst := hstep m hm'
        rw [Finset.sum_range_succ, neg_add, Real.exp_add]
        simp only [hm', ↓reduceDIte]
        exact le_trans hst (mul_le_mul_of_nonneg_right hprev (Real.exp_nonneg _))
  have hfull := hind L.length (le_refl _)
  -- Relate `Avoid L.length` to `∀ A ∈ F, ¬ Hit A x`.
  have hAvoidFull : bernoulliProb p (fun x => ∀ A ∈ F, ¬ ∀ i ∈ A, x i = true) =
      bernoulliProb p (Avoid L.length) := by
    congr 1; funext x
    apply propext
    constructor
    · intro h j hj _
      exact h L[j] ((hLmem L[j]).mp (List.getElem_mem hj))
    · intro h A hAF
      have hAL : A ∈ L := (hLmem A).mpr hAF
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hAL
      exact h j hj hj
  -- Relate the exponent sum to `μ - Δoff / 2`.
  have hmu_eq : (∑ j ∈ Finset.range L.length,
      if hj : j < L.length then p ^ L[j].card else 0) = μ := by
    refine Finset.sum_bij (fun j hj => L[j]'(Finset.mem_range.mp hj)) ?_ ?_ ?_ ?_
    · intro j hj; exact (hLmem _).mp (List.getElem_mem (Finset.mem_range.mp hj))
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1' := Finset.mem_range.mp hj₁
      have h2' := Finset.mem_range.mp hj₂
      exact (List.Nodup.getElem_inj_iff hLnodup).mp heq
    · intro A hAF
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hLmem A).mpr hAF)
      exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · intro j hj; simp [Finset.mem_range.mp hj]
  -- Double sum of ordered pairs `r < j` equals `Δoff / 2`!
  let pairSum := ∑ j ∈ Finset.range L.length,
    if hj : j < L.length then
      ∑ r ∈ (Finset.range j).filter (fun r => ∃ hr : r < L.length, (L[j] ∩ L[r]).Nonempty),
        if hr : r < L.length then p ^ (L[j] ∪ L[r]).card else 0
    else 0
  have hpair_eq : 2 * pairSum = Δoff := by
    -- Express `Δoff` as sum over `j, r ∈ range L.length` with `r ≠ j ∧ (L[j] ∩ L[r]).Nonempty`.
    let S := (Finset.range L.length ×ˢ Finset.range L.length).filter
      (fun q => q.1 ≠ q.2 ∧ ∃ (h1 : q.1 < L.length) (h2 : q.2 < L.length), (L[q.1] ∩ L[q.2]).Nonempty)
    let fPair : Nat × Nat → ℝ := fun q =>
      if h : q.1 < L.length ∧ q.2 < L.length then p ^ (L[q.1] ∪ L[q.2]).card else 0
    have hΔ : Δoff = ∑ q ∈ S, fPair q := by
      dsimp only [Δoff]
      have hsig : (∑ A ∈ F, ∑ B ∈ F.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty), p ^ (A ∪ B).card) =
          ∑ x ∈ F.sigma (fun A => F.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty)),
            p ^ (x.1 ∪ x.2).card :=
        (Finset.sum_sigma F (fun A => F.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty))
          (fun x => p ^ (x.1 ∪ x.2).card)).symm
      rw [hsig]
      refine Finset.sum_bij
        (fun (x : Σ A : Finset ι, Finset ι) hx =>
          have hA : x.1 ∈ F := (Finset.mem_sigma.mp hx).1
          have hB : x.2 ∈ F := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
          (L.idxOf x.1, L.idxOf x.2)) ?_ ?_ ?_ ?_
      · intro ⟨A, B⟩ hx
        have hA : A ∈ L := (hLmem A).mpr (Finset.mem_sigma.mp hx).1
        have hBf := Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2
        have hB : B ∈ L := (hLmem B).mpr hBf.1
        have hiA : L.idxOf A < L.length := List.idxOf_lt_length_of_mem hA
        have hiB : L.idxOf B < L.length := List.idxOf_lt_length_of_mem hB
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨hiA, hiB⟩, ?_, hiA, hiB, ?_⟩
        · intro heq
          have hAB : A = B := by
            have h1 := List.getElem_idxOf hiA
            have h2 := List.getElem_idxOf hiB
            rw [← h1, ← h2]; congr 1
          exact hBf.2.1 hAB.symm
        · rw [List.getElem_idxOf hiA, List.getElem_idxOf hiB]
          exact hBf.2.2
      · intro ⟨A₁, B₁⟩ hx₁ ⟨A₂, B₂⟩ hx₂ heq
        have hA1 : A₁ ∈ L := (hLmem A₁).mpr (Finset.mem_sigma.mp hx₁).1
        have hB1 : B₁ ∈ L := (hLmem B₁).mpr (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1
        have hA2 : A₂ ∈ L := (hLmem A₂).mpr (Finset.mem_sigma.mp hx₂).1
        have hB2 : B₂ ∈ L := (hLmem B₂).mpr (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1
        have hiA1 := List.idxOf_lt_length_of_mem hA1
        have hiB1 := List.idxOf_lt_length_of_mem hB1
        have hiA2 := List.idxOf_lt_length_of_mem hA2
        have hiB2 := List.idxOf_lt_length_of_mem hB2
        have he1 : L.idxOf A₁ = L.idxOf A₂ := congrArg Prod.fst heq
        have he2 : L.idxOf B₁ = L.idxOf B₂ := congrArg Prod.snd heq
        have hAeq : A₁ = A₂ := by
          rw [← List.getElem_idxOf hiA1, ← List.getElem_idxOf hiA2]; congr 1
        have hBeq : B₁ = B₂ := by
          rw [← List.getElem_idxOf hiB1, ← List.getElem_idxOf hiB2]; congr 1
        subst hAeq; subst hBeq; rfl
      · intro ⟨i, j⟩ hq
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        obtain ⟨⟨hi, hj'⟩, hne, _, _, hneInter⟩ := hq
        refine ⟨⟨L[i], L[j]⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          refine ⟨(hLmem _).mp (List.getElem_mem hi),
            Finset.mem_filter.mpr ⟨(hLmem _).mp (List.getElem_mem hj'), ?_, hneInter⟩⟩
          intro heq
          exact hne ((List.Nodup.getElem_inj_iff hLnodup).mp heq).symm
        · simp [List.Nodup.idxOf_getElem hLnodup]
      · intro ⟨A, B⟩ hx
        have hA : A ∈ L := (hLmem A).mpr (Finset.mem_sigma.mp hx).1
        have hB : B ∈ L := (hLmem B).mpr (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
        have hiA := List.idxOf_lt_length_of_mem hA
        have hiB := List.idxOf_lt_length_of_mem hB
        simp [fPair, hiA, hiB, List.getElem_idxOf]
    -- Partition `S` into `q.2 < q.1` and `q.1 < q.2`!
    let Slt := S.filter (fun q => q.2 < q.1)
    let Sgt := S.filter (fun q => q.1 < q.2)
    have hSpart : ∑ q ∈ S, fPair q = (∑ q ∈ Slt, fPair q) + (∑ q ∈ Sgt, fPair q) := by
      have hunion : S = Slt ∪ Sgt := by
        ext ⟨i, j⟩
        simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          have hne : i ≠ j := (Finset.mem_filter.mp h).2.1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨h, hlt⟩
          · exact Or.inl ⟨h, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]
        intro ⟨i, j⟩ h1 h2
        have hlt1 : j < i := (Finset.mem_filter.mp h1).2
        have hlt2 : i < j := (Finset.mem_filter.mp h2).2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hsym : ∑ q ∈ Sgt, fPair q = ∑ q ∈ Slt, fPair q := by
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq
        simp only [Sgt, Slt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
        obtain ⟨⟨⟨hi, hj'⟩, hne, _, _, hneInter⟩, hlt⟩ := hq
        refine ⟨⟨⟨hj', hi⟩, hne.symm, hj', hi, ?_⟩, hlt⟩
        rwa [Finset.inter_comm]
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
      · intro ⟨i, j⟩ hq
        simp only [Sgt, Slt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
        obtain ⟨⟨⟨hi, hj'⟩, hne, _, _, hneInter⟩, hlt⟩ := hq
        refine ⟨(j, i), ⟨⟨⟨hj', hi⟩, hne.symm, hj', hi, ?_⟩, hlt⟩, rfl⟩
        rwa [Finset.inter_comm]
      · intro ⟨i, j⟩ hq
        simp only [Sgt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        obtain ⟨⟨⟨hi, hj'⟩, _⟩, _⟩ := hq
        simp only [fPair, hi, hj', and_self, ↓reduceDIte]
        rw [Finset.union_comm]
    have hSlt_eq : ∑ q ∈ Slt, fPair q = pairSum := by
      let T : Nat → Finset Nat := fun j =>
        (Finset.range j).filter
          (fun r => ∃ (hj : j < L.length) (hr : r < L.length), (L[j] ∩ L[r]).Nonempty)
      have h1 : pairSum = ∑ p ∈ (Finset.range L.length).sigma T, fPair (p.1, p.2) := by
        rw [Finset.sum_sigma]
        dsimp only [pairSum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjL := Finset.mem_range.mp hj
        simp only [hjL, ↓reduceDIte]
        have hflt : (Finset.range j).filter
            (fun r => ∃ hr : r < L.length, (L[j] ∩ L[r]).Nonempty) = T j := by
          ext r; simp [T, hjL]
        rw [hflt]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrL : r < L.length := lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hjL
        simp [fPair, hjL, hrL]
      rw [h1]
      refine Finset.sum_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨j, r⟩ hq
        simp only [Slt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        obtain ⟨⟨⟨hjL, hrL⟩, _, _, _, hneInter⟩, hrj⟩ := hq
        simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
        exact ⟨hjL, hrj, hjL, hrL, hneInter⟩
      · intro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ heq
        injection heq with h1 h2; exact Prod.ext h1 h2
      · intro ⟨j, r⟩ hx
        simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx
        obtain ⟨hjL, hrj, _, hrL, hneInter⟩ := hx
        refine ⟨(j, r), ?_, rfl⟩
        simp only [Slt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨hjL, hrL⟩, Nat.ne_of_gt hrj, hjL, hrL, hneInter⟩, hrj⟩
      · intro ⟨j, r⟩ _; rfl
    rw [hΔ, hSpart, hsym, hSlt_eq]; ring
  -- Finish!
  have hexp_eq : (∑ j ∈ Finset.range L.length,
      if hj : j < L.length then
        p ^ L[j].card -
          ∑ r ∈ (Finset.range j).filter (fun r => ∃ hr : r < L.length, (L[j] ∩ L[r]).Nonempty),
            if hr : r < L.length then p ^ (L[j] ∪ L[r]).card else 0
      else 0) = μ - Δoff / 2 := by
    have hsplit_sum : (∑ j ∈ Finset.range L.length,
        if hj : j < L.length then
          p ^ L[j].card -
            ∑ r ∈ (Finset.range j).filter (fun r => ∃ hr : r < L.length, (L[j] ∩ L[r]).Nonempty),
              if hr : r < L.length then p ^ (L[j] ∪ L[r]).card else 0
        else 0) =
        (∑ j ∈ Finset.range L.length, if hj : j < L.length then p ^ L[j].card else 0) - pairSum := by
      dsimp only [pairSum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
    rw [hsplit_sum, hmu_eq]
    linarith
  rw [hAvoidFull]
  rwa [hexp_eq] at hfull

/-- Janson's Extended Exponential Inequality (Alon–Spencer Theorem 8.1.2 / Boppana–Spencer):
for any finite family `F` of subsets of `ι` with `μ = ∑_{A ∈ F} p^|A|` and
`Δ_off = ∑_{A ≠ B, (A ∩ B).Nonempty} p^|A ∪ B|`,
`Pr[∀ A ∈ F, ¬(A ⊆ x)] ≤ exp(-μ² / (2 (μ + Δ_off)))` (whenever `μ + Δ_off > 0`). -/
theorem janson_extended {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset ι)) :
    let μ := ∑ A ∈ F, p ^ A.card
    let Δoff := ∑ A ∈ F, ∑ B ∈ F.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty), p ^ (A ∪ B).card
    bernoulliProb p (fun x => ∀ A ∈ F, ¬ ∀ i ∈ A, x i = true) ≤
      Real.exp (-(μ ^ 2 / (2 * (μ + Δoff)))) := by
  classical
  intro μ Δoff
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun A _ => pow_nonneg hp0 _
  have hΔ0 : 0 ≤ Δoff :=
    Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => pow_nonneg hp0 _
  by_cases hcase : Δoff ≤ μ
  · -- Case 1: `Δoff ≤ μ`, so `μ - Δoff / 2 ≥ μ / 2 ≥ μ² / (2 (μ + Δoff))`.
    refine le_trans (janson_basic hp0 hp1 F) (Real.exp_le_exp.mpr ?_)
    have hineq : μ ^ 2 / (2 * (μ + Δoff)) ≤ μ - Δoff / 2 := by
      by_cases hμz : μ = 0
      · have hΔz : Δoff = 0 := le_antisymm (hμz ▸ hcase) hΔ0
        rw [hμz, hΔz]; simp
      · have hpos : 0 < 2 * (μ + Δoff) := by linarith [lt_of_le_of_ne hμ0 (Ne.symm hμz)]
        rw [div_le_iff₀ hpos]
        nlinarith
    linarith
  · -- Case 2: `μ < Δoff`, so `θ = μ / Δoff ∈ [0, 1)`. Subsample `F' ⊆ F` with probability `θ`.
    have hΔpos : 0 < Δoff := lt_of_le_of_lt hμ0 (lt_of_not_ge hcase)
    let θ : ℝ := μ / Δoff
    have hθ0 : 0 ≤ θ := div_nonneg hμ0 (le_of_lt hΔpos)
    have hθ1 : θ ≤ 1 := (div_le_one hΔpos).mpr (le_of_lt (lt_of_not_ge hcase))
    -- Index subsets `F' ⊆ F` via indicators `y : { A : Finset ι // A ∈ F } → Bool`.
    let subF (y : { A : Finset ι // A ∈ F } → Bool) : Finset (Finset ι) :=
      F.attach.filter (fun a => y a = true) |>.map ⟨Subtype.val, Subtype.val_injective⟩
    let val (y : { A : Finset ι // A ∈ F } → Bool) : ℝ :=
      (∑ A ∈ subF y, p ^ A.card) -
        (∑ A ∈ subF y, ∑ B ∈ (subF y).filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty),
          p ^ (A ∪ B).card) / 2
    -- Rewrite `val y` as indicator sums over `F.attach`.
    have hval_eq : ∀ y, val y =
        (∑ a : { A : Finset ι // A ∈ F }, if y a = true then p ^ a.val.card else 0) -
        (∑ a : { A : Finset ι // A ∈ F },
          ∑ b ∈ Finset.univ.filter (fun b : { A : Finset ι // A ∈ F } =>
            b ≠ a ∧ (a.val ∩ b.val).Nonempty),
            if y a = true ∧ y b = true then p ^ (a.val ∪ b.val).card else 0) / 2 := by
      intro y
      dsimp only [val]
      have hsub_sum : ∀ (f : Finset ι → ℝ),
          ∑ A ∈ subF y, f A = ∑ a : { A : Finset ι // A ∈ F }, if y a = true then f a.val else 0 := by
        intro f
        simp only [subF, Finset.sum_map, Function.Embedding.coeFn_mk]
        rw [Finset.sum_filter]
        refine Finset.sum_bij (fun a _ => a) ?_ ?_ ?_ ?_
        · intro a _; exact Finset.mem_univ a
        · intro a₁ _ a₂ _ h; exact h
        · intro a _; exact ⟨a, Finset.mem_attach F a, rfl⟩
        · intro a _; rfl
      congr 1
      · exact hsub_sum (fun A => p ^ A.card)
      · congr 1
        rw [hsub_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hya : y a = true
        · simp only [hya, true_and, ↓reduceIte]
          rw [Finset.sum_filter, hsub_sum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hne_iff : (b.val ≠ a.val) ↔ (b ≠ a) := ⟨fun h h' => h (congrArg Subtype.val h'),
            fun h h' => h (Subtype.ext h')⟩
          by_cases hyb : y b = true <;> by_cases hcond : b ≠ a ∧ (a.val ∩ b.val).Nonempty <;>
            simp [hyb, hcond, hne_iff]
        · simp [hya]
    -- Compute `bernoulliExpect θ val = θ * μ - θ ^ 2 * Δoff / 2`.
    have hexp_val : bernoulliExpect θ val = θ * μ - (θ ^ 2 * Δoff) / 2 := by
      unfold bernoulliExpect
      simp_rw [hval_eq, mul_sub]
      rw [Finset.sum_sub_distrib]
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      have hterm1 : (∑ y : { A : Finset ι // A ∈ F } → Bool,
          bernoulliWeight θ y * ∑ a : { A : Finset ι // A ∈ F },
            if y a = true then p ^ a.val.card else 0) = θ * μ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ a : { A : Finset ι // A ∈ F },
            (∑ y : { A : Finset ι // A ∈ F } → Bool,
              bernoulliWeight θ y * if y a = true then p ^ a.val.card else 0) =
            θ * p ^ a.val.card := by
          intro a
          have heq : (∑ y : { A : Finset ι // A ∈ F } → Bool,
              bernoulliWeight θ y * if y a = true then p ^ a.val.card else 0) =
              bernoulliProb θ (fun y => ∀ i ∈ ({a} : Finset _), y i = true) * p ^ a.val.card := by
            unfold bernoulliProb
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hya : y a = true <;> simp [hya]
          rw [heq, bernoulliProb_contains, Finset.card_singleton, pow_one]
        simp_rw [hinner, ← Finset.mul_sum]
        congr 1
        dsimp only [μ]
        refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
        · intro a _; exact a.property
        · intro a₁ _ a₂ _ h; exact Subtype.ext h
        · intro A hAF; exact ⟨⟨A, hAF⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hterm2 : (∑ y : { A : Finset ι // A ∈ F } → Bool,
          bernoulliWeight θ y * ∑ a : { A : Finset ι // A ∈ F },
            ∑ b ∈ Finset.univ.filter (fun b : { A : Finset ι // A ∈ F } =>
              b ≠ a ∧ (a.val ∩ b.val).Nonempty),
              if y a = true ∧ y b = true then p ^ (a.val ∪ b.val).card else 0) = θ ^ 2 * Δoff := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner1 : ∀ a : { A : Finset ι // A ∈ F },
            (∑ y : { A : Finset ι // A ∈ F } → Bool,
              ∑ b ∈ Finset.univ.filter (fun b : { A : Finset ι // A ∈ F } =>
                b ≠ a ∧ (a.val ∩ b.val).Nonempty),
                bernoulliWeight θ y * if y a = true ∧ y b = true then p ^ (a.val ∪ b.val).card else 0) =
            ∑ b ∈ Finset.univ.filter (fun b : { A : Finset ι // A ∈ F } =>
              b ≠ a ∧ (a.val ∩ b.val).Nonempty), θ ^ 2 * p ^ (a.val ∪ b.val).card := by
          intro a
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hba : a ≠ b := (Finset.mem_filter.mp hb).2.1.symm
          have heq : (∑ y : { A : Finset ι // A ∈ F } → Bool,
              bernoulliWeight θ y * if y a = true ∧ y b = true then p ^ (a.val ∪ b.val).card else 0) =
              bernoulliProb θ (fun y => ∀ i ∈ ({a, b} : Finset _), y i = true) * p ^ (a.val ∪ b.val).card := by
            unfold bernoulliProb
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
            by_cases hya : y a = true <;> by_cases hyb : y b = true <;> simp [hya, hyb]
          rw [heq, bernoulliProb_contains, Finset.card_pair hba]
        simp_rw [hinner1, ← Finset.mul_sum]
        congr 1
        dsimp only [Δoff]
        refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
        · intro a _; exact a.property
        · intro a₁ _ a₂ _ h; exact Subtype.ext h
        · intro A hAF; exact ⟨⟨A, hAF⟩, Finset.mem_univ _, rfl⟩
        · intro a _
          refine Finset.sum_bij (fun b _ => b.val) ?_ ?_ ?_ ?_
          · intro b hb
            have hbf := (Finset.mem_filter.mp hb).2
            exact Finset.mem_filter.mpr ⟨b.property, fun h => hbf.1 (Subtype.ext h), hbf.2⟩
          · intro b₁ _ b₂ _ h; exact Subtype.ext h
          · intro B hB
            have hBf := Finset.mem_filter.mp hB
            refine ⟨⟨B, hBf.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => hBf.2.1 (congrArg Subtype.val h), hBf.2.2⟩, rfl⟩
          · intro _ _; rfl
      rw [hterm1, hterm2]
    have hge_val : μ ^ 2 / (2 * (μ + Δoff)) ≤ bernoulliExpect θ val := by
      rw [hexp_val]
      dsimp only [θ]
      have hsimp : μ / Δoff * μ - (μ / Δoff) ^ 2 * Δoff / 2 = μ ^ 2 / (2 * Δoff) := by
        field_simp [ne_of_gt hΔpos]; ring
      rw [hsimp]
      exact div_le_div_of_nonneg_left (sq_nonneg μ) (by linarith) (by linarith)
    obtain ⟨y0, hy0⟩ := exists_ge_of_bernoulliExpect_ge hθ0 hθ1 hge_val
    have hsub_le : subF y0 ⊆ F := by
      intro A hA
      simp only [subF, Finset.mem_map, Function.Embedding.coeFn_mk] at hA
      obtain ⟨a, _, rfl⟩ := hA
      exact a.property
    have hmono : bernoulliProb p (fun x => ∀ A ∈ F, ¬ ∀ i ∈ A, x i = true) ≤
        bernoulliProb p (fun x => ∀ A ∈ subF y0, ¬ ∀ i ∈ A, x i = true) :=
      bernoulliProb_mono hp0 hp1 fun x hx A hA => hx A (hsub_le hA)
    dsimp only [val] at hy0
    exact le_trans hmono (le_trans (janson_basic hp0 hp1 (subF y0))
      (Real.exp_le_exp.mpr (by linarith)))

/-- Exact Erdős–Rényi probability on `G(n, p)`. -/
noncomputable def erProb (n : Nat) (p : ℝ) (E : UGraph n → Prop) : ℝ :=
  bernoulliProb p E

/-- Exact Erdős–Rényi expectation on `G(n, p)`. -/
def erExpect (n : Nat) (p : ℝ) (X : UGraph n → ℝ) : ℝ :=
  bernoulliExpect p X

/-- Exact probability that a fixed edge set `H` is contained in `G ~ G(n, p)` equals `p ^ H.card`. -/
theorem erProb_containsEdges (n : Nat) (p : ℝ) (H : Finset (UndirEdge n)) :
    erProb n p (fun G => containsEdges H G) = p ^ H.card :=
  bernoulliProb_contains p H

/-- Exact conditioning identity on `G(n, p)`:
`Pr[H ⊆ G ∧ E(G)] = p ^ H.card * Pr[E(G ∪ H)]`. -/
theorem erProb_cond_containsEdges (n : Nat) (p : ℝ) (H : Finset (UndirEdge n))
    (E : UGraph n → Prop) :
    erProb n p (fun G => containsEdges H G ∧ E G) =
      p ^ H.card * erProb n p (fun G => E (graphUnion G (edgesToGraph H))) :=
  bernoulliProb_cond_contains p H E

/-- Generic independent union coupling for product Bernoulli measures:
if `x₁ ~ Bern(p₁)` and `x₂ ~ Bern(p₂)` are independent on `ι → Bool`,
then `(fun i => x₁ i || x₂ i) ~ Bern(p₁ + p₂ - p₁ * p₂)`. -/
theorem bernoulliProb_union_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₁ p₂ : ℝ) (E : (ι → Bool) → Prop) :
    ∑ x₁ : ι → Bool, bernoulliWeight p₁ x₁ *
      bernoulliProb p₂ (fun x₂ => E (fun i => x₁ i || x₂ i)) =
    bernoulliProb (p₁ + p₂ - p₁ * p₂) E := by
  classical
  let mkOr (x₁ x₂ : ι → Bool) : ι → Bool := fun i => x₁ i || x₂ i
  have hfiber : ∀ z : ι → Bool,
      (∑ x₁ : ι → Bool, ∑ x₂ : ι → Bool,
        if mkOr x₁ x₂ = z then bernoulliWeight p₁ x₁ * bernoulliWeight p₂ x₂ else 0) =
      bernoulliWeight (p₁ + p₂ - p₁ * p₂) z := by
    intro z
    let wPair (i : ι) (b : Bool × Bool) : ℝ :=
      if (b.1 || b.2) = z i then
        (if b.1 then p₁ else 1 - p₁) * (if b.2 then p₂ else 1 - p₂)
      else 0
    have hprod : (∏ i : ι, ∑ b : Bool × Bool, wPair i b) =
        ∑ f : ι → Bool × Bool, ∏ i : ι, wPair i (f i) :=
      Fintype.prod_sum wPair
    have hlhs : (∏ i : ι, ∑ b : Bool × Bool, wPair i b) =
        bernoulliWeight (p₁ + p₂ - p₁ * p₂) z := by
      unfold bernoulliWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, wPair]
      cases hz : z i <;> simp <;> ring
    rw [← hlhs, hprod]
    let φ : ((ι → Bool) × (ι → Bool)) ≃ (ι → Bool × Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp φ]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    by_cases heq : mkOr x₁ x₂ = z
    · split_ifs
      have hcoord : ∀ i, (x₁ i || x₂ i) = z i := fun i => congrFun heq i
      unfold bernoulliWeight
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [wPair, φ, hcoord i]
    · split_ifs
      have hex : ∃ i, (x₁ i || x₂ i) ≠ z i := by
        by_contra hall
        push Not at hall
        exact heq (funext hall)
      obtain ⟨i0, hi0⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [wPair, φ, hi0])).symm
  unfold bernoulliProb
  have h1 : (∑ x₁ : ι → Bool, bernoulliWeight p₁ x₁ *
      ∑ x₂ : ι → Bool, (if E (mkOr x₁ x₂) then bernoulliWeight p₂ x₂ else 0)) =
      ∑ x₁ : ι → Bool, ∑ x₂ : ι → Bool,
        if E (mkOr x₁ x₂) then bernoulliWeight p₁ x₁ * bernoulliWeight p₂ x₂ else 0 := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    split_ifs <;> ring
  have h2 : (∑ x₁ : ι → Bool, ∑ x₂ : ι → Bool,
      if E (mkOr x₁ x₂) then bernoulliWeight p₁ x₁ * bernoulliWeight p₂ x₂ else 0) =
      ∑ x₁ : ι → Bool, ∑ x₂ : ι → Bool, ∑ z : ι → Bool,
        if mkOr x₁ x₂ = z then
          (if E z then bernoulliWeight p₁ x₁ * bernoulliWeight p₂ x₂ else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_eq_single (mkOr x₁ x₂)]
    · simp
    · intro z _ hne
      have hnez : mkOr x₁ x₂ ≠ z := fun h => hne h.symm
      simp [hnez]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h3 : (∑ x₁ : ι → Bool, ∑ x₂ : ι → Bool, ∑ z : ι → Bool,
      if mkOr x₁ x₂ = z then
        (if E z then bernoulliWeight p₁ x₁ * bernoulliWeight p₂ x₂ else 0)
      else 0) =
      ∑ z : ι → Bool, ∑ x₁ : ι → Bool, ∑ x₂ : ι → Bool,
        if mkOr x₁ x₂ = z then
          (if E z then bernoulliWeight p₁ x₁ * bernoulliWeight p₂ x₂ else 0)
        else 0 := by
    trans ∑ x₁ : ι → Bool, ∑ z : ι → Bool, ∑ x₂ : ι → Bool,
        if mkOr x₁ x₂ = z then
          (if E z then bernoulliWeight p₁ x₁ * bernoulliWeight p₂ x₂ else 0)
        else 0
    · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
    · exact Finset.sum_comm
  change (∑ x₁ : ι → Bool, bernoulliWeight p₁ x₁ *
      ∑ x₂ : ι → Bool, (if E (mkOr x₁ x₂) then bernoulliWeight p₂ x₂ else 0)) = _
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hEz : E z
  · simp only [hEz, ↓reduceIte]
    exact hfiber z
  · simp only [hEz, ↓reduceIte, ite_self, Finset.sum_const_zero]

/-- Exact independent graph union coupling: if `G₁ ~ G(n, p₁)` and `G₂ ~ G(n, p₂)` are independent,
then `G₁ ∪ G₂ ~ G(n, p₁ + p₂ - p₁ * p₂)`. -/
theorem erProb_union_indep (n : Nat) (p₁ p₂ : ℝ) (E : UGraph n → Prop) :
    ∑ G₁ : UGraph n, bernoulliWeight p₁ G₁ *
      erProb n p₂ (fun G₂ => E (graphUnion G₁ G₂)) =
    erProb n (p₁ + p₂ - p₁ * p₂) E :=
  bernoulliProb_union_indep p₁ p₂ E

/-! ## Section 3: Graph Patterns, Balanced Subgraph Density, & Threshold Potentials -/

/-- The set of non-isolated vertices incident to at least one edge of `H`. -/
def patternVerts {n : Nat} (H : Finset (UndirEdge n)) : Finset (Fin n) :=
  H.biUnion fun e => {e.val.1, e.val.2}

/-- Membership characterization of `patternVerts H`. -/
theorem mem_patternVerts {n : Nat} {H : Finset (UndirEdge n)} {u : Fin n} :
    u ∈ patternVerts H ↔ ∃ e ∈ H, u = e.val.1 ∨ u = e.val.2 := by
  simp [patternVerts]

/-- Empty edge set has empty vertex support. -/
@[simp] theorem patternVerts_empty {n : Nat} :
    patternVerts (∅ : Finset (UndirEdge n)) = ∅ := by
  simp [patternVerts]

/-- Single edge `{e}` has exactly 2 non-isolated vertices `{e.1, e.2}`. -/
theorem card_patternVerts_singleton {n : Nat} (e : UndirEdge n) :
    (patternVerts ({e} : Finset (UndirEdge n))).card = 2 := by
  simp [patternVerts, Finset.card_pair (ne_of_lt e.property)]

/-- `patternVerts` is monotone under edge inclusion. -/
theorem patternVerts_mono {n : Nat} {H₁ H₂ : Finset (UndirEdge n)} (h : H₁ ⊆ H₂) :
    patternVerts H₁ ⊆ patternVerts H₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- `patternVerts` distributes over edge unions. -/
theorem patternVerts_union {n : Nat} (H₁ H₂ : Finset (UndirEdge n)) :
    patternVerts (H₁ ∪ H₂) = patternVerts H₁ ∪ patternVerts H₂ :=
  Finset.union_biUnion

/-- Every edge of `H` lies inside `cliqueEdges (patternVerts H)`. -/
theorem subset_cliqueEdges_patternVerts {n : Nat} (H : Finset (UndirEdge n)) :
    H ⊆ cliqueEdges (patternVerts H) := by
  intro e he
  rw [mem_cliqueEdges]
  exact ⟨mem_patternVerts.mpr ⟨e, he, Or.inl rfl⟩, mem_patternVerts.mpr ⟨e, he, Or.inr rfl⟩⟩

/-- Any simple graph pattern `H` has at most `(patternVerts H).card.choose 2` edges. -/
theorem card_edges_le_choose_two {n : Nat} (H : Finset (UndirEdge n)) :
    H.card ≤ (patternVerts H).card.choose 2 := by
  calc H.card
      ≤ (cliqueEdges (patternVerts H)).card :=
        Finset.card_le_card (subset_cliqueEdges_patternVerts H)
    _ = (patternVerts H).card.choose 2 := card_cliqueEdges (patternVerts H)

/-- Any nonempty edge pattern has at least `2` non-isolated vertices. -/
theorem two_le_card_patternVerts_of_nonempty {n : Nat} {H : Finset (UndirEdge n)}
    (hne : H.Nonempty) : 2 ≤ (patternVerts H).card := by
  obtain ⟨e, he⟩ := hne
  have hsub : patternVerts ({e} : Finset (UndirEdge n)) ⊆ patternVerts H :=
    patternVerts_mono (Finset.singleton_subset_iff.mpr he)
  rw [← card_patternVerts_singleton e]
  exact Finset.card_le_card hsub

/-- Non-isolated vertices of `cliqueEdges S` equal `S` whenever `2 ≤ S.card`. -/
theorem patternVerts_cliqueEdges {n : Nat} {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    patternVerts (cliqueEdges S) = S := by
  ext u
  rw [mem_patternVerts]
  constructor
  · rintro ⟨e, he, rfl | rfl⟩
    · exact (mem_cliqueEdges S e).mp he |>.1
    · exact (mem_cliqueEdges S e).mp he |>.2
  · intro hu
    have hgt : 1 < S.card := by omega
    obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne hgt u
    refine ⟨mkUndirEdge u v huv.symm, ?_, ?_⟩
    · rw [mem_cliqueEdges]
      unfold mkUndirEdge
      by_cases hlt : u < v <;> simp [hlt, hu, hv]
    · unfold mkUndirEdge
      by_cases hlt : u < v <;> simp [hlt]

/-- Edge density `|E(H)| / |V*(H)|` of a graph pattern `H` (0 when `V*(H) = ∅`). -/
noncomputable def edgeDensity {n : Nat} (H : Finset (UndirEdge n)) : ℝ :=
  (H.card : ℝ) / ((patternVerts H).card : ℝ)

/-- Balanced maximum subgraph density `m(H) = max_{H' ⊆ H} |E(H')| / |V*(H')|`. -/
noncomputable def maxSubgraphDensity {n : Nat} (H : Finset (UndirEdge n)) : ℝ :=
  let subs := H.powerset.filter fun H' => (patternVerts H').Nonempty
  if h : subs.Nonempty then subs.sup' h edgeDensity else 0

/-- Exact edge density of a `k`-clique (`k ≥ 2`) equals `(k - 1) / 2`. -/
theorem edgeDensity_cliqueEdges {n : Nat} {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    edgeDensity (cliqueEdges S) = ((S.card : ℝ) - 1) / 2 := by
  unfold edgeDensity
  rw [card_cliqueEdges, patternVerts_cliqueEdges hS, Nat.choose_two_right]
  have hpos : (S.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.card ≠ 0)
  have hcast : ((S.card * (S.card - 1) / 2 : Nat) : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 := by
    have heven : 2 ∣ S.card * (S.card - 1) := Nat.even_mul_pred_self S.card |>.two_dvd
    rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    norm_num
  rw [hcast]
  field_simp [hpos]

/-- Every `k`-clique (`k ≥ 2`) is strictly balanced with exact threshold density `m(K_k) = (k-1)/2`. -/
theorem maxSubgraphDensity_cliqueEdges {n : Nat} {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    maxSubgraphDensity (cliqueEdges S) = ((S.card : ℝ) - 1) / 2 := by
  unfold maxSubgraphDensity
  have hneS : (patternVerts (cliqueEdges S)).Nonempty := by
    rw [patternVerts_cliqueEdges hS]
    exact Finset.card_pos.mp (by omega)
  have hmem : cliqueEdges S ∈ (cliqueEdges S).powerset.filter (fun H' => (patternVerts H').Nonempty) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hneS⟩
  have hne : ((cliqueEdges S).powerset.filter fun H' => (patternVerts H').Nonempty).Nonempty :=
    ⟨cliqueEdges S, hmem⟩
  dsimp only
  split_ifs
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro H' hH'
    have hH'sub : H' ⊆ cliqueEdges S := Finset.mem_powerset.mp (Finset.mem_filter.mp hH').1
    have hH'ne : (patternVerts H').Nonempty := (Finset.mem_filter.mp hH').2
    have hvpos : 0 < (patternVerts H').card := Finset.card_pos.mpr hH'ne
    have hvle : (patternVerts H').card ≤ S.card := by
      have hsubV : patternVerts H' ⊆ patternVerts (cliqueEdges S) := patternVerts_mono hH'sub
      rw [patternVerts_cliqueEdges hS] at hsubV
      exact Finset.card_le_card hsubV
    have he : H'.card ≤ (patternVerts H').card.choose 2 := card_edges_le_choose_two H'
    unfold edgeDensity
    have hv_real_pos : (0 : ℝ) < ((patternVerts H').card : ℝ) := by exact_mod_cast hvpos
    rw [div_le_iff₀ hv_real_pos]
    have hchoose : ((patternVerts H').card.choose 2 : ℝ) =
        ((patternVerts H').card : ℝ) * (((patternVerts H').card : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ (patternVerts H').card * ((patternVerts H').card - 1) :=
        Nat.even_mul_pred_self _ |>.two_dvd
      rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      norm_num
    have hle1 : (H'.card : ℝ) ≤ ((patternVerts H').card.choose 2 : ℝ) := by exact_mod_cast he
    have hvleR : ((patternVerts H').card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hvle
    nlinarith
  · rw [← edgeDensity_cliqueEdges hS]
    exact Finset.le_sup' edgeDensity hmem

/-- Rossman's threshold potential `Φ_k(H) = |V*(H)| - (2 / (k - 1)) * |E(H)|`. -/
noncomputable def thresholdPotential {n : Nat} (k : Nat) (H : Finset (UndirEdge n)) : ℝ :=
  ((patternVerts H).card : ℝ) - (2 / ((k : ℝ) - 1)) * (H.card : ℝ)

/-- Small graph pattern: at most `k / 2` non-isolated vertices. -/
def IsSmallPattern {n : Nat} (k : Nat) (H : Finset (UndirEdge n)) : Prop :=
  (patternVerts H).card ≤ k / 2

/-- Medium graph pattern: strictly more than `k / 2` non-isolated vertices, expressible as the
union of two small patterns. -/
def IsMediumPattern {n : Nat} (k : Nat) (H : Finset (UndirEdge n)) : Prop :=
  k / 2 < (patternVerts H).card ∧
    ∃ H₁ H₂ : Finset (UndirEdge n), IsSmallPattern k H₁ ∧ IsSmallPattern k H₂ ∧ H = H₁ ∪ H₂

/-- Small-or-medium graph pattern (`IsSmallPattern k H ∨ IsMediumPattern k H`). -/
def IsSmallOrMedium {n : Nat} (k : Nat) (H : Finset (UndirEdge n)) : Prop :=
  IsSmallPattern k H ∨ IsMediumPattern k H

/-- Empty pattern is small for every `k`. -/
theorem isSmallPattern_empty {n : Nat} (k : Nat) :
    IsSmallPattern k (∅ : Finset (UndirEdge n)) := by
  simp [IsSmallPattern]

/-- Single edge `{e}` is small whenever `4 ≤ k`. -/
theorem isSmallPattern_singleton {n k : Nat} (hk : 4 ≤ k) (e : UndirEdge n) :
    IsSmallPattern k ({e} : Finset (UndirEdge n)) := by
  unfold IsSmallPattern
  rw [card_patternVerts_singleton]
  omega

/-- Every union of two small patterns is small-or-medium. -/
theorem isSmallOrMedium_union_small {n k : Nat} {H₁ H₂ : Finset (UndirEdge n)}
    (h1 : IsSmallPattern k H₁) (h2 : IsSmallPattern k H₂) :
    IsSmallOrMedium k (H₁ ∪ H₂) := by
  by_cases hle : (patternVerts (H₁ ∪ H₂)).card ≤ k / 2
  · exact Or.inl hle
  · exact Or.inr ⟨lt_of_not_ge hle, H₁, H₂, h1, h2, rfl⟩

/-- `IsSmallOrMedium` is downward-closed under edge subsets (`H₀ ⊆ H`). -/
theorem isSmallOrMedium_subset {n k : Nat} {H₀ H : Finset (UndirEdge n)}
    (hsub : H₀ ⊆ H) (hH : IsSmallOrMedium k H) : IsSmallOrMedium k H₀ := by
  rcases hH with hsmall | ⟨_, H₁, H₂, h1, h2, rfl⟩
  · left
    exact le_trans (Finset.card_le_card (patternVerts_mono hsub)) hsmall
  · have h1' : IsSmallPattern k (H₀ ∩ H₁) :=
      le_trans (Finset.card_le_card (patternVerts_mono Finset.inter_subset_right)) h1
    have h2' : IsSmallPattern k (H₀ ∩ H₂) :=
      le_trans (Finset.card_le_card (patternVerts_mono Finset.inter_subset_right)) h2
    have heq : H₀ = (H₀ ∩ H₁) ∪ (H₀ ∩ H₂) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro he
        rcases Finset.mem_union.mp (hsub he) with he1 | he2
        · exact Or.inl ⟨he, he1⟩
        · exact Or.inr ⟨he, he2⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    rw [heq]
    exact isSmallOrMedium_union_small h1' h2'

/-- Every small-or-medium pattern has at most `k` non-isolated vertices. -/
theorem card_patternVerts_le_of_smallOrMedium {n k : Nat} {H : Finset (UndirEdge n)}
    (hH : IsSmallOrMedium k H) : (patternVerts H).card ≤ k := by
  rcases hH with hsmall | ⟨_, H₁, H₂, h1, h2, rfl⟩
  · unfold IsSmallPattern at hsmall; omega
  · rw [patternVerts_union]
    have hle := Finset.card_union_le (patternVerts H₁) (patternVerts H₂)
    unfold IsSmallPattern at h1 h2
    omega

/-- Every small-or-medium pattern has at most `k * k` edges (in fact `≤ k.choose 2`). -/
theorem card_edges_le_of_smallOrMedium {n k : Nat} {H : Finset (UndirEdge n)}
    (hH : IsSmallOrMedium k H) : H.card ≤ k.choose 2 := by
  have hv := card_patternVerts_le_of_smallOrMedium hH
  exact le_trans (card_edges_le_choose_two H) (Nat.choose_le_choose 2 hv)

/-- Exact threshold potential lower bound for nonempty small patterns (`k ≥ 4`):
`Φ_k(H) ≥ 4 / 3`. -/
theorem thresholdPotential_small_ge {n k : Nat} (hk : 4 ≤ k) {H : Finset (UndirEdge n)}
    (hne : H.Nonempty) (hsmall : IsSmallPattern k H) :
    (4 : ℝ) / 3 ≤ thresholdPotential k H := by
  unfold thresholdPotential
  have hv2 : 2 ≤ (patternVerts H).card := two_le_card_patternVerts_of_nonempty hne
  have hvs : (patternVerts H).card ≤ k / 2 := hsmall
  have he : H.card ≤ (patternVerts H).card.choose 2 := card_edges_le_choose_two H
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hvR : (2 : ℝ) ≤ ((patternVerts H).card : ℝ) := by exact_mod_cast hv2
  have hvle : 2 * ((patternVerts H).card : ℝ) ≤ (k : ℝ) := by
    have : 2 * (patternVerts H).card ≤ k := by omega
    exact_mod_cast this
  have hchoose : ((patternVerts H).card.choose 2 : ℝ) =
      ((patternVerts H).card : ℝ) * (((patternVerts H).card : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ (patternVerts H).card * ((patternVerts H).card - 1) :=
      Nat.even_mul_pred_self _ |>.two_dvd
    rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    norm_num
  have heR : (H.card : ℝ) ≤ ((patternVerts H).card : ℝ) * (((patternVerts H).card : ℝ) - 1) / 2 := by
    rw [← hchoose]; exact_mod_cast he
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hstep1 : ((patternVerts H).card : ℝ) -
      (2 / ((k : ℝ) - 1)) * (((patternVerts H).card : ℝ) * (((patternVerts H).card : ℝ) - 1) / 2) ≤
      ((patternVerts H).card : ℝ) - (2 / ((k : ℝ) - 1)) * (H.card : ℝ) := by
    have hpos2 : 0 ≤ 2 / ((k : ℝ) - 1) := div_nonneg (by norm_num) (le_of_lt hk1)
    nlinarith
  refine le_trans ?_ hstep1
  -- Show `4 / 3 ≤ v - (2 / (k - 1)) * (v * (v - 1) / 2) = v * (k - v) / (k - 1)`.
  have hsim : ((patternVerts H).card : ℝ) -
      (2 / ((k : ℝ) - 1)) * (((patternVerts H).card : ℝ) * (((patternVerts H).card : ℝ) - 1) / 2) =
      ((patternVerts H).card : ℝ) * ((k : ℝ) - ((patternVerts H).card : ℝ)) / ((k : ℝ) - 1) := by
    field_simp [ne_of_gt hk1]; ring
  rw [hsim, le_div_iff₀ hk1]
  -- Parabola `v * (k - v)` on `2 ≤ v ≤ k / 2` attains minimum at `v = 2`, giving `2(k - 2) ≥ (4/3)(k - 1)`.
  have hparab : 2 * ((k : ℝ) - 2) ≤
      ((patternVerts H).card : ℝ) * ((k : ℝ) - ((patternVerts H).card : ℝ)) := by
    nlinarith
  linarith

/-- Rossman's key medium-pattern potential bound (`k ≥ 4`): every medium pattern `H = H₁ ∪ H₂`
satisfies `Φ_k(H) ≥ (k + 1) / 4` (strictly exceeding `k / 4` by `+ 1/4`, which absorbs polylog factors!). -/
theorem thresholdPotential_medium_ge {n k : Nat} (hk : 4 ≤ k) {H : Finset (UndirEdge n)}
    (hmed : IsMediumPattern k H) :
    ((k : ℝ) + 1) / 4 ≤ thresholdPotential k H := by
  obtain ⟨hvgt, H₁, H₂, h1, h2, rfl⟩ := hmed
  let s : Nat := k / 2
  let V₁ := patternVerts H₁
  let V₂ := patternVerts H₂
  let v₁ : Nat := V₁.card
  let v₂ : Nat := V₂.card
  let r : Nat := (V₁ ∩ V₂).card
  let v : Nat := (V₁ ∪ V₂).card
  have hv_eq : (patternVerts (H₁ ∪ H₂)).card = v := by rw [patternVerts_union]
  have hv_inc : v + r = v₁ + v₂ := Finset.card_union_add_card_inter V₁ V₂
  have hv1s : v₁ ≤ s := h1
  have hv2s : v₂ ≤ s := h2
  have hrv1 : r ≤ v₁ := Finset.card_le_card Finset.inter_subset_left
  have hrv2 : r ≤ v₂ := Finset.card_le_card Finset.inter_subset_right
  have hv_gt_s : s < v := by rw [← hv_eq]; exact hvgt
  -- Edge upper bound: `|H₁ ∪ H₂| ≤ C(v₁, 2) + C(v₂, 2) - C(r, 2)` via `cliqueEdges V₁ ∪ cliqueEdges V₂`.
  have he_le : (H₁ ∪ H₂).card + r.choose 2 ≤ v₁.choose 2 + v₂.choose 2 := by
    have hsub : H₁ ∪ H₂ ⊆ cliqueEdges V₁ ∪ cliqueEdges V₂ :=
      Finset.union_subset_union (subset_cliqueEdges_patternVerts H₁)
        (subset_cliqueEdges_patternVerts H₂)
    have hinter : cliqueEdges (V₁ ∩ V₂) = cliqueEdges V₁ ∩ cliqueEdges V₂ := by
      ext e; simp [mem_cliqueEdges]; tauto
    have hcard := Finset.card_union_add_card_inter (cliqueEdges V₁) (cliqueEdges V₂)
    rw [← hinter, card_cliqueEdges, card_cliqueEdges, card_cliqueEdges] at hcard
    have hle1 := Finset.card_le_card hsub
    dsimp only [r, v₁, v₂] at *
    omega
  -- Translate to `ℝ` and use the exact parabola identity!
  have h2choose : ∀ m : Nat, 2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    intro m
    rw [Nat.choose_two_right]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have heven : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      norm_num
      ring
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have he_real : 2 * ((H₁ ∪ H₂).card : ℝ) ≤
      (v₁ : ℝ) * ((v₁ : ℝ) - 1) + (v₂ : ℝ) * ((v₂ : ℝ) - 1) - (r : ℝ) * ((r : ℝ) - 1) := by
    have hcast : ((H₁ ∪ H₂).card : ℝ) + (r.choose 2 : ℝ) ≤
        (v₁.choose 2 : ℝ) + (v₂.choose 2 : ℝ) := by exact_mod_cast he_le
    linarith [h2choose v₁, h2choose v₂, h2choose r]
  have hv_incR : (v : ℝ) + (r : ℝ) = (v₁ : ℝ) + (v₂ : ℝ) := by exact_mod_cast hv_inc
  -- Now lower-bound `(k - 1) * Φ_k(H₁ ∪ H₂) = (k - 1) * v - 2 * |E|`.
  unfold thresholdPotential
  rw [hv_eq]
  have hrew : (v : ℝ) - (2 / ((k : ℝ) - 1)) * ((H₁ ∪ H₂).card : ℝ) =
      (((k : ℝ) - 1) * (v : ℝ) - 2 * ((H₁ ∪ H₂).card : ℝ)) / ((k : ℝ) - 1) := by
    field_simp [ne_of_gt hk1]
  rw [hrew, div_le_div_iff₀ (by norm_num) hk1]
  -- Need `((k + 1) * (k - 1)) ≤ 4 * ((k - 1) * v - 2 * |E|)`.
  -- From `he_real` and `v = v₁ + v₂ - r`:
  -- `(k - 1) * v - 2 * |E| ≥ v₁*(k - v₁) + v₂*(k - v₂) - r*(k - r)`.
  have hnum_ge : (v₁ : ℝ) * ((k : ℝ) - (v₁ : ℝ)) + (v₂ : ℝ) * ((k : ℝ) - (v₂ : ℝ)) -
      (r : ℝ) * ((k : ℝ) - (r : ℝ)) ≤ ((k : ℝ) - 1) * (v : ℝ) - 2 * ((H₁ ∪ H₂).card : ℝ) := by
    nlinarith
  -- Set `u = v₁ + v₂ - s = v + r - s`. Then `r + 1 ≤ u ≤ s` and
  -- `f(v₁) + f(v₂) - f(r) = f(s) + (f(u) - f(r)) + 2*(s - v₁)*(s - v₂) ≥ s*(k - s) + 1`!
  let u : Nat := v + r - s
  have hu_ge : r + 1 ≤ u := by omega
  have hu_le : u ≤ s := by omega
  have hu_sum : (u : ℝ) + (s : ℝ) = (v₁ : ℝ) + (v₂ : ℝ) := by
    have : u + s = v₁ + v₂ := by omega
    exact_mod_cast this
  have h2s_le : 2 * s ≤ k := by omega
  have h2s_ge : k - 1 ≤ 2 * s := by omega
  have hident : (v₁ : ℝ) * ((k : ℝ) - (v₁ : ℝ)) + (v₂ : ℝ) * ((k : ℝ) - (v₂ : ℝ)) -
      (r : ℝ) * ((k : ℝ) - (r : ℝ)) =
      (s : ℝ) * ((k : ℝ) - (s : ℝ)) + ((u : ℝ) - (r : ℝ)) * ((k : ℝ) - (u : ℝ) - (r : ℝ)) +
        2 * ((s : ℝ) - (v₁ : ℝ)) * ((s : ℝ) - (v₂ : ℝ)) := by
    nlinarith
  have hterm_quad : 0 ≤ 2 * ((s : ℝ) - (v₁ : ℝ)) * ((s : ℝ) - (v₂ : ℝ)) := by
    have h1R : (v₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hv1s
    have h2R : (v₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hv2s
    nlinarith
  have hterm_diff : (1 : ℝ) ≤ ((u : ℝ) - (r : ℝ)) * ((k : ℝ) - (u : ℝ) - (r : ℝ)) := by
    have hur : (1 : ℝ) ≤ (u : ℝ) - (r : ℝ) := by
      have : r + 1 ≤ u := hu_ge
      have hcast : (r : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast this
      linarith
    have hkur : (1 : ℝ) ≤ (k : ℝ) - (u : ℝ) - (r : ℝ) := by
      have : u + r + 1 ≤ k := by omega
      have hcast : (u : ℝ) + (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  have hsks : (k : ℝ) ^ 2 - 1 ≤ 4 * ((s : ℝ) * ((k : ℝ) - (s : ℝ))) := by
    have hparity : (2 * s = k) ∨ (2 * s + 1 = k) := by omega
    rcases hparity with hev | hodd
    · have hevR : 2 * (s : ℝ) = (k : ℝ) := by exact_mod_cast hev
      nlinarith
    · have hoddR : 2 * (s : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hodd
      nlinarith
  nlinarith

/-- Finite set of all small-or-medium graph patterns on `n` vertices for threshold parameter `k`. -/
noncomputable def smallOrMediumPatterns (n k : Nat) : Finset (Finset (UndirEdge n)) := by
  classical
  exact (Finset.univ : Finset (Finset (UndirEdge n))).filter fun H => IsSmallOrMedium k H

/-- Explicit upper bound on the number of small-or-medium patterns:
`|smallOrMediumPatterns n k| ≤ (n + 1) ^ k * 2 ^ (k.choose 2)`. -/
theorem card_smallOrMediumPatterns_le (n k : Nat) :
    (smallOrMediumPatterns n k).card ≤ (n + 1) ^ k * 2 ^ (k.choose 2) := by
  classical
  -- Map each `H ∈ smallOrMediumPatterns n k` into the finite sigma set of `(V, H)` with `|V| ≤ k`
  -- and `H ⊆ cliqueEdges V`.
  let smallVerts : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun V => V.card ≤ k
  let pairs := smallVerts.sigma fun V => (cliqueEdges V).powerset
  have hcard_le : (smallOrMediumPatterns n k).card ≤ pairs.card := by
    refine Finset.card_le_card_of_injOn (fun H => ⟨patternVerts H, H⟩) ?_ ?_
    · intro H hH
      have hsm : IsSmallOrMedium k H := (Finset.mem_filter.mp hH).2
      simp only [pairs, smallVerts, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_powerset]
      exact ⟨card_patternVerts_le_of_smallOrMedium hsm, subset_cliqueEdges_patternVerts H⟩
    · intro H₁ _ H₂ _ heq
      exact congrArg Sigma.snd heq
  have hpairs_le : pairs.card ≤ smallVerts.card * 2 ^ (k.choose 2) := by
    rw [Finset.card_sigma]
    calc ∑ V ∈ smallVerts, (cliqueEdges V).powerset.card
        ≤ ∑ _V ∈ smallVerts, 2 ^ (k.choose 2) := by
          refine Finset.sum_le_sum fun V hV => ?_
          rw [Finset.card_powerset, card_cliqueEdges]
          have hVk : V.card ≤ k := (Finset.mem_filter.mp hV).2
          exact Nat.pow_le_pow_right (by norm_num) (Nat.choose_le_choose 2 hVk)
      _ = smallVerts.card * 2 ^ (k.choose 2) := by rw [Finset.sum_const, smul_eq_mul]
  -- Bound `smallVerts.card ≤ (n + 1) ^ k` via surjection from `Fin k → Option (Fin n)`.
  have hverts_le : smallVerts.card ≤ (n + 1) ^ k := by
    let toVertSet (f : Fin k → Option (Fin n)) : Finset (Fin n) :=
      Finset.univ.biUnion fun i => match f i with | none => ∅ | some v => {v}
    have hsurj : smallVerts ⊆ Finset.univ.image toVertSet := by
      intro V hV
      have hVk : V.card ≤ k := (Finset.mem_filter.mp hV).2
      rw [Finset.mem_image]
      let L := V.toList
      have hLlen : L.length ≤ k := by rw [Finset.length_toList]; exact hVk
      refine ⟨fun i => L[i.val]?, Finset.mem_univ _, ?_⟩
      ext u
      simp only [toVertSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        cases hopt : L[i.val]? with
        | none => rw [hopt] at hi; simp at hi
        | some v =>
            rw [hopt] at hi
            have huv : u = v := Finset.mem_singleton.mp hi
            subst huv
            exact Finset.mem_toList.mp (List.mem_of_getElem? hopt)
      · intro hu
        have huL : u ∈ L := Finset.mem_toList.mpr hu
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huL
        refine ⟨⟨j, Nat.lt_of_lt_of_le hj hLlen⟩, ?_⟩
        simp [List.getElem?_eq_getElem hj]
    calc smallVerts.card
        ≤ (Finset.univ.image toVertSet).card := Finset.card_le_card hsurj
      _ ≤ (Finset.univ : Finset (Fin k → Option (Fin n))).card := Finset.card_image_le
      _ = (n + 1) ^ k := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
            Fintype.card_fin]
  exact le_trans hcard_le (le_trans hpairs_le (Nat.mul_le_mul_right _ hverts_le))

/-! ## Section 4: Threshold `k`-Clique Moments & Planted-Clique Cauchy–Schwarz Bridge -/

/-- The family of all `k`-element vertex subsets of `Fin n`. -/
def kSubsets (n k : Nat) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

/-- Cardinality of `kSubsets n k` equals `n.choose k`. -/
theorem card_kSubsets (n k : Nat) : (kSubsets n k).card = n.choose k := by
  simp [kSubsets, Finset.card_powersetCard]

/-- Uniform probability over random `k`-cliques `K ~ kSubsets n k` of a graph predicate `E`. -/
noncomputable def randomCliqueProb (n k : Nat) (E : UGraph n → Prop) : ℝ := by
  classical
  exact (((kSubsets n k).filter fun S => E (cliqueGraph S)).card : ℝ) / ((n.choose k : Nat) : ℝ)

/-- Number of `k`-cliques contained in `G : UGraph n`. -/
def cliqueCount (n k : Nat) (G : UGraph n) : Nat :=
  ((kSubsets n k).filter fun S => containsEdges (cliqueEdges S) G).card

/-- `kCliqueBool n k G = true` iff `0 < cliqueCount n k G`. -/
theorem kCliqueBool_eq_true_iff_cliqueCount_pos (n k : Nat) (G : UGraph n) :
    kCliqueBool n k G = true ↔ 0 < cliqueCount n k G := by
  simp [kCliqueBool, cliqueCount, Finset.card_pos, Finset.Nonempty, kSubsets,
    Finset.mem_powersetCard]

/-- Exact first moment of `cliqueCount n k` on `G(n, p)`:
`E[X_k] = C(n, k) * p ^ C(k, 2)`. -/
theorem erExpect_cliqueCount (n k : Nat) (p : ℝ) :
    erExpect n p (fun G => (cliqueCount n k G : ℝ)) =
      (n.choose k : ℝ) * p ^ (k.choose 2) := by
  classical
  unfold erExpect bernoulliExpect
  have hcount : ∀ G : UGraph n,
      (cliqueCount n k G : ℝ) = ∑ S ∈ kSubsets n k, if containsEdges (cliqueEdges S) G then (1 : ℝ) else 0 := by
    intro G
    simp [cliqueCount, Finset.sum_boole]
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ kSubsets n k,
      (∑ G : UGraph n, bernoulliWeight p G * if containsEdges (cliqueEdges S) G then (1 : ℝ) else 0) =
      p ^ (k.choose 2) := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hprob : (∑ G : UGraph n, bernoulliWeight p G *
        if containsEdges (cliqueEdges S) G then (1 : ℝ) else 0) =
        erProb n p (fun G => containsEdges (cliqueEdges S) G) := by
      unfold erProb bernoulliProb
      refine Finset.sum_congr rfl fun G _ => ?_
      split_ifs <;> ring
    rw [hprob, erProb_containsEdges, card_cliqueEdges, hScard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_kSubsets, nsmul_eq_mul]

/-- Markov first-moment upper bound on `k`-clique existence in `G(n, p)`. -/
theorem erProb_kClique_le_expect (n k : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    erProb n p (fun G => kCliqueBool n k G = true) ≤ (n.choose k : ℝ) * p ^ (k.choose 2) := by
  classical
  rw [← erExpect_cliqueCount]
  unfold erProb bernoulliProb erExpect bernoulliExpect
  refine Finset.sum_le_sum fun G _ => ?_
  have hw := bernoulliWeight_nonneg hp0 hp1 G
  by_cases hcl : kCliqueBool n k G = true
  · simp only [hcl, ↓reduceIte]
    have hpos : 1 ≤ cliqueCount n k G :=
      (kCliqueBool_eq_true_iff_cliqueCount_pos n k G).mp hcl
    have hposR : (1 : ℝ) ≤ (cliqueCount n k G : ℝ) := by exact_mod_cast hpos
    nlinarith
  · simp only [hcl, ↓reduceIte]
    exact mul_nonneg hw (Nat.cast_nonneg _)

/-- Finite Cauchy–Schwarz (Paley–Zygmund) lower bound on `k`-clique existence in `G(n, p)`:
`E[X_k]² ≤ Pr[kCliqueBool = true] * E[X_k²]`. -/
theorem erProb_kClique_ge_paley_zygmund (n k : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (erExpect n p (fun G => (cliqueCount n k G : ℝ))) ^ 2 ≤
      erProb n p (fun G => kCliqueBool n k G = true) *
        erExpect n p (fun G => (cliqueCount n k G : ℝ) ^ 2) := by
  classical
  let f (G : UGraph n) : ℝ :=
    if kCliqueBool n k G = true then Real.sqrt (bernoulliWeight p G) else 0
  let g (G : UGraph n) : ℝ :=
    Real.sqrt (bernoulliWeight p G) * (cliqueCount n k G : ℝ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (UGraph n)) f g
  have hfg : (∑ G : UGraph n, f G * g G) = erExpect n p (fun G => (cliqueCount n k G : ℝ)) := by
    unfold erExpect bernoulliExpect
    refine Finset.sum_congr rfl fun G _ => ?_
    have hw := bernoulliWeight_nonneg hp0 hp1 G
    by_cases hcl : kCliqueBool n k G = true
    · simp only [f, g, hcl, ↓reduceIte]
      calc Real.sqrt (bernoulliWeight p G) * (Real.sqrt (bernoulliWeight p G) * (cliqueCount n k G : ℝ))
          = (Real.sqrt (bernoulliWeight p G) * Real.sqrt (bernoulliWeight p G)) * (cliqueCount n k G : ℝ) := by ring
        _ = bernoulliWeight p G * (cliqueCount n k G : ℝ) := by rw [Real.mul_self_sqrt hw]
    · simp only [f, g, hcl, ↓reduceIte, zero_mul]
      have hz : cliqueCount n k G = 0 := by
        by_contra hne
        exact hcl ((kCliqueBool_eq_true_iff_cliqueCount_pos n k G).mpr (Nat.pos_of_ne_zero hne))
      simp [hz]
  have hf2 : (∑ G : UGraph n, f G ^ 2) = erProb n p (fun G => kCliqueBool n k G = true) := by
    unfold erProb bernoulliProb
    refine Finset.sum_congr rfl fun G _ => ?_
    have hw := bernoulliWeight_nonneg hp0 hp1 G
    by_cases hcl : kCliqueBool n k G = true
    · simp [f, hcl, Real.sq_sqrt hw]
    · simp [f, hcl]
  have hg2 : (∑ G : UGraph n, g G ^ 2) = erExpect n p (fun G => (cliqueCount n k G : ℝ) ^ 2) := by
    unfold erExpect bernoulliExpect
    refine Finset.sum_congr rfl fun G _ => ?_
    have hw := bernoulliWeight_nonneg hp0 hp1 G
    simp only [g, mul_pow, Real.sq_sqrt hw]
  rwa [hfg, hf2, hg2] at hcs

/-- Exact second moment of `cliqueCount n k` on `G(n, p)` over pairs `(S, T)` of `k`-subsets. -/
theorem erExpect_cliqueCount_sq (n k : Nat) (p : ℝ) :
    erExpect n p (fun G => (cliqueCount n k G : ℝ) ^ 2) =
      ∑ S ∈ kSubsets n k, ∑ T ∈ kSubsets n k,
        p ^ (2 * k.choose 2 - (S ∩ T).card.choose 2) := by
  classical
  unfold erExpect bernoulliExpect
  have hsq : ∀ G : UGraph n,
      (cliqueCount n k G : ℝ) ^ 2 =
        ∑ S ∈ kSubsets n k, ∑ T ∈ kSubsets n k,
          if containsEdges (cliqueEdges S ∪ cliqueEdges T) G then (1 : ℝ) else 0 := by
    intro G
    have hcount : (cliqueCount n k G : ℝ) =
        ∑ S ∈ kSubsets n k, if containsEdges (cliqueEdges S) G then (1 : ℝ) else 0 := by
      simp [cliqueCount, Finset.sum_boole]
    rw [hcount, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hiff : containsEdges (cliqueEdges S ∪ cliqueEdges T) G ↔
        containsEdges (cliqueEdges S) G ∧ containsEdges (cliqueEdges T) G := by
      simp only [containsEdges, Finset.mem_union]
      exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
        fun ⟨h1, h2⟩ e he => he.elim (h1 e) (h2 e)⟩
    by_cases h1 : containsEdges (cliqueEdges S) G <;>
    by_cases h2 : containsEdges (cliqueEdges T) G <;>
    simp [hiff, h1, h2]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hprob : (∑ G : UGraph n, bernoulliWeight p G *
      if containsEdges (cliqueEdges S ∪ cliqueEdges T) G then (1 : ℝ) else 0) =
      erProb n p (fun G => containsEdges (cliqueEdges S ∪ cliqueEdges T) G) := by
    unfold erProb bernoulliProb
    refine Finset.sum_congr rfl fun G _ => ?_
    split_ifs <;> ring
  rw [hprob, erProb_containsEdges]
  congr 1
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
  have hinter : cliqueEdges (S ∩ T) = cliqueEdges S ∩ cliqueEdges T := by
    ext e; simp [mem_cliqueEdges]; tauto
  have hcard := Finset.card_union_add_card_inter (cliqueEdges S) (cliqueEdges T)
  rw [← hinter, card_cliqueEdges, card_cliqueEdges, card_cliqueEdges, hScard, hTcard] at hcard
  omega

/-- Exact planted-clique conditioning identity: for any graph predicate `E`,
`E_G[1_{E(G)} * X_k(G)] = p ^ C(k, 2) * ∑_{S ∈ kSubsets n k} Pr_G[E(G ∪ K_S)]`. -/
theorem erExpect_indicator_mul_cliqueCount (n k : Nat) (p : ℝ)
    (E : UGraph n → Prop) [DecidablePred E] :
    erExpect n p (fun G => (if E G then (1 : ℝ) else 0) * (cliqueCount n k G : ℝ)) =
      p ^ (k.choose 2) * ∑ S ∈ kSubsets n k, erProb n p (fun G => E (graphUnion G (cliqueGraph S))) := by
  classical
  unfold erExpect bernoulliExpect
  have hrew : ∀ G : UGraph n,
      (if E G then (1 : ℝ) else 0) * (cliqueCount n k G : ℝ) =
        ∑ S ∈ kSubsets n k, if containsEdges (cliqueEdges S) G ∧ E G then (1 : ℝ) else 0 := by
    intro G
    have hcount : (cliqueCount n k G : ℝ) =
        ∑ S ∈ kSubsets n k, if containsEdges (cliqueEdges S) G then (1 : ℝ) else 0 := by
      simp [cliqueCount, Finset.sum_boole]
    rw [hcount, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h1 : E G <;> by_cases h2 : containsEdges (cliqueEdges S) G <;> simp [h1, h2]
  simp_rw [hrew, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hprob : (∑ G : UGraph n, bernoulliWeight p G *
      if containsEdges (cliqueEdges S) G ∧ E G then (1 : ℝ) else 0) =
      erProb n p (fun G => containsEdges (cliqueEdges S) G ∧ E G) := by
    unfold erProb bernoulliProb
    refine Finset.sum_congr rfl fun G _ => ?_
    split_ifs <;> ring
  rw [hprob, erProb_cond_containsEdges, card_cliqueEdges, hScard]
  rfl

/-- Exact finite Cauchy–Schwarz bridge between false negatives on `G(n, p)` and false negatives on
planted-clique graphs `G(n, p) ∪ K_S`:
`(p^C(k,2) * ∑_S Pr[E(G ∪ K_S)])² ≤ Pr[E(G) ∧ kCliqueBool(G) = true] * E[X_k²]`. -/
theorem planted_clique_false_neg_sq_le (n k : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : UGraph n → Prop) :
    (p ^ (k.choose 2) * ∑ S ∈ kSubsets n k, erProb n p (fun G => E (graphUnion G (cliqueGraph S)))) ^ 2 ≤
      erProb n p (fun G => E G ∧ kCliqueBool n k G = true) *
        erExpect n p (fun G => (cliqueCount n k G : ℝ) ^ 2) := by
  classical
  rw [← erExpect_indicator_mul_cliqueCount n k p E]
  let f (G : UGraph n) : ℝ :=
    if E G ∧ kCliqueBool n k G = true then Real.sqrt (bernoulliWeight p G) else 0
  let g (G : UGraph n) : ℝ :=
    Real.sqrt (bernoulliWeight p G) * (cliqueCount n k G : ℝ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (UGraph n)) f g
  have hfg : (∑ G : UGraph n, f G * g G) =
      erExpect n p (fun G => (if E G then (1 : ℝ) else 0) * (cliqueCount n k G : ℝ)) := by
    unfold erExpect bernoulliExpect
    refine Finset.sum_congr rfl fun G _ => ?_
    have hw := bernoulliWeight_nonneg hp0 hp1 G
    by_cases hE : E G
    · by_cases hcl : kCliqueBool n k G = true
      · simp only [f, g, hE, hcl, and_self, ↓reduceIte, one_mul]
        calc Real.sqrt (bernoulliWeight p G) *
              (Real.sqrt (bernoulliWeight p G) * (cliqueCount n k G : ℝ))
            = (Real.sqrt (bernoulliWeight p G) * Real.sqrt (bernoulliWeight p G)) *
                (cliqueCount n k G : ℝ) := by ring
          _ = bernoulliWeight p G * (cliqueCount n k G : ℝ) := by rw [Real.mul_self_sqrt hw]
      · simp only [f, g, hE, hcl, and_false, ↓reduceIte, zero_mul, one_mul]
        have hz : cliqueCount n k G = 0 := by
          by_contra hne
          exact hcl ((kCliqueBool_eq_true_iff_cliqueCount_pos n k G).mpr (Nat.pos_of_ne_zero hne))
        simp [hz]
    · simp [f, g, hE]
  have hf2 : (∑ G : UGraph n, f G ^ 2) = erProb n p (fun G => E G ∧ kCliqueBool n k G = true) := by
    unfold erProb bernoulliProb
    refine Finset.sum_congr rfl fun G _ => ?_
    have hw := bernoulliWeight_nonneg hp0 hp1 G
    by_cases h : E G ∧ kCliqueBool n k G = true <;> simp [f, h, Real.sq_sqrt hw]
  have hg2 : (∑ G : UGraph n, g G ^ 2) = erExpect n p (fun G => (cliqueCount n k G : ℝ) ^ 2) := by
    unfold erExpect bernoulliExpect
    refine Finset.sum_congr rfl fun G _ => ?_
    have hw := bernoulliWeight_nonneg hp0 hp1 G
    simp only [g, mul_pow, Real.sq_sqrt hw]
  rwa [hfg, hf2, hg2] at hcs

/-- Upper bound on the intersection-stratified second moment of `cliqueCount n k` at threshold
density `p = c * n ^ (-(2 / (k - 1)))` (`k ≥ 4`, `0 < c`, `p ≤ 1`):
`E[X_k²] ≤ μ² + μ + ((k ^ (2 * k) * c ^ (-k²)) / n) * μ²` (explicit finite threshold control!). -/
theorem erExpect_cliqueCount_sq_threshold_le {n k : Nat} (hk : 4 ≤ k) (hn : 2 * k ≤ n)
    {c p : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) (_hp1 : p ≤ 1)
    (hpeq : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) :
    let μ := (n.choose k : ℝ) * p ^ (k.choose 2)
    erExpect n p (fun G => (cliqueCount n k G : ℝ) ^ 2) ≤
      μ ^ 2 + μ +
        ((k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) * μ ^ 2 := by
  classical
  intro μ
  rw [erExpect_cliqueCount_sq]
  -- Stratify inner sum over `T ∈ kSubsets n k` by intersection cardinality `s = (S ∩ T).card`.
  have hinner : ∀ S ∈ kSubsets n k,
      (∑ T ∈ kSubsets n k, p ^ (2 * k.choose 2 - (S ∩ T).card.choose 2)) =
        ∑ s ∈ Finset.range (k + 1),
          (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) *
            p ^ (2 * k.choose 2 - s.choose 2) := by
    intro S _
    have hmaps : ∀ T ∈ kSubsets n k, (S ∩ T).card ∈ Finset.range (k + 1) := by
      intro T hT
      rw [Finset.mem_range]
      have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]]
    rw [Finset.sum_const, nsmul_eq_mul]
  -- Exact fiber count: `|{T ∈ kSubsets n k | |S ∩ T| = s}| = C(k, s) * C(n - k, k - s)`.
  have hfiber_card : ∀ S ∈ kSubsets n k, ∀ s ≤ k,
      ((kSubsets n k).filter fun T => (S ∩ T).card = s).card ≤
        k.choose s * (n - k).choose (k - s) := by
    intro S hS s hs
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let dom := S.powersetCard s ×ˢ (Finset.univ \ S).powersetCard (k - s)
    have hinj : ((kSubsets n k).filter fun T => (S ∩ T).card = s).card ≤ dom.card := by
      refine Finset.card_le_card_of_injOn (fun T => (S ∩ T, T \ S)) ?_ ?_
      · intro T hT
        have hTf := Finset.mem_filter.mp hT
        have hTcard : T.card = k := (Finset.mem_powersetCard.mp hTf.1).2
        simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_left, hTf.2⟩, ⟨?_, ?_⟩⟩
        · intro u hu
          have hmem := Finset.mem_sdiff.mp hu
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem.2⟩
        · have hpart := Finset.card_sdiff_add_card_inter T S
          rw [Finset.inter_comm] at hpart
          omega
      · intro T₁ _ T₂ _ heq
        have h1 : S ∩ T₁ = S ∩ T₂ := congrArg Prod.fst heq
        have h2 : T₁ \ S = T₂ \ S := congrArg Prod.snd heq
        have hrecon : ∀ T : Finset (Fin n), T = (S ∩ T) ∪ (T \ S) := by
          intro T; ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [hrecon T₁, hrecon T₂, h1, h2]
    have hdom_card : dom.card = k.choose s * (n - k).choose (k - s) := by
      simp only [dom, Finset.card_product, Finset.card_powersetCard, hScard,
        Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    exact le_trans hinj (le_of_eq hdom_card)
  -- Ratio bound for `2 ≤ s ≤ k - 1`: `C(k, s) * C(n - k, k - s) * n^s ≤ k^(2*k) * C(n, k)`.
  have hratio_comb : ∀ s, 2 ≤ s → s ≤ k - 1 →
      ((k.choose s * (n - k).choose (k - s) : Nat) : ℝ) * (n : ℝ) ^ s ≤
        (k : ℝ) ^ (2 * k) * (n.choose k : ℝ) := by
    intro s hs2 hsk1
    have hdesc_le : (n - k).descFactorial (k - s) * (n - k) ^ s ≤ n.descFactorial k := by
      have hdesc_add : ∀ m a b : Nat, m.descFactorial (a + b) =
          m.descFactorial a * (m - a).descFactorial b := by
        intro m a b
        induction b with
        | zero => simp
        | succ b ih =>
            rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
            have hsub : m - (a + b) = m - a - b := by omega
            rw [hsub]; ring
      have hdesc_mono : ∀ {m₁ m₂ : Nat} (a : Nat), m₁ ≤ m₂ →
          m₁.descFactorial a ≤ m₂.descFactorial a := by
        intro m₁ m₂ a hle
        induction a with
        | zero => simp
        | succ a ih =>
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
            exact Nat.mul_le_mul (Nat.sub_le_sub_right hle a) ih
      have hsplit : n.descFactorial k = n.descFactorial (k - s) * (n - (k - s)).descFactorial s := by
        have h := hdesc_add n (k - s) s
        have hadd : k - s + s = k := by omega
        rwa [hadd] at h
      rw [hsplit]
      refine Nat.mul_le_mul ?_ ?_
      · exact hdesc_mono (k - s) (Nat.sub_le n k)
      · have hlb : ∀ m a : Nat, a ≤ m → (m - a) ^ a ≤ m.descFactorial a := by
          intro m a
          induction a generalizing m with
          | zero => intro _; simp
          | succ a ih =>
              intro ham
              rw [Nat.descFactorial_succ, pow_succ]
              have h1 : (m - (a + 1)) ^ a ≤ (m - a) ^ a :=
                Nat.pow_le_pow_left (by omega) a
              have h2 := ih m (by omega)
              have h3 : m - (a + 1) ≤ m - a := by omega
              rw [Nat.mul_comm (m - a)]
              exact Nat.mul_le_mul (le_trans h1 h2) h3
        have hsub : n - k ≤ (n - (k - s)) - s := by omega
        exact le_trans (Nat.pow_le_pow_left hsub s) (hlb (n - (k - s)) s (by omega))
    have hfact_le : k.factorial ≤ k ^ s * (k - s).factorial := by
      have hdesc_k : ∀ t ≤ k, k.descFactorial t * (k - t).factorial = k.factorial := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
            intro htk
            have ih' := ih (by omega)
            have hstep : k.descFactorial (t + 1) * (k - (t + 1)).factorial =
                k.descFactorial t * ((k - t) * (k - (t + 1)).factorial) := by
              rw [Nat.descFactorial_succ]; ring
            have hfac : (k - t) * (k - (t + 1)).factorial = (k - t).factorial := by
              have heq : k - t = (k - (t + 1)) + 1 := by omega
              rw [heq, Nat.factorial_succ]
            rw [hstep, hfac, ih']
      rw [← hdesc_k s (by omega)]
      exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow k s)
    -- `n ^ s ≤ 2 ^ s * (n - k) ^ s` since `2 * k ≤ n`.
    have hn_le : n ^ s ≤ 2 ^ s * (n - k) ^ s := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) s
    -- `k.choose s * 2 ^ s * k ^ s ≤ k ^ (2 * k)` since `4 ≤ k` and `s ≤ k`.
    have hcoeff_nat : k.choose s * 2 ^ s * k ^ s ≤ k ^ (2 * k) := by
      have hc1 : k.choose s ≤ 2 ^ k := by
        have hsum := Nat.sum_range_choose k
        have hmem : s ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        calc k.choose s ≤ ∑ i ∈ Finset.range (k + 1), k.choose i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          _ = 2 ^ k := hsum
      have hc2 : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hc3 : k ^ s ≤ k ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hc4 : 2 ^ k * 2 ^ k ≤ k ^ k := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left (by omega) k
      calc k.choose s * 2 ^ s * k ^ s
          ≤ 2 ^ k * 2 ^ k * k ^ k := Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hc3
        _ ≤ k ^ k * k ^ k := Nat.mul_le_mul_right _ hc4
        _ = k ^ (2 * k) := by rw [← pow_add, two_mul]
    -- Combine in `Nat` after multiplying by `k.factorial`!
    have hnat : k.choose s * (n - k).choose (k - s) * n ^ s * k.factorial ≤
        k ^ (2 * k) * n.choose k * k.factorial := by
      have h1 : (n - k).choose (k - s) * (k - s).factorial = (n - k).descFactorial (k - s) := by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have h2 : n.choose k * k.factorial = n.descFactorial k := by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      calc k.choose s * (n - k).choose (k - s) * n ^ s * k.factorial
          ≤ k.choose s * (n - k).choose (k - s) * (2 ^ s * (n - k) ^ s) * (k ^ s * (k - s).factorial) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hn_le) hfact_le
        _ = (k.choose s * 2 ^ s * k ^ s) *
              (((n - k).choose (k - s) * (k - s).factorial) * (n - k) ^ s) := by ring
        _ = (k.choose s * 2 ^ s * k ^ s) *
              ((n - k).descFactorial (k - s) * (n - k) ^ s) := by rw [h1]
        _ ≤ k ^ (2 * k) * n.descFactorial k := Nat.mul_le_mul hcoeff_nat hdesc_le
        _ = k ^ (2 * k) * (n.choose k * k.factorial) := by rw [h2]
        _ = k ^ (2 * k) * n.choose k * k.factorial := by ring
    have hnat' : k.choose s * (n - k).choose (k - s) * n ^ s ≤ k ^ (2 * k) * n.choose k :=
      Nat.le_of_mul_le_mul_right hnat (Nat.factorial_pos k)
    exact_mod_cast hnat'
  -- Bound each `S` inner sum by `μ + p^C(k,2) + ((k^(2k+1) * (max 1 c⁻¹)^C(k,2) / n) * μ)`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS_bound : ∀ S ∈ kSubsets n k,
      (∑ T ∈ kSubsets n k, p ^ (2 * k.choose 2 - (S ∩ T).card.choose 2)) ≤
        (n.choose k : ℝ) * p ^ (2 * k.choose 2) + p ^ (k.choose 2) +
          ((k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
            ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) := by
    intro S hS
    rw [hinner S hS]
    -- Split `Finset.range (k + 1)` into `{0, 1}`, `Icc 2 (k - 1)`, and `{k}`.
    have hsplit : Finset.range (k + 1) = ({0, 1} : Finset Nat) ∪ Finset.Icc 2 (k - 1) ∪ {k} := by
      ext s
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc]
      omega
    have hdisj1 : Disjoint ({0, 1} : Finset Nat) (Finset.Icc 2 (k - 1)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs1
      simp only [Finset.mem_Icc] at hs2
      omega
    have hdisj2 : Disjoint (({0, 1} : Finset Nat) ∪ Finset.Icc 2 (k - 1)) {k} := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hs1
      simp only [Finset.mem_singleton] at hs2
      omega
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    -- Term 1: `s ∈ {0, 1}` gives `s.choose 2 = 0`, total count `≤ n.choose k`.
    have hterm01 : (∑ s ∈ ({0, 1} : Finset Nat),
        (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) *
          p ^ (2 * k.choose 2 - s.choose 2)) ≤ (n.choose k : ℝ) * p ^ (2 * k.choose 2) := by
      rw [Finset.sum_pair (by decide : (0 : Nat) ≠ 1)]
      have hc0 : Nat.choose 0 2 = 0 := by decide
      have hc1 : Nat.choose 1 2 = 0 := by decide
      rw [hc0, hc1, Nat.sub_zero]
      have hdisj01 : Disjoint ((kSubsets n k).filter fun T => (S ∩ T).card = 0)
          ((kSubsets n k).filter fun T => (S ∩ T).card = 1) := by
        rw [Finset.disjoint_left]
        intro T h0 h1
        have := (Finset.mem_filter.mp h0).2
        have := (Finset.mem_filter.mp h1).2
        omega
      have hcard01 : ((kSubsets n k).filter fun T => (S ∩ T).card = 0).card +
          ((kSubsets n k).filter fun T => (S ∩ T).card = 1).card ≤ n.choose k := by
        rw [← Finset.card_union_of_disjoint hdisj01, ← card_kSubsets n k]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hcard01R : (((kSubsets n k).filter fun T => (S ∩ T).card = 0).card : ℝ) +
          (((kSubsets n k).filter fun T => (S ∩ T).card = 1).card : ℝ) ≤ (n.choose k : ℝ) := by
        exact_mod_cast hcard01
      have hp20 : 0 ≤ p ^ (2 * k.choose 2) := pow_nonneg (le_of_lt hp0) _
      nlinarith
    -- Term 3: `s = k` has fiber `{S}` of cardinality `1`, exponent `2 * C(k,2) - C(k,2) = C(k,2)`.
    have htermk : (((kSubsets n k).filter fun T => (S ∩ T).card = k).card : ℝ) *
        p ^ (2 * k.choose 2 - k.choose 2) ≤ p ^ (k.choose 2) := by
      have hsubS : ((kSubsets n k).filter fun T => (S ∩ T).card = k) ⊆ {S} := by
        intro T hT
        have hTf := Finset.mem_filter.mp hT
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hTcard : T.card = k := (Finset.mem_powersetCard.mp hTf.1).2
        have hST : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hTS : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact Finset.mem_singleton.mpr (hTS.symm.trans hST)
      have hc1 : ((kSubsets n k).filter fun T => (S ∩ T).card = k).card ≤ 1 := by
        simpa using Finset.card_le_card hsubS
      have hc1R : (((kSubsets n k).filter fun T => (S ∩ T).card = k).card : ℝ) ≤ 1 := by
        exact_mod_cast hc1
      have hexp : 2 * k.choose 2 - k.choose 2 = k.choose 2 := by omega
      rw [hexp]
      nlinarith [pow_nonneg (le_of_lt hp0) (k.choose 2)]
    -- Term 2: `s ∈ Icc 2 (k - 1)` — bound each term via ratio & threshold exponent.
    have hterm_mid : (∑ s ∈ Finset.Icc 2 (k - 1),
        (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) *
          p ^ (2 * k.choose 2 - s.choose 2)) ≤
        ((k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
          ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) := by
      have heach : ∀ s ∈ Finset.Icc 2 (k - 1),
          (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) *
            p ^ (2 * k.choose 2 - s.choose 2) ≤
          ((k : ℝ) ^ (2 * k) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
            ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) := by
        intro s hs
        have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
        have hsk1 : s ≤ k - 1 := (Finset.mem_Icc.mp hs).2
        have hsk : s ≤ k := by omega
        have hfibR : (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) ≤
            ((k.choose s * (n - k).choose (k - s) : Nat) : ℝ) := by
          exact_mod_cast hfiber_card S hS s hsk
        have hcomb := hratio_comb s hs2 hsk1
        -- Express `p ^ (2 * C(k,2) - C(s,2)) = p ^ (2 * C(k,2)) * p ^ (-(C(s,2)))`.
        have hs2le : s.choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hsk
        have hpsplit : p ^ (2 * k.choose 2 - s.choose 2) * p ^ (s.choose 2) = p ^ (2 * k.choose 2) := by
          rw [← pow_add]
          congr 1; omega
        -- Lower-bound `n^s * p^(C(s,2)) = c^(C(s,2)) * n^(s - s(s-1)/(k-1)) ≥ c^(C(s,2)) * n`.
        have hexp_ge1 : (1 : ℝ) ≤ (s : ℝ) - (2 / ((k : ℝ) - 1)) * (s.choose 2 : ℝ) := by
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have h2c : 2 * (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
            rw [Nat.choose_two_right]
            have heven : 2 ∣ s * (s - 1) := Nat.even_mul_pred_self s |>.two_dvd
            rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
            norm_num; ring
          have hrew : (s : ℝ) - (2 / ((k : ℝ) - 1)) * (s.choose 2 : ℝ) =
              ((s : ℝ) * ((k : ℝ) - (s : ℝ))) / ((k : ℝ) - 1) := by
            field_simp [ne_of_gt hk1]; nlinarith
          rw [hrew, le_div_iff₀ hk1]
          have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
          have hskR : (s : ℝ) ≤ (k : ℝ) - 1 := by
            have : s + 1 ≤ k := by omega
            have hcast : (s : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
            linarith
          nlinarith
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hnp_lb : (n : ℝ) * c ^ (s.choose 2) ≤ (n : ℝ) ^ s * p ^ (s.choose 2) := by
          rw [hpeq, mul_pow]
          have hpow1 : ((n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) ^ (s.choose 2) =
              (n : ℝ) ^ (-(2 / ((k : ℝ) - 1)) * (s.choose 2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
            congr 1; ring
          have hpow2 : (n : ℝ) ^ s = (n : ℝ) ^ (s : ℝ) := (Real.rpow_natCast (n : ℝ) s).symm
          rw [hpow1, hpow2]
          have hcomb_pow : (n : ℝ) ^ (s : ℝ) *
              (c ^ (s.choose 2) * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1)) * (s.choose 2 : ℝ))) =
              c ^ (s.choose 2) * (n : ℝ) ^ ((s : ℝ) - (2 / ((k : ℝ) - 1)) * (s.choose 2 : ℝ)) := by
            have hmul := Real.rpow_add hn_pos (s : ℝ) (-(2 / ((k : ℝ) - 1)) * (s.choose 2 : ℝ))
            rw [show (s : ℝ) - (2 / ((k : ℝ) - 1)) * (s.choose 2 : ℝ) =
                (s : ℝ) + (-(2 / ((k : ℝ) - 1)) * (s.choose 2 : ℝ)) by ring, hmul]
            ring
          rw [hcomb_pow, mul_comm (n : ℝ) (c ^ (s.choose 2))]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hc0) _)
          have := Real.rpow_le_rpow_of_exponent_le hn1 hexp_ge1
          simpa using this
        have hc_inv_le : (c ^ (s.choose 2))⁻¹ ≤ (max 1 c⁻¹) ^ (k.choose 2) := by
          rw [← inv_pow]
          calc (c⁻¹) ^ (s.choose 2)
              ≤ (max 1 c⁻¹) ^ (s.choose 2) :=
                pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hc0)) (le_max_right 1 c⁻¹) _
            _ ≤ (max 1 c⁻¹) ^ (k.choose 2) :=
                pow_le_pow_right₀ (le_max_left 1 c⁻¹) hs2le
        -- Combine: multiply both sides by `n * p^(s.choose 2)`!
        have hp_s_pos : 0 < p ^ (s.choose 2) := pow_pos hp0 _
        have hns_pos : 0 < (n : ℝ) ^ s := pow_pos hn_pos _
        have hc_s_pos : 0 < c ^ (s.choose 2) := pow_pos hc0 _
        have h1 : (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) *
            p ^ (2 * k.choose 2 - s.choose 2) * ((n : ℝ) ^ s * p ^ (s.choose 2)) ≤
            (k : ℝ) ^ (2 * k) * (n.choose k : ℝ) * p ^ (2 * k.choose 2) := by
          calc (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) *
                p ^ (2 * k.choose 2 - s.choose 2) * ((n : ℝ) ^ s * p ^ (s.choose 2))
              = ((((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) * (n : ℝ) ^ s) *
                  (p ^ (2 * k.choose 2 - s.choose 2) * p ^ (s.choose 2)) := by ring
            _ = ((((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) * (n : ℝ) ^ s) *
                  p ^ (2 * k.choose 2) := by rw [hpsplit]
            _ ≤ (((k.choose s * (n - k).choose (k - s) : Nat) : ℝ) * (n : ℝ) ^ s) *
                  p ^ (2 * k.choose 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hfibR (le_of_lt hns_pos)) (pow_nonneg (le_of_lt hp0) _)
            _ ≤ ((k : ℝ) ^ (2 * k) * (n.choose k : ℝ)) * p ^ (2 * k.choose 2) :=
                mul_le_mul_of_nonneg_right hcomb (pow_nonneg (le_of_lt hp0) _)
        have h2 : (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) *
            p ^ (2 * k.choose 2 - s.choose 2) * ((n : ℝ) * c ^ (s.choose 2)) ≤
            (k : ℝ) ^ (2 * k) * (n.choose k : ℝ) * p ^ (2 * k.choose 2) := by
          refine le_trans ?_ h1
          exact mul_le_mul_of_nonneg_left hnp_lb
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hp0) _))
        have h3 : (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) *
            p ^ (2 * k.choose 2 - s.choose 2) ≤
            ((k : ℝ) ^ (2 * k) * (c ^ (s.choose 2))⁻¹ / (n : ℝ)) *
              ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) := by
          have hden : 0 < (n : ℝ) * c ^ (s.choose 2) := mul_pos hn_pos hc_s_pos
          have hdiv := (le_div_iff₀ hden).mpr h2
          refine le_trans hdiv (le_of_eq ?_)
          field_simp [ne_of_gt hn_pos, ne_of_gt hc_s_pos]
        refine le_trans h3 ?_
        have hfac_nonneg : 0 ≤ (k : ℝ) ^ (2 * k) * ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) / (n : ℝ) :=
          div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hp0) _))) (le_of_lt hn_pos)
        have hmul_le := mul_le_mul_of_nonneg_right hc_inv_le hfac_nonneg
        have hlhs_eq : ((k : ℝ) ^ (2 * k) * (c ^ (s.choose 2))⁻¹ / (n : ℝ)) *
            ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) =
            (c ^ (s.choose 2))⁻¹ * ((k : ℝ) ^ (2 * k) * ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) / (n : ℝ)) := by
          ring
        have hrhs_eq : ((k : ℝ) ^ (2 * k) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
            ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) =
            (max 1 c⁻¹) ^ (k.choose 2) * ((k : ℝ) ^ (2 * k) * ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) / (n : ℝ)) := by
          ring
        rw [hlhs_eq, hrhs_eq]
        exact hmul_le
      calc ∑ s ∈ Finset.Icc 2 (k - 1),
            (((kSubsets n k).filter fun T => (S ∩ T).card = s).card : ℝ) *
              p ^ (2 * k.choose 2 - s.choose 2)
          ≤ ∑ _s ∈ Finset.Icc 2 (k - 1),
              ((k : ℝ) ^ (2 * k) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
                ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) := Finset.sum_le_sum heach
        _ = ((Finset.Icc 2 (k - 1)).card : ℝ) *
              (((k : ℝ) ^ (2 * k) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
                ((n.choose k : ℝ) * p ^ (2 * k.choose 2))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) *
              (((k : ℝ) ^ (2 * k) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
                ((n.choose k : ℝ) * p ^ (2 * k.choose 2))) := by
              have hcard_le : ((Finset.Icc 2 (k - 1)).card : ℝ) ≤ (k : ℝ) := by
                rw [Nat.card_Icc]; exact_mod_cast (by omega : k - 1 + 1 - 2 ≤ k)
              refine mul_le_mul_of_nonneg_right hcard_le ?_
              exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
                (pow_nonneg (le_trans zero_le_one (le_max_left 1 c⁻¹)) _)) (le_of_lt hn_pos))
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hp0) _))
        _ = ((k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
              ((n.choose k : ℝ) * p ^ (2 * k.choose 2)) := by
              rw [pow_succ]; ring
    linarith
  -- Sum `hS_bound` over `S ∈ kSubsets n k` (`card = n.choose k`)!
  calc ∑ S ∈ kSubsets n k, ∑ T ∈ kSubsets n k, p ^ (2 * k.choose 2 - (S ∩ T).card.choose 2)
      ≤ ∑ _S ∈ kSubsets n k,
          ((n.choose k : ℝ) * p ^ (2 * k.choose 2) + p ^ (k.choose 2) +
            ((k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
              ((n.choose k : ℝ) * p ^ (2 * k.choose 2))) := Finset.sum_le_sum hS_bound
    _ = (n.choose k : ℝ) *
          ((n.choose k : ℝ) * p ^ (2 * k.choose 2) + p ^ (k.choose 2) +
            ((k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) *
              ((n.choose k : ℝ) * p ^ (2 * k.choose 2))) := by
          rw [Finset.sum_const, card_kSubsets, nsmul_eq_mul]
    _ = μ ^ 2 + μ + ((k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ)) * μ ^ 2 := by
          dsimp only [μ]
          have hpow2 : p ^ (2 * k.choose 2) = (p ^ (k.choose 2)) ^ 2 := by rw [← pow_mul, mul_comm]
          rw [hpow2]; ring

/-- Explicit `Θ(1)` `k`-clique existence & non-existence at the Erdős–Rényi threshold:
whenever `p = c * n ^ (-2/(k-1))` satisfies `μ = C(n,k) * p^C(k,2) ∈ [μ₀, 1/2]` and
`n ≥ k^(2k+1) * (max 1 c⁻¹)^C(k,2)`, BOTH `Pr[has k-clique] ≥ μ₀ / (2 + 1/2)` (in fact `≥ μ₀ / 2`)
and `Pr[no k-clique] ≥ 1 / 2` hold unconditionally! -/
theorem erProb_kClique_theta_one {n k : Nat} (hk : 4 ≤ k) (hn : 2 * k ≤ n)
    {c p μ₀ : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ₀_pos : 0 < μ₀)
    (hpeq : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hμ_lb : μ₀ ≤ (n.choose k : ℝ) * p ^ (k.choose 2))
    (hμ_ub : (n.choose k : ℝ) * p ^ (k.choose 2) ≤ (1 : ℝ) / 2)
    (hn_large : (k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) ≤ (n : ℝ)) :
    μ₀ / 2 ≤ erProb n p (fun G => kCliqueBool n k G = true) ∧
    (1 : ℝ) / 2 ≤ erProb n p (fun G => kCliqueBool n k G = false) := by
  let μ := (n.choose k : ℝ) * p ^ (k.choose 2)
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ₀_pos hμ_lb
  have hsq := erExpect_cliqueCount_sq_threshold_le hk hn hc0 hp0 hp1 hpeq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have herr_le1 : (k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr hn_large
  have hsq_le : erExpect n p (fun G => (cliqueCount n k G : ℝ) ^ 2) ≤ 2 * μ := by
    have h1 : erExpect n p (fun G => (cliqueCount n k G : ℝ) ^ 2) ≤ μ ^ 2 + μ + 1 * μ ^ 2 := by
      refine le_trans hsq ?_
      have := mul_le_mul_of_nonneg_right herr_le1 (sq_nonneg μ)
      linarith
    have hμ2 : 2 * μ ^ 2 ≤ μ := by nlinarith
    linarith
  have hpz := erProb_kClique_ge_paley_zygmund n k (le_of_lt hp0) hp1
  rw [erExpect_cliqueCount] at hpz
  have hprob_lb : μ₀ / 2 ≤ erProb n p (fun G => kCliqueBool n k G = true) := by
    have hpr0 : 0 ≤ erProb n p (fun G => kCliqueBool n k G = true) :=
      bernoulliProb_nonneg (le_of_lt hp0) hp1 _
    have hmul : μ ^ 2 ≤ erProb n p (fun G => kCliqueBool n k G = true) * (2 * μ) :=
      le_trans hpz (mul_le_mul_of_nonneg_left hsq_le hpr0)
    have hge_half : μ / 2 ≤ erProb n p (fun G => kCliqueBool n k G = true) := by
      nlinarith
    linarith
  have hprob_ub : erProb n p (fun G => kCliqueBool n k G = true) ≤ (1 : ℝ) / 2 :=
    le_trans (erProb_kClique_le_expect n k (le_of_lt hp0) hp1) hμ_ub
  have hcompl : erProb n p (fun G => kCliqueBool n k G = false) =
      1 - erProb n p (fun G => kCliqueBool n k G = true) := by
    have heq : (fun G => kCliqueBool n k G = false) = (fun G => ¬ (kCliqueBool n k G = true)) := by
      funext G; cases kCliqueBool n k G <;> simp
    rw [heq]
    exact bernoulliProb_not p _
  exact ⟨hprob_lb, by linarith⟩

end PNP.RossmanThresholdGraphPatternCore

