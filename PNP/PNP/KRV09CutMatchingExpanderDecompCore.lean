/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khandekar–Rao–Vazirani Cut-Matching Game, Potential Analysis, and Expander Decomposition

This module formalizes the foundational graph conductance, multicommodity flow embedding,
cut-matching potential analysis, and recursive expander decomposition theory underlying
Khandekar–Rao–Vazirani (`KRV '09`) and Saranurak–Wang (`SW '19`). All proofs are developed
from first principles over finite vertex types (`Fintype V`) without axioms beyond Lean's
standard kernel axioms.

1. **Weighted Undirected Flow Graphs, Conductance, and Cut Submodularity (`Section 1`):**
   - Defines `FlowGraph V` (symmetric nonnegative edge weights with zero self-loops), vertex
     degrees `deg`, subset volumes `vol`, cuts `cut`, cut boundaries `boundary`, induced
     subgraphs `induced`, edge deletion `subGraph`, graph addition `addGraph`, and scaling
     `scaleGraph`.
   - Proves exact cut symmetry, additivity, the exact cut-submodularity identity
     `boundary A + boundary B = boundary (A ∪ B) + boundary (A ∩ B) + 2 * cut (A \ B) (B \ A)`
     (`FlowGraph.boundary_add_eq`, `FlowGraph.boundary_submodular`), induced-subgraph volume
     accounting (`FlowGraph.vol_eq_induced_add_cut`), and equivalence between internal and
     induced conductance (`FlowGraph.isInducedPhiExpander_iff`).
2. **Fractional Multicommodity Flow Embeddings and Conductance Transfer (`Section 2`):**
   - Defines `FlowEmbedding H G c` routing every unit commodity `(u, v)` of demand `H.w u v`
     via an antisymmetric flow `f u v` in `G` with directional edge congestion at most `c`.
   - Proves `FlowEmbedding.boundary_le` (`H.boundary S ≤ c * G.boundary S`),
     `FlowEmbedding.edgeExpander_transfer`, `FlowEmbedding.phiExpander_transfer`, and additive
     composition of embeddings across matching rounds (`FlowEmbedding.add_right_sum`).
3. **Khandekar–Rao–Vazirani (`KRV '09`) Cut-Matching Potential and `1/2`-Expander Theorem
   (`Sections 3–4`):**
   - Formalizes involution matchings `Matching V`, doubly stochastic commodity matrices
     `IsDoublyStochastic P`, matching-averaging steps `matchingAvgStep`, and multi-round
     evolution `runCutMatching`.
   - Proves the exact `L₂²` variance potential `krvPotential P = ∑_{v,u} (P v u - 1/n)²`:
     initial value `n - 1` (`krvPotential_init`), exact one-round potential drop identity
     `Φ(P) - Φ(P') = (1/4) ∑_{v,u} (P v u - P (M v) u)²` (`krvPotential_step_eq`), Cauchy–Schwarz
     projection domination (`krv_proj_drop_le_potential_drop`), bisection matching drop
     (`krv_bisection_matching_drop`), and the exact finite Rademacher trace identity
     `∑_σ ∑_v (x_σ(v) - x̄_σ)² = 2^n * Φ(P)` (`rademacher_sum_proj_eq_potential`,
     `exists_rademacher_proj_ge_potential`).
   - Also formalizes the Shannon / KL entropy potential `krvEntropyPotential P`, proving
     nonnegativity (`krvEntropyPotential_nonneg`), initial value `n log n`
     (`krvEntropyPotential_init`), monotonicity under matching averaging
     (`krvEntropyPotential_step_le`), and the quadratic Pinsker comparison
     `krvPotential P ≤ 2 * krvEntropyPotential P` (`krvPotential_le_two_mul_entropy`).
   - Proves geometric decay across `T` rounds (`krvPotential_geometric_decay`), the explicit
     `O(log² n)` round ceiling yielding `Φ(P_T) ≤ 1 / (16 n)` (`krv_log_sq_rounds_bound`),
     exact mass-transport accounting across matching unions (`matchingUnion_mass_transport`),
     the KRV `1/2`-expander termination theorem (`krv_small_potential_implies_half_expander`),
     and the full cut-or-embed dichotomy (`krv_cut_or_expander_dichotomy`).
4. **Recursive `φ`-Expander Decomposition Existence (`Section 5`):**
   - Defines `ExpanderDecomp G φ` (a partition into pairwise-disjoint nonempty `φ`-expander
     clusters with inter-cluster cut weight `interCut`).
   - Proves unconditionally (`exists_expander_decomposition`) that every finite graph with
     positive edge weights `≥ 1` admits a `φ`-expander decomposition with
     `interCut ≤ (φ / Real.log 2) * G.totalVol * Real.log (max 1 G.totalVol)` (`O(φ m log m)`).
5. **Concrete Choice-Free `decide` Witnesses (`Section 6`):**
   - Exact `Fin 4` two-round KRV cut-matching evolution (`Φ: 3 → 1 → 0`), exhaustive `decide`
     certification that the resulting matching union `C_4` is a `1/2`-expander over all `16`
     subsets, and an exact `Fin 6` two-triangle barbell sparse-cut vs. expander decomposition
     witness.

## References

- Rohit Khandekar, Satish Rao, and Umesh Vazirani (2009), *Graph partitioning using single
  commodity flows*, *Journal of the ACM* 56(4):Article 19 (`doi:10.1145/1538902.1538903`).
- Thatchaphol Saranurak and Di Wang (2019), *Expander Decomposition and Pruning: Faster,
  Stronger, and Simpler*, *Proceedings of the Thirtieth Annual ACM-SIAM Symposium on Discrete
  Algorithms (SODA 2019)*, pp. 2616–2635 (`doi:10.1137/1.9781611975482.162`).
-/

set_option autoImplicit false

namespace PNP.KRV09CutMatchingExpanderDecompCore

open Finset

/-! ## Section 1: Weighted undirected flow graphs, conductance, and cut submodularity -/

/-- A finite undirected weighted graph with symmetric nonnegative edge weights and zero
self-loops. Unweighted simple graphs correspond to `{0, 1}`-valued weights. -/
structure FlowGraph (V : Type*) where
  -- Edge weight (capacity) between vertices `u` and `v`.
  w : V → V → ℝ
  -- Symmetry of undirected edge weights.
  w_symm : ∀ u v, w u v = w v u
  -- Nonnegativity of edge weights.
  w_nonneg : ∀ u v, 0 ≤ w u v
  -- Absence of self-loops.
  w_self : ∀ u, w u u = 0

namespace FlowGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The empty flow graph with all edge weights zero. -/
def empty (V : Type*) : FlowGraph V where
  w := fun _ _ => 0
  w_symm := fun _ _ => rfl
  w_nonneg := fun _ _ => le_rfl
  w_self := fun _ => rfl

/-- Pointwise sum of two flow graphs on the same vertex set. -/
def add (G₁ G₂ : FlowGraph V) : FlowGraph V where
  w := fun u v => G₁.w u v + G₂.w u v
  w_symm := fun u v => by rw [G₁.w_symm, G₂.w_symm]
  w_nonneg := fun u v => add_nonneg (G₁.w_nonneg u v) (G₂.w_nonneg u v)
  w_self := fun u => by simp [G₁.w_self, G₂.w_self]

/-- Nonnegative scalar multiple of a flow graph. -/
def scale (c : ℝ) (hc : 0 ≤ c) (G : FlowGraph V) : FlowGraph V where
  w := fun u v => c * G.w u v
  w_symm := fun u v => by rw [G.w_symm]
  w_nonneg := fun u v => mul_nonneg hc (G.w_nonneg u v)
  w_self := fun u => by simp [G.w_self]

/-- Graph obtained by deleting an edge-weight subgraph `D` dominated pointwise by `G`. -/
def subGraph (G D : FlowGraph V) (hD : ∀ u v, D.w u v ≤ G.w u v) : FlowGraph V where
  w := fun u v => G.w u v - D.w u v
  w_symm := fun u v => by rw [G.w_symm, D.w_symm]
  w_nonneg := fun u v => sub_nonneg.mpr (hD u v)
  w_self := fun u => by simp [G.w_self, D.w_self]

/-- Induced subgraph `G[A]` supported on a vertex subset `A : Finset V`, retaining only edges
with both endpoints in `A`. -/
def induced (G : FlowGraph V) (A : Finset V) : FlowGraph V where
  w := fun u v => if u ∈ A ∧ v ∈ A then G.w u v else 0
  w_symm := fun u v => by
    by_cases h : u ∈ A ∧ v ∈ A
    · simp [h, G.w_symm]
    · have h' : ¬(v ∈ A ∧ u ∈ A) := fun ⟨hv, hu⟩ => h ⟨hu, hv⟩
      simp [h, h']
  w_nonneg := fun u v => by
    split_ifs
    · exact G.w_nonneg u v
    · exact le_rfl
  w_self := fun u => by
    split_ifs
    · exact G.w_self u
    · rfl

/-- Weighted degree `deg_G(u) = ∑_v w(u, v)`. -/
def deg (G : FlowGraph V) (u : V) : ℝ :=
  ∑ v : V, G.w u v

/-- Volume `vol_G(S) = ∑_{u ∈ S} deg_G(u)` of a vertex subset `S`. -/
def vol (G : FlowGraph V) (S : Finset V) : ℝ :=
  ∑ u ∈ S, G.deg u

/-- Total volume `vol_G(V) = 2 m` of the graph. -/
def totalVol (G : FlowGraph V) : ℝ :=
  G.vol Finset.univ

/-- Total weight of edges with one endpoint in `S` and the other in `T`. -/
def cut (G : FlowGraph V) (S T : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, G.w u v

/-- Cut boundary `|E_G(S, Sᶜ)| = cut G S Sᶜ`. -/
def boundary (G : FlowGraph V) (S : Finset V) : ℝ :=
  G.cut S Sᶜ

omit [DecidableEq V] in
/-- Vertex degrees are nonnegative. -/
theorem deg_nonneg (G : FlowGraph V) (u : V) : 0 ≤ G.deg u :=
  Finset.sum_nonneg fun v _ => G.w_nonneg u v

omit [DecidableEq V] in
/-- Subset volumes are nonnegative. -/
theorem vol_nonneg (G : FlowGraph V) (S : Finset V) : 0 ≤ G.vol S :=
  Finset.sum_nonneg fun u _ => G.deg_nonneg u

omit [DecidableEq V] in
/-- Total graph volume is nonnegative. -/
theorem totalVol_nonneg (G : FlowGraph V) : 0 ≤ G.totalVol :=
  G.vol_nonneg Finset.univ

omit [DecidableEq V] in
/-- The empty set has volume `0`. -/
@[simp] theorem vol_empty (G : FlowGraph V) : G.vol ∅ = 0 := by
  simp [vol]

omit [DecidableEq V] in
/-- Volume is monotone under subset inclusion. -/
theorem vol_mono (G : FlowGraph V) {S T : Finset V} (h : S ⊆ T) : G.vol S ≤ G.vol T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun u _ _ => G.deg_nonneg u

/-- Volume is additive over disjoint unions. -/
theorem vol_union_disjoint (G : FlowGraph V) {S T : Finset V} (h : Disjoint S T) :
    G.vol (S ∪ T) = G.vol S + G.vol T :=
  Finset.sum_union h

/-- Complementary subsets sum to total volume: `vol(S) + vol(Sᶜ) = vol(V)`. -/
theorem vol_compl_add (G : FlowGraph V) (S : Finset V) :
    G.vol S + G.vol Sᶜ = G.totalVol := by
  unfold vol totalVol
  exact Finset.sum_add_sum_compl S G.deg

omit [Fintype V] [DecidableEq V] in
/-- Cut weights are nonnegative. -/
theorem cut_nonneg (G : FlowGraph V) (S T : Finset V) : 0 ≤ G.cut S T :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => G.w_nonneg u v

omit [Fintype V] [DecidableEq V] in
/-- Cut weight is symmetric: `cut G S T = cut G T S`. -/
theorem cut_symm (G : FlowGraph V) (S T : Finset V) : G.cut S T = G.cut T S := by
  unfold cut
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => G.w_symm u v

omit [Fintype V] [DecidableEq V] in
/-- Cut against the empty set is zero on the left. -/
@[simp] theorem cut_empty_left (G : FlowGraph V) (T : Finset V) : G.cut ∅ T = 0 := by
  simp [cut]

omit [Fintype V] [DecidableEq V] in
/-- Cut against the empty set is zero on the right. -/
@[simp] theorem cut_empty_right (G : FlowGraph V) (S : Finset V) : G.cut S ∅ = 0 := by
  simp [cut]

omit [Fintype V] in
/-- Cut is additive over disjoint unions in its left argument. -/
theorem cut_union_left (G : FlowGraph V) {S₁ S₂ T : Finset V} (h : Disjoint S₁ S₂) :
    G.cut (S₁ ∪ S₂) T = G.cut S₁ T + G.cut S₂ T := by
  unfold cut
  exact Finset.sum_union h

omit [Fintype V] in
/-- Cut is additive over disjoint unions in its right argument. -/
theorem cut_union_right (G : FlowGraph V) {S T₁ T₂ : Finset V} (h : Disjoint T₁ T₂) :
    G.cut S (T₁ ∪ T₂) = G.cut S T₁ + G.cut S T₂ := by
  rw [cut_symm, cut_union_left G h, cut_symm G T₁ S, cut_symm G T₂ S]

omit [DecidableEq V] in
/-- Cut weight `cut G S T` is bounded above by `vol G S`. -/
theorem cut_le_vol_left (G : FlowGraph V) (S T : Finset V) : G.cut S T ≤ G.vol S := by
  unfold cut vol deg
  refine Finset.sum_le_sum fun u _ => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun v _ _ => G.w_nonneg u v

omit [DecidableEq V] in
/-- Cut weight `cut G S T` is bounded above by `vol G T`. -/
theorem cut_le_vol_right (G : FlowGraph V) (S T : Finset V) : G.cut S T ≤ G.vol T := by
  rw [cut_symm]
  exact G.cut_le_vol_left T S

omit [Fintype V] [DecidableEq V] in
/-- Cut is monotone in both arguments. -/
theorem cut_mono (G : FlowGraph V) {S₁ S₂ T₁ T₂ : Finset V} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    G.cut S₁ T₁ ≤ G.cut S₂ T₂ := by
  unfold cut
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hS fun u _ _ =>
    Finset.sum_nonneg fun v _ => G.w_nonneg u v)
  refine Finset.sum_le_sum fun u _ => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hT fun v _ _ => G.w_nonneg u v

/-- Boundary weight is nonnegative. -/
theorem boundary_nonneg (G : FlowGraph V) (S : Finset V) : 0 ≤ G.boundary S :=
  G.cut_nonneg S Sᶜ

/-- The empty set has boundary `0`. -/
@[simp] theorem boundary_empty (G : FlowGraph V) : G.boundary ∅ = 0 := by
  simp [boundary]

/-- The full vertex set has boundary `0`. -/
@[simp] theorem boundary_univ (G : FlowGraph V) : G.boundary Finset.univ = 0 := by
  simp [boundary]

/-- Boundary is invariant under complementation: `boundary G Sᶜ = boundary G S`. -/
theorem boundary_compl (G : FlowGraph V) (S : Finset V) : G.boundary Sᶜ = G.boundary S := by
  unfold boundary
  rw [compl_compl, cut_symm]

/-- Boundary of `S` is at most `vol G S`. -/
theorem boundary_le_vol (G : FlowGraph V) (S : Finset V) : G.boundary S ≤ G.vol S :=
  G.cut_le_vol_left S Sᶜ

/-- Boundary of `S` is at most `min (vol G S) (vol G Sᶜ)`. -/
theorem boundary_le_min_vol (G : FlowGraph V) (S : Finset V) :
    G.boundary S ≤ min (G.vol S) (G.vol Sᶜ) :=
  le_min (G.boundary_le_vol S) (by rw [← G.boundary_compl S]; exact G.boundary_le_vol Sᶜ)

/-- Exact identity behind cut submodularity:
`boundary A + boundary B = boundary (A ∪ B) + boundary (A ∩ B) + 2 * cut (A \ B) (B \ A)`. -/
theorem boundary_add_eq (G : FlowGraph V) (A B : Finset V) :
    G.boundary A + G.boundary B =
      G.boundary (A ∪ B) + G.boundary (A ∩ B) + 2 * G.cut (A \ B) (B \ A) := by
  let X := A \ B
  let Y := B \ A
  let Z := A ∩ B
  let W := (A ∪ B)ᶜ
  have hXZ : Disjoint X Z := Finset.disjoint_left.mpr fun u hu hz =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp hz).2
  have hYZ : Disjoint Y Z := Finset.disjoint_left.mpr fun u hu hz =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp hz).1
  have hXY : Disjoint X Y := Finset.disjoint_left.mpr fun u hu hy =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hy).1
  have hYW : Disjoint Y W := Finset.disjoint_left.mpr fun u hu hw =>
    (Finset.mem_compl.mp hw) (Finset.mem_union_right A (Finset.mem_sdiff.mp hu).1)
  have hXW : Disjoint X W := Finset.disjoint_left.mpr fun u hu hw =>
    (Finset.mem_compl.mp hw) (Finset.mem_union_left B (Finset.mem_sdiff.mp hu).1)
  have hXYW : Disjoint (X ∪ Y) W := Finset.disjoint_union_left.mpr ⟨hXW, hYW⟩
  have hA : A = X ∪ Z := by
    ext u; simp only [X, Z, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hAc : Aᶜ = Y ∪ W := by
    ext u
    simp only [Y, W, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hB : B = Y ∪ Z := by
    ext u; simp only [Y, Z, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hBc : Bᶜ = X ∪ W := by
    ext u
    simp only [X, W, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hAuB : A ∪ B = (X ∪ Y) ∪ Z := by
    ext u; simp only [X, Y, Z, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hAiBc : (A ∩ B)ᶜ = (X ∪ Y) ∪ W := by
    ext u
    simp only [X, Y, W, Finset.mem_compl, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hXYZ : Disjoint (X ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨hXZ, hYZ⟩
  have h1 : G.boundary A = G.cut X Y + G.cut X W + G.cut Z Y + G.cut Z W := by
    unfold boundary
    rw [hAc, hA, cut_union_left G hXZ, cut_union_right G hYW, cut_union_right G hYW]
    ring
  have h2 : G.boundary B = G.cut Y X + G.cut Y W + G.cut Z X + G.cut Z W := by
    unfold boundary
    rw [hBc, hB, cut_union_left G hYZ, cut_union_right G hXW, cut_union_right G hXW]
    ring
  have h3 : G.boundary (A ∪ B) = G.cut X W + G.cut Y W + G.cut Z W := by
    unfold boundary
    change G.cut (A ∪ B) W = _
    rw [hAuB, cut_union_left G hXYZ, cut_union_left G hXY]
  have h4 : G.boundary (A ∩ B) = G.cut Z X + G.cut Z Y + G.cut Z W := by
    unfold boundary
    change G.cut Z (A ∩ B)ᶜ = _
    rw [hAiBc, cut_union_right G hXYW, cut_union_right G hXY]
  have hsym : G.cut Y X = G.cut X Y := G.cut_symm Y X
  linarith

/-- **Submodularity of the undirected cut function:**
`boundary (A ∪ B) + boundary (A ∩ B) ≤ boundary A + boundary B`. -/
theorem boundary_submodular (G : FlowGraph V) (A B : Finset V) :
    G.boundary (A ∪ B) + G.boundary (A ∩ B) ≤ G.boundary A + G.boundary B := by
  linarith [G.boundary_add_eq A B, G.cut_nonneg (A \ B) (B \ A)]

omit [DecidableEq V] in
/-- Degree in `G.add G₁ G₂` is the sum of degrees. -/
theorem deg_add (G₁ G₂ : FlowGraph V) (u : V) :
    (G₁.add G₂).deg u = G₁.deg u + G₂.deg u := by
  simp [deg, add, Finset.sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
/-- Cut in `G.add G₁ G₂` is the sum of cuts. -/
theorem cut_add (G₁ G₂ : FlowGraph V) (S T : Finset V) :
    (G₁.add G₂).cut S T = G₁.cut S T + G₂.cut S T := by
  simp [cut, add, Finset.sum_add_distrib]

/-- Boundary in `G.add G₁ G₂` is the sum of boundaries. -/
theorem boundary_add (G₁ G₂ : FlowGraph V) (S : Finset V) :
    (G₁.add G₂).boundary S = G₁.boundary S + G₂.boundary S :=
  cut_add G₁ G₂ S Sᶜ

/-- Boundary in `G.scale c hc` scales by `c`. -/
theorem boundary_scale (c : ℝ) (hc : 0 ≤ c) (G : FlowGraph V) (S : Finset V) :
    (G.scale c hc).boundary S = c * G.boundary S := by
  simp [boundary, cut, scale, Finset.mul_sum]

/-- Volume in `G` decomposes into internal volume in `G[A]` plus cut weight across `(S, Aᶜ)`. -/
theorem vol_eq_induced_add_cut (G : FlowGraph V) {S A : Finset V} (hSA : S ⊆ A) :
    G.vol S = (G.induced A).vol S + G.cut S Aᶜ := by
  unfold vol deg cut induced
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huA : u ∈ A := hSA hu
  have h1 : (∑ v : V, if u ∈ A ∧ v ∈ A then G.w u v else 0) = ∑ v ∈ A, G.w u v := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun v _ => rfl
    ext v; simp [huA]
  rw [h1]
  exact (Finset.sum_add_sum_compl A (fun v => G.w u v)).symm

/-- Induced subgraph degrees are at most ambient degrees. -/
theorem induced_deg_le (G : FlowGraph V) (A : Finset V) (u : V) :
    (G.induced A).deg u ≤ G.deg u := by
  unfold deg
  refine Finset.sum_le_sum fun v _ => ?_
  dsimp only [induced]
  split_ifs
  · exact le_rfl
  · exact G.w_nonneg u v

/-- Induced subgraph volume is at most ambient volume. -/
theorem induced_vol_le (G : FlowGraph V) (A S : Finset V) :
    (G.induced A).vol S ≤ G.vol S :=
  Finset.sum_le_sum fun u _ => G.induced_deg_le A u

/-- Induced subgraph volume depends only on `S ∩ A`. -/
theorem induced_vol_inter (G : FlowGraph V) (A S : Finset V) :
    (G.induced A).vol S = (G.induced A).vol (S ∩ A) := by
  unfold vol deg induced
  symm
  refine Finset.sum_subset Finset.inter_subset_left fun u hu hnot => ?_
  have huA : u ∉ A := fun h => hnot (Finset.mem_inter.mpr ⟨hu, h⟩)
  exact Finset.sum_eq_zero fun v _ => by simp [huA]

/-- Total volume of `G.induced A` equals `(G.induced A).vol A`. -/
theorem induced_totalVol_eq (G : FlowGraph V) (A : Finset V) :
    (G.induced A).totalVol = (G.induced A).vol A := by
  unfold totalVol
  rw [G.induced_vol_inter A Finset.univ, Finset.univ_inter]

omit [Fintype V] in
/-- Cut of `G.induced A` between `S` and `T` equals `G.cut (S ∩ A) (T ∩ A)`. -/
theorem induced_cut_eq (G : FlowGraph V) (A S T : Finset V) :
    (G.induced A).cut S T = G.cut (S ∩ A) (T ∩ A) := by
  unfold cut induced
  have hinner : ∀ u ∈ S,
      (∑ v ∈ T, if u ∈ A ∧ v ∈ A then G.w u v else 0) =
        if u ∈ A then ∑ v ∈ T ∩ A, G.w u v else 0 := by
    intro u _
    by_cases huA : u ∈ A
    · simp only [huA, true_and, ↓reduceIte]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp
    · simp [huA]
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u; simp

/-- Boundary of `S` in `G.induced A` equals `G.cut (S ∩ A) (A \ (S ∩ A))`. -/
theorem induced_boundary_eq (G : FlowGraph V) (A S : Finset V) :
    (G.induced A).boundary S = G.cut (S ∩ A) (A \ (S ∩ A)) := by
  unfold boundary
  rw [G.induced_cut_eq A S Sᶜ]
  congr 1
  ext v; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]; tauto

/-- For `S ⊆ A`, the internal cut `G.cut S (A \ S)` is at most `G.boundary S`. -/
theorem induced_boundary_le (G : FlowGraph V) {S A : Finset V} (_hSA : S ⊆ A) :
    G.cut S (A \ S) ≤ G.boundary S := by
  refine G.cut_mono Subset.rfl ?_
  intro v hv
  exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2

/-- A flow graph `G` is a **`φ`-expander** (`Φ(G) ≥ φ`) if `φ ≥ 0` and every cut `S`
satisfies `φ * min(vol(S), vol(Sᶜ)) ≤ boundary(S)`. -/
def IsPhiExpander (G : FlowGraph V) (φ : ℝ) : Prop :=
  0 ≤ φ ∧ ∀ S : Finset V, φ * min (G.vol S) (G.vol Sᶜ) ≤ G.boundary S

/-- Equivalent half-volume characterization of `IsPhiExpander`: it suffices to verify
`φ * vol(S) ≤ boundary(S)` on subsets with `2 * vol(S) ≤ totalVol`. -/
theorem isPhiExpander_of_half (G : FlowGraph V) {φ : ℝ} (hφ : 0 ≤ φ)
    (h : ∀ S : Finset V, 2 * G.vol S ≤ G.totalVol → φ * G.vol S ≤ G.boundary S) :
    G.IsPhiExpander φ := by
  refine ⟨hφ, fun S => ?_⟩
  have hsum := G.vol_compl_add S
  by_cases hle : G.vol S ≤ G.vol Sᶜ
  · rw [min_eq_left hle]
    exact h S (by linarith)
  · push Not at hle
    rw [min_eq_right (le_of_lt hle), ← G.boundary_compl S]
    exact h Sᶜ (by linarith)

/-- Conductance expansion of the induced subgraph `G[A]` with parameter `φ`. -/
def IsInducedPhiExpander (G : FlowGraph V) (A : Finset V) (φ : ℝ) : Prop :=
  0 ≤ φ ∧ ∀ S : Finset V, S ⊆ A →
    φ * min ((G.induced A).vol S) ((G.induced A).vol (A \ S)) ≤ G.cut S (A \ S)

/-- Induced `φ`-expansion on `A` is equivalent to `IsPhiExpander (G.induced A) φ`. -/
theorem isInducedPhiExpander_iff (G : FlowGraph V) (A : Finset V) (φ : ℝ) :
    G.IsInducedPhiExpander A φ ↔ (G.induced A).IsPhiExpander φ := by
  constructor
  · rintro ⟨hφ, h⟩
    refine ⟨hφ, fun S => ?_⟩
    have hSA : S ∩ A ⊆ A := Finset.inter_subset_right
    have h1 : (G.induced A).vol S = (G.induced A).vol (S ∩ A) := G.induced_vol_inter A S
    have h2 : (G.induced A).vol Sᶜ = (G.induced A).vol (A \ (S ∩ A)) := by
      rw [G.induced_vol_inter A Sᶜ]
      congr 1
      ext v; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]; tauto
    rw [h1, h2, G.induced_boundary_eq A S]
    exact h (S ∩ A) hSA
  · rintro ⟨hφ, h⟩
    refine ⟨hφ, fun S hSA => ?_⟩
    have hS : S ∩ A = S := Finset.inter_eq_left.mpr hSA
    have h1 : (G.induced A).vol Sᶜ = (G.induced A).vol (A \ S) := by
      rw [G.induced_vol_inter A Sᶜ]
      congr 1
      ext v; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]; tauto
    have h2 := h S
    rw [G.induced_boundary_eq A S, hS, h1] at h2
    exact h2

/-- Unweighted (cardinality) `α`-edge expansion: `α * min(|S|, |Sᶜ|) ≤ boundary(S)` for all `S`. -/
def IsEdgeExpander (G : FlowGraph V) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ S : Finset V, α * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ G.boundary S

/-- Half-cardinality characterization of `IsEdgeExpander`. -/
theorem isEdgeExpander_of_half (G : FlowGraph V) {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → α * (S.card : ℝ) ≤ G.boundary S) :
    G.IsEdgeExpander α := by
  refine ⟨hα, fun S => ?_⟩
  have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  by_cases hle : (S.card : ℝ) ≤ (Sᶜ.card : ℝ)
  · rw [min_eq_left hle]
    have hnat : S.card ≤ Sᶜ.card := by exact_mod_cast hle
    exact h S (by omega)
  · push Not at hle
    rw [min_eq_right (le_of_lt hle), ← G.boundary_compl S]
    have hnat : Sᶜ.card ≤ S.card := by exact_mod_cast le_of_lt hle
    exact h Sᶜ (by omega)

/-- For a graph with maximum degree at most `D > 0`, edge expansion `α` implies conductance
`α / D` (since `vol(S) ≤ D * |S|`). -/
theorem isPhiExpander_of_isEdgeExpander_maxDeg (G : FlowGraph V) {α D : ℝ}
    (hD : 0 < D) (hdeg : ∀ u, G.deg u ≤ D) (hexp : G.IsEdgeExpander α) :
    G.IsPhiExpander (α / D) := by
  refine ⟨div_nonneg hexp.1 (le_of_lt hD), fun S => ?_⟩
  have hvolS : G.vol S ≤ D * (S.card : ℝ) := by
    calc G.vol S = ∑ u ∈ S, G.deg u := rfl
      _ ≤ ∑ _u ∈ S, D := Finset.sum_le_sum fun u _ => hdeg u
      _ = D * (S.card : ℝ) := by simp [mul_comm]
  have hvolSc : G.vol Sᶜ ≤ D * (Sᶜ.card : ℝ) := by
    calc G.vol Sᶜ = ∑ u ∈ Sᶜ, G.deg u := rfl
      _ ≤ ∑ _u ∈ Sᶜ, D := Finset.sum_le_sum fun u _ => hdeg u
      _ = D * (Sᶜ.card : ℝ) := by simp [mul_comm]
  have hmin : min (G.vol S) (G.vol Sᶜ) ≤ D * min (S.card : ℝ) (Sᶜ.card : ℝ) := by
    rw [mul_min_of_nonneg _ _ (le_of_lt hD)]
    exact min_le_min hvolS hvolSc
  calc (α / D) * min (G.vol S) (G.vol Sᶜ)
      ≤ (α / D) * (D * min (S.card : ℝ) (Sᶜ.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hmin (div_nonneg hexp.1 (le_of_lt hD))
    _ = α * min (S.card : ℝ) (Sᶜ.card : ℝ) := by field_simp
    _ ≤ G.boundary S := hexp.2 S

end FlowGraph

/-! ## Section 2: Multicommodity flow embeddings and conductance transfer -/

section FlowEmbeddings

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Net outflow of an antisymmetric flow `f : V → V → ℝ` from vertex `x`. -/
def flowNetOut (f : V → V → ℝ) (x : V) : ℝ :=
  ∑ y : V, f x y

/-- Sum of net outflows over `S` equals total flow crossing from `S` to `Sᶜ` whenever `f` is
antisymmetric (`f x y = -f y x`). -/
theorem sum_flowNetOut_eq_cut {f : V → V → ℝ} (hanti : ∀ x y, f x y = -f y x) (S : Finset V) :
    ∑ x ∈ S, flowNetOut f x = ∑ x ∈ S, ∑ y ∈ Sᶜ, f x y := by
  unfold flowNetOut
  have hsplit : ∀ x ∈ S, (∑ y : V, f x y) = (∑ y ∈ S, f x y) + ∑ y ∈ Sᶜ, f x y :=
    fun x _ => (Finset.sum_add_sum_compl S (fun y => f x y)).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hzero : ∑ x ∈ S, ∑ y ∈ S, f x y = 0 := by
    have hneg : ∑ x ∈ S, ∑ y ∈ S, f x y = -(∑ x ∈ S, ∑ y ∈ S, f x y) := by
      calc ∑ x ∈ S, ∑ y ∈ S, f x y
          = ∑ y ∈ S, ∑ x ∈ S, f x y := Finset.sum_comm
        _ = ∑ y ∈ S, ∑ x ∈ S, (-f y x) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hanti x y
        _ = -(∑ y ∈ S, ∑ x ∈ S, f y x) := by simp [Finset.sum_neg_distrib]
    linarith
  linarith

/-- A fractional multicommodity embedding of demand graph `H` into host graph `G` with
congestion `c ≥ 0`: each ordered demand pair `(u, v)` with `u ≠ v` is routed by an
antisymmetric unit flow `f u v` from `u` to `v`, and the total positive flow along every
directed edge `(x, y)` weighted by `H.w u v` is at most `c * G.w x y`. -/
structure FlowEmbedding (H G : FlowGraph V) (c : ℝ) where
  -- Nonnegativity of congestion.
  c_nonneg : 0 ≤ c
  -- Unit commodity flow from `u` to `v`.
  f : V → V → V → V → ℝ
  -- Antisymmetry of each commodity flow.
  f_anti : ∀ u v x y, f u v x y = -f u v y x
  -- Flow conservation: net outflow is `+1` at `u`, `-1` at `v`, and `0` elsewhere (for `u ≠ v`).
  f_cons : ∀ u v x, u ≠ v →
    flowNetOut (f u v) x = (if x = u then 1 else 0) - (if x = v then 1 else 0)
  -- Directional edge congestion constraint on every pair `(x, y)`.
  congestion : ∀ x y, ∑ u : V, ∑ v : V, H.w u v * max 0 (f u v x y) ≤ c * G.w x y

namespace FlowEmbedding

/-- Every graph embeds into itself with exact congestion `1`. -/
def identity (G : FlowGraph V) : FlowEmbedding G G 1 where
  c_nonneg := by norm_num
  f := fun u v x y =>
    if u ≠ v then (if x = u ∧ y = v then 1 else if x = v ∧ y = u then -1 else 0) else 0
  f_anti := fun u v x y => by
    by_cases huv : u = v
    · simp [huv]
    · by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hne : y ≠ x := Ne.symm huv
        simp [huv, hne]
      · by_cases h2 : x = v ∧ y = u
        · rcases h2 with ⟨rfl, rfl⟩
          have hne : x ≠ y := Ne.symm huv
          simp [huv, hne]
        · have h3 : ¬(y = u ∧ x = v) := fun ⟨hy, hx⟩ => h2 ⟨hx, hy⟩
          have h4 : ¬(y = v ∧ x = u) := fun ⟨hy, hx⟩ => h1 ⟨hx, hy⟩
          simp [huv, h1, h2, h3, h4]
  f_cons := fun u v x huv => by
    unfold flowNetOut
    by_cases hxu : x = u
    · subst x
      simp [huv]
    · by_cases hxv : x = v
      · subst x
        have hne : v ≠ u := Ne.symm huv
        simp [huv, hne]
      · simp [huv, hxu, hxv]
  congestion := fun x y => by
    by_cases hxy : x = y
    · subst y
      have hz : ∀ u v : V,
          G.w u v * max 0 (if u ≠ v then (if x = u ∧ x = v then (1 : ℝ) else
            if x = v ∧ x = u then -1 else 0) else 0) = 0 := by
        intro u v
        by_cases huv : u = v
        · simp [huv]
        · have hnot : ¬(x = u ∧ x = v) := fun ⟨h1, h2⟩ => huv (h1.symm.trans h2)
          have hnot2 : ¬(x = v ∧ x = u) := fun ⟨h1, h2⟩ => huv (h2.symm.trans h1)
          simp [huv, hnot, hnot2]
      simp_rw [hz]
      simp [G.w_self]
    · have hsingle : (∑ u : V, ∑ v : V, G.w u v *
          max 0 (if u ≠ v then (if x = u ∧ y = v then (1 : ℝ) else
            if x = v ∧ y = u then -1 else 0) else 0)) = G.w x y := by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp [hxy]
          · intro v _ hvy
            by_cases hxv : x = v
            · simp [hxv]
            · simp [hxv, hvy.symm]
          · intro hy; exact absurd (Finset.mem_univ y) hy
        · intro u _ hux
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases huv : u = v
          · simp [huv]
          · by_cases h2 : x = v ∧ y = u
            · simp [huv, h2]
            · have h1 : ¬(x = u ∧ y = v) := fun ⟨h, _⟩ => hux h.symm
              simp [huv, h1, h2]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [hsingle, one_mul]

/-- **Cut Domination Theorem:** If `H` embeds into `G` with congestion `c`, then for every cut
`S : Finset V`, `H.boundary S ≤ c * G.boundary S`. -/
theorem boundary_le {H G : FlowGraph V} {c : ℝ} (E : FlowEmbedding H G c) (S : Finset V) :
    H.boundary S ≤ c * G.boundary S := by
  have hunit : ∀ u ∈ S, ∀ v ∈ Sᶜ, ∑ x ∈ S, ∑ y ∈ Sᶜ, E.f u v x y = 1 := by
    intro u hu v hv
    have huv : u ≠ v := fun h => (Finset.mem_compl.mp hv) (h ▸ hu)
    rw [← sum_flowNetOut_eq_cut (E.f_anti u v) S]
    have hcons : ∀ x ∈ S, flowNetOut (E.f u v) x = if x = u then 1 else 0 := by
      intro x hx
      have hxv : x ≠ v := fun h => (Finset.mem_compl.mp hv) (h ▸ hx)
      rw [E.f_cons u v x huv]
      simp [hxv]
    rw [Finset.sum_congr rfl hcons, Finset.sum_ite_eq' S u]
    simp [hu]
  have hrew : H.boundary S =
      ∑ x ∈ S, ∑ y ∈ Sᶜ, ∑ u ∈ S, ∑ v ∈ Sᶜ, H.w u v * E.f u v x y := by
    calc H.boundary S
        = ∑ u ∈ S, ∑ v ∈ Sᶜ, H.w u v * (∑ x ∈ S, ∑ y ∈ Sᶜ, E.f u v x y) := by
            unfold FlowGraph.boundary FlowGraph.cut
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
            rw [hunit u hu v hv, mul_one]
      _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ x ∈ S, ∑ y ∈ Sᶜ, H.w u v * E.f u v x y := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      _ = ∑ x ∈ S, ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ y ∈ Sᶜ, H.w u v * E.f u v x y := by
            trans (∑ u ∈ S, ∑ x ∈ S, ∑ v ∈ Sᶜ, ∑ y ∈ Sᶜ, H.w u v * E.f u v x y)
            · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ x ∈ S, ∑ y ∈ Sᶜ, ∑ u ∈ S, ∑ v ∈ Sᶜ, H.w u v * E.f u v x y := by
            refine Finset.sum_congr rfl fun x _ => ?_
            trans (∑ u ∈ S, ∑ y ∈ Sᶜ, ∑ v ∈ Sᶜ, H.w u v * E.f u v x y)
            · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
            · exact Finset.sum_comm
  rw [hrew]
  have hbound : ∀ x ∈ S, ∀ y ∈ Sᶜ,
      (∑ u ∈ S, ∑ v ∈ Sᶜ, H.w u v * E.f u v x y) ≤ c * G.w x y := by
    intro x _ y _
    calc ∑ u ∈ S, ∑ v ∈ Sᶜ, H.w u v * E.f u v x y
        ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, H.w u v * max 0 (E.f u v x y) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (le_max_right _ _) (H.w_nonneg u v)
      _ ≤ ∑ u : V, ∑ v : V, H.w u v * max 0 (E.f u v x y) := by
          refine le_trans (Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ) fun v _ _ =>
              mul_nonneg (H.w_nonneg u v) (le_max_left _ _)) ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun u _ _ =>
            Finset.sum_nonneg fun v _ => mul_nonneg (H.w_nonneg u v) (le_max_left _ _)
      _ ≤ c * G.w x y := E.congestion x y
  calc ∑ x ∈ S, ∑ y ∈ Sᶜ, ∑ u ∈ S, ∑ v ∈ Sᶜ, H.w u v * E.f u v x y
      ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, c * G.w x y :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hbound x hx y hy
    _ = c * G.boundary S := by
        unfold FlowGraph.boundary FlowGraph.cut
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

/-- Edge-expansion transfer under a congestion-`c` flow embedding: if `H` is an `α`-edge
expander and embeds into `G` with congestion `c > 0`, then `G` is an `(α / c)`-edge expander. -/
theorem edgeExpander_transfer {H G : FlowGraph V} {c α : ℝ} (hc : 0 < c)
    (E : FlowEmbedding H G c) (hexp : H.IsEdgeExpander α) :
    G.IsEdgeExpander (α / c) := by
  refine ⟨div_nonneg hexp.1 (le_of_lt hc), fun S => ?_⟩
  have h1 := hexp.2 S
  have h2 := E.boundary_le S
  have h3 : α * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ c * G.boundary S := le_trans h1 h2
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  linarith

/-- Conductance transfer under a congestion-`c` flow embedding when `deg_G(u) ≤ β * deg_H(u)`
for every vertex `u`: if `H` is a `φ_H`-expander, then `G` is a `(φ_H / (c * β))`-expander. -/
theorem phiExpander_transfer {H G : FlowGraph V} {c β φH : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (E : FlowEmbedding H G c) (hdeg : ∀ u, G.deg u ≤ β * H.deg u) (hexp : H.IsPhiExpander φH) :
    G.IsPhiExpander (φH / (c * β)) := by
  refine ⟨div_nonneg hexp.1 (le_of_lt (mul_pos hc hβ)), fun S => ?_⟩
  have hvolS : G.vol S ≤ β * H.vol S := by
    calc G.vol S = ∑ u ∈ S, G.deg u := rfl
      _ ≤ ∑ u ∈ S, β * H.deg u := Finset.sum_le_sum fun u _ => hdeg u
      _ = β * H.vol S := by rw [← Finset.mul_sum]; rfl
  have hvolSc : G.vol Sᶜ ≤ β * H.vol Sᶜ := by
    calc G.vol Sᶜ = ∑ u ∈ Sᶜ, G.deg u := rfl
      _ ≤ ∑ u ∈ Sᶜ, β * H.deg u := Finset.sum_le_sum fun u _ => hdeg u
      _ = β * H.vol Sᶜ := by rw [← Finset.mul_sum]; rfl
  have hmin : min (G.vol S) (G.vol Sᶜ) ≤ β * min (H.vol S) (H.vol Sᶜ) := by
    rw [mul_min_of_nonneg _ _ (le_of_lt hβ)]
    exact min_le_min hvolS hvolSc
  have hcb : 0 < c * β := mul_pos hc hβ
  have hcut : φH * min (H.vol S) (H.vol Sᶜ) ≤ c * G.boundary S :=
    le_trans (hexp.2 S) (E.boundary_le S)
  rw [div_mul_eq_mul_div, div_le_iff₀ hcb]
  calc φH * min (G.vol S) (G.vol Sᶜ)
      ≤ φH * (β * min (H.vol S) (H.vol Sᶜ)) := mul_le_mul_of_nonneg_left hmin hexp.1
    _ = β * (φH * min (H.vol S) (H.vol Sᶜ)) := by ring
    _ ≤ β * (c * G.boundary S) := mul_le_mul_of_nonneg_left hcut (le_of_lt hβ)
    _ = G.boundary S * (c * β) := by ring

/-- Cut bound for a sum of individually embedded graphs: if each `H_i` embeds into `G` with
congestion `c`, then their sum graph satisfies `boundary (∑ H_i) S ≤ (∑ c) * G.boundary S`. -/
theorem boundary_le_sum {G : FlowGraph V} {Hs : List (FlowGraph V)} {c : ℝ}
    (hc : 0 ≤ c) (hE : ∀ H ∈ Hs, Nonempty (FlowEmbedding H G c)) (S : Finset V) :
    (Hs.foldr FlowGraph.add (FlowGraph.empty V)).boundary S ≤ (Hs.length : ℝ) * c * G.boundary S := by
  induction Hs with
  | nil =>
      simp [FlowGraph.empty, FlowGraph.boundary, FlowGraph.cut]
  | cons H rest ih =>
      simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [FlowGraph.boundary_add]
      obtain ⟨E⟩ := hE H (List.mem_cons_self ..)
      have hH := E.boundary_le S
      have hrest := ih (fun H' hmem => hE H' (List.mem_cons_of_mem H hmem))
      have _ := hc
      linarith

end FlowEmbedding

end FlowEmbeddings

/-! ## Section 3: Khandekar–Rao–Vazirani (`KRV '09`) cut-matching game and potentials -/

section KRVCutMatching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A (possibly partial) matching on `V`, modeled as an involution `toFun : V → V`. Fixed
points (`toFun v = v`) represent unmatched vertices; pairs `{v, toFun v}` with `toFun v ≠ v`
are matched edges. -/
structure Matching (V : Type*) where
  -- Partner map of the matching.
  toFun : V → V
  -- Involution property: `M(M(v)) = v`.
  invol : ∀ v, toFun (toFun v) = v

/-- Coerce a matching to its underlying partner map. -/
instance : CoeFun (Matching V) (fun _ => V → V) := ⟨Matching.toFun⟩

/-- The partner map of a matching is an equivalence `V ≃ V`. -/
def Matching.toEquiv (M : Matching V) : V ≃ V where
  toFun := M.toFun
  invFun := M.toFun
  left_inv := M.invol
  right_inv := M.invol

/-- The unit-weight `FlowGraph` of a matching `M`: edge weight `1` on matched pairs
`{u, M u}` with `u ≠ M u`, and `0` elsewhere. -/
def matchingGraph (M : Matching V) : FlowGraph V where
  w := fun u v => if u ≠ v ∧ M u = v then 1 else 0
  w_symm := fun u v => by
    by_cases h : u ≠ v ∧ M u = v
    · have h' : v ≠ u ∧ M v = u := ⟨h.1.symm, by rw [← h.2, M.invol]⟩
      simp [h, h']
    · have h' : ¬(v ≠ u ∧ M v = u) := fun ⟨hne, hmv⟩ =>
        h ⟨hne.symm, by rw [← hmv, M.invol]⟩
      simp [h, h']
  w_nonneg := fun u v => by split_ifs <;> norm_num
  w_self := fun u => by simp

/-- The weighted multigraph formed by summing a list of matchings `Ms`. -/
def matchingUnionGraph (Ms : List (Matching V)) : FlowGraph V :=
  (Ms.map matchingGraph).foldr FlowGraph.add (FlowGraph.empty V)

/-- Exact count of matching edges of `M` crossing cut `(S, Sᶜ)`. -/
theorem matchingGraph_boundary_eq (M : Matching V) (S : Finset V) :
    (matchingGraph M).boundary S =
      ∑ v ∈ Sᶜ, if M v ∈ S then (1 : ℝ) else 0 := by
  unfold FlowGraph.boundary FlowGraph.cut matchingGraph
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  by_cases hmv : M v ∈ S
  · have hne : M v ≠ v := fun h => (Finset.mem_compl.mp hv) (h ▸ hmv)
    rw [Finset.sum_eq_single (M v)]
    · simp [hne, M.invol, hmv]
    · intro u _ humv
      have hnot : ¬(u ≠ v ∧ M u = v) := fun ⟨_, hmu⟩ =>
        humv (by rw [← hmu, M.invol])
      simp [hnot]
    · intro hnot; exact absurd hmv hnot
  · simp only [hmv, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hnot : ¬(u ≠ v ∧ M u = v) := fun ⟨_, hmu⟩ =>
      hmv (by rw [← hmu, M.invol]; exact hu)
    simp [hnot]

/-- A real `V × V` matrix `P` is doubly stochastic (`P v u` is the fraction of commodity `u`
currently located at vertex `v`). -/
structure IsDoublyStochastic (P : V → V → ℝ) : Prop where
  -- Entrywise nonnegativity.
  nonneg : ∀ v u, 0 ≤ P v u
  -- Every vertex holds total commodity mass `1`.
  row_sum : ∀ v, ∑ u : V, P v u = 1
  -- Every commodity has total mass `1` across all vertices.
  col_sum : ∀ u, ∑ v : V, P v u = 1

/-- Initial commodity matrix `P_0 = I`: vertex `v` holds `1` unit of commodity `v`. -/
def initDist : V → V → ℝ := fun v u => if v = u then 1 else 0

/-- The identity matrix `initDist` is doubly stochastic. -/
theorem isDoublyStochastic_initDist : IsDoublyStochastic (initDist : V → V → ℝ) where
  nonneg := fun v u => by unfold initDist; split_ifs <;> norm_num
  row_sum := fun v => by simp [initDist]
  col_sum := fun u => by simp [initDist]

/-- One round of KRV matching-averaging: matched partners `v` and `M v` average their commodity
vectors `P'(v, u) = (P(v, u) + P(M v, u)) / 2`. -/
noncomputable def matchingAvgStep (M : Matching V) (P : V → V → ℝ) : V → V → ℝ :=
  fun v u => (P v u + P (M v) u) / 2

omit [DecidableEq V] in
/-- Matching averaging preserves double stochasticity. -/
theorem isDoublyStochastic_matchingAvgStep (M : Matching V) {P : V → V → ℝ}
    (hP : IsDoublyStochastic P) : IsDoublyStochastic (matchingAvgStep M P) where
  nonneg := fun v u => by
    unfold matchingAvgStep
    linarith [hP.nonneg v u, hP.nonneg (M v) u]
  row_sum := fun v => by
    unfold matchingAvgStep
    rw [← Finset.sum_div, Finset.sum_add_distrib, hP.row_sum v, hP.row_sum (M v)]
    norm_num
  col_sum := fun u => by
    unfold matchingAvgStep
    rw [← Finset.sum_div, Finset.sum_add_distrib, hP.col_sum u]
    have hbij : ∑ v : V, P (M v) u = ∑ v : V, P v u :=
      Fintype.sum_equiv M.toEquiv (fun v => P (M v) u) (fun v => P v u) fun _ => rfl
    rw [hbij, hP.col_sum u]
    norm_num

/-- Multi-round KRV commodity matrix after applying a sequence of matchings `Ms` (left to right)
starting from `initDist`. -/
noncomputable def runCutMatching (Ms : List (Matching V)) : V → V → ℝ :=
  Ms.foldl (fun P M => matchingAvgStep M P) initDist

omit [DecidableEq V] in
/-- Helper: folding `matchingAvgStep` from any doubly stochastic matrix stays doubly stochastic. -/
theorem isDoublyStochastic_foldl_matchingAvgStep (Ms : List (Matching V)) {P : V → V → ℝ}
    (hP : IsDoublyStochastic P) :
    IsDoublyStochastic (Ms.foldl (fun Q M => matchingAvgStep M Q) P) := by
  induction Ms generalizing P with
  | nil => exact hP
  | cons M rest ih => exact ih (isDoublyStochastic_matchingAvgStep M hP)

/-- Every `runCutMatching Ms` matrix is doubly stochastic. -/
theorem isDoublyStochastic_runCutMatching (Ms : List (Matching V)) :
    IsDoublyStochastic (runCutMatching Ms) :=
  isDoublyStochastic_foldl_matchingAvgStep Ms isDoublyStochastic_initDist

/-- The **KRV `L₂²` potential function** `Φ(P) = ∑_{v, u} (P v u - 1 / n)²`. -/
noncomputable def krvPotential (P : V → V → ℝ) : ℝ :=
  ∑ v : V, ∑ u : V, (P v u - 1 / (Fintype.card V : ℝ)) ^ 2

omit [DecidableEq V] in
/-- The KRV potential is always nonnegative. -/
theorem krvPotential_nonneg (P : V → V → ℝ) : 0 ≤ krvPotential P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Initial KRV potential on a nonempty `n`-vertex graph equals `n - 1`. -/
theorem krvPotential_init [Nonempty V] :
    krvPotential (initDist : V → V → ℝ) = (Fintype.card V : ℝ) - 1 := by
  unfold krvPotential initDist
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hrow : ∀ v : V,
      (∑ u : V, ((if v = u then (1 : ℝ) else 0) - 1 / n) ^ 2) = 1 - 1 / n := by
    intro v
    have hsplit : (∑ u : V, ((if v = u then (1 : ℝ) else 0) - 1 / n) ^ 2) =
        ((1 - 1 / n) ^ 2) + ∑ u ∈ Finset.univ.erase v, (0 - 1 / n) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : v ≠ u := (Finset.mem_erase.mp hu).1.symm
      simp [hne]
    rw [hsplit]
    have hcard : ((Finset.univ.erase v).card : ℝ) = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
    ring
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change n * (1 - 1 / n) = n - 1
  field_simp

omit [DecidableEq V] in
/-- **Exact KRV One-Round Potential Drop Identity:**
`Φ(matchingAvgStep M P) = Φ(P) - (1/4) ∑_{v, u} (P v u - P (M v) u)²`. -/
theorem krvPotential_step_eq (M : Matching V) (P : V → V → ℝ) :
    krvPotential (matchingAvgStep M P) =
      krvPotential P - (1 / 4 : ℝ) * ∑ v : V, ∑ u : V, (P v u - P (M v) u) ^ 2 := by
  unfold krvPotential matchingAvgStep
  set invN : ℝ := 1 / (Fintype.card V : ℝ)
  have hpara : ∀ v u : V,
      ((P v u + P (M v) u) / 2 - invN) ^ 2 =
        ((P v u - invN) ^ 2 + (P (M v) u - invN) ^ 2) / 2 -
          (1 / 4 : ℝ) * (P v u - P (M v) u) ^ 2 := by
    intro v u; ring
  simp_rw [hpara, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  have hhalf : ∀ u : V,
      (∑ v : V, ((P v u - invN) ^ 2 + (P (M v) u - invN) ^ 2) / 2) =
        ∑ v : V, (P v u - invN) ^ 2 := by
    intro u
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hbij : ∑ v : V, (P (M v) u - invN) ^ 2 = ∑ v : V, (P v u - invN) ^ 2 :=
      Fintype.sum_equiv M.toEquiv (fun v => (P (M v) u - invN) ^ 2)
        (fun v => (P v u - invN) ^ 2) fun _ => rfl
    rw [hbij]
    ring
  rw [Finset.sum_comm]
  simp_rw [hhalf]
  exact Finset.sum_comm

omit [DecidableEq V] in
/-- Matching averaging never increases the KRV `L₂²` potential. -/
theorem krvPotential_step_le (M : Matching V) (P : V → V → ℝ) :
    krvPotential (matchingAvgStep M P) ≤ krvPotential P := by
  rw [krvPotential_step_eq]
  have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ v : V, ∑ u : V, (P v u - P (M v) u) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

-- Scalar KL divergence term `p * log(p / q) - p + q` (extended continuously by `q` at `p = 0`).
private noncomputable def klTerm (p q : ℝ) : ℝ :=
  if p = 0 then q else p * Real.log (p / q) - p + q

-- Elementary Pinsker-type scalar bound on `[0, 1] × (0, 1]`: `(p - q)² ≤ 2 * klTerm p q`.
private theorem sq_sub_le_two_mul_klTerm {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (p - q) ^ 2 ≤ 2 * klTerm p q := by
  by_cases hpz : p = 0
  · subst hpz
    unfold klTerm
    simp only [↓reduceIte]
    nlinarith
  · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
    unfold klTerm
    simp only [hpz, ↓reduceIte]
    let g : ℝ → ℝ := fun x => x * Real.log (x / q) - x + q - (x - q) ^ 2 / 2
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
        HasDerivAt g (Real.log (x / q) - (x - q)) x := by
      intro x hx
      have hxpos : 0 < x := hx.1
      have hxq : x / q ≠ 0 := div_ne_zero (ne_of_gt hxpos) (ne_of_gt hq0)
      have h1 : HasDerivAt (fun t => t * Real.log (t / q))
          (1 * Real.log (x / q) + x * ((1 / q) / (x / q))) x := by
        have hl : HasDerivAt (fun t => Real.log (t / q)) ((1 / q) / (x / q)) x := by
          have hd : HasDerivAt (fun t => t / q) (1 / q) x := (hasDerivAt_id x).div_const q
          exact hd.log hxq
        exact (hasDerivAt_id x).mul hl
      have h2 : HasDerivAt (fun t => t) 1 x := hasDerivAt_id x
      have h3 : HasDerivAt (fun t => (t - q) ^ 2 / 2) (2 * (x - q) ^ 1 * 1 / 2) x := by
        have hs : HasDerivAt (fun t => t - q) 1 x := (hasDerivAt_id x).sub_const q
        exact (hs.pow 2).div_const 2
      have hall := ((h1.sub h2).add_const q).sub h3
      convert hall using 1
      have hqne : q ≠ 0 := ne_of_gt hq0
      have hxne : x ≠ 0 := ne_of_gt hxpos
      field_simp
      ring
    have hlog_ge : ∀ x, q ≤ x → x ≤ 1 → 0 ≤ Real.log (x / q) - (x - q) := by
      intro x hqx hx1
      have hxpos : 0 < x := lt_of_lt_of_le hq0 hqx
      have hinv : Real.log (q / x) ≤ q / x - 1 := Real.log_le_sub_one_of_pos (div_pos hq0 hxpos)
      have hneg : Real.log (x / q) = -Real.log (q / x) := by
        rw [← Real.log_inv, inv_div]
      have hlb : 1 - q / x ≤ Real.log (x / q) := by linarith
      have hcmp : x - q ≤ 1 - q / x := by
        have hmul : (x - q) * x ≤ (1 - q / x) * x := by
          have h1 : (1 - q / x) * x = x - q := by field_simp
          rw [h1]
          nlinarith
        exact le_of_mul_le_mul_right hmul hxpos
      linarith
    have hlog_le : ∀ x, 0 < x → x ≤ q → Real.log (x / q) - (x - q) ≤ 0 := by
      intro x hxpos hxq
      have hub : Real.log (x / q) ≤ x / q - 1 := Real.log_le_sub_one_of_pos (div_pos hxpos hq0)
      have hcmp : x / q - 1 ≤ x - q := by
        have hmul : (x / q - 1) * q ≤ (x - q) * q := by
          have h1 : (x / q - 1) * q = x - q := by field_simp
          rw [h1]
          nlinarith
        exact le_of_mul_le_mul_right hmul hq0
      linarith
    have hge0 : 0 ≤ g p := by
      rcases le_total q p with hqp | hpq
      · rcases eq_or_lt_of_le hqp with rfl | hlt
        · simp [g, div_self (ne_of_gt hq0)]
        · have hcont : ContinuousOn g (Set.Icc q p) := by
            intro x hx
            exact (hderiv x ⟨lt_of_lt_of_le hq0 hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ g (Set.Ioo q p) := fun x hx =>
            (hderiv x ⟨lt_trans hq0 hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
          obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hlt hcont hdiff
          have hderiv_c : deriv g c = Real.log (c / q) - (c - q) :=
            (hderiv c ⟨lt_trans hq0 hc.1, by linarith [hc.2]⟩).deriv
          have hnonneg : 0 ≤ deriv g c := by
            rw [hderiv_c]
            exact hlog_ge c (le_of_lt hc.1) (le_trans (le_of_lt hc.2) hp1)
          have hgq : g q = 0 := by simp [g, div_self (ne_of_gt hq0)]
          rw [hgq, sub_zero] at hce
          have hpos : 0 < p - q := sub_pos.mpr hlt
          have hdiv : 0 ≤ g p / (p - q) := by linarith
          have hmul := mul_nonneg hdiv (le_of_lt hpos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
      · rcases eq_or_lt_of_le hpq with rfl | hlt
        · simp [g, div_self (ne_of_gt hq0)]
        · have hcont : ContinuousOn g (Set.Icc p q) := by
            intro x hx
            exact (hderiv x ⟨lt_of_lt_of_le hppos hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ g (Set.Ioo p q) := fun x hx =>
            (hderiv x ⟨lt_trans hppos hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
          obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hlt hcont hdiff
          have hderiv_c : deriv g c = Real.log (c / q) - (c - q) :=
            (hderiv c ⟨lt_trans hppos hc.1, by linarith [hc.2]⟩).deriv
          have hnonpos : deriv g c ≤ 0 := by
            rw [hderiv_c]
            exact hlog_le c (lt_trans hppos hc.1) (le_of_lt hc.2)
          have hgq : g q = 0 := by simp [g, div_self (ne_of_gt hq0)]
          rw [hgq, zero_sub] at hce
          have hpos : 0 < q - p := sub_pos.mpr hlt
          have hdiv : -g p / (q - p) ≤ 0 := by linarith
          have hmul : -g p ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg hdiv (le_of_lt hpos)
            rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
          linarith
    dsimp only [g] at hge0
    linarith

-- Convexity of `x ↦ x * log x` on `[0, ∞)` in midpoint form.
private theorem mul_log_midpoint_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) * Real.log ((a + b) / 2) ≤ (a * Real.log a + b * Real.log b) / 2 := by
  by_cases hm : (a + b) / 2 = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · have hmpos : 0 < (a + b) / 2 := lt_of_le_of_ne (by linarith) (Ne.symm hm)
    have hstep : ∀ x : ℝ, 0 ≤ x →
        x * Real.log ((a + b) / 2) + (x - (a + b) / 2) ≤ x * Real.log x := by
      intro x hx
      by_cases hxz : x = 0
      · subst hxz; simp; linarith
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hxz)
        have h1 : Real.log (((a + b) / 2) / x) ≤ ((a + b) / 2) / x - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hmpos hxpos)
        rw [Real.log_div (ne_of_gt hmpos) (ne_of_gt hxpos)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hxpos)
        have h3 : x * (((a + b) / 2) / x - 1) = (a + b) / 2 - x := by field_simp
        rw [h3] at h2
        linarith
    have ha' := hstep a ha
    have hb' := hstep b hb
    linarith

/-- The **KRV Shannon / KL entropy potential**:
`H(P) = ∑_{v, u} P(v, u) * log(n * P(v, u))` (with `0 * log 0 = 0`). -/
noncomputable def krvEntropyPotential (P : V → V → ℝ) : ℝ :=
  ∑ v : V, ∑ u : V, P v u * Real.log ((Fintype.card V : ℝ) * P v u)

/-- Initial entropy potential on a nonempty `n`-vertex graph equals `n * log n`. -/
theorem krvEntropyPotential_init [Nonempty V] :
    krvEntropyPotential (initDist : V → V → ℝ) =
      (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) := by
  unfold krvEntropyPotential initDist
  have hrow : ∀ v : V,
      (∑ u : V, (if v = u then (1 : ℝ) else 0) *
        Real.log ((Fintype.card V : ℝ) * (if v = u then (1 : ℝ) else 0))) =
      Real.log (Fintype.card V : ℝ) := by
    intro v
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [huv.symm]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq V] in
/-- **Pinsker / `L₂`-vs-Entropy Potential Inequality:** For every doubly stochastic matrix `P`
on a nonempty vertex set `V`, `krvPotential P ≤ 2 * krvEntropyPotential P`. -/
theorem krvPotential_le_two_mul_entropy [Nonempty V] {P : V → V → ℝ} (hP : IsDoublyStochastic P) :
    krvPotential P ≤ 2 * krvEntropyPotential P := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hq0 : 0 < 1 / n := one_div_pos.mpr hn
  have hq1 : 1 / n ≤ 1 := by
    rw [div_le_one hn]
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast h1
  have hterm : ∀ v u : V,
      (P v u - 1 / n) ^ 2 ≤ 2 * (P v u * Real.log (n * P v u) - P v u + 1 / n) := by
    intro v u
    have hp0 : 0 ≤ P v u := hP.nonneg v u
    have hp1 : P v u ≤ 1 := by
      have := Finset.single_le_sum (fun w _ => hP.nonneg v w) (Finset.mem_univ u)
      linarith [hP.row_sum v]
    have hkl := sq_sub_le_two_mul_klTerm hp0 hp1 hq0 hq1
    unfold klTerm at hkl
    by_cases hpz : P v u = 0
    · simp only [hpz, ↓reduceIte, zero_mul, sub_zero, zero_add] at hkl ⊢
      exact hkl
    · simp only [hpz, ↓reduceIte] at hkl
      have heq : P v u / (1 / n) = n * P v u := by field_simp
      rw [heq] at hkl
      exact hkl
  have hsum : krvPotential P ≤
      ∑ v : V, ∑ u : V, 2 * (P v u * Real.log (n * P v u) - P v u + 1 / n) :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => hterm v u
  have hrhs : (∑ v : V, ∑ u : V, 2 * (P v u * Real.log (n * P v u) - P v u + 1 / n)) =
      2 * krvEntropyPotential P := by
    unfold krvEntropyPotential
    have hcancel : ∀ v : V,
        (∑ u : V, 2 * (P v u * Real.log (n * P v u) - P v u + 1 / n)) =
          2 * ∑ u : V, P v u * Real.log (n * P v u) := by
      intro v
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          hP.row_sum v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : n * (1 / n) = 1 := by field_simp
      change 2 * ((∑ u : V, P v u * Real.log (n * P v u)) - 1 + n * (1 / n)) = _
      rw [h1]
      ring
    simp_rw [hcancel]
    rw [← Finset.mul_sum]
  linarith

omit [DecidableEq V] in
/-- The KRV entropy potential is nonnegative on every doubly stochastic matrix. -/
theorem krvEntropyPotential_nonneg [Nonempty V] {P : V → V → ℝ} (hP : IsDoublyStochastic P) :
    0 ≤ krvEntropyPotential P := by
  linarith [krvPotential_nonneg P, krvPotential_le_two_mul_entropy hP]

omit [DecidableEq V] in
/-- Matching averaging never increases the KRV entropy potential. -/
theorem krvEntropyPotential_step_le [Nonempty V] (M : Matching V) {P : V → V → ℝ}
    (hP : IsDoublyStochastic P) :
    krvEntropyPotential (matchingAvgStep M P) ≤ krvEntropyPotential P := by
  unfold krvEntropyPotential matchingAvgStep
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ v u : V,
      ((P v u + P (M v) u) / 2) * Real.log (n * ((P v u + P (M v) u) / 2)) ≤
        (P v u * Real.log (n * P v u) + P (M v) u * Real.log (n * P (M v) u)) / 2 := by
    intro v u
    have hm := mul_log_midpoint_le (mul_nonneg (le_of_lt hn) (hP.nonneg v u))
      (mul_nonneg (le_of_lt hn) (hP.nonneg (M v) u))
    have h1 : (n * P v u + n * P (M v) u) / 2 = n * ((P v u + P (M v) u) / 2) := by ring
    rw [h1] at hm
    have h2 : n * (((P v u + P (M v) u) / 2) * Real.log (n * ((P v u + P (M v) u) / 2))) ≤
        n * ((P v u * Real.log (n * P v u) + P (M v) u * Real.log (n * P (M v) u)) / 2) := by
      linarith
    exact le_of_mul_le_mul_left h2 hn
  calc ∑ v : V, ∑ u : V,
        ((P v u + P (M v) u) / 2) * Real.log (n * ((P v u + P (M v) u) / 2))
      ≤ ∑ v : V, ∑ u : V,
          (P v u * Real.log (n * P v u) + P (M v) u * Real.log (n * P (M v) u)) / 2 :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => hpt v u
    _ = ∑ v : V, ∑ u : V, P v u * Real.log (n * P v u) := by
        rw [Finset.sum_comm]
        have hcol : ∀ u : V,
            (∑ v : V, (P v u * Real.log (n * P v u) + P (M v) u * Real.log (n * P (M v) u)) / 2) =
              ∑ v : V, P v u * Real.log (n * P v u) := by
          intro u
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have hbij : ∑ v : V, P (M v) u * Real.log (n * P (M v) u) =
              ∑ v : V, P v u * Real.log (n * P v u) :=
            Fintype.sum_equiv M.toEquiv
              (fun v => P (M v) u * Real.log (n * P (M v) u))
              (fun v => P v u * Real.log (n * P v u)) fun _ => rfl
          rw [hbij]; ring
        simp_rw [hcol]
        exact Finset.sum_comm

/-! ## Section 4: Cut-player projection, bisection drop, `O(log² n)` rounds, and `1/2`-expander -/

/-- One-dimensional projection of commodity distributions onto a direction `r : V → ℝ`:
`projVec P r v = ∑_u P(v, u) * r(u)`. -/
def projVec (P : V → V → ℝ) (r : V → ℝ) (v : V) : ℝ :=
  ∑ u : V, P v u * r u

omit [DecidableEq V] in
/-- **Cauchy–Schwarz Projection Domination:** For any direction `r : V → ℝ`, the squared
endpoint discrepancy along matching `M` is at most `4 * (∑_u r(u)²) * (Φ(P) - Φ(P'))`. -/
theorem krv_proj_drop_le_potential_drop (M : Matching V) (P : V → V → ℝ) (r : V → ℝ) :
    ∑ v : V, (projVec P r v - projVec P r (M v)) ^ 2 ≤
      4 * (∑ u : V, r u ^ 2) * (krvPotential P - krvPotential (matchingAvgStep M P)) := by
  rw [krvPotential_step_eq]
  have hsub : krvPotential P -
      (krvPotential P - (1 / 4 : ℝ) * ∑ v : V, ∑ u : V, (P v u - P (M v) u) ^ 2) =
      (1 / 4 : ℝ) * ∑ v : V, ∑ u : V, (P v u - P (M v) u) ^ 2 := by ring
  rw [hsub]
  have h4 : 4 * (∑ u : V, r u ^ 2) * ((1 / 4 : ℝ) * ∑ v : V, ∑ u : V, (P v u - P (M v) u) ^ 2) =
      ∑ v : V, (∑ u : V, (P v u - P (M v) u) ^ 2) * (∑ u : V, r u ^ 2) := by
    rw [← Finset.sum_mul]; ring
  rw [h4]
  refine Finset.sum_le_sum fun v _ => ?_
  have hdiff : projVec P r v - projVec P r (M v) = ∑ u : V, (P v u - P (M v) u) * r u := by
    unfold projVec
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hdiff]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun u => P v u - P (M v) u) r

omit [DecidableEq V] in
/-- The mean minimizes the sum of squared deviations: `∑_v (x v - x̄)² ≤ ∑_v (x v - m)²`. -/
theorem sum_sq_sub_mean_le [Nonempty V] (x : V → ℝ) (m : ℝ) :
    let avgX := (∑ v : V, x v) / (Fintype.card V : ℝ)
    ∑ v : V, (x v - avgX) ^ 2 ≤ ∑ v : V, (x v - m) ^ 2 := by
  intro avgX
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hmean : ∑ v : V, (x v - avgX) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ v : V, x v) - (Fintype.card V : ℝ) * ((∑ v : V, x v) / (Fintype.card V : ℝ)) = 0
    field_simp
    ring
  have hexp : ∑ v : V, (x v - m) ^ 2 =
      (∑ v : V, (x v - avgX) ^ 2) + (Fintype.card V : ℝ) * (avgX - m) ^ 2 := by
    have hpt : ∀ v : V, (x v - m) ^ 2 =
        (x v - avgX) ^ 2 + 2 * (avgX - m) * (x v - avgX) + (avgX - m) ^ 2 := by
      intro v; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hmean]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hexp]
  have hnn : 0 ≤ (Fintype.card V : ℝ) * (avgX - m) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- **KRV Partial Cut-Matching Drop:** If `M` maps every vertex of `A` into `Aᶜ` and `(A, Aᶜ)`
separates `x = projVec P r` at threshold `m` (`x v ≤ m` on `A`, `m ≤ x v` on `Aᶜ`), then
`∑_{v ∈ A} (x v - m)² ≤ 2 * (∑_u r(u)²) * (Φ(P) - Φ(matchingAvgStep M P))`. -/
theorem krv_partial_matching_drop (M : Matching V) (P : V → V → ℝ) (r : V → ℝ)
    (A : Finset V) (m : ℝ)
    (hcross : ∀ v ∈ A, M v ∈ Aᶜ)
    (hleft : ∀ v ∈ A, projVec P r v ≤ m)
    (hright : ∀ v ∈ Aᶜ, m ≤ projVec P r v) :
    let x := projVec P r
    ∑ v ∈ A, (x v - m) ^ 2 ≤
      2 * (∑ u : V, r u ^ 2) * (krvPotential P - krvPotential (matchingAvgStep M P)) := by
  intro x
  have hpair : ∀ v ∈ A, (x v - m) ^ 2 + (x (M v) - m) ^ 2 ≤ (x v - x (M v)) ^ 2 := by
    intro v hv
    have ha : 0 ≤ m - x v := sub_nonneg.mpr (hleft v hv)
    have hb : 0 ≤ x (M v) - m := sub_nonneg.mpr (hright (M v) (hcross v hv))
    nlinarith
  have hA_le : ∑ v ∈ A, (x v - m) ^ 2 ≤ ∑ v ∈ A, (x v - x (M v)) ^ 2 := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hp := hpair v hv
    linarith [sq_nonneg (x (M v) - m)]
  have hMA_sub : A.image M.toFun ⊆ Aᶜ := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact hcross v hv
  have hdisj : Disjoint A (A.image M.toFun) :=
    Disjoint.mono_right hMA_sub disjoint_compl_right
  have himg : ∑ w ∈ A.image M.toFun, (x w - x (M w)) ^ 2 = ∑ v ∈ A, (x v - x (M v)) ^ 2 := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [M.invol v]
      ring
    · intro a _ b _ hab
      have := congrArg M.toFun hab
      simpa [M.invol] using this
  have htwo : 2 * ∑ v ∈ A, (x v - x (M v)) ^ 2 ≤ ∑ v : V, (x v - x (M v)) ^ 2 := by
    have hunion : ∑ v ∈ A ∪ A.image M.toFun, (x v - x (M v)) ^ 2 =
        2 * ∑ v ∈ A, (x v - x (M v)) ^ 2 := by
      rw [Finset.sum_union hdisj, himg]
      ring
    rw [← hunion]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hproj := krv_proj_drop_le_potential_drop M P r
  linarith

/-- **KRV Bisection Matching Potential Drop Theorem:**
If matching `M` is a perfect crossing matching across bisection `(A, Aᶜ)` (`∀ v, v ∈ A ↔ M v ∈ Aᶜ`)
separating `x = projVec P r` around a threshold `m` (`x v ≤ m` on `A`, `m ≤ x v` on `Aᶜ`), then
`∑_v (x v - x̄)² ≤ 2 * (∑_u r(u)²) * (Φ(P) - Φ(matchingAvgStep M P))`. -/
theorem krv_bisection_matching_drop [Nonempty V] (M : Matching V) (P : V → V → ℝ) (r : V → ℝ)
    (A : Finset V) (m : ℝ)
    (hbisect : ∀ v, v ∈ A ↔ M v ∈ Aᶜ)
    (hleft : ∀ v ∈ A, projVec P r v ≤ m)
    (hright : ∀ v ∈ Aᶜ, m ≤ projVec P r v) :
    let x := projVec P r
    let avgX := (∑ v : V, x v) / (Fintype.card V : ℝ)
    ∑ v : V, (x v - avgX) ^ 2 ≤
      2 * (∑ u : V, r u ^ 2) * (krvPotential P - krvPotential (matchingAvgStep M P)) := by
  intro x avgX
  have hpair : ∀ v ∈ A, (x v - m) ^ 2 + (x (M v) - m) ^ 2 ≤ (x v - x (M v)) ^ 2 := by
    intro v hv
    have ha : 0 ≤ m - x v := sub_nonneg.mpr (hleft v hv)
    have hb : 0 ≤ x (M v) - m := sub_nonneg.mpr (hright (M v) ((hbisect v).mp hv))
    nlinarith
  have hMA_eq : A.image M.toFun = Aᶜ := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hbisect v).mp hv
    · intro hw
      refine ⟨M w, ?_, M.invol w⟩
      have h1 := (hbisect (M w)).mpr
      rw [M.invol w] at h1
      exact h1 hw
  have hsum_compl : ∑ v ∈ A, (x (M v) - m) ^ 2 = ∑ w ∈ Aᶜ, (x w - m) ^ 2 := by
    rw [← hMA_eq, Finset.sum_image]
    intro a _ b _ hab
    have := congrArg M.toFun hab
    simpa [M.invol] using this
  have hsum_A : ∑ v : V, (x v - m) ^ 2 ≤ ∑ v ∈ A, (x v - x (M v)) ^ 2 := by
    have hsplit := Finset.sum_add_sum_compl A (fun v => (x v - m) ^ 2)
    rw [← hsplit, ← hsum_compl, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpair
  have hsum_all : ∑ v : V, (x v - x (M v)) ^ 2 = 2 * ∑ v ∈ A, (x v - x (M v)) ^ 2 := by
    rw [← Finset.sum_add_sum_compl A (fun v => (x v - x (M v)) ^ 2)]
    have hAc : ∑ w ∈ Aᶜ, (x w - x (M w)) ^ 2 = ∑ v ∈ A, (x v - x (M v)) ^ 2 := by
      rw [← hMA_eq, Finset.sum_image]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [M.invol v]; ring
      · intro a _ b _ hab
        have := congrArg M.toFun hab
        simpa [M.invol] using this
    rw [hAc]; ring
  have hmean := sum_sq_sub_mean_le x m
  have hproj := krv_proj_drop_le_potential_drop M P r
  linarith

/-- Rademacher sign vector `σ ↦ (±1)^V`. -/
def rademacherSign (σ : V → Bool) (u : V) : ℝ :=
  if σ u then 1 else -1

/-- Exact finite orthogonality of Rademacher signs over all `2^|V|` sign assignments. -/
theorem rademacher_orthogonality (u₁ u₂ : V) :
    ∑ σ : V → Bool, rademacherSign σ u₁ * rademacherSign σ u₂ =
      if u₁ = u₂ then (2 : ℝ) ^ Fintype.card V else 0 := by
  by_cases heq : u₁ = u₂
  · subst heq
    simp only [↓reduceIte]
    have h1 : ∀ σ : V → Bool, rademacherSign σ u₁ * rademacherSign σ u₁ = 1 := by
      intro σ; unfold rademacherSign; cases σ u₁ <;> norm_num
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [heq, ↓reduceIte]
    let flip : (V → Bool) ≃ (V → Bool) := {
      toFun := fun σ => Function.update σ u₁ (!σ u₁)
      invFun := fun σ => Function.update σ u₁ (!σ u₁)
      left_inv := fun σ => by
        funext x
        by_cases hx : x = u₁
        · subst hx; simp
        · simp [hx]
      right_inv := fun σ => by
        funext x
        by_cases hx : x = u₁
        · subst hx; simp
        · simp [hx]
    }
    have hneg : ∀ σ : V → Bool,
        rademacherSign (flip σ) u₁ * rademacherSign (flip σ) u₂ =
          -(rademacherSign σ u₁ * rademacherSign σ u₂) := by
      intro σ
      have h1 : rademacherSign (flip σ) u₁ = -rademacherSign σ u₁ := by
        dsimp only [flip, rademacherSign]
        simp only [Equiv.coe_fn_mk, Function.update_self]
        cases σ u₁ <;> norm_num
      have h2 : rademacherSign (flip σ) u₂ = rademacherSign σ u₂ := by
        dsimp only [flip, rademacherSign]
        simp [Ne.symm heq]
      rw [h1, h2]; ring
    have hsum : ∑ σ : V → Bool, rademacherSign σ u₁ * rademacherSign σ u₂ =
        -(∑ σ : V → Bool, rademacherSign σ u₁ * rademacherSign σ u₂) := by
      calc ∑ σ : V → Bool, rademacherSign σ u₁ * rademacherSign σ u₂
          = ∑ σ : V → Bool, rademacherSign (flip σ) u₁ * rademacherSign (flip σ) u₂ :=
            (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
        _ = ∑ σ : V → Bool, -(rademacherSign σ u₁ * rademacherSign σ u₂) :=
            Finset.sum_congr rfl fun σ _ => hneg σ
        _ = -(∑ σ : V → Bool, rademacherSign σ u₁ * rademacherSign σ u₂) := by
            rw [Finset.sum_neg_distrib]
    linarith

/-- **Exact Rademacher Trace Identity:** Averaging the projected variance over all `2^|V|`
Rademacher directions recovers the KRV potential `Φ(P)` exactly. -/
theorem rademacher_sum_proj_eq_potential [Nonempty V] {P : V → V → ℝ} (hP : IsDoublyStochastic P) :
    ∑ σ : V → Bool,
      ∑ v : V, (projVec P (rademacherSign σ) v -
        (∑ w : V, projVec P (rademacherSign σ) w) / (Fintype.card V : ℝ)) ^ 2 =
      (2 : ℝ) ^ Fintype.card V * krvPotential P := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hcenter : ∀ (σ : V → Bool) (v : V),
      projVec P (rademacherSign σ) v -
        (∑ w : V, projVec P (rademacherSign σ) w) / n =
      ∑ u : V, (P v u - 1 / n) * rademacherSign σ u := by
    intro σ v
    have havg : (∑ w : V, projVec P (rademacherSign σ) w) / n =
        ∑ u : V, (1 / n) * rademacherSign σ u := by
      unfold projVec
      rw [Finset.sum_comm]
      have hcol : ∀ u : V, (∑ w : V, P w u * rademacherSign σ u) = rademacherSign σ u := by
        intro u; rw [← Finset.sum_mul, hP.col_sum u, one_mul]
      simp_rw [hcol, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [havg]
    unfold projVec
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  simp_rw [hcenter]
  rw [Finset.sum_comm]
  unfold krvPotential
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hexp : ∀ σ : V → Bool,
      (∑ u : V, (P v u - 1 / n) * rademacherSign σ u) ^ 2 =
        ∑ u₁ : V, ∑ u₂ : V, (P v u₁ - 1 / n) * (P v u₂ - 1 / n) *
          (rademacherSign σ u₁ * rademacherSign σ u₂) := by
    intro σ
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ => by ring
  simp_rw [hexp]
  trans (∑ u₁ : V, ∑ σ : V → Bool, ∑ u₂ : V,
      (P v u₁ - 1 / n) * (P v u₂ - 1 / n) * (rademacherSign σ u₁ * rademacherSign σ u₂))
  · exact Finset.sum_comm
  trans (∑ u₁ : V, ∑ u₂ : V, ∑ σ : V → Bool,
      (P v u₁ - 1 / n) * (P v u₂ - 1 / n) * (rademacherSign σ u₁ * rademacherSign σ u₂))
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  have hinner : ∀ u₂ : V,
      (∑ σ : V → Bool, (P v u₁ - 1 / n) * (P v u₂ - 1 / n) *
        (rademacherSign σ u₁ * rademacherSign σ u₂)) =
      if u₁ = u₂ then (2 : ℝ) ^ Fintype.card V * (P v u₁ - 1 / n) ^ 2 else 0 := by
    intro u₂
    rw [← Finset.mul_sum, rademacher_orthogonality u₁ u₂]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single u₁]
  · simp [n]
  · intro u₂ _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ u₁) hnot

/-- **Deterministic Existence of a High-Variance Rademacher Projection:**
For every doubly stochastic matrix `P`, there exists a sign vector `σ : V → Bool` whose
projected variance is at least `Φ(P)`. -/
theorem exists_rademacher_proj_ge_potential [Nonempty V] {P : V → V → ℝ}
    (hP : IsDoublyStochastic P) :
    ∃ σ : V → Bool,
      krvPotential P ≤
        ∑ v : V, (projVec P (rademacherSign σ) v -
          (∑ w : V, projVec P (rademacherSign σ) w) / (Fintype.card V : ℝ)) ^ 2 := by
  by_contra hnone
  push Not at hnone
  have hcard_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  have hlt : ∑ σ : V → Bool,
      ∑ v : V, (projVec P (rademacherSign σ) v -
        (∑ w : V, projVec P (rademacherSign σ) w) / (Fintype.card V : ℝ)) ^ 2 <
      ∑ _σ : V → Bool, krvPotential P :=
    Finset.sum_lt_sum_of_nonempty hne fun σ _ => hnone σ
  rw [rademacher_sum_proj_eq_potential hP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at hlt
  linarith

/-- **Geometric Potential Decay Across `T` Rounds:** If every round in `Ms` contracts `Φ` by a
factor at most `(1 - α)` (`0 ≤ α ≤ 1`), then
`Φ(runCutMatching Ms) ≤ (n - 1) * (1 - α)^T ≤ (n - 1) * exp(-α * T)`. -/
theorem krvPotential_geometric_decay [Nonempty V] (Ms : List (Matching V)) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hdecay : ∀ (P : V → V → ℝ) (M : Matching V), M ∈ Ms →
      krvPotential (matchingAvgStep M P) ≤ (1 - α) * krvPotential P) :
    krvPotential (runCutMatching Ms) ≤
      ((Fintype.card V : ℝ) - 1) * (1 - α) ^ Ms.length ∧
    krvPotential (runCutMatching Ms) ≤
      ((Fintype.card V : ℝ) - 1) * Real.exp (-α * (Ms.length : ℝ)) := by
  have hmain : ∀ (L : List (Matching V)) (P : V → V → ℝ),
      (∀ Q M, M ∈ L → krvPotential (matchingAvgStep M Q) ≤ (1 - α) * krvPotential Q) →
      krvPotential (L.foldl (fun Q M => matchingAvgStep M Q) P) ≤
        krvPotential P * (1 - α) ^ L.length := by
    intro L
    induction L with
    | nil =>
        intro P _; simp
    | cons M rest ih =>
        intro P hdec
        simp only [List.foldl_cons, List.length_cons, pow_succ']
        have h1 := ih (matchingAvgStep M P) fun Q M' hm =>
          hdec Q M' (List.mem_cons_of_mem M hm)
        have h2 := hdec P M (List.mem_cons_self ..)
        have hpow : 0 ≤ (1 - α) ^ rest.length := pow_nonneg (by linarith) _
        calc krvPotential (rest.foldl (fun Q M => matchingAvgStep M Q) (matchingAvgStep M P))
            ≤ krvPotential (matchingAvgStep M P) * (1 - α) ^ rest.length := h1
          _ ≤ ((1 - α) * krvPotential P) * (1 - α) ^ rest.length :=
              mul_le_mul_of_nonneg_right h2 hpow
          _ = krvPotential P * ((1 - α) * (1 - α) ^ rest.length) := by ring
  have hbound1 : krvPotential (runCutMatching Ms) ≤
      ((Fintype.card V : ℝ) - 1) * (1 - α) ^ Ms.length := by
    have h := hmain Ms initDist hdecay
    rwa [krvPotential_init] at h
  refine ⟨hbound1, le_trans hbound1 ?_⟩
  have h1m : 1 - α ≤ Real.exp (-α) := by
    have := Real.add_one_le_exp (-α)
    linarith
  have hpow : (1 - α) ^ Ms.length ≤ Real.exp (-α * (Ms.length : ℝ)) := by
    calc (1 - α) ^ Ms.length
        ≤ (Real.exp (-α)) ^ Ms.length := pow_le_pow_left₀ (by linarith) h1m _
      _ = Real.exp ((Ms.length : ℝ) * (-α)) := (Real.exp_nat_mul (-α) Ms.length).symm
      _ = Real.exp (-α * (Ms.length : ℝ)) := by ring_nf
  have hn1 : 0 ≤ (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  have _ := hα0
  exact mul_le_mul_of_nonneg_left hpow hn1

/-- **Explicit `O(log² n)` Round Complexity Ceiling:**
When per-round contraction is `α = c / log n` (`c > 0`, `n ≥ 2`), running
`T ≥ (2 * (log n)² + log 16 * log n) / c` rounds drives `(n - 1) * exp(-α * T)` below
`1 / (16 * n)`, triggering KRV `1/2`-expander termination. -/
theorem krv_log_sq_rounds_bound {n : ℕ} {c : ℝ} {T : ℕ}
    (hn : 2 ≤ n) (hc : 0 < c)
    (hT : (2 * Real.log (n : ℝ) ^ 2 + Real.log 16 * Real.log (n : ℝ)) / c ≤ (T : ℝ)) :
    ((n : ℝ) - 1) * Real.exp (-(c / Real.log (n : ℝ)) * (T : ℝ)) ≤ 1 / (16 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hmulT : 2 * Real.log (n : ℝ) ^ 2 + Real.log 16 * Real.log (n : ℝ) ≤ c * (T : ℝ) := by
    have h := (div_le_iff₀ hc).mp hT
    linarith
  have hexp_arg : -(c / Real.log (n : ℝ)) * (T : ℝ) ≤ Real.log (1 / (16 * (n : ℝ) ^ 2)) := by
    have hdiv : 2 * Real.log (n : ℝ) + Real.log 16 ≤ (c / Real.log (n : ℝ)) * (T : ℝ) := by
      have h1 : (2 * Real.log (n : ℝ) + Real.log 16) * Real.log (n : ℝ) ≤ c * (T : ℝ) := by
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
      exact h1
    have hlog_eq : Real.log (1 / (16 * (n : ℝ) ^ 2)) = -(Real.log 16 + 2 * Real.log (n : ℝ)) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt (pow_pos hn_pos 2)),
          Real.log_pow]
      push_cast; ring
    linarith
  have hexp : Real.exp (-(c / Real.log (n : ℝ)) * (T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 2) := by
    calc Real.exp (-(c / Real.log (n : ℝ)) * (T : ℝ))
        ≤ Real.exp (Real.log (1 / (16 * (n : ℝ) ^ 2))) := Real.exp_le_exp.mpr hexp_arg
      _ = 1 / (16 * (n : ℝ) ^ 2) := Real.exp_log (by positivity)
  calc ((n : ℝ) - 1) * Real.exp (-(c / Real.log (n : ℝ)) * (T : ℝ))
      ≤ ((n : ℝ) - 1) * (1 / (16 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
    _ ≤ (n : ℝ) * (1 / (16 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / (16 * (n : ℝ)) := by field_simp

/-- Helper: appending a matching `M` at the end of `Ms` adds `(matchingGraph M).boundary S` to
the matching-union boundary. -/
theorem matchingUnionGraph_append_boundary (Ms : List (Matching V)) (M : Matching V) (S : Finset V) :
    (matchingUnionGraph (Ms ++ [M])).boundary S =
      (matchingUnionGraph Ms).boundary S + (matchingGraph M).boundary S := by
  induction Ms with
  | nil =>
      simp [matchingUnionGraph, FlowGraph.empty, FlowGraph.add, FlowGraph.boundary, FlowGraph.cut]
  | cons M' rest ih =>
      simp only [List.cons_append, matchingUnionGraph, List.map_cons, List.foldr_cons] at ih ⊢
      rw [FlowGraph.boundary_add, FlowGraph.boundary_add, ih]
      ring

/-- **Exact Mass-Transport Accounting Across Matching Unions:**
Twice the total `S`-commodity mass reaching `Sᶜ` after applying matchings `Ms` is at most the
number of matching-union edges crossing `(S, Sᶜ)`. -/
theorem matchingUnion_mass_transport (Ms : List (Matching V)) (S : Finset V) :
    2 * ∑ v ∈ Sᶜ, ∑ u ∈ S, runCutMatching Ms v u ≤ (matchingUnionGraph Ms).boundary S := by
  refine List.reverseRecOn Ms ?_ ?_
  · have hzero : ∑ v ∈ Sᶜ, ∑ u ∈ S, runCutMatching ([] : List (Matching V)) v u = 0 := by
      refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u hu => ?_
      have hne : v ≠ u := fun h => (Finset.mem_compl.mp hv) (h ▸ hu)
      unfold runCutMatching initDist
      simp [hne]
    rw [hzero, mul_zero]
    exact (matchingUnionGraph []).boundary_nonneg S
  · intro Ms M ih
    rw [matchingUnionGraph_append_boundary]
    have hP : IsDoublyStochastic (runCutMatching Ms) := isDoublyStochastic_runCutMatching Ms
    set P := runCutMatching Ms
    have hstep : runCutMatching (Ms ++ [M]) = matchingAvgStep M P := by
      unfold runCutMatching
      rw [List.foldl_append]
      rfl
    rw [hstep]
    let m : V → ℝ := fun v => ∑ u ∈ S, P v u
    have hm0 : ∀ v, 0 ≤ m v := fun v => Finset.sum_nonneg fun u _ => hP.nonneg v u
    have hm1 : ∀ v, m v ≤ 1 := fun v => by
      calc m v = ∑ u ∈ S, P v u := rfl
        _ ≤ ∑ u : V, P v u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun u _ _ => hP.nonneg v u
        _ = 1 := hP.row_sum v
    have hnext : ∀ v, ∑ u ∈ S, matchingAvgStep M P v u = (m v + m (M v)) / 2 := by
      intro v
      unfold matchingAvgStep
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp_rw [hnext]
    have hdiff : 2 * (∑ v ∈ Sᶜ, (m v + m (M v)) / 2) - 2 * (∑ v ∈ Sᶜ, m v) =
        ∑ v ∈ Sᶜ, (m (M v) - m v) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    -- Split `Sᶜ` into internal matched pairs (`M v ∈ Sᶜ`) and crossing edges (`M v ∈ S`).
    let Stay := Sᶜ.filter fun v => M v ∉ S
    let Cross := Sᶜ.filter fun v => M v ∈ S
    have hpart : ∑ v ∈ Sᶜ, (m (M v) - m v) =
        (∑ v ∈ Stay, (m (M v) - m v)) + ∑ v ∈ Cross, (m (M v) - m v) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Sᶜ (fun v => M v ∈ S) _).symm
    have hstay_zero : ∑ v ∈ Stay, (m (M v) - m v) = 0 := by
      have hmap : ∀ v ∈ Stay, M v ∈ Stay := by
        intro v hv
        have ⟨hvSc, hmvS⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hmvS, ?_⟩
        rw [M.invol v]
        exact Finset.mem_compl.mp hvSc
      have hbij : ∑ v ∈ Stay, m (M v) = ∑ v ∈ Stay, m v := by
        refine Finset.sum_bij (fun v _ => M v) hmap ?_ ?_ fun _ _ => rfl
        · intro a _ b _ hab
          have := congrArg M.toFun hab
          simpa [M.invol] using this
        · intro w hw
          exact ⟨M w, hmap w hw, M.invol w⟩
      rw [Finset.sum_sub_distrib, hbij, sub_self]
    have hcross_le : ∑ v ∈ Cross, (m (M v) - m v) ≤ (matchingGraph M).boundary S := by
      rw [matchingGraph_boundary_eq M S, ← Finset.sum_filter]
      refine Finset.sum_le_sum fun v _ => ?_
      linarith [hm0 v, hm1 (M v)]
    linarith

/-- **Cauchy–Schwarz Mass-Crossing Bound from Small KRV Potential:**
If `P` is doubly stochastic with `Φ(P) ≤ 1 / (16 n)` and `2 * |S| ≤ n`, then at least
`|S| / 4` units of `S`-commodity mass lie in `Sᶜ`. -/
theorem krv_small_potential_implies_mass_cross [Nonempty V] {P : V → V → ℝ}
    (hP : IsDoublyStochastic P)
    (hpot : krvPotential P ≤ 1 / (16 * (Fintype.card V : ℝ)))
    {S : Finset V} (hS : 2 * S.card ≤ Fintype.card V) :
    (S.card : ℝ) / 4 ≤ ∑ v ∈ Sᶜ, ∑ u ∈ S, P v u := by
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hP.nonneg _ _
  · have hSpos : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
    set n : ℝ := (Fintype.card V : ℝ)
    have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hSc_card : (Fintype.card V : ℝ) / 2 ≤ (Sᶜ.card : ℝ) := by
      have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
      have hnat : Fintype.card V ≤ 2 * Sᶜ.card := by omega
      have hcast : (Fintype.card V : ℝ) ≤ 2 * (Sᶜ.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hunif : (S.card : ℝ) / 2 ≤ ∑ v ∈ Sᶜ, ∑ u ∈ S, (1 / n) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
      have h1 : (Sᶜ.card : ℝ) * ((S.card : ℝ) * (1 / n)) = (S.card : ℝ) * ((Sᶜ.card : ℝ) / n) := by
        ring
      rw [h1]
      have hhalf : (1 / 2 : ℝ) ≤ (Sᶜ.card : ℝ) / n := by
        rw [le_div_iff₀ hn]; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    let err : ℝ := ∑ v ∈ Sᶜ, ∑ u ∈ S, (1 / n - P v u)
    have herr_sq : err ^ 2 ≤ ((S.card : ℝ) / 4) ^ 2 := by
      have hprod : err = ∑ p ∈ Sᶜ ×ˢ S, (1 / n - P p.1 p.2) * 1 := by
        dsimp only [err]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
      have hcs : err ^ 2 ≤ (∑ p ∈ Sᶜ ×ˢ S, (1 / n - P p.1 p.2) ^ 2) *
          (∑ _p ∈ Sᶜ ×ˢ S, (1 : ℝ) ^ 2) := by
        rw [hprod]
        exact Finset.sum_mul_sq_le_sq_mul_sq (Sᶜ ×ˢ S) (fun p => 1 / n - P p.1 p.2) (fun _ => 1)
      have hcard_prod : (∑ _p ∈ Sᶜ ×ˢ S, (1 : ℝ) ^ 2) = (Sᶜ.card : ℝ) * (S.card : ℝ) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]; ring
      have hsub_pot : (∑ p ∈ Sᶜ ×ˢ S, (1 / n - P p.1 p.2) ^ 2) ≤ krvPotential P := by
        rw [Finset.sum_product]
        unfold krvPotential
        have hsq : ∀ v u : V, (1 / n - P v u) ^ 2 = (P v u - 1 / n) ^ 2 := fun _ _ => by ring
        simp_rw [hsq]
        refine le_trans (Finset.sum_le_sum fun v _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _) ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hSc_le : (Sᶜ.card : ℝ) ≤ n := by
        change (Sᶜ.card : ℝ) ≤ (Fintype.card V : ℝ)
        exact_mod_cast Finset.card_le_univ Sᶜ
      have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
      calc err ^ 2
          ≤ krvPotential P * ((Sᶜ.card : ℝ) * (S.card : ℝ)) := by
            rw [hcard_prod] at hcs
            exact le_trans hcs (mul_le_mul_of_nonneg_right hsub_pot (by positivity))
        _ ≤ (1 / (16 * n)) * (n * (S.card : ℝ)) := by
            refine mul_le_mul hpot ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hSc_le (Nat.cast_nonneg _)
        _ = (S.card : ℝ) / 16 := by field_simp
        _ ≤ ((S.card : ℝ) / 4) ^ 2 := by nlinarith
    have herr_le : err ≤ (S.card : ℝ) / 4 := by
      nlinarith [sq_nonneg (err - (S.card : ℝ) / 4), Nat.cast_nonneg (α := ℝ) S.card]
    have hsplit : err = (∑ v ∈ Sᶜ, ∑ u ∈ S, (1 / n)) - ∑ v ∈ Sᶜ, ∑ u ∈ S, P v u := by
      dsimp only [err]
      simp_rw [Finset.sum_sub_distrib]
    linarith

/-- **KRV `1/2`-Expander Termination Theorem (`KRV '09` Theorem 3.1):**
Whenever the KRV cut-matching game reaches potential `Φ(P_T) ≤ 1 / (16 n)`, the union
multigraph `H_T = matchingUnionGraph Ms` of the played matchings is unconditionally a
`1/2`-edge-expander: `boundary H_T S ≥ (1/2) * min(|S|, |Sᶜ|)` for every `S : Finset V`. -/
theorem krv_small_potential_implies_half_expander [Nonempty V] (Ms : List (Matching V))
    (hpot : krvPotential (runCutMatching Ms) ≤ 1 / (16 * (Fintype.card V : ℝ))) :
    (matchingUnionGraph Ms).IsEdgeExpander (1 / 2) := by
  refine FlowGraph.isEdgeExpander_of_half _ (by norm_num) fun S hS => ?_
  have hmass := krv_small_potential_implies_mass_cross (isDoublyStochastic_runCutMatching Ms) hpot hS
  have htrans := matchingUnion_mass_transport Ms S
  linarith

/-- **KRV Cut-or-Embed Dichotomy:**
Given a host graph `G`, parameter `φ > 0`, and a sequence of `T ≥ 1` matchings `Ms` achieving
`Φ(runCutMatching Ms) ≤ 1 / (16 n)`: either at least one matching `M ∈ Ms` fails to admit a
congestion-`(1/φ)` flow embedding into `G` (certifying a sparse cut), or `G` itself is a
`(φ / (2 * T))`-edge-expander. -/
theorem krv_cut_or_expander_dichotomy [Nonempty V] (G : FlowGraph V) {φ : ℝ} (hφ : 0 < φ)
    (Ms : List (Matching V)) (hT : 0 < Ms.length)
    (hpot : krvPotential (runCutMatching Ms) ≤ 1 / (16 * (Fintype.card V : ℝ))) :
    (∃ M ∈ Ms, IsEmpty (FlowEmbedding (matchingGraph M) G (1 / φ))) ∨
      G.IsEdgeExpander (φ / (2 * (Ms.length : ℝ))) := by
  by_cases hall : ∀ M ∈ Ms, Nonempty (FlowEmbedding (matchingGraph M) G (1 / φ))
  · right
    have hhalf := krv_small_potential_implies_half_expander Ms hpot
    have hTpos : (0 : ℝ) < (Ms.length : ℝ) := Nat.cast_pos.mpr hT
    refine ⟨by positivity, fun S => ?_⟩
    have hsum : (matchingUnionGraph Ms).boundary S ≤
        (Ms.length : ℝ) * (1 / φ) * G.boundary S := by
      have hE : ∀ H ∈ Ms.map matchingGraph, Nonempty (FlowEmbedding H G (1 / φ)) := by
        intro H hH
        rcases List.mem_map.mp hH with ⟨M, hM, rfl⟩
        exact hall M hM
      have hb := FlowEmbedding.boundary_le_sum (c := 1 / φ) (by positivity) hE S
      simpa [matchingUnionGraph] using hb
    have h1 := hhalf.2 S
    have h2 : (1 / 2 : ℝ) * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
        (Ms.length : ℝ) * (1 / φ) * G.boundary S := le_trans h1 hsum
    have hden : 0 < 2 * (Ms.length : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hφ)
    have hsimp : φ * ((Ms.length : ℝ) * (1 / φ) * G.boundary S) =
        (Ms.length : ℝ) * G.boundary S := by field_simp
    linarith
  · left
    push Not at hall
    rcases hall with ⟨M, hM, hnot⟩
    exact ⟨M, hM, hnot⟩

end KRVCutMatching

/-! ## Section 5: Recursive `φ`-expander decomposition existence -/

section ExpanderDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A `φ`-expander decomposition of a finite flow graph `G`: a partition of `V` into pairwise
disjoint nonempty vertex clusters such that every cluster induces a `φ`-expander. -/
structure ExpanderDecomp (G : FlowGraph V) (φ : ℝ) where
  -- The partition clusters.
  clusters : Finset (Finset V)
  -- Every cluster is nonempty.
  nonempty_mem : ∀ C ∈ clusters, C.Nonempty
  -- Distinct clusters are pairwise disjoint.
  pairwise_disjoint : (clusters : Set (Finset V)).PairwiseDisjoint id
  -- The clusters cover all of `V`.
  cover : clusters.biUnion id = Finset.univ
  -- Every cluster induces a `φ`-expander.
  each_expander : ∀ C ∈ clusters, G.IsInducedPhiExpander C φ

/-- Total inter-cluster edge weight of an expander decomposition:
`interCut = (1/2) * ∑_{C ∈ clusters} boundary_G(C)`. -/
noncomputable def ExpanderDecomp.interCut {G : FlowGraph V} {φ : ℝ}
    (D : ExpanderDecomp G φ) : ℝ :=
  (1 / 2 : ℝ) * ∑ C ∈ D.clusters, G.boundary C

-- Elementary entropy-split inequality: for `1 ≤ a ≤ b`,
-- `a * log 2 + a * log a + b * log b ≤ (a + b) * log (a + b)`.
private theorem ent_split_log2 {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log 2 + a * Real.log a + b * Real.log b ≤ (a + b) * Real.log (a + b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab0 : 0 < a + b := by linarith
  have hlog_a : Real.log 2 ≤ Real.log ((a + b) / a) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ ha0]
    linarith
  have hlog_b : 0 ≤ Real.log ((a + b) / b) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hb0]
    linarith
  rw [Real.log_div (ne_of_gt hab0) (ne_of_gt ha0)] at hlog_a
  rw [Real.log_div (ne_of_gt hab0) (ne_of_gt hb0)] at hlog_b
  nlinarith

-- Monotonicity of `x ↦ x * log (max 1 x)` on `[0, ∞)`.
private theorem mul_log_max_one_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * Real.log (max 1 x) ≤ y * Real.log (max 1 y) := by
  by_cases hx1 : x ≤ 1
  · rw [max_eq_left hx1, Real.log_one, mul_zero]
    exact mul_nonneg (le_trans hx hxy) (Real.log_nonneg (le_max_left 1 y))
  · push Not at hx1
    have hy1 : 1 ≤ y := le_trans (le_of_lt hx1) hxy
    rw [max_eq_right (le_of_lt hx1), max_eq_right hy1]
    exact mul_le_mul hxy (Real.log_le_log (by linarith) hxy)
      (Real.log_nonneg (le_of_lt hx1)) (by linarith)

-- Auxiliary partition of a subset `A : Finset V` into `φ`-expander clusters with bounded
-- internal inter-cluster cut weight.
private theorem exists_subset_expander_decomp (G : FlowGraph V) {φ : ℝ} (hφ : 0 < φ)
    (hunit : ∀ u v, G.w u v = 0 ∨ 1 ≤ G.w u v) :
    ∀ (k : ℕ) (A : Finset V), A.card ≤ k →
      ∃ clusters : Finset (Finset V),
        (∀ C ∈ clusters, C.Nonempty) ∧
        (clusters : Set (Finset V)).PairwiseDisjoint id ∧
        clusters.biUnion id = A ∧
        (∀ C ∈ clusters, G.IsInducedPhiExpander C φ) ∧
        (1 / 2 : ℝ) * ∑ C ∈ clusters, G.cut C (A \ C) ≤
          (φ / Real.log 2) * (G.induced A).totalVol * Real.log (max 1 (G.induced A).totalVol) := by
  intro k
  induction k with
  | zero =>
      intro A hA
      have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
      subst hAe
      refine ⟨∅, by simp, by simp, by simp, by simp, ?_⟩
      simp [FlowGraph.totalVol, FlowGraph.vol, FlowGraph.deg, FlowGraph.induced]
  | succ k ih =>
      intro A hA
      by_cases hAe : A = ∅
      · subst hAe
        refine ⟨∅, by simp, by simp, by simp, by simp, ?_⟩
        simp [FlowGraph.totalVol, FlowGraph.vol, FlowGraph.deg, FlowGraph.induced]
      · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
        by_cases hexp : G.IsInducedPhiExpander A φ
        · refine ⟨{A}, ?_, ?_, ?_, ?_, ?_⟩
          · intro C hC; rw [Finset.mem_singleton.mp hC]; exact hAne
          · simp
          · simp
          · intro C hC; rw [Finset.mem_singleton.mp hC]; exact hexp
          · have h0 : (1 / 2 : ℝ) * ∑ C ∈ ({A} : Finset (Finset V)), G.cut C (A \ C) = 0 := by
              simp [FlowGraph.cut]
            rw [h0]
            have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hφ) (le_of_lt hlog2))
              (G.induced A).totalVol_nonneg) (Real.log_nonneg (le_max_left 1 _))
        · -- Extract a `φ`-sparse cut `S ⊆ A` with `vol_{G[A]}(S) ≤ vol_{G[A]}(A \ S)`.
          unfold FlowGraph.IsInducedPhiExpander at hexp
          push Not at hexp
          obtain ⟨S₀, hS₀A, hsparse₀⟩ := hexp (le_of_lt hφ)
          let S : Finset V :=
            if (G.induced A).vol S₀ ≤ (G.induced A).vol (A \ S₀) then S₀ else A \ S₀
          have hSA : S ⊆ A := by
            dsimp only [S]; split_ifs
            · exact hS₀A
            · exact Finset.sdiff_subset
          have hvol_le : (G.induced A).vol S ≤ (G.induced A).vol (A \ S) := by
            dsimp only [S]; split_ifs with hle
            · exact hle
            · rw [Finset.sdiff_sdiff_eq_self hS₀A]; exact le_of_lt (not_le.mp hle)
          have hcut_lt : G.cut S (A \ S) < φ * (G.induced A).vol S := by
            dsimp only [S]; split_ifs with hle
            · rw [min_eq_left hle] at hsparse₀; exact hsparse₀
            · rw [Finset.sdiff_sdiff_eq_self hS₀A, G.cut_symm (A \ S₀) S₀]
              rw [min_eq_right (le_of_lt (not_le.mp hle))] at hsparse₀
              exact hsparse₀
          have hvolS_pos : 0 < (G.induced A).vol S := by
            have hcut0 := G.cut_nonneg S (A \ S)
            nlinarith
          have hvolS_ge1 : 1 ≤ (G.induced A).vol S := by
            by_contra hlt1
            push Not at hlt1
            have hall0 : ∀ u ∈ S, ∀ v : V, (G.induced A).w u v = 0 := by
              intro u hu v
              by_cases hmem : u ∈ A ∧ v ∈ A
              · rcases hunit u v with hw0 | hw1
                · simp [FlowGraph.induced, hmem, hw0]
                · exfalso
                  have hle_deg : (G.induced A).w u v ≤ (G.induced A).deg u :=
                    Finset.single_le_sum (fun w _ => (G.induced A).w_nonneg u w) (Finset.mem_univ v)
                  have hle_vol : (G.induced A).deg u ≤ (G.induced A).vol S :=
                    Finset.single_le_sum (fun x _ => (G.induced A).deg_nonneg x) hu
                  have hw_eq : (G.induced A).w u v = G.w u v := by simp [FlowGraph.induced, hmem]
                  linarith
              · simp [FlowGraph.induced, hmem]
            have hz : (G.induced A).vol S = 0 :=
              Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => hall0 u hu v
            linarith
          have hSne : S.Nonempty := by
            by_contra hSe
            rw [Finset.not_nonempty_iff_eq_empty.mp hSe, FlowGraph.vol_empty] at hvolS_pos
            linarith
          have hRne : (A \ S).Nonempty := by
            by_contra hRe
            rw [Finset.not_nonempty_iff_eq_empty.mp hRe, FlowGraph.vol_empty] at hvol_le
            linarith
          have hScard_lt : S.card < A.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSA, fun hEq => by
              rw [hEq, sdiff_self] at hRne; exact Finset.not_nonempty_empty hRne⟩)
          have hRcard_lt : (A \ S).card < A.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => by
              rcases hSne with ⟨x, hx⟩
              have hxR : x ∈ A \ S := hEq.symm ▸ hSA hx
              exact (Finset.mem_sdiff.mp hxR).2 hx⟩)
          obtain ⟨cl₁, hne₁, hdisj₁, hcov₁, hexp₁, hcut₁⟩ := ih S (by omega)
          obtain ⟨cl₂, hne₂, hdisj₂, hcov₂, hexp₂, hcut₂⟩ := ih (A \ S) (by omega)
          have hcl_disj : Disjoint cl₁ cl₂ := by
            refine Finset.disjoint_left.mpr fun C hC1 hC2 => ?_
            rcases hne₁ C hC1 with ⟨x, hx⟩
            have hxS : x ∈ S := by
              rw [← hcov₁]; exact Finset.mem_biUnion.mpr ⟨C, hC1, hx⟩
            have hxR : x ∈ A \ S := by
              rw [← hcov₂]; exact Finset.mem_biUnion.mpr ⟨C, hC2, hx⟩
            exact (Finset.mem_sdiff.mp hxR).2 hxS
          refine ⟨cl₁ ∪ cl₂, ?_, ?_, ?_, ?_, ?_⟩
          · intro C hC
            rcases Finset.mem_union.mp hC with h1 | h2
            · exact hne₁ C h1
            · exact hne₂ C h2
          · intro C₁ hC₁ C₂ hC₂ hne
            have hmem : ∀ C ∈ cl₁ ∪ cl₂, (C ∈ cl₁ ∧ C ⊆ S) ∨ (C ∈ cl₂ ∧ C ⊆ A \ S) := by
              intro C hC
              rcases Finset.mem_union.mp hC with h1 | h2
              · left; refine ⟨h1, fun x hx => ?_⟩
                rw [← hcov₁]; exact Finset.mem_biUnion.mpr ⟨C, h1, hx⟩
              · right; refine ⟨h2, fun x hx => ?_⟩
                rw [← hcov₂]; exact Finset.mem_biUnion.mpr ⟨C, h2, hx⟩
            rcases hmem C₁ hC₁ with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;>
              rcases hmem C₂ hC₂ with ⟨h2, hs2⟩ | ⟨h2, hs2⟩
            · exact hdisj₁ h1 h2 hne
            · exact Disjoint.mono hs1 hs2 Finset.disjoint_sdiff
            · exact Disjoint.mono hs1 hs2 Finset.sdiff_disjoint
            · exact hdisj₂ h1 h2 hne
          · rw [Finset.union_biUnion, hcov₁, hcov₂, Finset.union_sdiff_of_subset hSA]
          · intro C hC
            rcases Finset.mem_union.mp hC with h1 | h2
            · exact hexp₁ C h1
            · exact hexp₂ C h2
          · -- Compute the exact inter-cluster cut decomposition on `cl₁ ∪ cl₂`.
            have hpart₁ : ∑ C ∈ cl₁, G.cut C (A \ C) =
                (∑ C ∈ cl₁, G.cut C (S \ C)) + G.cut S (A \ S) := by
              have hpt : ∀ C ∈ cl₁, G.cut C (A \ C) = G.cut C (S \ C) + G.cut C (A \ S) := by
                intro C hC
                have hCS : C ⊆ S := fun x hx => by
                  rw [← hcov₁]; exact Finset.mem_biUnion.mpr ⟨C, hC, hx⟩
                have hsplit : A \ C = (S \ C) ∪ (A \ S) := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                  constructor
                  · intro ⟨hxA, hxC⟩
                    by_cases hxS : x ∈ S
                    · exact Or.inl ⟨hxS, hxC⟩
                    · exact Or.inr ⟨hxA, hxS⟩
                  · rintro (⟨hxS, hxC⟩ | ⟨hxA, hxS⟩)
                    · exact ⟨hSA hxS, hxC⟩
                    · exact ⟨hxA, fun h => hxS (hCS h)⟩
                have hd : Disjoint (S \ C) (A \ S) :=
                  Finset.disjoint_left.mpr fun x h1 h2 =>
                    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
                rw [hsplit, G.cut_union_right hd]
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
              congr 1
              have hbi : G.cut (cl₁.biUnion id) (A \ S) = ∑ C ∈ cl₁, G.cut C (A \ S) := by
                unfold FlowGraph.cut
                exact Finset.sum_biUnion hdisj₁
              rw [← hbi, hcov₁]
            have hpart₂ : ∑ C ∈ cl₂, G.cut C (A \ C) =
                (∑ C ∈ cl₂, G.cut C ((A \ S) \ C)) + G.cut (A \ S) S := by
              have hpt : ∀ C ∈ cl₂, G.cut C (A \ C) = G.cut C ((A \ S) \ C) + G.cut C S := by
                intro C hC
                have hCR : C ⊆ A \ S := fun x hx => by
                  rw [← hcov₂]; exact Finset.mem_biUnion.mpr ⟨C, hC, hx⟩
                have hsplit : A \ C = ((A \ S) \ C) ∪ S := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                  constructor
                  · intro ⟨hxA, hxC⟩
                    by_cases hxS : x ∈ S
                    · exact Or.inr hxS
                    · exact Or.inl ⟨⟨hxA, hxS⟩, hxC⟩
                  · rintro (⟨⟨hxA, _⟩, hxC⟩ | hxS)
                    · exact ⟨hxA, hxC⟩
                    · exact ⟨hSA hxS, fun h => (Finset.mem_sdiff.mp (hCR h)).2 hxS⟩
                have hd : Disjoint ((A \ S) \ C) S :=
                  Finset.disjoint_left.mpr fun x h1 h2 =>
                    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2 h2
                rw [hsplit, G.cut_union_right hd]
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
              congr 1
              have hbi : G.cut (cl₂.biUnion id) S = ∑ C ∈ cl₂, G.cut C S := by
                unfold FlowGraph.cut
                exact Finset.sum_biUnion hdisj₂
              rw [← hbi, hcov₂]
            have hsum_union : (1 / 2 : ℝ) * ∑ C ∈ cl₁ ∪ cl₂, G.cut C (A \ C) =
                (1 / 2 : ℝ) * (∑ C ∈ cl₁, G.cut C (S \ C)) +
                (1 / 2 : ℝ) * (∑ C ∈ cl₂, G.cut C ((A \ S) \ C)) +
                G.cut S (A \ S) := by
              rw [Finset.sum_union hcl_disj, hpart₁, hpart₂, G.cut_symm (A \ S) S]
              ring
            rw [hsum_union]
            set a : ℝ := (G.induced A).vol S
            set b : ℝ := (G.induced A).vol (A \ S)
            have hab_sum : a + b = (G.induced A).totalVol := by
              rw [G.induced_totalVol_eq A]
              have hsplitA : S ∪ (A \ S) = A := Finset.union_sdiff_of_subset hSA
              rw [← (G.induced A).vol_union_disjoint Finset.disjoint_sdiff, hsplitA]
            have hvolS_sub : (G.induced S).totalVol ≤ a := by
              rw [G.induced_totalVol_eq S]
              refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v _ => ?_
              unfold FlowGraph.induced
              by_cases h1 : u ∈ S ∧ v ∈ S
              · have h2 : u ∈ A ∧ v ∈ A := ⟨hSA h1.1, hSA h1.2⟩
                simp [h1, h2]
              · simp only [h1, ↓reduceIte]
                split_ifs
                · exact G.w_nonneg u v
                · exact le_rfl
            have hvolR_sub : (G.induced (A \ S)).totalVol ≤ b := by
              rw [G.induced_totalVol_eq (A \ S)]
              refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v _ => ?_
              unfold FlowGraph.induced
              by_cases h1 : u ∈ A \ S ∧ v ∈ A \ S
              · have h2 : u ∈ A ∧ v ∈ A :=
                  ⟨(Finset.mem_sdiff.mp h1.1).1, (Finset.mem_sdiff.mp h1.2).1⟩
                simp [h1, h2]
              · simp only [h1, ↓reduceIte]
                split_ifs
                · exact G.w_nonneg u v
                · exact le_rfl
            have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hcoeff : 0 ≤ φ / Real.log 2 := div_nonneg (le_of_lt hφ) (le_of_lt hlog2)
            have hmono1 : (G.induced S).totalVol * Real.log (max 1 (G.induced S).totalVol) ≤
                a * Real.log a := by
              have hm := mul_log_max_one_mono (G.induced S).totalVol_nonneg hvolS_sub
              rwa [max_eq_right hvolS_ge1] at hm
            have hb_ge1 : 1 ≤ b := le_trans hvolS_ge1 hvol_le
            have hmono2 : (G.induced (A \ S)).totalVol * Real.log (max 1 (G.induced (A \ S)).totalVol) ≤
                b * Real.log b := by
              have hm := mul_log_max_one_mono (G.induced (A \ S)).totalVol_nonneg hvolR_sub
              rwa [max_eq_right hb_ge1] at hm
            have hent := ent_split_log2 hvolS_ge1 hvol_le
            have hab_ge1 : 1 ≤ a + b := by linarith
            rw [← hab_sum, max_eq_right hab_ge1]
            have h1 : (1 / 2 : ℝ) * ∑ C ∈ cl₁, G.cut C (S \ C) ≤ (φ / Real.log 2) * (a * Real.log a) := by
              calc (1 / 2 : ℝ) * ∑ C ∈ cl₁, G.cut C (S \ C)
                  ≤ (φ / Real.log 2) * ((G.induced S).totalVol *
                      Real.log (max 1 (G.induced S).totalVol)) := by linarith
                _ ≤ (φ / Real.log 2) * (a * Real.log a) := mul_le_mul_of_nonneg_left hmono1 hcoeff
            have h2 : (1 / 2 : ℝ) * ∑ C ∈ cl₂, G.cut C ((A \ S) \ C) ≤
                (φ / Real.log 2) * (b * Real.log b) := by
              calc (1 / 2 : ℝ) * ∑ C ∈ cl₂, G.cut C ((A \ S) \ C)
                  ≤ (φ / Real.log 2) * ((G.induced (A \ S)).totalVol *
                      Real.log (max 1 (G.induced (A \ S)).totalVol)) := by linarith
                _ ≤ (φ / Real.log 2) * (b * Real.log b) := mul_le_mul_of_nonneg_left hmono2 hcoeff
            have h3 : φ * a = (φ / Real.log 2) * (a * Real.log 2) := by field_simp
            calc (1 / 2 : ℝ) * ∑ C ∈ cl₁, G.cut C (S \ C) +
                  (1 / 2 : ℝ) * ∑ C ∈ cl₂, G.cut C ((A \ S) \ C) + G.cut S (A \ S)
                ≤ (φ / Real.log 2) * (a * Real.log a) +
                  (φ / Real.log 2) * (b * Real.log b) + φ * a := by linarith
              _ = (φ / Real.log 2) * (a * Real.log 2 + a * Real.log a + b * Real.log b) := by
                  rw [h3]; ring
              _ ≤ (φ / Real.log 2) * ((a + b) * Real.log (a + b)) :=
                  mul_le_mul_of_nonneg_left hent hcoeff
              _ = (φ / Real.log 2) * (a + b) * Real.log (a + b) := by ring

/-- **Unconditional `φ`-Expander Decomposition Theorem:**
Every finite flow graph `G` with unit-or-larger positive edge weights (`w u v = 0 ∨ 1 ≤ w u v`)
admits a `φ`-expander decomposition `D : ExpanderDecomp G φ` whose inter-cluster edge weight
is at most `(φ / log 2) * vol(G) * log(max 1 vol(G)) = O(φ m log m)`. -/
theorem exists_expander_decomposition (G : FlowGraph V) {φ : ℝ} (hφ : 0 < φ)
    (hunit : ∀ u v, G.w u v = 0 ∨ 1 ≤ G.w u v) :
    ∃ D : ExpanderDecomp G φ,
      D.interCut ≤ (φ / Real.log 2) * G.totalVol * Real.log (max 1 G.totalVol) := by
  obtain ⟨cl, hne, hdisj, hcov, hexp, hcut⟩ :=
    exists_subset_expander_decomp G hφ hunit (Fintype.card V) Finset.univ (by simp)
  have hind_eq : G.induced Finset.univ = G := by
    cases G; simp [FlowGraph.induced]
  refine ⟨⟨cl, hne, hdisj, hcov, hexp⟩, ?_⟩
  unfold ExpanderDecomp.interCut
  have hcut_eq : ∀ C ∈ cl, G.cut C (Finset.univ \ C) = G.boundary C := fun _ _ => rfl
  rw [Finset.sum_congr rfl hcut_eq, hind_eq] at hcut
  exact hcut

end ExpanderDecomposition

/-! ## Section 6: Concrete choice-free `decide` witnesses -/

section ConcreteWitnesses

/-- First matching `M_0 = (0 1)(2 3)` on `Fin 4`. -/
def fin4Matching0 : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

/-- Second matching `M_1 = (0 2)(1 3)` on `Fin 4`. -/
def fin4Matching1 : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

/-- Round-0 integer-scaled (`× 4`) KRV commodity matrix on `Fin 4`. -/
def fin4ScaledDist0 (v u : Fin 4) : Int :=
  if v = u then 4 else 0

/-- Round-1 integer-scaled (`× 4`) KRV commodity matrix after `M_0 = (0 1)(2 3)`. -/
def fin4ScaledDist1 (v u : Fin 4) : Int :=
  (fin4ScaledDist0 v u + fin4ScaledDist0 (fin4Matching0 v) u) / 2

/-- Round-2 integer-scaled (`× 4`) KRV commodity matrix after `M_0`, `M_1`. -/
def fin4ScaledDist2 (v u : Fin 4) : Int :=
  (fin4ScaledDist1 v u + fin4ScaledDist1 (fin4Matching1 v) u) / 2

/-- Integer-scaled (`× 4`) KRV commodity matrix after `0`, `1`, or `2` rounds on `Fin 4`. -/
def fin4ScaledDist : Nat → Fin 4 → Fin 4 → Int
  | 0 => fin4ScaledDist0
  | 1 => fin4ScaledDist1
  | _ => fin4ScaledDist2

/-- Integer-scaled (`× 16`) KRV potential `16 * Φ(P_t) = ∑_{v,u} (4 * P_t(v,u) - 1)²` on `Fin 4`. -/
def fin4ScaledPotential (t : Nat) : Int :=
  ∑ v : Fin 4, ∑ u : Fin 4, (fin4ScaledDist t v u - 1) ^ 2

/-- Adjacency predicate of the `C_4` matching-union graph `M_0 ∪ M_1` on `Fin 4`. -/
def fin4C4Adj (u v : Fin 4) : Bool :=
  (u ≠ v) && ((fin4Matching0 u == v) || (fin4Matching1 u == v))

/-- Unweighted cut count of `C_4 = M_0 ∪ M_1` on `Fin 4`. -/
def fin4C4Boundary (S : Finset (Fin 4)) : Nat :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, if fin4C4Adj u v then 1 else 0

/-- Adjacency predicate of a `6`-vertex two-triangle barbell (`K_3` on `{0,1,2}`, `K_3` on
`{3,4,5}`, single bridge `{2, 3}`). -/
def fin6BarbellAdj (u v : Fin 6) : Bool :=
  if u = v then false
  else if u.val < 3 ∧ v.val < 3 then true
  else if 3 ≤ u.val ∧ 3 ≤ v.val then true
  else (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2)

/-- Cut count in the `6`-vertex two-triangle barbell. -/
def fin6BarbellCut (S T : Finset (Fin 6)) : Nat :=
  ∑ u ∈ S, ∑ v ∈ T, if fin6BarbellAdj u v then 1 else 0

/-- Volume in the `6`-vertex two-triangle barbell. -/
def fin6BarbellVol (S : Finset (Fin 6)) : Nat :=
  ∑ u ∈ S, ∑ v : Fin 6, if fin6BarbellAdj u v then 1 else 0

/-- **Kernel `decide` Witness for Two-Round KRV Cut-Matching and `C_4` `1/2`-Expansion:**
1. On `Fin 4`, `M_0` and `M_1` are involutions without fixed points;
2. The scaled KRV potential drops strictly from `16 * Φ(P_0) = 48` (`Φ = 3`) to
   `16 * Φ(P_1) = 16` (`Φ = 1`) to `16 * Φ(P_2) = 0` (`Φ = 0`, exact uniform convergence);
3. Exhaustively over all `16` subsets `S : Finset (Fin 4)`, the union graph `C_4 = M_0 ∪ M_1`
   satisfies `2 * boundary(S) ≥ min(|S|, |Sᶜ|)` (and in fact `boundary(S) ≥ min(|S|, |Sᶜ|)`). -/
theorem krv09_fin4_decide_witnesses :
    (∀ v : Fin 4, fin4Matching0 (fin4Matching0 v) = v ∧ fin4Matching0 v ≠ v) ∧
    (∀ v : Fin 4, fin4Matching1 (fin4Matching1 v) = v ∧ fin4Matching1 v ≠ v) ∧
    fin4ScaledPotential 0 = 48 ∧
    fin4ScaledPotential 1 = 16 ∧
    fin4ScaledPotential 2 = 0 ∧
    (∀ S : Finset (Fin 4), min S.card Sᶜ.card ≤ 2 * fin4C4Boundary S) ∧
    (∀ S : Finset (Fin 4), min S.card Sᶜ.card ≤ fin4C4Boundary S) := by
  decide

/-- **Kernel `decide` Witness for Sparse Cut vs. Expander Decomposition on the `6`-Vertex Barbell:**
The bisection `A = {0, 1, 2}` vs `B = {3, 4, 5}` has cut `1` and volume `7` (`4 * 1 < 7`,
witnessing conductance `< 1/4`), whereas every nonempty proper subset of either triangle cluster
has internal cut `≥ 1/2` of its internal volume (and total inter-cluster cut is `1`). -/
theorem krv09_fin6_barbell_decomp_decide_witness :
    let A : Finset (Fin 6) := {0, 1, 2}
    let B : Finset (Fin 6) := {3, 4, 5}
    fin6BarbellCut A B = 1 ∧
    fin6BarbellVol A = 7 ∧
    fin6BarbellVol B = 7 ∧
    4 * fin6BarbellCut A B < fin6BarbellVol A ∧
    (∀ S : Finset (Fin 6), S ⊆ A →
      min (fin6BarbellCut S A) (fin6BarbellCut (A \ S) A) ≤ 2 * fin6BarbellCut S (A \ S)) ∧
    (∀ S : Finset (Fin 6), S ⊆ B →
      min (fin6BarbellCut S B) (fin6BarbellCut (B \ S) B) ≤ 2 * fin6BarbellCut S (B \ S)) := by
  decide

end ConcreteWitnesses

end PNP.KRV09CutMatchingExpanderDecompCore

