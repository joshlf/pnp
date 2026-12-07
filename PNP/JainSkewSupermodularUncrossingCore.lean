/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ST17LaminarBlossomIsolationCore
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.GJ78ThreePartitionReductionCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Skew-Supermodular Cut Uncrossing & Jain's `1/2` Extreme-Point Theorem (`Jain '01`, `LRS '11`)

This module formalizes skew-supermodular cut-covering polyhedra, laminar tight-cut uncrossing at
basic feasible solutions (`|supp(x*)| = |ℒ|`), and Kamal Jain's (`2001`) fractional token-counting
proof that every non-zero extreme point of a skew-supermodular cut-covering LP has an edge variable
`x*_e ≥ 1 / 2`, paired with `C_5` tightness (`(1 / 2)^5`, `LP = 5 / 2`, `OPT = 4`, ratio
`8 / 5 = 2 - 2 / 5`) and the `K_5` balanced-`2`-cut necessity counterexample (`x*_e = 1 / 3 < 1 / 2`
across all `10` edges):

1. **Undirected Cut-Incidence Geometry & Submodular Uncrossing (`Section 1`):**
   - Defines loop-free indexed edge sets `UndirEdgeSet n m`, cut indicators `edgeCrossesSet`,
     disjoint-pair cross indicators `edgeCrossesDisj`, internal edge indicators `edgeInternalSet`,
     rational cut row vectors `cutRowVec`, and weighted cut sums `cutSum`.
   - Proves complement symmetry (`cutRowVec_compl`, `cutSum_compl`) and exact indicator / weighted
     submodular uncrossing identities for `(A ∩ B, A ∪ B)` and `(A \ B, B \ A)`.

2. **Skew-Supermodular Cut Requirements & Tight-Cut Uncrossing (`Section 2`):**
   - Defines `IsSkewSupermodular` (`f(A) + f(B) ≤ max(f(A ∩ B) + f(A ∪ B), f(A \ B) + f(B \ A))`
     with `f(∅) = f(univ) = 0`) and proves that every symmetric pairwise connectivity requirement
     `sndpPairReq r` (`max_{u ∈ S, v ∉ S} r(u, v)`) is skew-supermodular
     (`sndpPairReq_isSkewSupermodular`).
   - Proves `skew_tight_cut_uncrossing_dichotomy`: any two tight cuts `(A, B)` uncross into either
     tight `(A ∩ B, A ∪ B)` or tight `(A \ B, B \ A)` with exact linear identity
     `χ_A + χ_B = χ_{U'} + χ_{V'}` on `{e | 0 < x e}`.

3. **3-Way Crossing Potential & Tight Laminar Basis `|supp(x*)| = |ℒ|` (`Section 3`):**
   - Proves `crossCount3_lt_of_uncross`: whenever `S` crosses `L ∈ ℒ` in a laminar family `ℒ`, all
     four uncrossing outputs `S ∩ L`, `S ∪ L`, `S \ L`, and `L \ S` have strictly smaller crossing
     count against `ℒ`.
   - Proves `exists_laminar_tight_basis`: at every strictly fractional basic solution `x*`
     (`0 < x*_e < 1` on `Fin m`), there exists a laminar family `ℒ` of tight positive cuts whose
     characteristic rows form a `ℚ`-linearly independent basis of `Fin m → ℚ` with `|ℒ| = m`.

4. **Laminar Forest Telescoping & Jain's `∃ e, x*_e ≥ 1 / 2` Theorem (`Section 4`):**
   - Establishes unique parent decomposition and `laminar_telescoping_sum`
     (`∑_{S ∈ ℒ} (F(S) - ∑_{C ∈ children(S)} F(C)) = ∑_{R ∈ roots(ℒ)} F(R)`) on finite laminar
     forests, together with general laminar cardinality bounds (`≤ 2n - 1` on subsets of size `n`,
     `≤ 2n - 2` proper unnormalized, `≤ 2n - 3` root-normalized).
   - Evaluates the subtree potential `F(S) = x(δ(S)) + |E(S)| ∈ ℤ` to prove unconditionally that
     every strictly fractional skew-supermodular BFS (`m ≥ 1`) satisfies `∃ e, 1 / 2 ≤ x* e`
     (`jain01_fractional_bfs_exists_ge_half`), extending to general box-constrained `[0, 1]^m`
     basic solutions (`jain01_box_bfs_dichotomy`).

5. **Sharpness on `C_5` & Non-Skew-Supermodular Counterexample on `K_5` (`Section 5`):**
   - `C_5`: unique BFS `x* = (1 / 2)^5` (`det = ±2`, non-TU via Gomory's criterion in
     `PNP.TotalUnimodularityCharacterizationsCore`), `LP = 5 / 2`, `OPT = 4`, integrality ratio
     `8 / 5 = 2 - 2 / 5`.
   - `K_5`: `10` balanced `2`-cuts with `f(S) = 2` (`|S| ∈ {2, 3}`), `f({0,1}) + f({1,2}) = 4 > 2`,
     invertible `10 × 10` cut matrix uniquely pinning `x*_e = 1 / 3 < 1 / 2` on all `10` edges.

6. **Shared Box-Polytope Extreme Points & Sipser `3-SAT → DirHamPath` Core (`Sections 6–7`):**
   - Proves `exists_box_polytope_extreme_point`, `laminar_li_cuts_card_le_two_n_sub_three`, and
     the separator-buffered `L = 3k + 3` reduction `satisfiable3SAT_iff_sipserDirHamPath` shared
     across `MinimumKEdgeConnectedSubgraph` and `DegreeConstrainedSpanningTree` reductions.

## Literature & Prior-Art Attribution

- Kamal Jain (2001), *A Factor 2 Approximation Algorithm for the Generalized Steiner Network
  Problem*, *Combinatorica* 21(1):39–60 (`doi:10.1007/s004930170004`).
- Lap Chi Lau, R. Ravi, and Mohit Singh (2011), *Iterative Methods in Combinatorial Optimization*,
  Cambridge University Press (`doi:10.1017/cbo9780511977152`).
- Related external Lean 4 formalizations credited and distinguished:
  https://github.com/google-deepmind/formal-papers (commit `91adefe6461210c45db016e24d90cbff62062886`:
  `PaperLib/Combinatorics/Network/LaminarRounding.lean` Nash–Williams two-laminar circulation
  rounding, `PaperLib/Combinatorics/Hypergraph/CutUncrossing.lean` hypergraph `k`-partition
  uncrossing, and `PaperLib/Optimization/Combinatorial/RobustNetworkApprox.lean` FRT tree-embedding
  robust network design) and https://github.com/TauCetiProject/TauCeti (commit
  `268e28a4cce8667d4dcb4929416c9293537510ea`: `TauCeti/Data/Finset/Laminar.lean` finset crossing
  predicates).
-/

set_option autoImplicit false

namespace PNP.JainSkewSupermodularUncrossingCore

open scoped BigOperators Matrix
open PNP.ST17LaminarBlossomIsolationCore (IsLaminar laminarRoots mem_laminarRoots)
open PNP.TotalUnimodularityCharacterizationsCore (no_det_two_of_isTotallyUnimodular)

/-! ## Section 1: Undirected Cut-Incidence Geometry & Exact Submodular Uncrossing -/

/-- Loop-free undirected edge set with `m` indexed edges over `n` vertices `Fin n`. -/
structure UndirEdgeSet (n m : Nat) where
  -- Endpoints `(u, w)` of each indexed edge `e : Fin m`.
  endpoints : Fin m → Fin n × Fin n
  -- Every edge connects two distinct vertices (`u ≠ w`).
  no_loops : ∀ e : Fin m, (endpoints e).1 ≠ (endpoints e).2

/-- Boolean indicator testing whether edge `e` crosses cut `δ(S)` (one endpoint in `S`, one outside). -/
def edgeCrossesSet {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) (e : Fin m) : Bool :=
  let p := G.endpoints e
  decide ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))

/-- Boolean indicator testing whether edge `e` joins `A` and `B` (`(u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A)`). -/
def edgeCrossesDisj {n m : Nat} (G : UndirEdgeSet n m) (A B : Finset (Fin n)) (e : Fin m) : Bool :=
  let p := G.endpoints e
  decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A))

/-- Boolean indicator testing whether edge `e` has both endpoints inside `S` (`e ∈ E(S)`). -/
def edgeInternalSet {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) (e : Fin m) : Bool :=
  let p := G.endpoints e
  decide (p.1 ∈ S ∧ p.2 ∈ S)

/-- Boolean indicator testing whether edge `e` is incident to vertex `v` (`e ∈ δ(v)`). -/
def edgeIncidentVert {n m : Nat} (G : UndirEdgeSet n m) (v : Fin n) (e : Fin m) : Bool :=
  let p := G.endpoints e
  decide (p.1 = v ∨ p.2 = v)

/-- Rational characteristic row vector `χ_{δ(S)} : Fin m → ℚ` of cut `S`. -/
def cutRowVec {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) : Fin m → ℚ :=
  fun e => if edgeCrossesSet G S e then 1 else 0

/-- Integer cut-cardinality `|δ_G(S)|` counting edges crossing `S`. -/
def cutCard {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) : Nat :=
  (Finset.univ.filter fun e : Fin m => edgeCrossesSet G S e = true).card

/-- Integer count `|E_G(S)|` of edges with both endpoints inside `S`. -/
def internalCard {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) : Nat :=
  (Finset.univ.filter fun e : Fin m => edgeInternalSet G S e = true).card

/-- Weighted rational cut value `x(δ(S)) = ∑_{e ∈ δ(S)} x_e`. -/
def cutSum {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) (x : Fin m → ℚ) : ℚ :=
  ∑ e : Fin m, if edgeCrossesSet G S e then x e else 0

/-- Weighted rational cross-edge value `x(E(A, B)) = ∑_{e ∈ E(A, B)} x_e`. -/
def pairCrossSum {n m : Nat} (G : UndirEdgeSet n m) (A B : Finset (Fin n)) (x : Fin m → ℚ) : ℚ :=
  ∑ e : Fin m, if edgeCrossesDisj G A B e then x e else 0

/-- `cutSum G S x` equals the dot product `∑ e, cutRowVec G S e * x e`. -/
theorem cutSum_eq_dot {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) (x : Fin m → ℚ) :
    cutSum G S x = ∑ e : Fin m, cutRowVec G S e * x e := by
  unfold cutSum cutRowVec
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- No edge crosses the empty cut `∅`. -/
@[simp] theorem edgeCrossesSet_empty {n m : Nat} (G : UndirEdgeSet n m) (e : Fin m) :
    edgeCrossesSet G ∅ e = false := by
  simp [edgeCrossesSet]

/-- No edge crosses the full vertex set `Finset.univ`. -/
@[simp] theorem edgeCrossesSet_univ {n m : Nat} (G : UndirEdgeSet n m) (e : Fin m) :
    edgeCrossesSet G Finset.univ e = false := by
  simp [edgeCrossesSet]

/-- Characteristic vector of `∅` is `0`. -/
@[simp] theorem cutRowVec_empty {n m : Nat} (G : UndirEdgeSet n m) :
    cutRowVec G ∅ = 0 := by
  funext e; simp [cutRowVec]

/-- Characteristic vector of `Finset.univ` is `0`. -/
@[simp] theorem cutRowVec_univ {n m : Nat} (G : UndirEdgeSet n m) :
    cutRowVec G Finset.univ = 0 := by
  funext e; simp [cutRowVec]

/-- Cut sum of `∅` is `0`. -/
@[simp] theorem cutSum_empty {n m : Nat} (G : UndirEdgeSet n m) (x : Fin m → ℚ) :
    cutSum G ∅ x = 0 := by
  simp [cutSum]

/-- Cut sum of `Finset.univ` is `0`. -/
@[simp] theorem cutSum_univ {n m : Nat} (G : UndirEdgeSet n m) (x : Fin m → ℚ) :
    cutSum G Finset.univ x = 0 := by
  simp [cutSum]

/-- Complement symmetry of undirected cut indicators: `δ(V \ S) = δ(S)`. -/
theorem edgeCrossesSet_compl {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) (e : Fin m) :
    edgeCrossesSet G (Finset.univ \ S) e = edgeCrossesSet G S e := by
  dsimp only [edgeCrossesSet]
  by_cases h1 : (G.endpoints e).1 ∈ S <;> by_cases h2 : (G.endpoints e).2 ∈ S <;>
    simp [Finset.mem_sdiff, Finset.mem_univ, h1, h2]

/-- Complement symmetry of `cutRowVec`: `cutRowVec G (univ \ S) = cutRowVec G S`. -/
theorem cutRowVec_compl {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) :
    cutRowVec G (Finset.univ \ S) = cutRowVec G S := by
  funext e; simp [cutRowVec, edgeCrossesSet_compl]

/-- Complement symmetry of `cutSum`: `cutSum G (univ \ S) x = cutSum G S x`. -/
theorem cutSum_compl {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n)) (x : Fin m → ℚ) :
    cutSum G (Finset.univ \ S) x = cutSum G S x := by
  unfold cutSum
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeCrossesSet_compl]

/-- Singleton cut indicator equals vertex incidence (`δ({v}) = δ(v)`). -/
theorem edgeCrossesSet_singleton {n m : Nat} (G : UndirEdgeSet n m) (v : Fin n) (e : Fin m) :
    edgeCrossesSet G {v} e = edgeIncidentVert G v e := by
  have hne := G.no_loops e
  dsimp only [edgeCrossesSet, edgeIncidentVert]
  by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
  · exact absurd (h1.trans h2.symm) hne
  · simp [Finset.mem_singleton, h1, h2]
  · simp [Finset.mem_singleton, h1, h2]
  · simp [Finset.mem_singleton, h1, h2]

/-- **Pointwise Indicator Submodularity for `(A ∩ B, A ∪ B)` (`cutRowVec_uncross_inter_union`):**
For every edge `e`,
`χ_{δ(A)}(e) + χ_{δ(B)}(e) = χ_{δ(A ∩ B)}(e) + χ_{δ(A ∪ B)}(e) + 2 · χ_{E(A \ B, B \ A)}(e)`. -/
theorem cutRowVec_uncross_inter_union {n m : Nat} (G : UndirEdgeSet n m)
    (A B : Finset (Fin n)) (e : Fin m) :
    cutRowVec G A e + cutRowVec G B e =
      cutRowVec G (A ∩ B) e + cutRowVec G (A ∪ B) e +
      (if edgeCrossesDisj G (A \ B) (B \ A) e then (2 : ℚ) else 0) := by
  dsimp only [cutRowVec, edgeCrossesSet, edgeCrossesDisj]
  by_cases h1a : (G.endpoints e).1 ∈ A <;>
  by_cases h2a : (G.endpoints e).2 ∈ A <;>
  by_cases h1b : (G.endpoints e).1 ∈ B <;>
  by_cases h2b : (G.endpoints e).2 ∈ B <;>
    simp [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, h1a, h2a, h1b, h2b] <;>
    norm_num

/-- **Pointwise Indicator Submodularity for `(A \ B, B \ A)` (`cutRowVec_uncross_sdiff`):**
For every edge `e`,
`χ_{δ(A)}(e) + χ_{δ(B)}(e) = χ_{δ(A \ B)}(e) + χ_{δ(B \ A)}(e) + 2 · χ_{E(A ∩ B, (A ∪ B)ᶜ)}(e)`. -/
theorem cutRowVec_uncross_sdiff {n m : Nat} (G : UndirEdgeSet n m)
    (A B : Finset (Fin n)) (e : Fin m) :
    cutRowVec G A e + cutRowVec G B e =
      cutRowVec G (A \ B) e + cutRowVec G (B \ A) e +
      (if edgeCrossesDisj G (A ∩ B) (Finset.univ \ (A ∪ B)) e then (2 : ℚ) else 0) := by
  dsimp only [cutRowVec, edgeCrossesSet, edgeCrossesDisj]
  by_cases h1a : (G.endpoints e).1 ∈ A <;>
  by_cases h2a : (G.endpoints e).2 ∈ A <;>
  by_cases h1b : (G.endpoints e).1 ∈ B <;>
  by_cases h2b : (G.endpoints e).2 ∈ B <;>
    simp [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      h1a, h2a, h1b, h2b] <;>
    norm_num

/-- Weighted cut-sum submodularity identity for `(A ∩ B, A ∪ B)`. -/
theorem cutSum_uncross_inter_union {n m : Nat} (G : UndirEdgeSet n m)
    (A B : Finset (Fin n)) (x : Fin m → ℚ) :
    cutSum G A x + cutSum G B x =
      cutSum G (A ∩ B) x + cutSum G (A ∪ B) x +
      2 * pairCrossSum G (A \ B) (B \ A) x := by
  rw [cutSum_eq_dot, cutSum_eq_dot, cutSum_eq_dot, cutSum_eq_dot]
  unfold pairCrossSum
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hid := congrArg (· * x e) (cutRowVec_uncross_inter_union G A B e)
  simp only [add_mul] at hid
  rw [hid]
  split_ifs <;> ring

/-- Weighted cut-sum submodularity identity for `(A \ B, B \ A)`. -/
theorem cutSum_uncross_sdiff {n m : Nat} (G : UndirEdgeSet n m)
    (A B : Finset (Fin n)) (x : Fin m → ℚ) :
    cutSum G A x + cutSum G B x =
      cutSum G (A \ B) x + cutSum G (B \ A) x +
      2 * pairCrossSum G (A ∩ B) (Finset.univ \ (A ∪ B)) x := by
  rw [cutSum_eq_dot, cutSum_eq_dot, cutSum_eq_dot, cutSum_eq_dot]
  unfold pairCrossSum
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hid := congrArg (· * x e) (cutRowVec_uncross_sdiff G A B e)
  simp only [add_mul] at hid
  rw [hid]
  split_ifs <;> ring

/-- Integer cut-cardinality submodularity inequalities (`|δ(A)| + |δ(B)| ≥ |δ(A ∩ B)| + |δ(A ∪ B)|`
and `|δ(A)| + |δ(B)| ≥ |δ(A \ B)| + |δ(B \ A)|`). -/
theorem cutCard_submodular_both {n m : Nat} (G : UndirEdgeSet n m) (A B : Finset (Fin n)) :
    (cutCard G (A ∩ B) : ℤ) + (cutCard G (A ∪ B) : ℤ) ≤ (cutCard G A : ℤ) + (cutCard G B : ℤ) ∧
    (cutCard G (A \ B) : ℤ) + (cutCard G (B \ A) : ℤ) ≤ (cutCard G A : ℤ) + (cutCard G B : ℤ) := by
  have h1 : ∀ S : Finset (Fin n), ((cutCard G S : ℤ) : ℚ) = cutSum G S (fun _ => 1) := by
    intro S
    unfold cutCard cutSum
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  have hnn : ∀ X Y : Finset (Fin n), 0 ≤ pairCrossSum G X Y (fun _ => 1) := fun X Y =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hu := cutSum_uncross_inter_union G A B (fun _ => 1)
  have hd := cutSum_uncross_sdiff G A B (fun _ => 1)
  constructor
  · have hq : ((cutCard G (A ∩ B) : ℤ) : ℚ) + ((cutCard G (A ∪ B) : ℤ) : ℚ) ≤
        ((cutCard G A : ℤ) : ℚ) + ((cutCard G B : ℤ) : ℚ) := by
      rw [h1, h1, h1, h1]; linarith [hnn (A \ B) (B \ A)]
    exact_mod_cast hq
  · have hq : ((cutCard G (A \ B) : ℤ) : ℚ) + ((cutCard G (B \ A) : ℤ) : ℚ) ≤
        ((cutCard G A : ℤ) : ℚ) + ((cutCard G B : ℤ) : ℚ) := by
      rw [h1, h1, h1, h1]; linarith [hnn (A ∩ B) (Finset.univ \ (A ∪ B))]
    exact_mod_cast hq

/-! ## Section 2: Skew-Supermodular Cut Requirements & Tight-Cut Uncrossing -/

/-- **Skew-Supermodular Cut Requirement (`IsSkewSupermodular`):**
An integer set function `f : Finset (Fin n) → ℤ` vanishing on `∅` and `Finset.univ` such that for
every pair `A, B`, `f(A) + f(B) ≤ max (f(A ∩ B) + f(A ∪ B)) (f(A \ B) + f(B \ A))`. -/
structure IsSkewSupermodular {n : Nat} (f : Finset (Fin n) → ℤ) : Prop where
  -- Trivial empty cut carries requirement `0`.
  empty_eq : f ∅ = 0
  -- Trivial full cut carries requirement `0`.
  univ_eq : f Finset.univ = 0
  -- Skew-supermodular uncrossing inequality.
  skew_ineq : ∀ A B : Finset (Fin n),
    f A + f B ≤ max (f (A ∩ B) + f (A ∪ B)) (f (A \ B) + f (B \ A))

/-- Decidability of `IsSkewSupermodular f` on finite ground sets `Fin n`. -/
instance {n : Nat} (f : Finset (Fin n) → ℤ) : Decidable (IsSkewSupermodular f) :=
  decidable_of_iff
    (f ∅ = 0 ∧ f Finset.univ = 0 ∧
      ∀ A B : Finset (Fin n), f A + f B ≤ max (f (A ∩ B) + f (A ∪ B)) (f (A \ B) + f (B \ A)))
    ⟨fun ⟨h0, hu, hs⟩ => ⟨h0, hu, hs⟩, fun ⟨h0, hu, hs⟩ => ⟨h0, hu, hs⟩⟩

/-- Cut requirement induced by symmetric pairwise connectivity demands `r : Fin n → Fin n → ℕ`:
`sndpPairReq r S = max_{u ∈ S, v ∈ Sᶜ} r(u, v)` (`0` on `∅` and `Finset.univ`). -/
def sndpPairReq {n : Nat} (r : Fin n → Fin n → Nat) (S : Finset (Fin n)) : ℤ :=
  ((S ×ˢ (Finset.univ \ S)).sup (fun p => r p.1 p.2) : Nat)

/-- Any separated pair `(u ∈ S, v ∉ S)` bounds `sndpPairReq r S` below by `r u v`. -/
theorem le_sndpPairReq_of_sep {n : Nat} (r : Fin n → Fin n → Nat)
    {S : Finset (Fin n)} {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S) :
    (r u v : ℤ) ≤ sndpPairReq r S := by
  unfold sndpPairReq
  have hmem : (u, v) ∈ S ×ˢ (Finset.univ \ S) :=
    Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  exact_mod_cast Finset.le_sup (f := fun p : Fin n × Fin n => r p.1 p.2) hmem

/-- Symmetry of `sndpPairReq r` under complement when `r u v = r v u`. -/
theorem sndpPairReq_compl {n : Nat} {r : Fin n → Fin n → Nat}
    (hsym : ∀ u v, r u v = r v u) (S : Finset (Fin n)) :
    sndpPairReq r (Finset.univ \ S) = sndpPairReq r S := by
  have hle : ∀ T : Finset (Fin n), sndpPairReq r (Finset.univ \ T) ≤ sndpPairReq r T := by
    intro T
    unfold sndpPairReq
    exact_mod_cast Finset.sup_le fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1 : p.1 ∉ T := (Finset.mem_sdiff.mp hp1).2
      have h2 : p.2 ∈ T := by
        have hnot := (Finset.mem_sdiff.mp hp2).2
        by_contra h2n
        exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p.2, h2n⟩)
      rw [hsym p.1 p.2]
      exact Finset.le_sup (f := fun q : Fin n × Fin n => r q.1 q.2)
        (Finset.mk_mem_product h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p.1, h1⟩))
  have hcc : Finset.univ \ (Finset.univ \ S) = S := by
    ext x; simp
  exact le_antisymm (hle S) (by simpa [hcc] using hle (Finset.univ \ S))

/-- **Pairwise `SNDP` Connectivity Requirements Are Skew-Supermodular
(`sndpPairReq_isSkewSupermodular`):**
For every symmetric requirement matrix `r u v = r v u`, `sndpPairReq r` satisfies
`IsSkewSupermodular (sndpPairReq r)`. -/
theorem sndpPairReq_isSkewSupermodular {n : Nat} {r : Fin n → Fin n → Nat}
    (hsym : ∀ u v, r u v = r v u) :
    IsSkewSupermodular (sndpPairReq r) where
  empty_eq := by simp [sndpPairReq]
  univ_eq := by simp [sndpPairReq]
  skew_ineq := by
    intro A B
    have hnn : ∀ S, 0 ≤ sndpPairReq r S := fun _ => by unfold sndpPairReq; positivity
    have hpair_cases : ∀ X Y : Finset (Fin n),
        (sndpPairReq r X ≤ sndpPairReq r (X ∩ Y) ∧ sndpPairReq r X ≤ sndpPairReq r (X ∪ Y)) ∨
        (sndpPairReq r X ≤ sndpPairReq r (X \ Y) ∧ sndpPairReq r X ≤ sndpPairReq r (Y \ X)) ∨
        (sndpPairReq r X ≤ sndpPairReq r (X \ Y) ∧ sndpPairReq r X ≤ sndpPairReq r (X ∪ Y)) ∨
        (sndpPairReq r X ≤ sndpPairReq r (Y \ X) ∧ sndpPairReq r X ≤ sndpPairReq r (X ∩ Y)) := by
      intro X Y
      by_cases hX : (X ×ˢ (Finset.univ \ X)).Nonempty
      · obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup (X ×ˢ (Finset.univ \ X)) hX
          (fun p => r p.1 p.2)
        have hu : p.1 ∈ X := (Finset.mem_product.mp hp).1
        have hv : p.2 ∉ X := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
        have hfX : sndpPairReq r X = (r p.1 p.2 : ℤ) := by
          unfold sndpPairReq; rw [← hmax]
        rw [hfX]
        by_cases h1 : p.1 ∈ Y <;> by_cases h2 : p.2 ∈ Y
        · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
          · rw [hsym p.1 p.2]
            exact le_sndpPairReq_of_sep r
              (Finset.mem_sdiff.mpr ⟨h2, hv⟩) (by simp [Finset.mem_sdiff, hu])
          · exact le_sndpPairReq_of_sep r
              (Finset.mem_inter.mpr ⟨hu, h1⟩) (by simp [Finset.mem_inter, hv])
        · refine Or.inl ⟨?_, ?_⟩
          · exact le_sndpPairReq_of_sep r
              (Finset.mem_inter.mpr ⟨hu, h1⟩) (by simp [Finset.mem_inter, hv])
          · exact le_sndpPairReq_of_sep r
              (Finset.mem_union_left Y hu) (by simp [Finset.mem_union, hv, h2])
        · refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · exact le_sndpPairReq_of_sep r
              (Finset.mem_sdiff.mpr ⟨hu, h1⟩) (by simp [Finset.mem_sdiff, hv])
          · rw [hsym p.1 p.2]
            exact le_sndpPairReq_of_sep r
              (Finset.mem_sdiff.mpr ⟨h2, hv⟩) (by simp [Finset.mem_sdiff, h1])
        · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
          · exact le_sndpPairReq_of_sep r
              (Finset.mem_sdiff.mpr ⟨hu, h1⟩) (by simp [Finset.mem_sdiff, hv])
          · exact le_sndpPairReq_of_sep r
              (Finset.mem_union_left Y hu) (by simp [Finset.mem_union, hv, h2])
      · rw [Finset.not_nonempty_iff_eq_empty] at hX
        have h0 : sndpPairReq r X = 0 := by unfold sndpPairReq; rw [hX]; simp
        rw [h0]
        exact Or.inl ⟨hnn _, hnn _⟩
    have hA := hpair_cases A B
    have hB := hpair_cases B A
    rw [Finset.inter_comm B A, Finset.union_comm B A] at hB
    by_cases hcmp : sndpPairReq r A ≤ sndpPairReq r B
    · rcases hA with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases hB with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    · rcases hA with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases hB with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)

/-- Uniform `k`-edge-connectivity cut requirement (`k` on all nonempty proper subsets, `0` on `∅, univ`). -/
def uniformKCutReq (n : Nat) (k : Nat) (S : Finset (Fin n)) : ℤ :=
  if S = ∅ ∨ S = Finset.univ then 0 else (k : ℤ)

/-- `uniformKCutReq n k` equals `sndpPairReq (fun u v => if u = v then 0 else k)`, hence is
skew-supermodular. -/
theorem uniformKCutReq_isSkewSupermodular (n k : Nat) :
    IsSkewSupermodular (uniformKCutReq n k) := by
  have heq : uniformKCutReq n k = sndpPairReq (fun u v : Fin n => if u = v then 0 else k) := by
    funext S
    unfold uniformKCutReq sndpPairReq
    by_cases htriv : S = ∅ ∨ S = Finset.univ
    · rcases htriv with rfl | rfl <;> simp
    · have hne_emp : S ≠ ∅ := fun h => htriv (Or.inl h)
      have hne_u : S ≠ Finset.univ := fun h => htriv (Or.inr h)
      simp only [htriv, ↓reduceIte]
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne_emp
      have hne_c : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hne_u
        ext z
        simp only [Finset.mem_univ, iff_true]
        by_contra hz
        have : z ∈ (∅ : Finset (Fin n)) := hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
        exact Finset.notMem_empty z this
      obtain ⟨v, hv⟩ := hne_c
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      have huv : u ≠ v := fun h => hvS (h ▸ hu)
      have hle : (S ×ˢ (Finset.univ \ S)).sup (fun p => if p.1 = p.2 then 0 else k) ≤ k :=
        Finset.sup_le fun p _ => by split_ifs <;> omega
      have hge : k ≤ (S ×ˢ (Finset.univ \ S)).sup (fun p => if p.1 = p.2 then 0 else k) := by
        have := Finset.le_sup (f := fun p : Fin n × Fin n => if p.1 = p.2 then 0 else k)
          (Finset.mk_mem_product hu hv)
        simpa [huv] using this
      exact_mod_cast (le_antisymm hle hge).symm
  rw [heq]
  exact sndpPairReq_isSkewSupermodular (fun u v => by by_cases h : u = v <;> simp [h, eq_comm])

/-- Fractional cut-covering LP feasibility (`0 ≤ x_e ≤ 1` and `∀ S, f(S) ≤ x(δ(S))`). -/
structure IsCutCoverLPFeasible {n m : Nat} (G : UndirEdgeSet n m)
    (f : Finset (Fin n) → ℤ) (x : Fin m → ℚ) : Prop where
  -- Edge weights are nonnegative.
  nonneg : ∀ e : Fin m, 0 ≤ x e
  -- Edge weights are bounded above by `1`.
  le_one : ∀ e : Fin m, x e ≤ 1
  -- Every cut `S` meets its integer requirement `f(S) ≤ x(δ(S))`.
  cut_ge : ∀ S : Finset (Fin n), (f S : ℚ) ≤ cutSum G S x

/-- A cut `S` is **tight** at `x` when `cutSum G S x = (f S : ℚ)`. -/
def IsTightCut {n m : Nat} (G : UndirEdgeSet n m) (f : Finset (Fin n) → ℤ)
    (x : Fin m → ℚ) (S : Finset (Fin n)) : Prop :=
  cutSum G S x = (f S : ℚ)

/-- **Skew-Supermodular Tight-Cut Uncrossing Dichotomy (`skew_tight_cut_uncrossing_dichotomy`):**
Given `IsSkewSupermodular f`, a feasible fractional point `x`, and two tight cuts `A, B`:
- **Either** `A ∩ B` and `A ∪ B` are both tight, `E(A \ B, B \ A)` has zero `x`-weight, and
  `χ_A + χ_B = χ_{A ∩ B} + χ_{A ∪ B}` on `{e | 0 < x e}`;
- **Or** `A \ B` and `B \ A` are both tight, `E(A ∩ B, (A ∪ B)ᶜ)` has zero `x`-weight, and
  `χ_A + χ_B = χ_{A \ B} + χ_{B \ A}` on `{e | 0 < x e}`. -/
theorem skew_tight_cut_uncrossing_dichotomy {n m : Nat} {G : UndirEdgeSet n m}
    {f : Finset (Fin n) → ℤ} (hf : IsSkewSupermodular f)
    {x : Fin m → ℚ} (hx : IsCutCoverLPFeasible G f x)
    {A B : Finset (Fin n)} (htA : IsTightCut G f x A) (htB : IsTightCut G f x B) :
    (IsTightCut G f x (A ∩ B) ∧ IsTightCut G f x (A ∪ B) ∧
      (∀ e : Fin m, edgeCrossesDisj G (A \ B) (B \ A) e = true → x e = 0) ∧
      (∀ e : Fin m, 0 < x e →
        cutRowVec G A e + cutRowVec G B e =
          cutRowVec G (A ∩ B) e + cutRowVec G (A ∪ B) e)) ∨
    (IsTightCut G f x (A \ B) ∧ IsTightCut G f x (B \ A) ∧
      (∀ e : Fin m, edgeCrossesDisj G (A ∩ B) (Finset.univ \ (A ∪ B)) e = true → x e = 0) ∧
      (∀ e : Fin m, 0 < x e →
        cutRowVec G A e + cutRowVec G B e =
          cutRowVec G (A \ B) e + cutRowVec G (B \ A) e)) := by
  unfold IsTightCut at *
  rcases le_max_iff.mp (hf.skew_ineq A B) with hskew | hskew
  · left
    have hq : (f A : ℚ) + (f B : ℚ) ≤ (f (A ∩ B) : ℚ) + (f (A ∪ B) : ℚ) := by exact_mod_cast hskew
    have hc1 := hx.cut_ge (A ∩ B)
    have hc2 := hx.cut_ge (A ∪ B)
    have hsum := cutSum_uncross_inter_union G A B x
    have hpair_nn : 0 ≤ pairCrossSum G (A \ B) (B \ A) x :=
      Finset.sum_nonneg fun e _ => by split_ifs; exact hx.nonneg e; exact le_rfl
    have hpair0 : pairCrossSum G (A \ B) (B \ A) x = 0 := by linarith
    have ht1 : cutSum G (A ∩ B) x = (f (A ∩ B) : ℚ) := by linarith
    have ht2 : cutSum G (A ∪ B) x = (f (A ∪ B) : ℚ) := by linarith
    have hzero : ∀ e : Fin m, edgeCrossesDisj G (A \ B) (B \ A) e = true → x e = 0 := by
      intro e he
      have hle : (if edgeCrossesDisj G (A \ B) (B \ A) e then x e else 0) ≤
          pairCrossSum G (A \ B) (B \ A) x :=
        Finset.single_le_sum (f := fun e' => if edgeCrossesDisj G (A \ B) (B \ A) e' then x e' else 0)
          (fun e' _ => by split_ifs; exact hx.nonneg e'; exact le_rfl) (Finset.mem_univ e)
      simp only [he, ↓reduceIte, hpair0] at hle
      linarith [hx.nonneg e]
    refine ⟨ht1, ht2, hzero, fun e hpos => ?_⟩
    have hid := cutRowVec_uncross_inter_union G A B e
    have hfalse : edgeCrossesDisj G (A \ B) (B \ A) e = false := by
      by_contra htr
      have := hzero e (Bool.eq_true_of_not_eq_false htr)
      linarith
    rw [hfalse] at hid
    simpa using hid
  · right
    have hq : (f A : ℚ) + (f B : ℚ) ≤ (f (A \ B) : ℚ) + (f (B \ A) : ℚ) := by exact_mod_cast hskew
    have hc1 := hx.cut_ge (A \ B)
    have hc2 := hx.cut_ge (B \ A)
    have hsum := cutSum_uncross_sdiff G A B x
    have hpair_nn : 0 ≤ pairCrossSum G (A ∩ B) (Finset.univ \ (A ∪ B)) x :=
      Finset.sum_nonneg fun e _ => by split_ifs; exact hx.nonneg e; exact le_rfl
    have hpair0 : pairCrossSum G (A ∩ B) (Finset.univ \ (A ∪ B)) x = 0 := by linarith
    have ht1 : cutSum G (A \ B) x = (f (A \ B) : ℚ) := by linarith
    have ht2 : cutSum G (B \ A) x = (f (B \ A) : ℚ) := by linarith
    have hzero : ∀ e : Fin m,
        edgeCrossesDisj G (A ∩ B) (Finset.univ \ (A ∪ B)) e = true → x e = 0 := by
      intro e he
      have hle : (if edgeCrossesDisj G (A ∩ B) (Finset.univ \ (A ∪ B)) e then x e else 0) ≤
          pairCrossSum G (A ∩ B) (Finset.univ \ (A ∪ B)) x :=
        Finset.single_le_sum
          (f := fun e' => if edgeCrossesDisj G (A ∩ B) (Finset.univ \ (A ∪ B)) e' then x e' else 0)
          (fun e' _ => by split_ifs; exact hx.nonneg e'; exact le_rfl) (Finset.mem_univ e)
      simp only [he, ↓reduceIte, hpair0] at hle
      linarith [hx.nonneg e]
    refine ⟨ht1, ht2, hzero, fun e hpos => ?_⟩
    have hid := cutRowVec_uncross_sdiff G A B e
    have hfalse : edgeCrossesDisj G (A ∩ B) (Finset.univ \ (A ∪ B)) e = false := by
      by_contra htr
      have := hzero e (Bool.eq_true_of_not_eq_false htr)
      linarith
    rw [hfalse] at hid
    simpa using hid

/-! ## Section 3: 3-Way Crossing Potential & Tight Laminar Basis `|supp(x*)| = |ℒ|` -/

/-- Two sets `A, B` **3-way cross** (`SetsCross3 A B`) when they are neither comparable nor disjoint
(the exact negation of the pairwise laminar condition `A ⊆ B ∨ B ⊆ A ∨ Disjoint A B`). -/
def SetsCross3 {α : Type*} (A B : Finset α) : Prop :=
  ¬(A ⊆ B) ∧ ¬(B ⊆ A) ∧ ¬Disjoint A B

/-- Decidability of `SetsCross3 A B` on `[DecidableEq α]`. -/
instance {α : Type*} [DecidableEq α] (A B : Finset α) : Decidable (SetsCross3 A B) :=
  inferInstanceAs (Decidable (¬(A ⊆ B) ∧ ¬(B ⊆ A) ∧ ¬Disjoint A B))

/-- Symmetry of `SetsCross3`. -/
theorem setsCross3_symm {α : Type*} {A B : Finset α} (h : SetsCross3 A B) : SetsCross3 B A :=
  ⟨h.2.1, h.1, fun hd => h.2.2 hd.symm⟩

/-- `IsLaminar ℒ` holds iff no two members of `ℒ` satisfy `SetsCross3`. -/
theorem isLaminar_iff_no_setsCross3 {α : Type*} (ℒ : Finset (Finset α)) :
    IsLaminar ℒ ↔ ∀ A ∈ ℒ, ∀ B ∈ ℒ, ¬SetsCross3 A B := by
  unfold IsLaminar SetsCross3
  constructor
  · intro h A hA B hB hcr
    rcases h A hA B hB with h1 | h2 | h3
    · exact hcr.1 h1
    · exact hcr.2.1 h2
    · exact hcr.2.2 h3
  · intro h A hA B hB
    by_cases h1 : A ⊆ B
    · exact Or.inl h1
    · by_cases h2 : B ⊆ A
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : Disjoint A B
        · exact Or.inr (Or.inr h3)
        · exact False.elim (h A hA B hB ⟨h1, h2, h3⟩)

/-- Number of members of `ℒ` that 3-way cross `S`. -/
def crossCount3 {α : Type*} [DecidableEq α] (ℒ : Finset (Finset α)) (S : Finset α) : Nat :=
  (ℒ.filter fun L => decide (SetsCross3 S L)).card

/-- **Strict Crossing-Count Drop Under All Four Uncrossing Outputs (`crossCount3_lt_of_uncross`):**
If `ℒ` is laminar, `L ∈ ℒ`, and `SetsCross3 S L`, then every `X ∈ {S ∩ L, S ∪ L, S \ L, L \ S}`
satisfies `crossCount3 ℒ X < crossCount3 ℒ S`. -/
theorem crossCount3_lt_of_uncross {α : Type*} [DecidableEq α]
    {ℒ : Finset (Finset α)} (hlam : IsLaminar ℒ) {S L : Finset α}
    (hL : L ∈ ℒ) (hcr : SetsCross3 S L) :
    crossCount3 ℒ (S ∩ L) < crossCount3 ℒ S ∧
    crossCount3 ℒ (S ∪ L) < crossCount3 ℒ S ∧
    crossCount3 ℒ (S \ L) < crossCount3 ℒ S ∧
    crossCount3 ℒ (L \ S) < crossCount3 ℒ S := by
  have hmono : ∀ X : Finset α,
      ¬SetsCross3 X L →
      (∀ M ∈ ℒ, SetsCross3 X M → SetsCross3 S M) →
      crossCount3 ℒ X < crossCount3 ℒ S := by
    intro X hnotL himp
    unfold crossCount3
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro M hM
      rcases Finset.mem_filter.mp hM with ⟨hMℒ, hcrX⟩
      exact Finset.mem_filter.mpr ⟨hMℒ, decide_eq_true (himp M hMℒ (of_decide_eq_true hcrX))⟩
    · intro heq
      have hLinR : L ∈ ℒ.filter (fun M => decide (SetsCross3 S M)) :=
        Finset.mem_filter.mpr ⟨hL, decide_eq_true hcr⟩
      rw [← heq] at hLinR
      exact hnotL (of_decide_eq_true (Finset.mem_filter.mp hLinR).2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hmono (S ∩ L) (fun h => h.1 Finset.inter_subset_right) (fun M hM hXM => ?_)
    by_contra hSM
    have hSM_lam : S ⊆ M ∨ M ⊆ S ∨ Disjoint S M := by
      unfold SetsCross3 at hSM; push Not at hSM
      by_cases h1 : S ⊆ M; · exact Or.inl h1
      by_cases h2 : M ⊆ S; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (hSM h1 h2))
    rcases hSM_lam with hsub | hsub | hdisj
    · exact hXM.1 (Finset.inter_subset_left.trans hsub)
    · rcases hlam L hL M hM with hLM | hML | hdLM
      · exact hXM.1 (Finset.inter_subset_right.trans hLM)
      · exact hXM.2.1 (Finset.subset_inter hsub hML)
      · exact hXM.2.2 (hdLM.mono_left Finset.inter_subset_right)
    · exact hXM.2.2 (hdisj.mono_left Finset.inter_subset_left)
  · refine hmono (S ∪ L) (fun h => h.2.1 Finset.subset_union_right) (fun M hM hXM => ?_)
    by_contra hSM
    have hSM_lam : S ⊆ M ∨ M ⊆ S ∨ Disjoint S M := by
      unfold SetsCross3 at hSM; push Not at hSM
      by_cases h1 : S ⊆ M; · exact Or.inl h1
      by_cases h2 : M ⊆ S; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (hSM h1 h2))
    rcases hSM_lam with hsub | hsub | hdisj
    · rcases hlam L hL M hM with hLM | hML | hdLM
      · exact hXM.1 (Finset.union_subset hsub hLM)
      · exact hXM.2.1 (hML.trans Finset.subset_union_right)
      · exact hcr.2.2 (hdLM.symm.mono_left hsub)
    · exact hXM.2.1 (hsub.trans Finset.subset_union_left)
    · rcases hlam L hL M hM with hLM | hML | hdLM
      · exact hcr.2.2 (hdisj.mono_right hLM)
      · exact hXM.2.1 (hML.trans Finset.subset_union_right)
      · exact hXM.2.2 (Finset.disjoint_union_left.mpr ⟨hdisj, hdLM⟩)
  · refine hmono (S \ L) (fun h => h.2.2 Finset.sdiff_disjoint) (fun M hM hXM => ?_)
    by_contra hSM
    have hSM_lam : S ⊆ M ∨ M ⊆ S ∨ Disjoint S M := by
      unfold SetsCross3 at hSM; push Not at hSM
      by_cases h1 : S ⊆ M; · exact Or.inl h1
      by_cases h2 : M ⊆ S; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (hSM h1 h2))
    rcases hSM_lam with hsub | hsub | hdisj
    · exact hXM.1 (Finset.sdiff_subset.trans hsub)
    · rcases hlam L hL M hM with hLM | hML | hdLM
      · exact hcr.2.1 (hLM.trans hsub)
      · exact hXM.2.2 (Finset.sdiff_disjoint.mono_right hML)
      · exact hXM.2.1 (Finset.subset_sdiff.mpr ⟨hsub, hdLM.symm⟩)
    · exact hXM.2.2 (hdisj.mono_left Finset.sdiff_subset)
  · refine hmono (L \ S) (fun h => h.1 Finset.sdiff_subset) (fun M hM hXM => ?_)
    by_contra hSM
    have hSM_lam : S ⊆ M ∨ M ⊆ S ∨ Disjoint S M := by
      unfold SetsCross3 at hSM; push Not at hSM
      by_cases h1 : S ⊆ M; · exact Or.inl h1
      by_cases h2 : M ⊆ S; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (hSM h1 h2))
    rcases hSM_lam with hsub | hsub | hdisj
    · rcases hlam L hL M hM with hLM | hML | hdLM
      · exact hXM.1 (Finset.sdiff_subset.trans hLM)
      · exact hcr.1 (hsub.trans hML)
      · exact hXM.2.2 (hdLM.mono_left Finset.sdiff_subset)
    · exact hXM.2.2 (Finset.sdiff_disjoint.mono_right hsub)
    · rcases hlam L hL M hM with hLM | hML | hdLM
      · exact hXM.1 (Finset.sdiff_subset.trans hLM)
      · exact hXM.2.1 (Finset.subset_sdiff.mpr ⟨hML, hdisj.symm⟩)
      · exact hXM.2.2 (hdLM.mono_left Finset.sdiff_subset)

/-- **Tight Laminar Span Theorem (`exists_laminar_tight_subfamily_same_span`):**
For any skew-supermodular `f` and feasible fractional point `x` with strictly positive entries
(`∀ e, 0 < x e`), there exists a laminar subfamily `ℒ` of tight cuts (`IsTightCut G f x S`,
`1 ≤ f S`, `S.Nonempty`, `S ≠ univ`) whose characteristic vectors `cutRowVec G S` are `ℚ`-linearly
independent and span the exact same `ℚ`-subspace as *all* tight cuts at `x`. -/
theorem exists_laminar_tight_subfamily_same_span {n m : Nat} {G : UndirEdgeSet n m}
    {f : Finset (Fin n) → ℤ} (hf : IsSkewSupermodular f)
    {x : Fin m → ℚ} (hx : IsCutCoverLPFeasible G f x) (hpos : ∀ e : Fin m, 0 < x e) :
    ∃ ℒ : Finset (Finset (Fin n)),
      IsLaminar ℒ ∧
      (∀ S ∈ ℒ, IsTightCut G f x S ∧ 1 ≤ f S ∧ S.Nonempty ∧ S ≠ Finset.univ) ∧
      LinearIndependent ℚ (fun S : ℒ => cutRowVec G S.1) ∧
      Submodule.span ℚ (cutRowVec G '' (ℒ : Set (Finset (Fin n)))) =
        Submodule.span ℚ {v : Fin m → ℚ | ∃ S : Finset (Fin n), IsTightCut G f x S ∧ cutRowVec G S = v} := by
  classical
  let 𝒯 : Finset (Finset (Fin n)) := Finset.univ.filter fun S => IsTightCut G f x S
  let Valid : Finset (Finset (Fin n)) → Prop := fun ℒ =>
    ℒ ⊆ 𝒯 ∧ IsLaminar ℒ ∧ LinearIndependent ℚ (fun S : ℒ => cutRowVec G S.1)
  let validFams : Finset (Finset (Finset (Fin n))) := 𝒯.powerset.filter Valid
  have hemp_mem : (∅ : Finset (Finset (Fin n))) ∈ validFams := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    refine ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
    exact linearIndependent_empty_type
  obtain ⟨ℒ, hℒ_mem, hℒ_max⟩ := Finset.exists_max_image validFams Finset.card ⟨∅, hemp_mem⟩
  rcases (Finset.mem_filter.mp hℒ_mem).2 with ⟨hℒ_sub, hℒ_lam, hℒ_li⟩
  let spanℒ := Submodule.span ℚ (cutRowVec G '' (ℒ : Set (Finset (Fin n))))
  -- Strong induction on `crossCount3 ℒ S` proves every `S ∈ 𝒯` lies in `spanℒ`.
  have hspan_all : ∀ k : Nat, ∀ S : Finset (Fin n),
      S ∈ 𝒯 → crossCount3 ℒ S ≤ k → cutRowVec G S ∈ spanℒ := by
    intro k
    induction k with
    | zero =>
        intro S hS𝒯 hk0
        by_cases hSℒ : S ∈ ℒ
        · exact Submodule.subset_span ⟨S, hSℒ, rfl⟩
        · by_contra hnot_span
          have hno_cross : ∀ L ∈ ℒ, ¬SetsCross3 S L := by
            intro L hL hcr
            have hmem : L ∈ ℒ.filter (fun M => decide (SetsCross3 S M)) :=
              Finset.mem_filter.mpr ⟨hL, decide_eq_true hcr⟩
            have hpos_c : 0 < crossCount3 ℒ S := Finset.card_pos.mpr ⟨L, hmem⟩
            omega
          have hlam_ins : IsLaminar (insert S ℒ) := by
            rw [isLaminar_iff_no_setsCross3]
            intro A hA B hB
            rcases Finset.mem_insert.mp hA with rfl | hAℒ <;>
            rcases Finset.mem_insert.mp hB with rfl | hBℒ
            · intro h; exact h.1 Finset.Subset.rfl
            · exact hno_cross B hBℒ
            · intro h; exact hno_cross A hAℒ (setsCross3_symm h)
            · exact (isLaminar_iff_no_setsCross3 ℒ).mp hℒ_lam A hAℒ B hBℒ
          -- Direct `Fintype.linearIndependent_iff` proof on `↥(insert S ℒ)`.
          have hli_ins : LinearIndependent ℚ (fun X : ↥(insert S ℒ) => cutRowVec G X.1) := by
            refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
            have hsplit : (∑ X : ↥(insert S ℒ), g X • cutRowVec G X.1) =
                g ⟨S, Finset.mem_insert_self S ℒ⟩ • cutRowVec G S +
                ∑ Y : ℒ, g ⟨Y.1, Finset.mem_insert_of_mem Y.2⟩ • cutRowVec G Y.1 := by
              let f_term : Finset (Fin n) → Fin m → ℚ := fun Z =>
                if hZ : Z ∈ insert S ℒ then g ⟨Z, hZ⟩ • cutRowVec G Z else 0
              have h1 : (∑ X : ↥(insert S ℒ), g X • cutRowVec G X.1) = ∑ Z ∈ insert S ℒ, f_term Z := by
                rw [← Finset.sum_attach (insert S ℒ)]
                refine Finset.sum_congr rfl fun X _ => by
                  dsimp only [f_term]
                  simp only [X.2, ↓reduceDIte]
              have h2 : (∑ Y : ℒ, g ⟨Y.1, Finset.mem_insert_of_mem Y.2⟩ • cutRowVec G Y.1) =
                  ∑ Z ∈ ℒ, f_term Z := by
                rw [← Finset.sum_attach ℒ]
                refine Finset.sum_congr rfl fun Y _ => by
                  dsimp only [f_term]
                  simp only [Finset.mem_insert_of_mem Y.2, ↓reduceDIte]
              rw [h1, Finset.sum_insert hSℒ, h2]
              dsimp only [f_term]
              simp only [Finset.mem_insert_self S ℒ, ↓reduceDIte]
            rw [hsplit] at hg
            have hgS0 : g ⟨S, Finset.mem_insert_self S ℒ⟩ = 0 := by
              by_contra hgSne
              apply hnot_span
              have hS_eq : cutRowVec G S =
                  ∑ Y : ℒ, (-(g ⟨Y.1, Finset.mem_insert_of_mem Y.2⟩ /
                    g ⟨S, Finset.mem_insert_self S ℒ⟩)) • cutRowVec G Y.1 := by
                funext e
                have he := congrFun hg e
                simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.zero_apply,
                  smul_eq_mul] at he ⊢
                have hmul : g ⟨S, Finset.mem_insert_self S ℒ⟩ * cutRowVec G S e =
                    -(∑ x : ℒ, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ * cutRowVec G x.1 e) := by
                  linarith
                calc cutRowVec G S e
                    = (g ⟨S, Finset.mem_insert_self S ℒ⟩)⁻¹ *
                        (g ⟨S, Finset.mem_insert_self S ℒ⟩ * cutRowVec G S e) := by
                          field_simp [hgSne]
                  _ = _ := by
                      rw [hmul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
                      refine Finset.sum_congr rfl fun x _ => by ring
              rw [hS_eq]
              refine Submodule.sum_mem _ fun Y _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y.1, Y.2, rfl⟩)
            rw [hgS0, zero_smul, zero_add] at hg
            have hgY0 := (Fintype.linearIndependent_iff.mp hℒ_li)
              (fun Y : ℒ => g ⟨Y.1, Finset.mem_insert_of_mem Y.2⟩) hg
            intro X
            rcases Finset.mem_insert.mp X.2 with hXS | hXℒ
            · have hXeq : X = ⟨S, Finset.mem_insert_self S ℒ⟩ := Subtype.ext hXS
              rw [hXeq]; exact hgS0
            · exact hgY0 ⟨X.1, hXℒ⟩
          have hsub_ins : insert S ℒ ⊆ 𝒯 := Finset.insert_subset hS𝒯 hℒ_sub
          have hins_mem : insert S ℒ ∈ validFams :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_ins, hsub_ins, hlam_ins, hli_ins⟩
          have hle_card := hℒ_max (insert S ℒ) hins_mem
          rw [Finset.card_insert_of_notMem hSℒ] at hle_card
          omega
    | succ k ih =>
        intro S hS𝒯 hk
        by_cases hk0 : crossCount3 ℒ S = 0
        · exact ih S hS𝒯 (by omega)
        · have hpos_c : 0 < crossCount3 ℒ S := by omega
          obtain ⟨L, hLf⟩ := Finset.card_pos.mp hpos_c
          have hLℒ : L ∈ ℒ := (Finset.mem_filter.mp hLf).1
          have hcrSL : SetsCross3 S L := of_decide_eq_true (Finset.mem_filter.mp hLf).2
          have hS_tight : IsTightCut G f x S := (Finset.mem_filter.mp hS𝒯).2
          have hL_tight : IsTightCut G f x L := (Finset.mem_filter.mp (hℒ_sub hLℒ)).2
          have hdrop := crossCount3_lt_of_uncross hℒ_lam hLℒ hcrSL
          have hL_span : cutRowVec G L ∈ spanℒ := Submodule.subset_span ⟨L, hLℒ, rfl⟩
          rcases skew_tight_cut_uncrossing_dichotomy hf hx hS_tight hL_tight with
            ⟨ht1, ht2, _, heq⟩ | ⟨ht1, ht2, _, heq⟩
          · have hs1 : cutRowVec G (S ∩ L) ∈ spanℒ :=
              ih (S ∩ L) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩) (by omega)
            have hs2 : cutRowVec G (S ∪ L) ∈ spanℒ :=
              ih (S ∪ L) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩) (by omega)
            have hvec : cutRowVec G S = cutRowVec G (S ∩ L) + cutRowVec G (S ∪ L) - cutRowVec G L := by
              funext e
              have := heq e (hpos e)
              simp only [Pi.add_apply, Pi.sub_apply]
              linarith
            rw [hvec]
            exact Submodule.sub_mem _ (Submodule.add_mem _ hs1 hs2) hL_span
          · have hs1 : cutRowVec G (S \ L) ∈ spanℒ :=
              ih (S \ L) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩) (by omega)
            have hs2 : cutRowVec G (L \ S) ∈ spanℒ :=
              ih (L \ S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩) (by omega)
            have hvec : cutRowVec G S = cutRowVec G (S \ L) + cutRowVec G (L \ S) - cutRowVec G L := by
              funext e
              have := heq e (hpos e)
              simp only [Pi.add_apply, Pi.sub_apply]
              linarith
            rw [hvec]
            exact Submodule.sub_mem _ (Submodule.add_mem _ hs1 hs2) hL_span
  -- Every `S ∈ ℒ` has `cutRowVec G S ≠ 0`, forcing `1 ≤ f S`, `S.Nonempty`, and `S ≠ univ`.
  have hℒ_props : ∀ S ∈ ℒ, IsTightCut G f x S ∧ 1 ≤ f S ∧ S.Nonempty ∧ S ≠ Finset.univ := by
    intro S hS
    have ht : IsTightCut G f x S := (Finset.mem_filter.mp (hℒ_sub hS)).2
    have hne0 : cutRowVec G S ≠ 0 := hℒ_li.ne_zero ⟨S, hS⟩
    have hex_e : ∃ e : Fin m, edgeCrossesSet G S e = true := by
      by_contra hno
      push Not at hno
      apply hne0
      funext e
      have hf_e : edgeCrossesSet G S e = false := Bool.eq_false_iff.mpr (hno e)
      simp [cutRowVec, hf_e]
    obtain ⟨e₀, he₀⟩ := hex_e
    have hcs_pos : 0 < cutSum G S x := by
      have hle : (if edgeCrossesSet G S e₀ then x e₀ else 0) ≤ cutSum G S x :=
        Finset.single_le_sum (f := fun e' => if edgeCrossesSet G S e' then x e' else 0)
          (fun e' _ => by split_ifs; exact hx.nonneg e'; exact le_rfl) (Finset.mem_univ e₀)
      simp only [he₀, ↓reduceIte] at hle
      linarith [hpos e₀]
    have hf_pos : (0 : ℚ) < (f S : ℚ) := by rwa [← ht]
    have hf_ge1 : 1 ≤ f S := by
      have : (0 : ℤ) < f S := by exact_mod_cast hf_pos
      omega
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0; subst h0; rw [hf.empty_eq] at hf_ge1; omega
    have hSnuniv : S ≠ Finset.univ := by
      intro hu; subst hu; rw [hf.univ_eq] at hf_ge1; omega
    exact ⟨ht, hf_ge1, hSne, hSnuniv⟩
  refine ⟨ℒ, hℒ_lam, hℒ_props, hℒ_li, le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact ⟨S, (hℒ_props S hS).1, rfl⟩
  · rintro _ ⟨S, htS, rfl⟩
    exact hspan_all (crossCount3 ℒ S) S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, htS⟩) le_rfl

/-- **Tight Laminar Basis Cardinality Theorem (`|supp(x*)| = |ℒ|`, `exists_laminar_tight_basis`):**
At any strictly fractional basic feasible solution `x* : Fin m → ℚ` (`∀ e, 0 < x* e ∧ x* e < 1`)
whose tight cuts span `Fin m → ℚ`, there exists a laminar family `ℒ` of tight positive cuts forming
a `ℚ`-basis of `Fin m → ℚ` with exact cardinality `ℒ.card = m`. -/
theorem exists_laminar_tight_basis {n m : Nat} {G : UndirEdgeSet n m}
    {f : Finset (Fin n) → ℤ} (hf : IsSkewSupermodular f)
    {x : Fin m → ℚ} (hx : IsCutCoverLPFeasible G f x)
    (hpos : ∀ e : Fin m, 0 < x e)
    (hspan_top : Submodule.span ℚ
      {v : Fin m → ℚ | ∃ S : Finset (Fin n), IsTightCut G f x S ∧ cutRowVec G S = v} = ⊤) :
    ∃ ℒ : Finset (Finset (Fin n)),
      IsLaminar ℒ ∧
      (∀ S ∈ ℒ, IsTightCut G f x S ∧ 1 ≤ f S ∧ S.Nonempty ∧ S ≠ Finset.univ) ∧
      LinearIndependent ℚ (fun S : ℒ => cutRowVec G S.1) ∧
      ℒ.card = m := by
  obtain ⟨ℒ, hlam, hprops, hli, hspan⟩ := exists_laminar_tight_subfamily_same_span hf hx hpos
  rw [hspan_top] at hspan
  have hrange : Set.range (fun S : ℒ => cutRowVec G S.1) =
      cutRowVec G '' (ℒ : Set (Finset (Fin n))) := by
    ext v; simp
  have hcard : ℒ.card = m := by
    have hfr := finrank_span_eq_card (R := ℚ) (b := fun S : ℒ => cutRowVec G S.1) hli
    rw [hrange, hspan, finrank_top, Module.finrank_pi (R := ℚ), Fintype.card_fin] at hfr
    simpa [Fintype.card_coe] using hfr.symm
  exact ⟨ℒ, hlam, hprops, hli, hcard⟩

/-! ## Section 4: Laminar Forest Telescoping & Jain's `∃ e, x*_e ≥ 1 / 2` Theorem -/

/-- Direct children of `S` in a finite set family `ℒ`: maximal proper subsets `C ∈ ℒ` with `C ⊂ S`. -/
noncomputable def laminarChildren {α : Type*} [DecidableEq α]
    (ℒ : Finset (Finset α)) (S : Finset α) : Finset (Finset α) := by
  classical
  let proper := ℒ.filter fun C => C ⊂ S
  exact proper.filter fun C => ∀ Y ∈ proper, C ⊆ Y → Y = C

/-- Membership characterization of `laminarChildren ℒ S`. -/
theorem mem_laminarChildren {α : Type*} [DecidableEq α]
    {ℒ : Finset (Finset α)} {S C : Finset α} :
    C ∈ laminarChildren ℒ S ↔
      (C ∈ ℒ ∧ C ⊂ S) ∧ ∀ Y ∈ ℒ, Y ⊂ S → C ⊆ Y → Y = C := by
  classical
  unfold laminarChildren
  simp only [Finset.mem_filter]
  tauto

/-- Direct children of `S` in a laminar family `ℒ` are pairwise disjoint. -/
theorem laminarChildren_pairwiseDisjoint {α : Type*} [DecidableEq α]
    {ℒ : Finset (Finset α)} (hlam : IsLaminar ℒ) (S : Finset α) :
    (laminarChildren ℒ S : Set (Finset α)).PairwiseDisjoint id := by
  intro A hA B hB hAB
  rcases mem_laminarChildren.mp hA with ⟨⟨hAℒ, hAS⟩, hAmax⟩
  rcases mem_laminarChildren.mp hB with ⟨⟨hBℒ, hBS⟩, hBmax⟩
  rcases hlam A hAℒ B hBℒ with hsub | hsub | hdisj
  · exact False.elim (hAB (hAmax B hBℒ hBS hsub).symm)
  · exact False.elim (hAB (hBmax A hAℒ hAS hsub))
  · exact hdisj

/-- Every member `C ∈ ℒ` of a laminar family of nonempty sets is either a maximal root
(`C ∈ laminarRoots ℒ`) or a child of a **unique** parent `P ∈ ℒ` (`C ∈ laminarChildren ℒ P`). -/
theorem laminar_root_or_unique_parent {α : Type*} [DecidableEq α]
    {ℒ : Finset (Finset α)} (hlam : IsLaminar ℒ) (hne : ∀ X ∈ ℒ, X.Nonempty)
    {C : Finset α} (hC : C ∈ ℒ) :
    (C ∈ laminarRoots ℒ ∧ ∀ P ∈ ℒ, C ∉ laminarChildren ℒ P) ∨
    (C ∉ laminarRoots ℒ ∧ ∃! P, P ∈ ℒ ∧ C ∈ laminarChildren ℒ P) := by
  classical
  by_cases hroot : C ∈ laminarRoots ℒ
  · left
    refine ⟨hroot, fun P hP hch => ?_⟩
    rcases mem_laminarChildren.mp hch with ⟨⟨_, hCP⟩, _⟩
    have hPC := (mem_laminarRoots.mp hroot).2 P hP hCP.subset
    exact hCP.ne hPC.symm
  · right
    refine ⟨hroot, ?_⟩
    let anc := ℒ.filter fun P => C ⊂ P
    have hanc_ne : anc.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hroot
      refine mem_laminarRoots.mpr ⟨hC, fun X hX hCX => ?_⟩
      by_cases hEq : X = C
      · exact hEq
      · have : X ∈ (∅ : Finset (Finset α)) :=
          hemp ▸ Finset.mem_filter.mpr ⟨hX, Finset.ssubset_iff_subset_ne.mpr ⟨hCX, Ne.symm hEq⟩⟩
        exact False.elim (Finset.notMem_empty X this)
    obtain ⟨P₀, hP₀_anc, hP₀_min⟩ := Finset.exists_min_image anc Finset.card hanc_ne
    rcases Finset.mem_filter.mp hP₀_anc with ⟨hP₀ℒ, hCP₀⟩
    -- Any two strict ancestors of `C` intersect on `C.Nonempty`, so laminarity orders them.
    have hanc_tot : ∀ P₁ ∈ anc, ∀ P₂ ∈ anc, P₁ ⊆ P₂ ∨ P₂ ⊆ P₁ := by
      intro P₁ h1 P₂ h2
      have h1ℒ := (Finset.mem_filter.mp h1).1
      have h2ℒ := (Finset.mem_filter.mp h2).1
      have hC1 := (Finset.mem_filter.mp h1).2.subset
      have hC2 := (Finset.mem_filter.mp h2).2.subset
      rcases hlam P₁ h1ℒ P₂ h2ℒ with hsub | hsub | hdisj
      · exact Or.inl hsub
      · exact Or.inr hsub
      · obtain ⟨x, hx⟩ := hne C hC
        exact False.elim (Finset.disjoint_left.mp hdisj (hC1 hx) (hC2 hx))
    have hP₀_bot : ∀ P ∈ anc, P₀ ⊆ P := by
      intro P hP
      rcases hanc_tot P₀ hP₀_anc P hP with hsub | hsub
      · exact hsub
      · have heq := Finset.eq_of_subset_of_card_le hsub (hP₀_min P hP)
        rw [heq]
    have hC_ch : C ∈ laminarChildren ℒ P₀ := by
      refine mem_laminarChildren.mpr ⟨⟨hC, hCP₀⟩, fun Y hYℒ hYP₀ hCY => ?_⟩
      by_cases hYC : Y = C
      · exact hYC
      · have hY_anc : Y ∈ anc :=
          Finset.mem_filter.mpr ⟨hYℒ, Finset.ssubset_iff_subset_ne.mpr ⟨hCY, Ne.symm hYC⟩⟩
        exact False.elim (hYP₀.not_subset (hP₀_bot Y hY_anc))
    refine ⟨P₀, ⟨hP₀ℒ, hC_ch⟩, fun P ⟨hPℒ, hPch⟩ => ?_⟩
    rcases mem_laminarChildren.mp hPch with ⟨⟨_, hCP⟩, hPmax⟩
    have hP_anc : P ∈ anc := Finset.mem_filter.mpr ⟨hPℒ, hCP⟩
    have hP₀_sub_P : P₀ ⊆ P := hP₀_bot P hP_anc
    by_cases hEq : P₀ = P
    · exact hEq.symm
    · have hEq' := hPmax P₀ hP₀ℒ
        (Finset.ssubset_iff_subset_ne.mpr ⟨hP₀_sub_P, hEq⟩) hCP₀.subset
      exact False.elim (hCP₀.ne hEq'.symm)

/-- **Laminar Forest Telescoping Sum (`laminar_telescoping_sum`):**
For every finite laminar family `ℒ` of nonempty sets and every valuation `F : Finset α → ℚ`,
`∑_{S ∈ ℒ} (F(S) - ∑_{C ∈ laminarChildren ℒ S} F(C)) = ∑_{R ∈ laminarRoots ℒ} F(R)`. -/
theorem laminar_telescoping_sum {α : Type*} [DecidableEq α]
    {ℒ : Finset (Finset α)} (hlam : IsLaminar ℒ) (hne : ∀ X ∈ ℒ, X.Nonempty)
    (F : Finset α → ℚ) :
    ∑ S ∈ ℒ, (F S - ∑ C ∈ laminarChildren ℒ S, F C) =
      ∑ R ∈ laminarRoots ℒ, F R := by
  classical
  rw [Finset.sum_sub_distrib]
  have hroots_sub : laminarRoots ℒ ⊆ ℒ := fun R hR => (mem_laminarRoots.mp hR).1
  have hnonroots : (ℒ \ laminarRoots ℒ) = ℒ.biUnion (laminarChildren ℒ) := by
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨hCℒ, hnroot⟩
      rcases laminar_root_or_unique_parent hlam hne hCℒ with ⟨hr, _⟩ | ⟨_, P, ⟨hPℒ, hch⟩, _⟩
      · exact False.elim (hnroot hr)
      · exact ⟨P, hPℒ, hch⟩
    · rintro ⟨P, hPℒ, hch⟩
      have hCℒ : C ∈ ℒ := (mem_laminarChildren.mp hch).1.1
      rcases laminar_root_or_unique_parent hlam hne hCℒ with ⟨hr, hno⟩ | ⟨hnr, _⟩
      · exact False.elim (hno P hPℒ hch)
      · exact ⟨hCℒ, hnr⟩
  have hpw : (ℒ : Set (Finset α)).PairwiseDisjoint (laminarChildren ℒ) := by
    intro P₁ h1 P₂ h2 h12
    change Disjoint (laminarChildren ℒ P₁) (laminarChildren ℒ P₂)
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    have hCℒ : C ∈ ℒ := (mem_laminarChildren.mp hC1).1.1
    rcases laminar_root_or_unique_parent hlam hne hCℒ with ⟨_, hno⟩ | ⟨_, P, _, huniq⟩
    · exact hno P₁ h1 hC1
    · have e1 : P₁ = P := huniq P₁ ⟨h1, hC1⟩
      have e2 : P₂ = P := huniq P₂ ⟨h2, hC2⟩
      exact h12 (e1.trans e2.symm)
  have hsum_ch : (∑ S ∈ ℒ, ∑ C ∈ laminarChildren ℒ S, F C) = ∑ C ∈ ℒ \ laminarRoots ℒ, F C := by
    rw [hnonroots, Finset.sum_biUnion hpw]
  rw [hsum_ch]
  have hsplit := Finset.sum_sdiff_eq_sub (f := F) hroots_sub
  linarith

/-- General laminar cardinality bound on a ground set `H`: every laminar family `ℒ` of nonempty
subsets of `H` (`1 ≤ H.card`) satisfies `ℒ.card ≤ 2 * H.card - 1`. -/
theorem laminar_card_le_two_mul_sub_one {α : Type*} [DecidableEq α] :
    ∀ (k : Nat) (H : Finset α) (ℒ : Finset (Finset α)),
      H.card ≤ k →
      1 ≤ H.card →
      IsLaminar ℒ →
      (∀ X ∈ ℒ, X.Nonempty ∧ X ⊆ H) →
      ℒ.card ≤ 2 * H.card - 1 := by
  classical
  intro k
  induction k with
  | zero =>
      intro H _ hk h1
      omega
  | succ k ih =>
      intro H ℒ hk h1 hlam hsub
      by_cases hH1 : H.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hH1
        have hsub_sing : ℒ ⊆ {{x}} := by
          intro X hX
          rcases hsub X hX with ⟨⟨y, hy⟩, hXH⟩
          have hyx : y = x := Finset.mem_singleton.mp (hXH hy)
          subst hyx
          have hXeq : X = {y} := Finset.Subset.antisymm hXH (Finset.singleton_subset_iff.mpr hy)
          exact Finset.mem_singleton.mpr hXeq
        have := Finset.card_le_card hsub_sing
        simp at this ⊢
        exact this
      · have hH2 : 2 ≤ H.card := by omega
        let ℒ' := ℒ.erase H
        have hcard_er : ℒ.card ≤ ℒ'.card + 1 := by
          dsimp only [ℒ']
          by_cases hmem : H ∈ ℒ
          · have h1' := Finset.card_erase_add_one hmem; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        let roots := laminarRoots ℒ'
        by_cases hr0 : roots.card = 0
        · have hℒ'_emp : ℒ' = ∅ := by
            by_contra hne'
            obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image ℒ' Finset.card
              (Finset.nonempty_iff_ne_empty.mpr hne')
            have hMr : M ∈ roots := mem_laminarRoots.mpr ⟨hM, fun Y hY hMY =>
              (Finset.eq_of_subset_of_card_le hMY (hmax Y hY)).symm⟩
            have := Finset.card_pos.mpr ⟨M, hMr⟩
            omega
          rw [hℒ'_emp, Finset.card_empty] at hcard_er
          omega
        · have hroots_pw : (roots : Set (Finset α)).PairwiseDisjoint id := by
            intro A hA B hB hAB
            have hA' := (mem_laminarRoots.mp hA).1
            have hB' := (mem_laminarRoots.mp hB).1
            rcases hlam A (Finset.mem_of_mem_erase hA') B (Finset.mem_of_mem_erase hB') with
              hs | hs | hd
            · exact False.elim (hAB ((mem_laminarRoots.mp hA).2 B hB' hs).symm)
            · exact False.elim (hAB ((mem_laminarRoots.mp hB).2 A hA' hs))
            · exact hd
          let subF : Finset α → Finset (Finset α) := fun R => ℒ'.filter fun X => X ⊆ R
          have hℒ'_eq : ℒ' = roots.biUnion subF := by
            ext X
            simp only [Finset.mem_biUnion, subF, Finset.mem_filter]
            constructor
            · intro hX'
              let anc := ℒ'.filter fun Y => X ⊆ Y
              obtain ⟨R, hRanc, hRmax⟩ := Finset.exists_max_image anc Finset.card
                ⟨X, Finset.mem_filter.mpr ⟨hX', Finset.Subset.rfl⟩⟩
              rcases Finset.mem_filter.mp hRanc with ⟨hR', hXR⟩
              refine ⟨R, mem_laminarRoots.mpr ⟨hR', fun Y hY' hRY => ?_⟩, hX', hXR⟩
              exact (Finset.eq_of_subset_of_card_le hRY
                (hRmax Y (Finset.mem_filter.mpr ⟨hY', hXR.trans hRY⟩))).symm
            · rintro ⟨_, _, hX', _⟩; exact hX'
          have hsub_pw : (roots : Set (Finset α)).PairwiseDisjoint subF := by
            intro A hA B hB hAB
            change Disjoint (subF A) (subF B)
            rw [Finset.disjoint_left]
            intro X hXA hXB
            have hXℒ : X ∈ ℒ := Finset.mem_of_mem_erase (Finset.mem_filter.mp hXA).1
            obtain ⟨z, hz⟩ := (hsub X hXℒ).1
            exact Finset.disjoint_left.mp (hroots_pw hA hB hAB)
              ((Finset.mem_filter.mp hXA).2 hz) ((Finset.mem_filter.mp hXB).2 hz)
          have hcard_sum : ℒ'.card = ∑ R ∈ roots, (subF R).card := by
            rw [hℒ'_eq, Finset.card_biUnion hsub_pw]
          have hR_bound : ∀ R ∈ roots, (subF R).card + 1 ≤ 2 * R.card := by
            intro R hRr
            have hR' := (mem_laminarRoots.mp hRr).1
            have hRneH : R ≠ H := (Finset.mem_erase.mp hR').1
            have hRℒ : R ∈ ℒ := (Finset.mem_erase.mp hR').2
            have hRsubH : R ⊆ H := (hsub R hRℒ).2
            have hRlt : R.card < H.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hRsubH, hRneH⟩)
            have hR1 : 1 ≤ R.card := Finset.card_pos.mpr (hsub R hRℒ).1
            have hih := ih R (subF R) (by omega) hR1
              (fun A hA B hB => hlam A
                (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
                B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
              (fun X hX => ⟨(hsub X (Finset.mem_of_mem_erase (Finset.mem_filter.mp hX).1)).1,
                (Finset.mem_filter.mp hX).2⟩)
            omega
          have hsum_R_le_H : ∑ R ∈ roots, R.card ≤ H.card := by
            have hbiu : (roots.biUnion id).card = ∑ R ∈ roots, R.card :=
              Finset.card_biUnion hroots_pw
            rw [← hbiu]
            refine Finset.card_le_card fun z hz => ?_
            rcases Finset.mem_biUnion.mp hz with ⟨R, hRr, hzR⟩
            exact (hsub R (Finset.mem_of_mem_erase (mem_laminarRoots.mp hRr).1)).2 hzR
          by_cases hr1 : roots.card = 1
          · obtain ⟨R, hReq⟩ := Finset.card_eq_one.mp hr1
            have hRr : R ∈ roots := hReq ▸ Finset.mem_singleton_self R
            have hR' := (mem_laminarRoots.mp hRr).1
            have hRlt : R.card ≤ H.card - 1 := by
              have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨(hsub R (Finset.mem_erase.mp hR').2).2, (Finset.mem_erase.mp hR').1⟩)
              omega
            have hb := hR_bound R hRr
            rw [hcard_sum, hReq, Finset.sum_singleton] at hcard_er
            omega
          · have hr2 : 2 ≤ roots.card := by omega
            have hsum_all : ℒ'.card + roots.card ≤ 2 * H.card := by
              calc ℒ'.card + roots.card
                  = ∑ R ∈ roots, ((subF R).card + 1) := by
                      rw [hcard_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
                _ ≤ ∑ R ∈ roots, 2 * R.card := Finset.sum_le_sum hR_bound
                _ = 2 * ∑ R ∈ roots, R.card := (Finset.mul_sum _ _ _).symm
                _ ≤ 2 * H.card := Nat.mul_le_mul_left 2 hsum_R_le_H
            omega

/-- Root-normalized laminar cardinality bound (`|ℒ| ≤ 2 * n - 3` for `n ≥ 2`): every laminar family
`ℒ` of nonempty subsets of `Fin n` avoiding a fixed root vertex `v₀` satisfies `ℒ.card ≤ 2 * n - 3`. -/
theorem laminar_rootNormalized_card_le {n : Nat} (hn : 2 ≤ n) (v₀ : Fin n)
    {ℒ : Finset (Finset (Fin n))} (hlam : IsLaminar ℒ)
    (hne : ∀ S ∈ ℒ, S.Nonempty ∧ v₀ ∉ S) :
    ℒ.card ≤ 2 * n - 3 := by
  let H := Finset.univ.erase v₀
  have hH : H.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
  have hb := laminar_card_le_two_mul_sub_one H.card H ℒ le_rfl (by omega) hlam
    (fun S hS => ⟨(hne S hS).1, fun z hz =>
      Finset.mem_erase.mpr ⟨fun hzv => (hne S hS).2 (hzv ▸ hz), Finset.mem_univ z⟩⟩)
  omega

/-- Subtree fractional token potential `F(S) = x(δ(S)) + |E(S)|` of `Lau–Ravi–Singh '11` (§5.2). -/
def jainSubtreePotential {n m : Nat} (G : UndirEdgeSet n m) (x : Fin m → ℚ)
    (S : Finset (Fin n)) : ℚ :=
  cutSum G S x + (internalCard G S : ℚ)

/-- Direct node token count `Tokens(S) = F(S) - ∑_{C ∈ laminarChildren ℒ S} F(C)` at `S ∈ ℒ`. -/
noncomputable def jainNodeTokens {n m : Nat} (G : UndirEdgeSet n m) (x : Fin m → ℚ)
    (ℒ : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℚ :=
  jainSubtreePotential G x S - ∑ C ∈ laminarChildren ℒ S, jainSubtreePotential G x C

/-- Per-edge contribution `e ↦ χ_{δ(S)}(e) · x_e + χ_{E(S)}(e)` summing to `jainSubtreePotential`. -/
def edgeSubtreeContrib {n m : Nat} (G : UndirEdgeSet n m) (x : Fin m → ℚ)
    (S : Finset (Fin n)) (e : Fin m) : ℚ :=
  (if edgeCrossesSet G S e then x e else 0) + (if edgeInternalSet G S e then 1 else 0)

/-- `jainSubtreePotential G x S` equals `∑ e : Fin m, edgeSubtreeContrib G x S e`. -/
theorem jainSubtreePotential_eq_sum {n m : Nat} (G : UndirEdgeSet n m) (x : Fin m → ℚ)
    (S : Finset (Fin n)) :
    jainSubtreePotential G x S = ∑ e : Fin m, edgeSubtreeContrib G x S e := by
  unfold jainSubtreePotential edgeSubtreeContrib cutSum internalCard
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Per-Edge Nonnegativity & Zero Characterization of `jainNodeTokens` (`edge_nodeToken_nonneg`):**
Whenever `0 < x_e < 1 / 2` and `𝒞` is a family of pairwise disjoint subsets of `S`, every edge `e`
satisfies `∑_{C ∈ 𝒞} edgeSubtreeContrib G x C e ≤ edgeSubtreeContrib G x S e`, and equality forces
`cutRowVec G S e = ∑_{C ∈ 𝒞} cutRowVec G C e`. -/
theorem edge_nodeToken_nonneg {n m : Nat} (G : UndirEdgeSet n m) {x : Fin m → ℚ}
    {S : Finset (Fin n)} {𝒞 : Finset (Finset (Fin n))}
    (hsub : ∀ C ∈ 𝒞, C ⊆ S)
    (hpw : (𝒞 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (e : Fin m) (hpos : 0 < x e) (hlt : x e < (1 / 2 : ℚ)) :
    (∑ C ∈ 𝒞, edgeSubtreeContrib G x C e ≤ edgeSubtreeContrib G x S e) ∧
    (∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = edgeSubtreeContrib G x S e →
      cutRowVec G S e = ∑ C ∈ 𝒞, cutRowVec G C e) := by
  classical
  let u := (G.endpoints e).1
  let w := (G.endpoints e).2
  have hesc : ∀ T : Finset (Fin n),
      edgeSubtreeContrib G x T e =
        (if (u ∈ T ∧ w ∉ T) ∨ (u ∉ T ∧ w ∈ T) then x e else 0) +
        (if u ∈ T ∧ w ∈ T then 1 else 0) := fun T => by
    dsimp [edgeSubtreeContrib, edgeCrossesSet, edgeInternalSet, u, w]
    simp only [decide_eq_true_eq]
  have hcrv : ∀ T : Finset (Fin n),
      cutRowVec G T e = if (u ∈ T ∧ w ∉ T) ∨ (u ∉ T ∧ w ∈ T) then 1 else 0 := fun T => by
    dsimp [cutRowVec, edgeCrossesSet, u, w]
    simp only [decide_eq_true_eq]
  by_cases huS : u ∈ S <;> by_cases hwS : w ∈ S
  · -- Both `u, w ∈ S`: `edgeSubtreeContrib G x S e = 1` and `cutRowVec G S e = 0`.
    have hS_val : edgeSubtreeContrib G x S e = 1 := by rw [hesc]; simp [huS, hwS]
    have hS_cut : cutRowVec G S e = 0 := by rw [hcrv]; simp [huS, hwS]
    rw [hS_val, hS_cut]
    by_cases hex1 : ∃ C₁ ∈ 𝒞, u ∈ C₁
    · obtain ⟨C₁, hC₁, hu1⟩ := hex1
      have huniq1 : ∀ C ∈ 𝒞, u ∈ C → C = C₁ := fun C hC huC => by
        by_contra hne
        exact Finset.disjoint_left.mp (hpw hC hC₁ hne) huC hu1
      by_cases hex2 : ∃ C₂ ∈ 𝒞, w ∈ C₂
      · obtain ⟨C₂, hC₂, hw2⟩ := hex2
        have huniq2 : ∀ C ∈ 𝒞, w ∈ C → C = C₂ := fun C hC hwC => by
          by_contra hne
          exact Finset.disjoint_left.mp (hpw hC hC₂ hne) hwC hw2
        by_cases h12 : C₁ = C₂
        · subst h12
          have hsum1 : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = 1 := by
            rw [← Finset.add_sum_erase _ _ hC₁]
            have hC1_val : edgeSubtreeContrib G x C₁ e = 1 := by rw [hesc]; simp [hu1, hw2]
            have hrest : ∑ C ∈ 𝒞.erase C₁, edgeSubtreeContrib G x C e = 0 := by
              refine Finset.sum_eq_zero fun C hCe => ?_
              have hC := Finset.mem_of_mem_erase hCe
              have hne := Finset.ne_of_mem_erase hCe
              have hnu : u ∉ C := fun h => hne (huniq1 C hC h)
              have hnw : w ∉ C := fun h => hne (huniq2 C hC h)
              rw [hesc]; simp [hnu, hnw]
            rw [hC1_val, hrest]; ring
          have hcut0 : ∑ C ∈ 𝒞, cutRowVec G C e = 0 := by
            refine Finset.sum_eq_zero fun C hC => ?_
            by_cases hCC1 : C = C₁
            · subst hCC1; rw [hcrv]; simp [hu1, hw2]
            · have hnu : u ∉ C := fun h => hCC1 (huniq1 C hC h)
              have hnw : w ∉ C := fun h => hCC1 (huniq2 C hC h)
              rw [hcrv]; simp [hnu, hnw]
          exact ⟨by linarith, fun _ => hcut0.symm⟩
        · have hsum2 : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = 2 * x e := by
            rw [← Finset.add_sum_erase _ _ hC₁]
            have hC2e : C₂ ∈ 𝒞.erase C₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, hC₂⟩
            rw [← Finset.add_sum_erase _ _ hC2e]
            have hnw1 : w ∉ C₁ := fun h => h12 (huniq2 C₁ hC₁ h)
            have hnu2 : u ∉ C₂ := fun h => h12 (huniq1 C₂ hC₂ h).symm
            have hv1 : edgeSubtreeContrib G x C₁ e = x e := by rw [hesc]; simp [hu1, hnw1]
            have hv2 : edgeSubtreeContrib G x C₂ e = x e := by rw [hesc]; simp [hnu2, hw2]
            have hrest : ∑ C ∈ (𝒞.erase C₁).erase C₂, edgeSubtreeContrib G x C e = 0 := by
              refine Finset.sum_eq_zero fun C hCe => ?_
              have hne2 := (Finset.mem_erase.mp hCe).1
              have hCe1 := (Finset.mem_erase.mp hCe).2
              have hne1 := (Finset.mem_erase.mp hCe1).1
              have hC := (Finset.mem_erase.mp hCe1).2
              have hnu : u ∉ C := fun h => hne1 (huniq1 C hC h)
              have hnw : w ∉ C := fun h => hne2 (huniq2 C hC h)
              rw [hesc]; simp [hnu, hnw]
            rw [hv1, hv2, hrest]; ring
          exact ⟨by linarith, fun h => by linarith⟩
      · push Not at hex2
        have hsum1 : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = x e := by
          rw [← Finset.add_sum_erase _ _ hC₁]
          have hv1 : edgeSubtreeContrib G x C₁ e = x e := by
            have hnw1 := hex2 C₁ hC₁
            rw [hesc]; simp [hu1, hnw1]
          have hrest : ∑ C ∈ 𝒞.erase C₁, edgeSubtreeContrib G x C e = 0 := by
            refine Finset.sum_eq_zero fun C hCe => ?_
            have hC := Finset.mem_of_mem_erase hCe
            have hne := Finset.ne_of_mem_erase hCe
            have hnu : u ∉ C := fun h => hne (huniq1 C hC h)
            have hnw : w ∉ C := hex2 C hC
            rw [hesc]; simp [hnu, hnw]
          rw [hv1, hrest]; ring
        exact ⟨by linarith, fun h => by linarith⟩
    · push Not at hex1
      by_cases hex2 : ∃ C₂ ∈ 𝒞, w ∈ C₂
      · obtain ⟨C₂, hC₂, hw2⟩ := hex2
        have huniq2 : ∀ C ∈ 𝒞, w ∈ C → C = C₂ := fun C hC hwC => by
          by_contra hne
          exact Finset.disjoint_left.mp (hpw hC hC₂ hne) hwC hw2
        have hsum1 : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = x e := by
          rw [← Finset.add_sum_erase _ _ hC₂]
          have hv2 : edgeSubtreeContrib G x C₂ e = x e := by
            have hnu2 := hex1 C₂ hC₂
            rw [hesc]; simp [hnu2, hw2]
          have hrest : ∑ C ∈ 𝒞.erase C₂, edgeSubtreeContrib G x C e = 0 := by
            refine Finset.sum_eq_zero fun C hCe => ?_
            have hC := Finset.mem_of_mem_erase hCe
            have hne := Finset.ne_of_mem_erase hCe
            have hnu : u ∉ C := hex1 C hC
            have hnw : w ∉ C := fun h => hne (huniq2 C hC h)
            rw [hesc]; simp [hnu, hnw]
          rw [hv2, hrest]; ring
        exact ⟨by linarith, fun h => by linarith⟩
      · push Not at hex2
        have hsum0 : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = 0 := by
          refine Finset.sum_eq_zero fun C hC => ?_
          have hnu := hex1 C hC; have hnw := hex2 C hC
          rw [hesc]; simp [hnu, hnw]
        exact ⟨by linarith, fun h => by linarith⟩
  · -- `u ∈ S, w ∉ S`
    have hnwC : ∀ C ∈ 𝒞, w ∉ C := fun C hC hwC => hwS (hsub C hC hwC)
    have hS_val : edgeSubtreeContrib G x S e = x e := by rw [hesc]; simp [huS, hwS]
    have hS_cut : cutRowVec G S e = 1 := by rw [hcrv]; simp [huS, hwS]
    rw [hS_val, hS_cut]
    by_cases hex1 : ∃ C₁ ∈ 𝒞, u ∈ C₁
    · obtain ⟨C₁, hC₁, hu1⟩ := hex1
      have huniq1 : ∀ C ∈ 𝒞, u ∈ C → C = C₁ := fun C hC huC => by
        by_contra hne
        exact Finset.disjoint_left.mp (hpw hC hC₁ hne) huC hu1
      have hsum_x : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = x e := by
        rw [← Finset.add_sum_erase _ _ hC₁]
        have hv1 : edgeSubtreeContrib G x C₁ e = x e := by
          have := hnwC C₁ hC₁; rw [hesc]; simp [hu1, this]
        have hrest : ∑ C ∈ 𝒞.erase C₁, edgeSubtreeContrib G x C e = 0 := by
          refine Finset.sum_eq_zero fun C hCe => ?_
          have hC := Finset.mem_of_mem_erase hCe
          have hnu : u ∉ C := fun h => Finset.ne_of_mem_erase hCe (huniq1 C hC h)
          have hnw := hnwC C hC
          rw [hesc]; simp [hnu, hnw]
        rw [hv1, hrest]; ring
      have hcut1 : ∑ C ∈ 𝒞, cutRowVec G C e = 1 := by
        rw [← Finset.add_sum_erase _ _ hC₁]
        have hv1 : cutRowVec G C₁ e = 1 := by
          have := hnwC C₁ hC₁; rw [hcrv]; simp [hu1, this]
        have hrest : ∑ C ∈ 𝒞.erase C₁, cutRowVec G C e = 0 := by
          refine Finset.sum_eq_zero fun C hCe => ?_
          have hC := Finset.mem_of_mem_erase hCe
          have hnu : u ∉ C := fun h => Finset.ne_of_mem_erase hCe (huniq1 C hC h)
          have hnw := hnwC C hC
          rw [hcrv]; simp [hnu, hnw]
        rw [hv1, hrest]; ring
      exact ⟨by linarith, fun _ => hcut1.symm⟩
    · push Not at hex1
      have hsum0 : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = 0 := by
        refine Finset.sum_eq_zero fun C hC => ?_
        have hnu := hex1 C hC; have hnw := hnwC C hC
        rw [hesc]; simp [hnu, hnw]
      exact ⟨by linarith, fun h => by linarith⟩
  · -- `u ∉ S, w ∈ S`
    have hnuC : ∀ C ∈ 𝒞, u ∉ C := fun C hC huC => huS (hsub C hC huC)
    have hS_val : edgeSubtreeContrib G x S e = x e := by rw [hesc]; simp [huS, hwS]
    have hS_cut : cutRowVec G S e = 1 := by rw [hcrv]; simp [huS, hwS]
    rw [hS_val, hS_cut]
    by_cases hex2 : ∃ C₂ ∈ 𝒞, w ∈ C₂
    · obtain ⟨C₂, hC₂, hw2⟩ := hex2
      have huniq2 : ∀ C ∈ 𝒞, w ∈ C → C = C₂ := fun C hC hwC => by
        by_contra hne
        exact Finset.disjoint_left.mp (hpw hC hC₂ hne) hwC hw2
      have hsum_x : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = x e := by
        rw [← Finset.add_sum_erase _ _ hC₂]
        have hv2 : edgeSubtreeContrib G x C₂ e = x e := by
          have := hnuC C₂ hC₂; rw [hesc]; simp [this, hw2]
        have hrest : ∑ C ∈ 𝒞.erase C₂, edgeSubtreeContrib G x C e = 0 := by
          refine Finset.sum_eq_zero fun C hCe => ?_
          have hC := Finset.mem_of_mem_erase hCe
          have hnu := hnuC C hC
          have hnw : w ∉ C := fun h => Finset.ne_of_mem_erase hCe (huniq2 C hC h)
          rw [hesc]; simp [hnu, hnw]
        rw [hv2, hrest]; ring
      have hcut1 : ∑ C ∈ 𝒞, cutRowVec G C e = 1 := by
        rw [← Finset.add_sum_erase _ _ hC₂]
        have hv2 : cutRowVec G C₂ e = 1 := by
          have := hnuC C₂ hC₂; rw [hcrv]; simp [this, hw2]
        have hrest : ∑ C ∈ 𝒞.erase C₂, cutRowVec G C e = 0 := by
          refine Finset.sum_eq_zero fun C hCe => ?_
          have hC := Finset.mem_of_mem_erase hCe
          have hnu := hnuC C hC
          have hnw : w ∉ C := fun h => Finset.ne_of_mem_erase hCe (huniq2 C hC h)
          rw [hcrv]; simp [hnu, hnw]
        rw [hv2, hrest]; ring
      exact ⟨by linarith, fun _ => hcut1.symm⟩
    · push Not at hex2
      have hsum0 : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = 0 := by
        refine Finset.sum_eq_zero fun C hC => ?_
        have hnu := hnuC C hC; have hnw := hex2 C hC
        rw [hesc]; simp [hnu, hnw]
      exact ⟨by linarith, fun h => by linarith⟩
  · -- Neither `u ∈ S` nor `w ∈ S`
    have hnuC : ∀ C ∈ 𝒞, u ∉ C := fun C hC huC => huS (hsub C hC huC)
    have hnwC : ∀ C ∈ 𝒞, w ∉ C := fun C hC hwC => hwS (hsub C hC hwC)
    have hS_val : edgeSubtreeContrib G x S e = 0 := by rw [hesc]; simp [huS, hwS]
    have hS_cut : cutRowVec G S e = 0 := by rw [hcrv]; simp [huS, hwS]
    have hsum0 : ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = 0 := by
      refine Finset.sum_eq_zero fun C hC => ?_
      have hnu := hnuC C hC; have hnw := hnwC C hC
      rw [hesc]; simp [hnu, hnw]
    have hcut0 : ∑ C ∈ 𝒞, cutRowVec G C e = 0 := by
      refine Finset.sum_eq_zero fun C hC => ?_
      have hnu := hnuC C hC; have hnw := hnwC C hC
      rw [hcrv]; simp [hnu, hnw]
    rw [hS_val, hS_cut, hsum0, hcut0]
    exact ⟨le_rfl, fun _ => rfl⟩

/-- **Jain's (`2001`) Fractional Token-Counting Theorem on Laminar Tight Bases
(`jain01_laminar_token_counting_half`):**
Given `m ≥ 1`, an edge vector `x : Fin m → ℚ` with `∀ e, 0 < x e`, and a laminar family `ℒ` of
`m` tight integer cuts (`cutSum G S x = f S ∈ ℤ`) whose characteristic vectors are `ℚ`-linearly
independent, there exists an edge `e : Fin m` with `(1 / 2 : ℚ) ≤ x e`. -/
theorem jain01_laminar_token_counting_half {n m : Nat} (hm : 1 ≤ m)
    {G : UndirEdgeSet n m} {f : Finset (Fin n) → ℤ} {x : Fin m → ℚ}
    (hpos : ∀ e : Fin m, 0 < x e)
    {ℒ : Finset (Finset (Fin n))} (hlam : IsLaminar ℒ)
    (htight : ∀ S ∈ ℒ, IsTightCut G f x S ∧ S.Nonempty)
    (hli : LinearIndependent ℚ (fun S : ℒ => cutRowVec G S.1))
    (hcard : ℒ.card = m) :
    ∃ e : Fin m, (1 / 2 : ℚ) ≤ x e := by
  classical
  by_contra hno
  push Not at hno
  -- Step 1: For every `S ∈ ℒ`, `jainNodeTokens G x ℒ S` is an integer `≥ 1`.
  have hint : ∀ S ∈ ℒ, ∃ z : ℤ, jainSubtreePotential G x S = (z : ℚ) := by
    intro S hS
    refine ⟨f S + (internalCard G S : ℤ), ?_⟩
    unfold jainSubtreePotential
    rw [(htight S hS).1]
    push_cast
    rfl
  have htok_ge1 : ∀ S ∈ ℒ, (1 : ℚ) ≤ jainNodeTokens G x ℒ S := by
    intro S hS
    let 𝒞 := laminarChildren ℒ S
    have hsub : ∀ C ∈ 𝒞, C ⊆ S := fun C hC => (mem_laminarChildren.mp hC).1.2.subset
    have hpw := laminarChildren_pairwiseDisjoint hlam S
    have hpt : ∀ e : Fin m,
        ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e ≤ edgeSubtreeContrib G x S e := fun e =>
      (edge_nodeToken_nonneg G hsub hpw e (hpos e) (hno e)).1
    have hdiff_eq : jainNodeTokens G x ℒ S =
        ∑ e : Fin m, (edgeSubtreeContrib G x S e - ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e) := by
      unfold jainNodeTokens
      simp only [jainSubtreePotential_eq_sum]
      rw [Finset.sum_comm (s := laminarChildren ℒ S), ← Finset.sum_sub_distrib]
    have hnn : 0 ≤ jainNodeTokens G x ℒ S := by
      rw [hdiff_eq]
      exact Finset.sum_nonneg fun e _ => sub_nonneg.mpr (hpt e)
    have hne0 : jainNodeTokens G x ℒ S ≠ 0 := by
      intro hz
      rw [hdiff_eq] at hz
      have hall0 : ∀ e : Fin m,
          edgeSubtreeContrib G x S e - ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e = 0 := fun e => by
        have hle := Finset.single_le_sum
          (f := fun e' => edgeSubtreeContrib G x S e' - ∑ C ∈ 𝒞, edgeSubtreeContrib G x C e')
          (fun e' _ => sub_nonneg.mpr (hpt e')) (Finset.mem_univ e)
        rw [hz] at hle
        linarith [hpt e]
      have hcut_eq : cutRowVec G S = ∑ C ∈ 𝒞, cutRowVec G C := by
        funext e
        rw [Finset.sum_apply]
        exact (edge_nodeToken_nonneg G hsub hpw e (hpos e) (hno e)).2 (by linarith [hall0 e])
      -- Linear dependence `1 • χ_S + ∑_{C ∈ 𝒞} (-1) • χ_C = 0` in `ℒ` (`S ∉ 𝒞` since `C ⊂ S`)!
      have hS_not_𝒞 : S ∉ 𝒞 := fun h => (mem_laminarChildren.mp h).1.2.ne rfl
      let coeff : ℒ → ℚ := fun X => if X.1 = S then 1 else if X.1 ∈ 𝒞 then -1 else 0
      have hcomb : ∑ X : ℒ, coeff X • cutRowVec G X.1 = 0 := by
        have h1 : (∑ X : ℒ, coeff X • cutRowVec G X.1) =
            ∑ X ∈ ℒ, (if X = S then (1 : ℚ) else if X ∈ 𝒞 then -1 else 0) • cutRowVec G X :=
          Finset.sum_attach ℒ (fun X => (if X = S then (1 : ℚ) else if X ∈ 𝒞 then -1 else 0) • cutRowVec G X)
        rw [h1, ← Finset.add_sum_erase _ _ hS]
        simp only [↓reduceIte, one_smul]
        have h𝒞_sub : 𝒞 ⊆ ℒ.erase S := fun C hC =>
          Finset.mem_erase.mpr ⟨fun hCS => hS_not_𝒞 (hCS ▸ hC), (mem_laminarChildren.mp hC).1.1⟩
        rw [← Finset.sum_sdiff h𝒞_sub]
        have hrest0 : ∑ X ∈ (ℒ.erase S) \ 𝒞,
            (if X = S then (1 : ℚ) else if X ∈ 𝒞 then -1 else 0) • cutRowVec G X = 0 := by
          refine Finset.sum_eq_zero fun X hX => ?_
          have hneS : X ≠ S := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hX).1).1
          have hnC : X ∉ 𝒞 := (Finset.mem_sdiff.mp hX).2
          simp [hneS, hnC]
        have h𝒞_sum : ∑ X ∈ 𝒞,
            (if X = S then (1 : ℚ) else if X ∈ 𝒞 then -1 else 0) • cutRowVec G X =
            - ∑ C ∈ 𝒞, cutRowVec G C := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun C hC => ?_
          have hneS : C ≠ S := fun h => hS_not_𝒞 (h ▸ hC)
          simp [hneS, hC]
        rw [hrest0, zero_add, h𝒞_sum, hcut_eq, add_neg_cancel]
      have hcoeff0 := (Fintype.linearIndependent_iff.mp hli) coeff hcomb ⟨S, hS⟩
      dsimp [coeff] at hcoeff0
      norm_num at hcoeff0
    -- `jainNodeTokens G x ℒ S` is a difference of integers and strictly positive, hence `≥ 1`.
    obtain ⟨zS, hzS⟩ := hint S hS
    have hch_int : ∃ zC : ℤ, ∑ C ∈ 𝒞, jainSubtreePotential G x C = (zC : ℚ) := by
      have hall : ∀ C : 𝒞, ∃ z : ℤ, jainSubtreePotential G x C.1 = (z : ℚ) := fun C =>
        hint C.1 (mem_laminarChildren.mp C.2).1.1
      choose zf hzf using hall
      refine ⟨∑ C : 𝒞, zf C, ?_⟩
      rw [← Finset.sum_attach 𝒞]
      push_cast
      exact Finset.sum_congr rfl fun C _ => hzf C
    obtain ⟨zC, hzC⟩ := hch_int
    have htok_int : jainNodeTokens G x ℒ S = ((zS - zC : ℤ) : ℚ) := by
      unfold jainNodeTokens
      change jainSubtreePotential G x S - ∑ C ∈ 𝒞, jainSubtreePotential G x C = _
      rw [hzS, hzC]; push_cast; rfl
    have hpos_tok : 0 < jainNodeTokens G x ℒ S := lt_of_le_of_ne hnn (Ne.symm hne0)
    rw [htok_int] at hpos_tok ⊢
    have hz_pos : (0 : ℤ) < zS - zC := by exact_mod_cast hpos_tok
    have hz_ge1 : (1 : ℤ) ≤ zS - zC := by omega
    exact_mod_cast hz_ge1
  -- Step 2: Telescope across `ℒ` up to `roots = laminarRoots ℒ`.
  have htele := laminar_telescoping_sum hlam (fun S hS => (htight S hS).2) (jainSubtreePotential G x)
  have hsum_ge_m : (m : ℚ) ≤ ∑ R ∈ laminarRoots ℒ, jainSubtreePotential G x R := by
    rw [← htele]
    calc (m : ℚ) = ∑ _S ∈ ℒ, (1 : ℚ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      _ ≤ ∑ S ∈ ℒ, jainNodeTokens G x ℒ S := Finset.sum_le_sum htok_ge1
  -- Step 3: Compare `∑_{R ∈ roots} jainSubtreePotential G x R` against `∑_{e : Fin m} 1 = m` at `univ`.
  let roots := laminarRoots ℒ
  have hsub_u : ∀ R ∈ roots, R ⊆ Finset.univ := fun _ _ => Finset.subset_univ _
  have hpw_r : (roots : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases hlam A (mem_laminarRoots.mp hA).1 B (mem_laminarRoots.mp hB).1 with hs | hs | hd
    · exact False.elim (hAB ((mem_laminarRoots.mp hA).2 B (mem_laminarRoots.mp hB).1 hs).symm)
    · exact False.elim (hAB ((mem_laminarRoots.mp hB).2 A (mem_laminarRoots.mp hA).1 hs))
    · exact hd
  have huniv_pot : jainSubtreePotential G x Finset.univ = (m : ℚ) := by
    rw [jainSubtreePotential_eq_sum]
    have h1 : ∀ e : Fin m, edgeSubtreeContrib G x Finset.univ e = 1 := fun e => by
      dsimp [edgeSubtreeContrib, edgeCrossesSet, edgeInternalSet]; simp
    simp [h1]
  have hsum_le_m : ∑ R ∈ roots, jainSubtreePotential G x R ≤ (m : ℚ) := by
    rw [← huniv_pot]
    simp only [jainSubtreePotential_eq_sum]
    rw [Finset.sum_comm (s := roots)]
    exact Finset.sum_le_sum fun e _ => (edge_nodeToken_nonneg G hsub_u hpw_r e (hpos e) (hno e)).1
  -- Equality forces `cutRowVec G univ = ∑_{R ∈ roots} cutRowVec G R`, hence `0 = ∑_{R ∈ roots} χ_R`!
  have heq_m : ∑ R ∈ roots, jainSubtreePotential G x R = (m : ℚ) :=
    le_antisymm hsum_le_m hsum_ge_m
  have hall_eq : ∀ e : Fin m,
      ∑ R ∈ roots, edgeSubtreeContrib G x R e = edgeSubtreeContrib G x Finset.univ e := by
    intro e
    have hdiff0 : ∑ e' : Fin m,
        (edgeSubtreeContrib G x Finset.univ e' - ∑ R ∈ roots, edgeSubtreeContrib G x R e') = 0 := by
      rw [Finset.sum_sub_distrib, ← jainSubtreePotential_eq_sum, huniv_pot,
        Finset.sum_comm (s := Finset.univ),
        show (∑ R ∈ roots, ∑ y : Fin m, edgeSubtreeContrib G x R y) =
          ∑ R ∈ roots, jainSubtreePotential G x R by
          refine Finset.sum_congr rfl fun R _ => (jainSubtreePotential_eq_sum G x R).symm,
        heq_m, sub_self]
    have hpt : ∀ e' : Fin m,
        ∑ R ∈ roots, edgeSubtreeContrib G x R e' ≤ edgeSubtreeContrib G x Finset.univ e' :=
      fun e' => (edge_nodeToken_nonneg G hsub_u hpw_r e' (hpos e') (hno e')).1
    have hle := Finset.single_le_sum
      (f := fun e' => edgeSubtreeContrib G x Finset.univ e' - ∑ R ∈ roots, edgeSubtreeContrib G x R e')
      (fun e' _ => sub_nonneg.mpr (hpt e')) (Finset.mem_univ e)
    rw [hdiff0] at hle
    linarith [hpt e]
  have hroots_dep : ∑ R ∈ roots, cutRowVec G R = 0 := by
    funext e
    rw [Finset.sum_apply, Pi.zero_apply]
    have := (edge_nodeToken_nonneg G hsub_u hpw_r e (hpos e) (hno e)).2 (hall_eq e)
    rw [cutRowVec_univ, Pi.zero_apply] at this
    exact this.symm
  -- Since `m ≥ 1`, `ℒ` is nonempty, so `roots` contains at least one maximal element `R₀ ∈ roots`!
  have hℒ_ne : ℒ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨R₀, hR₀ℒ, hR₀max⟩ := Finset.exists_max_image ℒ Finset.card hℒ_ne
  have hR₀_root : R₀ ∈ roots := mem_laminarRoots.mpr ⟨hR₀ℒ, fun Y hY hR₀Y =>
    (Finset.eq_of_subset_of_card_le hR₀Y (hR₀max Y hY)).symm⟩
  let coeffR : ℒ → ℚ := fun X => if X.1 ∈ roots then 1 else 0
  have hcombR : ∑ X : ℒ, coeffR X • cutRowVec G X.1 = 0 := by
    have h1 : (∑ X : ℒ, coeffR X • cutRowVec G X.1) =
        ∑ X ∈ ℒ, (if X ∈ roots then (1 : ℚ) else 0) • cutRowVec G X :=
      Finset.sum_attach ℒ (fun X => (if X ∈ roots then (1 : ℚ) else 0) • cutRowVec G X)
    have hr_sub : roots ⊆ ℒ := fun R hR => (mem_laminarRoots.mp hR).1
    rw [h1, ← Finset.sum_sdiff hr_sub]
    have h0 : ∑ X ∈ ℒ \ roots, (if X ∈ roots then (1 : ℚ) else 0) • cutRowVec G X = 0 :=
      Finset.sum_eq_zero fun X hX => by simp [(Finset.mem_sdiff.mp hX).2]
    have h1r : ∑ X ∈ roots, (if X ∈ roots then (1 : ℚ) else 0) • cutRowVec G X =
        ∑ R ∈ roots, cutRowVec G R :=
      Finset.sum_congr rfl fun R hR => by simp [hR]
    rw [h0, zero_add, h1r, hroots_dep]
  have hc0 := (Fintype.linearIndependent_iff.mp hli) coeffR hcombR ⟨R₀, hR₀ℒ⟩
  dsimp [coeffR] at hc0
  simp [hR₀_root] at hc0

/-- **Jain's (`2001`) Strictly Fractional Extreme-Point Theorem
(`jain01_fractional_bfs_exists_ge_half`):**
At every strictly fractional basic feasible solution `x* : Fin m → ℚ` (`m ≥ 1`, `∀ e, 0 < x* e`)
of a skew-supermodular cut-covering LP whose tight cuts span `Fin m → ℚ`, there exists an edge
`e : Fin m` with `(1 / 2 : ℚ) ≤ x* e`. -/
theorem jain01_fractional_bfs_exists_ge_half {n m : Nat} (hm : 1 ≤ m)
    {G : UndirEdgeSet n m} {f : Finset (Fin n) → ℤ} (hf : IsSkewSupermodular f)
    {x : Fin m → ℚ} (hx : IsCutCoverLPFeasible G f x)
    (hpos : ∀ e : Fin m, 0 < x e)
    (hspan_top : Submodule.span ℚ
      {v : Fin m → ℚ | ∃ S : Finset (Fin n), IsTightCut G f x S ∧ cutRowVec G S = v} = ⊤) :
    ∃ e : Fin m, (1 / 2 : ℚ) ≤ x e := by
  obtain ⟨ℒ, hlam, hprops, hli, hcard⟩ := exists_laminar_tight_basis hf hx hpos hspan_top
  exact jain01_laminar_token_counting_half hm hpos hlam
    (fun S hS => ⟨(hprops S hS).1, (hprops S hS).2.2.1⟩) hli hcard

/-- **General Box-Constrained `[0, 1]^m` BFS Dichotomy (`jain01_box_bfs_dichotomy`):**
For `m ≥ 1`, at any basic feasible solution `x*` of `[0, 1]^m ∩ {x | ∀ S, f(S) ≤ x(δ(S))}`
(where either a box constraint `x_e = 0` or `x_e = 1` is active, or all coordinates are strictly
fractional `0 < x_e < 1` and tight cuts span `Fin m → ℚ`), either `∃ e, x* e = 0` or
`∃ e, (1 / 2 : ℚ) ≤ x* e`. -/
theorem jain01_box_bfs_dichotomy {n m : Nat} (hm : 1 ≤ m)
    {G : UndirEdgeSet n m} {f : Finset (Fin n) → ℤ} (hf : IsSkewSupermodular f)
    {x : Fin m → ℚ} (hx : IsCutCoverLPFeasible G f x)
    (hbfs : (∃ e : Fin m, x e = 0 ∨ x e = 1) ∨
      Submodule.span ℚ
        {v : Fin m → ℚ | ∃ S : Finset (Fin n), IsTightCut G f x S ∧ cutRowVec G S = v} = ⊤) :
    (∃ e : Fin m, x e = 0) ∨ (∃ e : Fin m, (1 / 2 : ℚ) ≤ x e) := by
  by_cases hz : ∃ e : Fin m, x e = 0
  · exact Or.inl hz
  · push Not at hz
    have hpos : ∀ e : Fin m, 0 < x e := fun e => lt_of_le_of_ne (hx.nonneg e) (Ne.symm (hz e))
    rcases hbfs with ⟨e, he0 | he1⟩ | hspan
    · exact False.elim (hz e he0)
    · exact Or.inr ⟨e, by linarith⟩
    · exact Or.inr (jain01_fractional_bfs_exists_ge_half hm hf hx hpos hspan)

/-! ## Section 5: `C_5` Tightness (`(1 / 2)^5`, `LP = 5 / 2, OPT = 4`) & `K_5` Counterexample -/

/-- The `5`-cycle `C_5` on `Fin 5`: edges `(0,1), (1,2), (2,3), (3,4), (4,0)`. -/
def c5Graph : UndirEdgeSet 5 5 where
  endpoints e := (e, ⟨(e.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)
  no_loops e := by fin_cases e <;> decide

/-- Connectivity requirement `f(S) = 1` on all `30` nonempty proper cuts of `C_5`. -/
abbrev c5ConnReq : Finset (Fin 5) → ℤ := uniformKCutReq 5 1

/-- Uniform half-integral vector `x* = (1 / 2)^5` on `C_5`. -/
def c5HalfVec : Fin 5 → ℚ := fun _ => 1 / 2

/-- Integer `5 × 5` singleton-cut incidence matrix `M_{i, e} = χ_{δ({i})}(e)` of `C_5`. -/
def c5SingletonMat : Matrix (Fin 5) (Fin 5) ℤ :=
  fun i e => if edgeCrossesSet c5Graph {i} e then 1 else 0

/-- Laminar family of all `5` singleton cuts `{{0}, {1}, {2}, {3}, {4}}` on `C_5`. -/
def c5SingletonLaminar : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {2}, {3}, {4}}

/-- **`C_5` Tightness & Non-TU Half-Integral BFS Theorem (`c5_half_bfs_and_eight_fifths_gap`):**
1. `c5ConnReq` is skew-supermodular and `c5HalfVec` (`(1 / 2)^5`) is LP-feasible with cost `5 / 2`;
2. `c5SingletonLaminar` is laminar of size `5 = |E(C_5)|`, and `c5SingletonMat` has determinant `2`
   (hence is **not** totally unimodular by Gomory's `det ≠ ±2` criterion!) and uniquely pins
   `x = c5HalfVec` among all rational vectors tight on the `5` singleton cuts (with optimal dual
   `y = (1 / 2)^5` proving `LP_min = 5 / 2`);
3. Every integral `{0, 1}` edge selection satisfying `c5ConnReq` picks at least `4` edges (`OPT = 4`,
   attained by deleting edge `4`), yielding exact integrality ratio `4 / (5 / 2) = 8 / 5 = 2 - 2 / 5`. -/
theorem c5_half_bfs_and_eight_fifths_gap :
    IsSkewSupermodular c5ConnReq ∧
    IsCutCoverLPFeasible c5Graph c5ConnReq c5HalfVec ∧
    (∑ e : Fin 5, c5HalfVec e = (5 / 2 : ℚ)) ∧
    (IsLaminar c5SingletonLaminar ∧ c5SingletonLaminar.card = 5) ∧
    (c5SingletonMat.det = 2 ∧ ¬c5SingletonMat.IsTotallyUnimodular) ∧
    (∀ x : Fin 5 → ℚ, IsCutCoverLPFeasible c5Graph c5ConnReq x →
      (5 / 2 : ℚ) ≤ ∑ e : Fin 5, x e) ∧
    (∀ x : Fin 5 → ℚ, (∀ i : Fin 5, IsTightCut c5Graph c5ConnReq x {i}) → x = c5HalfVec) ∧
    (IsCutCoverLPFeasible c5Graph c5ConnReq (fun e => if e = 4 then 0 else 1) ∧
      (∑ e : Fin 5, (if e = (4 : Fin 5) then (0 : ℚ) else 1)) = 4 ∧
      ∀ b : Fin 5 → Bool,
        IsCutCoverLPFeasible c5Graph c5ConnReq (fun e => if b e then 1 else 0) →
        4 ≤ (Finset.univ.filter fun e : Fin 5 => b e = true).card) ∧
    ((4 : ℚ) / (5 / 2 : ℚ) = 8 / 5 ∧ (8 / 5 : ℚ) = 2 - 2 / 5) := by
  have hskew : IsSkewSupermodular c5ConnReq := uniformKCutReq_isSkewSupermodular 5 1
  have hfeas_half : IsCutCoverLPFeasible c5Graph c5ConnReq c5HalfVec := by
    refine ⟨fun _ => by unfold c5HalfVec; norm_num, fun _ => by unfold c5HalfVec; norm_num, ?_⟩
    intro S
    by_cases htriv : S = ∅ ∨ S = Finset.univ
    · rcases htriv with rfl | rfl <;> simp [c5ConnReq, uniformKCutReq]
    · have hge2 : ∀ T : Finset (Fin 5), ¬(T = ∅ ∨ T = Finset.univ) →
          2 ≤ (Finset.univ.filter fun e : Fin 5 => edgeCrossesSet c5Graph T e = true).card := by
        decide
      have hc := hge2 S htriv
      have hcs : cutSum c5Graph S c5HalfVec =
          ((Finset.univ.filter fun e : Fin 5 => edgeCrossesSet c5Graph S e = true).card : ℚ) *
            (1 / 2 : ℚ) := by
        unfold cutSum c5HalfVec
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hreq : (c5ConnReq S : ℚ) = 1 := by simp [c5ConnReq, uniformKCutReq, htriv]
      rw [hreq, hcs]
      have hcq : (2 : ℚ) ≤
          ((Finset.univ.filter fun e : Fin 5 => edgeCrossesSet c5Graph S e = true).card : ℚ) := by
        exact_mod_cast hc
      linarith
  have hdet2 : c5SingletonMat.det = 2 := by
    rw [PNP.TotalUnimodularityCharacterizationsCore.det_eq_detLap]
    decide
  have hnot_tu : ¬c5SingletonMat.IsTotallyUnimodular := by
    intro htu
    have hno := no_det_two_of_isTotallyUnimodular htu 5 id id
      Function.injective_id Function.injective_id
    have hsub : c5SingletonMat.submatrix id id = c5SingletonMat := rfl
    rw [hsub, hdet2] at hno
    exact hno rfl
  -- Unique solution of the `5` tight singleton equations on `C_5`.
  have huniq : ∀ x : Fin 5 → ℚ,
      (∀ i : Fin 5, IsTightCut c5Graph c5ConnReq x {i}) → x = c5HalfVec := by
    intro x ht
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2; have h3 := ht 3; have h4 := ht 4
    unfold IsTightCut cutSum at h0 h1 h2 h3 h4
    simp only [Fin.sum_univ_five] at h0 h1 h2 h3 h4
    have hc0 : (c5ConnReq ({0} : Finset (Fin 5)) : ℚ) = 1 := by decide
    have hc1 : (c5ConnReq ({1} : Finset (Fin 5)) : ℚ) = 1 := by decide
    have hc2 : (c5ConnReq ({2} : Finset (Fin 5)) : ℚ) = 1 := by decide
    have hc3 : (c5ConnReq ({3} : Finset (Fin 5)) : ℚ) = 1 := by decide
    have hc4 : (c5ConnReq ({4} : Finset (Fin 5)) : ℚ) = 1 := by decide
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3; rw [hc4] at h4
    simp only [show edgeCrossesSet c5Graph {0} 0 = true by decide,
      show edgeCrossesSet c5Graph {0} 1 = false by decide,
      show edgeCrossesSet c5Graph {0} 2 = false by decide,
      show edgeCrossesSet c5Graph {0} 3 = false by decide,
      show edgeCrossesSet c5Graph {0} 4 = true by decide] at h0
    simp only [show edgeCrossesSet c5Graph {1} 0 = true by decide,
      show edgeCrossesSet c5Graph {1} 1 = true by decide,
      show edgeCrossesSet c5Graph {1} 2 = false by decide,
      show edgeCrossesSet c5Graph {1} 3 = false by decide,
      show edgeCrossesSet c5Graph {1} 4 = false by decide] at h1
    simp only [show edgeCrossesSet c5Graph {2} 0 = false by decide,
      show edgeCrossesSet c5Graph {2} 1 = true by decide,
      show edgeCrossesSet c5Graph {2} 2 = true by decide,
      show edgeCrossesSet c5Graph {2} 3 = false by decide,
      show edgeCrossesSet c5Graph {2} 4 = false by decide] at h2
    simp only [show edgeCrossesSet c5Graph {3} 0 = false by decide,
      show edgeCrossesSet c5Graph {3} 1 = false by decide,
      show edgeCrossesSet c5Graph {3} 2 = true by decide,
      show edgeCrossesSet c5Graph {3} 3 = true by decide,
      show edgeCrossesSet c5Graph {3} 4 = false by decide] at h3
    simp only [show edgeCrossesSet c5Graph {4} 0 = false by decide,
      show edgeCrossesSet c5Graph {4} 1 = false by decide,
      show edgeCrossesSet c5Graph {4} 2 = false by decide,
      show edgeCrossesSet c5Graph {4} 3 = true by decide,
      show edgeCrossesSet c5Graph {4} 4 = true by decide] at h4
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at h0 h1 h2 h3 h4
    have hx0 : x 0 = 1 / 2 := by linarith
    have hx1 : x 1 = 1 / 2 := by linarith
    have hx2 : x 2 = 1 / 2 := by linarith
    have hx3 : x 3 = 1 / 2 := by linarith
    have hx4 : x 4 = 1 / 2 := by linarith
    funext e
    fin_cases e <;> simp [c5HalfVec, hx0, hx1, hx2, hx3, hx4]
  -- Integral OPT = 4 on `C_5`.
  have hint_feas : IsCutCoverLPFeasible c5Graph c5ConnReq (fun e => if e = 4 then 0 else 1) := by
    refine ⟨fun _ => by split_ifs <;> norm_num, fun _ => by split_ifs <;> norm_num, fun S => ?_⟩
    by_cases htriv : S = ∅ ∨ S = Finset.univ
    · rcases htriv with rfl | rfl <;> simp [c5ConnReq, uniformKCutReq]
    · have hge1 : ∀ T : Finset (Fin 5), ¬(T = ∅ ∨ T = Finset.univ) →
          1 ≤ (Finset.univ.filter fun e : Fin 5 =>
            edgeCrossesSet c5Graph T e = true ∧ e ≠ 4).card := by decide
      have hc1 := hge1 S htriv
      have hreq : (c5ConnReq S : ℚ) = 1 := by simp [c5ConnReq, uniformKCutReq, htriv]
      rw [hreq]
      have hcs : cutSum c5Graph S (fun e => if e = 4 then 0 else 1) =
          ((Finset.univ.filter fun e : Fin 5 =>
            edgeCrossesSet c5Graph S e = true ∧ e ≠ 4).card : ℚ) := by
        unfold cutSum
        have hpt : ∀ e : Fin 5,
            (if edgeCrossesSet c5Graph S e then (if e = 4 then (0 : ℚ) else 1) else 0) =
            if (edgeCrossesSet c5Graph S e = true ∧ e ≠ 4) then 1 else 0 := by
          intro e; by_cases h1 : edgeCrossesSet c5Graph S e = true <;> by_cases h2 : e = 4 <;>
            simp [h1, h2]
        simp only [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcs]
      exact_mod_cast hc1
  have hint_lb : ∀ b : Fin 5 → Bool,
      IsCutCoverLPFeasible c5Graph c5ConnReq (fun e => if b e then 1 else 0) →
      4 ≤ (Finset.univ.filter fun e : Fin 5 => b e = true).card := by
    have hbool_check : ∀ b : Fin 5 → Bool,
        (∀ S : Finset (Fin 5), ¬(S = ∅ ∨ S = Finset.univ) →
          1 ≤ (Finset.univ.filter fun e : Fin 5 =>
            edgeCrossesSet c5Graph S e = true ∧ b e = true).card) →
        4 ≤ (Finset.univ.filter fun e : Fin 5 => b e = true).card := by decide
    intro b hb
    refine hbool_check b fun S htriv => ?_
    have hge := hb.cut_ge S
    have hreq : (c5ConnReq S : ℚ) = 1 := by simp [c5ConnReq, uniformKCutReq, htriv]
    rw [hreq] at hge
    have hcs : cutSum c5Graph S (fun e => if b e then 1 else 0) =
        ((Finset.univ.filter fun e : Fin 5 =>
          edgeCrossesSet c5Graph S e = true ∧ b e = true).card : ℚ) := by
      unfold cutSum
      have hpt : ∀ e : Fin 5,
          (if edgeCrossesSet c5Graph S e then (if b e then (1 : ℚ) else 0) else 0) =
          if (edgeCrossesSet c5Graph S e = true ∧ b e = true) then 1 else 0 := by
        intro e; cases h1 : edgeCrossesSet c5Graph S e <;> cases h2 : b e <;> simp
      simp only [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcs] at hge
    exact_mod_cast hge
  refine ⟨hskew, hfeas_half, by unfold c5HalfVec; norm_num, ⟨by decide, by decide⟩,
    ⟨hdet2, hnot_tu⟩, ?_, huniq, ⟨hint_feas, by simp [Fin.sum_univ_five]; norm_num, hint_lb⟩,
    ⟨by norm_num, by norm_num⟩⟩
  -- Short proof of `hlp_lb` without `+kernel`: expand `5` vertices & `5` edges by `Fin.sum_univ_five`.
  intro x hx
  have h0 := hx.cut_ge {0}; have h1 := hx.cut_ge {1}; have h2 := hx.cut_ge {2}
  have h3 := hx.cut_ge {3}; have h4 := hx.cut_ge {4}
  have hr0 : (c5ConnReq ({0} : Finset (Fin 5)) : ℚ) = 1 := by decide
  have hr1 : (c5ConnReq ({1} : Finset (Fin 5)) : ℚ) = 1 := by decide
  have hr2 : (c5ConnReq ({2} : Finset (Fin 5)) : ℚ) = 1 := by decide
  have hr3 : (c5ConnReq ({3} : Finset (Fin 5)) : ℚ) = 1 := by decide
  have hr4 : (c5ConnReq ({4} : Finset (Fin 5)) : ℚ) = 1 := by decide
  rw [hr0] at h0; rw [hr1] at h1; rw [hr2] at h2; rw [hr3] at h3; rw [hr4] at h4
  unfold cutSum at h0 h1 h2 h3 h4
  simp only [Fin.sum_univ_five] at h0 h1 h2 h3 h4 ⊢
  simp only [show edgeCrossesSet c5Graph {0} 0 = true by decide,
    show edgeCrossesSet c5Graph {0} 1 = false by decide,
    show edgeCrossesSet c5Graph {0} 2 = false by decide,
    show edgeCrossesSet c5Graph {0} 3 = false by decide,
    show edgeCrossesSet c5Graph {0} 4 = true by decide] at h0
  simp only [show edgeCrossesSet c5Graph {1} 0 = true by decide,
    show edgeCrossesSet c5Graph {1} 1 = true by decide,
    show edgeCrossesSet c5Graph {1} 2 = false by decide,
    show edgeCrossesSet c5Graph {1} 3 = false by decide,
    show edgeCrossesSet c5Graph {1} 4 = false by decide] at h1
  simp only [show edgeCrossesSet c5Graph {2} 0 = false by decide,
    show edgeCrossesSet c5Graph {2} 1 = true by decide,
    show edgeCrossesSet c5Graph {2} 2 = true by decide,
    show edgeCrossesSet c5Graph {2} 3 = false by decide,
    show edgeCrossesSet c5Graph {2} 4 = false by decide] at h2
  simp only [show edgeCrossesSet c5Graph {3} 0 = false by decide,
    show edgeCrossesSet c5Graph {3} 1 = false by decide,
    show edgeCrossesSet c5Graph {3} 2 = true by decide,
    show edgeCrossesSet c5Graph {3} 3 = true by decide,
    show edgeCrossesSet c5Graph {3} 4 = false by decide] at h3
  simp only [show edgeCrossesSet c5Graph {4} 0 = false by decide,
    show edgeCrossesSet c5Graph {4} 1 = false by decide,
    show edgeCrossesSet c5Graph {4} 2 = false by decide,
    show edgeCrossesSet c5Graph {4} 3 = true by decide,
    show edgeCrossesSet c5Graph {4} 4 = true by decide] at h4
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at h0 h1 h2 h3 h4
  linarith

/-- Explicit enumeration of all `10` undirected edges of `K_5`. -/
def k5Pairs : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | 9 => (3, 4)

/-- Complete graph `K_5` as an `UndirEdgeSet 5 10`. -/
def k5Graph : UndirEdgeSet 5 10 where
  endpoints := k5Pairs
  no_loops e := by fin_cases e <;> decide

/-- Non-skew-supermodular balanced-`2`-cut requirement on `K_5`:
`f(S) = 2` when `|S| ∈ {2, 3}` and `f(S) = 0` otherwise (`|S| ∈ {0, 1, 4, 5}`). -/
def k5BalancedTwoCutReq (S : Finset (Fin 5)) : ℤ :=
  if S.card = 2 ∨ S.card = 3 then 2 else 0

/-- The `10` balanced `2`-element subsets of `Fin 5`, indexed by `k5Pairs`. -/
def k5TwoCutSet (i : Fin 10) : Finset (Fin 5) :=
  {(k5Pairs i).1, (k5Pairs i).2}

/-- The `10 × 10` balanced `2`-cut incidence matrix of `K_5`. -/
def k5TwoCutMat : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i e => if edgeCrossesSet k5Graph (k5TwoCutSet i) e then 1 else 0

/-- Uniform one-third vector `x* = (1 / 3)^{10}` on `K_5` (`x*_e < 1 / 2` for every edge). -/
def k5ThirdVec : Fin 10 → ℚ := fun _ => 1 / 3

/-- **`K_5` Non-Skew-Supermodular Necessity Counterexample
(`k5_non_skew_supermodular_one_third_counterexample`):**
1. `k5BalancedTwoCutReq` violates skew-supermodularity at `A = {0, 1}` and `B = {1, 2}`:
   `f({0,1}) + f({1,2}) = 4 > max(f({1}) + f({0,1,2}), f({0}) + f({2})) = max(2, 0) = 2`;
2. `k5ThirdVec` (`x*_e = 1 / 3 < 1 / 2` on all `10` edges) satisfies `IsCutCoverLPFeasible` across
   all `32` cuts of `Fin 5` and makes all `10` balanced `2`-cuts tight (`cutSum = 2`);
3. The `10 × 10` balanced `2`-cut incidence matrix `k5TwoCutMat` is invertible over `ℚ`
   (`det ≠ 0`, exact `ℚ`-rank `10`), uniquely forcing `x* = (1 / 3)^{10}` as the unique basic
   feasible solution and proving that skew-supermodularity is **strictly necessary** for Jain's
   `∃ e, x*_e ≥ 1 / 2` theorem. -/
theorem k5_non_skew_supermodular_one_third_counterexample :
    (k5BalancedTwoCutReq {0, 1} + k5BalancedTwoCutReq {1, 2} = 4 ∧
      max (k5BalancedTwoCutReq ({0, 1} ∩ {1, 2}) + k5BalancedTwoCutReq ({0, 1} ∪ {1, 2}))
          (k5BalancedTwoCutReq ({0, 1} \ {1, 2}) + k5BalancedTwoCutReq ({1, 2} \ {0, 1})) = 2 ∧
      ¬IsSkewSupermodular k5BalancedTwoCutReq) ∧
    (IsCutCoverLPFeasible k5Graph k5BalancedTwoCutReq k5ThirdVec ∧
      (∀ i : Fin 10, IsTightCut k5Graph k5BalancedTwoCutReq k5ThirdVec (k5TwoCutSet i)) ∧
      (∀ e : Fin 10, k5ThirdVec e < (1 / 2 : ℚ))) ∧
    (k5TwoCutMat.det ≠ 0 ∧
      ∀ x : Fin 10 → ℚ,
        (∀ i : Fin 10, IsTightCut k5Graph k5BalancedTwoCutReq x (k5TwoCutSet i)) →
        x = k5ThirdVec) := by
  have hnot_skew : ¬IsSkewSupermodular k5BalancedTwoCutReq := by
    intro hs
    have h := hs.skew_ineq {0, 1} {1, 2}
    revert h; decide
  have hfeas : IsCutCoverLPFeasible k5Graph k5BalancedTwoCutReq k5ThirdVec := by
    refine ⟨fun _ => by unfold k5ThirdVec; norm_num, fun _ => by unfold k5ThirdVec; norm_num, ?_⟩
    intro S
    by_cases hc23 : S.card = 2 ∨ S.card = 3
    · have h6 : ∀ T : Finset (Fin 5), (T.card = 2 ∨ T.card = 3) →
          (Finset.univ.filter fun e : Fin 10 => edgeCrossesSet k5Graph T e = true).card = 6 := by
        decide
      have hcs : cutSum k5Graph S k5ThirdVec = 2 := by
        unfold cutSum k5ThirdVec
        rw [← Finset.sum_filter, Finset.sum_const, h6 S hc23]
        norm_num
      rw [hcs]
      simp [k5BalancedTwoCutReq, hc23]
    · have hreq0 : (k5BalancedTwoCutReq S : ℚ) = 0 := by simp [k5BalancedTwoCutReq, hc23]
      rw [hreq0]
      exact Finset.sum_nonneg fun _ _ => by unfold k5ThirdVec; split_ifs <;> norm_num
  have htight_third : ∀ i : Fin 10,
      IsTightCut k5Graph k5BalancedTwoCutReq k5ThirdVec (k5TwoCutSet i) := by
    intro i
    have hc2 : (k5TwoCutSet i).card = 2 := by fin_cases i <;> decide
    have h6 : (Finset.univ.filter fun e : Fin 10 =>
        edgeCrossesSet k5Graph (k5TwoCutSet i) e = true).card = 6 := by
      fin_cases i <;> decide
    unfold IsTightCut cutSum k5ThirdVec
    rw [← Finset.sum_filter, Finset.sum_const, h6]
    simp [k5BalancedTwoCutReq, hc2]
    norm_num
  -- Exact scaled integer inverse: `k5Inv6 * k5TwoCutMat = 6 • 1` (`1` on equal/intersecting pairs, `-2` on disjoint).
  let k5Inv6 : Matrix (Fin 10) (Fin 10) ℤ := fun e i =>
    if Disjoint (k5TwoCutSet e) (k5TwoCutSet i) then -2 else 1
  have hinv6 : k5Inv6 * k5TwoCutMat = (6 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
    decide
  have hdet_ne0 : k5TwoCutMat.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hinv6
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at hd
    norm_num at hd
  have huniq_k5 : ∀ x : Fin 10 → ℚ,
      (∀ i : Fin 10, IsTightCut k5Graph k5BalancedTwoCutReq x (k5TwoCutSet i)) →
      x = k5ThirdVec := by
    intro x htx
    let φ := Int.castRingHom ℚ
    have hMx : ∀ x' : Fin 10 → ℚ,
        (∀ i : Fin 10, IsTightCut k5Graph k5BalancedTwoCutReq x' (k5TwoCutSet i)) →
        (k5TwoCutMat.map φ) *ᵥ x' = fun _ => 2 := by
      intro x' ht'
      funext i
      have hi := ht' i
      have hreq2 : (k5BalancedTwoCutReq (k5TwoCutSet i) : ℚ) = 2 := by
        have hc2 : (k5TwoCutSet i).card = 2 := by fin_cases i <;> decide
        simp [k5BalancedTwoCutReq, hc2]
      unfold IsTightCut at hi
      rw [hreq2, cutSum_eq_dot] at hi
      simpa [Matrix.mulVec, dotProduct, k5TwoCutMat, cutRowVec, φ] using hi
    have hdiff : (k5TwoCutMat.map φ) *ᵥ (x - k5ThirdVec) = 0 := by
      rw [Matrix.mulVec_sub, hMx x htx, hMx k5ThirdVec htight_third, sub_self]
    have hinv_q : (k5Inv6.map φ) * (k5TwoCutMat.map φ) =
        (6 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) := by
      ext r c
      have hrc := congrFun (congrFun hinv6 r) c
      have hq : φ ((k5Inv6 * k5TwoCutMat) r c) =
          φ (((6 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)) r c) := congrArg φ hrc
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, map_sum, map_mul] using hq
    have hzero6 : ((6 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ)) *ᵥ (x - k5ThirdVec) = 0 := by
      rw [← hinv_q, ← Matrix.mulVec_mulVec, hdiff, Matrix.mulVec_zero]
    funext e
    have he := congrFun hzero6 e
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
      Pi.zero_apply, smul_eq_mul] at he
    linarith
  exact ⟨⟨by decide, by decide, hnot_skew⟩,
    ⟨hfeas, htight_third, fun _ => by unfold k5ThirdVec; norm_num⟩,
    ⟨hdet_ne0, huniq_k5⟩⟩

/-!
## Section 6: Constructive Box-Polytope Extreme Points & Linearly Independent Laminar Cut Bound
-/

/-- Standard rational dot product `∑ e : Fin m, u e * v e` on `Fin m → ℚ`. -/
def dotVec {m : Nat} (u v : Fin m → ℚ) : ℚ :=
  ∑ e : Fin m, u e * v e

/-- Additivity of `dotVec` in the second argument. -/
theorem dotVec_add_right {m : Nat} (u v w : Fin m → ℚ) :
    dotVec u (v + w) = dotVec u v + dotVec u w := by
  unfold dotVec; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => by simp [Pi.add_apply, mul_add]

/-- Scalar homogeneity of `dotVec` in the second argument. -/
theorem dotVec_smul_right {m : Nat} (u : Fin m → ℚ) (t : ℚ) (v : Fin m → ℚ) :
    dotVec u (t • v) = t * dotVec u v := by
  unfold dotVec; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by simp [Pi.smul_apply, smul_eq_mul]; ring

/-- Negation in the second argument of `dotVec`. -/
theorem dotVec_neg_right {m : Nat} (u v : Fin m → ℚ) :
    dotVec u (-v) = -dotVec u v := by
  simpa using dotVec_smul_right u (-1) v

/-- Additivity of `dotVec` in the first argument. -/
theorem dotVec_add_left {m : Nat} (u v w : Fin m → ℚ) :
    dotVec (u + v) w = dotVec u w + dotVec v w := by
  unfold dotVec; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => by simp [Pi.add_apply, add_mul]

/-- Scalar homogeneity of `dotVec` in the first argument. -/
theorem dotVec_smul_left {m : Nat} (t : ℚ) (u v : Fin m → ℚ) :
    dotVec (t • u) v = t * dotVec u v := by
  unfold dotVec; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by simp [Pi.smul_apply, smul_eq_mul]; ring

/-- Zero left argument in `dotVec`. -/
@[simp] theorem dotVec_zero_left {m : Nat} (v : Fin m → ℚ) : dotVec 0 v = 0 := by simp [dotVec]

/-- Zero right argument in `dotVec`. -/
@[simp] theorem dotVec_zero_right {m : Nat} (u : Fin m → ℚ) : dotVec u 0 = 0 := by simp [dotVec]

/-- Evaluation of `dotVec (Pi.single e 1) v = v e`. -/
@[simp] theorem dotVec_single_one {m : Nat} [DecidableEq (Fin m)] (e : Fin m) (v : Fin m → ℚ) :
    dotVec (Pi.single e (1 : ℚ)) v = v e := by
  unfold dotVec; rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact False.elim (h (Finset.mem_univ e))

/-- Feasibility of `x : Fin m → ℚ` in the box-intersected linear system
`[0, 1]^m ∩ {x | ∀ i : Fin r, b i ≤ dotVec (A i) x}`. -/
def IsBoxPolyFeasible {m r : Nat} (A : Fin r → Fin m → ℚ) (b : Fin r → ℚ) (x : Fin m → ℚ) : Prop :=
  (∀ e : Fin m, 0 ≤ x e ∧ x e ≤ 1) ∧ ∀ i : Fin r, b i ≤ dotVec (A i) x

/-- Set of active row vectors at `x`: unit basis vectors `Pi.single e 1` for coordinates pinned at
`0` or `1`, together with tight inequality rows `A i` where `dotVec (A i) x = b i`. -/
def activeBoxRows {m r : Nat} (A : Fin r → Fin m → ℚ) (b : Fin r → ℚ) (x : Fin m → ℚ) :
    Set (Fin m → ℚ) :=
  {v | (∃ e : Fin m, (x e = 0 ∨ x e = 1) ∧ v = Pi.single e (1 : ℚ)) ∨
       (∃ i : Fin r, dotVec (A i) x = b i ∧ v = A i)}

/-- Augmented `(m + m + r)`-row matrix encoding `x_e ≥ 0`, `-x_e ≥ -1`, and `A_i ⋅ x ≥ b_i`
uniformly as `b' j ≤ dotVec (A' j) x`. -/
def augBoxRow {m r : Nat} (A : Fin r → Fin m → ℚ) (j : Fin (m + m + r)) : Fin m → ℚ :=
  if h1 : j.1 < m then Pi.single ⟨j.1, h1⟩ (1 : ℚ)
  else if _h2 : j.1 < m + m then -Pi.single ⟨j.1 - m, by omega⟩ (1 : ℚ)
  else A ⟨j.1 - (m + m), by have := j.2; omega⟩

/-- Augmented right-hand side vector matching `augBoxRow A`. -/
def augBoxRhs {m r : Nat} (b : Fin r → ℚ) (j : Fin (m + m + r)) : ℚ :=
  if j.1 < m then 0
  else if _h2 : j.1 < m + m then -1
  else b ⟨j.1 - (m + m), by have := j.2; omega⟩

/-- Equivalence between `IsBoxPolyFeasible A b x` and uniform augmented inequalities
`∀ j, augBoxRhs b j ≤ dotVec (augBoxRow A j) x`. -/
theorem isBoxPolyFeasible_iff_aug {m r : Nat} (A : Fin r → Fin m → ℚ) (b : Fin r → ℚ)
    (x : Fin m → ℚ) :
    IsBoxPolyFeasible A b x ↔
      ∀ j : Fin (m + m + r), augBoxRhs b j ≤ dotVec (augBoxRow A j) x := by
  constructor
  · rintro ⟨hbox, hineq⟩ j
    unfold augBoxRhs augBoxRow; split_ifs with h1 h2
    · rw [dotVec_single_one]; exact (hbox ⟨j.1, h1⟩).1
    · have hneg : dotVec (-Pi.single (⟨j.1 - m, by omega⟩ : Fin m) (1 : ℚ)) x =
          -x ⟨j.1 - m, by omega⟩ := by
        simpa using dotVec_smul_left (-1 : ℚ) (Pi.single (⟨j.1 - m, by omega⟩ : Fin m) (1 : ℚ)) x
      rw [hneg]; linarith [(hbox ⟨j.1 - m, by omega⟩).2]
    · exact hineq ⟨j.1 - (m + m), by have := j.2; omega⟩
  · intro haug
    refine ⟨fun e => ⟨?_, ?_⟩, fun i => ?_⟩
    · have h := haug ⟨e.1, by omega⟩
      unfold augBoxRhs augBoxRow at h
      simpa only [e.2, ↓reduceDIte, ↓reduceIte, dotVec_single_one] using h
    · have h := haug ⟨m + e.1, by omega⟩
      unfold augBoxRhs augBoxRow at h
      have hn1 : ¬(m + e.1 < m) := by omega
      have h2 : m + e.1 < m + m := by omega
      simp only [hn1, h2, ↓reduceDIte, ↓reduceIte] at h
      have hidx : (⟨m + e.1 - m, by omega⟩ : Fin m) = e := Fin.ext (by dsimp; omega)
      have hneg : dotVec (-Pi.single e (1 : ℚ)) x = -x e := by
        simpa using dotVec_smul_left (-1 : ℚ) (Pi.single e (1 : ℚ)) x
      rw [hidx, hneg] at h; linarith
    · have h := haug ⟨m + m + i.1, by omega⟩
      unfold augBoxRhs augBoxRow at h
      have hn1 : ¬(m + m + i.1 < m) := by omega
      have hn2 : ¬(m + m + i.1 < m + m) := by omega
      simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte] at h
      have hidx : (⟨m + m + i.1 - (m + m), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
      rwa [hidx] at h

/-- Active subspace generated by tight augmented rows equals `Submodule.span ℚ (activeBoxRows A b x)`. -/
theorem span_augActive_eq_span_activeBoxRows {m r : Nat} (A : Fin r → Fin m → ℚ) (b : Fin r → ℚ)
    (x : Fin m → ℚ) :
    Submodule.span ℚ {v | ∃ j : Fin (m + m + r),
      dotVec (augBoxRow A j) x = augBoxRhs b j ∧ v = augBoxRow A j} =
    Submodule.span ℚ (activeBoxRows A b x) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro v ⟨j, htight, rfl⟩
    unfold augBoxRhs at htight; unfold augBoxRow at htight ⊢
    by_cases h1 : j.1 < m
    · simp only [h1, ↓reduceDIte, ↓reduceIte, dotVec_single_one] at htight ⊢
      exact Submodule.subset_span (Or.inl ⟨⟨j.1, h1⟩, Or.inl htight, rfl⟩)
    · by_cases h2 : j.1 < m + m
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at htight ⊢
        let e : Fin m := ⟨j.1 - m, by omega⟩
        have hneg : dotVec (-Pi.single e (1 : ℚ)) x = -x e := by
          simpa using dotVec_smul_left (-1 : ℚ) (Pi.single e (1 : ℚ)) x
        change dotVec (-Pi.single e (1 : ℚ)) x = -1 at htight
        rw [hneg] at htight
        exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl ⟨e, Or.inr (by linarith), rfl⟩))
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at htight ⊢
        exact Submodule.subset_span (Or.inr ⟨⟨j.1 - (m + m), by have := j.2; omega⟩, htight, rfl⟩)
  · rw [Submodule.span_le]; rintro v (⟨e, he0 | he1, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine Submodule.subset_span ⟨⟨e.1, by omega⟩, ?_, ?_⟩
      · unfold augBoxRow augBoxRhs; simp [e.2, he0]
      · unfold augBoxRow; simp [e.2]
    · have hmem : -Pi.single e (1 : ℚ) ∈ Submodule.span ℚ {v | ∃ j : Fin (m + m + r),
          dotVec (augBoxRow A j) x = augBoxRhs b j ∧ v = augBoxRow A j} := by
        have hn1 : ¬(m + e.1 < m) := by omega
        have h2 : m + e.1 < m + m := by omega
        have hidx : (⟨m + e.1 - m, by omega⟩ : Fin m) = e := Fin.ext (by dsimp; omega)
        refine Submodule.subset_span ⟨⟨m + e.1, by omega⟩, ?_, ?_⟩
        · unfold augBoxRow augBoxRhs; simp only [hn1, h2, ↓reduceDIte, ↓reduceIte, hidx]
          have := dotVec_smul_left (-1 : ℚ) (Pi.single e (1 : ℚ)) x
          simp only [neg_smul, one_smul, dotVec_single_one] at this
          rw [this, he1]; ring
        · unfold augBoxRow; simp only [hn1, h2, ↓reduceDIte, hidx]
      simpa using Submodule.neg_mem _ hmem
    · have hn1 : ¬(m + m + i.1 < m) := by omega
      have hn2 : ¬(m + m + i.1 < m + m) := by omega
      have hidx : (⟨m + m + i.1 - (m + m), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
      refine Submodule.subset_span ⟨⟨m + m + i.1, by omega⟩, ?_, ?_⟩
      · unfold augBoxRow augBoxRhs; simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte, hidx, hi]
      · unfold augBoxRow; simp only [hn1, hn2, ↓reduceDIte, hidx]

/-- Nonzero orthogonal direction lemma: every proper subspace `W ≠ ⊤` of `Fin m → ℚ` admits a
nonzero vector `d : Fin m → ℚ` (`d ≠ 0`) with `∀ w ∈ W, dotVec w d = 0`. -/
theorem exists_nonzero_orthog_of_ne_top {m : Nat} {W : Submodule ℚ (Fin m → ℚ)} (hW : W ≠ ⊤) :
    ∃ d : Fin m → ℚ, d ≠ 0 ∧ ∀ w ∈ W, dotVec w d = 0 := by
  have hlt : W < ⊤ := lt_top_iff_ne_top.mpr hW
  have hdom : Module.finrank ℚ (Fin m → ℚ) = m := by
    rw [Module.finrank_pi (R := ℚ), Fintype.card_fin]
  have hfr_lt : Module.finrank ℚ W < m := by
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt; rwa [finrank_top, hdom] at h1
  let k := Module.finrank ℚ W
  let bas := Module.finBasis ℚ W
  let Φ : (Fin m → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun d l => dotVec (bas l).1 d
      map_add' := fun d₁ d₂ => by funext l; exact dotVec_add_right (bas l).1 d₁ d₂
      map_smul' := fun t d => by funext l; simp [dotVec_smul_right] }
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker Φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hcod : Module.finrank ℚ (Fin k → ℚ) = k := by
      rw [Module.finrank_pi (R := ℚ), Fintype.card_fin]
    have hran : Module.finrank ℚ (LinearMap.range Φ) ≤ k :=
      (Submodule.finrank_le (LinearMap.range Φ)).trans_eq hcod
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨d, hd_ker, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨d, hd_ne, fun w hw => ?_⟩
  have hbas0 : ∀ l : Fin k, dotVec (bas l).1 d = 0 := fun l =>
    congrFun (LinearMap.mem_ker.mp hd_ker) l
  have hw_eq : (⟨w, hw⟩ : W) = ∑ l : Fin k, (bas.repr ⟨w, hw⟩ l) • bas l :=
    (bas.sum_repr ⟨w, hw⟩).symm
  have hw_val : w = ∑ l : Fin k, (bas.repr ⟨w, hw⟩ l) • (bas l).1 := by
    have hcoe := congrArg Subtype.val hw_eq
    change w = ↑(∑ l : Fin k, (bas.repr ⟨w, hw⟩ l) • bas l) at hcoe
    exact hcoe.trans (by rw [AddSubmonoidClass.coe_finsetSum]; rfl)
  rw [hw_val]; unfold dotVec
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have : (∑ x : Fin m, bas.repr ⟨w, hw⟩ l * (bas l).1 x * d x) =
      bas.repr ⟨w, hw⟩ l * dotVec (bas l).1 d := by
    unfold dotVec; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  rw [this, hbas0 l, mul_zero]

/-- **Constructive Box-Polytope Extreme-Point Theorem (`exists_box_polytope_extreme_point`):**
For any finite rational linear system `A : Fin r → Fin m → ℚ`, `b : Fin r → ℚ`, linear objective
`c : Fin m → ℚ`, and feasible point `x₀ ∈ [0, 1]^m ∩ {x | A x ≥ b}`, there exists an extreme
point `xStar` that is feasible, satisfies `dotVec c xStar ≤ dotVec c x₀`, and has full-rank active
rows `Submodule.span ℚ (activeBoxRows A b xStar) = ⊤`. -/
theorem exists_box_polytope_extreme_point {m r : Nat} (A : Fin r → Fin m → ℚ) (b : Fin r → ℚ)
    (c : Fin m → ℚ) {x₀ : Fin m → ℚ} (hfeas₀ : IsBoxPolyFeasible A b x₀) :
    ∃ x : Fin m → ℚ,
      IsBoxPolyFeasible A b x ∧
      dotVec c x ≤ dotVec c x₀ ∧
      Submodule.span ℚ (activeBoxRows A b x) = ⊤ := by
  classical
  let R := m + m + r
  let A' : Fin R → Fin m → ℚ := augBoxRow A
  let b' : Fin R → ℚ := augBoxRhs b
  let W : (Fin m → ℚ) → Submodule ℚ (Fin m → ℚ) := fun x =>
    Submodule.span ℚ {v | ∃ j : Fin R, dotVec (A' j) x = b' j ∧ v = A' j}
  have hdom : Module.finrank ℚ (Fin m → ℚ) = m := by
    rw [Module.finrank_pi (R := ℚ), Fintype.card_fin]
  suffices hstep : ∀ (fuel : Nat) (x : Fin m → ℚ),
      (∀ j : Fin R, b' j ≤ dotVec (A' j) x) → m - Module.finrank ℚ (W x) ≤ fuel →
      ∃ xStar : Fin m → ℚ,
        (∀ j : Fin R, b' j ≤ dotVec (A' j) xStar) ∧ dotVec c xStar ≤ dotVec c x ∧ W xStar = ⊤ by
    obtain ⟨xStar, haugS, hcostS, htopS⟩ := hstep m x₀
      ((isBoxPolyFeasible_iff_aug A b x₀).mp hfeas₀) (Nat.sub_le _ _)
    refine ⟨xStar, (isBoxPolyFeasible_iff_aug A b xStar).mpr haugS, hcostS, ?_⟩
    rwa [← span_augActive_eq_span_activeBoxRows A b xStar]
  intro fuel
  induction fuel with
  | zero =>
      intro x hx hfuel
      have hfr_le : Module.finrank ℚ (W x) ≤ m := (Submodule.finrank_le (W x)).trans_eq hdom
      have hfr_eq : Module.finrank ℚ (W x) = m := by omega
      exact ⟨x, hx, le_rfl, Submodule.eq_top_of_finrank_eq (hfr_eq.trans hdom.symm)⟩
  | succ fuel ih =>
      intro x hx hfuel
      by_cases htop : W x = ⊤
      · exact ⟨x, hx, le_rfl, htop⟩
      · obtain ⟨d, hd_ne, hd_orth⟩ := exists_nonzero_orthog_of_ne_top htop
        let d' : Fin m → ℚ := if dotVec c d ≤ 0 then d else -d
        have hd'_ne : d' ≠ 0 := by
          dsimp [d']; split_ifs
          · exact hd_ne
          · exact neg_ne_zero.mpr hd_ne
        have hd'_cost : dotVec c d' ≤ 0 := by
          dsimp [d']; split_ifs with hc
          · exact hc
          · rw [dotVec_neg_right]; linarith
        have hd'_orth : ∀ w ∈ W x, dotVec w d' = 0 := fun w hw => by
          dsimp [d']; split_ifs
          · exact hd_orth w hw
          · rw [dotVec_neg_right, hd_orth w hw, neg_zero]
        have hex_coord : ∃ e₀ : Fin m, d' e₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hd'_ne (funext hall)
        obtain ⟨e₀, he₀⟩ := hex_coord
        let J_neg : Finset (Fin R) := Finset.univ.filter fun j : Fin R => dotVec (A' j) d' < 0
        have hJ_ne : J_neg.Nonempty := by
          rcases lt_or_gt_of_ne he₀ with hlt | hgt
          · refine ⟨⟨e₀.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            dsimp [A', augBoxRow]; simp [e₀.2, hlt]
          · refine ⟨⟨m + e₀.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            dsimp [A', augBoxRow]
            have hn1 : ¬(m + e₀.1 < m) := by omega
            have h2 : m + e₀.1 < m + m := by omega
            simp only [hn1, h2, ↓reduceDIte]
            have hidx : (⟨m + e₀.1 - m, by omega⟩ : Fin m) = e₀ := Fin.ext (by dsimp; omega)
            rw [hidx]
            have hneg := dotVec_smul_left (-1 : ℚ) (Pi.single e₀ (1 : ℚ)) d'
            simp only [neg_smul, one_smul, dotVec_single_one] at hneg
            rw [hneg]; linarith
        let ratio : Fin R → ℚ := fun j => (dotVec (A' j) x - b' j) / (-dotVec (A' j) d')
        obtain ⟨jStar, hjS_mem, hjS_min⟩ := Finset.exists_min_image J_neg ratio hJ_ne
        have hjS_neg : dotVec (A' jStar) d' < 0 := (Finset.mem_filter.mp hjS_mem).2
        have hjS_not_tight : dotVec (A' jStar) x ≠ b' jStar := fun ht => by
          have := hd'_orth (A' jStar) (Submodule.subset_span ⟨jStar, ht, rfl⟩); linarith
        have hjS_slack_pos : 0 < dotVec (A' jStar) x - b' jStar :=
          sub_pos.mpr (lt_of_le_of_ne (hx jStar) (Ne.symm hjS_not_tight))
        let t : ℚ := ratio jStar
        have ht_pos : 0 < t := div_pos hjS_slack_pos (neg_pos.mpr hjS_neg)
        let x' : Fin m → ℚ := x + t • d'
        have hx'_feas : ∀ j : Fin R, b' j ≤ dotVec (A' j) x' := fun j => by
          dsimp [x']; rw [dotVec_add_right, dotVec_smul_right]
          by_cases hneg : dotVec (A' j) d' < 0
          · have hj_mem : j ∈ J_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩
            have hmul : t * (-dotVec (A' j) d') ≤ dotVec (A' j) x - b' j :=
              (le_div_iff₀ (neg_pos.mpr hneg)).mp (hjS_min j hj_mem)
            linarith
          · have hprod : 0 ≤ t * dotVec (A' j) d' := mul_nonneg (le_of_lt ht_pos) (not_lt.mp hneg)
            linarith [hx j]
        have hx'_cost : dotVec c x' ≤ dotVec c x := by
          dsimp [x']; rw [dotVec_add_right, dotVec_smul_right]
          linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hd'_cost]
        have hW_le : W x ≤ W x' := by
          rw [Submodule.span_le]; rintro v ⟨j, htj, rfl⟩
          have hd0 : dotVec (A' j) d' = 0 := hd'_orth (A' j) (Submodule.subset_span ⟨j, htj, rfl⟩)
          refine Submodule.subset_span ⟨j, ?_, rfl⟩
          dsimp [x']; rw [dotVec_add_right, dotVec_smul_right, htj, hd0, mul_zero, add_zero]
        have hjS_in_Wx' : A' jStar ∈ W x' := by
          refine Submodule.subset_span ⟨jStar, ?_, rfl⟩
          dsimp [x']; rw [dotVec_add_right, dotVec_smul_right]
          have hcalc : t * dotVec (A' jStar) d' = -(dotVec (A' jStar) x - b' jStar) := by
            dsimp [t, ratio]
            rw [div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ (ne_of_lt hjS_neg)]
          linarith
        have hjS_not_Wx : A' jStar ∉ W x := fun hmem => by
          have := hd'_orth (A' jStar) hmem; linarith
        have hW_lt : W x < W x' := lt_of_le_of_ne hW_le fun heq => hjS_not_Wx (heq ▸ hjS_in_Wx')
        have hfr_lt : Module.finrank ℚ (W x) < Module.finrank ℚ (W x') :=
          Submodule.finrank_lt_finrank_of_lt hW_lt
        have hfr_le' : Module.finrank ℚ (W x') ≤ m := (Submodule.finrank_le (W x')).trans_eq hdom
        obtain ⟨xStar, hxS_feas, hxS_cost, hxS_top⟩ := ih x' hx'_feas (by omega)
        exact ⟨xStar, hxS_feas, hxS_cost.trans hx'_cost, hxS_top⟩

/-- Root-complement normalization `normRoot v₀ S`: replaces `S` with `univ \ S` whenever `v₀ ∈ S`. -/
def normRoot {n : Nat} (v₀ : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if v₀ ∈ S then Finset.univ \ S else S

/-- `cutRowVec` is invariant under `normRoot v₀`. -/
@[simp] theorem cutRowVec_normRoot {n m : Nat} (G : UndirEdgeSet n m) (v₀ : Fin n)
    (S : Finset (Fin n)) :
    cutRowVec G (normRoot v₀ S) = cutRowVec G S := by
  unfold normRoot; split_ifs
  · exact cutRowVec_compl G S
  · rfl

/-- **Root-Normalized Linearly Independent Laminar Cut Bound (`laminar_li_cuts_card_le_two_n_sub_three`):**
Every laminar family `ℒ` of cuts on `n ≥ 2` vertices whose characteristic vectors `cutRowVec G S`
are `ℚ`-linearly independent satisfies `ℒ.card ≤ 2 * n - 3`. -/
theorem laminar_li_cuts_card_le_two_n_sub_three {n m : Nat} (hn : 2 ≤ n) (G : UndirEdgeSet n m)
    {ℒ : Finset (Finset (Fin n))} (hlam : ST17LaminarBlossomIsolationCore.IsLaminar ℒ)
    (hli : LinearIndependent ℚ (fun S : ℒ => cutRowVec G S.1)) :
    ℒ.card ≤ 2 * n - 3 := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩
  have hprop : ∀ S ∈ ℒ, S.Nonempty ∧ S ≠ Finset.univ := fun S hS => by
    have hnz : cutRowVec G S ≠ 0 := hli.ne_zero ⟨S, hS⟩
    exact ⟨Finset.nonempty_iff_ne_empty.mpr fun he => hnz (he ▸ cutRowVec_empty G),
      fun hu => hnz (hu ▸ cutRowVec_univ G)⟩
  have hinj : Set.InjOn (normRoot v₀) (ℒ : Set (Finset (Fin n))) := fun A hA B hB heq => by
    have hvec : cutRowVec G A = cutRowVec G B := by
      rw [← cutRowVec_normRoot G v₀ A, ← cutRowVec_normRoot G v₀ B, heq]
    exact congrArg Subtype.val (hli.injective hvec : (⟨A, hA⟩ : ℒ) = ⟨B, hB⟩)
  let ℒ' := ℒ.image (normRoot v₀)
  have hcard : ℒ'.card = ℒ.card := Finset.card_image_of_injOn hinj
  have hne' : ∀ S' ∈ ℒ', S'.Nonempty ∧ v₀ ∉ S' := fun S' hS' => by
    rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
    unfold normRoot; split_ifs with hv
    · refine ⟨?_, fun h => (Finset.mem_sdiff.mp h).2 hv⟩
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply (hprop S hS).2
      exact Finset.eq_univ_of_forall fun u => by
        by_contra hu
        have : u ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        rw [hemp] at this; exact Finset.notMem_empty u this
    · exact ⟨(hprop S hS).1, hv⟩
  let Cross4 (X Y : Finset (Fin n)) : Prop :=
    (X ∩ Y).Nonempty ∧ (X \ Y).Nonempty ∧ (Y \ X).Nonempty ∧ (Finset.univ \ (X ∪ Y)).Nonempty
  have hlam' : ST17LaminarBlossomIsolationCore.IsLaminar ℒ' := fun A' hA' B' hB' => by
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    have hnc : ¬Cross4 A B := by
      rcases hlam A hA B hB with hsub | hsub | hdisj
      · rintro ⟨_, ⟨x, hx⟩, _, _⟩
        exact (Finset.mem_sdiff.mp hx).2 (hsub (Finset.mem_sdiff.mp hx).1)
      · rintro ⟨_, _, ⟨x, hx⟩, _⟩
        exact (Finset.mem_sdiff.mp hx).2 (hsub (Finset.mem_sdiff.mp hx).1)
      · rintro ⟨⟨x, hx⟩, _, _, _⟩
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
    have hcross_compl_left : ∀ X Y : Finset (Fin n),
        Cross4 (Finset.univ \ X) Y → Cross4 X Y := by
      rintro X Y ⟨⟨z3, hz3⟩, ⟨z4, hz4⟩, ⟨z1, hz1⟩, ⟨z2, hz2⟩⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases Finset.mem_sdiff.mp hz1 with ⟨hzY, hzn⟩
        have hzX : z1 ∈ X := by
          by_contra hzx; exact hzn (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z1, hzx⟩)
        exact ⟨z1, Finset.mem_inter.mpr ⟨hzX, hzY⟩⟩
      · rcases Finset.mem_sdiff.mp hz2 with ⟨_, hzn⟩
        have hzX : z2 ∈ X := by
          by_contra hzx
          exact hzn (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z2, hzx⟩))
        exact ⟨z2, Finset.mem_sdiff.mpr ⟨hzX, fun hzy => hzn (Finset.mem_union_right _ hzy)⟩⟩
      · rcases Finset.mem_inter.mp hz3 with ⟨hzc, hzY⟩
        exact ⟨z3, Finset.mem_sdiff.mpr ⟨hzY, (Finset.mem_sdiff.mp hzc).2⟩⟩
      · rcases Finset.mem_sdiff.mp hz4 with ⟨hzc, hznY⟩
        refine ⟨z4, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z4, fun hun => ?_⟩⟩
        rcases Finset.mem_union.mp hun with hzX | hzY
        · exact (Finset.mem_sdiff.mp hzc).2 hzX
        · exact hznY hzY
    have hcross_symm : ∀ X Y : Finset (Fin n), Cross4 X Y → Cross4 Y X :=
      fun X Y ⟨h1, h2, h3, h4⟩ =>
        ⟨by simpa [Finset.inter_comm] using h1, h3, h2, by simpa [Finset.union_comm] using h4⟩
    have hnorm_left : ∀ X Y : Finset (Fin n), Cross4 (normRoot v₀ X) Y → Cross4 X Y :=
      fun X Y hcX => by
        unfold normRoot at hcX; split_ifs at hcX
        · exact hcross_compl_left X Y hcX
        · exact hcX
    have hnc' : ¬Cross4 (normRoot v₀ A) (normRoot v₀ B) := fun hc' =>
      hnc (hcross_symm _ _ (hnorm_left B A (hcross_symm _ _ (hnorm_left A _ hc'))))
    have hvA : v₀ ∉ normRoot v₀ A := (hne' _ (Finset.mem_image_of_mem _ hA)).2
    have hvB : v₀ ∉ normRoot v₀ B := (hne' _ (Finset.mem_image_of_mem _ hB)).2
    by_cases hsub1 : normRoot v₀ A ⊆ normRoot v₀ B
    · exact Or.inl hsub1
    · by_cases hsub2 : normRoot v₀ B ⊆ normRoot v₀ A
      · exact Or.inr (Or.inl hsub2)
      · right; right; by_contra hndisj; rw [Finset.not_disjoint_iff] at hndisj
        obtain ⟨z1, hz1A, hz1B⟩ := hndisj
        obtain ⟨z2, hz2A, hz2B⟩ := Finset.not_subset.mp hsub1
        obtain ⟨z3, hz3B, hz3A⟩ := Finset.not_subset.mp hsub2
        exact hnc' ⟨⟨z1, Finset.mem_inter.mpr ⟨hz1A, hz1B⟩⟩,
          ⟨z2, Finset.mem_sdiff.mpr ⟨hz2A, hz2B⟩⟩,
          ⟨z3, Finset.mem_sdiff.mpr ⟨hz3B, hz3A⟩⟩,
          ⟨v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, fun hu =>
            (Finset.mem_union.mp hu).elim hvA hvB⟩⟩⟩
  rw [← hcard]
  exact laminar_rootNormalized_card_le hn v₀ hlam' hne'

/-- Handshaking identity on `UndirEdgeSet n m`: summing singleton cut sums `∑_{v : Fin n} cutSum G {v} x`
equals `2 * ∑_{e : Fin m} x e`. -/
theorem sum_singleton_cutSum_eq_two_mul {n m : Nat} (G : UndirEdgeSet n m) (x : Fin m → ℚ) :
    (∑ v : Fin n, cutSum G {v} x) = 2 * ∑ e : Fin m, x e := by
  unfold cutSum; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  let u := (G.endpoints e).1; let w := (G.endpoints e).2
  have hne : u ≠ w := G.no_loops e
  have hpt : ∀ v : Fin n,
      (if edgeCrossesSet G {v} e then x e else 0) =
      if (v = u ∨ v = w) then x e else 0 := fun v => by
    rw [edgeCrossesSet_singleton]; dsimp only [edgeIncidentVert]; simp only [decide_eq_true_eq]
    have hiff : ((G.endpoints e).1 = v ∨ (G.endpoints e).2 = v) ↔ (v = u ∨ v = w) :=
      ⟨fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm),
       fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩
    simp only [hiff]
  simp only [hpt, ← Finset.sum_filter, Finset.sum_const]
  have hfilt : (Finset.univ.filter fun v : Fin n => v = u ∨ v = w) = {u, w} := by ext v; simp
  rw [hfilt, Finset.card_pair hne]; simp [two_mul]


/-!
## Section 7: Reusable Sipser `L = 3k + 3` `3-SAT → DirHamPath` Core
-/

/-- Directed `(s, t)`-Hamiltonian path in a Boolean digraph `adjB : Fin N → Fin N → Bool`:
a vertex bijection `p : Fin N ≃ Fin N` starting at `s`, ending at `t`, and following directed arcs
at every consecutive step. -/
def HasDirHamPath {N : Nat} (hN : 0 < N) (adjB : Fin N → Fin N → Bool) (s t : Fin N) : Prop :=
  ∃ p : Fin N ≃ Fin N,
    p ⟨0, hN⟩ = s ∧
    p ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = t ∧
    ∀ (r : Nat) (hr : r + 1 < N), adjB (p ⟨r, Nat.lt_of_succ_lt hr⟩) (p ⟨r + 1, hr⟩) = true

/-- Test whether literal `l` appears among the three slots of `c : Clause3 n`. -/
def clauseHasLit {n : Nat} (c : GJ78StrongNP.Clause3 n) (l : GJ78StrongNP.Lit3 n) : Bool :=
  (c.l1 == l) || (c.l2 == l) || (c.l3 == l)

/-- `evalClause3 a c = true` iff `c` contains a literal `l` with `a l.var = l.pos`. -/
theorem evalClause3_iff_exists_clauseHasLit {n : Nat} (a : Fin n → Bool)
    (c : GJ78StrongNP.Clause3 n) :
    GJ78StrongNP.evalClause3 a c = true ↔
      ∃ l : GJ78StrongNP.Lit3 n, clauseHasLit c l = true ∧ a l.var = l.pos := by
  rw [GJ78StrongNP.evalClause3_eq_true_iff]
  simp only [GJ78StrongNP.evalLit3_eq_true_iff, clauseHasLit, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h1 | h2 | h3)
    · exact ⟨c.l1, Or.inl (Or.inl rfl), h1⟩
    · exact ⟨c.l2, Or.inl (Or.inr rfl), h2⟩
    · exact ⟨c.l3, Or.inr rfl, h3⟩
  · rintro ⟨l, ((rfl | rfl) | rfl), hl⟩
    · exact Or.inl hl
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hl)

/-- Vertex count `N = 2 + n * (3 * k + 3) + k` of the separator-buffered Sipser directed
Hamiltonian-path gadget for `φ`. -/
def sipserNumVerts (φ : GJ78StrongNP.Formula3SAT) : Nat :=
  2 + φ.numVars * (3 * φ.clauses.length + 3) + φ.clauses.length

/-- Source vertex `s = 0` of the Sipser digraph. -/
def sipserSource (φ : GJ78StrongNP.Formula3SAT) : Fin (sipserNumVerts φ) :=
  ⟨0, by unfold sipserNumVerts; omega⟩

/-- Sink vertex `t = 1` of the Sipser digraph. -/
def sipserSink (φ : GJ78StrongNP.Formula3SAT) : Fin (sipserNumVerts φ) :=
  ⟨1, by unfold sipserNumVerts; omega⟩

/-- Variable-row vertex `P(i, r)` (`0 ≤ r < 3 * k + 3`) of the Sipser digraph. -/
def sipserRowV (φ : GJ78StrongNP.Formula3SAT) (i : Fin φ.numVars) (r : Nat)
    (hr : r < 3 * φ.clauses.length + 3) : Fin (sipserNumVerts φ) :=
  ⟨2 + i.1 * (3 * φ.clauses.length + 3) + r, by
    unfold sipserNumVerts
    have h1 : (i.1 + 1) * (3 * φ.clauses.length + 3) ≤
        φ.numVars * (3 * φ.clauses.length + 3) := Nat.mul_le_mul_right _ i.2
    nlinarith⟩

/-- Clause vertex `C(j)` (`j : Fin k`) of the Sipser digraph. -/
def sipserClsV (φ : GJ78StrongNP.Formula3SAT) (j : Fin φ.clauses.length) :
    Fin (sipserNumVerts φ) :=
  ⟨2 + φ.numVars * (3 * φ.clauses.length + 3) + j.1, by
    have := j.2; unfold sipserNumVerts; omega⟩

/-- Injectivity of `sipserRowV φ`. -/
theorem sipserRowV_inj {φ : GJ78StrongNP.Formula3SAT} {i₁ i₂ : Fin φ.numVars} {r₁ r₂ : Nat}
    {h₁ : r₁ < 3 * φ.clauses.length + 3} {h₂ : r₂ < 3 * φ.clauses.length + 3}
    (heq : sipserRowV φ i₁ r₁ h₁ = sipserRowV φ i₂ r₂ h₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have hv : 2 + i₁.1 * (3 * φ.clauses.length + 3) + r₁ =
      2 + i₂.1 * (3 * φ.clauses.length + 3) + r₂ := congrArg Fin.val heq
  have hi : i₁.1 = i₂.1 := by nlinarith
  exact ⟨Fin.ext hi, by rw [hi] at hv; omega⟩

/-- Propositional directed-arc relation of the Sipser `L = 3 * k + 3` gadget. -/
def sipserAdjProp (φ : GJ78StrongNP.Formula3SAT)
    (u w : Fin (sipserNumVerts φ)) : Prop :=
  let n := φ.numVars
  let k := φ.clauses.length
  (n = 0 ∧ u = sipserSource φ ∧ w = sipserSink φ) ∨
  (∃ h0 : 0 < n, u = sipserSource φ ∧
    (w = sipserRowV φ ⟨0, h0⟩ 0 (by omega) ∨
     w = sipserRowV φ ⟨0, h0⟩ (3 * k + 2) (by omega))) ∨
  (∃ h0 : 0 < n, w = sipserSink φ ∧
    (u = sipserRowV φ ⟨n - 1, by omega⟩ 0 (by omega) ∨
     u = sipserRowV φ ⟨n - 1, by omega⟩ (3 * k + 2) (by omega))) ∨
  (∃ (i : Fin n) (hi : i.1 + 1 < n),
    (u = sipserRowV φ i 0 (by omega) ∨
     u = sipserRowV φ i (3 * k + 2) (by omega)) ∧
    (w = sipserRowV φ ⟨i.1 + 1, hi⟩ 0 (by omega) ∨
     w = sipserRowV φ ⟨i.1 + 1, hi⟩ (3 * k + 2) (by omega))) ∨
  (∃ (i : Fin n) (r : Fin (3 * k + 2)),
    (u = sipserRowV φ i r.1 (by omega) ∧ w = sipserRowV φ i (r.1 + 1) (by omega)) ∨
    (u = sipserRowV φ i (r.1 + 1) (by omega) ∧ w = sipserRowV φ i r.1 (by omega))) ∨
  (∃ (i : Fin n) (j : Fin k),
    (clauseHasLit (φ.clauses.get j) ⟨i, true⟩ = true ∧
      ((u = sipserRowV φ i (3 * j.1 + 2) (by omega) ∧ w = sipserClsV φ j) ∨
       (u = sipserClsV φ j ∧ w = sipserRowV φ i (3 * j.1 + 3) (by omega)))) ∨
    (clauseHasLit (φ.clauses.get j) ⟨i, false⟩ = true ∧
      ((u = sipserRowV φ i (3 * j.1 + 3) (by omega) ∧ w = sipserClsV φ j) ∨
       (u = sipserClsV φ j ∧ w = sipserRowV φ i (3 * j.1 + 2) (by omega)))))

/-- Decidable instance for `sipserAdjProp φ u w`. -/
instance instDecidableSipserAdjProp (φ : GJ78StrongNP.Formula3SAT)
    (u w : Fin (sipserNumVerts φ)) : Decidable (sipserAdjProp φ u w) := by
  unfold sipserAdjProp; infer_instance

/-- Computable Boolean adjacency predicate for the Sipser digraph. -/
def sipserAdjBool (φ : GJ78StrongNP.Formula3SAT)
    (u w : Fin (sipserNumVerts φ)) : Bool :=
  decide (sipserAdjProp φ u w)

/-- Source `sipserSource φ` has in-degree `0` and sink `sipserSink φ` has out-degree `0`. -/
theorem sipser_source_sink_deg (φ : GJ78StrongNP.Formula3SAT) :
    (∀ u, sipserAdjBool φ u (sipserSource φ) = false) ∧
    (∀ w, sipserAdjBool φ (sipserSink φ) w = false) := by
  have hval_ne : ∀ (v : Fin (sipserNumVerts φ)),
      (∃ i r hr, v = sipserRowV φ i r hr) ∨ (∃ j, v = sipserClsV φ j) →
      v ≠ sipserSource φ ∧ v ≠ sipserSink φ := by
    intro v hv
    rcases hv with ⟨i, r, hr, rfl⟩ | ⟨j, rfl⟩ <;> refine ⟨?_, ?_⟩ <;>
      (intro h; have := congrArg Fin.val h;
       dsimp [sipserRowV, sipserClsV, sipserSource, sipserSink] at this; omega)
  refine ⟨fun u => ?_, fun w => ?_⟩
  · rw [Bool.eq_false_iff]; intro h
    simp only [sipserAdjBool, decide_eq_true_eq] at h
    rcases h with ⟨_, _, hw⟩ | ⟨h0, _, (hw | hw)⟩ | ⟨_, hw, _⟩ |
      ⟨i, hi, _, (hw | hw)⟩ | ⟨i, r, (⟨_, hw⟩ | ⟨_, hw⟩)⟩ |
      ⟨i, j, (⟨_, (⟨_, hw⟩ | ⟨_, hw⟩)⟩ | ⟨_, (⟨_, hw⟩ | ⟨_, hw⟩)⟩)⟩
    · have := congrArg Fin.val hw; dsimp [sipserSource, sipserSink] at this; omega
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hw⟩)).1 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hw⟩)).1 rfl
    · have := congrArg Fin.val hw; dsimp [sipserSource, sipserSink] at this; omega
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hw⟩)).1 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hw⟩)).1 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hw⟩)).1 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hw⟩)).1 rfl
    · exact (hval_ne _ (Or.inr ⟨_, hw⟩)).1 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hw⟩)).1 rfl
    · exact (hval_ne _ (Or.inr ⟨_, hw⟩)).1 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hw⟩)).1 rfl
  · rw [Bool.eq_false_iff]; intro h
    simp only [sipserAdjBool, decide_eq_true_eq] at h
    rcases h with ⟨_, hu, _⟩ | ⟨_, hu, _⟩ | ⟨h0, _, (hu | hu)⟩ |
      ⟨i, hi, (hu | hu), _⟩ | ⟨i, r, (⟨hu, _⟩ | ⟨hu, _⟩)⟩ |
      ⟨i, j, (⟨_, (⟨hu, _⟩ | ⟨hu, _⟩)⟩ | ⟨_, (⟨hu, _⟩ | ⟨hu, _⟩)⟩)⟩
    · have := congrArg Fin.val hu; dsimp [sipserSource, sipserSink] at this; omega
    · have := congrArg Fin.val hu; dsimp [sipserSource, sipserSink] at this; omega
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hu⟩)).2 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hu⟩)).2 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hu⟩)).2 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hu⟩)).2 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hu⟩)).2 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hu⟩)).2 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hu⟩)).2 rfl
    · exact (hval_ne _ (Or.inr ⟨_, hu⟩)).2 rfl
    · exact (hval_ne _ (Or.inl ⟨_, _, _, hu⟩)).2 rfl
    · exact (hval_ne _ (Or.inr ⟨_, hu⟩)).2 rfl

/-- Concatenation rule for `List.IsChain` across two non-empty lists linked at `getLast`/`head`. -/
theorem isChain_append_link {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) (hc₁ : l₁.IsChain R) (hc₂ : l₂.IsChain R)
    (hlink : R (l₁.getLast h₁) (l₂.head h₂)) : (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => exact False.elim (h₁ rfl)
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases l₂ with
          | nil => exact False.elim (h₂ rfl)
          | cons b bs => exact List.isChain_cons_cons.mpr ⟨hlink, hc₂⟩
      | cons a' as =>
          exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hc₁).1,
            ih (List.cons_ne_nil a' as) (List.isChain_cons_cons.mp hc₁).2 hlink⟩

/-- Reversal rule for `List.IsChain`: reversing a `flip R`-chain produces an `R`-chain. -/
theorem isChain_reverse_flip {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.IsChain (fun x y => R y x) → l.reverse.IsChain R
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, hc => by
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hc
      have hrev := isChain_reverse_flip hrest
      rw [List.reverse_cons]
      have hne : (b :: rest).reverse ≠ [] := by simp
      have hlast : ((b :: rest).reverse).getLast hne = b := by simp
      refine isChain_append_link hne (List.cons_ne_nil a []) hrev (List.IsChain.singleton a) ?_
      simpa [hlast] using hab

/-- Right-to-left suffix of unoriented variable row `i` in Sipser's gadget (`d` remaining clause
blocks), inserting `sipserClsV φ m` whenever `owner m = i`. -/
def sipserRowSuf (φ : GJ78StrongNP.Formula3SAT)
    (owner : Fin φ.clauses.length → Fin φ.numVars) (i : Fin φ.numVars) :
    ∀ (d : Nat), d ≤ φ.clauses.length → List (Fin (sipserNumVerts φ))
  | 0, _ =>
      let k := φ.clauses.length
      [sipserRowV φ i (3 * k) (by omega),
       sipserRowV φ i (3 * k + 1) (by omega),
       sipserRowV φ i (3 * k + 2) (by omega)]
  | d + 1, hd =>
      let k := φ.clauses.length
      let m := k - 1 - d
      have hm : m < k := by omega
      let rest := sipserRowSuf φ owner i d (by omega)
      sipserRowV φ i (3 * m) (by omega) ::
      sipserRowV φ i (3 * m + 1) (by omega) ::
      sipserRowV φ i (3 * m + 2) (by omega) ::
      if owner ⟨m, hm⟩ = i then sipserClsV φ ⟨m, hm⟩ :: rest else rest

/-- Right-to-left suffix of oriented variable rows concatenated with `[sipserSink φ]`. -/
def sipserRowsSuf (φ : GJ78StrongNP.Formula3SAT)
    (oriRow : Fin φ.numVars → List (Fin (sipserNumVerts φ))) :
    ∀ (d : Nat), d ≤ φ.numVars → List (Fin (sipserNumVerts φ))
  | 0, _ => [sipserSink φ]
  | d + 1, hd => oriRow ⟨φ.numVars - 1 - d, by omega⟩ ++ sipserRowsSuf φ oriRow d (by omega)

/-- **Exact Correctness of Sipser's `3-SAT → DirHamPath` (`satisfiable3SAT_iff_sipserDirHamPath`):**
`φ` is satisfiable if and only if `(sipserAdjBool φ)` admits a directed Hamiltonian path from
`sipserSource φ` to `sipserSink φ`. -/
theorem satisfiable3SAT_iff_sipserDirHamPath (φ : GJ78StrongNP.Formula3SAT) :
    GJ78StrongNP.Satisfiable3SAT φ ↔
      HasDirHamPath (by unfold sipserNumVerts; omega) (sipserAdjBool φ)
        (sipserSource φ) (sipserSink φ) := by
  let n := φ.numVars
  let k := φ.clauses.length
  let N := sipserNumVerts φ
  have hN : 0 < N := by unfold N sipserNumVerts; omega
  constructor
  · -- Completeness: orient each variable row by `a i` and detour into owned clause vertices.
    rintro ⟨a, ha⟩
    by_cases hn0 : φ.numVars = 0
    · have hk0 : φ.clauses.length = 0 := by
        cases hcl : φ.clauses with
        | nil => rfl
        | cons c _ => have := c.l1.var.2; omega
      have hN2 : sipserNumVerts φ = 2 := by
        unfold sipserNumVerts; rw [hk0]; simp [hn0]
      refine ⟨Equiv.refl (Fin (sipserNumVerts φ)), Fin.ext rfl,
        Fin.ext (by change sipserNumVerts φ - 1 = 1; omega), fun r hr => ?_⟩
      change r + 1 < sipserNumVerts φ at hr
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [sipserAdjBool, decide_eq_true_eq]
      exact Or.inl ⟨hn0, Fin.ext rfl, Fin.ext rfl⟩
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hex_lit : ∀ j : Fin k, ∃ l : GJ78StrongNP.Lit3 n,
          clauseHasLit (φ.clauses.get j) l = true ∧ a l.var = l.pos := fun j =>
        (evalClause3_iff_exists_clauseHasLit a (φ.clauses.get j)).mp (ha _ (List.get_mem _ j))
      choose chLit hchHas hchSat using hex_lit
      let owner (j : Fin k) : Fin n := (chLit j).var
      let dirRel (b : Bool) (u w : Fin N) : Prop :=
        if b then sipserAdjProp φ u w else sipserAdjProp φ w u
      have hintra_dir : ∀ (b : Bool) (i : Fin n) (r : Nat) (hr : r + 1 < 3 * k + 3),
          dirRel b (sipserRowV φ i r (by omega)) (sipserRowV φ i (r + 1) hr) := by
        intro b i r hr
        cases b <;> dsimp [dirRel]
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ⟨r, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ⟨r, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩))))
      have hrow_props : ∀ (i : Fin n) (d : Nat) (hd : d ≤ k),
          ∃ hne : sipserRowSuf φ owner i d hd ≠ [],
            (sipserRowSuf φ owner i d hd).head hne = sipserRowV φ i (3 * (k - d)) (by omega) ∧
            (sipserRowSuf φ owner i d hd).getLast hne = sipserRowV φ i (3 * k + 2) (by omega) ∧
            (sipserRowSuf φ owner i d hd).IsChain (dirRel (a i)) ∧
            (sipserRowSuf φ owner i d hd).length = 3 * d + 3 +
              (Finset.univ.filter fun j : Fin k => k - d ≤ j.1 ∧ owner j = i).card ∧
            (∀ r (hr : r < 3 * k + 3), 3 * (k - d) ≤ r →
              sipserRowV φ i r hr ∈ sipserRowSuf φ owner i d hd) ∧
            (∀ j : Fin k, k - d ≤ j.1 → owner j = i →
              sipserClsV φ j ∈ sipserRowSuf φ owner i d hd) := by
        intro i d
        induction d with
        | zero =>
            intro hd
            refine ⟨by simp [sipserRowSuf], ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [sipserRowSuf, k]
            · simp [sipserRowSuf, k]
            · simp only [sipserRowSuf, List.isChain_cons_cons, List.IsChain.singleton, and_true]
              exact ⟨hintra_dir (a i) i (3 * k) (by omega),
                hintra_dir (a i) i (3 * k + 1) (by omega)⟩
            · have hcard0 : (Finset.univ.filter fun j : Fin k => k - 0 ≤ j.1 ∧ owner j = i).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro j _; have := j.2; omega
              rw [hcard0]; simp [sipserRowSuf]
            · intro r hr hge
              simp only [sipserRowSuf, List.mem_cons, List.not_mem_nil, or_false]
              have hr_cases : r = 3 * φ.clauses.length ∨ r = 3 * φ.clauses.length + 1 ∨
                  r = 3 * φ.clauses.length + 2 := by dsimp [k] at hr hge; omega
              rcases hr_cases with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · intro j hj _; exfalso; have := j.2; omega
        | succ d ih =>
            intro hd
            obtain ⟨hne0, hhead0, hlast0, hch0, hlen0, hmemR0, hmemC0⟩ := ih (by omega)
            let m := φ.clauses.length - 1 - d
            have hm : m < φ.clauses.length := by dsimp [k] at hd; omega
            have hkm : k - (d + 1) = m := by dsimp [k, m]; omega
            have hkd : k - d = m + 1 := by dsimp [k, m]; omega
            have hhead0' : (sipserRowSuf φ owner i d (by omega)).head hne0 =
                sipserRowV φ i (3 * m + 3) (by dsimp [m]; dsimp [k] at hd; omega) := by
              rw [hhead0]; exact Fin.ext (by dsimp [sipserRowV]; omega)
            refine ⟨by simp [sipserRowSuf], ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [sipserRowSuf, List.head_cons]
              exact Fin.ext (by dsimp [sipserRowV, m]; omega)
            · simp only [sipserRowSuf]
              split_ifs
              · simp [List.getLast_cons hne0, hlast0]
              · simp [List.getLast_cons hne0, hlast0]
            · dsimp only [sipserRowSuf]
              change List.IsChain (dirRel (a i))
                (sipserRowV φ i (3 * m) (by omega) ::
                 sipserRowV φ i (3 * m + 1) (by omega) ::
                 sipserRowV φ i (3 * m + 2) (by omega) ::
                 if owner ⟨m, hm⟩ = i then
                   sipserClsV φ ⟨m, hm⟩ :: sipserRowSuf φ owner i d (by omega)
                 else sipserRowSuf φ owner i d (by omega))
              have h01 := hintra_dir (a i) i (3 * m) (by dsimp [k]; omega)
              have h12 := hintra_dir (a i) i (3 * m + 1) (by dsimp [k]; omega)
              by_cases hown : owner ⟨m, hm⟩ = i
              · simp only [hown, ↓reduceIte, List.isChain_cons_cons]
                refine ⟨h01, h12, ?_, ?_⟩
                · have hhas := hchHas ⟨m, hm⟩
                  have hsat := hchSat ⟨m, hm⟩
                  have hvar : (chLit ⟨m, hm⟩).var = i := hown
                  have hlit_eq : chLit ⟨m, hm⟩ = ⟨i, a i⟩ := by
                    rcases cl : chLit ⟨m, hm⟩ with ⟨v, p⟩
                    rw [cl] at hvar hsat; dsimp at hvar hsat
                    subst hvar; subst hsat; rfl
                  rw [hlit_eq] at hhas
                  cases hai : a i <;> dsimp [dirRel] <;> rw [hai] at hhas
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, ⟨m, hm⟩,
                      Or.inr ⟨hhas, Or.inr ⟨rfl, rfl⟩⟩⟩))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, ⟨m, hm⟩,
                      Or.inl ⟨hhas, Or.inl ⟨rfl, rfl⟩⟩⟩))))
                · cases hrest_eq : sipserRowSuf φ owner i d (by omega) with
                  | nil => exact False.elim (hne0 hrest_eq)
                  | cons x xs =>
                      have hx : x = sipserRowV φ i (3 * m + 3) (by omega) := by
                        simpa [hrest_eq] using hhead0'
                      subst hx
                      rw [List.isChain_cons_cons]
                      refine ⟨?_, hrest_eq ▸ hch0⟩
                      have hhas := hchHas ⟨m, hm⟩
                      have hsat := hchSat ⟨m, hm⟩
                      have hvar : (chLit ⟨m, hm⟩).var = i := hown
                      have hlit_eq : chLit ⟨m, hm⟩ = ⟨i, a i⟩ := by
                        rcases cl : chLit ⟨m, hm⟩ with ⟨v, p⟩
                        rw [cl] at hvar hsat; dsimp at hvar hsat
                        subst hvar; subst hsat; rfl
                      rw [hlit_eq] at hhas
                      cases hai : a i <;> dsimp [dirRel] <;> rw [hai] at hhas
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, ⟨m, hm⟩,
                          Or.inr ⟨hhas, Or.inl ⟨rfl, rfl⟩⟩⟩))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, ⟨m, hm⟩,
                          Or.inl ⟨hhas, Or.inr ⟨rfl, rfl⟩⟩⟩))))
              · simp only [hown, ↓reduceIte, List.isChain_cons_cons]
                refine ⟨h01, h12, ?_⟩
                cases hrest_eq : sipserRowSuf φ owner i d (by omega) with
                | nil => exact False.elim (hne0 hrest_eq)
                | cons x xs =>
                    have hx : x = sipserRowV φ i (3 * m + 3) (by omega) := by
                      simpa [hrest_eq] using hhead0'
                    subst hx
                    exact List.isChain_cons_cons.mpr
                      ⟨hintra_dir (a i) i (3 * m + 2) (by dsimp [k]; omega), hrest_eq ▸ hch0⟩
            · have hfilt_split :
                  (Finset.univ.filter fun j : Fin k => k - (d + 1) ≤ j.1 ∧ owner j = i) =
                  if owner ⟨m, hm⟩ = i then
                    insert (⟨m, hm⟩ : Fin k)
                      (Finset.univ.filter fun j : Fin k => k - d ≤ j.1 ∧ owner j = i)
                  else
                    (Finset.univ.filter fun j : Fin k => k - d ≤ j.1 ∧ owner j = i) := by
                ext j
                split_ifs with hown
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  constructor
                  · rintro ⟨hj, ho⟩
                    by_cases hjm : j.1 = m
                    · exact Or.inl (Fin.ext hjm)
                    · exact Or.inr ⟨by omega, ho⟩
                  · rintro (rfl | ⟨hj, ho⟩)
                    · exact ⟨by dsimp; omega, hown⟩
                    · exact ⟨by omega, ho⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hj, ho⟩
                    have hne_m : j.1 ≠ m := fun heq => by
                      have hj_eq : j = ⟨m, hm⟩ := Fin.ext heq
                      exact hown (hj_eq ▸ ho)
                    exact ⟨by omega, ho⟩
                  · rintro ⟨hj, ho⟩; exact ⟨by omega, ho⟩
              have hnot_mem : (⟨m, hm⟩ : Fin k) ∉
                  Finset.univ.filter (fun j : Fin k => k - d ≤ j.1 ∧ owner j = i) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              change (sipserRowV φ i (3 * m) (by omega) ::
                sipserRowV φ i (3 * m + 1) (by omega) ::
                sipserRowV φ i (3 * m + 2) (by omega) ::
                if owner ⟨m, hm⟩ = i then
                  sipserClsV φ ⟨m, hm⟩ :: sipserRowSuf φ owner i d (by omega)
                else sipserRowSuf φ owner i d (by omega)).length = _
              split_ifs with hown
              · simp only [hfilt_split, hown, ↓reduceIte, List.length_cons, hlen0,
                  Finset.card_insert_of_notMem hnot_mem]
                omega
              · simp only [hfilt_split, hown, ↓reduceIte, List.length_cons, hlen0]
                omega
            · intro r hr hge
              change sipserRowV φ i r hr ∈
                sipserRowV φ i (3 * m) (by omega) ::
                sipserRowV φ i (3 * m + 1) (by omega) ::
                sipserRowV φ i (3 * m + 2) (by omega) ::
                if owner ⟨m, hm⟩ = i then
                  sipserClsV φ ⟨m, hm⟩ :: sipserRowSuf φ owner i d (by omega)
                else sipserRowSuf φ owner i d (by omega)
              by_cases hr3 : r < 3 * m + 3
              · have hrc : r = 3 * m ∨ r = 3 * m + 1 ∨ r = 3 * m + 2 := by omega
                rcases hrc with rfl | rfl | rfl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · have hmem0 := hmemR0 r hr (by omega)
                split_ifs
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem0)))
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ hmem0))
            · intro j hj hjo
              change sipserClsV φ j ∈
                sipserRowV φ i (3 * m) (by omega) ::
                sipserRowV φ i (3 * m + 1) (by omega) ::
                sipserRowV φ i (3 * m + 2) (by omega) ::
                if owner ⟨m, hm⟩ = i then
                  sipserClsV φ ⟨m, hm⟩ :: sipserRowSuf φ owner i d (by omega)
                else sipserRowSuf φ owner i d (by omega)
              by_cases hjm : j.1 = m
              · have hj_eq : j = ⟨m, hm⟩ := Fin.ext hjm
                subst hj_eq
                simp only [hjo, ↓reduceIte]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self))
              · have hmem0 := hmemC0 j (by omega) hjo
                split_ifs
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem0)))
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ hmem0))
      -- Orient each full variable row `sipserRowSuf φ owner i k (le_refl k)` according to `a i`.
      let oriRow (i : Fin n) : List (Fin N) :=
        if a i then sipserRowSuf φ owner i k (le_refl k)
        else (sipserRowSuf φ owner i k (le_refl k)).reverse
      have hori_props : ∀ i : Fin n,
          ∃ hne : oriRow i ≠ [],
            ((oriRow i).head hne = sipserRowV φ i 0 (by omega) ∨
             (oriRow i).head hne = sipserRowV φ i (3 * k + 2) (by omega)) ∧
            ((oriRow i).getLast hne = sipserRowV φ i 0 (by omega) ∨
             (oriRow i).getLast hne = sipserRowV φ i (3 * k + 2) (by omega)) ∧
            (oriRow i).IsChain (sipserAdjProp φ) ∧
            (oriRow i).length = 3 * k + 3 +
              (Finset.univ.filter fun j : Fin k => owner j = i).card ∧
            (∀ r (hr : r < 3 * k + 3), sipserRowV φ i r hr ∈ oriRow i) ∧
            (∀ j : Fin k, owner j = i → sipserClsV φ j ∈ oriRow i) := by
        intro i
        obtain ⟨hne0, hhead0, hlast0, hch0, hlen0, hmemR0, hmemC0⟩ := hrow_props i k (le_refl k)
        have hhead0' : (sipserRowSuf φ owner i k (le_refl k)).head hne0 =
            sipserRowV φ i 0 (by omega) := by
          simpa using hhead0
        cases hai : a i
        · refine ⟨by simp [oriRow, hai, hne0], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · right; simp [oriRow, hai, List.head_reverse, hlast0]
          · left; simp [oriRow, hai, List.getLast_reverse, hhead0']
          · simp only [oriRow, hai]; exact isChain_reverse_flip (by simpa [dirRel, hai] using hch0)
          · simp [oriRow, hai, hlen0]
          · intro r hr; simp [oriRow, hai, hmemR0 r hr (by omega)]
          · intro j hjo; simp [oriRow, hai, hmemC0 j (by omega) hjo]
        · refine ⟨by simp [oriRow, hai, hne0], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · left; simp [oriRow, hai, hhead0']
          · right; simp [oriRow, hai, hlast0]
          · simp only [oriRow, hai]; simpa [dirRel, hai] using hch0
          · simp [oriRow, hai, hlen0]
          · intro r hr; simp [oriRow, hai, hmemR0 r hr (by omega)]
          · intro j hjo; simp [oriRow, hai, hmemC0 j (by omega) hjo]
      -- Concatenate `oriRow 0 ++ ... ++ oriRow (n - 1) ++ [sipserSink φ]` from right to left.
      have hrows_props : ∀ (d : Nat) (hd : d ≤ n),
          ∃ hne : sipserRowsSuf φ oriRow d hd ≠ [],
            (d = 0 → (sipserRowsSuf φ oriRow d hd).head hne = sipserSink φ) ∧
            (∀ hpos : 0 < d,
              (sipserRowsSuf φ oriRow d hd).head hne =
                sipserRowV φ ⟨n - d, by omega⟩ 0 (by omega) ∨
              (sipserRowsSuf φ oriRow d hd).head hne =
                sipserRowV φ ⟨n - d, by omega⟩ (3 * k + 2) (by omega)) ∧
            (sipserRowsSuf φ oriRow d hd).getLast hne = sipserSink φ ∧
            (sipserRowsSuf φ oriRow d hd).IsChain (sipserAdjProp φ) ∧
            (sipserRowsSuf φ oriRow d hd).length = 1 + d * (3 * k + 3) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => n - d ≤ i.1),
                (Finset.univ.filter fun j : Fin k => owner j = i).card ∧
            (sipserSink φ ∈ sipserRowsSuf φ oriRow d hd) ∧
            (∀ (i : Fin n), n - d ≤ i.1 → ∀ v ∈ oriRow i,
              v ∈ sipserRowsSuf φ oriRow d hd) := by
        intro d
        induction d with
        | zero =>
            intro hd
            have hcard0 : (Finset.univ.filter fun i : Fin n => n - 0 ≤ i.1).sum
                (fun i => (Finset.univ.filter fun j : Fin k => owner j = i).card) = 0 := by
              have hemp : (Finset.univ.filter fun i : Fin n => n - 0 ≤ i.1) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _; have := i.2; omega
              rw [hemp]; simp
            refine ⟨by simp [sipserRowsSuf], fun _ => rfl, fun h => by omega, rfl,
              List.IsChain.singleton _, by rw [hcard0]; simp [sipserRowsSuf],
              by simp [sipserRowsSuf], ?_⟩
            intro i hi; exfalso; have := i.2; omega
        | succ d ih =>
            intro hd
            obtain ⟨hneS, hheadS0, hheadSp, hlastS, hchS, hlenS, hmemSink, hmemRows⟩ :=
              ih (by omega)
            let idxI : Fin n := ⟨φ.numVars - 1 - d, by dsimp [n] at hd; omega⟩
            obtain ⟨hneI, hheadI, hlastI, hchI, hlenI, _, _⟩ := hori_props idxI
            have hneApp : oriRow idxI ++ sipserRowsSuf φ oriRow d (by omega) ≠ [] :=
              List.append_ne_nil_of_left_ne_nil hneI _
            refine ⟨hneApp, fun h => by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro _
              have heq_idx : (⟨n - (d + 1), by omega⟩ : Fin n) = idxI :=
                Fin.ext (by dsimp [idxI, n]; omega)
              rw [heq_idx]
              have hhd_eq : (sipserRowsSuf φ oriRow (d + 1) hd).head hneApp =
                  (oriRow idxI).head hneI := by
                change (oriRow idxI ++ sipserRowsSuf φ oriRow d (by omega)).head hneApp = _
                exact List.head_append_of_ne_nil hneI
              rw [hhd_eq]
              exact hheadI
            · change (oriRow idxI ++ sipserRowsSuf φ oriRow d (by omega)).getLast hneApp = _
              simp [List.getLast_append_of_ne_nil _ hneS, hlastS]
            · change (oriRow idxI ++ sipserRowsSuf φ oriRow d (by omega)).IsChain _
              refine isChain_append_link hneI hneS hchI hchS ?_
              by_cases hd0 : d = 0
              · rw [hheadS0 hd0]
                have hidx_last : idxI = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp [idxI, n]; omega)
                rcases hlastI with hL | hR
                · rw [hL, hidx_last]; exact Or.inr (Or.inr (Or.inl ⟨hn, rfl, Or.inl rfl⟩))
                · rw [hR, hidx_last]; exact Or.inr (Or.inr (Or.inl ⟨hn, rfl, Or.inr rfl⟩))
              · have hdp : 0 < d := Nat.pos_of_ne_zero hd0
                have hnext := hheadSp hdp
                have hhi : idxI.1 + 1 < n := by dsimp [idxI, n] at *; omega
                have hidx_next : (⟨n - d, by omega⟩ : Fin n) = ⟨idxI.1 + 1, hhi⟩ :=
                  Fin.ext (by dsimp [idxI, n]; omega)
                rw [hidx_next] at hnext
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨idxI, hhi, hlastI, hnext⟩)))
            · have hfilt_i :
                  (Finset.univ.filter fun i : Fin n => n - (d + 1) ≤ i.1) =
                  insert idxI (Finset.univ.filter fun i : Fin n => n - d ≤ i.1) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro hi
                  by_cases heq : i.1 = φ.numVars - 1 - d
                  · exact Or.inl (Fin.ext heq)
                  · dsimp [n] at *; exact Or.inr (by omega)
                · rintro (rfl | hi) <;> dsimp [idxI, n] at * <;> omega
              have hnot_i : idxI ∉ Finset.univ.filter (fun i : Fin n => n - d ≤ i.1) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp [idxI, n]; omega
              change (oriRow idxI ++ sipserRowsSuf φ oriRow d (by omega)).length = _
              rw [List.length_append, hlenI, hlenS, hfilt_i, Finset.sum_insert hnot_i]
              nlinarith
            · change sipserSink φ ∈ oriRow idxI ++ sipserRowsSuf φ oriRow d (by omega)
              exact List.mem_append_right _ hmemSink
            · intro i hi v hv
              change v ∈ oriRow idxI ++ sipserRowsSuf φ oriRow d (by omega)
              by_cases heq : i.1 = φ.numVars - 1 - d
              · have hi_eq : i = idxI := Fin.ext heq
                exact List.mem_append_left _ (hi_eq ▸ hv)
              · dsimp [n] at hi; exact List.mem_append_right _ (hmemRows i (by omega) v hv)
      obtain ⟨hneAll, _, hheadAll, hlastAll, hchAll, hlenAll, hmemSinkAll, hmemRowsAll⟩ :=
        hrows_props n (le_refl n)
      let fullList : List (Fin N) := sipserSource φ :: sipserRowsSuf φ oriRow n (le_refl n)
      have hfib_sum : (∑ i : Fin n, (Finset.univ.filter fun j : Fin k => owner j = i).card) = k := by
        have hpart : ∀ j : Fin k,
            (∑ i : Fin n, if owner j = i then (1 : Nat) else 0) = 1 := fun j => by
          simp
        calc (∑ i : Fin n, (Finset.univ.filter fun j : Fin k => owner j = i).card)
            = ∑ i : Fin n, ∑ j : Fin k, if owner j = i then 1 else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp
          _ = ∑ j : Fin k, ∑ i : Fin n, if owner j = i then 1 else 0 := Finset.sum_comm
          _ = k := by simp [hpart]
      have hfull_len : fullList.length = N := by
        have hfilt_n : (Finset.univ.filter fun i : Fin n => n - n ≤ i.1) = Finset.univ := by
          ext i; simp
        simp only [fullList, List.length_cons, hlenAll, hfilt_n, hfib_sum]
        unfold N sipserNumVerts; dsimp [n, k]; omega
      have hfull_surj : ∀ v : Fin N, v ∈ fullList := by
        intro v
        by_cases hv0 : v.1 = 0
        · have : v = sipserSource φ := Fin.ext hv0
          subst this; exact List.mem_cons_self
        · by_cases hv1 : v.1 = 1
          · have : v = sipserSink φ := Fin.ext hv1
            subst this; exact List.mem_cons_of_mem _ hmemSinkAll
          · apply List.mem_cons_of_mem
            have hv2 : 2 ≤ v.1 := by omega
            by_cases hvr : v.1 < 2 + n * (3 * k + 3)
            · let i : Fin n := ⟨(v.1 - 2) / (3 * k + 3),
                Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; dsimp [n, k] at hvr ⊢; omega)⟩
              let r : Nat := (v.1 - 2) % (3 * k + 3)
              have hr : r < 3 * k + 3 := Nat.mod_lt _ (by omega)
              have hveq : v = sipserRowV φ i r hr := Fin.ext (by
                dsimp [sipserRowV, i, r, k]
                have := Nat.div_add_mod (v.1 - 2) (3 * φ.clauses.length + 3)
                rw [Nat.mul_comm] at this
                omega)
              rw [hveq]
              obtain ⟨_, _, _, _, _, hmR, _⟩ := hori_props i
              exact hmemRowsAll i (by omega) _ (hmR r hr)
            · have hvlt : v.1 < 2 + φ.numVars * (3 * φ.clauses.length + 3) + φ.clauses.length := v.2
              dsimp [n, k] at hvr
              let j : Fin k := ⟨v.1 - (2 + n * (3 * k + 3)), by dsimp [n, k]; omega⟩
              have hveq : v = sipserClsV φ j := Fin.ext (by dsimp [sipserClsV, j, n, k]; omega)
              rw [hveq]
              obtain ⟨_, _, _, _, _, _, hmC⟩ := hori_props (owner j)
              exact hmemRowsAll (owner j) (by omega) _ (hmC j rfl)
      have hfull_ch : fullList.IsChain (sipserAdjProp φ) := by
        have hlink0 : sipserAdjProp φ (sipserSource φ)
            ((sipserRowsSuf φ oriRow n (le_refl n)).head hneAll) := by
          have hh := hheadAll hn
          have h0_eq : (⟨n - n, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
          rw [h0_eq] at hh
          exact Or.inr (Or.inl ⟨hn, rfl, hh⟩)
        cases hr_eq : sipserRowsSuf φ oriRow n (le_refl n) with
        | nil => exact False.elim (hneAll hr_eq)
        | cons x xs =>
            have hx : x = (sipserRowsSuf φ oriRow n (le_refl n)).head hneAll := by simp [hr_eq]
            rw [← hx] at hlink0
            rw [hr_eq] at hchAll
            dsimp [fullList]; rw [hr_eq]
            exact List.isChain_cons_cons.mpr ⟨hlink0, hchAll⟩
      let fn (idx : Fin N) : Fin N := fullList[idx.1]'(hfull_len.symm ▸ idx.2)
      have hfn_surj : Function.Surjective fn := fun v => by
        obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem (hfull_surj v)
        exact ⟨⟨idx, hfull_len ▸ hlt⟩, heq⟩
      let p : Fin N ≃ Fin N := Equiv.ofBijective fn (Finite.surjective_iff_bijective.mp hfn_surj)
      refine ⟨p, rfl, ?_, fun r hr => ?_⟩
      · change fullList[N - 1]'(by omega) = sipserSink φ
        have hneF : fullList ≠ [] := List.cons_ne_nil _ _
        have hgl : fullList.getLast hneF = fullList[fullList.length - 1]'(by
            rw [hfull_len]; omega) := List.getLast_eq_getElem hneF
        have hgl2 : fullList.getLast hneF = sipserSink φ := by
          dsimp [fullList]; rw [List.getLast_cons hneAll, hlastAll]
        have hidx_eq : fullList.length - 1 = N - 1 := by rw [hfull_len]
        simpa [hidx_eq, hgl] using hgl2
      · simp only [sipserAdjBool, decide_eq_true_eq]
        exact (List.isChain_iff_getElem.mp hfull_ch) r (hfull_len.symm ▸ hr)
  · -- Soundness: separator degree-2 invariance forces consistent row directions `dir(i, j) = dir(i, 0)`.
    rintro ⟨p, hp0, hpLast, hpStep⟩
    cases hcl_empty : φ.clauses with
    | nil => exact ⟨fun _ => true, by simp [hcl_empty]⟩
    | cons c₀ _ =>
        have hk : 0 < k := by dsimp [k]; rw [hcl_empty]; simp
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) c₀.l1.var.2
        let idx : Fin N ≃ Fin N := p.symm
        have hnot_st : ∀ v : Fin N, 2 ≤ v.1 →
            0 < (idx v).1 ∧ (idx v).1 + 1 < N := by
          intro v hv2
          have h0 : (idx v).1 ≠ 0 := by
            intro h
            have heq : idx v = ⟨0, hN⟩ := Fin.ext h
            have hv : v = sipserSource φ := by
              rw [← p.apply_symm_apply v]; change p (idx v) = _; rw [heq, hp0]
            have hval := congrArg Fin.val hv; dsimp [sipserSource] at hval; omega
          have h1 : (idx v).1 ≠ N - 1 := by
            intro h
            have heq : idx v = ⟨sipserNumVerts φ - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := Fin.ext h
            have hv : v = sipserSink φ := by
              rw [← p.apply_symm_apply v]; change p (idx v) = _; rw [heq, hpLast]
            have hval := congrArg Fin.val hv; dsimp [sipserSink] at hval; omega
          have hlt := (idx v).2
          omega
        have hprev_adj : ∀ v : Fin N, (hv : 0 < (idx v).1) →
            sipserAdjProp φ (p ⟨(idx v).1 - 1, by have := (idx v).2; omega⟩) v := by
          intro v hv
          have hr : (idx v).1 - 1 + 1 < N := by have := (idx v).2; omega
          have hstep := hpStep ((idx v).1 - 1) hr
          simp only [sipserAdjBool, decide_eq_true_eq] at hstep
          have heq : (⟨(idx v).1 - 1 + 1, hr⟩ : Fin N) = idx v := Fin.ext (by dsimp; omega)
          rw [heq, p.apply_symm_apply v] at hstep
          exact hstep
        have hnext_adj : ∀ v : Fin N, (hv : (idx v).1 + 1 < N) →
            sipserAdjProp φ v (p ⟨(idx v).1 + 1, hv⟩) := by
          intro v hv
          have hstep := hpStep (idx v).1 hv
          simp only [sipserAdjBool, decide_eq_true_eq] at hstep
          have heq : (⟨(idx v).1, Nat.lt_of_succ_lt hv⟩ : Fin N) = idx v := Fin.ext rfl
          rw [heq, p.apply_symm_apply v] at hstep
          exact hstep
        -- Helper: `sipserRowV` never equals `sipserSource`, `sipserSink`, or `sipserClsV`.
        have hrow_ne_cls : ∀ (i : Fin n) (r : Nat) (hr : r < 3 * k + 3) (j : Fin k),
            sipserRowV φ i r hr ≠ sipserClsV φ j := by
          intro i r hr j h
          have hv := congrArg Fin.val h
          dsimp [sipserRowV, sipserClsV] at hv
          have h1 : (i.1 + 1) * (3 * φ.clauses.length + 3) ≤
              φ.numVars * (3 * φ.clauses.length + 3) := Nat.mul_le_mul_right _ i.2
          dsimp [k] at hr; nlinarith
        -- Separator neighbor characterization: `P(i, 3j + 1)` only connects to `P(i, 3j)` and `P(i, 3j + 2)`.
        have hsep_nbr : ∀ (i : Fin n) (j : Nat) (hj : j ≤ k) (v : Fin N),
            sipserAdjProp φ v (sipserRowV φ i (3 * j + 1) (by omega)) ∨
              sipserAdjProp φ (sipserRowV φ i (3 * j + 1) (by omega)) v →
            v = sipserRowV φ i (3 * j) (by omega) ∨
              v = sipserRowV φ i (3 * j + 2) (by omega) := by
          intro i j hj v h
          have hne_s : ∀ (i' : Fin n) r hr, sipserRowV φ i' r hr ≠ sipserSource φ := fun _ _ _ h => by
            have := congrArg Fin.val h; dsimp [sipserRowV, sipserSource] at this; omega
          have hne_t : ∀ (i' : Fin n) r hr, sipserRowV φ i' r hr ≠ sipserSink φ := fun _ _ _ h => by
            have := congrArg Fin.val h; dsimp [sipserRowV, sipserSink] at this; omega
          rcases h with hIn | hOut
          · rcases hIn with ⟨_, _, hw⟩ | ⟨_, _, (hw | hw)⟩ | ⟨_, hw, _⟩ |
              ⟨i', hi', _, (hw | hw)⟩ | ⟨i', r, (⟨hu, hw⟩ | ⟨hu, hw⟩)⟩ |
              ⟨i', j', (⟨_, (⟨_, hw⟩ | ⟨_, hw⟩)⟩ | ⟨_, (⟨_, hw⟩ | ⟨_, hw⟩)⟩)⟩
            · exact False.elim (hne_t _ _ _ hw)
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
            · exact False.elim (hne_t _ _ _ hw)
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
            · have ⟨hi, hr⟩ := sipserRowV_inj hw; subst hi
              left; subst hu; exact Fin.ext (by dsimp [sipserRowV]; omega)
            · have ⟨hi, hr⟩ := sipserRowV_inj hw; subst hi
              right; subst hu; exact Fin.ext (by dsimp [sipserRowV]; omega)
            · exact False.elim (hrow_ne_cls _ _ _ _ hw)
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
            · exact False.elim (hrow_ne_cls _ _ _ _ hw)
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
          · rcases hOut with ⟨_, hu, _⟩ | ⟨_, hu, _⟩ | ⟨_, _, (hu | hu)⟩ |
              ⟨i', hi', (hu | hu), _⟩ | ⟨i', r, (⟨hu, hw⟩ | ⟨hu, hw⟩)⟩ |
              ⟨i', j', (⟨_, (⟨hu, _⟩ | ⟨hu, _⟩)⟩ | ⟨_, (⟨hu, _⟩ | ⟨hu, _⟩)⟩)⟩
            · exact False.elim (hne_s _ _ _ hu)
            · exact False.elim (hne_s _ _ _ hu)
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · have ⟨hi, hr⟩ := sipserRowV_inj hu; subst hi
              right; subst hw; exact Fin.ext (by dsimp [sipserRowV]; omega)
            · have ⟨hi, hr⟩ := sipserRowV_inj hu; subst hi
              left; subst hw; exact Fin.ext (by dsimp [sipserRowV]; omega)
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · exact False.elim (hrow_ne_cls _ _ _ _ hu)
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · exact False.elim (hrow_ne_cls _ _ _ _ hu)
        -- Detour interior vertex neighbor characterization: for `j < k` and `c ∈ {2, 3}`,
        -- `P(i, 3j + c)` only connects to `P(i, 3j + c - 1)`, `P(i, 3j + c + 1)`, or `C(j)`.
        have hdet_nbr : ∀ (i : Fin n) (j : Fin k) (c : Nat) (hc : c = 2 ∨ c = 3) (v : Fin N),
            sipserAdjProp φ v (sipserRowV φ i (3 * j.1 + c) (by have := j.2; omega)) ∨
              sipserAdjProp φ (sipserRowV φ i (3 * j.1 + c) (by have := j.2; omega)) v →
            v = sipserRowV φ i (3 * j.1 + c - 1) (by have := j.2; omega) ∨
              v = sipserRowV φ i (3 * j.1 + c + 1) (by have := j.2; omega) ∨
              v = sipserClsV φ j := by
          intro i j c hc v h
          have hj_lt : j.1 < φ.clauses.length := j.2
          have hne_s : ∀ (i' : Fin n) r hr, sipserRowV φ i' r hr ≠ sipserSource φ := fun _ _ _ h => by
            have := congrArg Fin.val h; dsimp [sipserRowV, sipserSource] at this; omega
          have hne_t : ∀ (i' : Fin n) r hr, sipserRowV φ i' r hr ≠ sipserSink φ := fun _ _ _ h => by
            have := congrArg Fin.val h; dsimp [sipserRowV, sipserSink] at this; omega
          rcases h with hIn | hOut
          · rcases hIn with ⟨_, _, hw⟩ | ⟨_, _, (hw | hw)⟩ | ⟨_, hw, _⟩ |
              ⟨_, _, _, (hw | hw)⟩ | ⟨i', r, (⟨hu, hw⟩ | ⟨hu, hw⟩)⟩ |
              ⟨i', j', (⟨_, (⟨_, hw⟩ | ⟨hu, hw⟩)⟩ | ⟨_, (⟨_, hw⟩ | ⟨hu, hw⟩)⟩)⟩
            · exact False.elim (hne_t _ _ _ hw)
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
            · exact False.elim (hne_t _ _ _ hw)
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hw; omega
            · have ⟨hi, hr⟩ := sipserRowV_inj hw; subst hi; left; subst hu
              exact Fin.ext (by dsimp [sipserRowV]; omega)
            · have ⟨hi, hr⟩ := sipserRowV_inj hw; subst hi; right; left; subst hu
              exact Fin.ext (by dsimp [sipserRowV]; omega)
            · exact False.elim (hrow_ne_cls _ _ _ _ hw)
            · have ⟨_, hr⟩ := sipserRowV_inj hw
              have hj_eq : j' = j := Fin.ext (by omega)
              right; right; subst hj_eq; exact hu
            · exact False.elim (hrow_ne_cls _ _ _ _ hw)
            · have ⟨_, hr⟩ := sipserRowV_inj hw
              have hj_eq : j' = j := Fin.ext (by omega)
              right; right; subst hj_eq; exact hu
          · rcases hOut with ⟨_, hu, _⟩ | ⟨_, hu, _⟩ | ⟨_, _, (hu | hu)⟩ |
              ⟨_, _, (hu | hu), _⟩ | ⟨i', r, (⟨hu, hw⟩ | ⟨hu, hw⟩)⟩ |
              ⟨i', j', (⟨_, (⟨hu, hw⟩ | ⟨hu, _⟩)⟩ | ⟨_, (⟨hu, hw⟩ | ⟨hu, _⟩)⟩)⟩
            · exact False.elim (hne_s _ _ _ hu)
            · exact False.elim (hne_s _ _ _ hu)
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · have ⟨_, hr⟩ := sipserRowV_inj hu; omega
            · have ⟨hi, hr⟩ := sipserRowV_inj hu; subst hi; right; left; subst hw
              exact Fin.ext (by dsimp [sipserRowV]; omega)
            · have ⟨hi, hr⟩ := sipserRowV_inj hu; subst hi; left; subst hw
              exact Fin.ext (by dsimp [sipserRowV]; omega)
            · have ⟨_, hr⟩ := sipserRowV_inj hu
              have hj_eq : j' = j := Fin.ext (by omega)
              right; right; subst hj_eq; exact hw
            · exact False.elim (hrow_ne_cls _ _ _ _ hu)
            · have ⟨_, hr⟩ := sipserRowV_inj hu
              have hj_eq : j' = j := Fin.ext (by omega)
              right; right; subst hj_eq; exact hw
            · exact False.elim (hrow_ne_cls _ _ _ _ hu)
        -- Separator direction `dir i j`: `true` iff `sep(i, j)` precedes `P(i, 3j + 2)` in `p`.
        let dir (i : Fin n) (j : Nat) (hj : j ≤ k) : Bool :=
          decide ((idx (sipserRowV φ i (3 * j + 1) (by omega))).1 + 1 =
            (idx (sipserRowV φ i (3 * j + 2) (by omega))).1)
        have hsep_idx : ∀ (i : Fin n) (j : Nat) (hj : j ≤ k),
            (dir i j hj = true →
              (idx (sipserRowV φ i (3 * j) (by omega))).1 + 1 =
                (idx (sipserRowV φ i (3 * j + 1) (by omega))).1 ∧
              (idx (sipserRowV φ i (3 * j + 1) (by omega))).1 + 1 =
                (idx (sipserRowV φ i (3 * j + 2) (by omega))).1) ∧
            (dir i j hj = false →
              (idx (sipserRowV φ i (3 * j + 2) (by omega))).1 + 1 =
                (idx (sipserRowV φ i (3 * j + 1) (by omega))).1 ∧
              (idx (sipserRowV φ i (3 * j + 1) (by omega))).1 + 1 =
                (idx (sipserRowV φ i (3 * j) (by omega))).1) := by
          intro i j hj
          let sep := sipserRowV φ i (3 * j + 1) (by omega)
          have hsep_idx_eq : (idx sep).1 =
              (idx (sipserRowV φ i (3 * j + 1) (by omega))).1 := rfl
          have h2 : 2 ≤ sep.1 := by dsimp [sep, sipserRowV]; omega
          obtain ⟨hgt0, hltN⟩ := hnot_st sep h2
          let uPrev := p ⟨(idx sep).1 - 1, by omega⟩
          let uNext := p ⟨(idx sep).1 + 1, hltN⟩
          have huPrev_idx : (idx uPrev).1 = (idx sep).1 - 1 := by
            change (p.symm (p ⟨(idx sep).1 - 1, _⟩)).1 = _; simp
          have huNext_idx : (idx uNext).1 = (idx sep).1 + 1 := by
            change (p.symm (p ⟨(idx sep).1 + 1, _⟩)).1 = _; simp
          have hPrev_cases := hsep_nbr i j hj uPrev (Or.inl (hprev_adj sep hgt0))
          have hNext_cases := hsep_nbr i j hj uNext (Or.inr (hnext_adj sep hltN))
          refine ⟨fun hd => ?_, fun hd => ?_⟩
          · simp only [dir, decide_eq_true_eq] at hd
            rcases hPrev_cases with hp1 | hp2
            · exact ⟨by rw [← hp1, huPrev_idx]; omega, hd⟩
            · exfalso; rw [← hp2, huPrev_idx] at hd; omega
          · simp only [dir, decide_eq_false_iff_not] at hd
            rcases hNext_cases with hn1 | hn2
            · rcases hPrev_cases with hp1 | hp2
              · exfalso; rw [← hp1] at hn1
                have := congrArg (fun x => (idx x).1) hn1
                rw [huNext_idx, huPrev_idx] at this; omega
              · exact ⟨by rw [← hp2, huPrev_idx]; omega, by rw [← hn1, huNext_idx]⟩
            · exfalso; apply hd; rw [← hn2, huNext_idx]
        -- Prove `dir i j = dir i (j + 1)` for every `j < k`!
        have hdir_step : ∀ (i : Fin n) (j : Fin k),
            dir i j.1 (by have := j.2; omega) = dir i (j.1 + 1) (by have := j.2; omega) := by
          intro i j
          have hj_lt : j.1 < k := j.2
          let v2 := sipserRowV φ i (3 * j.1 + 2) (by omega)
          let v3 := sipserRowV φ i (3 * j.1 + 3) (by omega)
          have hv3_eq : v3 = sipserRowV φ i (3 * (j.1 + 1)) (by omega) :=
            Fin.ext (by dsimp [v3, sipserRowV]; omega)
          obtain ⟨h2_gt0, h2_ltN⟩ := hnot_st v2 (by dsimp [v2, sipserRowV]; omega)
          obtain ⟨h3_gt0, h3_ltN⟩ := hnot_st v3 (by dsimp [v3, sipserRowV]; omega)
          cases hd0 : dir i j.1 (by omega) <;> cases hd1 : dir i (j.1 + 1) (by omega)
          · rfl
          · exfalso
            have hs0 := (hsep_idx i j.1 (by omega)).2 hd0
            have hs1 := (hsep_idx i (j.1 + 1) (by omega)).1 hd1
            have hv3_idx : (idx v3).1 =
                (idx (sipserRowV φ i (3 * (j.1 + 1)) (by omega))).1 :=
              congrArg (fun x => (idx x).1) hv3_eq
            have hv2_idx : (idx v2).1 =
                (idx (sipserRowV φ i (3 * j.1 + 2) (by omega))).1 := rfl
            let p2 := p ⟨(idx v2).1 - 1, by omega⟩
            let p3 := p ⟨(idx v3).1 - 1, by omega⟩
            have hp2_idx : (idx p2).1 = (idx v2).1 - 1 := by
              change (p.symm (p ⟨(idx v2).1 - 1, _⟩)).1 = _; simp
            have hp3_idx : (idx p3).1 = (idx v3).1 - 1 := by
              change (p.symm (p ⟨(idx v3).1 - 1, _⟩)).1 = _; simp
            have hp2_c := hdet_nbr i j 2 (Or.inl rfl) p2 (Or.inl (hprev_adj v2 h2_gt0))
            have hp3_c := hdet_nbr i j 3 (Or.inr rfl) p3 (Or.inl (hprev_adj v3 h3_gt0))
            have hp2_cls : p2 = sipserClsV φ j := by
              rcases hp2_c with hA | hB | hC
              · have hA' : p2 = sipserRowV φ i (3 * j.1 + 1) (by omega) := hA.trans (Fin.ext rfl)
                have := congrArg (fun x => (idx x).1) hA'; rw [hp2_idx] at this; omega
              · have hB' : p2 = v3 := hB.trans (Fin.ext rfl)
                have := congrArg (fun x => (idx x).1) hB'; rw [hp2_idx] at this
                have hi_eq : (idx v2).1 =
                    (idx (sipserRowV φ i (3 * (j.1 + 1) + 1) (by omega))).1 := by omega
                have := (sipserRowV_inj (idx.injective (Fin.ext hi_eq))).2; omega
              · exact hC
            have hp3_cls : p3 = sipserClsV φ j := by
              rcases hp3_c with hA | hB | hC
              · have hA' : p3 = v2 := hA.trans (Fin.ext rfl)
                have := congrArg (fun x => (idx x).1) hA'; rw [hp3_idx] at this
                have hi_eq : (idx v3).1 =
                    (idx (sipserRowV φ i (3 * j.1 + 1) (by omega))).1 := by omega
                have := (sipserRowV_inj (idx.injective (Fin.ext hi_eq))).2; omega
              · have hB' : p3 = sipserRowV φ i (3 * (j.1 + 1) + 1) (by omega) := by
                  rw [hB]; exact Fin.ext (by dsimp [sipserRowV]; omega)
                have := congrArg (fun x => (idx x).1) hB'; rw [hp3_idx] at this; omega
              · exact hC
            have heq23 : (idx v2).1 = (idx v3).1 := by
              have : (idx p2).1 = (idx p3).1 := by rw [hp2_cls, hp3_cls]
              omega
            have hv23 : v2 = v3 := idx.injective (Fin.ext heq23)
            have := (sipserRowV_inj hv23).2; omega
          · exfalso
            have hs0 := (hsep_idx i j.1 (by omega)).1 hd0
            have hs1 := (hsep_idx i (j.1 + 1) (by omega)).2 hd1
            have hv3_idx : (idx v3).1 =
                (idx (sipserRowV φ i (3 * (j.1 + 1)) (by omega))).1 :=
              congrArg (fun x => (idx x).1) hv3_eq
            have hv2_idx : (idx v2).1 =
                (idx (sipserRowV φ i (3 * j.1 + 2) (by omega))).1 := rfl
            let q2 := p ⟨(idx v2).1 + 1, h2_ltN⟩
            let q3 := p ⟨(idx v3).1 + 1, h3_ltN⟩
            have hq2_idx : (idx q2).1 = (idx v2).1 + 1 := by
              change (p.symm (p ⟨(idx v2).1 + 1, _⟩)).1 = _; simp
            have hq3_idx : (idx q3).1 = (idx v3).1 + 1 := by
              change (p.symm (p ⟨(idx v3).1 + 1, _⟩)).1 = _; simp
            have hq2_c := hdet_nbr i j 2 (Or.inl rfl) q2 (Or.inr (hnext_adj v2 h2_ltN))
            have hq3_c := hdet_nbr i j 3 (Or.inr rfl) q3 (Or.inr (hnext_adj v3 h3_ltN))
            have hq2_cls : q2 = sipserClsV φ j := by
              rcases hq2_c with hA | hB | hC
              · have hA' : q2 = sipserRowV φ i (3 * j.1 + 1) (by omega) := hA.trans (Fin.ext rfl)
                have := congrArg (fun x => (idx x).1) hA'; rw [hq2_idx] at this; omega
              · have hB' : q2 = v3 := hB.trans (Fin.ext rfl)
                have := congrArg (fun x => (idx x).1) hB'; rw [hq2_idx] at this
                have hi_eq : (idx v2).1 =
                    (idx (sipserRowV φ i (3 * (j.1 + 1) + 1) (by omega))).1 := by omega
                have := (sipserRowV_inj (idx.injective (Fin.ext hi_eq))).2; omega
              · exact hC
            have hq3_cls : q3 = sipserClsV φ j := by
              rcases hq3_c with hA | hB | hC
              · have hA' : q3 = v2 := hA.trans (Fin.ext rfl)
                have := congrArg (fun x => (idx x).1) hA'; rw [hq3_idx] at this
                have hi_eq : (idx v3).1 =
                    (idx (sipserRowV φ i (3 * j.1 + 1) (by omega))).1 := by omega
                have := (sipserRowV_inj (idx.injective (Fin.ext hi_eq))).2; omega
              · have hB' : q3 = sipserRowV φ i (3 * (j.1 + 1) + 1) (by omega) := by
                  rw [hB]; exact Fin.ext (by dsimp [sipserRowV]; omega)
                have := congrArg (fun x => (idx x).1) hB'; rw [hq3_idx] at this; omega
              · exact hC
            have heq23 : (idx v2).1 = (idx v3).1 := by
              have : (idx q2).1 = (idx q3).1 := by rw [hq2_cls, hq3_cls]
              omega
            have hv23 : v2 = v3 := idx.injective (Fin.ext heq23)
            have := (sipserRowV_inj hv23).2; omega
          · rfl
        have hdir_const : ∀ (i : Fin n) (j : Nat) (hj : j ≤ k),
            dir i j hj = dir i 0 (Nat.zero_le k) := by
          intro i j
          induction j with
          | zero => intro _; rfl
          | succ j ih =>
              intro hj
              rw [← hdir_step i ⟨j, by omega⟩, ih (by omega)]
        -- Extract satisfying assignment `a i := dir i 0`!
        let a (i : Fin n) : Bool := dir i 0 (Nat.zero_le k)
        refine ⟨a, fun c hc => ?_⟩
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
        rw [evalClause3_iff_exists_clauseHasLit]
        let cj := sipserClsV φ j
        obtain ⟨hcj_gt0, _⟩ := hnot_st cj (by dsimp [cj, sipserClsV]; omega)
        let u := p ⟨(idx cj).1 - 1, by omega⟩
        have hu_idx : (idx u).1 + 1 = (idx cj).1 := by
          have : (idx u).1 = (idx cj).1 - 1 := by
            change (p.symm (p ⟨(idx cj).1 - 1, _⟩)).1 = _; simp
          omega
        have hadj_cj := hprev_adj cj hcj_gt0
        have hcls_ne_st : cj ≠ sipserSource φ ∧ cj ≠ sipserSink φ := by
          refine ⟨?_, ?_⟩ <;>
            (intro h; have := congrArg Fin.val h;
             dsimp [cj, sipserClsV, sipserSource, sipserSink] at this; omega)
        rcases hadj_cj with ⟨_, _, hw⟩ | ⟨_, _, (hw | hw)⟩ | ⟨_, hw, _⟩ |
          ⟨_, _, _, (hw | hw)⟩ | ⟨_, _, (⟨_, hw⟩ | ⟨_, hw⟩)⟩ |
          ⟨i, j', (⟨hhas, (⟨hu_eq, hw⟩ | ⟨_, hw⟩)⟩ | ⟨hhas, (⟨hu_eq, hw⟩ | ⟨_, hw⟩)⟩)⟩
        · exact False.elim (hcls_ne_st.2 hw)
        · exact False.elim (hrow_ne_cls _ _ _ _ hw.symm)
        · exact False.elim (hrow_ne_cls _ _ _ _ hw.symm)
        · exact False.elim (hcls_ne_st.2 hw)
        · exact False.elim (hrow_ne_cls _ _ _ _ hw.symm)
        · exact False.elim (hrow_ne_cls _ _ _ _ hw.symm)
        · exact False.elim (hrow_ne_cls _ _ _ _ hw.symm)
        · exact False.elim (hrow_ne_cls _ _ _ _ hw.symm)
        · have hj_eq : j = j' := Fin.ext (by
            have := congrArg Fin.val hw; dsimp [cj, sipserClsV] at this; omega)
          subst hj_eq
          refine ⟨⟨i, true⟩, hhas, ?_⟩
          change dir i 0 (Nat.zero_le k) = true
          rw [← hdir_const i j.1 (by have := j.2; omega)]
          by_contra hnot
          have hfalse : dir i j.1 (by have := j.2; omega) = false :=
            Bool.eq_false_iff.mpr hnot
          have hs := (hsep_idx i j.1 (by have := j.2; omega)).2 hfalse
          dsimp [u] at hu_idx
          rw [hu_eq] at hu_idx
          have hidx_eq : (idx (sipserRowV φ i (3 * j.1 + 1) (by have := j.2; omega))).1 =
              (idx cj).1 := by omega
          exact hrow_ne_cls i (3 * j.1 + 1) (by have := j.2; omega) j
            (idx.injective (Fin.ext hidx_eq))
        · exact False.elim (hrow_ne_cls _ _ _ _ hw.symm)
        · have hj_eq : j = j' := Fin.ext (by
            have := congrArg Fin.val hw; dsimp [cj, sipserClsV] at this; omega)
          subst hj_eq
          refine ⟨⟨i, false⟩, hhas, ?_⟩
          change dir i 0 (Nat.zero_le k) = false
          rw [← hdir_const i (j.1 + 1) (by have := j.2; omega)]
          cases htrue : dir i (j.1 + 1) (by have := j.2; omega)
          · rfl
          · exfalso
            have hs := (hsep_idx i (j.1 + 1) (by have := j.2; omega)).1 htrue
            have hv3_eq : u = sipserRowV φ i (3 * (j.1 + 1)) (by have := j.2; omega) := by
              dsimp [u]; rw [hu_eq]; exact Fin.ext (by dsimp [sipserRowV]; omega)
            rw [hv3_eq] at hu_idx
            have hidx_eq : (idx (sipserRowV φ i (3 * (j.1 + 1) + 1) (by have := j.2; omega))).1 =
                (idx cj).1 := by omega
            exact hrow_ne_cls i (3 * (j.1 + 1) + 1) (by have := j.2; omega) j
              (idx.injective (Fin.ext hidx_eq))
        · exact False.elim (hrow_ne_cls _ _ _ _ hw.symm)

end PNP.JainSkewSupermodularUncrossingCore
