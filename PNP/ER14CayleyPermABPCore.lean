/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExactRankCharCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem

/-!
# Directed-Graph Cayley Permanents, Bounded-Component ABPs, and Read-Once Closure

This module formalizes the foundational definitions, parameterized algorithms, and algebraic
branching program closure properties of Christian Engels and B. V. Raghavendra Rao,
*New Algorithms and Hard Instances for Non-Commutative Computation*
(journal version: *On hard instances of non-commutative permanent*,
*Discrete Applied Mathematics* 279:52–65, 2020, `doi:10.1016/j.dam.2019.09.003`,
arXiv:1409.0742v3), Sections 2–3 and Appendices A–B, extending `PNP.Nisan91NonCommABPCore`,
`PNP.Nisan91ExactRankCharCore`, and `PNP.Nisan91ExpDetPermLowerBoundTheorem`:

1. **Directed Graphs, Cycle Covers, and Matrix/Polynomial Cayley Permanent & Determinant
   (Section 2 & Appendix A):**
   - Defines finite directed graphs `DiGraph n` (`adj : Fin n → Fin n → Bool`), cycle covers
     `DiGraph.IsCycleCover`, the formal non-commutative Cayley permanent `graphCayleyPerm F G`
     and determinant `graphCayleyDet F G` in `NCPoly F (n * n)`, unified via
     `graphWeightPerm F G ε`.
   - Defines non-commutative matrix evaluation `cayleyPermMat` and `cayleyDetMat` over any
     associative ring `R`, proving the Appendix A cycle-cover identity and showing that
     `graphCayleyPerm` and `graphCayleyDet` coincide with `ncPerm` and `ncDet` on the complete
     directed graph.

2. **Strongly Connected Components, Component Size Bounds, and `near(G)` (Definition 3.1):**
   - Defines reachability, mutual reachability (`StronglyConnected`), strongly connected
     components `G.scc u`, component size bound `G.HasCompSizeBound c`, and the nearness
     parameter `G.near = max_{C} max_{i, j ∈ C} |i - j|`.
   - Proves that every cycle cover `σ` of `G` stabilizes every strongly connected component
     and factors as the commuting product of its componentwise permutations, so
     `sign(σ) = ∏_{m ∈ sccMins G} sign(σ|_C_m)`.

3. **Direct Constructive Layered `NCABP` for `C-perm(G)` and `C-det(G)`
   (Theorem 3.1 & Corollary 3.1):**
   - Eliminates the folklore NTM-to-ABP step completely by constructing a direct layered
     `NCABP F (n * n) n` (`sccPendingABP F G isDet`) whose layer-`k` states are assignments
     `v ↦ σ(v) ∈ G.scc v` for vertices `v ≥ k` belonging to components already entered before
     cut `k` (`Pending G k`).
   - Proves `|Pending G k| ≤ G.near`, exact layer-`k` width
     `∏ v ∈ Pending G k, (G.scc v).card ≤ c ^ G.near`, and total size
     `≤ (n + 1) * c ^ G.near` for both `graphCayleyPerm F G` (`Theorem 3.1`) and
     `graphCayleyDet F G` (`Corollary 3.1`) over every commutative ring `F`.

4. **Read-Once Certified Exponential-Sum Closure for Non-Commutative ABPs
   (Proposition 1 & Appendix B):**
   - Formalizes affine-linear layered non-commutative ABPs `LinearABP F n d` (allowing constant
     and variable edge labels as in Section 2) and read-once certification in auxiliary variables
     `Y`.
   - Directly implements the Appendix B block-doubling and boundary-gluing construction,
     proving that `∑_{e ∈ {0, 1}^m} p_P(X, e)` is computed by a `LinearABP F n d` `Q` of total
     size `Q.totalSize ≤ 2 * P.totalSize`.

5. **Non-Commutative Circuits, Hadamard Product, and Inline Hadamard-with-ABP Closure
   (Section 5.3, `Definition 5.1`):**
   - Defines structurally acyclic arithmetic circuits `NCCircuit F n` (supporting both
     non-commutative evaluation in `NCPoly F n` and commutative evaluation in
     `MvPolynomial (Fin n) F`), an append-only circuit builder `NCGateBuilder F n`, and the
     Hadamard product `ncHadamard`.
   - Proves the Hadamard-with-ABP circuit closure completely inline (`er14_hadamard_abp_circuit`):
     for any `C : NCCircuit F n` and `B : NCABP F n d`, constructs an explicit `NCCircuit F n`
     computing `ncHadamard C.eval B.evalPoly` of size `O(B.totalSize^3 · C.size)`.
-/

namespace PNP.ER14CayleyPermABPCore

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem

/-! ## Section 1: Directed Graphs, Cycle Covers, and Cayley Permanents/Determinants -/

/-- A finite directed graph on `Fin n` represented by a Boolean adjacency matrix. -/
structure DiGraph (n : Nat) where
  adj : Fin n → Fin n → Bool

/-- Complete directed graph on `Fin n` (all directed edges and self-loops present). -/
def completeDiGraph (n : Nat) : DiGraph n where
  adj _ _ := true

/-- A permutation `σ : Equiv.Perm (Fin n)` is a cycle cover of `G` iff every edge `(i, σ i)`
belongs to `G`. -/
def DiGraph.IsCycleCover {n : Nat} (G : DiGraph n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, G.adj i (σ i) = true

/-- Decidability of `DiGraph.IsCycleCover`. -/
instance DiGraph.decidableIsCycleCover {n : Nat} (G : DiGraph n) (σ : Equiv.Perm (Fin n)) :
    Decidable (G.IsCycleCover σ) :=
  inferInstanceAs (Decidable (∀ i : Fin n, G.adj i (σ i) = true))

/-- Unified inversion-weighted Cayley permanent polynomial of a directed graph `G` in
`NCPoly F (n * n)`. Specializes to `graphCayleyPerm` at `ε = 1` and `graphCayleyDet` at
`ε = -1`. -/
noncomputable def graphWeightPerm (F : Type*) [CommSemiring F] {n : Nat}
    (G : DiGraph n) (ε : F) : NCPoly F (n * n) :=
  ∑ σ : Equiv.Perm (Fin n),
    if G.IsCycleCover σ then ncMonomial (List.ofFn (permWord n σ)) (invWeight ε σ) else 0

/-- Formal non-commutative Cayley permanent `C-perm(G)` of a directed graph `G` with distinct
edge variables `x_{i, j}` (`matVarIdx n i j`). -/
noncomputable def graphCayleyPerm (F : Type*) [Semiring F] {n : Nat}
    (G : DiGraph n) : NCPoly F (n * n) :=
  ∑ σ : Equiv.Perm (Fin n),
    if G.IsCycleCover σ then ncMonomial (List.ofFn (permWord n σ)) 1 else 0

/-- Formal non-commutative Cayley determinant `C-det(G)` of a directed graph `G` with distinct
edge variables `x_{i, j}` (`matVarIdx n i j`). -/
noncomputable def graphCayleyDet (F : Type*) [Ring F] {n : Nat}
    (G : DiGraph n) : NCPoly F (n * n) :=
  ∑ σ : Equiv.Perm (Fin n),
    if G.IsCycleCover σ then
      ncMonomial (List.ofFn (permWord n σ)) ((Equiv.Perm.sign σ : ℤ) : F)
    else 0

/-- `graphWeightPerm F G 1 = graphCayleyPerm F G`. -/
theorem graphWeightPerm_one (F : Type*) [CommSemiring F] {n : Nat} (G : DiGraph n) :
    graphWeightPerm F G 1 = graphCayleyPerm F G := by
  simp [graphWeightPerm, graphCayleyPerm]

/-- `graphWeightPerm F G (-1) = graphCayleyDet F G`. -/
theorem graphWeightPerm_neg_one (F : Type*) [CommRing F] {n : Nat} (G : DiGraph n) :
    graphWeightPerm F G (-1) = graphCayleyDet F G := by
  simp [graphWeightPerm, graphCayleyDet, invWeight_neg_one]

/-- On the complete directed graph, `graphCayleyPerm` coincides with `ncPerm`. -/
theorem graphCayleyPerm_complete (F : Type*) [Semiring F] (n : Nat) :
    graphCayleyPerm F (completeDiGraph n) = ncPerm F n := by
  simp [graphCayleyPerm, ncPerm, DiGraph.IsCycleCover, completeDiGraph]

/-- On the complete directed graph, `graphCayleyDet` coincides with `ncDet`. -/
theorem graphCayleyDet_complete (F : Type*) [Ring F] (n : Nat) :
    graphCayleyDet F (completeDiGraph n) = ncDet F n := by
  simp [graphCayleyDet, ncDet, DiGraph.IsCycleCover, completeDiGraph]

/-- `graphWeightPerm F G ε` is homogeneous of degree `n`. -/
theorem graphWeightPerm_isHomog (F : Type*) [CommSemiring F] {n : Nat}
    (G : DiGraph n) (ε : F) : IsHomogNCPoly n (graphWeightPerm F G ε) := by
  apply isHomogNCPoly_sum
  intro σ _
  split_ifs
  · simpa using isHomogNCPoly_ncMonomial (List.ofFn (permWord n σ)) (invWeight ε σ)
  · exact isHomogNCPoly_zero n

/-- `graphCayleyPerm F G` is homogeneous of degree `n`. -/
theorem graphCayleyPerm_isHomog (F : Type*) [Semiring F] {n : Nat}
    (G : DiGraph n) : IsHomogNCPoly n (graphCayleyPerm F G) := by
  apply isHomogNCPoly_sum
  intro σ _
  split_ifs
  · simpa using isHomogNCPoly_ncMonomial (List.ofFn (permWord n σ)) (1 : F)
  · exact isHomogNCPoly_zero n

/-- `graphCayleyDet F G` is homogeneous of degree `n`. -/
theorem graphCayleyDet_isHomog (F : Type*) [Ring F] {n : Nat}
    (G : DiGraph n) : IsHomogNCPoly n (graphCayleyDet F G) := by
  apply isHomogNCPoly_sum
  intro σ _
  split_ifs
  · simpa using isHomogNCPoly_ncMonomial (List.ofFn (permWord n σ)) ((Equiv.Perm.sign σ : ℤ) : F)
  · exact isHomogNCPoly_zero n

/-- Coefficient of `List.ofFn (permWord n σ)` in `graphWeightPerm F G ε`. -/
theorem ncCoeff_graphWeightPerm_permWord {F : Type*} [CommSemiring F] {n : Nat}
    (G : DiGraph n) (ε : F) (σ : Equiv.Perm (Fin n)) :
    ncCoeff (List.ofFn (permWord n σ)) (graphWeightPerm F G ε) =
      if G.IsCycleCover σ then invWeight ε σ else 0 := by
  rw [graphWeightPerm, ncCoeff_sum, Finset.sum_eq_single σ]
  · split_ifs <;> simp
  · intro τ _ hτσ
    split_ifs
    · rw [ncCoeff_ncMonomial]
      have hne : List.ofFn (permWord n τ) ≠ List.ofFn (permWord n σ) := fun heq =>
        hτσ (list_ofFn_permWord_injective n heq)
      simp [hne]
    · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Coefficient of any word not of the form `List.ofFn (permWord n σ)` in `graphWeightPerm F G ε`
is `0`. -/
theorem ncCoeff_graphWeightPerm_eq_zero {F : Type*} [CommSemiring F] {n : Nat}
    (G : DiGraph n) (ε : F) {w : List (Fin (n * n))}
    (h : ∀ σ : Equiv.Perm (Fin n), List.ofFn (permWord n σ) ≠ w) :
    ncCoeff w (graphWeightPerm F G ε) = 0 := by
  rw [graphWeightPerm, ncCoeff_sum]
  apply Finset.sum_eq_zero
  intro σ _
  split_ifs
  · rw [ncCoeff_ncMonomial]; simp [h σ]
  · simp

/-- Coefficient of `List.ofFn (permWord n σ)` in `graphCayleyPerm F G`. -/
theorem ncCoeff_graphCayleyPerm_permWord {F : Type*} [Semiring F] {n : Nat}
    (G : DiGraph n) (σ : Equiv.Perm (Fin n)) :
    ncCoeff (List.ofFn (permWord n σ)) (graphCayleyPerm F G) =
      if G.IsCycleCover σ then 1 else 0 := by
  rw [graphCayleyPerm, ncCoeff_sum, Finset.sum_eq_single σ]
  · split_ifs <;> simp
  · intro τ _ hτσ
    split_ifs
    · rw [ncCoeff_ncMonomial]
      have hne : List.ofFn (permWord n τ) ≠ List.ofFn (permWord n σ) := fun heq =>
        hτσ (list_ofFn_permWord_injective n heq)
      simp [hne]
    · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Coefficient of `List.ofFn (permWord n σ)` in `graphCayleyDet F G`. -/
theorem ncCoeff_graphCayleyDet_permWord {F : Type*} [Ring F] {n : Nat}
    (G : DiGraph n) (σ : Equiv.Perm (Fin n)) :
    ncCoeff (List.ofFn (permWord n σ)) (graphCayleyDet F G) =
      if G.IsCycleCover σ then ((Equiv.Perm.sign σ : ℤ) : F) else 0 := by
  rw [graphCayleyDet, ncCoeff_sum, Finset.sum_eq_single σ]
  · split_ifs <;> simp
  · intro τ _ hτσ
    split_ifs
    · rw [ncCoeff_ncMonomial]
      have hne : List.ofFn (permWord n τ) ≠ List.ofFn (permWord n σ) := fun heq =>
        hτσ (list_ofFn_permWord_injective n heq)
      simp [hne]
    · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Ordered product `f 0 * f 1 * … * f (n - 1)` in an arbitrary (possibly non-commutative)
monoid `R`. -/
def orderedProd {R : Type*} [Monoid R] {n : Nat} (f : Fin n → R) : R :=
  ((List.finRange n).map f).prod

/-- Cayley permanent of an `n × n` matrix `A` over an arbitrary associative semiring `R`:
`∑_{σ ∈ S_n} A_{0, σ 0} · A_{1, σ 1} · … · A_{n-1, σ (n-1)}`. -/
def cayleyPermMat {R : Type*} [Semiring R] {n : Nat} (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n), orderedProd (fun i => A i (σ i))

/-- Cayley determinant of an `n × n` matrix `A` over an arbitrary associative ring `R`:
`∑_{σ ∈ S_n} sgn(σ) · A_{0, σ 0} · A_{1, σ 1} · … · A_{n-1, σ (n-1)}`. -/
def cayleyDetMat {R : Type*} [Ring R] {n : Nat} (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : R) * orderedProd (fun i => A i (σ i))

/-- A matrix `A` is supported on directed graph `G` if `A i j = 0` whenever `G.adj i j = false`. -/
def MatrixSupportedOn {R : Type*} [Zero R] {n : Nat}
    (G : DiGraph n) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, G.adj i j = false → A i j = 0

/-- Helper: if any entry of a list in a semiring is `0`, its product is `0`. -/
private theorem list_prod_eq_zero_of_mem_zero {R : Type*} [Semiring R] :
    ∀ {l : List R}, (0 : R) ∈ l → l.prod = 0
  | [], h => absurd h (List.not_mem_nil)
  | a :: t, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | ht
      · simp
      · simp [list_prod_eq_zero_of_mem_zero ht]

/-- **Appendix A Cycle-Cover Identity for `cayleyPermMat`:**
If `A` is supported on `G`, then `cayleyPermMat A` equals the sum of Cayley products over
cycle covers of `G`. -/
theorem cayleyPermMat_eq_sum_cycleCovers {R : Type*} [Semiring R] {n : Nat}
    {G : DiGraph n} {A : Matrix (Fin n) (Fin n) R} (hsupp : MatrixSupportedOn G A) :
    cayleyPermMat A =
      ∑ σ : Equiv.Perm (Fin n),
        if G.IsCycleCover σ then orderedProd (fun i => A i (σ i)) else 0 := by
  unfold cayleyPermMat
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs with hcov
  · rfl
  · unfold DiGraph.IsCycleCover at hcov
    push Not at hcov
    obtain ⟨i, hi⟩ := hcov
    have hfalse : G.adj i (σ i) = false := Bool.eq_false_iff.mpr hi
    have hzero : A i (σ i) = 0 := hsupp i (σ i) hfalse
    apply list_prod_eq_zero_of_mem_zero
    rw [List.mem_map]
    exact ⟨i, List.mem_finRange i, hzero⟩

/-- **Appendix A Cycle-Cover Identity for `cayleyDetMat`:**
If `A` is supported on `G`, then `cayleyDetMat A` equals the signed sum of Cayley products
over cycle covers of `G`. -/
theorem cayleyDetMat_eq_sum_cycleCovers {R : Type*} [Ring R] {n : Nat}
    {G : DiGraph n} {A : Matrix (Fin n) (Fin n) R} (hsupp : MatrixSupportedOn G A) :
    cayleyDetMat A =
      ∑ σ : Equiv.Perm (Fin n),
        if G.IsCycleCover σ then
          ((Equiv.Perm.sign σ : ℤ) : R) * orderedProd (fun i => A i (σ i))
        else 0 := by
  unfold cayleyDetMat
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs with hcov
  · rfl
  · unfold DiGraph.IsCycleCover at hcov
    push Not at hcov
    obtain ⟨i, hi⟩ := hcov
    have hfalse : G.adj i (σ i) = false := Bool.eq_false_iff.mpr hi
    have hzero : A i (σ i) = 0 := hsupp i (σ i) hfalse
    have hp0 : orderedProd (fun j => A j (σ j)) = 0 := by
      apply list_prod_eq_zero_of_mem_zero
      rw [List.mem_map]
      exact ⟨i, List.mem_finRange i, hzero⟩
    rw [hp0, mul_zero]

/-! ## Section 2: Strongly Connected Components, `near(G)`, and Permutation Factorization -/

/-- Natural distance `|a - b|` on `Nat`. -/
def natDist (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- `natDist` is symmetric. -/
theorem natDist_comm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist
  split_ifs <;> omega

/-- `natDist a a = 0`. -/
@[simp] theorem natDist_self (a : Nat) : natDist a a = 0 := by
  simp [natDist]

/-- Directed reachability in `G`: reflexive-transitive closure of `G.adj`. -/
def DiGraph.Reachable {n : Nat} (G : DiGraph n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => G.adj a b = true) u v

/-- Mutual reachability in `G`: `u` and `v` lie in the same strongly connected component. -/
def DiGraph.StronglyConnected {n : Nat} (G : DiGraph n) (u v : Fin n) : Prop :=
  G.Reachable u v ∧ G.Reachable v u

/-- `StronglyConnected` is reflexive. -/
theorem DiGraph.stronglyConnected_refl {n : Nat} (G : DiGraph n) (u : Fin n) :
    G.StronglyConnected u u :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- `StronglyConnected` is symmetric. -/
theorem DiGraph.stronglyConnected_symm {n : Nat} (G : DiGraph n) {u v : Fin n}
    (h : G.StronglyConnected u v) : G.StronglyConnected v u :=
  ⟨h.2, h.1⟩

/-- `StronglyConnected` is transitive. -/
theorem DiGraph.stronglyConnected_trans {n : Nat} (G : DiGraph n) {u v w : Fin n}
    (h1 : G.StronglyConnected u v) (h2 : G.StronglyConnected v w) :
    G.StronglyConnected u w :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Helper: iterating a cycle cover `σ` `t` times yields a directed path in `G`. -/
private theorem DiGraph.IsCycleCover.reachable_pow {n : Nat} {G : DiGraph n}
    {σ : Equiv.Perm (Fin n)} (hcov : G.IsCycleCover σ) (u : Fin n) :
    ∀ t : Nat, G.Reachable u ((σ ^ t) u)
  | 0 => Relation.ReflTransGen.refl
  | t + 1 => by
      have ih := hcov.reachable_pow u t
      have hstep : G.adj ((σ ^ t) u) (σ ((σ ^ t) u)) = true := hcov ((σ ^ t) u)
      have hpow : (σ ^ (t + 1)) u = σ ((σ ^ t) u) := by
        rw [pow_succ']
        rfl
      rw [hpow]
      exact Relation.ReflTransGen.tail ih hstep

/-- Every cycle cover `σ` of `G` maps every vertex `u` within its strongly connected component. -/
theorem DiGraph.IsCycleCover.stronglyConnected_apply {n : Nat} {G : DiGraph n}
    {σ : Equiv.Perm (Fin n)} (hcov : G.IsCycleCover σ) (u : Fin n) :
    G.StronglyConnected u (σ u) := by
  constructor
  · exact Relation.ReflTransGen.single (hcov u)
  · have hpos : 0 < orderOf σ := orderOf_pos σ
    have hreach := hcov.reachable_pow (σ u) (orderOf σ - 1)
    have hback : (σ ^ (orderOf σ - 1)) (σ u) = u := by
      have hmul : (σ ^ (orderOf σ - 1) * σ) u = u := by
        have hexp : σ ^ (orderOf σ - 1) * σ = σ ^ orderOf σ := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        rw [hexp, pow_orderOf_eq_one]
        rfl
      exact hmul
    rwa [hback] at hreach

/-- Strongly connected component of `u` in `G`, as a `Finset (Fin n)`. -/
noncomputable def DiGraph.scc {n : Nat} (G : DiGraph n) (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => G.StronglyConnected u v)

/-- Membership characterization for `G.scc u`. -/
theorem DiGraph.mem_scc {n : Nat} (G : DiGraph n) (u v : Fin n) :
    v ∈ G.scc u ↔ G.StronglyConnected u v := by
  classical
  simp [DiGraph.scc]

/-- Every vertex belongs to its own strongly connected component. -/
theorem DiGraph.self_mem_scc {n : Nat} (G : DiGraph n) (u : Fin n) : u ∈ G.scc u :=
  (G.mem_scc u u).mpr (G.stronglyConnected_refl u)

/-- Two strongly connected vertices have identical components. -/
theorem DiGraph.scc_eq_of_stronglyConnected {n : Nat} (G : DiGraph n) {u v : Fin n}
    (h : G.StronglyConnected u v) : G.scc u = G.scc v := by
  ext w
  rw [G.mem_scc, G.mem_scc]
  exact ⟨fun huw => G.stronglyConnected_trans (G.stronglyConnected_symm h) huw,
    fun hvw => G.stronglyConnected_trans h hvw⟩

/-- `G` has component size bounded by `c` if every strongly connected component has at most `c`
vertices. -/
def DiGraph.HasCompSizeBound {n : Nat} (G : DiGraph n) (c : Nat) : Prop :=
  ∀ u : Fin n, (G.scc u).card ≤ c

/-- **Nearness Parameter (`Definition 3.1`):**
`G.near = max_{C} max_{i, j ∈ C} |i - j|`, the maximum index spread within any strongly
connected component of `G`. -/
noncomputable def DiGraph.near {n : Nat} (G : DiGraph n) : Nat := by
  classical
  exact Finset.univ.sup fun u : Fin n =>
    (G.scc u).sup fun v : Fin n => natDist u.val v.val

/-- Any two vertices in the same strongly connected component have index distance `≤ G.near`. -/
theorem DiGraph.natDist_le_near {n : Nat} (G : DiGraph n) {u v : Fin n}
    (h : G.StronglyConnected u v) : natDist u.val v.val ≤ G.near := by
  classical
  have hv : v ∈ G.scc u := (G.mem_scc u v).mpr h
  calc
    natDist u.val v.val
      ≤ (G.scc u).sup (fun w : Fin n => natDist u.val w.val) :=
        Finset.le_sup (f := fun w : Fin n => natDist u.val w.val) hv
    _ ≤ G.near := by
        unfold DiGraph.near
        exact Finset.le_sup (f := fun u : Fin n =>
          (G.scc u).sup fun w : Fin n => natDist u.val w.val) (Finset.mem_univ u)

/-- Characterization of `G.near ≤ B`: every pair of mutually reachable vertices has
`natDist u.val v.val ≤ B`. -/
theorem DiGraph.near_le_iff {n : Nat} (G : DiGraph n) (B : Nat) :
    G.near ≤ B ↔ ∀ u v : Fin n, G.StronglyConnected u v → natDist u.val v.val ≤ B := by
  classical
  constructor
  · intro h u v huv
    exact (G.natDist_le_near huv).trans h
  · intro h
    unfold DiGraph.near
    refine Finset.sup_le fun u _ => Finset.sup_le fun v hv => ?_
    exact h u v ((G.mem_scc u v).mp hv)

/-! ## Section 3: Direct Constructive Layered `NCABP` for `C-perm(G)` and `C-det(G)` -/

/-- The set of vertices in components already entered strictly before cut `k`:
`Explored G k = { v | ∃ u < k, StronglyConnected u v }`. -/
noncomputable def exploredSet {n : Nat} (G : DiGraph n) (k : Nat) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ u : Fin n, u.val < k ∧ G.StronglyConnected u v)

/-- The frontier set of vertices `v ≥ k` whose component was already entered before cut `k`:
`Pending G k = { v | k ≤ v ∧ ∃ u < k, StronglyConnected u v }`. -/
noncomputable def pendingSet {n : Nat} (G : DiGraph n) (k : Nat) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => k ≤ v.val ∧ ∃ u : Fin n, u.val < k ∧ G.StronglyConnected u v)

/-- Predicate stating that vertex `v` is the minimum-indexed vertex of its SCC in `G`. -/
def isSccMin {n : Nat} (G : DiGraph n) (v : Fin n) : Prop :=
  ∀ u : Fin n, G.StronglyConnected u v → v.val ≤ u.val

/-- Membership in `exploredSet G k`. -/
theorem mem_exploredSet {n : Nat} (G : DiGraph n) (k : Nat) (v : Fin n) :
    v ∈ exploredSet G k ↔ ∃ u : Fin n, u.val < k ∧ G.StronglyConnected u v := by
  classical
  simp [exploredSet]

/-- Membership in `pendingSet G k`. -/
theorem mem_pendingSet {n : Nat} (G : DiGraph n) (k : Nat) (v : Fin n) :
    v ∈ pendingSet G k ↔ k ≤ v.val ∧ ∃ u : Fin n, u.val < k ∧ G.StronglyConnected u v := by
  classical
  simp [pendingSet]

/-- `pendingSet G 0 = ∅`. -/
theorem pendingSet_zero {n : Nat} (G : DiGraph n) : pendingSet G 0 = ∅ := by
  ext v
  simp [mem_pendingSet]

/-- `pendingSet G n = ∅`. -/
theorem pendingSet_full {n : Nat} (G : DiGraph n) : pendingSet G n = ∅ := by
  ext v
  rw [mem_pendingSet]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hle
  omega

/-- `exploredSet G 0 = ∅`. -/
theorem exploredSet_zero {n : Nat} (G : DiGraph n) : exploredSet G 0 = ∅ := by
  ext v
  simp [mem_exploredSet]

/-- `exploredSet G n = Finset.univ`. -/
theorem exploredSet_full {n : Nat} (G : DiGraph n) : exploredSet G n = Finset.univ := by
  ext v
  simp only [mem_exploredSet, Finset.mem_univ, iff_true]
  exact ⟨v, v.isLt, G.stronglyConnected_refl v⟩

/-- **Tight Frontier Cardinality Bound (`pendingSet_card_le_near`):**
At every cut `k`, `|Pending G k| ≤ G.near`. Every `v ∈ Pending G k` satisfies
`k ≤ v.val < k + G.near`, injecting `Pending G k` into `Fin G.near`. -/
theorem pendingSet_card_le_near {n : Nat} (G : DiGraph n) (k : Nat) :
    (pendingSet G k).card ≤ G.near := by
  have hinj : ∀ v ∈ pendingSet G k, v.val - k < G.near := by
    intro v hv
    obtain ⟨hkv, u, huk, huv⟩ := (mem_pendingSet G k v).mp hv
    have hd := G.natDist_le_near huv
    have hle : u.val ≤ v.val := by omega
    simp only [natDist, hle, ↓reduceIte] at hd
    omega
  let f : Fin n → Nat := fun v => v.val - k
  have hsub : (pendingSet G k).image f ⊆ Finset.range G.near := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hinj v hv)
  have hf_inj : Set.InjOn f (pendingSet G k) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 := ((mem_pendingSet G k v₁).mp hv₁).1
    have h2 := ((mem_pendingSet G k v₂).mp hv₂).1
    apply Fin.ext
    dsimp [f] at heq
    omega
  calc
    (pendingSet G k).card
      = ((pendingSet G k).image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (Finset.range G.near).card := Finset.card_le_card hsub
    _ = G.near := Finset.card_range G.near

/-- Frontier state type at layer `k`: for every pending vertex `v ∈ pendingSet G k`, stores its
chosen outgoing neighbor inside `G.scc v`. -/
abbrev PendingState {n : Nat} (G : DiGraph n) (k : Nat) : Type :=
  (v : { x : Fin n // x ∈ pendingSet G k }) → { y : Fin n // y ∈ G.scc v.1 }

/-- Exact cardinality of `PendingState G k` equals `∏ v ∈ pendingSet G k, (G.scc v).card`. -/
theorem card_pendingState {n : Nat} (G : DiGraph n) (k : Nat) :
    Fintype.card (PendingState G k) = ∏ v ∈ pendingSet G k, (G.scc v).card := by
  classical
  rw [Fintype.card_pi]
  rw [← Finset.prod_attach (pendingSet G k) (fun v => (G.scc v).card)]
  apply Finset.prod_congr rfl
  intro v _
  exact Fintype.card_coe (G.scc v.1)

/-- Under `G.HasCompSizeBound c`, `Fintype.card (PendingState G k) ≤ c ^ (pendingSet G k).card`. -/
theorem card_pendingState_le_pow_pending {n c : Nat} (G : DiGraph n)
    (hc : G.HasCompSizeBound c) (k : Nat) :
    Fintype.card (PendingState G k) ≤ c ^ (pendingSet G k).card := by
  rw [card_pendingState]
  calc
    ∏ v ∈ pendingSet G k, (G.scc v).card
      ≤ ∏ _v ∈ pendingSet G k, c := Finset.prod_le_prod fun v _ => hc v
    _ = c ^ (pendingSet G k).card := by rw [Finset.prod_const]

/-- Under `G.HasCompSizeBound c` (`1 ≤ c`), `Fintype.card (PendingState G k) ≤ c ^ G.near`. -/
theorem card_pendingState_le_pow_near {n c : Nat} (G : DiGraph n)
    (hc : G.HasCompSizeBound c) (hc1 : 1 ≤ c) (k : Nat) :
    Fintype.card (PendingState G k) ≤ c ^ G.near :=
  (card_pendingState_le_pow_pending G hc k).trans
    (Nat.pow_le_pow_right hc1 (pendingSet_card_le_near G k))

/-- Canonical equivalence `PendingState G k ≃ Fin (Fintype.card (PendingState G k))`. -/
noncomputable def pendingStateEquiv {n : Nat} (G : DiGraph n) (k : Nat) :
    PendingState G k ≃ Fin (Fintype.card (PendingState G k)) :=
  Fintype.equivFin (PendingState G k)

/-- Extending a function `f : Fin n → Fin n` on a `Finset (Fin n)` `S` by the identity outside `S`
yields a permutation whenever `f` is injective on `S` and maps `S` into `S`. -/
noncomputable def extendPermOnFinset {n : Nat} (S : Finset (Fin n)) (f : Fin n → Fin n)
    (hmap : ∀ x ∈ S, f x ∈ S) (hinj : Set.InjOn f S) : Equiv.Perm (Fin n) := by
  classical
  refine Equiv.ofBijective (fun x => if x ∈ S then f x else x)
    (Finite.injective_iff_bijective.mp ?_)
  intro x y hxy
  dsimp only at hxy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [hx, hy, ↓reduceIte] at hxy
    exact hinj hx hy hxy
  · simp only [hx, hy, ↓reduceIte] at hxy
    exact absurd (hxy ▸ hmap x hx) hy
  · simp only [hx, hy, ↓reduceIte] at hxy
    exact absurd (hxy.symm ▸ hmap y hy) hx
  · simpa [hx, hy] using hxy

/-- Application of `extendPermOnFinset` inside `S`. -/
theorem extendPermOnFinset_apply_mem {n : Nat} {S : Finset (Fin n)} {f : Fin n → Fin n}
    (hmap : ∀ x ∈ S, f x ∈ S) (hinj : Set.InjOn f S) {x : Fin n} (hx : x ∈ S) :
    extendPermOnFinset S f hmap hinj x = f x := by
  classical
  simp [extendPermOnFinset, hx]

/-- Application of `extendPermOnFinset` outside `S`. -/
theorem extendPermOnFinset_apply_notMem {n : Nat} {S : Finset (Fin n)} {f : Fin n → Fin n}
    (hmap : ∀ x ∈ S, f x ∈ S) (hinj : Set.InjOn f S) {x : Fin n} (hx : x ∉ S) :
    extendPermOnFinset S f hmap hinj x = x := by
  classical
  simp [extendPermOnFinset, hx]

/-- A partial cycle cover on `exploredSet G k` compatible with prefix word `u : Fin k → Fin (n * n)`
and frontier state `s : PendingState G k`: a permutation `σ` supported on `exploredSet G k`
that preserves SCCs, uses only edges of `G` inside `exploredSet G k`, emits `u` on rows `< k`,
and matches `s` on `pendingSet G k`. -/
def MatchesExplored {n : Nat} (G : DiGraph n) (k : Nat) (hk : k ≤ n)
    (u : Fin k → Fin (n * n)) (s : PendingState G k) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ v : Fin n, v ∉ exploredSet G k → σ v = v) ∧
  (∀ v : Fin n, v ∈ exploredSet G k → G.StronglyConnected v (σ v) ∧ G.adj v (σ v) = true) ∧
  (∀ i : Fin k, u i = matVarIdx n ⟨i.val, by omega⟩ (σ ⟨i.val, by omega⟩)) ∧
  (∀ v : { x : Fin n // x ∈ pendingSet G k }, (s v).1 = σ v.1)

/-- `MatchesExplored` uniquely determines `σ`. -/
theorem MatchesExplored.unique {n : Nat} {G : DiGraph n} {k : Nat} {hk : k ≤ n}
    {u : Fin k → Fin (n * n)} {s : PendingState G k} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h1 : MatchesExplored G k hk u s σ₁) (h2 : MatchesExplored G k hk u s σ₂) :
    σ₁ = σ₂ := by
  ext v
  by_cases hvE : v ∈ exploredSet G k
  · by_cases hvk : v.val < k
    · have hu1 := h1.2.2.1 ⟨v.val, hvk⟩
      have hu2 := h2.2.2.1 ⟨v.val, hvk⟩
      have heq := (matVarIdx_injective n (hu1.symm.trans hu2)).2
      exact congrArg Fin.val heq
    · have hvP : v ∈ pendingSet G k := by
        rw [mem_pendingSet]
        exact ⟨by omega, (mem_exploredSet G k v).mp hvE⟩
      have hs1 := h1.2.2.2 ⟨v, hvP⟩
      have hs2 := h2.2.2.2 ⟨v, hvP⟩
      exact congrArg Fin.val (hs1.symm.trans hs2)
  · rw [h1.1 v hvE, h2.1 v hvE]

/-- Helper: when `⟨k, hk⟩` is the minimum of its SCC, `exploredSet G (k + 1)` is the disjoint
union of `exploredSet G k` and `G.scc ⟨k, hk⟩`. -/
private theorem exploredSet_succ_of_isSccMin {n : Nat} (G : DiGraph n) {k : Nat} (hk : k < n)
    (hmin : isSccMin G ⟨k, hk⟩) :
    exploredSet G (k + 1) = exploredSet G k ∪ G.scc ⟨k, hk⟩ ∧
    Disjoint (exploredSet G k) (G.scc ⟨k, hk⟩) := by
  constructor
  · ext v
    rw [mem_exploredSet, Finset.mem_union, mem_exploredSet, G.mem_scc]
    constructor
    · rintro ⟨u, huk, huv⟩
      by_cases hlt : u.val < k
      · left; exact ⟨u, hlt, huv⟩
      · have heq : u = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst heq
        right; exact huv
    · rintro (⟨u, huk, huv⟩ | hkv)
      · exact ⟨u, by omega, huv⟩
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hkv⟩
  · rw [Finset.disjoint_left]
    intro v hvE hvC
    obtain ⟨u, huk, huv⟩ := (mem_exploredSet G k v).mp hvE
    have hkv := (G.mem_scc ⟨k, hk⟩ v).mp hvC
    have hu_le := hmin u (G.stronglyConnected_trans huv (G.stronglyConnected_symm hkv))
    dsimp at hu_le
    omega

/-- Helper: when `⟨k, hk⟩` is NOT the minimum of its SCC, `exploredSet G (k + 1) = exploredSet G k`
and `⟨k, hk⟩ ∈ pendingSet G k`. -/
private theorem exploredSet_succ_of_not_isSccMin {n : Nat} (G : DiGraph n) {k : Nat} (hk : k < n)
    (hnmin : ¬ isSccMin G ⟨k, hk⟩) :
    exploredSet G (k + 1) = exploredSet G k ∧ ⟨k, hk⟩ ∈ pendingSet G k := by
  have hex : ∃ u : Fin n, u.val < k ∧ G.StronglyConnected u ⟨k, hk⟩ := by
    unfold isSccMin at hnmin
    push Not at hnmin
    obtain ⟨u, hu, hlt⟩ := hnmin
    exact ⟨u, hlt, hu⟩
  constructor
  · ext v
    rw [mem_exploredSet, mem_exploredSet]
    constructor
    · rintro ⟨u, huk, huv⟩
      by_cases hlt : u.val < k
      · exact ⟨u, hlt, huv⟩
      · have heq : u = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst heq
        obtain ⟨w, hwk, hwk_sc⟩ := hex
        exact ⟨w, hwk, G.stronglyConnected_trans hwk_sc huv⟩
    · rintro ⟨u, huk, huv⟩
      exact ⟨u, by omega, huv⟩
  · rw [mem_pendingSet]
    exact ⟨le_refl k, hex⟩

/-- Helper: when `⟨k, hk⟩` is the minimum of its SCC, `pendingSet G k ⊆ pendingSet G (k + 1)` and
`G.scc ⟨k, hk⟩ \ {⟨k, hk⟩} ⊆ pendingSet G (k + 1)`. -/
private theorem pendingSet_succ_of_isSccMin {n : Nat} (G : DiGraph n) {k : Nat} (hk : k < n)
    (hmin : isSccMin G ⟨k, hk⟩) :
    ∀ v : Fin n, v ∈ pendingSet G (k + 1) ↔
      v ∈ pendingSet G k ∨ (v ∈ G.scc ⟨k, hk⟩ ∧ v ≠ ⟨k, hk⟩) := by
  intro v
  rw [mem_pendingSet, mem_pendingSet, G.mem_scc]
  constructor
  · rintro ⟨hv1, u, huk, huv⟩
    by_cases hlt : u.val < k
    · left; exact ⟨by omega, u, hlt, huv⟩
    · have heq : u = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      subst heq
      right
      refine ⟨huv, fun hvk => ?_⟩
      subst hvk; dsimp at hv1; omega
  · rintro (⟨hvk, u, huk, huv⟩ | ⟨hkv, hne⟩)
    · have hvnk : v ≠ ⟨k, hk⟩ := by
        intro hveq
        subst hveq
        have hle := hmin u huv
        dsimp at hle
        omega
      have hgt : k + 1 ≤ v.val := by
        have hvalne : v.val ≠ k := fun h => hvnk (Fin.ext h)
        omega
      exact ⟨hgt, u, by omega, huv⟩
    · have hge : k ≤ v.val := hmin v (G.stronglyConnected_symm hkv)
      have hvalne : v.val ≠ k := fun h => hne (Fin.ext h)
      exact ⟨by omega, ⟨k, hk⟩, Nat.lt_succ_self k, hkv⟩

/-- Helper: when `⟨k, hk⟩` is NOT the minimum of its SCC, `pendingSet G (k + 1)` is
`(pendingSet G k).erase ⟨k, hk⟩`. -/
private theorem pendingSet_succ_of_not_isSccMin {n : Nat} (G : DiGraph n) {k : Nat} (hk : k < n)
    (hnmin : ¬ isSccMin G ⟨k, hk⟩) :
    ∀ v : Fin n, v ∈ pendingSet G (k + 1) ↔ v ∈ pendingSet G k ∧ v ≠ ⟨k, hk⟩ := by
  have ⟨hE, _⟩ := exploredSet_succ_of_not_isSccMin G hk hnmin
  intro v
  rw [mem_pendingSet, mem_pendingSet]
  have hmem : (∃ u : Fin n, u.val < k + 1 ∧ G.StronglyConnected u v) ↔
      (∃ u : Fin n, u.val < k ∧ G.StronglyConnected u v) := by
    rw [← mem_exploredSet G (k + 1) v, ← mem_exploredSet G k v, hE]
  rw [hmem]
  constructor
  · rintro ⟨hv1, hex⟩
    refine ⟨⟨by omega, hex⟩, fun hveq => ?_⟩
    subst hveq; dsimp at hv1; omega
  · rintro ⟨⟨hvk, hex⟩, hne⟩
    have hvalne : v.val ≠ k := fun h => hne (Fin.ext h)
    exact ⟨by omega, hex⟩

/-- Transition weight for `sccPendingABP` at layer `k < n` on matrix variable `var`, moving from
frontier state `s : PendingState G k` to frontier state `t : PendingState G (k + 1)`. -/
noncomputable def sccStepWeight (F : Type*) [CommRing F] {n : Nat}
    (G : DiGraph n) (isDet : Bool) (k : Nat) (hk : k < n) (var : Fin (n * n))
    (s : PendingState G k) (t : PendingState G (k + 1)) : F := by
  classical
  let kv : Fin n := ⟨k, hk⟩
  exact
    if hmin : isSccMin G kv then
      if hcond :
        ∃ (c : Fin n) (σC : Equiv.Perm (Fin n)),
          var = matVarIdx n kv c ∧
          (∀ v : Fin n, v ∉ G.scc kv → σC v = v) ∧
          (∀ v : Fin n, v ∈ G.scc kv → G.StronglyConnected v (σC v) ∧ G.adj v (σC v) = true) ∧
          σC kv = c ∧
          (∀ v : { x : Fin n // x ∈ pendingSet G k },
            (t ⟨v.1, (pendingSet_succ_of_isSccMin G hk hmin v.1).mpr (Or.inl v.2)⟩).1 = (s v).1) ∧
          (∀ v : Fin n, (hvC : v ∈ G.scc kv) → (hvne : v ≠ kv) →
            (t ⟨v, (pendingSet_succ_of_isSccMin G hk hmin v).mpr (Or.inr ⟨hvC, hvne⟩)⟩).1 = σC v)
      then
        if isDet then ((Equiv.Perm.sign (Classical.choose (Classical.choose_spec hcond)) : ℤ) : F)
        else 1
      else 0
    else
      if
        var = matVarIdx n kv (s ⟨kv, (exploredSet_succ_of_not_isSccMin G hk hmin).2⟩).1 ∧
        (∀ v : { x : Fin n // x ∈ pendingSet G (k + 1) },
          (t v).1 = (s ⟨v.1, ((pendingSet_succ_of_not_isSccMin G hk hmin v.1).mp v.2).1⟩).1)
      then 1
      else 0

/-- **Direct Constructive SCC-Frontier Layered `NCABP` (`sccPendingABP`):**
Computes `graphCayleyPerm F G` (when `isDet = false`) or `graphCayleyDet F G` (when
`isDet = true`) with exact layer-`k` width `∏ v ∈ pendingSet G k, (G.scc v).card ≤ c ^ G.near`. -/
noncomputable def sccPendingABP (F : Type*) [CommRing F] {n : Nat}
    (G : DiGraph n) (isDet : Bool) : NCABP F (n * n) n where
  width k := Fintype.card (PendingState G k.val)
  init := fun _ => 1
  final := fun _ => 1
  edge k hk var :=
    Matrix.of fun p q =>
      sccStepWeight F G isDet k hk var
        ((pendingStateEquiv G k).symm p)
        ((pendingStateEquiv G (k + 1)).symm q)

/-- Exact layer-`k` width of `sccPendingABP F G isDet`. -/
theorem sccPendingABP_width (F : Type*) [CommRing F] {n : Nat}
    (G : DiGraph n) (isDet : Bool) (k : Fin (n + 1)) :
    (sccPendingABP F G isDet).width k = ∏ v ∈ pendingSet G k.val, (G.scc v).card :=
  card_pendingState G k.val

/-- Helper: in `sccStepWeight` Case 1 (`isSccMin`), `σC` is uniquely determined by `(var, t)`. -/
private theorem sccStepWeight_perm_unique {n : Nat} (G : DiGraph n) {k : Nat} (hk : k < n)
    (hmin : isSccMin G ⟨k, hk⟩) (var : Fin (n * n)) (t : PendingState G (k + 1))
    {c₁ c₂ : Fin n} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hc1 : var = matVarIdx n ⟨k, hk⟩ c₁) (hc2 : var = matVarIdx n ⟨k, hk⟩ c₂)
    (hout1 : ∀ v, v ∉ G.scc ⟨k, hk⟩ → σ₁ v = v) (hout2 : ∀ v, v ∉ G.scc ⟨k, hk⟩ → σ₂ v = v)
    (hk1 : σ₁ ⟨k, hk⟩ = c₁) (hk2 : σ₂ ⟨k, hk⟩ = c₂)
    (ht1 : ∀ v (hvC : v ∈ G.scc ⟨k, hk⟩) (hvne : v ≠ ⟨k, hk⟩),
      (t ⟨v, (pendingSet_succ_of_isSccMin G hk hmin v).mpr (Or.inr ⟨hvC, hvne⟩)⟩).1 = σ₁ v)
    (ht2 : ∀ v (hvC : v ∈ G.scc ⟨k, hk⟩) (hvne : v ≠ ⟨k, hk⟩),
      (t ⟨v, (pendingSet_succ_of_isSccMin G hk hmin v).mpr (Or.inr ⟨hvC, hvne⟩)⟩).1 = σ₂ v) :
    σ₁ = σ₂ := by
  have hc : c₁ = c₂ := (matVarIdx_injective n (hc1.symm.trans hc2)).2
  ext v
  by_cases hvC : v ∈ G.scc ⟨k, hk⟩
  · by_cases hvk : v = ⟨k, hk⟩
    · subst hvk; rw [hk1, hk2, hc]
    · have := (ht1 v hvC hvk).symm.trans (ht2 v hvC hvk)
      exact congrArg Fin.val this
  · rw [hout1 v hvC, hout2 v hvC]

/-- Exact `prefixVec` invariant of `sccPendingABP F G isDet`:
- if `σ` satisfies `MatchesExplored G k hk u s σ`, then
  `prefixVec k hk u (pendingStateEquiv G k s) = if isDet then sign(σ) else 1`;
- otherwise `prefixVec k hk u (pendingStateEquiv G k s) = 0`. -/
private theorem sccPendingABP_prefixVec_spec (F : Type*) [CommRing F] {n : Nat}
    (G : DiGraph n) (isDet : Bool) :
    ∀ (k : Nat) (hk : k ≤ n) (u : Fin k → Fin (n * n)) (s : PendingState G k),
      (∀ σ : Equiv.Perm (Fin n), MatchesExplored G k hk u s σ →
        (sccPendingABP F G isDet).prefixVec k hk u (pendingStateEquiv G k s) =
          if isDet then ((Equiv.Perm.sign σ : ℤ) : F) else 1) ∧
      ((¬ ∃ σ : Equiv.Perm (Fin n), MatchesExplored G k hk u s σ) →
        (sccPendingABP F G isDet).prefixVec k hk u (pendingStateEquiv G k s) = 0)
  | 0, _, u, s => by
      have hpre :
          (sccPendingABP F G isDet).prefixVec 0 (Nat.zero_le n) u (pendingStateEquiv G 0 s) = 1 := by
        rw [NCABP.prefixVec, NCABP.evalPrefix, Matrix.vecMul_one]
        rfl
      constructor
      · intro σ hσ
        have hσ1 : σ = 1 := by
          ext v
          have hvnot : v ∉ exploredSet G 0 := by rw [exploredSet_zero]; exact Finset.notMem_empty v
          exact congrArg Fin.val (hσ.1 v hvnot)
        subst hσ1
        rw [hpre]
        cases isDet <;> simp
      · intro hno
        exfalso
        apply hno
        refine ⟨1, fun _ _ => rfl, fun v hv => ?_, fun i => Fin.elim0 i, fun v => ?_⟩
        · rw [exploredSet_zero] at hv; exact absurd hv (Finset.notMem_empty v)
        · have hv := (mem_pendingSet G 0 v.1).mp v.2
          simp at hv
  | k + 1, hk, u, t => by
      classical
      let u' : Fin k → Fin (n * n) := fun i => u i.castSucc
      let var : Fin (n * n) := u ⟨k, Nat.lt_succ_self k⟩
      let kv : Fin n := ⟨k, hk⟩
      have hstep :
          (sccPendingABP F G isDet).prefixVec (k + 1) hk u (pendingStateEquiv G (k + 1) t) =
          ∑ s : PendingState G k,
            (sccPendingABP F G isDet).prefixVec k (Nat.le_of_succ_le hk) u'
              (pendingStateEquiv G k s) *
              sccStepWeight F G isDet k hk var s t := by
        unfold NCABP.prefixVec
        rw [NCABP.evalPrefix, ← Matrix.vecMul_vecMul]
        change ∑ p : Fin (Fintype.card (PendingState G k)),
            (sccPendingABP F G isDet).prefixVec k (Nat.le_of_succ_le hk) u' p *
              (sccPendingABP F G isDet).edge k hk var p (pendingStateEquiv G (k + 1) t) = _
        rw [← (pendingStateEquiv G k).sum_comp]
        congr 1; funext s; congr 1
        simp [sccPendingABP]
      by_cases hmin : isSccMin G kv
      · -- Case 1: `k` starts a new SCC `G.scc kv`.
        have ⟨hEunion, hEdisj⟩ := exploredSet_succ_of_isSccMin G hk hmin
        let s0 : PendingState G k := fun v =>
          t ⟨v.1, (pendingSet_succ_of_isSccMin G hk hmin v.1).mpr (Or.inl v.2)⟩
        have honly_s0 : ∀ s : PendingState G k, s ≠ s0 →
            sccStepWeight F G isDet k hk var s t = 0 := by
          intro s hsne
          unfold sccStepWeight
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hmin)]
          rw [dite_eq_right_of_eq_false (eq_false ?_)]
          rintro ⟨_, _, _, _, _, _, hst, _⟩
          apply hsne
          funext v
          apply Subtype.ext
          exact (hst v).symm
        have hsum_s0 :
            (sccPendingABP F G isDet).prefixVec (k + 1) hk u (pendingStateEquiv G (k + 1) t) =
            (sccPendingABP F G isDet).prefixVec k (Nat.le_of_succ_le hk) u'
              (pendingStateEquiv G k s0) * sccStepWeight F G isDet k hk var s0 t := by
          rw [hstep, Finset.sum_eq_single s0]
          · intro s _ hsne; rw [honly_s0 s hsne, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        constructor
        · intro σ hσ
          -- Decompose `σ` into `σE` on `exploredSet G k` and `σC` on `G.scc kv`.
          have hσE_map : ∀ x ∈ exploredSet G k, σ x ∈ exploredSet G k := by
            intro x hx
            have hsc := (hσ.2.1 x (by rw [hEunion]; exact Finset.mem_union_left _ hx)).1
            obtain ⟨w, hwk, hwx⟩ := (mem_exploredSet G k x).mp hx
            exact (mem_exploredSet G k (σ x)).mpr ⟨w, hwk, G.stronglyConnected_trans hwx hsc⟩
          have hσC_map : ∀ x ∈ G.scc kv, σ x ∈ G.scc kv := by
            intro x hx
            have hsc := (hσ.2.1 x (by rw [hEunion]; exact Finset.mem_union_right _ hx)).1
            exact (G.mem_scc kv (σ x)).mpr
              (G.stronglyConnected_trans ((G.mem_scc kv x).mp hx) hsc)
          let σE : Equiv.Perm (Fin n) :=
            extendPermOnFinset (exploredSet G k) σ hσE_map (σ.injective.injOn)
          let σC : Equiv.Perm (Fin n) :=
            extendPermOnFinset (G.scc kv) σ hσC_map (σ.injective.injOn)
          have hσ_mul : σE * σC = σ := by
            ext x
            simp only [Equiv.Perm.mul_apply]
            by_cases hxE : x ∈ exploredSet G k
            · have hxnotC : x ∉ G.scc kv := Finset.disjoint_left.mp hEdisj hxE
              rw [extendPermOnFinset_apply_notMem hσC_map (σ.injective.injOn) hxnotC,
                extendPermOnFinset_apply_mem hσE_map (σ.injective.injOn) hxE]
            · by_cases hxC : x ∈ G.scc kv
              · have hσxnotE : σ x ∉ exploredSet G k :=
                  Finset.disjoint_right.mp hEdisj (hσC_map x hxC)
                rw [extendPermOnFinset_apply_mem hσC_map (σ.injective.injOn) hxC,
                  extendPermOnFinset_apply_notMem hσE_map (σ.injective.injOn) hσxnotE]
              · have hxnot : x ∉ exploredSet G (k + 1) := by
                  rw [hEunion, Finset.mem_union, not_or]
                  exact ⟨hxE, hxC⟩
                rw [extendPermOnFinset_apply_notMem hσC_map (σ.injective.injOn) hxC,
                  extendPermOnFinset_apply_notMem hσE_map (σ.injective.injOn) hxE,
                  hσ.1 x hxnot]
          have hME : MatchesExplored G k (Nat.le_of_succ_le hk) u' s0 σE := by
            refine ⟨fun v hv => extendPermOnFinset_apply_notMem hσE_map _ hv,
              fun v hv => ?_, fun i => ?_, fun v => ?_⟩
            · rw [extendPermOnFinset_apply_mem hσE_map _ hv]
              exact hσ.2.1 v (by rw [hEunion]; exact Finset.mem_union_left _ hv)
            · have hiE : (⟨i.val, by omega⟩ : Fin n) ∈ exploredSet G k :=
                (mem_exploredSet G k _).mpr
                  ⟨⟨i.val, by omega⟩, i.isLt, G.stronglyConnected_refl _⟩
              rw [extendPermOnFinset_apply_mem hσE_map _ hiE]
              exact hσ.2.2.1 i.castSucc
            · have hvE : v.1 ∈ exploredSet G k :=
                (mem_exploredSet G k v.1).mpr ((mem_pendingSet G k v.1).mp v.2).2
              rw [extendPermOnFinset_apply_mem hσE_map _ hvE]
              exact hσ.2.2.2 ⟨v.1, (pendingSet_succ_of_isSccMin G hk hmin v.1).mpr (Or.inl v.2)⟩
          have hih := (sccPendingABP_prefixVec_spec F G isDet k (Nat.le_of_succ_le hk) u' s0).1 σE hME
          have hcond :
              ∃ (c : Fin n) (σC' : Equiv.Perm (Fin n)),
                var = matVarIdx n kv c ∧
                (∀ v : Fin n, v ∉ G.scc kv → σC' v = v) ∧
                (∀ v : Fin n, v ∈ G.scc kv →
                  G.StronglyConnected v (σC' v) ∧ G.adj v (σC' v) = true) ∧
                σC' kv = c ∧
                (∀ v : { x : Fin n // x ∈ pendingSet G k },
                  (t ⟨v.1, (pendingSet_succ_of_isSccMin G hk hmin v.1).mpr (Or.inl v.2)⟩).1 =
                    (s0 v).1) ∧
                (∀ v : Fin n, (hvC : v ∈ G.scc kv) → (hvne : v ≠ kv) →
                  (t ⟨v, (pendingSet_succ_of_isSccMin G hk hmin v).mpr (Or.inr ⟨hvC, hvne⟩)⟩).1 =
                    σC' v) := by
            refine ⟨σ kv, σC, hσ.2.2.1 ⟨k, Nat.lt_succ_self k⟩,
              fun v hv => extendPermOnFinset_apply_notMem hσC_map _ hv,
              fun v hv => ?_,
              extendPermOnFinset_apply_mem hσC_map _ (G.self_mem_scc kv),
              fun _ => rfl,
              fun v hvC hvne => ?_⟩
            · rw [extendPermOnFinset_apply_mem hσC_map _ hv]
              exact hσ.2.1 v (by rw [hEunion]; exact Finset.mem_union_right _ hv)
            · rw [extendPermOnFinset_apply_mem hσC_map _ hvC]
              exact hσ.2.2.2 ⟨v, (pendingSet_succ_of_isSccMin G hk hmin v).mpr (Or.inr ⟨hvC, hvne⟩)⟩
          have hw : sccStepWeight F G isDet k hk var s0 t =
              if isDet then ((Equiv.Perm.sign σC : ℤ) : F) else 1 := by
            unfold sccStepWeight
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hmin), dite_eq_left_of_eq_true (eq_true hcond)]
            set cW := Classical.choose hcond
            set σW := Classical.choose (Classical.choose_spec hcond)
            have hW := Classical.choose_spec (Classical.choose_spec hcond)
            have hσeq : σW = σC :=
              sccStepWeight_perm_unique G hk hmin var t hW.1 (hσ.2.2.1 ⟨k, Nat.lt_succ_self k⟩)
                hW.2.1 (fun v hv => extendPermOnFinset_apply_notMem hσC_map _ hv)
                hW.2.2.2.1 (extendPermOnFinset_apply_mem hσC_map _ (G.self_mem_scc kv))
                hW.2.2.2.2.2 (fun v hvC hvne => by
                  rw [extendPermOnFinset_apply_mem hσC_map _ hvC]
                  exact hσ.2.2.2 ⟨v, (pendingSet_succ_of_isSccMin G hk hmin v).mpr
                    (Or.inr ⟨hvC, hvne⟩)⟩)
            rw [hσeq]
          rw [hsum_s0, hih, hw]
          cases isDet
          · simp
          · simp only [↓reduceIte]
            rw [← hσ_mul, map_mul, Units.val_mul, Int.cast_mul]
        · intro hno
          rw [hsum_s0]
          by_cases hpre0 :
              (sccPendingABP F G isDet).prefixVec k (Nat.le_of_succ_le hk) u'
                (pendingStateEquiv G k s0) = 0
          · rw [hpre0, zero_mul]
          · have hexE : ∃ σE, MatchesExplored G k (Nat.le_of_succ_le hk) u' s0 σE := by
              by_contra hnone
              exact hpre0 ((sccPendingABP_prefixVec_spec F G isDet k (Nat.le_of_succ_le hk) u' s0).2
                hnone)
            obtain ⟨σE, hME⟩ := hexE
            have hw0 : sccStepWeight F G isDet k hk var s0 t = 0 := by
              unfold sccStepWeight
              dsimp only
              rw [dite_eq_left_of_eq_true (eq_true hmin), dite_eq_right_of_eq_false (eq_false ?_)]
              rintro ⟨c, σC, hvar, hCout, hCin, hCk, _, hCt⟩
              apply hno
              refine ⟨σE * σC, ?_, ?_, ?_, ?_⟩
              · intro v hv
                have hvE : v ∉ exploredSet G k := fun h =>
                  hv (by rw [hEunion]; exact Finset.mem_union_left _ h)
                have hvC : v ∉ G.scc kv := fun h =>
                  hv (by rw [hEunion]; exact Finset.mem_union_right _ h)
                simp only [Equiv.Perm.mul_apply, hCout v hvC, hME.1 v hvE]
              · intro v hv
                rw [hEunion, Finset.mem_union] at hv
                rcases hv with hvE | hvC
                · have hvnotC : v ∉ G.scc kv := Finset.disjoint_left.mp hEdisj hvE
                  simp only [Equiv.Perm.mul_apply, hCout v hvnotC]
                  exact hME.2.1 v hvE
                · have hσCv : σC v ∈ G.scc kv :=
                    (G.mem_scc kv (σC v)).mpr
                      (G.stronglyConnected_trans ((G.mem_scc kv v).mp hvC) (hCin v hvC).1)
                  have hσCvnotE : σC v ∉ exploredSet G k :=
                    Finset.disjoint_right.mp hEdisj hσCv
                  simp only [Equiv.Perm.mul_apply, hME.1 (σC v) hσCvnotE]
                  exact hCin v hvC
              · intro i
                refine Fin.lastCases ?_ ?_ i
                · have hσCk : σC kv ∈ G.scc kv :=
                    (G.mem_scc kv (σC kv)).mpr (hCin kv (G.self_mem_scc kv)).1
                  have hσCknotE : σC kv ∉ exploredSet G k :=
                    Finset.disjoint_right.mp hEdisj hσCk
                  change var = matVarIdx n kv (σE (σC kv))
                  rw [hME.1 (σC kv) hσCknotE, hCk, hvar]
                · intro j
                  have hjE : (⟨j.val, by omega⟩ : Fin n) ∈ exploredSet G k :=
                    (mem_exploredSet G k _).mpr
                      ⟨⟨j.val, by omega⟩, j.isLt, G.stronglyConnected_refl _⟩
                  have hjnotC : (⟨j.val, by omega⟩ : Fin n) ∉ G.scc kv :=
                    Finset.disjoint_left.mp hEdisj hjE
                  change u' j = matVarIdx n ⟨j.val, by omega⟩ (σE (σC ⟨j.val, by omega⟩))
                  rw [hCout _ hjnotC]
                  exact hME.2.2.1 j
              · intro v
                have hvmem := (pendingSet_succ_of_isSccMin G hk hmin v.1).mp v.2
                rcases hvmem with hvP | ⟨hvC, hvne⟩
                · have hvE : v.1 ∈ exploredSet G k :=
                    (mem_exploredSet G k v.1).mpr ((mem_pendingSet G k v.1).mp hvP).2
                  have hvnotC : v.1 ∉ G.scc kv := Finset.disjoint_left.mp hEdisj hvE
                  simp only [Equiv.Perm.mul_apply, hCout v.1 hvnotC]
                  exact hME.2.2.2 ⟨v.1, hvP⟩
                · have hσCv : σC v.1 ∈ G.scc kv :=
                    (G.mem_scc kv (σC v.1)).mpr
                      (G.stronglyConnected_trans ((G.mem_scc kv v.1).mp hvC) (hCin v.1 hvC).1)
                  have hσCvnotE : σC v.1 ∉ exploredSet G k :=
                    Finset.disjoint_right.mp hEdisj hσCv
                  simp only [Equiv.Perm.mul_apply, hME.1 (σC v.1) hσCvnotE]
                  exact hCt v.1 hvC hvne
            rw [hw0, mul_zero]
      · -- Case 2: `k` belongs to an already-explored SCC (`kv ∈ pendingSet G k`).
        have ⟨hEeq, hkvP⟩ := exploredSet_succ_of_not_isSccMin G hk hmin
        constructor
        · intro σ hσ
          have hσkv_scc : σ kv ∈ G.scc kv := by
            have hkvE : kv ∈ exploredSet G (k + 1) :=
              (mem_exploredSet G (k + 1) kv).mpr ⟨kv, Nat.lt_succ_self k, G.stronglyConnected_refl kv⟩
            exact (G.mem_scc kv (σ kv)).mpr (hσ.2.1 kv hkvE).1
          let s0 : PendingState G k := fun v =>
            if hveq : v.1 = kv then
              ⟨σ kv, by rw [hveq]; exact hσkv_scc⟩
            else
              t ⟨v.1, (pendingSet_succ_of_not_isSccMin G hk hmin v.1).mpr ⟨v.2, hveq⟩⟩
          have hs0_kv : (s0 ⟨kv, hkvP⟩).1 = σ kv := by
            simp [s0]
          have hME : MatchesExplored G k (Nat.le_of_succ_le hk) u' s0 σ := by
            refine ⟨fun v hv => hσ.1 v (by rwa [hEeq]),
              fun v hv => hσ.2.1 v (by rwa [hEeq]),
              fun i => hσ.2.2.1 i.castSucc,
              fun v => ?_⟩
            by_cases hveq : v.1 = kv
            · simp only [s0, hveq, ↓reduceDIte]
            · simp only [s0, hveq, ↓reduceDIte]
              exact hσ.2.2.2 ⟨v.1, (pendingSet_succ_of_not_isSccMin G hk hmin v.1).mpr ⟨v.2, hveq⟩⟩
          have hih := (sccPendingABP_prefixVec_spec F G isDet k (Nat.le_of_succ_le hk) u' s0).1 σ hME
          rw [hstep, Finset.sum_eq_single s0]
          · have hw1 : sccStepWeight F G isDet k hk var s0 t = 1 := by
              unfold sccStepWeight
              dsimp only
              rw [dite_eq_right_of_eq_false (eq_false hmin)]
              have hcond :
                  var = matVarIdx n kv (s0 ⟨kv, hkvP⟩).1 ∧
                  (∀ v : { x : Fin n // x ∈ pendingSet G (k + 1) },
                    (t v).1 =
                      (s0 ⟨v.1, ((pendingSet_succ_of_not_isSccMin G hk hmin v.1).mp v.2).1⟩).1) := by
                refine ⟨?_, fun v => ?_⟩
                · rw [hs0_kv]; exact hσ.2.2.1 ⟨k, Nat.lt_succ_self k⟩
                · have hvne : v.1 ≠ kv := ((pendingSet_succ_of_not_isSccMin G hk hmin v.1).mp v.2).2
                  simp [s0, hvne]
              exact ite_eq_left_iff.mpr fun hn => absurd hcond hn
            rw [hih, hw1, mul_one]
          · intro s _ hsne
            have hw0 : sccStepWeight F G isDet k hk var s t = 0 := by
              unfold sccStepWeight
              dsimp only
              rw [dite_eq_right_of_eq_false (eq_false hmin)]
              split_ifs with hcond
              · exfalso
                apply hsne
                funext v
                apply Subtype.ext
                by_cases hveq : v.1 = kv
                · have hvsub : v = ⟨kv, hkvP⟩ := Subtype.ext hveq
                  subst hvsub
                  have hv1 := hcond.1
                  have hv2 : var = matVarIdx n kv (σ kv) := hσ.2.2.1 ⟨k, Nat.lt_succ_self k⟩
                  have heq := (matVarIdx_injective n (hv1.symm.trans hv2)).2
                  rw [hs0_kv]; exact heq
                · have hvP1 : v.1 ∈ pendingSet G (k + 1) :=
                    (pendingSet_succ_of_not_isSccMin G hk hmin v.1).mpr ⟨v.2, hveq⟩
                  have hts := hcond.2 ⟨v.1, hvP1⟩
                  simp only [s0, hveq, ↓reduceDIte]
                  exact hts.symm
              · rfl
            rw [hw0, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro hno
          rw [hstep]
          apply Finset.sum_eq_zero
          intro s _
          by_cases hpre0 :
              (sccPendingABP F G isDet).prefixVec k (Nat.le_of_succ_le hk) u'
                (pendingStateEquiv G k s) = 0
          · rw [hpre0, zero_mul]
          · have hex : ∃ σ, MatchesExplored G k (Nat.le_of_succ_le hk) u' s σ := by
              by_contra hnone
              exact hpre0 ((sccPendingABP_prefixVec_spec F G isDet k (Nat.le_of_succ_le hk) u' s).2
                hnone)
            obtain ⟨σ, hM⟩ := hex
            have hw0 : sccStepWeight F G isDet k hk var s t = 0 := by
              unfold sccStepWeight
              dsimp only
              rw [dite_eq_right_of_eq_false (eq_false hmin)]
              split_ifs with hcond
              · exfalso
                apply hno
                refine ⟨σ, fun v hv => hM.1 v (by rwa [← hEeq]),
                  fun v hv => hM.2.1 v (by rwa [← hEeq]),
                  fun i => ?_, fun v => ?_⟩
                · refine Fin.lastCases ?_ ?_ i
                  · change var = matVarIdx n kv (σ kv)
                    rw [hcond.1, hM.2.2.2 ⟨kv, hkvP⟩]
                  · intro j; exact hM.2.2.1 j
                · rw [hcond.2 v]
                  exact hM.2.2.2 ⟨v.1, ((pendingSet_succ_of_not_isSccMin G hk hmin v.1).mp v.2).1⟩
              · rfl
            rw [hw0, mul_zero]

/-- `sccPendingABP F G false` computes `graphCayleyPerm F G` identically. -/
theorem sccPendingABP_evalPoly_perm (F : Type*) [CommRing F] {n : Nat} (G : DiGraph n) :
    (sccPendingABP F G false).evalPoly = graphCayleyPerm F G := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (sccPendingABP F G false).evalPoly_isHomog
    (graphCayleyPerm_isHomog F G)
  intro w
  rw [NCABP.ncCoeff_evalPoly_ofFn]
  let sEmpty : PendingState G n := fun v =>
    absurd ((mem_pendingSet G n v.1).mp v.2).1 (by have := v.1.isLt; omega)
  have heval :
      (sccPendingABP F G false).evalWordCoeff w =
        (sccPendingABP F G false).prefixVec n (le_refl n) w (pendingStateEquiv G n sEmpty) := by
    unfold NCABP.evalWordCoeff NCABP.prefixVec
    rw [Matrix.dotProduct_mulVec]
    change ∑ p : Fin (Fintype.card (PendingState G n)),
        (sccPendingABP F G false).prefixVec n (le_refl n) w p * (1 : F) = _
    rw [← (pendingStateEquiv G n).sum_comp, Finset.sum_eq_single sEmpty]
    · simp; rfl
    · intro s _ hsne
      exfalso; apply hsne; funext v
      exact absurd ((mem_pendingSet G n v.1).mp v.2).1 (by have := v.1.isLt; omega)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heval]
  by_cases hex : ∃ σ : Equiv.Perm (Fin n), G.IsCycleCover σ ∧ w = permWord n σ
  · obtain ⟨σ, hcov, rfl⟩ := hex
    rw [ncCoeff_graphCayleyPerm_permWord]
    simp only [hcov, ↓reduceIte]
    have hM : MatchesExplored G n (le_refl n) (permWord n σ) sEmpty σ := by
      refine ⟨fun v hv => by rw [exploredSet_full] at hv; exact absurd (Finset.mem_univ v) hv,
        fun v _ => ⟨hcov.stronglyConnected_apply v, hcov v⟩,
        fun _ => rfl,
        fun v => absurd ((mem_pendingSet G n v.1).mp v.2).1 (by have := v.1.isLt; omega)⟩
    simpa using (sccPendingABP_prefixVec_spec F G false n (le_refl n) (permWord n σ) sEmpty).1 σ hM
  · have hzero : ncCoeff (List.ofFn w) (graphCayleyPerm F G) = 0 := by
      rw [← graphWeightPerm_one F G, graphWeightPerm, ncCoeff_sum]
      apply Finset.sum_eq_zero
      intro σ _
      split_ifs with hcov
      · rw [ncCoeff_ncMonomial]
        have hne : List.ofFn (permWord n σ) ≠ List.ofFn w := by
          intro heq
          apply hex
          refine ⟨σ, hcov, ?_⟩
          funext i
          have := congrArg (fun l => l[i.val]?) heq
          simp [i.isLt] at this
          exact this.symm
        simp [hne]
      · simp
    rw [hzero]
    apply (sccPendingABP_prefixVec_spec F G false n (le_refl n) w sEmpty).2
    rintro ⟨σ, _, hEin, hu, _⟩
    apply hex
    refine ⟨σ, fun v => (hEin v (by rw [exploredSet_full]; exact Finset.mem_univ v)).2, ?_⟩
    funext i; exact hu i

/-- `sccPendingABP F G true` computes `graphCayleyDet F G` identically. -/
theorem sccPendingABP_evalPoly_det (F : Type*) [CommRing F] {n : Nat} (G : DiGraph n) :
    (sccPendingABP F G true).evalPoly = graphCayleyDet F G := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (sccPendingABP F G true).evalPoly_isHomog
    (graphCayleyDet_isHomog F G)
  intro w
  rw [NCABP.ncCoeff_evalPoly_ofFn]
  let sEmpty : PendingState G n := fun v =>
    absurd ((mem_pendingSet G n v.1).mp v.2).1 (by have := v.1.isLt; omega)
  have heval :
      (sccPendingABP F G true).evalWordCoeff w =
        (sccPendingABP F G true).prefixVec n (le_refl n) w (pendingStateEquiv G n sEmpty) := by
    unfold NCABP.evalWordCoeff NCABP.prefixVec
    rw [Matrix.dotProduct_mulVec]
    change ∑ p : Fin (Fintype.card (PendingState G n)),
        (sccPendingABP F G true).prefixVec n (le_refl n) w p * (1 : F) = _
    rw [← (pendingStateEquiv G n).sum_comp, Finset.sum_eq_single sEmpty]
    · simp; rfl
    · intro s _ hsne
      exfalso; apply hsne; funext v
      exact absurd ((mem_pendingSet G n v.1).mp v.2).1 (by have := v.1.isLt; omega)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heval]
  by_cases hex : ∃ σ : Equiv.Perm (Fin n), G.IsCycleCover σ ∧ w = permWord n σ
  · obtain ⟨σ, hcov, rfl⟩ := hex
    rw [ncCoeff_graphCayleyDet_permWord]
    simp only [hcov, ↓reduceIte]
    have hM : MatchesExplored G n (le_refl n) (permWord n σ) sEmpty σ := by
      refine ⟨fun v hv => by rw [exploredSet_full] at hv; exact absurd (Finset.mem_univ v) hv,
        fun v _ => ⟨hcov.stronglyConnected_apply v, hcov v⟩,
        fun _ => rfl,
        fun v => absurd ((mem_pendingSet G n v.1).mp v.2).1 (by have := v.1.isLt; omega)⟩
    simpa using (sccPendingABP_prefixVec_spec F G true n (le_refl n) (permWord n σ) sEmpty).1 σ hM
  · have hzero : ncCoeff (List.ofFn w) (graphCayleyDet F G) = 0 := by
      rw [graphCayleyDet, ncCoeff_sum]
      apply Finset.sum_eq_zero
      intro σ _
      split_ifs with hcov
      · rw [ncCoeff_ncMonomial]
        have hne : List.ofFn (permWord n σ) ≠ List.ofFn w := by
          intro heq
          apply hex
          refine ⟨σ, hcov, ?_⟩
          funext i
          have := congrArg (fun l => l[i.val]?) heq
          simp [i.isLt] at this
          exact this.symm
        simp [hne]
      · simp
    rw [hzero]
    apply (sccPendingABP_prefixVec_spec F G true n (le_refl n) w sEmpty).2
    rintro ⟨σ, _, hEin, hu, _⟩
    apply hex
    refine ⟨σ, fun v => (hEin v (by rw [exploredSet_full]; exact Finset.mem_univ v)).2, ?_⟩
    funext i; exact hu i

/-- **Theorem 3.1 (Engels–Raghavendra Rao):**
For any directed graph `G` on `n` vertices with strongly connected component size bounded by
`c ≥ 1`, there exists a layered `NCABP F (n * n) n` computing `graphCayleyPerm F G` with every
layer width `≤ c ^ G.near` and total size `≤ (n + 1) * c ^ G.near`. -/
theorem er14_thm31_cayleyPerm_abp_upper (F : Type*) [CommRing F] {n c : Nat}
    (G : DiGraph n) (hc : G.HasCompSizeBound c) (hc1 : 1 ≤ c) :
    ∃ B : NCABP F (n * n) n,
      B.evalPoly = graphCayleyPerm F G ∧
      (∀ k : Fin (n + 1), B.width k ≤ c ^ G.near) ∧
      B.totalSize ≤ (n + 1) * c ^ G.near := by
  refine ⟨sccPendingABP F G false, sccPendingABP_evalPoly_perm F G, ?_, ?_⟩
  · intro k
    exact card_pendingState_le_pow_near G hc hc1 k.val
  · unfold NCABP.totalSize
    calc
      ∑ k : Fin (n + 1), (sccPendingABP F G false).width k
        ≤ ∑ _k : Fin (n + 1), c ^ G.near :=
          Finset.sum_le_sum fun k _ => card_pendingState_le_pow_near G hc hc1 k.val
      _ = (n + 1) * c ^ G.near := by simp

/-- **Corollary 3.1 (Engels–Raghavendra Rao):**
For any directed graph `G` on `n` vertices with strongly connected component size bounded by
`c ≥ 1`, there exists a layered `NCABP F (n * n) n` computing `graphCayleyDet F G` with every
layer width `≤ c ^ G.near` and total size `≤ (n + 1) * c ^ G.near`. -/
theorem er14_cor31_cayleyDet_abp_upper (F : Type*) [CommRing F] {n c : Nat}
    (G : DiGraph n) (hc : G.HasCompSizeBound c) (hc1 : 1 ≤ c) :
    ∃ B : NCABP F (n * n) n,
      B.evalPoly = graphCayleyDet F G ∧
      (∀ k : Fin (n + 1), B.width k ≤ c ^ G.near) ∧
      B.totalSize ≤ (n + 1) * c ^ G.near := by
  refine ⟨sccPendingABP F G true, sccPendingABP_evalPoly_det F G, ?_, ?_⟩
  · intro k
    exact card_pendingState_le_pow_near G hc hc1 k.val
  · unfold NCABP.totalSize
    calc
      ∑ k : Fin (n + 1), (sccPendingABP F G true).width k
        ≤ ∑ _k : Fin (n + 1), c ^ G.near :=
          Finset.sum_le_sum fun k _ => card_pendingState_le_pow_near G hc hc1 k.val
      _ = (n + 1) * c ^ G.near := by simp

/-! ## Section 4: Read-Once Certified Exponential-Sum Closure (Proposition 1 & Appendix B) -/

/-- A layered non-commutative ABP whose edge labels are affine linear forms
`c_{p,q} + ∑_i a_{p,q,i} x_i` (combining constants and variables as in Section 2 & Appendix B). -/
structure LinearABP (F : Type*) (n d : Nat) where
  width : Fin (d + 1) → Nat
  init : Fin (width ⟨0, Nat.zero_lt_succ d⟩) → F
  final : Fin (width ⟨d, Nat.lt_succ_self d⟩) → F
  constEdge : (k : Nat) → (hk : k < d) →
    Matrix (Fin (width ⟨k, Nat.lt_succ_of_lt hk⟩)) (Fin (width ⟨k + 1, Nat.succ_lt_succ hk⟩)) F
  varEdge : (k : Nat) → (hk : k < d) → Fin n →
    Matrix (Fin (width ⟨k, Nat.lt_succ_of_lt hk⟩)) (Fin (width ⟨k + 1, Nat.succ_lt_succ hk⟩)) F

/-- Total vertex count of a `LinearABP`. -/
def LinearABP.totalSize {F : Type*} {n d : Nat} (P : LinearABP F n d) : Nat :=
  ∑ k : Fin (d + 1), P.width k

/-- Single-layer polynomial edge matrix `M_k` of `P : LinearABP F n d` with entries in
`NCPoly F n`. -/
noncomputable def LinearABP.layerPolyMat {F : Type*} [Semiring F] {n d : Nat}
    (P : LinearABP F n d) (k : Nat) (hk : k < d) :
    Matrix (Fin (P.width ⟨k, Nat.lt_succ_of_lt hk⟩))
      (Fin (P.width ⟨k + 1, Nat.succ_lt_succ hk⟩)) (NCPoly F n) :=
  fun p q =>
    ncConst (P.constEdge k hk p q) +
      ∑ i : Fin n, ncMonomial [i] (P.varEdge k hk i p q)

/-- Product of polynomial edge matrices from layer `a` to layer `b` (`a ≤ b ≤ d`). -/
noncomputable def LinearABP.segPolyMat {F : Type*} [Semiring F] {n d : Nat}
    (P : LinearABP F n d) (a : Nat) (ha : a ≤ d) :
    (b : Nat) → (hab : a ≤ b) → (hb : b ≤ d) →
    Matrix (Fin (P.width ⟨a, Nat.lt_succ_of_le ha⟩))
      (Fin (P.width ⟨b, Nat.lt_succ_of_le hb⟩)) (NCPoly F n)
  | 0, _, _ => fun p q => if p.val = q.val then 1 else 0
  | b + 1, _, hb =>
      if hlt : a ≤ b then
        P.segPolyMat a ha b hlt (Nat.le_of_succ_le hb) * P.layerPolyMat b hb
      else
        fun p q => if p.val = q.val then 1 else 0

/-- `P.segPolyMat a ha a (le_refl a) ha = 1`. -/
theorem LinearABP.segPolyMat_self {F : Type*} [Semiring F] {n d : Nat}
    (P : LinearABP F n d) (a : Nat) (ha : a ≤ d) :
    P.segPolyMat a ha a (le_refl a) ha = 1 := by
  cases a with
  | zero =>
      refine Matrix.ext fun p q => ?_
      change (if p.val = q.val then (1 : NCPoly F n) else 0) = (1 : Matrix _ _ _) p q
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        rw [Matrix.one_apply_ne hpq]; simp [hne]
  | succ b =>
      have hnot : ¬ b + 1 ≤ b := by omega
      simp only [LinearABP.segPolyMat, hnot, ↓reduceDIte]
      refine Matrix.ext fun p q => ?_
      change (if p.val = q.val then (1 : NCPoly F n) else 0) = (1 : Matrix _ _ _) p q
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        rw [Matrix.one_apply_ne hpq]; simp [hne]

/-- `P.segPolyMat a ha (b + 1) _ hb = P.segPolyMat a ha b hab _ * P.layerPolyMat b hb`. -/
theorem LinearABP.segPolyMat_succ {F : Type*} [Semiring F] {n d : Nat}
    (P : LinearABP F n d) {a b : Nat} (ha : a ≤ d) (hab : a ≤ b) (hb : b + 1 ≤ d) :
    P.segPolyMat a ha (b + 1) (by omega) hb =
      P.segPolyMat a ha b hab (Nat.le_of_succ_le hb) * P.layerPolyMat b hb := by
  simp only [LinearABP.segPolyMat, hab, ↓reduceDIte]

/-- Multiplicative splitting `segPolyMat a c = segPolyMat a b * segPolyMat b c`. -/
theorem LinearABP.segPolyMat_mul {F : Type*} [Semiring F] {n d : Nat}
    (P : LinearABP F n d) {a b : Nat} (ha : a ≤ d) (hab : a ≤ b) (hb : b ≤ d) :
    ∀ (c : Nat) (hbc : b ≤ c) (hc : c ≤ d),
      P.segPolyMat a ha c (hab.trans hbc) hc =
        P.segPolyMat a ha b hab hb * P.segPolyMat b hb c hbc hc
  | 0, hbc, _ => by
      have hb0 : b = 0 := by omega
      subst hb0
      rw [P.segPolyMat_self, Matrix.mul_one]
  | c + 1, hbc, hc => by
      by_cases hlt : b ≤ c
      · rw [P.segPolyMat_succ ha (hab.trans hlt) hc, P.segPolyMat_succ hb hlt hc,
          P.segPolyMat_mul ha hab hb c hlt (Nat.le_of_succ_le hc), Matrix.mul_assoc]
      · have heq : b = c + 1 := by omega
        subst heq
        rw [P.segPolyMat_self, Matrix.mul_one]

/-- Non-commutative polynomial computed by `P : LinearABP F n d`. -/
noncomputable def LinearABP.evalPoly {F : Type*} [Semiring F] {n d : Nat}
    (P : LinearABP F n d) : NCPoly F n :=
  ∑ p : Fin (P.width ⟨0, Nat.zero_lt_succ d⟩),
    ∑ q : Fin (P.width ⟨d, Nat.lt_succ_self d⟩),
      ncConst (P.init p) *
        P.segPolyMat 0 (Nat.zero_le d) d (Nat.zero_le d) (le_refl d) p q *
        ncConst (P.final q)

/-- Substitution `F`-algebra homomorphism `NCPoly F (n + m) →ₐ[F] NCPoly F n` fixing `X`-variables
(`0 .. n - 1`) and assigning `Y`-variable `j : Fin m` (`n + j`) to Boolean constant `e j ∈ {0, 1}`. -/
noncomputable def substBoolY {F : Type*} [CommSemiring F] {n m : Nat}
    (e : Fin m → Bool) : NCPoly F (n + m) →ₐ[F] NCPoly F n :=
  MonoidAlgebra.lift F (NCPoly F n) (FreeMonoid (Fin (n + m)))
    (FreeMonoid.lift fun v : Fin (n + m) =>
      if h : v.val < n then ncVar F ⟨v.val, h⟩
      else ncConst (if e ⟨v.val - n, by omega⟩ then (1 : F) else 0))

/-- Value of `substBoolY e` on `ncConst c`. -/
@[simp] theorem substBoolY_ncConst {F : Type*} [CommSemiring F] {n m : Nat}
    (e : Fin m → Bool) (c : F) :
    substBoolY (F := F) (n := n) e (ncConst c) = ncConst c := by
  simp only [substBoolY, ncConst, ncMonomial, MonoidAlgebra.lift_single]
  have h1 : FreeMonoid.ofList ([] : List (Fin (n + m))) = 1 := rfl
  rw [h1, map_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rfl

/-- Value of `substBoolY e` on a single-letter monomial `ncMonomial [v] c`. -/
theorem substBoolY_singleVar {F : Type*} [CommSemiring F] {n m : Nat}
    (e : Fin m → Bool) (v : Fin (n + m)) (c : F) :
    substBoolY (F := F) (n := n) e (ncMonomial [v] c) =
      if h : v.val < n then ncMonomial [⟨v.val, h⟩] c
      else ncConst (if e ⟨v.val - n, by omega⟩ then c else 0) := by
  simp only [substBoolY, ncMonomial, MonoidAlgebra.lift_single]
  have hof : FreeMonoid.ofList [v] = FreeMonoid.of v := rfl
  rw [hof, FreeMonoid.lift_eval_of]
  split_ifs with h he
  · simp [ncVar, ncMonomial]
  · simp [ncConst, ncMonomial]
  · simp [ncConst, ncMonomial]

/-- A `LinearABP F (n + m) d` is **read-once certified in `Y`** (`ReadOnceCertifiedY`) if there
are strictly increasing layer boundaries `0 = cut 0 < cut 1 < … < cut m = d` and a permutation
`π : Equiv.Perm (Fin m)` such that in block `j` (`cut j ≤ k < cut (j + 1)`), no `Y`-variable
other than `n + π j` appears with a nonzero edge matrix. -/
structure ReadOnceCertifiedY {F : Type*} [Zero F] {n m d : Nat}
    (P : LinearABP F (n + m) d) where
  cut : Fin (m + 1) → Nat
  cut_zero : cut ⟨0, Nat.zero_lt_succ m⟩ = 0
  cut_last : cut ⟨m, Nat.lt_succ_self m⟩ = d
  cut_strictMono : StrictMono cut
  order : Equiv.Perm (Fin m)
  only_order_y :
    ∀ (j : Fin m) (k : Nat) (hk : k < d),
      cut j.castSucc ≤ k → k < cut j.succ →
      ∀ (y : Fin m), y ≠ order j →
        P.varEdge k hk ⟨n + y.val, by omega⟩ = 0

/-- Helper: boundary predicate `IsCutLayer cert k` stating `k` is one of `cert.cut j`. -/
private def IsCutLayer {F : Type*} [Zero F] {n m d : Nat} {P : LinearABP F (n + m) d}
    (cert : ReadOnceCertifiedY P) (k : Nat) : Prop :=
  ∃ j : Fin (m + 1), cert.cut j = k

/-- Decidability of `IsCutLayer`. -/
private instance decidableIsCutLayer {F : Type*} [Zero F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P) (k : Nat) :
    Decidable (IsCutLayer cert k) :=
  inferInstanceAs (Decidable (∃ j : Fin (m + 1), cert.cut j = k))

/-- Helper: `cert.cut r ≤ d` for every `r : Fin (m + 1)`. -/
private theorem cut_le_d {F : Type*} [Zero F] {n m d : Nat} {P : LinearABP F (n + m) d}
    (cert : ReadOnceCertifiedY P) (r : Fin (m + 1)) : cert.cut r ≤ d :=
  (cert.cut_strictMono.monotone (Fin.le_last r)).trans (le_of_eq cert.cut_last)

/-- Helper: substituting a single Boolean bit `b` for `Y`-variable `y` in layer `k`. -/
private def substConstLayer {F : Type*} [Semiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (k : Nat) (hk : k < d) (y : Fin m) (b : Bool) :
    Matrix (Fin (P.width ⟨k, Nat.lt_succ_of_lt hk⟩))
      (Fin (P.width ⟨k + 1, Nat.succ_lt_succ hk⟩)) F :=
  if b then P.constEdge k hk + P.varEdge k hk ⟨n + y.val, by omega⟩
  else P.constEdge k hk

-- Single-layer polynomial matrix obtained by substituting `y := b` and dropping other `Y`s.
private noncomputable def substLayerPolyMat {F : Type*} [Semiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (k : Nat) (hk : k < d) (y : Fin m) (b : Bool) :
    Matrix (Fin (P.width ⟨k, Nat.lt_succ_of_lt hk⟩))
      (Fin (P.width ⟨k + 1, Nat.succ_lt_succ hk⟩)) (NCPoly F n) :=
  fun p q =>
    ncConst (substConstLayer P k hk y b p q) +
      ∑ i : Fin n, ncMonomial [i] (P.varEdge k hk ⟨i.val, by omega⟩ p q)

-- Segment product of `substLayerPolyMat` from layer `a` to layer `b` (`a ≤ b ≤ d`).
private noncomputable def substSegPolyMat {F : Type*} [Semiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (y : Fin m) (bit : Bool) (a : Nat) (ha : a ≤ d) :
    (b : Nat) → (hab : a ≤ b) → (hb : b ≤ d) →
    Matrix (Fin (P.width ⟨a, Nat.lt_succ_of_le ha⟩))
      (Fin (P.width ⟨b, Nat.lt_succ_of_le hb⟩)) (NCPoly F n)
  | 0, _, _ => fun p q => if p.val = q.val then 1 else 0
  | b + 1, _, hb =>
      if hlt : a ≤ b then
        substSegPolyMat P y bit a ha b hlt (Nat.le_of_succ_le hb) * substLayerPolyMat P b hb y bit
      else
        fun p q => if p.val = q.val then 1 else 0

/-- `substSegPolyMat` at `b = a` is `1`. -/
private theorem substSegPolyMat_self {F : Type*} [Semiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (y : Fin m) (bit : Bool) (a : Nat) (ha : a ≤ d) :
    substSegPolyMat P y bit a ha a (le_refl a) ha = 1 := by
  cases a with
  | zero =>
      refine Matrix.ext fun p q => ?_
      change (if p.val = q.val then (1 : NCPoly F n) else 0) = (1 : Matrix _ _ _) p q
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        rw [Matrix.one_apply_ne hpq]; simp [hne]
  | succ b =>
      have hnot : ¬ b + 1 ≤ b := by omega
      simp only [substSegPolyMat, hnot, ↓reduceDIte]
      refine Matrix.ext fun p q => ?_
      change (if p.val = q.val then (1 : NCPoly F n) else 0) = (1 : Matrix _ _ _) p q
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        rw [Matrix.one_apply_ne hpq]; simp [hne]

/-- `substSegPolyMat` step at `b + 1` when `a ≤ b`. -/
private theorem substSegPolyMat_succ {F : Type*} [Semiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (y : Fin m) (bit : Bool) {a b : Nat}
    (ha : a ≤ d) (hab : a ≤ b) (hb : b + 1 ≤ d) :
    substSegPolyMat P y bit a ha (b + 1) (by omega) hb =
      substSegPolyMat P y bit a ha b hab (Nat.le_of_succ_le hb) *
        substLayerPolyMat P b hb y bit := by
  simp only [substSegPolyMat, hab, ↓reduceDIte]

/-- Helper: applying an `F`-algebra homomorphism entrywise commutes with matrix multiplication. -/
private theorem matrix_map_mul_algHom {F : Type*} [CommSemiring F] {A B : Type*}
    [Semiring A] [Semiring B] [Algebra F A] [Algebra F B]
    {α β γ : Type*} [Fintype β] (φ : A →ₐ[F] B)
    (M : Matrix α β A) (N : Matrix β γ A) :
    (M * N).map φ = M.map φ * N.map φ := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- Helper: `substBoolY e` applied entrywise to `P.layerPolyMat k hk` inside block `j` depends
only on `e (cert.order j)`. -/
private theorem substBoolY_layerPolyMat {F : Type*} [CommSemiring F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P)
    (j : Fin m) (k : Nat) (hk : k < d)
    (hlo : cert.cut j.castSucc ≤ k) (hhi : k < cert.cut j.succ)
    (e : Fin m → Bool) :
    (P.layerPolyMat k hk).map (substBoolY e) =
      substLayerPolyMat P k hk (cert.order j) (e (cert.order j)) := by
  refine Matrix.ext fun p q => ?_
  simp only [Matrix.map_apply, LinearABP.layerPolyMat, substLayerPolyMat,
    map_add, map_sum, substBoolY_ncConst]
  rw [Fin.sum_univ_add]
  have hX :
      (∑ i : Fin n, substBoolY e (ncMonomial [Fin.castAdd m i]
        (P.varEdge k hk (Fin.castAdd m i) p q))) =
      ∑ i : Fin n, ncMonomial [i] (P.varEdge k hk ⟨i.val, by omega⟩ p q) := by
    congr 1; funext i
    rw [substBoolY_singleVar]
    have hlt : (Fin.castAdd m i).val < n := i.isLt
    simp only [hlt, ↓reduceDIte]
    rfl
  have hY :
      (∑ y : Fin m, substBoolY e (ncMonomial [Fin.natAdd n y]
        (P.varEdge k hk (Fin.natAdd n y) p q))) =
      ncConst (if e (cert.order j) then
        P.varEdge k hk ⟨n + (cert.order j).val, by omega⟩ p q else 0) := by
    rw [Finset.sum_eq_single (cert.order j)]
    · rw [substBoolY_singleVar]
      have hnot : ¬ (Fin.natAdd n (cert.order j)).val < n := by simp
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨(Fin.natAdd n (cert.order j)).val - n, by omega⟩ : Fin m) = cert.order j := by
        apply Fin.ext; simp
      rw [hsub]; rfl
    · intro y _ hyne
      have h0 : P.varEdge k hk (Fin.natAdd n y) = 0 := cert.only_order_y j k hk hlo hhi y hyne
      rw [h0]; simp [ncMonomial]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hX, hY]
  unfold substConstLayer
  cases e (cert.order j)
  · simp [ncConst, ncMonomial]
  · simp only [↓reduceIte, Matrix.add_apply]
    have hadd :
        ncConst (n := n) (P.constEdge k hk p q +
            P.varEdge k hk ⟨n + (cert.order j).val, by omega⟩ p q) =
        ncConst (n := n) (P.constEdge k hk p q) +
          ncConst (n := n) (P.varEdge k hk ⟨n + (cert.order j).val, by omega⟩ p q) := by
      apply ncCoeff_ext; intro w; simp; split_ifs <;> simp
    rw [hadd, add_assoc, add_comm (∑ i : Fin n, _), ← add_assoc]

/-- Helper: `segPolyMat` across any subinterval `[a, b]` inside block `j` maps under `substBoolY e`
to `substSegPolyMat` at bit `e (cert.order j)`. -/
private theorem substBoolY_block_segPolyMat {F : Type*} [CommSemiring F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P)
    (j : Fin m) (e : Fin m → Bool) :
    ∀ (b : Nat) (hab : cert.cut j.castSucc ≤ b) (hb : b ≤ cert.cut j.succ),
      (P.segPolyMat (cert.cut j.castSucc) (cut_le_d cert j.castSucc) b hab
        (hb.trans (cut_le_d cert j.succ))).map (substBoolY e) =
      substSegPolyMat P (cert.order j) (e (cert.order j))
        (cert.cut j.castSucc) (cut_le_d cert j.castSucc) b hab
        (hb.trans (cut_le_d cert j.succ))
  | 0, hab, hb => by
      have ha0 : cert.cut j.castSucc = 0 := by omega
      have hgen : ∀ (a : Nat) (ha : a = 0) (had : a ≤ d),
          (P.segPolyMat a had 0 (by omega) (Nat.zero_le d)).map (substBoolY e) =
          substSegPolyMat P (cert.order j) (e (cert.order j)) a had 0 (by omega) (Nat.zero_le d) := by
        intro a ha had; subst ha
        rw [P.segPolyMat_self, substSegPolyMat_self]
        refine Matrix.ext fun p q => ?_
        simp only [Matrix.map_apply, Matrix.one_apply]
        split_ifs <;> simp
      exact hgen (cert.cut j.castSucc) ha0 (cut_le_d cert j.castSucc)
  | b + 1, hab, hb => by
      by_cases hlt : cert.cut j.castSucc ≤ b
      · have ih := substBoolY_block_segPolyMat cert j e b hlt (by omega)
        have hbd : b + 1 ≤ d := hb.trans (cut_le_d cert j.succ)
        rw [P.segPolyMat_succ (cut_le_d cert j.castSucc) hlt hbd,
          substSegPolyMat_succ P (cert.order j) (e (cert.order j)) (cut_le_d cert j.castSucc) hlt hbd,
          matrix_map_mul_algHom, ih,
          substBoolY_layerPolyMat cert j b hbd hlt (by omega) e]
      · have heq : cert.cut j.castSucc = b + 1 := by omega
        have hgen : ∀ (a : Nat) (ha : a = b + 1) (had : a ≤ d) (hbd : b + 1 ≤ d),
            (P.segPolyMat a had (b + 1) (by omega) hbd).map (substBoolY e) =
            substSegPolyMat P (cert.order j) (e (cert.order j)) a had (b + 1) (by omega) hbd := by
          intro a ha had hbd; subst ha
          rw [P.segPolyMat_self, substSegPolyMat_self]
          refine Matrix.ext fun p q => ?_
          simp only [Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> simp
        exact hgen (cert.cut j.castSucc) heq (cut_le_d cert j.castSucc) (hb.trans (cut_le_d cert j.succ))

-- Helper: layer index lookup returning the unique block `j : Fin m` containing layer `k < d`.
private noncomputable def findBlock {F : Type*} [Zero F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P) (k : Nat) (hk : k < d) : Fin m := by
  classical
  have hex : ∃ j : Fin m, cert.cut j.castSucc ≤ k ∧ k < cert.cut j.succ := by
    by_contra hall
    push Not at hall
    have hge : ∀ r : Nat, (hr : r ≤ m) → cert.cut ⟨r, Nat.lt_succ_of_le hr⟩ ≤ k := by
      intro r hr
      induction r with
      | zero => rw [cert.cut_zero]; exact Nat.zero_le k
      | succ r' ih => exact hall ⟨r', hr⟩ (ih (by omega))
    have hlast := hge m (le_refl m)
    rw [cert.cut_last] at hlast
    omega
  exact Classical.choose hex

/-- Specification of `findBlock`: `cert.cut j.castSucc ≤ k < cert.cut j.succ`. -/
private theorem findBlock_spec {F : Type*} [Zero F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P) (k : Nat) (hk : k < d) :
    cert.cut (findBlock cert k hk).castSucc ≤ k ∧ k < cert.cut (findBlock cert k hk).succ := by
  classical
  exact Classical.choose_spec (show ∃ j : Fin m, cert.cut j.castSucc ≤ k ∧ k < cert.cut j.succ from by
    by_contra hall
    push Not at hall
    have hge : ∀ r : Nat, (hr : r ≤ m) → cert.cut ⟨r, Nat.lt_succ_of_le hr⟩ ≤ k := by
      intro r hr
      induction r with
      | zero => rw [cert.cut_zero]; exact Nat.zero_le k
      | succ r' ih => exact hall ⟨r', hr⟩ (ih (by omega))
    have hlast := hge m (le_refl m)
    rw [cert.cut_last] at hlast
    omega)

/-- Uniqueness of `findBlock`. -/
private theorem findBlock_eq {F : Type*} [Zero F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P) {k : Nat} (hk : k < d)
    {j : Fin m} (hlo : cert.cut j.castSucc ≤ k) (hhi : k < cert.cut j.succ) :
    findBlock cert k hk = j := by
  have ⟨h1, h2⟩ := findBlock_spec cert k hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (findBlock cert k hk).succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have := cert.cut_strictMono.monotone hle
    omega
  · have hle : j.succ ≤ (findBlock cert k hk).castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have := cert.cut_strictMono.monotone hle
    omega

/-- Width of the Appendix B doubled-block `LinearABP`: keeps original width at cut boundaries
`cert.cut j` and doubles width `2 * P.width k` at interior layers. -/
private def sumYWidth {F : Type*} [Zero F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P) (k : Fin (d + 1)) : Nat :=
  if IsCutLayer cert k.val then P.width k else 2 * P.width k

/-- Helper equivalence `Bool × Fin w ≃ Fin (2 * w)`. -/
private def boolFinEquiv (w : Nat) : Bool × Fin w ≃ Fin (2 * w) where
  toFun p := ⟨(if p.1 then w else 0) + p.2.val, by cases p.1 <;> dsimp <;> omega⟩
  invFun x := (decide (w ≤ x.val), ⟨if w ≤ x.val then x.val - w else x.val, by split_ifs <;> omega⟩)
  left_inv p := by
    rcases p with ⟨b, i⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hnot : ¬ w ≤ i.val := by omega
      simp [hnot]
    · simp only [↓reduceIte]
      have hle : w ≤ w + i.val := by omega
      simp [hle]
  right_inv x := by
    apply Fin.ext
    by_cases h : w ≤ x.val
    · simp only [h, decide_true, ↓reduceIte]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]

/-- Helper: boundary layer `k = cert.cut j` has `sumYWidth = P.width`. -/
private theorem sumYWidth_cut {F : Type*} [Zero F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P) (k : Fin (d + 1))
    (h : IsCutLayer cert k.val) : sumYWidth cert k = P.width k := by
  simp [sumYWidth, h]

/-- Helper: interior layer `¬ IsCutLayer cert k` has `sumYWidth = 2 * P.width`. -/
private theorem sumYWidth_interior {F : Type*} [Zero F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P) (k : Fin (d + 1))
    (h : ¬ IsCutLayer cert k.val) : sumYWidth cert k = 2 * P.width k := by
  simp [sumYWidth, h]

/-- Helper: glue an edge matrix pair `(M false, M true)` across layer transition `(k, k + 1)`
directly on `sumYWidth cert` (shared vertices at cut boundaries, `Bool`-duplicated interior). -/
private def glueEdgeMat {F A : Type*} [Zero F] [AddCommMonoid A] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P) (k : Nat) (hk : k < d)
    (M : Bool → Matrix (Fin (P.width ⟨k, Nat.lt_succ_of_lt hk⟩))
      (Fin (P.width ⟨k + 1, Nat.succ_lt_succ hk⟩)) A) :
    Matrix (Fin (sumYWidth cert ⟨k, Nat.lt_succ_of_lt hk⟩))
      (Fin (sumYWidth cert ⟨k + 1, Nat.succ_lt_succ hk⟩)) A :=
  fun p q =>
    if h1 : IsCutLayer cert k then
      if h2 : IsCutLayer cert (k + 1) then
        M false (Fin.cast (sumYWidth_cut cert ⟨k, Nat.lt_succ_of_lt hk⟩ h1) p)
          (Fin.cast (sumYWidth_cut cert ⟨k + 1, Nat.succ_lt_succ hk⟩ h2) q) +
        M true (Fin.cast (sumYWidth_cut cert ⟨k, Nat.lt_succ_of_lt hk⟩ h1) p)
          (Fin.cast (sumYWidth_cut cert ⟨k + 1, Nat.succ_lt_succ hk⟩ h2) q)
      else
        let bq := (boolFinEquiv (P.width ⟨k + 1, Nat.succ_lt_succ hk⟩)).symm
          (Fin.cast (sumYWidth_interior cert ⟨k + 1, Nat.succ_lt_succ hk⟩ h2) q)
        M bq.1 (Fin.cast (sumYWidth_cut cert ⟨k, Nat.lt_succ_of_lt hk⟩ h1) p) bq.2
    else
      if h2 : IsCutLayer cert (k + 1) then
        let bp := (boolFinEquiv (P.width ⟨k, Nat.lt_succ_of_lt hk⟩)).symm
          (Fin.cast (sumYWidth_interior cert ⟨k, Nat.lt_succ_of_lt hk⟩ h1) p)
        M bp.1 bp.2 (Fin.cast (sumYWidth_cut cert ⟨k + 1, Nat.succ_lt_succ hk⟩ h2) q)
      else
        let bp := (boolFinEquiv (P.width ⟨k, Nat.lt_succ_of_lt hk⟩)).symm
          (Fin.cast (sumYWidth_interior cert ⟨k, Nat.lt_succ_of_lt hk⟩ h1) p)
        let bq := (boolFinEquiv (P.width ⟨k + 1, Nat.succ_lt_succ hk⟩)).symm
          (Fin.cast (sumYWidth_interior cert ⟨k + 1, Nat.succ_lt_succ hk⟩ h2) q)
        if bp.1 = bq.1 then M bp.1 bp.2 bq.2 else 0

/-- **Appendix B Exponential-Sum `LinearABP` (`sumOverYABP`):**
Constructs a `LinearABP F n d` computing `∑_{e : Fin m → Bool} substBoolY e P.evalPoly` by
doubling each read-once block `P_j` into `P_j^0 ⊕ P_j^1` and gluing cut layers `cert.cut j`. -/
noncomputable def sumOverYABP {F : Type*} [CommSemiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (cert : ReadOnceCertifiedY P) : LinearABP F n d where
  width := sumYWidth cert
  init p :=
    P.init (Fin.cast (sumYWidth_cut cert ⟨0, Nat.zero_lt_succ d⟩
      ⟨⟨0, Nat.zero_lt_succ m⟩, cert.cut_zero⟩) p)
  final q :=
    P.final (Fin.cast (sumYWidth_cut cert ⟨d, Nat.lt_succ_self d⟩
      ⟨⟨m, Nat.lt_succ_self m⟩, cert.cut_last⟩) q)
  constEdge k hk :=
    let j := findBlock cert k hk
    glueEdgeMat cert k hk (fun b => substConstLayer P k hk (cert.order j) b)
  varEdge k hk i :=
    glueEdgeMat cert k hk (fun _ => P.varEdge k hk ⟨i.val, by omega⟩)

/-- Size bound for `sumOverYABP`: `(sumOverYABP P cert).totalSize ≤ 2 * P.totalSize`. -/
theorem sumOverYABP_totalSize_le {F : Type*} [CommSemiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (cert : ReadOnceCertifiedY P) :
    (sumOverYABP P cert).totalSize ≤ 2 * P.totalSize := by
  unfold LinearABP.totalSize sumOverYABP
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  unfold sumYWidth
  split_ifs <;> omega

/-- Helper: layer polynomial matrix of `sumOverYABP` equals `glueEdgeMat` on `substLayerPolyMat`. -/
private theorem sumOverYABP_layerPolyMat {F : Type*} [CommSemiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (cert : ReadOnceCertifiedY P)
    (k : Nat) (hk : k < d)
    (p : Fin ((sumOverYABP P cert).width ⟨k, Nat.lt_succ_of_lt hk⟩))
    (q : Fin ((sumOverYABP P cert).width ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    (sumOverYABP P cert).layerPolyMat k hk p q =
      glueEdgeMat cert k hk
        (fun b => substLayerPolyMat P k hk (cert.order (findBlock cert k hk)) b) p q := by
  have hncAdd : ∀ a b : F, ncConst (n := n) (a + b) = ncConst (n := n) a + ncConst (n := n) b := by
    intro a b; apply ncCoeff_ext; intro w; simp; split_ifs <;> simp
  have hncMonoAdd : ∀ (i : Fin n) (a b : F),
      ncMonomial [i] (a + b) = ncMonomial [i] a + ncMonomial [i] b := by
    intro i a b; apply ncCoeff_ext; intro w; simp; split_ifs <;> simp
  change ncConst (glueEdgeMat cert k hk
      (fun b => substConstLayer P k hk (cert.order (findBlock cert k hk)) b) p q) +
      ∑ i : Fin n, ncMonomial [i] (glueEdgeMat cert k hk
        (fun _ => P.varEdge k hk ⟨i.val, by omega⟩) p q) =
    glueEdgeMat cert k hk
      (fun b => substLayerPolyMat P k hk (cert.order (findBlock cert k hk)) b) p q
  by_cases h1 : IsCutLayer cert k <;> by_cases h2 : IsCutLayer cert (k + 1)
  · simp only [glueEdgeMat, h1, h2, ↓reduceDIte, substLayerPolyMat, hncAdd, hncMonoAdd,
      Finset.sum_add_distrib]
    abel
  · simp only [glueEdgeMat, h1, h2, ↓reduceDIte, substLayerPolyMat]
  · simp only [glueEdgeMat, h1, h2, ↓reduceDIte, substLayerPolyMat]
  · simp only [glueEdgeMat, h1, h2, ↓reduceDIte, substLayerPolyMat]
    split_ifs
    · rfl
    · simp [ncConst, ncMonomial]

/-- Helper: no cut layer lies strictly between `cert.cut j.castSucc` and `cert.cut j.succ`. -/
private theorem not_isCutLayer_between {F : Type*} [Zero F] {n m d : Nat}
    {P : LinearABP F (n + m) d} (cert : ReadOnceCertifiedY P)
    (j : Fin m) {k : Nat} (hlo : cert.cut j.castSucc < k) (hhi : k < cert.cut j.succ) :
    ¬ IsCutLayer cert k := by
  rintro ⟨r, hr⟩
  by_cases hle : r ≤ j.castSucc
  · have := cert.cut_strictMono.monotone hle
    omega
  · have hge : j.succ ≤ r := by
      show j.succ.val ≤ r.val
      have hlt : j.castSucc.val < r.val := lt_of_not_ge hle
      simp only [Fin.val_succ, Fin.val_castSucc] at hlt ⊢
      omega
    have := cert.cut_strictMono.monotone hge
    omega

/-- Helper: within block `j`, the segment matrix of `sumOverYABP` from `cert.cut j.castSucc` to
any strictly interior layer `b` (`cert.cut j.castSucc < b < cert.cut j.succ`) separates cleanly
by branch bit `bq.1`. -/
private theorem sumOverYABP_block_interior {F : Type*} [CommSemiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (cert : ReadOnceCertifiedY P) (j : Fin m) :
    ∀ (b : Nat) (hlo : cert.cut j.castSucc < b) (hhi : b < cert.cut j.succ)
      (p : Fin ((sumOverYABP P cert).width
        ⟨cert.cut j.castSucc, Nat.lt_succ_of_le (cut_le_d cert j.castSucc)⟩))
      (q : Fin ((sumOverYABP P cert).width
        ⟨b, Nat.lt_succ_of_le ((le_of_lt hhi).trans (cut_le_d cert j.succ))⟩)),
      let hb : b ≤ d := (le_of_lt hhi).trans (cut_le_d cert j.succ)
      let bq := (boolFinEquiv (P.width ⟨b, Nat.lt_succ_of_le hb⟩)).symm
        (Fin.cast (sumYWidth_interior cert ⟨b, Nat.lt_succ_of_le hb⟩
          (not_isCutLayer_between cert j hlo hhi)) q)
      (sumOverYABP P cert).segPolyMat (cert.cut j.castSucc) (cut_le_d cert j.castSucc)
        b (le_of_lt hlo) hb p q =
      substSegPolyMat P (cert.order j) bq.1
        (cert.cut j.castSucc) (cut_le_d cert j.castSucc) b (le_of_lt hlo) hb
        (Fin.cast (sumYWidth_cut cert
          ⟨cert.cut j.castSucc, Nat.lt_succ_of_le (cut_le_d cert j.castSucc)⟩ ⟨j.castSucc, rfl⟩) p)
        bq.2
  | 0, hlo, _, _, _ => absurd hlo (Nat.not_lt_zero _)
  | b + 1, hlo, hhi, p, q => by
      dsimp only
      have ha : cert.cut j.castSucc ≤ d := cut_le_d cert j.castSucc
      have hb1 : b + 1 ≤ d := (le_of_lt hhi).trans (cut_le_d cert j.succ)
      have hb_not : ¬ IsCutLayer cert (b + 1) := not_isCutLayer_between cert j hlo hhi
      have hfb : findBlock cert b hb1 = j := findBlock_eq cert hb1 (by omega) (by omega)
      rw [LinearABP.segPolyMat_succ _ ha (by omega) hb1,
        substSegPolyMat_succ P (cert.order j) _ ha (by omega) hb1]
      by_cases hbase : cert.cut j.castSucc = b
      · -- First step `b = cert.cut j.castSucc`.
        have hgen : ∀ (a : Nat) (hab : a = b) (had : a ≤ d)
            (p' : Fin ((sumOverYABP P cert).width ⟨a, Nat.lt_succ_of_le had⟩)),
            ((sumOverYABP P cert).segPolyMat a had b (by omega) (by omega) *
              (sumOverYABP P cert).layerPolyMat b hb1) p' q =
            (substSegPolyMat P (cert.order j)
                ((boolFinEquiv (P.width ⟨b + 1, Nat.lt_succ_of_le hb1⟩)).symm
                  (Fin.cast (sumYWidth_interior cert ⟨b + 1, Nat.lt_succ_of_le hb1⟩ hb_not) q)).1
                a had b (by omega) (by omega) *
              substLayerPolyMat P b hb1 (cert.order j)
                ((boolFinEquiv (P.width ⟨b + 1, Nat.lt_succ_of_le hb1⟩)).symm
                  (Fin.cast (sumYWidth_interior cert ⟨b + 1, Nat.lt_succ_of_le hb1⟩ hb_not) q)).1)
              (Fin.cast (sumYWidth_cut cert ⟨a, Nat.lt_succ_of_le had⟩ ⟨j.castSucc, hbase.trans hab.symm⟩) p')
              ((boolFinEquiv (P.width ⟨b + 1, Nat.lt_succ_of_le hb1⟩)).symm
                (Fin.cast (sumYWidth_interior cert ⟨b + 1, Nat.lt_succ_of_le hb1⟩ hb_not) q)).2 := by
          intro a hab had p'
          subst hab
          have hb_cut : IsCutLayer cert a := ⟨j.castSucc, hbase⟩
          rw [LinearABP.segPolyMat_self, substSegPolyMat_self, Matrix.one_mul, Matrix.one_mul,
            sumOverYABP_layerPolyMat P cert a hb1]
          simp only [glueEdgeMat, hb_cut, hb_not, ↓reduceDIte, hfb]
        exact hgen (cert.cut j.castSucc) hbase ha p
      · -- Strictly interior step `cert.cut j.castSucc < b`.
        have hlt_b : cert.cut j.castSucc < b := by omega
        have hb_prev_not : ¬ IsCutLayer cert b := not_isCutLayer_between cert j hlt_b (by omega)
        set bq := (boolFinEquiv (P.width ⟨b + 1, Nat.lt_succ_of_le hb1⟩)).symm
          (Fin.cast (sumYWidth_interior cert ⟨b + 1, Nat.lt_succ_of_le hb1⟩ hb_not) q)
        let e1 : Fin ((sumOverYABP P cert).width ⟨b, by omega⟩) ≃
            Bool × Fin (P.width ⟨b, by omega⟩) :=
          (finCongr (sumYWidth_interior cert ⟨b, by omega⟩ hb_prev_not)).trans
            (boolFinEquiv (P.width ⟨b, by omega⟩)).symm
        simp only [Matrix.mul_apply]
        rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single bq.1]
        · apply Finset.sum_congr rfl
          intro r _
          have ih := sumOverYABP_block_interior P cert j b hlt_b (by omega) p (e1.symm (bq.1, r))
          have he1_eq : (boolFinEquiv (P.width ⟨b, by omega⟩)).symm
              (Fin.cast (sumYWidth_interior cert ⟨b, by omega⟩ hb_prev_not) (e1.symm (bq.1, r))) =
              (bq.1, r) := e1.apply_symm_apply _
          dsimp only at ih
          rw [he1_eq] at ih
          rw [ih, sumOverYABP_layerPolyMat P cert b hb1]
          congr 1
          simp only [glueEdgeMat, hb_prev_not, hb_not, ↓reduceDIte, hfb, he1_eq, bq]
          simp
        · intro bit _ hbitne
          apply Finset.sum_eq_zero
          intro r _
          have he1_eq : (boolFinEquiv (P.width ⟨b, by omega⟩)).symm
              (Fin.cast (sumYWidth_interior cert ⟨b, by omega⟩ hb_prev_not) (e1.symm (bit, r))) =
              (bit, r) := e1.apply_symm_apply _
          have hz : (sumOverYABP P cert).layerPolyMat b hb1 (e1.symm (bit, r)) q = 0 := by
            rw [sumOverYABP_layerPolyMat P cert b hb1]
            simp only [glueEdgeMat, hb_prev_not, hb_not, ↓reduceDIte, he1_eq]
            exact ite_eq_right_iff.mpr fun h => absurd h hbitne
          rw [hz, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Key block-level identity for `sumOverYABP`: across any full block
`[cert.cut j.castSucc, cert.cut j.succ]`, the segment matrix of `sumOverYABP` equals the sum
of the `false` and `true` substituted block segment matrices. -/
private theorem sumOverYABP_block_eq_sum {F : Type*} [CommSemiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (cert : ReadOnceCertifiedY P) (j : Fin m)
    (p : Fin ((sumOverYABP P cert).width
      ⟨cert.cut j.castSucc, Nat.lt_succ_of_le (cut_le_d cert j.castSucc)⟩))
    (q : Fin ((sumOverYABP P cert).width
      ⟨cert.cut j.succ, Nat.lt_succ_of_le (cut_le_d cert j.succ)⟩)) :
    (sumOverYABP P cert).segPolyMat (cert.cut j.castSucc) (cut_le_d cert j.castSucc)
      (cert.cut j.succ) (le_of_lt (cert.cut_strictMono (Fin.castSucc_lt_succ (i := j))))
      (cut_le_d cert j.succ) p q =
    ∑ bit : Bool,
      substSegPolyMat P (cert.order j) bit
        (cert.cut j.castSucc) (cut_le_d cert j.castSucc)
        (cert.cut j.succ) (le_of_lt (cert.cut_strictMono (Fin.castSucc_lt_succ (i := j))))
        (cut_le_d cert j.succ)
        (Fin.cast (sumYWidth_cut cert
          ⟨cert.cut j.castSucc, Nat.lt_succ_of_le (cut_le_d cert j.castSucc)⟩ ⟨j.castSucc, rfl⟩) p)
        (Fin.cast (sumYWidth_cut cert
          ⟨cert.cut j.succ, Nat.lt_succ_of_le (cut_le_d cert j.succ)⟩ ⟨j.succ, rfl⟩) q) := by
  have ha : cert.cut j.castSucc ≤ d := cut_le_d cert j.castSucc
  have hb : cert.cut j.succ ≤ d := cut_le_d cert j.succ
  have hlt : cert.cut j.castSucc < cert.cut j.succ :=
    cert.cut_strictMono (Fin.castSucc_lt_succ (i := j))
  obtain ⟨k, hk⟩ : ∃ k, cert.cut j.succ = k + 1 := ⟨cert.cut j.succ - 1, by omega⟩
  have hgen : ∀ (c : Nat) (hc : c = k + 1) (hcd : c ≤ d) (hce : c = cert.cut j.succ)
      (q' : Fin ((sumOverYABP P cert).width ⟨c, Nat.lt_succ_of_le hcd⟩)),
      (sumOverYABP P cert).segPolyMat (cert.cut j.castSucc) ha c (by omega) hcd p q' =
      ∑ bit : Bool,
        substSegPolyMat P (cert.order j) bit (cert.cut j.castSucc) ha c (by omega) hcd
          (Fin.cast (sumYWidth_cut cert ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩
            ⟨j.castSucc, rfl⟩) p)
          (Fin.cast (sumYWidth_cut cert ⟨c, Nat.lt_succ_of_le hcd⟩ ⟨j.succ, hce.symm⟩) q') := by
    intro c hc hcd hce q'
    subst hc
    have hfb : findBlock cert k hcd = j := findBlock_eq cert hcd (by omega) (by omega)
    have hcut_end : IsCutLayer cert (k + 1) := ⟨j.succ, hce.symm⟩
    rw [LinearABP.segPolyMat_succ _ ha (by omega) hcd]
    simp_rw [substSegPolyMat_succ P (cert.order j) _ ha (by omega) hcd]
    by_cases h1 : cert.cut j.castSucc = k
    · -- Length-1 block.
      have hgen1 : ∀ (a : Nat) (hak : a = k) (had : a ≤ d)
          (p' : Fin ((sumOverYABP P cert).width ⟨a, Nat.lt_succ_of_le had⟩)),
          ((sumOverYABP P cert).segPolyMat a had k (by omega) (by omega) *
            (sumOverYABP P cert).layerPolyMat k hcd) p' q' =
          ∑ bit : Bool,
            (substSegPolyMat P (cert.order j) bit a had k (by omega) (by omega) *
              substLayerPolyMat P k hcd (cert.order j) bit)
              (Fin.cast (sumYWidth_cut cert ⟨a, Nat.lt_succ_of_le had⟩ ⟨j.castSucc, h1.trans hak.symm⟩) p')
              (Fin.cast (sumYWidth_cut cert ⟨k + 1, Nat.lt_succ_of_le hcd⟩ hcut_end) q') := by
        intro a hak had p'
        subst hak
        have hcut_k : IsCutLayer cert a := ⟨j.castSucc, h1⟩
        rw [LinearABP.segPolyMat_self, Matrix.one_mul, sumOverYABP_layerPolyMat P cert a hcd]
        simp_rw [substSegPolyMat_self, Matrix.one_mul]
        simp only [glueEdgeMat, hcut_k, hcut_end, ↓reduceDIte, hfb, Fintype.sum_bool, add_comm]
      exact hgen1 (cert.cut j.castSucc) h1 ha p
    · -- Length `≥ 2` block: layer `k` is strictly interior.
      have hlt_k : cert.cut j.castSucc < k := by omega
      have hmid_not : ¬ IsCutLayer cert k := not_isCutLayer_between cert j hlt_k (by omega)
      let e1 : Fin ((sumOverYABP P cert).width ⟨k, by omega⟩) ≃
          Bool × Fin (P.width ⟨k, by omega⟩) :=
        (finCongr (sumYWidth_interior cert ⟨k, by omega⟩ hmid_not)).trans
          (boolFinEquiv (P.width ⟨k, by omega⟩)).symm
      simp only [Matrix.mul_apply]
      rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro bit _
      apply Finset.sum_congr rfl
      intro r _
      have ih := sumOverYABP_block_interior P cert j k hlt_k (by omega) p (e1.symm (bit, r))
      have he1_eq : (boolFinEquiv (P.width ⟨k, by omega⟩)).symm
          (Fin.cast (sumYWidth_interior cert ⟨k, by omega⟩ hmid_not) (e1.symm (bit, r))) =
          (bit, r) := e1.apply_symm_apply _
      dsimp only at ih
      rw [he1_eq] at ih
      rw [ih, sumOverYABP_layerPolyMat P cert k hcd]
      congr 1
      simp only [glueEdgeMat, hmid_not, hcut_end, ↓reduceDIte, hfb, he1_eq]
  exact hgen (cert.cut j.succ) hk hb rfl q

/-- Helper: prefix induction over `r ≤ m` blocks proving that `(sumOverYABP P cert).segPolyMat`
from `0` to `cert.cut r` equals `∑_{e : Fin r → Bool}` of `(P.segPolyMat 0 (cert.cut r)).map`. -/
private theorem sumOverYABP_prefix_blocks {F : Type*} [CommSemiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (cert : ReadOnceCertifiedY P) :
    ∀ (r : Nat) (hr : r ≤ m)
      (p : Fin ((sumOverYABP P cert).width ⟨0, Nat.zero_lt_succ d⟩))
      (q : Fin ((sumOverYABP P cert).width
        ⟨cert.cut ⟨r, Nat.lt_succ_of_le hr⟩, Nat.lt_succ_of_le (cut_le_d cert ⟨r, Nat.lt_succ_of_le hr⟩)⟩)),
      (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d)
        (cert.cut ⟨r, Nat.lt_succ_of_le hr⟩) (Nat.zero_le _)
        (cut_le_d cert ⟨r, Nat.lt_succ_of_le hr⟩) p q =
      ∑ e : Fin r → Bool,
        (P.segPolyMat 0 (Nat.zero_le d)
          (cert.cut ⟨r, Nat.lt_succ_of_le hr⟩) (Nat.zero_le _)
          (cut_le_d cert ⟨r, Nat.lt_succ_of_le hr⟩)).map
          (substBoolY (fun y : Fin m =>
            if hy : (cert.order.symm y).val < r then e ⟨(cert.order.symm y).val, hy⟩ else false))
          (Fin.cast (sumYWidth_cut cert ⟨0, Nat.zero_lt_succ d⟩
            ⟨⟨0, Nat.zero_lt_succ m⟩, cert.cut_zero⟩) p)
          (Fin.cast (sumYWidth_cut cert
            ⟨cert.cut ⟨r, Nat.lt_succ_of_le hr⟩, Nat.lt_succ_of_le (cut_le_d cert ⟨r, Nat.lt_succ_of_le hr⟩)⟩
            ⟨⟨r, Nat.lt_succ_of_le hr⟩, rfl⟩) q)
  | 0, _, p, q => by
      have hgen : ∀ (c : Nat) (hc : c = 0) (hcd : c ≤ d)
          (q' : Fin ((sumOverYABP P cert).width ⟨c, Nat.lt_succ_of_le hcd⟩)),
          (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d) c (Nat.zero_le c) hcd p q' =
          ∑ _e : Fin 0 → Bool,
            (P.segPolyMat 0 (Nat.zero_le d) c (Nat.zero_le c) hcd).map
              (substBoolY (fun _ : Fin m => false))
              (Fin.cast (sumYWidth_cut cert ⟨0, Nat.zero_lt_succ d⟩
                ⟨⟨0, Nat.zero_lt_succ m⟩, cert.cut_zero⟩) p)
              (Fin.cast (sumYWidth_cut cert ⟨c, Nat.lt_succ_of_le hcd⟩
                ⟨⟨0, Nat.zero_lt_succ m⟩, cert.cut_zero.trans hc.symm⟩) q') := by
        intro c hc hcd q'
        subst hc
        rw [LinearABP.segPolyMat_self, LinearABP.segPolyMat_self]
        simp only [Fintype.sum_unique, Matrix.map_apply]
        by_cases hpq : p = q'
        · subst hpq
          rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
        · have hne : Fin.cast (sumYWidth_cut cert ⟨0, Nat.zero_lt_succ d⟩
              ⟨⟨0, Nat.zero_lt_succ m⟩, cert.cut_zero⟩) p ≠
            Fin.cast (sumYWidth_cut cert ⟨0, Nat.zero_lt_succ d⟩
              ⟨⟨0, Nat.zero_lt_succ m⟩, cert.cut_zero⟩) q' := fun h => by
            have hv := congrArg Fin.val h
            exact hpq (Fin.ext hv)
          rw [Matrix.one_apply_ne hpq, Matrix.one_apply_ne hne, map_zero]
      have hsub : ∀ e : Fin 0 → Bool,
          (fun y : Fin m => if hy : (cert.order.symm y).val < 0 then e ⟨_, hy⟩ else false) =
          (fun _ : Fin m => false) := by intro e; funext y; simp
      simp_rw [hsub]
      exact hgen (cert.cut ⟨0, Nat.zero_lt_succ m⟩) cert.cut_zero (cut_le_d cert _) q
  | r + 1, hr, p, q => by
      let j : Fin m := ⟨r, hr⟩
      have ha : cert.cut j.castSucc ≤ d := cut_le_d cert j.castSucc
      have hb : cert.cut j.succ ≤ d := cut_le_d cert j.succ
      have hab : cert.cut j.castSucc ≤ cert.cut j.succ :=
        le_of_lt (cert.cut_strictMono (Fin.castSucc_lt_succ (i := j)))
      have hmul_entry :
          (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d) (cert.cut j.succ) (Nat.zero_le _) hb p q =
          ∑ x : Fin ((sumOverYABP P cert).width ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩),
            (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d) (cert.cut j.castSucc) (Nat.zero_le _) ha p x *
            (sumOverYABP P cert).segPolyMat (cert.cut j.castSucc) ha (cert.cut j.succ) hab hb x q :=
        congrFun (congrFun
          ((sumOverYABP P cert).segPolyMat_mul (Nat.zero_le d) (Nat.zero_le _) ha
            (cert.cut j.succ) hab hb) p) q
      refine hmul_entry.trans ?_
      have hih := sumOverYABP_prefix_blocks P cert r (Nat.le_of_succ_le hr) p
      let ex : Fin ((sumOverYABP P cert).width ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩) ≃
          Fin (P.width ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩) :=
        finCongr (sumYWidth_cut cert ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩ ⟨j.castSucc, rfl⟩)
      let p0 : Fin (P.width ⟨0, Nat.zero_lt_succ d⟩) :=
        Fin.cast (sumYWidth_cut cert ⟨0, Nat.zero_lt_succ d⟩ ⟨⟨0, Nat.zero_lt_succ m⟩, cert.cut_zero⟩) p
      let q0 : Fin (P.width ⟨cert.cut j.succ, Nat.lt_succ_of_le hb⟩) :=
        Fin.cast (sumYWidth_cut cert ⟨cert.cut j.succ, Nat.lt_succ_of_le hb⟩ ⟨j.succ, rfl⟩) q
      let lhsFn : (Fin r → Bool) → Fin (P.width ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩) → NCPoly F n :=
        fun e x =>
          (P.segPolyMat 0 (Nat.zero_le d) (cert.cut j.castSucc) (Nat.zero_le _) ha).map
            (substBoolY (fun y : Fin m =>
              if hy : (cert.order.symm y).val < r then e ⟨_, hy⟩ else false)) p0 x
      let rhsFn : Bool → Fin (P.width ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩) → NCPoly F n :=
        fun bit x =>
          substSegPolyMat P (cert.order j) bit (cert.cut j.castSucc) ha (cert.cut j.succ) hab hb x q0
      have hcomm :
          (∑ x : Fin ((sumOverYABP P cert).width ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩),
            (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d) (cert.cut j.castSucc) (Nat.zero_le _) ha p x *
            (sumOverYABP P cert).segPolyMat (cert.cut j.castSucc) ha (cert.cut j.succ) hab hb x q) =
          ∑ e : Fin r → Bool, ∑ bit : Bool,
            ∑ x : Fin (P.width ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩),
              lhsFn e x * rhsFn bit x := by
        calc
          _ = ∑ x : Fin ((sumOverYABP P cert).width ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩),
                (∑ e : Fin r → Bool, lhsFn e (ex x)) * (∑ bit : Bool, rhsFn bit (ex x)) := by
                congr 1; funext x
                have hx1 : (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d)
                    (cert.cut j.castSucc) (Nat.zero_le _) ha p x =
                    ∑ e : Fin r → Bool, lhsFn e (ex x) := hih x
                rw [hx1, sumOverYABP_block_eq_sum P cert j x q]; rfl
          _ = ∑ x : Fin (P.width ⟨cert.cut j.castSucc, Nat.lt_succ_of_le ha⟩),
                (∑ e : Fin r → Bool, lhsFn e x) * (∑ bit : Bool, rhsFn bit x) :=
                Fintype.sum_equiv ex _ _ fun _ => rfl
          _ = ∑ x, ∑ e, ∑ bit, lhsFn e x * rhsFn bit x := by
                congr 1; funext x; rw [Finset.sum_mul]; congr 1; funext e; rw [Finset.mul_sum]
          _ = ∑ e, ∑ x, ∑ bit, lhsFn e x * rhsFn bit x := Finset.sum_comm
          _ = ∑ e, ∑ bit, ∑ x, lhsFn e x * rhsFn bit x := by
                congr 1; funext e; exact Finset.sum_comm
      rw [hcomm]
      let eSnoc : (Fin r → Bool) × Bool ≃ (Fin (r + 1) → Bool) :=
        { toFun := fun eb => Fin.snoc eb.1 eb.2
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last r))
          left_inv := fun ⟨e, b⟩ => by ext i <;> simp
          right_inv := fun f => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro i'; simp }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eSnoc _ _ fun ⟨e, bit⟩ => ?_
      set eExt : Fin m → Bool := fun y =>
        if hy : (cert.order.symm y).val < r + 1 then
          Fin.snoc (α := fun _ => Bool) e bit ⟨_, hy⟩
        else false
      set ePrev : Fin m → Bool := fun y =>
        if hy : (cert.order.symm y).val < r then e ⟨_, hy⟩ else false
      have hlayer_agree : ∀ (k : Nat) (hk : k < cert.cut j.castSucc),
          (P.layerPolyMat k (by omega)).map (substBoolY ePrev) =
          (P.layerPolyMat k (by omega)).map (substBoolY eExt) := by
        intro k hk
        let j' := findBlock cert k (by omega)
        have ⟨hlo, hhi⟩ := findBlock_spec cert k (by omega)
        have hj'_lt : j'.val < r := by
          by_contra hge
          have hle : j.castSucc ≤ j'.castSucc := by show r ≤ j'.val; omega
          have hcut := cert.cut_strictMono.monotone hle
          dsimp only [j'] at hcut
          omega
        rw [substBoolY_layerPolyMat cert j' k (by omega) hlo hhi ePrev,
          substBoolY_layerPolyMat cert j' k (by omega) hlo hhi eExt]
        have heq_bit : ePrev (cert.order j') = eExt (cert.order j') := by
          simp only [ePrev, eExt, Equiv.symm_apply_apply, hj'_lt, ↓reduceDIte,
            show j'.val < r + 1 by omega]
          change e ⟨j'.val, hj'_lt⟩ =
            Fin.snoc (α := fun _ => Bool) e bit (⟨j'.val, hj'_lt⟩ : Fin r).castSucc
          rw [Fin.snoc_castSucc]
        rw [heq_bit]
      have hseg_agree : ∀ (t : Nat) (ht : t ≤ cert.cut j.castSucc),
          (P.segPolyMat 0 (Nat.zero_le d) t (Nat.zero_le t) (ht.trans ha)).map (substBoolY ePrev) =
          (P.segPolyMat 0 (Nat.zero_le d) t (Nat.zero_le t) (ht.trans ha)).map (substBoolY eExt) := by
        intro t ht
        induction t with
        | zero =>
            rw [P.segPolyMat_self]
            refine Matrix.ext fun i₁ i₂ => ?_
            simp only [Matrix.map_apply, Matrix.one_apply]
            split_ifs <;> simp
        | succ t' iht =>
            rw [P.segPolyMat_succ (Nat.zero_le d) (Nat.zero_le t') (ht.trans ha),
              matrix_map_mul_algHom, matrix_map_mul_algHom, iht (by omega),
              hlayer_agree t' (by omega)]
      have hbit_j : eExt (cert.order j) = bit := by
        simp only [eExt, Equiv.symm_apply_apply, j, Nat.lt_succ_self r, ↓reduceDIte]
        have hlast : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
        rw [hlast]
        simp
      have hblock_agree := substBoolY_block_segPolyMat cert j eExt (cert.cut j.succ) hab (le_refl _)
      rw [hbit_j] at hblock_agree
      have hPmul := P.segPolyMat_mul (Nat.zero_le d) (Nat.zero_le _) ha (cert.cut j.succ) hab hb
      have hPmap := congrArg (Matrix.map · (substBoolY eExt)) hPmul
      rw [matrix_map_mul_algHom] at hPmap
      have hentry := congrFun (congrFun hPmap p0) q0
      change ∑ x, lhsFn e x * rhsFn bit x =
        (P.segPolyMat 0 (Nat.zero_le d) (cert.cut j.succ) (Nat.zero_le _) hb).map (substBoolY eExt) p0 q0
      rw [hentry, Matrix.mul_apply, ← hseg_agree (cert.cut j.castSucc) (le_refl _), hblock_agree]

/-- **Proposition 1 & Appendix B (Read-Once Certified Exponential-Sum Closure):**
For any `LinearABP F (n + m) d` `P` that is read-once certified in the `m` auxiliary `Y`-variables,
there exists a `LinearABP F n d` `Q` computing the exponential Boolean sum
`∑_{e : Fin m → Bool} substBoolY e P.evalPoly` with `Q.totalSize ≤ 2 * P.totalSize`. -/
theorem er14_prop1_readOnce_expSum_closure {F : Type*} [CommSemiring F] {n m d : Nat}
    (P : LinearABP F (n + m) d) (cert : ReadOnceCertifiedY P) :
    ∃ Q : LinearABP F n d,
      Q.evalPoly = ∑ e : Fin m → Bool, substBoolY e P.evalPoly ∧
      Q.totalSize ≤ 2 * P.totalSize := by
  refine ⟨sumOverYABP P cert, ?_, sumOverYABP_totalSize_le P cert⟩
  unfold LinearABP.evalPoly
  have hpre := sumOverYABP_prefix_blocks P cert m (le_refl m)
  let ePerm : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun e y => e (cert.order.symm y)
      invFun := fun e y => e (cert.order y)
      left_inv := fun e => by funext y; simp
      right_inv := fun e => by funext y; simp }
  let e0 : Fin ((sumOverYABP P cert).width ⟨0, Nat.zero_lt_succ d⟩) ≃
      Fin (P.width ⟨0, Nat.zero_lt_succ d⟩) :=
    finCongr (sumYWidth_cut cert ⟨0, Nat.zero_lt_succ d⟩ ⟨⟨0, Nat.zero_lt_succ m⟩, cert.cut_zero⟩)
  let ed : Fin ((sumOverYABP P cert).width ⟨d, Nat.lt_succ_self d⟩) ≃
      Fin (P.width ⟨d, Nat.lt_succ_self d⟩) :=
    finCongr (sumYWidth_cut cert ⟨d, Nat.lt_succ_self d⟩ ⟨⟨m, Nat.lt_succ_self m⟩, cert.cut_last⟩)
  have hterm : ∀ (p : Fin ((sumOverYABP P cert).width ⟨0, Nat.zero_lt_succ d⟩))
      (q : Fin ((sumOverYABP P cert).width ⟨d, Nat.lt_succ_self d⟩)),
      (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d) d (Nat.zero_le d) (le_refl d) p q =
      ∑ e : Fin m → Bool,
        substBoolY e (P.segPolyMat 0 (Nat.zero_le d) d (Nat.zero_le d) (le_refl d) (e0 p) (ed q)) := by
    intro p q
    have hgen : ∀ (c : Nat) (hc : c = d) (hcd : c ≤ d)
        (hres : ∀ q' : Fin ((sumOverYABP P cert).width ⟨c, Nat.lt_succ_of_le hcd⟩),
          (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d) c (Nat.zero_le c) hcd p q' =
          ∑ e : Fin m → Bool,
            (P.segPolyMat 0 (Nat.zero_le d) c (Nat.zero_le c) hcd).map
              (substBoolY (fun y : Fin m =>
                if hy : (cert.order.symm y).val < m then e ⟨_, hy⟩ else false))
              (e0 p)
              (Fin.cast (sumYWidth_cut cert ⟨c, Nat.lt_succ_of_le hcd⟩
                ⟨⟨m, Nat.lt_succ_self m⟩, cert.cut_last.trans hc.symm⟩) q')),
        (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d) d (Nat.zero_le d) (le_refl d) p q =
        ∑ e : Fin m → Bool,
          substBoolY e (P.segPolyMat 0 (Nat.zero_le d) d (Nat.zero_le d) (le_refl d) (e0 p) (ed q)) := by
      intro c hc hcd hres
      subst hc
      rw [hres q]
      refine Fintype.sum_equiv ePerm _ _ fun e => ?_
      have he_eq : (fun y : Fin m =>
          if hy : (cert.order.symm y).val < m then e ⟨_, hy⟩ else false) = ePerm e := by
        funext y; simp [(cert.order.symm y).isLt, ePerm]
      rw [he_eq]
      rfl
    exact hgen (cert.cut ⟨m, Nat.lt_succ_self m⟩) cert.cut_last (cut_le_d cert _) (hpre p)
  calc
    ∑ p, ∑ q,
        ncConst ((sumOverYABP P cert).init p) *
          (sumOverYABP P cert).segPolyMat 0 (Nat.zero_le d) d (Nat.zero_le d) (le_refl d) p q *
          ncConst ((sumOverYABP P cert).final q)
      = ∑ p, ∑ q, ∑ e : Fin m → Bool,
          substBoolY e
            (ncConst (P.init (e0 p)) *
              P.segPolyMat 0 (Nat.zero_le d) d (Nat.zero_le d) (le_refl d) (e0 p) (ed q) *
              ncConst (P.final (ed q))) := by
        congr 1; funext p; congr 1; funext q
        rw [hterm p q, Finset.mul_sum, Finset.sum_mul]
        congr 1; funext e
        simp only [sumOverYABP, e0, ed, map_mul, substBoolY_ncConst]
        rfl
    _ = ∑ e : Fin m → Bool, ∑ p, ∑ q,
          substBoolY e
            (ncConst (P.init (e0 p)) *
              P.segPolyMat 0 (Nat.zero_le d) d (Nat.zero_le d) (le_refl d) (e0 p) (ed q) *
              ncConst (P.final (ed q))) := by
        calc
          ∑ p, ∑ q, ∑ e, _ = ∑ p, ∑ e, ∑ q, _ := by congr 1; funext p; exact Finset.sum_comm
          _ = ∑ e, ∑ p, ∑ q, _ := Finset.sum_comm
    _ = ∑ e : Fin m → Bool, substBoolY e
          (∑ p' : Fin (P.width ⟨0, Nat.zero_lt_succ d⟩),
            ∑ q' : Fin (P.width ⟨d, Nat.lt_succ_self d⟩),
              ncConst (P.init p') *
                P.segPolyMat 0 (Nat.zero_le d) d (Nat.zero_le d) (le_refl d) p' q' *
                ncConst (P.final q')) := by
        congr 1; funext e
        rw [map_sum]
        refine Fintype.sum_equiv e0 _ _ fun p => ?_
        rw [map_sum]
        refine Fintype.sum_equiv ed _ _ fun q => ?_
        rfl

/-! ## Section 5: Arithmetic Circuits, Hadamard Product, and Inline Hadamard-with-ABP Closure -/

/-- Left multiplication by `ncConst c` scales every word coefficient by `c`. -/
@[simp] theorem ncCoeff_const_mul {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (c : F) (f : NCPoly F n) :
    ncCoeff w (ncConst c * f) = c * ncCoeff w f := by
  rw [ncCoeff_mul, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ w.length⟩]
  · simp
  · intro k _ hk
    have hne : w.take k.val ≠ [] := fun hemp => hk (Fin.ext (show k.val = 0 by
      have hlen := congrArg List.length hemp
      rw [List.length_take, List.length_nil] at hlen; have hlt := k.isLt; omega))
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- A single gate in a topologically ordered arithmetic circuit over `F` in `n` variables. -/
inductive NCGate (F : Type*) (n : Nat) where
  | const (c : F)
  | var (i : Fin n)
  | add (l r : Nat)
  | mul (l r : Nat)

/-- Acyclicity predicate: gate `k` may only reference strictly earlier gate indices `< k`. -/
@[reducible] def NCGate.InputsLt {F : Type*} {n : Nat} (k : Nat) : NCGate F n → Prop
  | .const _ => True
  | .var _ => True
  | .add l r => l < k ∧ r < k
  | .mul l r => l < k ∧ r < k

/-- Monotonicity of `NCGate.InputsLt`. -/
theorem NCGate.InputsLt.mono {F : Type*} {n : Nat} {g : NCGate F n} {k₁ k₂ : Nat}
    (h : g.InputsLt k₁) (hle : k₁ ≤ k₂) : g.InputsLt k₂ := by
  cases g with
  | const _ | var _ => trivial
  | add l r => exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩
  | mul l r => exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩

/-- Structurally acyclic arithmetic circuit DAG over `F` in `n` variables (supports both
non-commutative evaluation in `NCPoly F n` and commutative evaluation in `MvPolynomial (Fin n) F`). -/
structure NCCircuit (F : Type*) (n : Nat) where
  gates : List (NCGate F n)
  hpos : 0 < gates.length
  wf : ∀ (k : Nat) (hk : k < gates.length), (gates[k]'hk).InputsLt k

/-- Gate count (size) of an `NCCircuit`. -/
def NCCircuit.size {F : Type*} {n : Nat} (C : NCCircuit F n) : Nat := C.gates.length

/-- Non-commutative evaluation of gate `k` in a topologically ordered gate list. -/
noncomputable def evalNCGates {F : Type*} [Semiring F] {n : Nat} (gates : List (NCGate F n)) :
    Nat → NCPoly F n
  | k =>
    if hk : k < gates.length then
      match gates[k]'hk with
      | .const c => ncConst c
      | .var i => ncVar F i
      | .add l r =>
          if _hl : l < k then
            if _hr : r < k then evalNCGates gates l + evalNCGates gates r else 0
          else 0
      | .mul l r =>
          if _hl : l < k then
            if _hr : r < k then evalNCGates gates l * evalNCGates gates r else 0
          else 0
    else 0

/-- Commutative evaluation of gate `k` in a topologically ordered gate list. -/
noncomputable def evalCommGates {F : Type*} [CommSemiring F] {n : Nat} (gates : List (NCGate F n)) :
    Nat → MvPolynomial (Fin n) F
  | k =>
    if hk : k < gates.length then
      match gates[k]'hk with
      | .const c => MvPolynomial.C c
      | .var i => MvPolynomial.X i
      | .add l r =>
          if _hl : l < k then
            if _hr : r < k then evalCommGates gates l + evalCommGates gates r else 0
          else 0
      | .mul l r =>
          if _hl : l < k then
            if _hr : r < k then evalCommGates gates l * evalCommGates gates r else 0
          else 0
    else 0

/-- Non-commutative polynomial computed at gate `k` of `C`. -/
noncomputable def NCCircuit.evalGate {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (k : Fin C.size) : NCPoly F n :=
  evalNCGates C.gates k.val

/-- Output non-commutative polynomial computed by `C`. -/
noncomputable def NCCircuit.eval {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n) :
    NCPoly F n :=
  evalNCGates C.gates (C.gates.length - 1)

/-- Output commutative polynomial computed by `C` in `MvPolynomial (Fin n) F`. -/
noncomputable def NCCircuit.evalComm {F : Type*} [CommSemiring F] {n : Nat} (C : NCCircuit F n) :
    MvPolynomial (Fin n) F :=
  evalCommGates C.gates (C.gates.length - 1)

/-- Commutative evaluation equals abelianization `ncToMvPoly` of non-commutative evaluation. -/
theorem evalCommGates_eq_ncToMvPoly {F : Type*} [CommSemiring F] {n : Nat}
    (gates : List (NCGate F n)) :
    ∀ k : Nat, evalCommGates gates k = ncToMvPoly (evalNCGates gates k) := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
      rw [evalCommGates, evalNCGates]
      by_cases hk : k < gates.length
      · simp only [hk, ↓reduceDIte]
        cases gates[k]'hk with
        | const c => simp
        | var i => simp
        | add l r => by_cases hl : l < k <;> by_cases hr : r < k <;> simp [hl, hr, ↓reduceDIte, ih]
        | mul l r => by_cases hl : l < k <;> by_cases hr : r < k <;> simp [hl, hr, ↓reduceDIte, ih]
      · simp [hk]

/-- `C.evalComm = ncToMvPoly C.eval` for every `NCCircuit`. -/
theorem NCCircuit.evalComm_eq_ncToMvPoly {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) : C.evalComm = ncToMvPoly C.eval :=
  evalCommGates_eq_ncToMvPoly C.gates _

/-- Appending gates to the end of a gate list preserves `evalNCGates` at all earlier indices. -/
theorem evalNCGates_append_left {F : Type*} [Semiring F] {n : Nat}
    (gates extra : List (NCGate F n)) :
    ∀ k : Nat, k < gates.length → evalNCGates (gates ++ extra) k = evalNCGates gates k := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk; have hk' : k < (gates ++ extra).length := by simp; omega
      rw [evalNCGates, evalNCGates]; simp only [hk, hk', ↓reduceDIte, List.getElem_append_left hk]
      cases gates[k]'hk with
      | const c => rfl
      | var i => rfl
      | add l r =>
          by_cases hl : l < k <;> by_cases hr : r < k
          · simp only [hl, hr, ↓reduceDIte, ih l hl (Nat.lt_trans hl hk), ih r hr (Nat.lt_trans hr hk)]
          · simp [hl, hr]
          · simp [hl]
          · simp [hl]
      | mul l r =>
          by_cases hl : l < k <;> by_cases hr : r < k
          · simp only [hl, hr, ↓reduceDIte, ih l hl (Nat.lt_trans hl hk), ih r hr (Nat.lt_trans hr hk)]
          · simp [hl, hr]
          · simp [hl]
          · simp [hl]

/-- Appending gates to the end of a gate list preserves `evalCommGates` at all earlier indices. -/
theorem evalCommGates_append_left {F : Type*} [CommSemiring F] {n : Nat}
    (gates extra : List (NCGate F n)) (k : Nat) (hk : k < gates.length) :
    evalCommGates (gates ++ extra) k = evalCommGates gates k := by
  rw [evalCommGates_eq_ncToMvPoly, evalCommGates_eq_ncToMvPoly, evalNCGates_append_left gates extra k hk]

/-- Append-only well-formed circuit builder for constructing polynomial-size DAG circuits. -/
structure NCGateBuilder (F : Type*) (n : Nat) where
  gates : List (NCGate F n)
  wf : ∀ (k : Nat) (hk : k < gates.length), (gates[k]'hk).InputsLt k

/-- Empty `NCGateBuilder`. -/
def NCGateBuilder.empty (F : Type*) (n : Nat) : NCGateBuilder F n :=
  ⟨[], fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- Push a single well-formed gate onto an `NCGateBuilder`. -/
def NCGateBuilder.push {F : Type*} {n : Nat} (b : NCGateBuilder F n)
    (g : NCGate F n) (hg : g.InputsLt b.gates.length) : NCGateBuilder F n where
  gates := b.gates ++ [g]
  wf := fun k hk => by
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < b.gates.length
    · rw [List.getElem_append_left hlt]; exact b.wf k hlt
    · have hkeq : k = b.gates.length := by omega
      subst hkeq; rw [List.getElem_append_right (le_refl _)]; simpa using hg

/-- Length of `b.push g hg` is `b.gates.length + 1`. -/
@[simp] theorem NCGateBuilder.push_length {F : Type*} {n : Nat} (b : NCGateBuilder F n)
    (g : NCGate F n) (hg : g.InputsLt b.gates.length) :
    (b.push g hg).gates.length = b.gates.length + 1 := by
  simp [NCGateBuilder.push]

/-- Pushing a gate preserves `evalNCGates` on all earlier indices `< b.gates.length`. -/
theorem NCGateBuilder.evalNC_push_old {F : Type*} [Semiring F] {n : Nat}
    (b : NCGateBuilder F n) (g : NCGate F n) (hg : g.InputsLt b.gates.length)
    {k : Nat} (hk : k < b.gates.length) :
    evalNCGates (b.push g hg).gates k = evalNCGates b.gates k :=
  evalNCGates_append_left b.gates [g] k hk

/-- Evaluation of a newly pushed `.const c` gate. -/
theorem NCGateBuilder.evalNC_push_const {F : Type*} [Semiring F] {n : Nat}
    (b : NCGateBuilder F n) (c : F) :
    evalNCGates (b.push (.const c) trivial).gates b.gates.length = ncConst c := by
  have hlt : b.gates.length < (b.push (.const c) trivial).gates.length := by simp
  rw [evalNCGates, dite_eq_left_of_eq_true (eq_true hlt)]
  simp only [NCGateBuilder.push, List.getElem_append_right (le_refl _), Nat.sub_self,
    List.getElem_cons_zero]

/-- Evaluation of a newly pushed `.var i` gate. -/
theorem NCGateBuilder.evalNC_push_var {F : Type*} [Semiring F] {n : Nat}
    (b : NCGateBuilder F n) (i : Fin n) :
    evalNCGates (b.push (.var i) trivial).gates b.gates.length = ncVar F i := by
  have hlt : b.gates.length < (b.push (.var i) trivial).gates.length := by simp
  rw [evalNCGates, dite_eq_left_of_eq_true (eq_true hlt)]
  simp only [NCGateBuilder.push, List.getElem_append_right (le_refl _), Nat.sub_self,
    List.getElem_cons_zero]

/-- Evaluation of a newly pushed `.add l r` gate. -/
theorem NCGateBuilder.evalNC_push_add {F : Type*} [Semiring F] {n : Nat}
    (b : NCGateBuilder F n) {l r : Nat} (hl : l < b.gates.length) (hr : r < b.gates.length) :
    evalNCGates (b.push (.add l r) ⟨hl, hr⟩).gates b.gates.length =
      evalNCGates b.gates l + evalNCGates b.gates r := by
  have hlt : b.gates.length < (b.push (.add l r) ⟨hl, hr⟩).gates.length := by simp
  rw [evalNCGates, dite_eq_left_of_eq_true (eq_true hlt)]
  simp only [↓reduceDIte, NCGateBuilder.push, List.getElem_append_right (le_refl _),
    Nat.sub_self, List.getElem_cons_zero, hl, hr, ↓reduceDIte]
  rw [evalNCGates_append_left b.gates _ l hl, evalNCGates_append_left b.gates _ r hr]

/-- Evaluation of a newly pushed `.mul l r` gate. -/
theorem NCGateBuilder.evalNC_push_mul {F : Type*} [Semiring F] {n : Nat}
    (b : NCGateBuilder F n) {l r : Nat} (hl : l < b.gates.length) (hr : r < b.gates.length) :
    evalNCGates (b.push (.mul l r) ⟨hl, hr⟩).gates b.gates.length =
      evalNCGates b.gates l * evalNCGates b.gates r := by
  have hlt : b.gates.length < (b.push (.mul l r) ⟨hl, hr⟩).gates.length := by simp
  rw [evalNCGates, dite_eq_left_of_eq_true (eq_true hlt)]
  simp only [NCGateBuilder.push, List.getElem_append_right (le_refl _), Nat.sub_self,
    List.getElem_cons_zero, hl, hr, ↓reduceDIte]
  rw [evalNCGates_append_left b.gates _ l hl, evalNCGates_append_left b.gates _ r hr]

/-- Prefix extension proof structure between two `NCGateBuilder`s. -/
structure NCGateBuilder.Extends {F : Type*} {n : Nat} (b₁ b₂ : NCGateBuilder F n) : Prop where
  exists_suffix : ∃ extra : List (NCGate F n), b₂.gates = b₁.gates ++ extra

/-- `Extends` is reflexive. -/
theorem NCGateBuilder.extends_refl {F : Type*} {n : Nat} (b : NCGateBuilder F n) :
    b.Extends b := ⟨⟨[], by simp⟩⟩

/-- `Extends` is transitive. -/
theorem NCGateBuilder.Extends.trans {F : Type*} {n : Nat} {b₁ b₂ b₃ : NCGateBuilder F n}
    (h12 : b₁.Extends b₂) (h23 : b₂.Extends b₃) : b₁.Extends b₃ := by
  obtain ⟨e1, h1⟩ := h12.exists_suffix; obtain ⟨e2, h2⟩ := h23.exists_suffix
  exact ⟨⟨e1 ++ e2, by rw [h2, h1, List.append_assoc]⟩⟩

/-- `push` produces an extension. -/
theorem NCGateBuilder.extends_push {F : Type*} {n : Nat} (b : NCGateBuilder F n)
    (g : NCGate F n) (hg : g.InputsLt b.gates.length) : b.Extends (b.push g hg) :=
  ⟨⟨[g], rfl⟩⟩

/-- `Extends` implies monotone length. -/
theorem NCGateBuilder.Extends.length_le {F : Type*} {n : Nat} {b₁ b₂ : NCGateBuilder F n}
    (h : b₁.Extends b₂) : b₁.gates.length ≤ b₂.gates.length := by
  obtain ⟨e, he⟩ := h.exists_suffix; rw [he]; simp

/-- `Extends` preserves `evalNCGates` at all earlier indices. -/
theorem NCGateBuilder.Extends.evalNC_eq {F : Type*} [Semiring F] {n : Nat}
    {b₁ b₂ : NCGateBuilder F n} (h : b₁.Extends b₂) {k : Nat} (hk : k < b₁.gates.length) :
    evalNCGates b₂.gates k = evalNCGates b₁.gates k := by
  obtain ⟨e, he⟩ := h.exists_suffix; rw [he]; exact evalNCGates_append_left b₁.gates e k hk

/-- `Extends` preserves `evalCommGates` at all earlier indices. -/
theorem NCGateBuilder.Extends.evalComm_eq {F : Type*} [CommSemiring F] {n : Nat}
    {b₁ b₂ : NCGateBuilder F n} (h : b₁.Extends b₂) {k : Nat} (hk : k < b₁.gates.length) :
    evalCommGates b₂.gates k = evalCommGates b₁.gates k := by
  rw [evalCommGates_eq_ncToMvPoly, evalCommGates_eq_ncToMvPoly, h.evalNC_eq hk]

/-- Push the sum of a list of existing gate indices (adding at most `idxs.length + 1` gates). -/
def NCGateBuilder.pushSum {F : Type*} [Semiring F] {n : Nat} :
    (b : NCGateBuilder F n) → (idxs : List Nat) → (∀ i ∈ idxs, i < b.gates.length) →
    { p : NCGateBuilder F n × Nat //
      b.Extends p.1 ∧
      p.2 < p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + idxs.length + 1 ∧
      evalNCGates p.1.gates p.2 = (idxs.map (evalNCGates b.gates)).sum }
  | b, [], _ =>
      ⟨(b.push (.const 0) trivial, b.gates.length), b.extends_push (.const 0) trivial, by simp,
       by simp, by simp [NCGateBuilder.evalNC_push_const, ncConst, ncMonomial]⟩
  | b, [a], hmem =>
      ⟨(b, a), b.extends_refl, hmem a List.mem_cons_self,
       by dsimp only; simp only [List.length_singleton]; omega, by simp⟩
  | b, a :: c :: tail, hmem => by
      have ha : a < b.gates.length := hmem a List.mem_cons_self
      have hrest : ∀ i ∈ c :: tail, i < b.gates.length := fun i hi => hmem i (List.mem_cons_of_mem a hi)
      obtain ⟨⟨b1, idx1⟩, hext1, hlt1, hlen1, hev1⟩ := b.pushSum (c :: tail) hrest
      dsimp only at hext1 hlt1 hlen1 hev1
      have ha1 : a < b1.gates.length := Nat.lt_of_lt_of_le ha hext1.length_le
      let b2 := b1.push (.add a idx1) ⟨ha1, hlt1⟩
      have h2len : b2.gates.length = b1.gates.length + 1 := b1.push_length _ _
      have hlt2 : b1.gates.length < b2.gates.length := by omega
      have hsz2 : b2.gates.length ≤ b.gates.length + (a :: c :: tail).length + 1 := by
        simp only [List.length_cons] at hlen1 ⊢; omega
      have hev2 : evalNCGates b2.gates b1.gates.length =
          ((a :: c :: tail).map (evalNCGates b.gates)).sum := by
        rw [NCGateBuilder.evalNC_push_add b1 ha1 hlt1, hext1.evalNC_eq ha, hev1]; simp
      exact ⟨(b2, b1.gates.length), hext1.trans (b1.extends_push (.add a idx1) ⟨ha1, hlt1⟩), hlt2, hsz2, hev2⟩

/-- Push the product of a list of existing gate indices (adding at most `idxs.length + 1` gates). -/
def NCGateBuilder.pushProd {F : Type*} [Semiring F] {n : Nat} :
    (b : NCGateBuilder F n) → (idxs : List Nat) → (∀ i ∈ idxs, i < b.gates.length) →
    { p : NCGateBuilder F n × Nat //
      b.Extends p.1 ∧
      p.2 < p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + idxs.length + 1 ∧
      evalNCGates p.1.gates p.2 = (idxs.map (evalNCGates b.gates)).prod }
  | b, [], _ =>
      ⟨(b.push (.const 1) trivial, b.gates.length), b.extends_push (.const 1) trivial, by simp,
       by simp, by simp [NCGateBuilder.evalNC_push_const, ncConst, ncMonomial, MonoidAlgebra.one_def]⟩
  | b, [a], hmem =>
      ⟨(b, a), b.extends_refl, hmem a List.mem_cons_self,
       by dsimp only; simp only [List.length_singleton]; omega, by simp⟩
  | b, a :: c :: tail, hmem => by
      have ha : a < b.gates.length := hmem a List.mem_cons_self
      have hrest : ∀ i ∈ c :: tail, i < b.gates.length := fun i hi => hmem i (List.mem_cons_of_mem a hi)
      obtain ⟨⟨b1, idx1⟩, hext1, hlt1, hlen1, hev1⟩ := b.pushProd (c :: tail) hrest
      dsimp only at hext1 hlt1 hlen1 hev1
      have ha1 : a < b1.gates.length := Nat.lt_of_lt_of_le ha hext1.length_le
      let b2 := b1.push (.mul a idx1) ⟨ha1, hlt1⟩
      have h2len : b2.gates.length = b1.gates.length + 1 := b1.push_length _ _
      have hlt2 : b1.gates.length < b2.gates.length := by omega
      have hsz2 : b2.gates.length ≤ b.gates.length + (a :: c :: tail).length + 1 := by
        simp only [List.length_cons] at hlen1 ⊢; omega
      have hev2 : evalNCGates b2.gates b1.gates.length =
          ((a :: c :: tail).map (evalNCGates b.gates)).prod := by
        rw [NCGateBuilder.evalNC_push_mul b1 ha1 hlt1, hext1.evalNC_eq ha, hev1]; simp
      exact ⟨(b2, b1.gates.length), hext1.trans (b1.extends_push (.mul a idx1) ⟨ha1, hlt1⟩), hlt2, hsz2, hev2⟩

/-- Finalize an `NCGateBuilder` with a designated output gate `outIdx < b.gates.length` into an
`NCCircuit` whose output is at the final gate (adding at most `2` gates). -/
def NCGateBuilder.finalize {F : Type*} [Semiring F] {n : Nat}
    (b : NCGateBuilder F n) (outIdx : Nat) (hout : outIdx < b.gates.length) :
    { C : NCCircuit F n // C.size ≤ b.gates.length + 2 ∧ C.eval = evalNCGates b.gates outIdx } := by
  by_cases hlast : outIdx = b.gates.length - 1
  · exact ⟨⟨b.gates, by omega, b.wf⟩, by simp [NCCircuit.size], by simp [NCCircuit.eval, hlast]⟩
  · let b1 := b.push (.const 0) trivial
    have h1len : b1.gates.length = b.gates.length + 1 := b.push_length _ _
    have hout1 : outIdx < b1.gates.length := by omega
    have hzero1 : b.gates.length < b1.gates.length := by omega
    let b2 := b1.push (.add outIdx b.gates.length) ⟨hout1, hzero1⟩
    have h2len : b2.gates.length = b.gates.length + 2 := by
      have hh := b1.push_length (.add outIdx b.gates.length) ⟨hout1, hzero1⟩
      change b2.gates.length = b1.gates.length + 1 at hh; omega
    refine ⟨⟨b2.gates, by omega, b2.wf⟩, by simp [NCCircuit.size, h2len], ?_⟩
    change evalNCGates b2.gates (b2.gates.length - 1) = evalNCGates b.gates outIdx
    rw [h2len, show b.gates.length + 2 - 1 = b1.gates.length by omega,
      NCGateBuilder.evalNC_push_add b1 hout1 hzero1, b.evalNC_push_old _ _ hout, b.evalNC_push_const]
    simp [ncConst, ncMonomial]

/-- **Hadamard Product of Non-Commutative Polynomials (`Definition 5.1`):**
Coefficient-wise product `(f ⊙ g)_w = f_w · g_w` on every word `w : List (Fin n)`. -/
noncomputable def ncHadamard {F : Type*} [Semiring F] {n : Nat}
    (f g : NCPoly F n) : NCPoly F n :=
  MonoidAlgebra.ofCoeff (Finsupp.zipWith (· * ·) (mul_zero 0) f.coeff g.coeff)

/-- Word coefficient of `ncHadamard f g`. -/
@[simp] theorem ncCoeff_ncHadamard {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (f g : NCPoly F n) :
    ncCoeff w (ncHadamard f g) = ncCoeff w f * ncCoeff w g := by simp [ncCoeff, ncHadamard]

/-- Zero on the left of `ncHadamard`. -/
@[simp] theorem ncHadamard_zero_left {F : Type*} [Semiring F] {n : Nat} (g : NCPoly F n) :
    ncHadamard 0 g = 0 := by apply ncCoeff_ext; intro w; simp

/-- Zero on the right of `ncHadamard`. -/
@[simp] theorem ncHadamard_zero_right {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    ncHadamard f 0 = 0 := by apply ncCoeff_ext; intro w; simp

/-- Left additivity of `ncHadamard`. -/
theorem ncHadamard_add_left {F : Type*} [Semiring F] {n : Nat} (f₁ f₂ g : NCPoly F n) :
    ncHadamard (f₁ + f₂) g = ncHadamard f₁ g + ncHadamard f₂ g := by apply ncCoeff_ext; intro w; simp [add_mul]

/-- Right additivity of `ncHadamard`. -/
theorem ncHadamard_add_right {F : Type*} [Semiring F] {n : Nat} (f g₁ g₂ : NCPoly F n) :
    ncHadamard f (g₁ + g₂) = ncHadamard f g₁ + ncHadamard f g₂ := by apply ncCoeff_ext; intro w; simp [mul_add]

/-- Right scalar linearity of `ncHadamard` over a commutative semiring. -/
theorem ncHadamard_const_mul_right {F : Type*} [CommSemiring F] {n : Nat}
    (f g : NCPoly F n) (c : F) :
    ncHadamard f (ncConst c * g) = ncConst c * ncHadamard f g := by
  apply ncCoeff_ext; intro w; simp only [ncCoeff_ncHadamard, ncCoeff_const_mul]; ring

/-- `ncHadamard` preserves homogeneity degree. -/
theorem isHomogNCPoly_ncHadamard_right {F : Type*} [Semiring F] {n d : Nat}
    {f g : NCPoly F n} (hg : IsHomogNCPoly d g) : IsHomogNCPoly d (ncHadamard f g) := by
  intro w hw; rw [ncCoeff_ncHadamard] at hw; exact hg w (fun h0 => hw (by rw [h0, mul_zero]))

/-- Vertex of a layered `NCABP F n d`: a pair `(k, u)` with `k : Fin (d + 1)` and
`u : Fin (B.width k)`. -/
abbrev ABPVertex {F : Type*} {n d : Nat} (B : NCABP F n d) :=
  (k : Fin (d + 1)) × Fin (B.width k)

/-- Explicit computable list of all vertices of `B : NCABP F n d`. -/
def abpVertexList {F : Type*} {n d : Nat} (B : NCABP F n d) : List (ABPVertex B) :=
  (List.finRange (d + 1)).flatMap fun k => (List.finRange (B.width k)).map fun u => ⟨k, u⟩

/-- Exact length of `abpVertexList B` equals `B.totalSize`. -/
theorem abpVertexList_length {F : Type*} {n d : Nat} (B : NCABP F n d) :
    (abpVertexList B).length = B.totalSize := by
  simp only [abpVertexList, List.length_flatMap, List.length_map, List.length_finRange,
    NCABP.totalSize]
  rw [(List.sum_toFinset B.width (List.nodup_finRange (d + 1))).symm,
    show (List.finRange (d + 1)).toFinset = Finset.univ by ext k; simp]

/-- Every vertex belongs to `abpVertexList B`. -/
theorem mem_abpVertexList {F : Type*} {n d : Nat} (B : NCABP F n d) (v : ABPVertex B) :
    v ∈ abpVertexList B := by rcases v with ⟨k, u⟩; simp [abpVertexList]

/-- `abpVertexList B` has no duplicates. -/
theorem abpVertexList_nodup {F : Type*} {n d : Nat} (B : NCABP F n d) :
    (abpVertexList B).Nodup := by
  rw [abpVertexList, List.nodup_flatMap]
  refine ⟨fun k _ => (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl), ?_⟩
  exact (List.nodup_finRange (d + 1)).imp fun {k₁ k₂} hne x hx1 hx2 => by
    simp only [List.mem_map] at hx1 hx2; obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
    exact hne (congrArg Sigma.fst h2).symm

/-- `NCABP.evalSeg` splits multiplicatively at any intermediate offset. -/
theorem abpEvalSeg_add {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (a m₁ : Nat) : ∀ (m₂ : Nat) (h : a + (m₁ + m₂) ≤ d)
    (u : Fin m₁ → Fin n) (v : Fin m₂ → Fin n),
    B.evalSeg a (m₁ + m₂) h (finWordAppend u v) =
      B.evalSeg a m₁ (by omega) u *
        (B.evalSeg (a + m₁) m₂ (by omega) v).submatrix
          id (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega))
  | 0, h, u, v => by
      have hfun : finWordAppend u v = u := by funext i; simp [finWordAppend]
      rw [hfun]; refine Matrix.ext fun p q => ?_; simp [NCABP.evalSeg, Matrix.mul_apply, Matrix.one_apply]
  | m₂ + 1, h, u, v => by
      have hcast :
          (fun j : Fin (m₁ + m₂) => finWordAppend u v j.castSucc) =
            finWordAppend u (fun j : Fin m₂ => v j.castSucc) := by
        funext j; simp only [finWordAppend, Fin.val_castSucc]; split_ifs <;> rfl
      have hlast : finWordAppend u v ⟨m₁ + m₂, Nat.lt_succ_self (m₁ + m₂)⟩ =
          v ⟨m₂, Nat.lt_succ_self m₂⟩ := by
        have hnot : ¬ (m₁ + m₂ < m₁) := by omega
        simp [finWordAppend, hnot]
      have hstep := abpEvalSeg_add B a m₁ m₂ (by omega) u (fun j => v j.castSucc)
      refine Matrix.ext fun p q => ?_
      change (B.evalSeg a (m₁ + m₂) (by omega) (fun j => finWordAppend u v j.castSucc) *
          B.edge (a + (m₁ + m₂)) h (finWordAppend u v ⟨m₁ + m₂, Nat.lt_succ_self _⟩)) p q =
        (B.evalSeg a m₁ (by omega) u *
          ((B.evalSeg (a + m₁) m₂ (by omega) (fun j => v j.castSucc) *
            B.edge (a + m₁ + m₂) (by omega) (v ⟨m₂, Nat.lt_succ_self m₂⟩)).submatrix
              id (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega)))) p q
      rw [hcast, hlast, hstep]
      have hedge :
          B.edge (a + (m₁ + m₂)) h (v ⟨m₂, Nat.lt_succ_self m₂⟩) =
          (B.edge (a + m₁ + m₂) (by omega) (v ⟨m₂, Nat.lt_succ_self m₂⟩)).submatrix
            (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega))
            (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega)) := by
        have hgen : ∀ (k₁ k₂ : Nat) (hk : k₁ = k₂) (h₁ : k₁ < d) (h₂ : k₂ < d),
            B.edge k₁ h₁ (v ⟨m₂, Nat.lt_succ_self m₂⟩) =
            (B.edge k₂ h₂ (v ⟨m₂, Nat.lt_succ_self m₂⟩)).submatrix
              (Fin.cast (by subst hk; rfl)) (Fin.cast (by subst hk; rfl)) := by
          intro k₁ k₂ hk _ _; subst hk; rfl
        exact hgen (a + (m₁ + m₂)) (a + m₁ + m₂) (by omega) h (by omega)
      rw [hedge]
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv
        (finCongr (by congr 1; apply Fin.ext; dsimp; omega)) _ _ fun _ => rfl)

/-- Path polynomial between two vertices `p, q : ABPVertex B` (`0` if `q.1 < p.1`, homogeneous of
degree `q.1 - p.1` if `p.1 ≤ q.1`). -/
noncomputable def abpVertexPoly {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (p q : ABPVertex B) : NCPoly F n :=
  if h : p.1.val ≤ q.1.val then
    ∑ w : Fin (q.1.val - p.1.val) → Fin n,
      ncMonomial (List.ofFn w)
        (B.evalSeg p.1.val (q.1.val - p.1.val) (by have := q.1.isLt; omega) w
          (Fin.cast (by congr 1) p.2)
          (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2))
  else 0

/-- `abpVertexPoly B p q = 0` whenever `¬ p.1.val ≤ q.1.val`. -/
theorem abpVertexPoly_eq_zero_of_not_le {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (p q : ABPVertex B) (h : ¬ p.1.val ≤ q.1.val) :
    abpVertexPoly B p q = 0 := by
  simp [abpVertexPoly, h]

/-- Word coefficient of `abpVertexPoly B p q` on `List.ofFn w` when `p.1 ≤ q.1`. -/
theorem ncCoeff_abpVertexPoly_ofFn {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (p q : ABPVertex B) (h : p.1.val ≤ q.1.val)
    (w : Fin (q.1.val - p.1.val) → Fin n) :
    ncCoeff (List.ofFn w) (abpVertexPoly B p q) =
      B.evalSeg p.1.val (q.1.val - p.1.val) (by have := q.1.isLt; omega) w
        (Fin.cast (by congr 1) p.2)
        (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2) := by
  simp only [abpVertexPoly, h, ↓reduceDIte, ncCoeff_sum]
  rw [Finset.sum_eq_single w]
  · simp
  · intro u _ hne
    rw [ncCoeff_ncMonomial]
    have hl : List.ofFn u ≠ List.ofFn w := fun heq => hne (by
      funext i; have := congrArg (fun l => l[i.val]?) heq; simp [i.isLt] at this; exact this)
    simp [hl]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `abpVertexPoly B p q` is homogeneous of degree `q.1 - p.1` whenever `p.1 ≤ q.1`. -/
theorem abpVertexPoly_isHomog {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (p q : ABPVertex B) (h : p.1.val ≤ q.1.val) :
    IsHomogNCPoly (q.1.val - p.1.val) (abpVertexPoly B p q) := by
  simp only [abpVertexPoly, h, ↓reduceDIte]
  apply isHomogNCPoly_sum; intro w _
  simpa using isHomogNCPoly_ncMonomial (List.ofFn w)
    (B.evalSeg p.1.val (q.1.val - p.1.val) (by have := q.1.isLt; omega) w
      (Fin.cast (by congr 1) p.2)
      (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2))

/-- Base case `const c` of `ncHadamard` with `abpVertexPoly B p q`. -/
theorem ncHadamard_const_abpVertexPoly {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (c : F) (p q : ABPVertex B) :
    ncHadamard (ncConst c) (abpVertexPoly B p q) = if p = q then ncConst c else 0 := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_ncHadamard, ncCoeff_ncConst]
  by_cases hw : w = []
  · subst hw; simp only [↓reduceIte]
    by_cases hle : p.1.val ≤ q.1.val
    · by_cases heq : p.1.val = q.1.val
      · have h0 : q.1.val - p.1.val = 0 := by omega
        have hlist : ([] : List (Fin n)) = List.ofFn (fun i : Fin (q.1.val - p.1.val) =>
            absurd (by have := i.isLt; omega : False) False.elim) := by
          apply List.ext_getElem <;> simp [h0]
        rw [hlist, ncCoeff_abpVertexPoly_ofFn B p q hle]
        have hseg : B.evalSeg p.1.val (q.1.val - p.1.val) (by have := q.1.isLt; omega)
            (fun i => absurd (by have := i.isLt; omega : False) False.elim)
            (Fin.cast (by congr 1) p.2)
            (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2) =
            if p = q then 1 else 0 := by
          rcases p with ⟨kp, up⟩; rcases q with ⟨kq, uq⟩
          dsimp only at heq h0 ⊢
          have hkeq : kp = kq := Fin.ext heq
          subst hkeq
          have hgen : ∀ (m : Nat) (hm : m = 0) (hle' : kp.val + m ≤ d) (w' : Fin m → Fin n)
              (p' : Fin (B.width ⟨kp.val, kp.isLt⟩))
              (q' : Fin (B.width ⟨kp.val + m, by omega⟩)),
              B.evalSeg kp.val m hle' w' p' q' = if p'.val = q'.val then 1 else 0 := by
            intro m hm _ _ p' q'; subst hm; simp [NCABP.evalSeg, Matrix.one_apply, Fin.ext_iff]
          rw [hgen _ h0 _ _ _ _]; simp [Fin.ext_iff]
        rw [hseg]; by_cases hpq : p = q <;> simp [hpq]
      · have hne : p ≠ q := fun h => heq (congrArg (fun v => v.1.val) h)
        have h0 : ncCoeff [] (abpVertexPoly B p q) = 0 := by
          by_contra hnz
          have := abpVertexPoly_isHomog B p q hle [] hnz
          simp at this; omega
        simp [hne, h0]
    · have hne : p ≠ q := fun h => hle (by rw [h])
      simp [abpVertexPoly_eq_zero_of_not_le B p q hle, hne]
  · simp only [hw, ↓reduceIte, zero_mul]; split_ifs <;> simp [hw]

/-- Base case `var i` of `ncHadamard` with `abpVertexPoly B p q`. -/
theorem ncHadamard_var_abpVertexPoly {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (i : Fin n) (p q : ABPVertex B) :
    ncHadamard (ncVar F i) (abpVertexPoly B p q) =
      if h : p.1.val + 1 = q.1.val then
        ncConst (B.edge p.1.val (by have := q.1.isLt; omega) i
          (Fin.cast (by congr 1) p.2) (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2)) *
          ncVar F i
      else 0 := by
  apply ncCoeff_ext; intro w; rw [ncCoeff_ncHadamard, ncCoeff_ncVar]
  by_cases hw : w = [i]
  · subst hw; simp only [↓reduceIte, one_mul]
    by_cases h1 : p.1.val + 1 = q.1.val
    · have hle : p.1.val ≤ q.1.val := by omega
      have hd1 : q.1.val - p.1.val = 1 := by omega
      have hlist : ([i] : List (Fin n)) = List.ofFn (fun _ : Fin (q.1.val - p.1.val) => i) := by
        apply List.ext_getElem <;> simp [hd1]
      have hR : ncCoeff [i]
          (ncConst (B.edge p.1.val (by have := q.1.isLt; omega) i
            (Fin.cast (by congr 1) p.2)
            (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2)) * ncVar F i) =
          B.edge p.1.val (by have := q.1.isLt; omega) i
            (Fin.cast (by congr 1) p.2)
            (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2) := by
        simp [ncCoeff_const_mul, ncCoeff_ncVar]
      simp only [h1, ↓reduceDIte, hR]; rw [hlist, ncCoeff_abpVertexPoly_ofFn B p q hle]
      have hseg : ∀ (m : Nat) (hm : m = 1) (hkm : p.1.val + m ≤ d)
          (p' : Fin (B.width ⟨p.1.val, by omega⟩))
          (q' : Fin (B.width ⟨p.1.val + m, by omega⟩)),
          B.evalSeg p.1.val m hkm (fun _ => i) p' q' =
          B.edge p.1.val (by omega) i (Fin.cast (by rfl) p') (Fin.cast (by subst hm; rfl) q') := by
        intro m hm hkm p' q'; subst hm; simp [NCABP.evalSeg]
      exact hseg (q.1.val - p.1.val) hd1 _ _ _
    · simp only [h1, ↓reduceDIte, ncCoeff_zero]
      by_cases hle : p.1.val ≤ q.1.val
      · by_contra hnz; have := abpVertexPoly_isHomog B p q hle [i] hnz; simp at this; omega
      · simp [abpVertexPoly_eq_zero_of_not_le B p q hle]
  · simp only [hw, ↓reduceIte, zero_mul]; split_ifs <;> simp [hw]

/-- **Core Multiplication Recurrence for Inline Hadamard-with-ABP:**
Over every commutative semiring `F`, for ANY `f, g : NCPoly F n` and `p, q : ABPVertex B`,
`ncHadamard (f * g) (abpVertexPoly B p q)` equals
`∑ z, ncHadamard f (abpVertexPoly B p z) * ncHadamard g (abpVertexPoly B z q)`. -/
theorem ncHadamard_mul_abpVertexPoly {F : Type*} [CommSemiring F] {n d : Nat}
    (B : NCABP F n d) (f g : NCPoly F n) (p q : ABPVertex B) :
    ncHadamard (f * g) (abpVertexPoly B p q) =
      ((abpVertexList B).map fun z =>
        ncHadamard f (abpVertexPoly B p z) * ncHadamard g (abpVertexPoly B z q)).sum := by
  rw [(List.sum_toFinset _ (abpVertexList_nodup B)).symm,
    show (abpVertexList B).toFinset = Finset.univ by ext z; simp [mem_abpVertexList]]
  apply ncCoeff_ext; intro w; rw [ncCoeff_ncHadamard, ncCoeff_sum]
  by_cases hle : p.1.val ≤ q.1.val
  · by_cases hlen : w.length = q.1.val - p.1.val
    · let wf : Fin (q.1.val - p.1.val) → Fin n := fun i => w[i.val]'(by omega)
      have hwf : List.ofFn wf = w := by apply List.ext_getElem <;> simp [wf, hlen]
      rw [← hwf, ncCoeff_mul, ncCoeff_abpVertexPoly_ofFn B p q hle wf, Finset.sum_mul,
        Fintype.sum_sigma]
      let fLayer (k : Fin (d + 1)) : F :=
        ∑ u : Fin (B.width k),
          ncCoeff (List.ofFn wf)
            (ncHadamard f (abpVertexPoly B p ⟨k, u⟩) * ncHadamard g (abpVertexPoly B ⟨k, u⟩ q))
      change (∑ j : Fin ((List.ofFn wf).length + 1), _) = ∑ k : Fin (d + 1), fLayer k
      have hzero_out : ∀ k : Fin (d + 1), ¬ (p.1.val ≤ k.val ∧ k.val ≤ q.1.val) → fLayer k = 0 := by
        intro k hnot; apply Finset.sum_eq_zero; intro u _
        by_cases h1 : p.1.val ≤ k.val
        · have h2 : ¬ k.val ≤ q.1.val := fun hk => hnot ⟨h1, hk⟩
          simp only [abpVertexPoly_eq_zero_of_not_le B ⟨k, u⟩ q h2,
            ncHadamard_zero_right, mul_zero, ncCoeff_zero]
        · simp only [abpVertexPoly_eq_zero_of_not_le B p ⟨k, u⟩ h1,
            ncHadamard_zero_right, zero_mul, ncCoeff_zero]
      let toLayer (j : Fin ((List.ofFn wf).length + 1)) : Fin (d + 1) :=
        ⟨p.1.val + j.val, by
          have hjlt : j.val < (q.1.val - p.1.val) + 1 := by simpa [List.length_ofFn] using j.isLt
          have hqlt := q.1.isLt; omega⟩
      have hinjL : Function.Injective toLayer := fun j₁ j₂ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [toLayer] at this; omega)
      symm; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image toLayer))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hinjL h)]; apply Finset.sum_congr rfl; intro j _
        have hjle : j.val ≤ q.1.val - p.1.val := by
          have := j.isLt; simp only [List.length_ofFn] at this; omega
        let k := toLayer j
        have hpk : p.1.val ≤ k.val := by simp [k, toLayer]
        have hkq : k.val ≤ q.1.val := by simp [k, toLayer]; omega
        have hdk1 : k.val - p.1.val = j.val := by simp [k, toLayer]
        have hdk2 : q.1.val - k.val = (q.1.val - p.1.val) - j.val := by simp [k, toLayer]; omega
        let wL : Fin (k.val - p.1.val) → Fin n := fun i => wf ⟨i.val, by omega⟩
        let wR : Fin (q.1.val - k.val) → Fin n := fun i => wf ⟨j.val + i.val, by omega⟩
        have htake : (List.ofFn wf).take j.val = List.ofFn wL := by
          apply List.ext_getElem <;> simp [wL, hdk1, hjle]
        have hdrop : (List.ofFn wf).drop j.val = List.ofFn wR := by
          apply List.ext_getElem <;> simp [wR, hdk2]
        have hwf_app : ∀ i : Fin (q.1.val - p.1.val),
            wf i = finWordAppend wL wR (Fin.cast (by omega) i) := by
          intro i; simp only [finWordAppend, Fin.val_cast]
          split_ifs with hlt
          · rfl
          · congr 1; apply Fin.ext; dsimp; omega
        have hterm_u : ∀ u : Fin (B.width k),
            ncCoeff (List.ofFn wf)
              (ncHadamard f (abpVertexPoly B p ⟨k, u⟩) * ncHadamard g (abpVertexPoly B ⟨k, u⟩ q)) =
            (ncCoeff ((List.ofFn wf).take j.val) f * ncCoeff ((List.ofFn wf).drop j.val) g) *
              (B.evalSeg p.1.val (k.val - p.1.val) (by have := k.isLt; omega) wL
                (Fin.cast (by congr 1) p.2) (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) u) *
               B.evalSeg k.val (q.1.val - k.val) (by have := q.1.isLt; omega) wR
                (Fin.cast (by congr 1) u) (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2)) := by
          intro u; rw [ncCoeff_mul, Finset.sum_eq_single j]
          · rw [ncCoeff_ncHadamard, ncCoeff_ncHadamard, htake, hdrop,
              ncCoeff_abpVertexPoly_ofFn B p ⟨k, u⟩ hpk wL,
              ncCoeff_abpVertexPoly_ofFn B ⟨k, u⟩ q hkq wR]; ring
          · intro j' _ hne
            have h0 : ncCoeff ((List.ofFn wf).take j'.val)
                (ncHadamard f (abpVertexPoly B p ⟨k, u⟩)) = 0 := by
              by_contra hnz
              have hd := isHomogNCPoly_ncHadamard_right (abpVertexPoly_isHomog B p ⟨k, u⟩ hpk) _ hnz
              have hlt' := j'.isLt; simp only [List.length_take, List.length_ofFn] at hd hlt'
              exact hne (Fin.ext (by omega))
            rw [h0, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [show fLayer (toLayer j) = ∑ u : Fin (B.width k),
            ncCoeff (List.ofFn wf) (ncHadamard f (abpVertexPoly B p ⟨k, u⟩) *
              ncHadamard g (abpVertexPoly B ⟨k, u⟩ q)) from rfl]
        simp_rw [hterm_u]
        rw [← Finset.mul_sum]
        congr 1
        have hsplit := abpEvalSeg_add B p.1.val (k.val - p.1.val) (q.1.val - k.val)
          (by have := q.1.isLt; omega) wL wR
        have hmat :
            B.evalSeg p.1.val (q.1.val - p.1.val) (by have := q.1.isLt; omega) wf
              (Fin.cast (by congr 1) p.2)
              (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2) =
            (B.evalSeg p.1.val ((k.val - p.1.val) + (q.1.val - k.val))
              (by have := q.1.isLt; omega) (finWordAppend wL wR))
              (Fin.cast (by congr 1) p.2)
              (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2) := by
          have hgen : ∀ (m : Nat) (hm : q.1.val - p.1.val = m) (h1 : p.1.val + (q.1.val - p.1.val) ≤ d)
              (h2 : p.1.val + m ≤ d) (w' : Fin m → Fin n)
              (hw' : ∀ i : Fin (q.1.val - p.1.val), wf i = w' (Fin.cast hm i)),
              B.evalSeg p.1.val (q.1.val - p.1.val) h1 wf
                (Fin.cast (by congr 1) p.2) (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2) =
              B.evalSeg p.1.val m h2 w'
                (Fin.cast (by congr 1) p.2) (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2) := by
            intro m hm _ _ w' hw'; subst hm; have : wf = w' := funext hw'; subst this; rfl
          exact hgen _ (by omega) _ _ _ hwf_app
        rw [hmat, hsplit, Matrix.mul_apply]; have hk_eq : p.1.val + (k.val - p.1.val) = k.val := by omega
        have heq_f : ∀ (a' b' : Nat) (hab : a' = b') (ha : a' < d + 1) (hb : b' < d + 1)
            (G₁ : Fin (B.width ⟨a', ha⟩) → F) (G₂ : Fin (B.width ⟨b', hb⟩) → F)
            (hG : ∀ u : Fin (B.width ⟨b', hb⟩), G₁ (Fin.cast (by subst hab; rfl) u) = G₂ u),
            (∑ u : Fin (B.width ⟨b', hb⟩), G₂ u) = ∑ u : Fin (B.width ⟨a', ha⟩), G₁ u := by
          intro a' b' hab _ _ G₁ G₂ hG; subst hab; apply Finset.sum_congr rfl; intro u _; exact (hG u).symm
        exact heq_f (p.1.val + (k.val - p.1.val)) k.val hk_eq _ _ _ _ fun u => by
          have hgen2 : ∀ (k₁ : Fin (d + 1)) (hk : k₁ = k)
              (h1 : k₁.val + (q.1.val - k.val) ≤ d) (h2 : k.val + (q.1.val - k.val) ≤ d)
              (u₂ : Fin (B.width k)),
              B.evalSeg k₁.val (q.1.val - k.val) h1 wR (Fin.cast (by subst hk; rfl) u₂)
                (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2) =
              B.evalSeg k.val (q.1.val - k.val) h2 wR u₂
                (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2) := by
            intro k₁ hk _ _ u₂; subst hk; rfl
          have hkfin : (⟨p.1.val + (k.val - p.1.val), by have := k.isLt; omega⟩ : Fin (d + 1)) = k :=
            Fin.ext hk_eq
          have hseg2 := hgen2 ⟨p.1.val + (k.val - p.1.val), by have := k.isLt; omega⟩ hkfin
            (by have := q.1.isLt; omega) (by have := q.1.isLt; omega) u
          congr 1
      · intro k _ hnot; apply hzero_out k; rintro ⟨h1, h2⟩; apply hnot
        refine Finset.mem_image.mpr ⟨⟨k.val - p.1.val, by simp only [List.length_ofFn]; omega⟩,
          Finset.mem_univ _, Fin.ext (by simp [toLayer]; omega)⟩
    · have hL0 : ncCoeff w (abpVertexPoly B p q) = 0 := by
        by_contra hnz; exact hlen (abpVertexPoly_isHomog B p q hle w hnz)
      rw [hL0, mul_zero]; symm; apply Finset.sum_eq_zero; intro z _
      by_cases h1 : p.1.val ≤ z.1.val
      · by_cases h2 : z.1.val ≤ q.1.val
        · rw [ncCoeff_mul]; apply Finset.sum_eq_zero; intro j _
          by_cases hj : j.val = z.1.val - p.1.val
          · have h0 : ncCoeff (w.drop j.val) (ncHadamard g (abpVertexPoly B z q)) = 0 := by
              by_contra hnz
              have hd := isHomogNCPoly_ncHadamard_right (abpVertexPoly_isHomog B z q h2) _ hnz
              simp only [List.length_drop] at hd; omega
            rw [h0, mul_zero]
          · have h0 : ncCoeff (w.take j.val) (ncHadamard f (abpVertexPoly B p z)) = 0 := by
              by_contra hnz
              have hd := isHomogNCPoly_ncHadamard_right (abpVertexPoly_isHomog B p z h1) _ hnz
              have hlt := j.isLt; simp only [List.length_take] at hd; omega
            rw [h0, zero_mul]
        · simp only [abpVertexPoly_eq_zero_of_not_le B z q h2,
            ncHadamard_zero_right, mul_zero, ncCoeff_zero]
      · simp only [abpVertexPoly_eq_zero_of_not_le B p z h1,
          ncHadamard_zero_right, zero_mul, ncCoeff_zero]
  · simp only [abpVertexPoly_eq_zero_of_not_le B p q hle, ncCoeff_zero, mul_zero]; symm
    apply Finset.sum_eq_zero; intro z _
    by_cases h1 : p.1.val ≤ z.1.val
    · have h2 : ¬ z.1.val ≤ q.1.val := by omega
      simp only [abpVertexPoly_eq_zero_of_not_le B z q h2,
        ncHadamard_zero_right, mul_zero, ncCoeff_zero]
    · simp only [abpVertexPoly_eq_zero_of_not_le B p z h1,
        ncHadamard_zero_right, zero_mul, ncCoeff_zero]

/-- Helper: build Hadamard-with-ABP circuit gates for one gate `k` of `C` across a list of
vertex pairs. -/
private def buildHadamardPairs {F : Type*} [CommSemiring F] {n d : Nat}
    (C : NCCircuit F n) (B : NCABP F n d)
    (k : Nat) (hk : k < C.gates.length)
    (prevIdx : (j : Nat) → j < k → ABPVertex B → ABPVertex B → Nat) :
    (pairs : List (ABPVertex B × ABPVertex B)) →
    (b : NCGateBuilder F n) →
    (hprev : ∀ j (hj : j < k) p q,
      prevIdx j hj p q < b.gates.length ∧
      evalNCGates b.gates (prevIdx j hj p q) =
        ncHadamard (evalNCGates C.gates j) (abpVertexPoly B p q)) →
    { res : NCGateBuilder F n × (ABPVertex B → ABPVertex B → Nat) //
      b.Extends res.1 ∧
      res.1.gates.length ≤ b.gates.length + pairs.length * (2 * B.totalSize + 4) ∧
      ∀ p q, (p, q) ∈ pairs →
        res.2 p q < res.1.gates.length ∧
        evalNCGates res.1.gates (res.2 p q) =
          ncHadamard (evalNCGates C.gates k) (abpVertexPoly B p q) }
  | [], b, _ => ⟨(b, fun _ _ => 0), b.extends_refl, by simp, fun _ _ h => absurd h (List.not_mem_nil)⟩
  | (p, q) :: rest, b, hprev => by
      have hpair :
          { step : NCGateBuilder F n × Nat //
            b.Extends step.1 ∧
            step.2 < step.1.gates.length ∧
            step.1.gates.length ≤ b.gates.length + (2 * B.totalSize + 4) ∧
            evalNCGates step.1.gates step.2 =
              ncHadamard (evalNCGates C.gates k) (abpVertexPoly B p q) } := by
        have hwf := C.wf k hk
        cases hgk : C.gates[k]'hk with
        | const c =>
            let g : NCGate F n := if p = q then .const c else .const 0
            have hg : g.InputsLt b.gates.length := by simp only [g]; split_ifs <;> trivial
            let b1 := b.push g hg
            have h1len : b1.gates.length = b.gates.length + 1 := b.push_length g hg
            have hlt1 : b.gates.length < b1.gates.length := by omega
            have hsz1 : b1.gates.length ≤ b.gates.length + (2 * B.totalSize + 4) := by omega
            have hev1 : evalNCGates b1.gates b.gates.length =
                ncHadamard (evalNCGates C.gates k) (abpVertexPoly B p q) := by
              have hCk : evalNCGates C.gates k = ncConst c := by rw [evalNCGates]; simp [hk, hgk]
              rw [hCk, ncHadamard_const_abpVertexPoly]
              by_cases hpq : p = q
              · simp only [b1, g, hpq, ↓reduceIte]; exact b.evalNC_push_const c
              · simp only [b1, g, hpq, ↓reduceIte]
                simpa [ncConst, ncMonomial] using b.evalNC_push_const 0
            exact ⟨(b1, b.gates.length), b.extends_push g hg, hlt1, hsz1, hev1⟩
        | var i =>
            by_cases h1 : p.1.val + 1 = q.1.val
            · let coeff : F := B.edge p.1.val (by have := q.1.isLt; omega) i
                (Fin.cast (by congr 1) p.2)
                (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q.2)
              let b1 := b.push (.const coeff) trivial
              let b2 := b1.push (.var i) trivial
              have hl1 : b1.gates.length = b.gates.length + 1 := b.push_length _ _
              have hl2 : b2.gates.length = b.gates.length + 2 := by
                have hh := b1.push_length (.var i) trivial
                change b2.gates.length = b1.gates.length + 1 at hh; omega
              let b3 := b2.push (.mul b.gates.length b1.gates.length) ⟨by omega, by omega⟩
              have hl3 : b3.gates.length = b.gates.length + 3 := by
                have hh := b2.push_length (.mul b.gates.length b1.gates.length) ⟨by omega, by omega⟩
                change b3.gates.length = b2.gates.length + 1 at hh; omega
              have hev3 : evalNCGates b3.gates b2.gates.length =
                  ncHadamard (evalNCGates C.gates k) (abpVertexPoly B p q) := by
                have hCk : evalNCGates C.gates k = ncVar F i := by rw [evalNCGates]; simp [hk, hgk]
                rw [hCk, ncHadamard_var_abpVertexPoly]
                simp only [h1, ↓reduceDIte]
                dsimp only [b3]
                rw [NCGateBuilder.evalNC_push_mul b2 (by omega) (by omega),
                  b1.evalNC_push_old _ _ (by omega), b.evalNC_push_const, b1.evalNC_push_var]
              exact ⟨(b3, b2.gates.length),
                (b.extends_push (.const coeff) trivial).trans
                  ((b1.extends_push (.var i) trivial).trans
                    (b2.extends_push (.mul b.gates.length b1.gates.length) ⟨by omega, by omega⟩)),
                by dsimp only; omega, by dsimp only; omega, hev3⟩
            · let b1 := b.push (.const 0) trivial
              have h1len : b1.gates.length = b.gates.length + 1 := b.push_length _ _
              have hev1 : evalNCGates b1.gates b.gates.length =
                  ncHadamard (evalNCGates C.gates k) (abpVertexPoly B p q) := by
                have hCk : evalNCGates C.gates k = ncVar F i := by rw [evalNCGates]; simp [hk, hgk]
                rw [hCk, ncHadamard_var_abpVertexPoly]
                simp only [h1, ↓reduceDIte]
                simpa [ncConst, ncMonomial] using b.evalNC_push_const 0
              exact ⟨(b1, b.gates.length), b.extends_push (.const 0) trivial,
                by dsimp only; omega, by dsimp only; omega, hev1⟩
        | add l r =>
            rw [hgk] at hwf; obtain ⟨hl, hr⟩ := hwf
            let b1 := b.push (.add (prevIdx l hl p q) (prevIdx r hr p q))
              ⟨(hprev l hl p q).1, (hprev r hr p q).1⟩
            have h1len : b1.gates.length = b.gates.length + 1 := b.push_length _ _
            have hev1 : evalNCGates b1.gates b.gates.length =
                ncHadamard (evalNCGates C.gates k) (abpVertexPoly B p q) := by
              have hCk : evalNCGates C.gates k = evalNCGates C.gates l + evalNCGates C.gates r := by
                rw [evalNCGates]; simp [hk, hgk, hl, hr]
              rw [hCk, ncHadamard_add_left,
                NCGateBuilder.evalNC_push_add b (hprev l hl p q).1 (hprev r hr p q).1,
                (hprev l hl p q).2, (hprev r hr p q).2]
            exact ⟨(b1, b.gates.length),
              b.extends_push (.add (prevIdx l hl p q) (prevIdx r hr p q))
                ⟨(hprev l hl p q).1, (hprev r hr p q).1⟩,
              by dsimp only; omega, by dsimp only; omega, hev1⟩
        | mul l r =>
            rw [hgk] at hwf; obtain ⟨hl, hr⟩ := hwf
            have hprods : ∀ (zs : List (ABPVertex B)) (b0 : NCGateBuilder F n)
                (_h0 : b.Extends b0),
                { pr : NCGateBuilder F n × List Nat //
                  b0.Extends pr.1 ∧
                  pr.2.length = zs.length ∧
                  pr.1.gates.length ≤ b0.gates.length + zs.length ∧
                  (∀ idx ∈ pr.2, idx < pr.1.gates.length) ∧
                  pr.2.map (evalNCGates pr.1.gates) =
                    zs.map fun z =>
                      ncHadamard (evalNCGates C.gates l) (abpVertexPoly B p z) *
                      ncHadamard (evalNCGates C.gates r) (abpVertexPoly B z q) } := by
              intro zs
              induction zs with
              | nil => intro b0 _; exact ⟨(b0, []), b0.extends_refl, rfl, by simp,
                  fun _ h => absurd h (List.not_mem_nil), rfl⟩
              | cons z zt ihz =>
                  intro b0 h0
                  have hlz : prevIdx l hl p z < b0.gates.length := Nat.lt_of_lt_of_le (hprev l hl p z).1 h0.length_le
                  have hrz : prevIdx r hr z q < b0.gates.length := Nat.lt_of_lt_of_le (hprev r hr z q).1 h0.length_le
                  let b1 := b0.push (.mul (prevIdx l hl p z) (prevIdx r hr z q)) ⟨hlz, hrz⟩
                  have h1len : b1.gates.length = b0.gates.length + 1 := b0.push_length _ _
                  let idxz := b0.gates.length
                  obtain ⟨⟨b2, restIdxs⟩, hext12, hlenR, hszR, hmemR, hmapR⟩ :=
                    ihz b1 (h0.trans (b0.extends_push _ _))
                  dsimp only at hext12 hlenR hszR hmemR hmapR
                  refine ⟨(b2, idxz :: restIdxs), (b0.extends_push _ _).trans hext12,
                    by simp [hlenR], by simp only [List.length_cons]; omega, ?_, ?_⟩
                  · intro idx hidx; simp only [List.mem_cons] at hidx; rcases hidx with rfl | hrest
                    · exact Nat.lt_of_lt_of_le (by omega : idxz < b1.gates.length) hext12.length_le
                    · exact hmemR idx hrest
                  · simp only [List.map_cons, hmapR]; congr 1
                    rw [hext12.evalNC_eq (by omega : idxz < b1.gates.length),
                      NCGateBuilder.evalNC_push_mul b0 hlz hrz,
                      h0.evalNC_eq (hprev l hl p z).1, h0.evalNC_eq (hprev r hr z q).1,
                      (hprev l hl p z).2, (hprev r hr z q).2]
            obtain ⟨⟨b1, pIdxs⟩, hext1, hplen, hbsz1, hpmem, hpmap⟩ :=
              hprods (abpVertexList B) b b.extends_refl
            dsimp only at hext1 hplen hbsz1 hpmem hpmap
            obtain ⟨⟨b2, outIdx⟩, hext2, houtlt, hbsz2, hsumEq⟩ := b1.pushSum pIdxs hpmem
            dsimp only at hext2 houtlt hbsz2 hsumEq
            refine ⟨(b2, outIdx), hext1.trans hext2, houtlt, ?_, ?_⟩
            · dsimp only; rw [hplen, abpVertexList_length] at hbsz2; rw [abpVertexList_length] at hbsz1; omega
            · dsimp only
              have hmul : evalNCGates C.gates k = evalNCGates C.gates l * evalNCGates C.gates r := by
                rw [evalNCGates]; simp [hk, hgk, hl, hr]
              rw [hmul, ncHadamard_mul_abpVertexPoly, hsumEq, hpmap]
      obtain ⟨⟨b1, idxPQ⟩, hext1, hidxlt, hbsz1, hidxev⟩ := hpair
      dsimp only at hext1 hidxlt hbsz1 hidxev
      have hprev1 : ∀ j (hj : j < k) p' q',
          prevIdx j hj p' q' < b1.gates.length ∧
          evalNCGates b1.gates (prevIdx j hj p' q') =
            ncHadamard (evalNCGates C.gates j) (abpVertexPoly B p' q') := fun j hj p' q' =>
        ⟨Nat.lt_of_lt_of_le (hprev j hj p' q').1 hext1.length_le,
         (hext1.evalNC_eq (hprev j hj p' q').1).trans (hprev j hj p' q').2⟩
      obtain ⟨⟨b2, rowRest⟩, hext2, hbsz2, hrowRest⟩ :=
        buildHadamardPairs C B k hk prevIdx rest b1 hprev1
      dsimp only at hext2 hbsz2 hrowRest
      let row : ABPVertex B → ABPVertex B → Nat := fun p' q' =>
        if p' = p ∧ q' = q then idxPQ else rowRest p' q'
      refine ⟨(b2, row), hext1.trans hext2, ?_, ?_⟩
      · simp only [List.length_cons]
        have hadd : (rest.length + 1) * (2 * B.totalSize + 4) =
            (2 * B.totalSize + 4) + rest.length * (2 * B.totalSize + 4) := by ring
        omega
      · intro p' q' hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        by_cases heq : p' = p ∧ q' = q
        · rcases heq with ⟨rfl, rfl⟩; simp only [row, and_self, ↓reduceIte]
          exact ⟨Nat.lt_of_lt_of_le hidxlt hext2.length_le, (hext2.evalNC_eq hidxlt).trans hidxev⟩
        · simp only [row, heq, ↓reduceIte]; exact hrowRest p' q' (hmem.resolve_left heq)

/-- Helper: build the Hadamard-with-ABP DP table across the first `r ≤ C.gates.length` gates. -/
private def buildHadamardTable {F : Type*} [CommSemiring F] {n d : Nat}
    (C : NCCircuit F n) (B : NCABP F n d) :
    (r : Nat) → (hr : r ≤ C.gates.length) →
    { res : NCGateBuilder F n × ((j : Nat) → j < r → ABPVertex B → ABPVertex B → Nat) //
      res.1.gates.length ≤ r * (B.totalSize * B.totalSize * (2 * B.totalSize + 4)) ∧
      ∀ j (hj : j < r) (p q : ABPVertex B),
        res.2 j hj p q < res.1.gates.length ∧
        evalNCGates res.1.gates (res.2 j hj p q) =
          ncHadamard (evalNCGates C.gates j) (abpVertexPoly B p q) }
  | 0, _ => ⟨(NCGateBuilder.empty F n, fun _ hj _ _ => absurd hj (Nat.not_lt_zero _)),
      by simp [NCGateBuilder.empty], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | r + 1, hr => by
      obtain ⟨⟨b0, tbl0⟩, hsz0, hinv0⟩ := buildHadamardTable C B r (Nat.le_of_succ_le hr)
      dsimp only at hsz0 hinv0
      let allPairs : List (ABPVertex B × ABPVertex B) :=
        (abpVertexList B).flatMap fun p => (abpVertexList B).map fun q => (p, q)
      have hall_len : allPairs.length = B.totalSize * B.totalSize := by
        simp only [allPairs, List.length_flatMap, List.length_map, abpVertexList_length]
        have hconst : ∀ (L : List (ABPVertex B)),
            (L.map fun _ => B.totalSize).sum = L.length * B.totalSize := by
          intro L; induction L with
          | nil => simp
          | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
        rw [hconst, abpVertexList_length]
      have hall_mem : ∀ p q : ABPVertex B, (p, q) ∈ allPairs := fun p q => by
        simp [allPairs, mem_abpVertexList]
      obtain ⟨⟨b1, row⟩, hext, hsz1, hrow⟩ :=
        buildHadamardPairs C B r hr tbl0 allPairs b0 hinv0
      dsimp only at hext hsz1 hrow
      let tbl1 : (j : Nat) → j < r + 1 → ABPVertex B → ABPVertex B → Nat := fun j hj p q =>
        if hlt : j < r then tbl0 j hlt p q else row p q
      refine ⟨(b1, tbl1), ?_, ?_⟩
      · dsimp only; rw [hall_len] at hsz1
        have hmul : (r + 1) * (B.totalSize * B.totalSize * (2 * B.totalSize + 4)) =
            r * (B.totalSize * B.totalSize * (2 * B.totalSize + 4)) +
              B.totalSize * B.totalSize * (2 * B.totalSize + 4) := by ring
        omega
      · intro j hj p q
        by_cases hlt : j < r
        · simp only [tbl1, hlt, ↓reduceDIte]
          exact ⟨Nat.lt_of_lt_of_le (hinv0 j hlt p q).1 hext.length_le,
            (hext.evalNC_eq (hinv0 j hlt p q).1).trans (hinv0 j hlt p q).2⟩
        · have hjeq : j = r := by omega
          subst hjeq; simp only [tbl1, lt_irrefl, ↓reduceDIte]; exact hrow p q (hall_mem p q)

/-- **Inline Constructive Hadamard-with-ABP Circuit Theorem (`er14_hadamard_abp_circuit`):**
Over every commutative semiring `F`, given ANY non-commutative arithmetic circuit `C : NCCircuit F n`
and ANY layered `NCABP F n d` `B`, there exists an explicit `NCCircuit F n` `D` computing
`ncHadamard C.eval B.evalPoly` with size
`D.size ≤ C.size * B.totalSize ^ 2 * (2 * B.totalSize + 4) + 3 * B.totalSize ^ 2 + 3`. -/
theorem er14_hadamard_abp_circuit {F : Type*} [CommSemiring F] {n d : Nat}
    (C : NCCircuit F n) (B : NCABP F n d) :
    ∃ D : NCCircuit F n,
      D.eval = ncHadamard C.eval B.evalPoly ∧
      D.size ≤ C.size * B.totalSize ^ 2 * (2 * B.totalSize + 4) + 3 * B.totalSize ^ 2 + 3 := by
  obtain ⟨⟨b0, tbl⟩, hsz0, hinv0⟩ := buildHadamardTable C B C.gates.length (le_refl _)
  dsimp only at hsz0 hinv0
  let kLast : Nat := C.gates.length - 1; have hkLast : kLast < C.gates.length := Nat.sub_lt C.hpos Nat.zero_lt_one
  let pairs0d : List (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩) × Fin (B.width ⟨d, Nat.lt_succ_self d⟩)) :=
    (List.finRange (B.width ⟨0, Nat.zero_lt_succ d⟩)).flatMap fun u =>
      (List.finRange (B.width ⟨d, Nat.lt_succ_self d⟩)).map fun v => (u, v)
  have hpairs_len : pairs0d.length ≤ B.totalSize * B.totalSize := by
    have h0le : B.width ⟨0, Nat.zero_lt_succ d⟩ ≤ B.totalSize :=
      Finset.single_le_sum (f := B.width) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hdle : B.width ⟨d, Nat.lt_succ_self d⟩ ≤ B.totalSize :=
      Finset.single_le_sum (f := B.width) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hlen : pairs0d.length =
        B.width ⟨0, Nat.zero_lt_succ d⟩ * B.width ⟨d, Nat.lt_succ_self d⟩ := by
      simp only [pairs0d, List.length_flatMap, List.length_map, List.length_finRange]
      have hconst : ∀ (m c : Nat), ((List.finRange m).map fun _ => c).sum = m * c := by
        intro m c
        have h1 : ∀ (L : List (Fin m)), (L.map fun _ => c).sum = L.length * c := by
          intro L; induction L with
          | nil => simp
          | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
        rw [h1, List.length_finRange]
      exact hconst _ _
    rw [hlen]; exact Nat.mul_le_mul h0le hdle
  have hterms : ∀ (ps : List (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩) × Fin (B.width ⟨d, Nat.lt_succ_self d⟩)))
      (b : NCGateBuilder F n) (_hext : b0.Extends b),
      { res : NCGateBuilder F n × List Nat //
        b.Extends res.1 ∧
        res.2.length = ps.length ∧
        res.1.gates.length ≤ b.gates.length + 2 * ps.length ∧
        (∀ idx ∈ res.2, idx < res.1.gates.length) ∧
        res.2.map (evalNCGates res.1.gates) =
          ps.map fun uv =>
            ncConst (B.init uv.1 * B.final uv.2) *
              ncHadamard C.eval (abpVertexPoly B ⟨⟨0, Nat.zero_lt_succ d⟩, uv.1⟩
                ⟨⟨d, Nat.lt_succ_self d⟩, uv.2⟩) } := by
    intro ps
    induction ps with
    | nil => intro b _; exact ⟨(b, []), b.extends_refl, rfl, by simp,
        fun _ h => absurd h (List.not_mem_nil), rfl⟩
    | cons uv rest ih =>
        intro b hext
        let p0 : ABPVertex B := ⟨⟨0, Nat.zero_lt_succ d⟩, uv.1⟩
        let qd : ABPVertex B := ⟨⟨d, Nat.lt_succ_self d⟩, uv.2⟩
        let b1 := b.push (.const (B.init uv.1 * B.final uv.2)) trivial
        have h1len : b1.gates.length = b.gates.length + 1 := b.push_length _ _
        have htbl : tbl kLast hkLast p0 qd < b1.gates.length :=
          Nat.lt_of_lt_of_le (hinv0 kLast hkLast p0 qd).1
            ((hext.trans (b.extends_push _ _)).length_le)
        let b2 := b1.push (.mul b.gates.length (tbl kLast hkLast p0 qd)) ⟨by omega, htbl⟩
        have h2len : b2.gates.length = b.gates.length + 2 := by
          have hh := b1.push_length (.mul b.gates.length (tbl kLast hkLast p0 qd)) ⟨by omega, htbl⟩
          change b2.gates.length = b1.gates.length + 1 at hh; omega
        obtain ⟨⟨b3, restIdxs⟩, hext23, hlenR, hszR, hmemR, hmapR⟩ :=
          ih b2 (hext.trans ((b.extends_push _ _).trans (b1.extends_push _ _)))
        dsimp only at hext23 hlenR hszR hmemR hmapR
        have hlenC : (b1.gates.length :: restIdxs).length = (uv :: rest).length := by
          rw [List.length_cons, List.length_cons, hlenR]
        have hszC : b3.gates.length ≤ b.gates.length + 2 * (uv :: rest).length := by rw [List.length_cons]; omega
        refine ⟨(b3, b1.gates.length :: restIdxs),
          ((b.extends_push _ _).trans (b1.extends_push _ _)).trans hext23, hlenC, hszC, ?_, ?_⟩
        · intro idx hidx; simp only [List.mem_cons] at hidx; rcases hidx with rfl | hrest
          · exact Nat.lt_of_lt_of_le (by omega : b1.gates.length < b2.gates.length) hext23.length_le
          · exact hmemR idx hrest
        · simp only [List.map_cons, hmapR]; congr 1
          rw [hext23.evalNC_eq (by omega : b1.gates.length < b2.gates.length),
            NCGateBuilder.evalNC_push_mul b1 (by omega) htbl, b.evalNC_push_const,
            NCGateBuilder.evalNC_push_old _ _ _
              (Nat.lt_of_lt_of_le (hinv0 kLast hkLast p0 qd).1 hext.length_le),
            hext.evalNC_eq (hinv0 kLast hkLast p0 qd).1, (hinv0 kLast hkLast p0 qd).2]; rfl
  obtain ⟨⟨b1, tIdxs⟩, _, htlen, hsz1, htmem, htmap⟩ := hterms pairs0d b0 b0.extends_refl
  dsimp only at htlen hsz1 htmem htmap
  obtain ⟨⟨b2, sumIdx⟩, _, hsumlt, hsz2, hsumEq⟩ := b1.pushSum tIdxs htmem
  dsimp only at hsumlt hsz2 hsumEq
  obtain ⟨D, hDsz, hDev⟩ := b2.finalize sumIdx hsumlt
  refine ⟨D, ?_, ?_⟩
  · rw [hDev, hsumEq, htmap]
    have hBeval :
        B.evalPoly =
          (pairs0d.map fun uv =>
            ncConst (B.init uv.1 * B.final uv.2) *
              abpVertexPoly B ⟨⟨0, Nat.zero_lt_succ d⟩, uv.1⟩ ⟨⟨d, Nat.lt_succ_self d⟩, uv.2⟩).sum := by
      have hfinSum : ∀ {m : Nat} (g : Fin m → NCPoly F n),
          ((List.finRange m).map g).sum = ∑ i : Fin m, g i := by
        intro m g
        rw [(List.sum_toFinset g (List.nodup_finRange m)).symm,
          show (List.finRange m).toFinset = Finset.univ by ext i; simp]
      have hsum_pairs :
          (pairs0d.map fun uv =>
            ncConst (B.init uv.1 * B.final uv.2) *
              abpVertexPoly B ⟨⟨0, Nat.zero_lt_succ d⟩, uv.1⟩ ⟨⟨d, Nat.lt_succ_self d⟩, uv.2⟩).sum =
          ∑ u : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩),
            ∑ v : Fin (B.width ⟨d, Nat.lt_succ_self d⟩),
              ncConst (B.init u * B.final v) *
                abpVertexPoly B ⟨⟨0, Nat.zero_lt_succ d⟩, u⟩ ⟨⟨d, Nat.lt_succ_self d⟩, v⟩ := by
        let g : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩) →
            Fin (B.width ⟨d, Nat.lt_succ_self d⟩) → NCPoly F n := fun u v =>
          ncConst (B.init u * B.final v) *
            abpVertexPoly B ⟨⟨0, Nat.zero_lt_succ d⟩, u⟩ ⟨⟨d, Nat.lt_succ_self d⟩, v⟩
        have hL : ∀ (L : List (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩))),
            ((L.flatMap fun u => (List.finRange (B.width ⟨d, Nat.lt_succ_self d⟩)).map fun v => (u, v)).map
              fun uv => g uv.1 uv.2).sum = (L.map fun u => ∑ v, g u v).sum := by
          intro L; induction L with
          | nil => simp
          | cons a t ih =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, ih, List.map_map, Function.comp_def, hfinSum]
        change ((pairs0d.map fun uv => g uv.1 uv.2).sum) = ∑ u, ∑ v, g u v; dsimp only [pairs0d]; rw [hL, hfinSum]
      rw [hsum_pairs]
      apply eq_of_isHomog_of_ncCoeff_ofFn B.evalPoly_isHomog
      · apply isHomogNCPoly_sum; intro u _; apply isHomogNCPoly_sum; intro v _ w hw
        rw [ncCoeff_const_mul] at hw
        have h0 := abpVertexPoly_isHomog B ⟨⟨0, Nat.zero_lt_succ d⟩, u⟩
          ⟨⟨d, Nat.lt_succ_self d⟩, v⟩ (Nat.zero_le d) w (fun hz => hw (by rw [hz, mul_zero]))
        simpa using h0
      · intro w
        rw [B.ncCoeff_evalPoly_ofFn w, NCABP.evalWordCoeff]
        simp only [dotProduct, Matrix.mulVec, ncCoeff_sum, ncCoeff_const_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
        have hseg :
            ncCoeff (List.ofFn w)
              (abpVertexPoly B ⟨⟨0, Nat.zero_lt_succ d⟩, u⟩ ⟨⟨d, Nat.lt_succ_self d⟩, v⟩) =
            B.evalPrefix d (le_refl d) w u v := by
          rw [ncCoeff_abpVertexPoly_ofFn B ⟨⟨0, Nat.zero_lt_succ d⟩, u⟩
            ⟨⟨d, Nat.lt_succ_self d⟩, v⟩ (Nat.zero_le d) w]
          have hpre : ∀ (m : Nat) (hm : m ≤ d) (w' : Fin m → Fin n),
              B.evalSeg 0 m (by omega) w' =
                (B.evalPrefix m hm w').submatrix id
                  (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega)) := by
            intro m; induction m with
            | zero =>
                intro _ _; refine Matrix.ext fun p q => ?_
                rw [Matrix.submatrix_apply]
                simp only [NCABP.evalSeg, NCABP.evalPrefix, Matrix.one_apply, id_eq,
                  Fin.ext_iff, Fin.val_cast]
            | succ m ih =>
                intro hm w'; refine Matrix.ext fun p q => ?_
                change (B.evalSeg 0 m (by omega) (fun j => w' j.castSucc) *
                    B.edge (0 + m) (by omega) (w' ⟨m, Nat.lt_succ_self m⟩)) p q =
                  (B.evalPrefix m (Nat.le_of_succ_le hm) (fun j => w' j.castSucc) *
                    B.edge m hm (w' ⟨m, Nat.lt_succ_self m⟩)) p
                    (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q)
                rw [ih (Nat.le_of_succ_le hm) (fun j => w' j.castSucc)]
                simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
                have hgen : ∀ (k₁ k₂ : Nat) (hk : k₁ = k₂) (h1 : k₁ < d) (h2 : k₂ < d)
                    (x : Fin (B.width ⟨k₁, by omega⟩)) (y : Fin (B.width ⟨k₁ + 1, by omega⟩)),
                    B.edge k₁ h1 (w' ⟨m, Nat.lt_succ_self m⟩) x y =
                    B.edge k₂ h2 (w' ⟨m, Nat.lt_succ_self m⟩)
                      (Fin.cast (by subst hk; rfl) x) (Fin.cast (by subst hk; rfl) y) := by
                  intro k₁ k₂ hk _ _ _ _; subst hk; rfl
                refine Fintype.sum_equiv (finCongr (by congr 1; apply Fin.ext; dsimp; omega))
                  _ _ fun x => ?_
                congr 1; exact hgen (0 + m) m (Nat.zero_add m) (by omega) hm x q
          have h0 := hpre d (le_refl d) w
          have h1 : B.evalSeg 0 (d - 0) (by omega) w = B.evalSeg 0 d (by omega) w := rfl
          rw [h1, h0, Matrix.submatrix_apply, id_eq]; congr 1
        rw [hseg]; ring
    rw [hBeval]
    have hdist : ∀ (L : List (NCPoly F n)),
        ncHadamard C.eval L.sum = (L.map (ncHadamard C.eval)).sum := by
      intro L; induction L with
      | nil => apply ncCoeff_ext; intro w; simp
      | cons a t ih => rw [List.sum_cons, ncHadamard_add_right, ih, List.map_cons, List.sum_cons]
    rw [hdist, List.map_map]; congr 1; apply List.map_congr_left
    intro uv _; exact (ncHadamard_const_mul_right _ _ _).symm
  · rw [sq]
    change D.size ≤ C.gates.length * (B.totalSize * B.totalSize) * (2 * B.totalSize + 4) +
      3 * (B.totalSize * B.totalSize) + 3
    have hmul : C.gates.length * (B.totalSize * B.totalSize * (2 * B.totalSize + 4)) =
        C.gates.length * (B.totalSize * B.totalSize) * (2 * B.totalSize + 4) := by ring
    omega

end PNP.ER14CayleyPermABPCore
