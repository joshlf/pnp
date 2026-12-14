/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RationalPolyhedronBitSizeCore
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# 2-Level Configurations, Homogenization, and the Flag (Simplicial) Core

This module formalizes Section 2 of Samuel Fiorini, Marco Macchia, and Kanstantsin Pashkovich,
*Bounds on the Number of 2-Level Polytopes, Cones, and Configurations*, *Discrete &
Computational Geometry* **65**(2):463–474 (2021), `doi:10.1007/s00454-020-00181-4`
(`arXiv:1806.06011`), entirely over `ℚ` (no real numbers, no measure theory).

## Main definitions

* `polar01 B`: the set of vectors `a` with `a ⬝ᵥ b ∈ {0, 1}` for all `b ∈ B`.
* `IsTwoLevelConfig A B`: a 2-level configuration: `A` and `B` both span the ambient space and
  are mutually maximal (`A = polar01 B`, `B = polar01 A`).
* `LinEquivConfig`: linear equivalence `A' = M⁻ᵀ A`, `B' = M B` of configurations.
* `InMd d S`, `IsMaximalMd d S`, `PermEquiv`: the class `M_d` of `0/1` matrices of rank `d`
  without repeated rows or columns, its maximal elements, and equality up to row and column
  permutations.
* `IsTwoLevelPair H V P`, `IsMaxTwoLevelPair H V P`, `IsTwoLevelPolytope P`: 2-level
  descriptions `P = {x | a ⬝ᵥ x ≥ β for (a, β) ∈ H} = conv V` with `0/1` slacks.
* `IsTwoLevelConePair A V K`, `IsMaxTwoLevelConePair A V K`, `IsTwoLevelCone K`: the analogous
  notions for pointed full-dimensional polyhedral cones.
* `homogRows H`, `homogPts V`: the homogenization `(a, β)`, `(v, -1)` of a polytope pair.
* `IsFlagCore`: the configuration-level form of a simplicial core (rows `a i` and points `b i`
  with `a i ⬝ᵥ b i = 1` and `a i ⬝ᵥ b j = 0` for `i < j`).

## Main results

* Remark 3 (`IsTwoLevelConfig.slackMatrix_isMaximalMd`) and its converse
  (`exists_config_of_isMaximalMd`): slack matrices of 2-level `d`-configurations are exactly
  the maximal elements of `M_d` up to row and column permutations.
* Lemmas 4 and 5 (`IsMaxTwoLevelConePair.isTwoLevelConfig`,
  `IsMaxTwoLevelPair.homog_isTwoLevelConfig`), with the homogenized cone living in dimension
  `d + 1` (the published statement of the alternative proof of Lemma 5 writes `ℝ^d`).
* Lemma 6 and Corollary 7 (`linEquivConfig_of_sameSlack`, `affEquivSet_of_linEquivConfig_homog`,
  `linEquivSet_of_linEquivConfig`).
* Lemmas 8 and 9 (`IsTwoLevelConfig.exists_linEquiv_zeroOne_left`,
  `IsTwoLevelConfig.exists_linEquiv_zeroOne_right`).
* Lemmas 10 and 11 (`IsMaxTwoLevelPair.exists_zeroOne_int_config`,
  `IsMaxTwoLevelConePair.exists_zeroOne_int_config`): the existence of a simplicial core, which
  the paper imports from the literature, is proved here from scratch by a flag induction
  (`exists_flagCore`), and the resulting unit lower-triangular `0/1` matrix is unimodular.

All statements are exact algebraic statements over `ℚ` and `ℤ`; no complexity-class separation
is claimed.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace PNP.FMP18TwoLevelConfigAndSimplicialCore

open PNP.RationalPolyhedronBitSizeCore

/-! ## Section 1: `0/1` values, polars, and 2-level configurations -/

/-- A rational number is `0/1`-valued. -/
def IsZeroOne (q : ℚ) : Prop := q = 0 ∨ q = 1

/-- `q ∈ {0, 1}` iff `q * (q - 1) = 0`; this quadratic form drives the lifts of Sections 4–6. -/
theorem isZeroOne_iff_mul_sub_one (q : ℚ) : IsZeroOne q ↔ q * (q - 1) = 0 := by
  unfold IsZeroOne
  rw [mul_eq_zero, sub_eq_zero]

/-- A `0/1` value is nonnegative. -/
theorem IsZeroOne.nonneg {q : ℚ} (h : IsZeroOne q) : 0 ≤ q := by
  rcases h with h | h <;> simp [h]

/-- A `0/1` value is at most one. -/
theorem IsZeroOne.le_one {q : ℚ} (h : IsZeroOne q) : q ≤ 1 := by
  rcases h with h | h <;> simp [h]

/-- A nonzero `0/1` value is one. -/
theorem IsZeroOne.eq_one_of_ne_zero {q : ℚ} (h : IsZeroOne q) (h0 : q ≠ 0) : q = 1 :=
  h.resolve_left h0

/-- `0` is `0/1`-valued. -/
theorem isZeroOne_zero : IsZeroOne 0 := Or.inl rfl

/-- `1` is `0/1`-valued. -/
theorem isZeroOne_one : IsZeroOne 1 := Or.inr rfl

/-- The set `{0, 1}^ι` of `0/1` vectors. -/
def zeroOneVectors (ι : Type*) : Set (ι → ℚ) := {x | ∀ i, IsZeroOne (x i)}

/-- The set `ℤ^ι ⊆ ℚ^ι` of integer vectors. -/
def intVectors (ι : Type*) : Set (ι → ℚ) := Set.range fun z : ι → ℤ => fun i => (z i : ℚ)

/-- For `ι = Fin n` the integer vectors are the `integerPoints` of the polyhedral anchor. -/
theorem intVectors_fin (n : ℕ) : intVectors (Fin n) = integerPoints n := rfl

/-- Every `0/1` vector is an integer vector. -/
theorem zeroOneVectors_subset_intVectors (ι : Type*) : zeroOneVectors ι ⊆ intVectors ι := by
  classical
  intro x hx
  refine ⟨fun i => if x i = 0 then 0 else 1, ?_⟩
  funext i
  rcases hx i with h | h <;> simp [h]

section Config

variable {ι : Type*} [Fintype ι]

/-- The `0/1` polar of `B`: all vectors whose inner product with every member of `B` is `0` or
`1`. A pair `(A, B)` is mutually maximal exactly when `A = polar01 B` and `B = polar01 A`. -/
def polar01 (B : Set (ι → ℚ)) : Set (ι → ℚ) := {a | ∀ b ∈ B, IsZeroOne (a ⬝ᵥ b)}

/-- **2-level configuration.** A pair `(A, B)` of sets of vectors of `ℚ^ι`, both linearly
spanning `ℚ^ι`, with all inner products `⟨a, b⟩ ∈ {0, 1}`, and both maximal with this property
(encoded as `A = polar01 B` and `B = polar01 A`). For `ι = Fin d` this is a 2-level
`d`-configuration. -/
structure IsTwoLevelConfig (A B : Set (ι → ℚ)) : Prop where
  -- `A` linearly spans the ambient space.
  span_left : Submodule.span ℚ A = ⊤
  -- `B` linearly spans the ambient space.
  span_right : Submodule.span ℚ B = ⊤
  -- `A` is maximal: it consists of all vectors with `0/1` inner products against `B`.
  left_eq : A = polar01 B
  -- `B` is maximal: it consists of all vectors with `0/1` inner products against `A`.
  right_eq : B = polar01 A

/-- **Linear equivalence of configurations.** `(A, B)` and `(A', B')` are linearly equivalent
when `A' = {M⁻ᵀ a | a ∈ A}` and `B' = {M b | b ∈ B}` for a non-singular matrix `M`. -/
def LinEquivConfig [DecidableEq ι] (A B A' B' : Set (ι → ℚ)) : Prop :=
  ∃ M : Matrix ι ι ℚ, IsUnit M.det ∧
    A' = (fun a => (M⁻¹)ᵀ *ᵥ a) '' A ∧ B' = (fun b => M *ᵥ b) '' B

/-- **Same slack matrix up to permutations.** Bijections `σ : A ≃ A'` and `τ : B ≃ B'` that
preserve all inner products, i.e. the slack matrices `S(A, B)` and `S(A', B')` agree up to a
permutation of rows and columns. -/
def SameSlack {κ : Type*} [Fintype κ] (A B : Set (ι → ℚ)) (A' B' : Set (κ → ℚ)) : Prop :=
  ∃ (σ : A ≃ A') (τ : B ≃ B'), ∀ (a : A) (b : B),
    (σ a : κ → ℚ) ⬝ᵥ (τ b : κ → ℚ) = (a : ι → ℚ) ⬝ᵥ (b : ι → ℚ)

/-- The slack matrix `S(A, B)` with rows indexed by `A`, columns by `B`, and entries
`⟨a, b⟩`. -/
def slackMatrix (A B : Set (ι → ℚ)) : Matrix A B ℚ :=
  fun a b => (a : ι → ℚ) ⬝ᵥ (b : ι → ℚ)

end Config

/-! ## Section 2: the class `M_d` of rank-`d` `0/1` matrices -/

section Md

/-- **The class `M_d`.** A `0/1` matrix of rank `d` with no repeated row and no repeated
column. -/
structure InMd (d : ℕ) {R C : Type*} [Fintype R] [Fintype C] (S : Matrix R C ℚ) : Prop where
  -- All entries are `0` or `1`.
  zero_one : ∀ i j, IsZeroOne (S i j)
  -- The rank is `d`.
  rank_eq : S.rank = d
  -- No repeated rows.
  row_inj : ∀ i i', (∀ j, S i j = S i' j) → i = i'
  -- No repeated columns.
  col_inj : ∀ j j', (∀ i, S i j = S i j') → j = j'

/-- Two matrices agree up to a permutation (re-indexing) of rows and of columns. -/
def PermEquiv {R C R' C' : Type*} (S : Matrix R C ℚ) (S' : Matrix R' C' ℚ) : Prop :=
  ∃ (σ : R ≃ R') (τ : C ≃ C'), ∀ i j, S' (σ i) (τ j) = S i j

/-- **Maximal element of `M_d`.** `S ∈ M_d` is maximal when it is not a proper submatrix of
another matrix of `M_d`: whenever `S` embeds as a submatrix (via injections `f`, `g` of rows and
columns) into some `S' ∈ M_d`, the embedding uses all rows and all columns of `S'`. -/
def IsMaximalMd (d : ℕ) {R C : Type*} [Fintype R] [Fintype C] (S : Matrix R C ℚ) : Prop :=
  InMd d S ∧ ∀ (m n : ℕ) (S' : Matrix (Fin m) (Fin n) ℚ), InMd d S' →
    ∀ (f : R → Fin m) (g : C → Fin n), Function.Injective f → Function.Injective g →
      (∀ i j, S' (f i) (g j) = S i j) → Function.Surjective f ∧ Function.Surjective g

end Md

/-! ## Section 3: 2-level polytopes and cones -/

section Polytope

variable {ι : Type*} [Fintype ι]

/-- The polyhedron `{x | a ⬝ᵥ x ≥ β for all (a, β) ∈ H}` cut out by a set `H` of
inequalities. -/
def polyhedronOf (H : Set ((ι → ℚ) × ℚ)) : Set (ι → ℚ) := {x | ∀ h ∈ H, h.2 ≤ h.1 ⬝ᵥ x}

/-- The slack `a ⬝ᵥ v - β` of the point `v` in the inequality `h = (a, β)`. -/
def slackAt (h : (ι → ℚ) × ℚ) (v : ι → ℚ) : ℚ := h.1 ⬝ᵥ v - h.2

/-- **Pair of 2-level descriptions.** A finite inequality system `H` and a finite point set `V`
with `P = {x | H} = conv V` (equations (1)) and all slacks in `{0, 1}` (equation (3)). -/
structure IsTwoLevelPair (H : Set ((ι → ℚ) × ℚ)) (V : Set (ι → ℚ)) (P : Set (ι → ℚ)) :
    Prop where
  -- The inequality system is finite.
  H_finite : H.Finite
  -- The point set is finite.
  V_finite : V.Finite
  -- Outer description.
  eq_poly : P = polyhedronOf H
  -- Inner description.
  eq_hull : P = convexHull ℚ V
  -- All slacks are `0` or `1`.
  slack01 : ∀ h ∈ H, ∀ v ∈ V, IsZeroOne (slackAt h v)

/-- All inequalities having `0/1` slack on every point of `V`. -/
def polarIneq (V : Set (ι → ℚ)) : Set ((ι → ℚ) × ℚ) := {h | ∀ v ∈ V, IsZeroOne (slackAt h v)}

/-- All points having `0/1` slack in every inequality of `H`. -/
def polarPts (H : Set ((ι → ℚ) × ℚ)) : Set (ι → ℚ) := {v | ∀ h ∈ H, IsZeroOne (slackAt h v)}

/-- **Maximal pair of 2-level descriptions.** A pair of 2-level descriptions to which neither an
inequality nor a point can be added: `H` consists of all inequalities with `0/1` slacks on `V`
and `V` of all points with `0/1` slacks in `H`. -/
structure IsMaxTwoLevelPair (H : Set ((ι → ℚ) × ℚ)) (V : Set (ι → ℚ)) (P : Set (ι → ℚ)) :
    Prop where
  -- The underlying pair of 2-level descriptions.
  pair : IsTwoLevelPair H V P
  -- Maximality of the inequality system.
  H_eq : H = polarIneq V
  -- Maximality of the point set.
  V_eq : V = polarPts H

/-- Full-dimensionality: the affine hull is the whole space. -/
def FullDim (P : Set (ι → ℚ)) : Prop := affineSpan ℚ P = ⊤

/-- **2-level polytope.** A full-dimensional polytope admitting a pair of 2-level descriptions,
i.e. a slack matrix with `0/1` entries. For `ι = Fin d` this is a 2-level `d`-polytope. -/
def IsTwoLevelPolytope (P : Set (ι → ℚ)) : Prop := FullDim P ∧ ∃ H V, IsTwoLevelPair H V P

/-- Affine equivalence of two subsets of (possibly differently indexed) rational spaces: one is
the image of the other under a bijective affine map. -/
def AffEquivSet {κ : Type*} (P : Set (ι → ℚ)) (Q : Set (κ → ℚ)) : Prop :=
  ∃ μ : (ι → ℚ) ≃ᵃ[ℚ] (κ → ℚ), μ '' P = Q

/-- Homogenization `(a, β)` of the inequality `a ⬝ᵥ x ≥ β`, as a vector of `ℚ^{ι ⊕ Unit}`. -/
def homogRow (h : (ι → ℚ) × ℚ) : ι ⊕ Unit → ℚ := Sum.elim h.1 fun _ => h.2

/-- Homogenization `(v, -1)` of the point `v`. -/
def homogPt (v : ι → ℚ) : ι ⊕ Unit → ℚ := Sum.elim v fun _ => -1

/-- The row set `A' = {(a, β)}` of Lemma 5. -/
def homogRows (H : Set ((ι → ℚ) × ℚ)) : Set (ι ⊕ Unit → ℚ) := homogRow '' H

/-- The point set `B' = {(v, -1)} ∪ {0}` of Lemma 5. -/
def homogPts (V : Set (ι → ℚ)) : Set (ι ⊕ Unit → ℚ) := insert 0 (homogPt '' V)

/-- The polyhedral cone `{x | a ⬝ᵥ x ≥ 0 for all a ∈ A}`. -/
def coneOf (A : Set (ι → ℚ)) : Set (ι → ℚ) := {x | ∀ a ∈ A, 0 ≤ a ⬝ᵥ x}

/-- The conic hull `cone V`: all finite nonnegative combinations of members of `V`. -/
def conicHull (V : Set (ι → ℚ)) : Set (ι → ℚ) :=
  {x | ∃ (s : Finset (ι → ℚ)) (c : (ι → ℚ) → ℚ), (↑s : Set (ι → ℚ)) ⊆ V ∧
    (∀ v ∈ s, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • v}

/-- **Pair of 2-level descriptions of a cone.** `K = {x | A x ≥ 0} = cone V` with all inner
products `a ⬝ᵥ v ∈ {0, 1}`. -/
structure IsTwoLevelConePair (A V K : Set (ι → ℚ)) : Prop where
  -- The row set is finite.
  A_finite : A.Finite
  -- The generator set is finite.
  V_finite : V.Finite
  -- Outer description.
  eq_cone : K = coneOf A
  -- Inner description.
  eq_hull : K = conicHull V
  -- All slacks are `0` or `1`.
  slack01 : ∀ a ∈ A, ∀ v ∈ V, IsZeroOne (a ⬝ᵥ v)

/-- **Maximal pair of 2-level descriptions of a cone.** Neither a row nor a generator can be
added while keeping all slacks in `{0, 1}`. -/
structure IsMaxTwoLevelConePair (A V K : Set (ι → ℚ)) : Prop where
  -- The underlying pair of 2-level descriptions.
  pair : IsTwoLevelConePair A V K
  -- Maximality of the row set.
  A_eq : A = polar01 V
  -- Maximality of the generator set.
  V_eq : V = polar01 A

/-- A cone is *pointed and full-dimensional* when it linearly spans the space and contains no
line. -/
def IsPointedFullDim (K : Set (ι → ℚ)) : Prop :=
  Submodule.span ℚ K = ⊤ ∧ ∀ x ∈ K, -x ∈ K → x = 0

/-- **2-level cone.** A pointed, full-dimensional polyhedral cone admitting a slack matrix with
`0/1` entries. For `ι = Fin d` this is a 2-level `d`-cone. -/
def IsTwoLevelCone (K : Set (ι → ℚ)) : Prop :=
  IsPointedFullDim K ∧ ∃ A V, IsTwoLevelConePair A V K

/-- Linear equivalence of two subsets of `ℚ^ι`: one is the image of the other under a linear
automorphism. -/
def LinEquivSet (K K' : Set (ι → ℚ)) : Prop := ∃ e : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ), e '' K = K'

end Polytope

/-! ## Section 4: linear-algebra toolkit (dot products, spans, bases) -/

section LinAlg

variable {ι : Type*} [Fintype ι]

/-- A vector orthogonal to a set is orthogonal to its linear span. -/
theorem dot_eq_zero_of_mem_span {S : Set (ι → ℚ)} {c x : ι → ℚ}
    (h : ∀ w ∈ S, c ⬝ᵥ w = 0) (hx : x ∈ Submodule.span ℚ S) : c ⬝ᵥ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem w hw => exact h w hw
  | zero => exact dotProduct_zero c
  | add u v _ _ hu hv => rw [dotProduct_add, hu, hv, add_zero]
  | smul r u _ hu => rw [dotProduct_smul, hu, smul_zero]

/-- Only the zero vector is orthogonal to a spanning set. -/
theorem eq_zero_of_forall_dot {S : Set (ι → ℚ)} (hS : Submodule.span ℚ S = ⊤) {c : ι → ℚ}
    (h : ∀ w ∈ S, c ⬝ᵥ w = 0) : c = 0 := by
  classical
  funext i
  have h1 : c ⬝ᵥ (Pi.single i 1 : ι → ℚ) = 0 :=
    dot_eq_zero_of_mem_span h (hS ▸ Submodule.mem_top)
  simpa using h1

/-- Two vectors with the same inner products against a spanning set are equal. -/
theorem eq_of_forall_dot_eq {S : Set (ι → ℚ)} (hS : Submodule.span ℚ S = ⊤) {c c' : ι → ℚ}
    (h : ∀ w ∈ S, c ⬝ᵥ w = c' ⬝ᵥ w) : c = c' := by
  have h0 : c - c' = 0 :=
    eq_zero_of_forall_dot hS fun w hw => by rw [sub_dotProduct, h w hw, sub_self]
  exact sub_eq_zero.mp h0

/-- A set is spanning as soon as only the zero vector is orthogonal to it. -/
theorem span_eq_top_of_forall_dot {S : Set (ι → ℚ)}
    (h : ∀ c : ι → ℚ, (∀ w ∈ S, c ⬝ᵥ w = 0) → c = 0) : Submodule.span ℚ S = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hf0
  have hrep : ∀ x : ι → ℚ, f x = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp only [dotProduct, smul_eq_mul, mul_comm]
  have hc0 : (fun i => f fun j => if i = j then (1 : ℚ) else 0) = 0 := h _ fun w hw => by
    rw [← hrep]
    exact LinearMap.mem_ker.mp (hf (Submodule.subset_span hw))
  refine LinearMap.ext fun x => ?_
  rw [hrep, hc0, zero_dotProduct]
  rfl

/-- Two matrices that agree on a spanning set are equal. -/
theorem matrix_eq_of_mulVec_eq {κ : Type*} {S : Set (ι → ℚ)} (hS : Submodule.span ℚ S = ⊤)
    {P Q : Matrix κ ι ℚ} (h : ∀ w ∈ S, P *ᵥ w = Q *ᵥ w) : P = Q := by
  funext k
  exact eq_of_forall_dot_eq hS fun w hw => congrFun (h w hw) k

/-- From a spanning set one can select a basis indexed by the coordinate type. -/
theorem exists_basis_subset {B : Set (ι → ℚ)} (hB : Submodule.span ℚ B = ⊤) :
    ∃ b : ι → ι → ℚ, (∀ i, b i ∈ B) ∧ LinearIndependent ℚ b ∧
      Submodule.span ℚ (Set.range b) = ⊤ := by
  classical
  obtain ⟨s, hsB, hspan, hli⟩ := exists_linearIndependent ℚ B
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : s → ι → ℚ)) := by
    rw [Subtype.range_coe, hspan, hB]
  let bs : Module.Basis s ℚ (ι → ℚ) := Module.Basis.mk hli htop
  let e : ι ≃ s := (Pi.basisFun ℚ ι).indexEquiv bs
  refine ⟨fun i => (e i : ι → ℚ), fun i => hsB (e i).2, hli.comp e e.injective, ?_⟩
  have hr : Set.range (fun i => (e i : ι → ℚ)) = s := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  rw [hr, hspan, hB]

/-- The identity `⟨Nᵀ a, M b⟩ = ⟨a, b⟩` for a matrix `M` with left inverse `N`. -/
theorem dot_transpose_mulVec_mulVec [DecidableEq ι] {M N : Matrix ι ι ℚ} (h : N * M = 1)
    (a b : ι → ℚ) : (Nᵀ *ᵥ a) ⬝ᵥ (M *ᵥ b) = a ⬝ᵥ b := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

/-- The identity `⟨Mᵀ a, b⟩ = ⟨a, M b⟩`. -/
theorem dot_transpose_mulVec (M : Matrix ι ι ℚ) (a b : ι → ℚ) :
    (Mᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

/-- The image of a spanning set under an invertible matrix is spanning. -/
theorem span_image_mulVec_eq_top [DecidableEq ι] {M N : Matrix ι ι ℚ} (h : N * M = 1)
    {B : Set (ι → ℚ)} (hB : Submodule.span ℚ B = ⊤) :
    Submodule.span ℚ ((fun b => M *ᵥ b) '' B) = ⊤ := by
  refine span_eq_top_of_forall_dot fun c hc => ?_
  have h1 : Mᵀ *ᵥ c = 0 := eq_zero_of_forall_dot hB fun w hw => by
    rw [dot_transpose_mulVec]
    exact hc _ ⟨w, hw, rfl⟩
  have h2 : M * N = 1 := mul_eq_one_comm.mp h
  calc c = (M * N)ᵀ *ᵥ c := by rw [h2, Matrix.transpose_one, Matrix.one_mulVec]
    _ = Nᵀ *ᵥ (Mᵀ *ᵥ c) := by rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, Matrix.mulVec_zero]

end LinAlg

/-! ## Section 5: basic theory of polars, configurations, and linear equivalence -/

section ConfigBasics

variable {ι : Type*} [Fintype ι]

/-- Membership in the `0/1` polar. -/
theorem mem_polar01 {B : Set (ι → ℚ)} {a : ι → ℚ} :
    a ∈ polar01 B ↔ ∀ b ∈ B, IsZeroOne (a ⬝ᵥ b) := Iff.rfl

/-- The `0/1` polar is inclusion-reversing. -/
theorem polar01_anti {B B' : Set (ι → ℚ)} (h : B ⊆ B') : polar01 B' ⊆ polar01 B :=
  fun _ ha b hb => ha b (h hb)

/-- Every set is contained in its double `0/1` polar. -/
theorem subset_polar01_polar01 (B : Set (ι → ℚ)) : B ⊆ polar01 (polar01 B) :=
  fun b hb a ha => by rw [dotProduct_comm]; exact ha b hb

/-- The zero vector lies in every `0/1` polar. -/
theorem zero_mem_polar01 (B : Set (ι → ℚ)) : (0 : ι → ℚ) ∈ polar01 B :=
  fun b _ => by rw [zero_dotProduct]; exact isZeroOne_zero

/-- The `0/1` polar of a spanning set is finite (it injects into `{0, 1}^ι` via a basis). -/
theorem polar01_finite {B : Set (ι → ℚ)} (hB : Submodule.span ℚ B = ⊤) :
    (polar01 B).Finite := by
  classical
  obtain ⟨b, hbB, -, hbspan⟩ := exists_basis_subset hB
  have hinj : Function.Injective fun (a : ι → ℚ) (i : ι) => a ⬝ᵥ b i := by
    intro a a' h
    refine eq_of_forall_dot_eq hbspan ?_
    rintro w ⟨i, rfl⟩
    exact congrFun h i
  have himg : (fun (a : ι → ℚ) (i : ι) => a ⬝ᵥ b i) '' polar01 B ⊆
      Set.pi Set.univ fun _ : ι => ({0, 1} : Set ℚ) := by
    rintro _ ⟨a, ha, rfl⟩ i -
    rcases ha (b i) (hbB i) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hfin : (Set.pi Set.univ fun _ : ι => ({0, 1} : Set ℚ)).Finite :=
    Set.Finite.pi fun _ => (Set.finite_singleton 1).insert 0
  exact Set.Finite.of_finite_image (hfin.subset himg) hinj.injOn

/-- The `0/1` polar of the image of `B` under an invertible `M` is the image of the polar of `B`
under `M⁻ᵀ`. -/
theorem polar01_image_mulVec [DecidableEq ι] {M N : Matrix ι ι ℚ} (h : N * M = 1)
    (B : Set (ι → ℚ)) :
    polar01 ((fun b => M *ᵥ b) '' B) = (fun a => Nᵀ *ᵥ a) '' polar01 B := by
  have h2 : M * N = 1 := mul_eq_one_comm.mp h
  ext a'
  constructor
  · intro ha'
    refine ⟨Mᵀ *ᵥ a', fun b hb => ?_, ?_⟩
    · rw [dot_transpose_mulVec]
      exact ha' _ ⟨b, hb, rfl⟩
    · change Nᵀ *ᵥ (Mᵀ *ᵥ a') = a'
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h2, Matrix.transpose_one,
        Matrix.one_mulVec]
  · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    change IsZeroOne ((Nᵀ *ᵥ a) ⬝ᵥ (M *ᵥ b))
    rw [dot_transpose_mulVec_mulVec h]
    exact ha b hb

namespace IsTwoLevelConfig

variable {A B : Set (ι → ℚ)}

/-- The roles of `A` and `B` in a 2-level configuration are symmetric. -/
theorem symm (h : IsTwoLevelConfig A B) : IsTwoLevelConfig B A :=
  ⟨h.span_right, h.span_left, h.right_eq, h.left_eq⟩

/-- All inner products of a 2-level configuration are `0` or `1`. -/
theorem dot_zeroOne (h : IsTwoLevelConfig A B) {a b : ι → ℚ} (ha : a ∈ A) (hb : b ∈ B) :
    IsZeroOne (a ⬝ᵥ b) := by
  have ha' : a ∈ polar01 B := h.left_eq ▸ ha
  exact ha' b hb

/-- The row set of a 2-level configuration is finite. -/
theorem finite_left (h : IsTwoLevelConfig A B) : A.Finite := by
  rw [h.left_eq]
  exact polar01_finite h.span_right

/-- The column set of a 2-level configuration is finite. -/
theorem finite_right (h : IsTwoLevelConfig A B) : B.Finite := h.symm.finite_left

/-- The zero vector belongs to the row set. -/
theorem zero_mem_left (h : IsTwoLevelConfig A B) : (0 : ι → ℚ) ∈ A := by
  rw [h.left_eq]
  exact zero_mem_polar01 B

/-- The zero vector belongs to the column set. -/
theorem zero_mem_right (h : IsTwoLevelConfig A B) : (0 : ι → ℚ) ∈ B := h.symm.zero_mem_left

/-- A 2-level configuration is determined by its row set. -/
theorem right_eq_of_left_eq {A' B' : Set (ι → ℚ)} (h : IsTwoLevelConfig A B)
    (h' : IsTwoLevelConfig A' B') (hA : A = A') : B = B' := by
  rw [h.right_eq, h'.right_eq, hA]

end IsTwoLevelConfig

variable [DecidableEq ι]

/-- Linear equivalence, phrased with an explicit inverse pair `N * M = 1`. -/
theorem linEquivConfig_iff {A B A' B' : Set (ι → ℚ)} :
    LinEquivConfig A B A' B' ↔ ∃ M N : Matrix ι ι ℚ, N * M = 1 ∧
      A' = (fun a => Nᵀ *ᵥ a) '' A ∧ B' = (fun b => M *ᵥ b) '' B := by
  constructor
  · rintro ⟨M, hM, hA, hB⟩
    exact ⟨M, M⁻¹, Matrix.nonsing_inv_mul M hM, hA, hB⟩
  · rintro ⟨M, N, hNM, hA, hB⟩
    refine ⟨M, Matrix.isUnit_det_of_left_inverse hNM, ?_, hB⟩
    rw [Matrix.inv_eq_left_inv hNM]
    exact hA

namespace LinEquivConfig

variable {A B A' B' A'' B'' : Set (ι → ℚ)}

/-- Linear equivalence is reflexive. -/
theorem refl (A B : Set (ι → ℚ)) : LinEquivConfig A B A B :=
  linEquivConfig_iff.mpr ⟨1, 1, one_mul 1, by simp, by simp⟩

/-- Linear equivalence is symmetric. -/
theorem symm (h : LinEquivConfig A B A' B') : LinEquivConfig A' B' A B := by
  obtain ⟨M, N, hNM, rfl, rfl⟩ := linEquivConfig_iff.mp h
  have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
  refine linEquivConfig_iff.mpr ⟨N, M, hMN, ?_, ?_⟩
  · rw [Set.image_image]
    simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hNM]
  · rw [Set.image_image]
    simp [Matrix.mulVec_mulVec, hNM]

/-- Linear equivalence is transitive. -/
theorem trans (h : LinEquivConfig A B A' B') (h' : LinEquivConfig A' B' A'' B'') :
    LinEquivConfig A B A'' B'' := by
  obtain ⟨M, N, hNM, rfl, rfl⟩ := linEquivConfig_iff.mp h
  obtain ⟨M', N', hNM', rfl, rfl⟩ := linEquivConfig_iff.mp h'
  refine linEquivConfig_iff.mpr ⟨M' * M, N * N', ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc N', hNM', Matrix.one_mul, hNM]
  · rw [Set.image_image]
    simp [Matrix.mulVec_mulVec, Matrix.transpose_mul]
  · rw [Set.image_image]
    simp [Matrix.mulVec_mulVec]

/-- Exchanging the roles of rows and columns preserves linear equivalence. -/
theorem swap (h : LinEquivConfig A B A' B') : LinEquivConfig B A B' A' := by
  obtain ⟨M, N, hNM, rfl, rfl⟩ := linEquivConfig_iff.mp h
  refine linEquivConfig_iff.mpr ⟨Nᵀ, Mᵀ, ?_, ?_, rfl⟩
  · rw [← Matrix.transpose_mul, hNM, Matrix.transpose_one]
  · rw [Matrix.transpose_transpose]

/-- Linear equivalence preserves all inner products: `⟨M⁻ᵀ a, M b⟩ = ⟨a, b⟩`. -/
theorem sameSlack (h : LinEquivConfig A B A' B') : SameSlack A B A' B' := by
  classical
  obtain ⟨M, N, hNM, rfl, rfl⟩ := linEquivConfig_iff.mp h
  have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
  have hinjN : Function.Injective fun a : ι → ℚ => Nᵀ *ᵥ a := by
    intro a a' haa
    have h1 := congrArg (fun x => Mᵀ *ᵥ x) haa
    simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hNM] using h1
  have hinjM : Function.Injective fun b : ι → ℚ => M *ᵥ b := by
    intro b b' hbb
    have h1 := congrArg (fun x => N *ᵥ x) hbb
    simpa [Matrix.mulVec_mulVec, hNM] using h1
  refine ⟨Equiv.Set.image _ A hinjN, Equiv.Set.image _ B hinjM, fun a b => ?_⟩
  exact dot_transpose_mulVec_mulVec hNM a b

/-- Linear equivalence transports 2-level configurations to 2-level configurations. -/
theorem isTwoLevelConfig (h : LinEquivConfig A B A' B') (hc : IsTwoLevelConfig A B) :
    IsTwoLevelConfig A' B' := by
  obtain ⟨M, N, hNM, rfl, rfl⟩ := linEquivConfig_iff.mp h
  have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
  have hT : Mᵀ * Nᵀ = 1 := by rw [← Matrix.transpose_mul, hNM, Matrix.transpose_one]
  refine ⟨span_image_mulVec_eq_top hT hc.span_left, span_image_mulVec_eq_top hNM hc.span_right,
    ?_, ?_⟩
  · rw [polar01_image_mulVec hNM, ← hc.left_eq]
  · have h1 := polar01_image_mulVec hT A
    rw [Matrix.transpose_transpose] at h1
    rw [h1, ← hc.right_eq]

end LinEquivConfig

end ConfigBasics

/-! ## Section 6: Lemma 6 (slack matrices determine configurations) and Lemmas 8–9 -/

section SlackEquivalence

/-- Total extension of a bijection between two sets (zero outside the domain). -/
noncomputable def extendEquiv {α β : Type*} [Zero β] {S : Set α} {S' : Set β} (e : S ≃ S')
    (x : α) : β := by
  classical exact if h : x ∈ S then (e ⟨x, h⟩ : β) else 0

/-- On its domain the total extension agrees with the bijection. -/
theorem extendEquiv_apply {α β : Type*} [Zero β] {S : Set α} {S' : Set β} (e : S ≃ S') {x : α}
    (hx : x ∈ S) : extendEquiv e x = (e ⟨x, hx⟩ : β) := by
  simp [extendEquiv, hx]

/-- The total extension maps the domain into the codomain. -/
theorem extendEquiv_mem {α β : Type*} [Zero β] {S : Set α} {S' : Set β} (e : S ≃ S') {x : α}
    (hx : x ∈ S) : extendEquiv e x ∈ S' := by
  rw [extendEquiv_apply e hx]
  exact (e ⟨x, hx⟩).2

/-- The total extension of the inverse bijection inverts the total extension on the domain. -/
theorem extendEquiv_symm_extendEquiv {α β : Type*} [Zero α] [Zero β] {S : Set α} {S' : Set β}
    (e : S ≃ S') {x : α} (hx : x ∈ S) : extendEquiv e.symm (extendEquiv e x) = x := by
  rw [extendEquiv_apply e.symm (extendEquiv_mem e hx)]
  have h1 : (⟨extendEquiv e x, extendEquiv_mem e hx⟩ : S') = e ⟨x, hx⟩ :=
    Subtype.ext (extendEquiv_apply e hx)
  rw [h1, Equiv.symm_apply_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Core of Lemma 6.** If `σ` maps `A` onto a spanning set `A'` and `τ` is defined on a spanning
set `B` with `⟨σ a, τ b⟩ = ⟨a, b⟩`, then `τ` is the restriction of a matrix `M` and `σ` is inverted
by `Mᵀ`. -/
theorem exists_matrix_of_slack_preserving {A B A' : Set (ι → ℚ)}
    (hB : Submodule.span ℚ B = ⊤) (hA' : Submodule.span ℚ A' = ⊤)
    (σ τ : (ι → ℚ) → (ι → ℚ)) (hσ : ∀ a' ∈ A', ∃ a ∈ A, σ a = a')
    (hdot : ∀ a ∈ A, ∀ b ∈ B, σ a ⬝ᵥ τ b = a ⬝ᵥ b) :
    ∃ M : Matrix ι ι ℚ, (∀ b ∈ B, M *ᵥ b = τ b) ∧ ∀ a ∈ A, Mᵀ *ᵥ σ a = a := by
  obtain ⟨b, hbB, hli, hbspan⟩ := exists_basis_subset hB
  let bas : Module.Basis ι ℚ (ι → ℚ) := Module.Basis.mk hli hbspan.ge
  have hbas : ∀ i, bas i = b i := fun i => by simp [bas]
  let T : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) := bas.constr ℚ fun i => τ (b i)
  have hMb : ∀ i, LinearMap.toMatrix' T *ᵥ b i = τ (b i) := by
    intro i
    have h1 : T (bas i) = τ (b i) := bas.constr_basis ℚ _ i
    rw [hbas i] at h1
    rw [LinearMap.toMatrix'_mulVec, h1]
  have hA : ∀ a ∈ A, (LinearMap.toMatrix' T)ᵀ *ᵥ σ a = a := by
    intro a ha
    refine eq_of_forall_dot_eq hbspan ?_
    rintro w ⟨i, rfl⟩
    rw [dot_transpose_mulVec, hMb, hdot a ha (b i) (hbB i)]
  refine ⟨LinearMap.toMatrix' T, fun w hw => ?_, hA⟩
  refine eq_of_forall_dot_eq hA' ?_
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := hσ a' ha'
  rw [dotProduct_comm, ← dot_transpose_mulVec, hA a ha, dotProduct_comm (τ w), hdot a ha w hw]

/-- **Lemma 6.** Two 2-level configurations with the same slack matrix up to permutations of
rows and columns are linearly equivalent. -/
theorem linEquivConfig_of_sameSlack {A B A' B' : Set (ι → ℚ)} (h : IsTwoLevelConfig A B)
    (h' : IsTwoLevelConfig A' B') (hs : SameSlack A B A' B') : LinEquivConfig A B A' B' := by
  obtain ⟨σ, τ, hdot⟩ := hs
  have hdot1 : ∀ a ∈ A, ∀ b ∈ B, extendEquiv σ a ⬝ᵥ extendEquiv τ b = a ⬝ᵥ b := by
    intro a ha b hb
    rw [extendEquiv_apply σ ha, extendEquiv_apply τ hb]
    exact hdot ⟨a, ha⟩ ⟨b, hb⟩
  have hdot2 : ∀ a' ∈ A', ∀ b' ∈ B',
      extendEquiv σ.symm a' ⬝ᵥ extendEquiv τ.symm b' = a' ⬝ᵥ b' := by
    intro a' ha' b' hb'
    rw [extendEquiv_apply σ.symm ha', extendEquiv_apply τ.symm hb']
    have h1 := hdot (σ.symm ⟨a', ha'⟩) (τ.symm ⟨b', hb'⟩)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    exact h1.symm
  obtain ⟨M, hMB, -⟩ := exists_matrix_of_slack_preserving (A := A) h.span_right h'.span_left
    (extendEquiv σ) (extendEquiv τ)
    (fun a' ha' => ⟨extendEquiv σ.symm a', extendEquiv_mem σ.symm ha', by
      simpa using extendEquiv_symm_extendEquiv σ.symm ha'⟩) hdot1
  obtain ⟨N, hNB, hNA⟩ := exists_matrix_of_slack_preserving (A := A') h'.span_right h.span_left
    (extendEquiv σ.symm) (extendEquiv τ.symm)
    (fun a ha => ⟨extendEquiv σ a, extendEquiv_mem σ ha, extendEquiv_symm_extendEquiv σ ha⟩) hdot2
  have hNM : N * M = 1 := matrix_eq_of_mulVec_eq h.span_right fun w hw => by
    rw [← Matrix.mulVec_mulVec, hMB w hw, hNB _ (extendEquiv_mem τ hw),
      extendEquiv_symm_extendEquiv τ hw, Matrix.one_mulVec]
  have hNa : ∀ a ∈ A, Nᵀ *ᵥ a = extendEquiv σ a := by
    intro a ha
    have h1 := hNA (extendEquiv σ a) (extendEquiv_mem σ ha)
    rwa [extendEquiv_symm_extendEquiv σ ha] at h1
  refine linEquivConfig_iff.mpr ⟨M, N, hNM, ?_, ?_⟩
  · ext a'
    constructor
    · intro ha'
      refine ⟨extendEquiv σ.symm a', extendEquiv_mem σ.symm ha', ?_⟩
      change Nᵀ *ᵥ extendEquiv σ.symm a' = a'
      exact hNA a' ha'
    · rintro ⟨a, ha, rfl⟩
      change Nᵀ *ᵥ a ∈ A'
      rw [hNa a ha]
      exact extendEquiv_mem σ ha
  · ext b'
    constructor
    · intro hb'
      refine ⟨extendEquiv τ.symm b', extendEquiv_mem τ.symm hb', ?_⟩
      change M *ᵥ extendEquiv τ.symm b' = b'
      rw [hMB _ (extendEquiv_mem τ.symm hb')]
      simpa using extendEquiv_symm_extendEquiv τ.symm hb'
    · rintro ⟨b, hb, rfl⟩
      change M *ᵥ b ∈ B'
      rw [hMB b hb]
      exact extendEquiv_mem τ hb

/-- **Lemma 8.** Every 2-level configuration is linearly equivalent to one whose row set consists
of `0/1` vectors (and whose column set contains the standard basis). -/
theorem IsTwoLevelConfig.exists_linEquiv_zeroOne_left {A B : Set (ι → ℚ)}
    (h : IsTwoLevelConfig A B) :
    ∃ A' B', LinEquivConfig A B A' B' ∧ IsTwoLevelConfig A' B' ∧ A' ⊆ zeroOneVectors ι ∧
      ∀ i, (Pi.single i 1 : ι → ℚ) ∈ B' := by
  obtain ⟨b, hbB, hli, hbspan⟩ := exists_basis_subset h.span_right
  let bas : Module.Basis ι ℚ (ι → ℚ) := Module.Basis.mk hli hbspan.ge
  have hbas : ∀ i, bas i = b i := fun i => by simp [bas]
  let T : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) := bas.constr ℚ fun i => (Pi.single i 1 : ι → ℚ)
  let M : Matrix ι ι ℚ := LinearMap.toMatrix' T
  let C : Matrix ι ι ℚ := Matrix.of fun k i => b i k
  have hMb : ∀ i, M *ᵥ b i = Pi.single i 1 := by
    intro i
    have h1 : T (bas i) = Pi.single i 1 := bas.constr_basis ℚ _ i
    rw [hbas i] at h1
    rw [LinearMap.toMatrix'_mulVec, h1]
  have hCe : ∀ i, C *ᵥ (Pi.single i 1 : ι → ℚ) = b i := by
    intro i
    funext k
    simp [C, Matrix.mulVec]
  have hCM : C * M = 1 := matrix_eq_of_mulVec_eq hbspan (by
    rintro w ⟨i, rfl⟩
    rw [← Matrix.mulVec_mulVec, hMb, hCe, Matrix.one_mulVec])
  have hle : LinEquivConfig A B ((fun a => Cᵀ *ᵥ a) '' A) ((fun b => M *ᵥ b) '' B) :=
    linEquivConfig_iff.mpr ⟨M, C, hCM, rfl, rfl⟩
  have hc' := hle.isTwoLevelConfig h
  have hmem : ∀ i, (Pi.single i 1 : ι → ℚ) ∈ (fun b => M *ᵥ b) '' B :=
    fun i => ⟨b i, hbB i, hMb i⟩
  refine ⟨_, _, hle, hc', fun a' ha' i => ?_, hmem⟩
  have h1 := hc'.dot_zeroOne ha' (hmem i)
  simpa using h1

/-- **Lemma 9.** Every 2-level configuration is linearly equivalent to one whose column set
consists of `0/1` vectors (and whose row set contains the standard basis). -/
theorem IsTwoLevelConfig.exists_linEquiv_zeroOne_right {A B : Set (ι → ℚ)}
    (h : IsTwoLevelConfig A B) :
    ∃ A' B', LinEquivConfig A B A' B' ∧ IsTwoLevelConfig A' B' ∧ B' ⊆ zeroOneVectors ι ∧
      ∀ i, (Pi.single i 1 : ι → ℚ) ∈ A' := by
  obtain ⟨B₁, A₁, hle, hc, hz, hs⟩ := h.symm.exists_linEquiv_zeroOne_left
  exact ⟨A₁, B₁, hle.swap, hc.symm, hz, hs⟩

end SlackEquivalence

/-! ## Section 7: 2-level polytopes — maximal pairs and homogenization (Lemma 5) -/

section PolytopeBasics

variable {ι : Type*} [Fintype ι]

/-- Inner product of a vector of `ℚ^{ι ⊕ Unit}` with a homogenized inequality. -/
theorem dot_homogRow (c : ι ⊕ Unit → ℚ) (h : (ι → ℚ) × ℚ) :
    c ⬝ᵥ homogRow h = (c ∘ Sum.inl) ⬝ᵥ h.1 + c (Sum.inr ()) * h.2 := by
  simp [dotProduct, homogRow, Fintype.sum_sum_type]

/-- Inner product of a vector of `ℚ^{ι ⊕ Unit}` with a homogenized point: it is the slack of the
point in the inequality encoded by the vector. -/
theorem dot_homogPt (c : ι ⊕ Unit → ℚ) (v : ι → ℚ) :
    c ⬝ᵥ homogPt v = slackAt (c ∘ Sum.inl, c (Sum.inr ())) v := by
  simp [dotProduct, homogPt, slackAt, Fintype.sum_sum_type, sub_eq_add_neg]

omit [Fintype ι] in
/-- Every vector of `ℚ^{ι ⊕ Unit}` is the homogenization of an inequality. -/
theorem homogRow_eta (u : ι ⊕ Unit → ℚ) : homogRow (u ∘ Sum.inl, u (Sum.inr ())) = u := by
  funext z
  rcases z with i | ⟨⟩ <;> rfl

/-- The homogenized pairing `⟨(a, β), (v, -1)⟩` is the slack `a ⬝ᵥ v - β`. -/
theorem homogRow_dot_homogPt (h : (ι → ℚ) × ℚ) (v : ι → ℚ) :
    homogRow h ⬝ᵥ homogPt v = slackAt h v := by
  rw [dot_homogPt]
  rfl

omit [Fintype ι] in
/-- Homogenization of inequalities is injective. -/
theorem homogRow_injective : Function.Injective (homogRow : (ι → ℚ) × ℚ → ι ⊕ Unit → ℚ) := by
  intro h h' heq
  refine Prod.ext (funext fun i => ?_) ?_
  · exact congrFun heq (Sum.inl i)
  · exact congrFun heq (Sum.inr ())

omit [Fintype ι] in
/-- Homogenization of points is injective. -/
theorem homogPt_injective : Function.Injective (homogPt : (ι → ℚ) → ι ⊕ Unit → ℚ) := by
  intro v v' heq
  funext i
  exact congrFun heq (Sum.inl i)

omit [Fintype ι] in
/-- A homogenized point is nonzero (its last coordinate is `-1`). -/
theorem homogPt_ne_zero (v : ι → ℚ) : homogPt v ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inr ())
  simp [homogPt] at h1

/-- An upper bound for a linear functional on a set extends to its convex hull. -/
theorem dot_le_of_mem_convexHull {V : Set (ι → ℚ)} {c : ι → ℚ} {R : ℚ}
    (h : ∀ v ∈ V, c ⬝ᵥ v ≤ R) {x : ι → ℚ} (hx : x ∈ convexHull ℚ V) : c ⬝ᵥ x ≤ R := by
  have hconv : Convex ℚ {x : ι → ℚ | c ⬝ᵥ x ≤ R} :=
    convex_halfSpace_le ⟨dotProduct_add c, fun r x => dotProduct_smul r c x⟩ R
  exact convexHull_min (fun v hv => h v hv) hconv hx

/-- A lower bound for a linear functional on a set extends to its convex hull. -/
theorem le_dot_of_mem_convexHull {V : Set (ι → ℚ)} {c : ι → ℚ} {R : ℚ}
    (h : ∀ v ∈ V, R ≤ c ⬝ᵥ v) {x : ι → ℚ} (hx : x ∈ convexHull ℚ V) : R ≤ c ⬝ᵥ x := by
  have hconv : Convex ℚ {x : ι → ℚ | R ≤ c ⬝ᵥ x} :=
    convex_halfSpace_ge ⟨dotProduct_add c, fun r x => dotProduct_smul r c x⟩ R
  exact convexHull_min (fun v hv => h v hv) hconv hx

/-- **Polytopes have trivial recession cone.** If a ray `x + s • y` (`s ≥ 0`) stays inside the
convex hull of a finite set, then `y = 0`. -/
theorem eq_zero_of_recession {V : Set (ι → ℚ)} (hV : V.Finite) {x y : ι → ℚ}
    (h : ∀ s : ℚ, 0 ≤ s → x + s • y ∈ convexHull ℚ V) : y = 0 := by
  obtain ⟨R, hR⟩ : ∃ R : ℚ, ∀ v ∈ V, y ⬝ᵥ v ≤ R := by
    obtain ⟨R, hR⟩ := (hV.image fun v => y ⬝ᵥ v).bddAbove
    exact ⟨R, fun v hv => hR ⟨v, hv, rfl⟩⟩
  by_contra hy
  have hnn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have hne : y ⬝ᵥ y ≠ 0 := fun h0 => hy (dotProduct_self_eq_zero.mp h0)
  have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne hnn (Ne.symm hne)
  have hs : 0 ≤ |R - y ⬝ᵥ x| / (y ⬝ᵥ y) + 1 := by positivity
  have h1 := dot_le_of_mem_convexHull hR (h _ hs)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
  have h2 : (|R - y ⬝ᵥ x| / (y ⬝ᵥ y) + 1) * (y ⬝ᵥ y) = |R - y ⬝ᵥ x| + y ⬝ᵥ y := by
    field_simp
  have h3 := le_abs_self (R - y ⬝ᵥ x)
  linarith

omit [Fintype ι] in
/-- A full-dimensional set is nonempty. -/
theorem FullDim.nonempty {P : Set (ι → ℚ)} (hP : FullDim P) : P.Nonempty := by
  have h1 : (affineSpan ℚ P : Set (ι → ℚ)).Nonempty := by
    rw [hP]
    exact ⟨0, AffineSubspace.mem_top ℚ _ 0⟩
  exact (affineSpan_nonempty ℚ).mp h1

/-- No nonzero affine functional is constant on a full-dimensional set. -/
theorem FullDim.eq_zero_of_dot_const {P : Set (ι → ℚ)} (hP : FullDim P) {c : ι → ℚ} {γ : ℚ}
    (h : ∀ x ∈ P, c ⬝ᵥ x = γ) : c = 0 ∧ γ = 0 := by
  have hall : ∀ x : ι → ℚ, c ⬝ᵥ x = γ := by
    intro x
    have hx : x ∈ affineSpan ℚ P := by
      rw [hP]
      exact AffineSubspace.mem_top ℚ _ x
    refine affineSpan_induction hx (fun x hx => h x hx) fun r u v w hu hv hw => ?_
    rw [vsub_eq_sub, vadd_eq_add, dotProduct_add, dotProduct_smul, dotProduct_sub, hu, hv, hw]
    simp
  have hγ : γ = 0 := by rw [← hall 0, dotProduct_zero]
  refine ⟨dotProduct_self_eq_zero.mp ?_, hγ⟩
  rw [hall c, hγ]

omit [Fintype ι] in
/-- A set whose convex hull is full-dimensional is itself full-dimensional. -/
theorem fullDim_of_convexHull {V : Set (ι → ℚ)} (h : FullDim (convexHull ℚ V)) : FullDim V := by
  unfold FullDim at h ⊢
  rwa [affineSpan_convexHull] at h

/-- The polyhedron operator is inclusion-reversing. -/
theorem polyhedronOf_anti {H H' : Set ((ι → ℚ) × ℚ)} (h : H ⊆ H') :
    polyhedronOf H' ⊆ polyhedronOf H := fun _ hx hh hhH => hx hh (h hhH)

/-- The convex hull of `V` satisfies every inequality with `0/1` slacks on `V`. -/
theorem convexHull_subset_polyhedronOf_polarIneq (V : Set (ι → ℚ)) :
    convexHull ℚ V ⊆ polyhedronOf (polarIneq V) := by
  intro x hx hh hhH
  refine le_dot_of_mem_convexHull (fun v hv => ?_) hx
  have h1 := (hhH v hv).nonneg
  unfold slackAt at h1
  linarith

/-- Points with `0/1` slacks satisfy all inequalities. -/
theorem polarPts_subset_polyhedronOf (H : Set ((ι → ℚ) × ℚ)) : polarPts H ⊆ polyhedronOf H := by
  intro v hv hh hhH
  have h1 := (hv hh hhH).nonneg
  unfold slackAt at h1
  linarith

/-- The inequalities `⟨0, x⟩ ≥ -1` and `⟨0, x⟩ ≥ 0` always have `0/1` slacks; the first one is
recorded here (it is the row `(0, -1)` of Lemma 5). -/
theorem neg_one_mem_polarIneq (V : Set (ι → ℚ)) : ((0 : ι → ℚ), (-1 : ℚ)) ∈ polarIneq V := by
  intro v _
  right
  simp [slackAt]

/-- The homogenized points of a full-dimensional point set span `ℚ^{ι ⊕ Unit}`. -/
theorem span_homogPts_eq_top {V : Set (ι → ℚ)} (hV : FullDim V) :
    Submodule.span ℚ (homogPts V) = ⊤ := by
  refine span_eq_top_of_forall_dot fun c hc => ?_
  have h1 : ∀ v ∈ V, (c ∘ Sum.inl) ⬝ᵥ v = c (Sum.inr ()) := by
    intro v hv
    have h2 := hc (homogPt v) (Or.inr ⟨v, hv, rfl⟩)
    rw [dot_homogPt] at h2
    unfold slackAt at h2
    linarith
  obtain ⟨h3, h4⟩ := hV.eq_zero_of_dot_const h1
  funext z
  rcases z with i | ⟨⟩
  · exact congrFun h3 i
  · exact h4

/-- The homogenized rows span `ℚ^{ι ⊕ Unit}` as soon as the system contains `(0, -1)` and cuts
out a nonempty set inside the convex hull of a finite point set. -/
theorem span_homogRows_eq_top {H : Set ((ι → ℚ) × ℚ)} {V : Set (ι → ℚ)}
    (hm1 : ((0 : ι → ℚ), (-1 : ℚ)) ∈ H) (hV : V.Finite)
    (hsub : polyhedronOf H ⊆ convexHull ℚ V) (hne : (polyhedronOf H).Nonempty) :
    Submodule.span ℚ (homogRows H) = ⊤ := by
  refine span_eq_top_of_forall_dot fun c hc => ?_
  have ht : c (Sum.inr ()) = 0 := by
    have h1 := hc (homogRow (0, -1)) ⟨_, hm1, rfl⟩
    rw [dot_homogRow] at h1
    simpa using h1
  have hy : c ∘ Sum.inl = 0 := by
    obtain ⟨x, hx⟩ := hne
    refine eq_zero_of_recession hV (x := x) fun s _ => hsub fun hh hhH => ?_
    have h1 := hc (homogRow hh) ⟨hh, hhH, rfl⟩
    rw [dot_homogRow, ht, zero_mul, add_zero] at h1
    rw [dotProduct_add, dotProduct_smul, dotProduct_comm hh.1 (c ∘ Sum.inl), h1, smul_zero,
      add_zero]
    exact hx hh hhH
  funext z
  rcases z with i | ⟨⟩
  · exact congrFun hy i
  · exact ht

/-- The maximal inequality system of a full-dimensional point set is finite. -/
theorem polarIneq_finite {V : Set (ι → ℚ)} (hV : FullDim V) : (polarIneq V).Finite := by
  have hsub : homogRow '' polarIneq V ⊆ polar01 (homogPts V) := by
    rintro _ ⟨hh, hhH, rfl⟩ w hw
    rcases hw with rfl | ⟨v, hv, rfl⟩
    · rw [dotProduct_zero]
      exact isZeroOne_zero
    · rw [homogRow_dot_homogPt]
      exact hhH v hv
  exact Set.Finite.of_finite_image ((polar01_finite (span_homogPts_eq_top hV)).subset hsub)
    homogRow_injective.injOn

/-- The maximal point set of an inequality system whose homogenization spans is finite. -/
theorem polarPts_finite {H : Set ((ι → ℚ) × ℚ)} (hH : Submodule.span ℚ (homogRows H) = ⊤) :
    (polarPts H).Finite := by
  have hsub : homogPt '' polarPts H ⊆ polar01 (homogRows H) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨hh, hhH, rfl⟩
    rw [dotProduct_comm, homogRow_dot_homogPt]
    exact hv hh hhH
  exact Set.Finite.of_finite_image ((polar01_finite hH).subset hsub) homogPt_injective.injOn

/-- **Existence of maximal pairs.** Every full-dimensional 2-level polytope admits a maximal pair
of 2-level descriptions. -/
theorem IsTwoLevelPolytope.exists_maxPair {P : Set (ι → ℚ)} (hP : IsTwoLevelPolytope P) :
    ∃ H V, IsMaxTwoLevelPair H V P := by
  obtain ⟨hfd, H, V, hpair⟩ := hP
  have hPV : P = convexHull ℚ V := hpair.eq_hull
  have hfdV : FullDim V := fullDim_of_convexHull (by rw [← hPV]; exact hfd)
  have hHsub : H ⊆ polarIneq V := fun h hh v hv => hpair.slack01 h hh v hv
  have hVsub : V ⊆ polarPts (polarIneq V) := fun v hv h hh => hh v hv
  have hpoly : polyhedronOf (polarIneq V) = P := by
    apply Set.Subset.antisymm
    · rw [hpair.eq_poly]
      exact polyhedronOf_anti hHsub
    · rw [hPV]
      exact convexHull_subset_polyhedronOf_polarIneq V
  have hspanA : Submodule.span ℚ (homogRows (polarIneq V)) = ⊤ :=
    span_homogRows_eq_top (neg_one_mem_polarIneq V) hpair.V_finite (by rw [hpoly, hPV])
      (by rw [hpoly]; exact hfd.nonempty)
  refine ⟨polarIneq V, polarPts (polarIneq V),
    ⟨⟨polarIneq_finite hfdV, polarPts_finite hspanA, hpoly.symm, ?_, fun h hh v hv => hv h hh⟩,
      ?_, rfl⟩⟩
  · apply Set.Subset.antisymm
    · rw [hPV]
      exact convexHull_mono hVsub
    · refine convexHull_min ?_ (by rw [hPV]; exact convex_convexHull ℚ V)
      rw [← hpoly]
      exact polarPts_subset_polyhedronOf _
  · apply Set.Subset.antisymm
    · exact fun h hh v hv => hv h hh
    · exact fun h hh v hv => hh v (hVsub hv)

namespace IsMaxTwoLevelPair

variable {H : Set ((ι → ℚ) × ℚ)} {V P : Set (ι → ℚ)}

/-- The row `(0, -1)` (the inequality `⟨0, x⟩ ≥ -1`) belongs to every maximal system. -/
theorem neg_one_mem (h : IsMaxTwoLevelPair H V P) : ((0 : ι → ℚ), (-1 : ℚ)) ∈ H := by
  rw [h.H_eq]
  exact neg_one_mem_polarIneq V

/-- The homogenized rows of a maximal pair span `ℚ^{ι ⊕ Unit}`. -/
theorem span_homogRows (h : IsMaxTwoLevelPair H V P) (hfd : FullDim P) :
    Submodule.span ℚ (homogRows H) = ⊤ :=
  span_homogRows_eq_top h.neg_one_mem h.pair.V_finite
    (by rw [← h.pair.eq_poly, h.pair.eq_hull])
    (by rw [← h.pair.eq_poly]; exact hfd.nonempty)

/-- The homogenized points of a maximal pair span `ℚ^{ι ⊕ Unit}`. -/
theorem span_homogPts (h : IsMaxTwoLevelPair H V P) (hfd : FullDim P) :
    Submodule.span ℚ (homogPts V) = ⊤ :=
  span_homogPts_eq_top (fullDim_of_convexHull (by rw [← h.pair.eq_hull]; exact hfd))

/-- **Lemma 5.** For a maximal pair of 2-level descriptions of a full-dimensional polytope in
`ℚ^ι`, the rows `A' = {(a, β)}` and points `B' = {(v, -1)} ∪ {0}` form a 2-level configuration in
`ℚ^{ι ⊕ Unit}` (dimension `d + 1`). -/
theorem homog_isTwoLevelConfig (h : IsMaxTwoLevelPair H V P) (hfd : FullDim P) :
    IsTwoLevelConfig (homogRows H) (homogPts V) := by
  refine ⟨h.span_homogRows hfd, h.span_homogPts hfd, ?_, ?_⟩
  · ext u
    constructor
    · rintro ⟨hh, hhH, rfl⟩ w hw
      rcases hw with rfl | ⟨v, hv, rfl⟩
      · rw [dotProduct_zero]
        exact isZeroOne_zero
      · rw [homogRow_dot_homogPt]
        exact h.pair.slack01 hh hhH v hv
    · intro hu
      refine ⟨(u ∘ Sum.inl, u (Sum.inr ())), ?_, homogRow_eta u⟩
      rw [h.H_eq]
      intro v hv
      have h1 := hu (homogPt v) (Or.inr ⟨v, hv, rfl⟩)
      rwa [dot_homogPt] at h1
  · ext u
    constructor
    · intro hu
      rcases hu with rfl | ⟨v, hv, rfl⟩
      · exact zero_mem_polar01 _
      · rintro _ ⟨hh, hhH, rfl⟩
        rw [dotProduct_comm, homogRow_dot_homogPt]
        exact h.pair.slack01 hh hhH v hv
    · intro hu
      have ht : IsZeroOne (-(u (Sum.inr ()))) := by
        have h1 := hu (homogRow (0, -1)) ⟨_, h.neg_one_mem, rfl⟩
        rw [dot_homogRow] at h1
        simpa using h1
      have hrow : ∀ hh ∈ H, IsZeroOne ((u ∘ Sum.inl) ⬝ᵥ hh.1 + u (Sum.inr ()) * hh.2) := by
        intro hh hhH
        have h1 := hu (homogRow hh) ⟨hh, hhH, rfl⟩
        rwa [dot_homogRow] at h1
      rcases ht with ht | ht
      · have ht0 : u (Sum.inr ()) = 0 := neg_eq_zero.mp ht
        have hy : u ∘ Sum.inl = 0 := by
          obtain ⟨x, hx⟩ := hfd.nonempty
          refine eq_zero_of_recession h.pair.V_finite (x := x) fun s hs => ?_
          rw [← h.pair.eq_hull, h.pair.eq_poly]
          intro hh hhH
          have h1 := (hrow hh hhH).nonneg
          rw [ht0, zero_mul, add_zero] at h1
          have hx' : hh.2 ≤ hh.1 ⬝ᵥ x := by
            rw [h.pair.eq_poly] at hx
            exact hx hh hhH
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
            dotProduct_comm hh.1 (u ∘ Sum.inl)]
          have h2 := mul_nonneg hs h1
          linarith
        left
        funext z
        rcases z with i | ⟨⟩
        · exact congrFun hy i
        · exact ht0
      · have ht1 : u (Sum.inr ()) = -1 := by linarith
        right
        refine ⟨u ∘ Sum.inl, ?_, ?_⟩
        · rw [h.V_eq]
          intro hh hhH
          have h1 := hrow hh hhH
          rw [ht1] at h1
          unfold slackAt
          rw [dotProduct_comm]
          have h2 : (u ∘ Sum.inl) ⬝ᵥ hh.1 + -1 * hh.2 = (u ∘ Sum.inl) ⬝ᵥ hh.1 - hh.2 := by ring
          rwa [h2] at h1
        · funext z
          rcases z with i | ⟨⟩
          · rfl
          · exact ht1.symm

end IsMaxTwoLevelPair

end PolytopeBasics

/-! ## Section 8: 2-level cones (Lemma 4) -/

section ConeBasics

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The conic hull is contained in the linear span. -/
theorem conicHull_subset_span (V : Set (ι → ℚ)) :
    conicHull V ⊆ (Submodule.span ℚ V : Set (ι → ℚ)) := by
  rintro x ⟨s, c, hs, -, rfl⟩
  exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span (hs hv))

omit [Fintype ι] in
/-- The conic hull is monotone. -/
theorem conicHull_mono {V V' : Set (ι → ℚ)} (h : V ⊆ V') : conicHull V ⊆ conicHull V' := by
  rintro x ⟨s, c, hs, hc, rfl⟩
  exact ⟨s, c, hs.trans h, hc, rfl⟩

/-- A functional that is nonnegative on the generators is nonnegative on the conic hull. -/
theorem dot_nonneg_of_mem_conicHull {V : Set (ι → ℚ)} {a x : ι → ℚ}
    (h : ∀ v ∈ V, 0 ≤ a ⬝ᵥ v) (hx : x ∈ conicHull V) : 0 ≤ a ⬝ᵥ x := by
  obtain ⟨s, c, hs, hc, rfl⟩ := hx
  rw [dotProduct_sum]
  refine Finset.sum_nonneg fun v hv => ?_
  rw [dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (hc v hv) (h v (hs hv))

/-- An invertible matrix maps conic hulls into conic hulls of the image generators. -/
theorem image_conicHull_subset [DecidableEq ι] {M N : Matrix ι ι ℚ} (h : N * M = 1)
    (V : Set (ι → ℚ)) :
    (fun x => M *ᵥ x) '' conicHull V ⊆ conicHull ((fun x => M *ᵥ x) '' V) := by
  rintro _ ⟨x, ⟨s, c, hs, hc, rfl⟩, rfl⟩
  have hNM : ∀ v : ι → ℚ, N *ᵥ (M *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  refine ⟨s.image fun v => M *ᵥ v, fun w => c (N *ᵥ w), ?_, ?_, ?_⟩
  · intro w hw
    rw [Finset.coe_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, hs hv, rfl⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    change 0 ≤ c (N *ᵥ (M *ᵥ v))
    rw [hNM]
    exact hc v hv
  · rw [Finset.sum_image fun v _ v' _ hvv => by
      have h1 := congrArg (fun x => N *ᵥ x) hvv
      simpa [hNM] using h1]
    change M *ᵥ (∑ v ∈ s, c v • v) = ∑ v ∈ s, c (N *ᵥ (M *ᵥ v)) • (M *ᵥ v)
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hNM, Matrix.mulVec_smul]

/-- An invertible matrix maps the conic hull of `V` onto the conic hull of the image of `V`. -/
theorem image_conicHull [DecidableEq ι] {M N : Matrix ι ι ℚ} (h : N * M = 1)
    (V : Set (ι → ℚ)) :
    (fun x => M *ᵥ x) '' conicHull V = conicHull ((fun x => M *ᵥ x) '' V) := by
  have hMN : M * N = 1 := mul_eq_one_comm.mp h
  refine Set.Subset.antisymm (image_conicHull_subset h V) fun w hw => ?_
  have h1 : N *ᵥ w ∈ conicHull ((fun x => N *ᵥ x) '' ((fun x => M *ᵥ x) '' V)) :=
    image_conicHull_subset hMN _ ⟨w, hw, rfl⟩
  have h2 : (fun x => N *ᵥ x) '' ((fun x => M *ᵥ x) '' V) = V := by
    rw [Set.image_image]
    simp [Matrix.mulVec_mulVec, h]
  rw [h2] at h1
  refine ⟨N *ᵥ w, h1, ?_⟩
  change M *ᵥ (N *ᵥ w) = w
  rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]

omit [Fintype ι] in
/-- The generators of a pointed full-dimensional cone `K = cone V` span the space. -/
theorem span_eq_top_of_conicHull {V K : Set (ι → ℚ)} (hK : IsPointedFullDim K)
    (hV : K = conicHull V) : Submodule.span ℚ V = ⊤ := by
  rw [eq_top_iff, ← hK.1, hV]
  exact Submodule.span_le.mpr (conicHull_subset_span V)

/-- The rows of a pointed cone `K = {x | A x ≥ 0}` span the space. -/
theorem span_eq_top_of_coneOf {A K : Set (ι → ℚ)} (hK : IsPointedFullDim K)
    (hA : K = coneOf A) : Submodule.span ℚ A = ⊤ := by
  refine span_eq_top_of_forall_dot fun c hc => ?_
  refine hK.2 c ?_ ?_
  · rw [hA]
    intro a ha
    rw [dotProduct_comm, hc a ha]
  · rw [hA]
    intro a ha
    rw [dotProduct_neg, dotProduct_comm, hc a ha, neg_zero]

/-- **Lemma 4.** A maximal pair of 2-level descriptions of a pointed full-dimensional cone is a
2-level configuration. -/
theorem IsMaxTwoLevelConePair.isTwoLevelConfig {A V K : Set (ι → ℚ)}
    (h : IsMaxTwoLevelConePair A V K) (hK : IsPointedFullDim K) : IsTwoLevelConfig A V :=
  ⟨span_eq_top_of_coneOf hK h.pair.eq_cone, span_eq_top_of_conicHull hK h.pair.eq_hull,
    h.A_eq, h.V_eq⟩

/-- **Existence of maximal pairs for cones.** Every 2-level cone admits a maximal pair of 2-level
descriptions. -/
theorem IsTwoLevelCone.exists_maxPair {K : Set (ι → ℚ)} (hK : IsTwoLevelCone K) :
    ∃ A V, IsMaxTwoLevelConePair A V K := by
  obtain ⟨hpf, A, V, hpair⟩ := hK
  have hspanV : Submodule.span ℚ V = ⊤ := span_eq_top_of_conicHull hpf hpair.eq_hull
  have hAsub : A ⊆ polar01 V := fun a ha v hv => hpair.slack01 a ha v hv
  have hspanA : Submodule.span ℚ (polar01 V) = ⊤ :=
    top_unique ((span_eq_top_of_coneOf hpf hpair.eq_cone).ge.trans (Submodule.span_mono hAsub))
  have hVsub : V ⊆ polar01 (polar01 V) := subset_polar01_polar01 V
  have hcone : coneOf (polar01 V) = K := by
    apply Set.Subset.antisymm
    · rw [hpair.eq_cone]
      exact fun x hx a ha => hx a (hAsub ha)
    · rw [hpair.eq_hull]
      intro x hx a ha
      exact dot_nonneg_of_mem_conicHull (fun v hv => (ha v hv).nonneg) hx
  refine ⟨polar01 V, polar01 (polar01 V), ⟨⟨polar01_finite hspanV, polar01_finite hspanA,
    hcone.symm, ?_, fun a ha v hv => ?_⟩, ?_, rfl⟩⟩
  · apply Set.Subset.antisymm
    · rw [hpair.eq_hull]
      exact conicHull_mono hVsub
    · rw [← hcone]
      intro x hx a ha
      refine dot_nonneg_of_mem_conicHull (fun v hv => ?_) hx
      rw [dotProduct_comm]
      exact (hv a ha).nonneg
  · rw [dotProduct_comm]
    exact hv a ha
  · exact Set.Subset.antisymm (subset_polar01_polar01 _) (polar01_anti hVsub)

/-- **Corollary 7 (cones).** If the maximal configurations of two cones `K = cone V` and
`K' = cone V'` are linearly equivalent (in particular, by Lemma 6, if they have the same maximal
slack matrix up to permutations), then the cones are linearly equivalent. -/
theorem linEquivSet_of_linEquivConfig [DecidableEq ι] {A V K A' V' K' : Set (ι → ℚ)}
    (hK : K = conicHull V) (hK' : K' = conicHull V') (he : LinEquivConfig A V A' V') :
    LinEquivSet K K' := by
  obtain ⟨M, N, hNM, -, rfl⟩ := linEquivConfig_iff.mp he
  have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
  refine ⟨LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' N) ?_ ?_, ?_⟩
  · rw [← Matrix.toLin'_mul, hMN, Matrix.toLin'_one]
  · rw [← Matrix.toLin'_mul, hNM, Matrix.toLin'_one]
  · rw [hK, hK', ← image_conicHull hNM]
    rfl

end ConeBasics

/-! ## Section 9: the flag (simplicial) core and Lemmas 10–11 -/

section FlagCore

variable {ι : Type*} [Fintype ι]

/-- The face of the point set `B` cut out by the rows `T`: all points on which every row of `T`
has slack zero. -/
def faceOf (B T : Set (ι → ℚ)) : Set (ι → ℚ) := {b ∈ B | ∀ a ∈ T, a ⬝ᵥ b = 0}

/-- A face is a subset of the point set. -/
theorem faceOf_subset (B T : Set (ι → ℚ)) : faceOf B T ⊆ B := fun _ h => h.1

/-- Adding a row cuts the face down to the points on which the new row vanishes. -/
theorem mem_faceOf_insert {B T : Set (ι → ℚ)} {a b : ι → ℚ} :
    b ∈ faceOf B (insert a T) ↔ b ∈ faceOf B T ∧ a ⬝ᵥ b = 0 := by
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨⟨hb, fun a' ha' => h a' (Set.mem_insert_of_mem _ ha')⟩, h a (Set.mem_insert _ _)⟩
  · rintro ⟨⟨hb, h⟩, h0⟩
    refine ⟨hb, fun a' ha' => ?_⟩
    rcases ha' with rfl | ha'
    · exact h0
    · exact h a' ha'

/-- **Faces are exposed by their supporting rows.** In a cone `{x | A x ≥ 0} = cone B` with
`0/1` slacks, a vector annihilated by every row that vanishes on the face `faceOf B T` lies in
the linear span of that face. (Perturb the sum of the face's points by a small multiple of the
vector and decompose the result over the generators.) -/
theorem mem_span_faceOf {A B : Set (ι → ℚ)} (hA : A.Finite) (hB : B.Finite)
    (h01 : ∀ a ∈ A, ∀ b ∈ B, IsZeroOne (a ⬝ᵥ b)) (hcone : coneOf A ⊆ conicHull B)
    {T : Set (ι → ℚ)} (hT : T ⊆ A) {y : ι → ℚ}
    (hy : ∀ a ∈ A, (∀ g ∈ faceOf B T, a ⬝ᵥ g = 0) → a ⬝ᵥ y = 0) :
    y ∈ Submodule.span ℚ (faceOf B T) := by
  classical
  have hGfin : (faceOf B T).Finite := hB.subset (faceOf_subset B T)
  have hmemG : ∀ g, g ∈ hGfin.toFinset ↔ g ∈ faceOf B T := fun g => Set.Finite.mem_toFinset _
  have hmemA : ∀ a, a ∈ hA.toFinset ↔ a ∈ A := fun a => Set.Finite.mem_toFinset _
  have hx₀span : ∑ g ∈ hGfin.toFinset, g ∈ Submodule.span ℚ (faceOf B T) :=
    Submodule.sum_mem _ fun g hg => Submodule.subset_span ((hmemG g).mp hg)
  have hsum_nonneg : 0 ≤ ∑ a ∈ hA.toFinset, |a ⬝ᵥ y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hden : 0 < 1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y| := by linarith
  have hεpos : 0 < (1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y|)⁻¹ := inv_pos.mpr hden
  have hεle : ∀ a ∈ A, (1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y|)⁻¹ * |a ⬝ᵥ y| ≤ 1 := by
    intro a ha
    have h1 : |a ⬝ᵥ y| ≤ ∑ a ∈ hA.toFinset, |a ⬝ᵥ y| :=
      Finset.single_le_sum (f := fun a => |a ⬝ᵥ y|) (fun _ _ => abs_nonneg _) ((hmemA a).mpr ha)
    rw [inv_mul_le_iff₀ hden]
    linarith
  have hxcone : ∑ g ∈ hGfin.toFinset, g + (1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y|)⁻¹ • y ∈ coneOf A := by
    intro a ha
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum]
    by_cases hperp : ∀ g ∈ faceOf B T, a ⬝ᵥ g = 0
    · rw [hy a ha hperp, mul_zero, add_zero]
      exact Finset.sum_nonneg fun g hg => le_of_eq (hperp g ((hmemG g).mp hg)).symm
    · push Not at hperp
      obtain ⟨g, hg, hg0⟩ := hperp
      have hg1 : a ⬝ᵥ g = 1 := (h01 a ha g (faceOf_subset B T hg)).eq_one_of_ne_zero hg0
      have hsum : 1 ≤ ∑ g ∈ hGfin.toFinset, a ⬝ᵥ g := by
        rw [← hg1]
        exact Finset.single_le_sum (f := fun g => a ⬝ᵥ g)
          (fun g' hg' => (h01 a ha g' (faceOf_subset B T ((hmemG g').mp hg'))).nonneg)
          ((hmemG g).mpr hg)
      have h2 := hεle a ha
      have h3 : -((1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y|)⁻¹ * |a ⬝ᵥ y|) ≤
          (1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y|)⁻¹ * (a ⬝ᵥ y) := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le _) hεpos.le
      linarith
  obtain ⟨s, c, hs, hc, hxeq⟩ := hcone hxcone
  have hmem : ∀ v ∈ s, c v ≠ 0 → v ∈ faceOf B T := by
    intro v hv hcv
    refine ⟨hs hv, fun a ha => ?_⟩
    have haA := hT ha
    have hperp : ∀ g ∈ faceOf B T, a ⬝ᵥ g = 0 := fun g hg => hg.2 a ha
    have hzero : a ⬝ᵥ (∑ g ∈ hGfin.toFinset, g + (1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y|)⁻¹ • y) = 0 := by
      rw [dotProduct_add, dotProduct_smul, hy a haA hperp, smul_zero, add_zero, dotProduct_sum]
      exact Finset.sum_eq_zero fun g hg => hperp g ((hmemG g).mp hg)
    rw [hxeq, dotProduct_sum] at hzero
    have hterm : ∀ v' ∈ s, 0 ≤ a ⬝ᵥ (c v' • v') := fun v' hv' => by
      rw [dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (hc v' hv') (h01 a haA v' (hs hv')).nonneg
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hzero v hv
    rw [dotProduct_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hcv
  have hxspan : ∑ g ∈ hGfin.toFinset, g + (1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y|)⁻¹ • y ∈
      Submodule.span ℚ (faceOf B T) := by
    rw [hxeq]
    refine Submodule.sum_mem _ fun v hv => ?_
    by_cases hcv : c v = 0
    · rw [hcv, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem v hv hcv))
  have hεy : (1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y|)⁻¹ • y ∈ Submodule.span ℚ (faceOf B T) := by
    have h1 := Submodule.sub_mem _ hxspan hx₀span
    rwa [add_sub_cancel_left] at h1
  have h2 := Submodule.smul_mem _ (1 + ∑ a ∈ hA.toFinset, |a ⬝ᵥ y|) hεy
  rwa [smul_smul, mul_inv_cancel₀ hden.ne', one_smul] at h2

/-- **One step of the flag.** If the face `faceOf B T` contains a nonzero point, there are a row
`a₀ ∈ A` and a point `b₀` of the face with `a₀ ⬝ᵥ b₀ = 1` such that the smaller face
`faceOf B (insert a₀ T)` spans exactly the hyperplane `a₀ = 0` of the span of the old face (it is
a facet of the old face). The row `a₀` is chosen so that the new face is as large as possible. -/
theorem exists_flag_step {A B : Set (ι → ℚ)} (hA : A.Finite) (hB : B.Finite)
    (h01 : ∀ a ∈ A, ∀ b ∈ B, IsZeroOne (a ⬝ᵥ b)) (hAspan : Submodule.span ℚ A = ⊤)
    (hcone : coneOf A ⊆ conicHull B) {T : Set (ι → ℚ)} (hT : T ⊆ A)
    (hne : ∃ g ∈ faceOf B T, g ≠ 0) :
    ∃ a₀ ∈ A, ∃ b₀ ∈ faceOf B T, a₀ ⬝ᵥ b₀ = 1 ∧
      ∀ y ∈ Submodule.span ℚ (faceOf B T), a₀ ⬝ᵥ y = 0 →
        y ∈ Submodule.span ℚ (faceOf B (insert a₀ T)) := by
  classical
  have hcandfin : {a ∈ A | ∃ g ∈ faceOf B T, a ⬝ᵥ g ≠ 0}.Finite := hA.subset fun a ha => ha.1
  have hcandne : hcandfin.toFinset.Nonempty := by
    obtain ⟨g, hg, hg0⟩ := hne
    by_contra hemp
    apply hg0
    refine eq_zero_of_forall_dot hAspan fun a ha => ?_
    by_contra hne0
    refine hemp ⟨a, (Set.Finite.mem_toFinset _).mpr ⟨ha, g, hg, ?_⟩⟩
    rwa [dotProduct_comm]
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image hcandfin.toFinset
    (fun a => (faceOf B (insert a T)).ncard) hcandne
  obtain ⟨ha₀A, b₀, hb₀G, hb₀ne⟩ := (Set.Finite.mem_toFinset _).mp ha₀
  have hb₀1 : a₀ ⬝ᵥ b₀ = 1 :=
    (h01 a₀ ha₀A b₀ (faceOf_subset B T hb₀G)).eq_one_of_ne_zero hb₀ne
  refine ⟨a₀, ha₀A, b₀, hb₀G, hb₀1, fun y hyG hy0 => ?_⟩
  refine mem_span_faceOf hA hB h01 hcone (Set.insert_subset ha₀A hT) fun a' ha'A hperp' => ?_
  by_cases hperp : ∀ g ∈ faceOf B T, a' ⬝ᵥ g = 0
  · exact dot_eq_zero_of_mem_span hperp hyG
  · push Not at hperp
    have hsub : faceOf B (insert a₀ T) ⊆ faceOf B (insert a' T) := fun g hg =>
      mem_faceOf_insert.mpr ⟨(mem_faceOf_insert.mp hg).1, hperp' g hg⟩
    have hcard : (faceOf B (insert a' T)).ncard ≤ (faceOf B (insert a₀ T)).ncard :=
      hmax a' ((Set.Finite.mem_toFinset _).mpr ⟨ha'A, hperp⟩)
    have heq : faceOf B (insert a₀ T) = faceOf B (insert a' T) :=
      Set.eq_of_subset_of_ncard_le hsub hcard (hB.subset (faceOf_subset B _))
    have hagree : ∀ g ∈ faceOf B T, (a' - a₀) ⬝ᵥ g = 0 := by
      intro g hg
      rw [sub_dotProduct, sub_eq_zero]
      have hgB := faceOf_subset B T hg
      by_cases h0 : a₀ ⬝ᵥ g = 0
      · rw [h0, hperp' g (mem_faceOf_insert.mpr ⟨hg, h0⟩)]
      · have h1 : a' ⬝ᵥ g ≠ 0 := by
          intro h1
          have h2 : g ∈ faceOf B (insert a' T) := mem_faceOf_insert.mpr ⟨hg, h1⟩
          rw [← heq] at h2
          exact h0 (mem_faceOf_insert.mp h2).2
        rw [(h01 a' ha'A g hgB).eq_one_of_ne_zero h1, (h01 a₀ ha₀A g hgB).eq_one_of_ne_zero h0]
    have h3 := dot_eq_zero_of_mem_span hagree hyG
    rwa [sub_dotProduct, hy0, sub_zero] at h3

/-- **Flag induction.** Starting from any face `faceOf B T`, repeatedly passing to a facet yields
rows `a i ∈ A` and points `b i` of the face with `a i ⬝ᵥ b i = 1`, `a i ⬝ᵥ b j = 0` for `i < j`,
and the points `b i` span the same space as the face. -/
theorem exists_flag_aux {A B : Set (ι → ℚ)} (hA : A.Finite) (hB : B.Finite)
    (h01 : ∀ a ∈ A, ∀ b ∈ B, IsZeroOne (a ⬝ᵥ b)) (hAspan : Submodule.span ℚ A = ⊤)
    (hcone : coneOf A ⊆ conicHull B) :
    ∀ (n : ℕ) (T : Set (ι → ℚ)), T ⊆ A → (faceOf B T).ncard ≤ n →
      ∃ (m : ℕ) (a b : Fin m → ι → ℚ), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ faceOf B T) ∧
        (∀ i, a i ⬝ᵥ b i = 1) ∧ (∀ i j, i < j → a i ⬝ᵥ b j = 0) ∧
        Submodule.span ℚ (Set.range b) = Submodule.span ℚ (faceOf B T) := by
  intro n
  induction n with
  | zero =>
    intro T _ hcard
    have hfin : (faceOf B T).Finite := hB.subset (faceOf_subset B T)
    have hempty : faceOf B T = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hcard)
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_⟩
    rw [hempty]
    simp
  | succ n ih =>
    intro T hT hcard
    have hfin : (faceOf B T).Finite := hB.subset (faceOf_subset B T)
    by_cases hne : ∃ g ∈ faceOf B T, g ≠ 0
    · obtain ⟨a₀, ha₀A, b₀, hb₀G, hb₀1, hstep⟩ :=
        exists_flag_step hA hB h01 hAspan hcone hT hne
      have hlt : (faceOf B (insert a₀ T)).ncard < (faceOf B T).ncard := by
        refine Set.ncard_lt_ncard ⟨fun g hg => (mem_faceOf_insert.mp hg).1, fun hsub => ?_⟩ hfin
        have h1 := (mem_faceOf_insert.mp (hsub hb₀G)).2
        rw [h1] at hb₀1
        exact zero_ne_one hb₀1
      obtain ⟨m, a, b, haA, hbG, hdiag, hlow, hspan⟩ :=
        ih (insert a₀ T) (Set.insert_subset ha₀A hT) (by omega)
      have hbG' : ∀ i, b i ∈ faceOf B T ∧ a₀ ⬝ᵥ b i = 0 := fun i => mem_faceOf_insert.mp (hbG i)
      refine ⟨m + 1, Fin.cons a₀ a, Fin.cons b₀ b, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha₀A
        · simpa using haA j
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hb₀G
        · simpa using (hbG' j).1
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hb₀1
        · simpa using hdiag j
      · intro i j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij
          exact absurd hij (Fin.not_lt_zero i)
        · refine Fin.cases ?_ (fun i' => ?_) i
          · intro _
            simpa using (hbG' j').2
          · intro hij
            simpa using hlow i' j' (Fin.succ_lt_succ_iff.mp hij)
      · rw [Fin.range_cons]
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro x (rfl | ⟨i, rfl⟩)
          · exact Submodule.subset_span hb₀G
          · exact Submodule.subset_span (hbG' i).1
        · refine Submodule.span_le.mpr fun g hg => ?_
          have hy : g - (a₀ ⬝ᵥ g) • b₀ ∈ Submodule.span ℚ (faceOf B (insert a₀ T)) := by
            refine hstep _ (Submodule.sub_mem _ (Submodule.subset_span hg)
              (Submodule.smul_mem _ _ (Submodule.subset_span hb₀G))) ?_
            rw [dotProduct_sub, dotProduct_smul, hb₀1, smul_eq_mul, mul_one, sub_self]
          rw [← hspan] at hy
          have h1 : g = (a₀ ⬝ᵥ g) • b₀ + (g - (a₀ ⬝ᵥ g) • b₀) := by abel
          rw [h1]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
            (Submodule.span_mono (Set.subset_insert _ _) hy)
          exact Set.mem_insert _ _
    · push Not at hne
      refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, ?_⟩
      have h1 : Submodule.span ℚ (faceOf B T) = ⊥ := Submodule.span_eq_bot.mpr hne
      rw [h1]
      simp

/-- **Flag core.** The configuration-level form of a simplicial core: rows `a i ∈ A` (supporting
hyperplanes) and points `b i ∈ B` (vertices or extreme rays) such that row `a i` has slack `1` at
`b i` and slack `0` at every later point `b j`, `i < j`, with the points spanning the space. In
the paper the supporting hyperplanes are facets of the polytope or cone; here they are rows of
the maximal description, each cutting a facet of the preceding face of the flag, which is all
that the proofs of Lemmas 10 and 11 use. -/
structure IsFlagCore (A B : Set (ι → ℚ)) {m : ℕ} (a b : Fin m → ι → ℚ) : Prop where
  -- The rows belong to `A`.
  mem_left : ∀ i, a i ∈ A
  -- The points belong to `B`.
  mem_right : ∀ i, b i ∈ B
  -- Row `a i` does not contain `b i` (slack one).
  diag : ∀ i, a i ⬝ᵥ b i = 1
  -- Row `a i` contains all later points.
  lower : ∀ i j, i < j → a i ⬝ᵥ b j = 0
  -- The points span the space.
  span_right : Submodule.span ℚ (Set.range b) = ⊤

/-- **Existence of a flag core (inline replacement for the cited simplicial-core results).**
Every pair `(A, B)` with `0/1` slacks, both spanning, describing a cone
`{x | A x ≥ 0} ⊆ cone B`, admits a flag core. -/
theorem exists_flagCore {A B : Set (ι → ℚ)} (hA : A.Finite) (hB : B.Finite)
    (h01 : ∀ a ∈ A, ∀ b ∈ B, IsZeroOne (a ⬝ᵥ b)) (hAspan : Submodule.span ℚ A = ⊤)
    (hBspan : Submodule.span ℚ B = ⊤) (hcone : coneOf A ⊆ conicHull B) :
    ∃ (m : ℕ) (a b : Fin m → ι → ℚ), IsFlagCore A B a b := by
  have hface : faceOf B (∅ : Set (ι → ℚ)) = B := by
    ext b
    simp [faceOf]
  obtain ⟨m, a, b, haA, hbG, hdiag, hlow, hspan⟩ :=
    exists_flag_aux hA hB h01 hAspan hcone (faceOf B ∅).ncard ∅ (Set.empty_subset _) le_rfl
  rw [hface] at hbG hspan
  exact ⟨m, a, b, haA, hbG, hdiag, hlow, hspan.trans hBspan⟩

/-- The points of a flag core are linearly independent (the slack matrix `(a i ⬝ᵥ b j)` is unit
lower triangular). -/
theorem IsFlagCore.linearIndependent {A B : Set (ι → ℚ)} {m : ℕ} {a b : Fin m → ι → ℚ}
    (h : IsFlagCore A B a b) : LinearIndependent ℚ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ (k : ℕ) (i : Fin m), (i : ℕ) = k → g i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have h1 : a i ⬝ᵥ (∑ j, g j • b j) = 0 := by rw [hg, dotProduct_zero]
      rw [dotProduct_sum, Finset.sum_eq_single i] at h1
      · rwa [dotProduct_smul, h.diag, smul_eq_mul, mul_one] at h1
      · intro j _ hji
        rw [dotProduct_smul]
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hjk : (j : ℕ) < k := by
            have := Fin.lt_def.mp hlt
            omega
          rw [ih j hjk j rfl, zero_smul]
        · rw [h.lower i j hgt, smul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  exact fun i => key i i rfl

/-- **Unimodular normalization from a flag core (core of Lemmas 10 and 11).** A 2-level
configuration with a flag core is linearly equivalent to a configuration `(C, D)` with
`C ⊆ {0, 1}^ι` and `D ⊆ ℤ^ι`: the slack matrix `L = (a i ⬝ᵥ b j)` is a unit lower-triangular
`0/1` matrix, hence unimodular with integral inverse `adj L`. -/
theorem IsFlagCore.exists_zeroOne_int_config [DecidableEq ι] {A B : Set (ι → ℚ)} {m : ℕ}
    {a b : Fin m → ι → ℚ} (hcore : IsFlagCore A B a b) (hcfg : IsTwoLevelConfig A B) :
    ∃ C D, LinEquivConfig A B C D ∧ IsTwoLevelConfig C D ∧ C ⊆ zeroOneVectors ι ∧
      D ⊆ intVectors ι := by
  classical
  let bas : Module.Basis (Fin m) ℚ (ι → ℚ) :=
    Module.Basis.mk hcore.linearIndependent hcore.span_right.ge
  let e : ι ≃ Fin m := (Pi.basisFun ℚ ι).indexEquiv bas
  let Lm : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if a i ⬝ᵥ b j = 0 then 0 else 1
  let Lz : Matrix ι ι ℤ := Lm.submatrix e e
  let Ma : Matrix ι ι ℚ := Matrix.of fun i => a (e i)
  let Cb : Matrix ι ι ℚ := Matrix.of fun k j => b (e j) k
  have hLmdet : Lm.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [Lm, hcore.diag i]
    · intro i j hij
      have hij' : i < j := hij
      simp [Lm, hcore.lower i j hij']
  have hLzdet : Lz.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self, hLmdet]
  have hL : Ma * Cb = Lz.map (Int.cast : ℤ → ℚ) := by
    ext i j
    have h1 : (Ma * Cb) i j = a (e i) ⬝ᵥ b (e j) := rfl
    rw [h1]
    rcases hcfg.dot_zeroOne (hcore.mem_left (e i)) (hcore.mem_right (e j)) with h0 | h0 <;>
      simp [Lz, Lm, h0]
  let Adj : Matrix ι ι ℚ := (Lz.adjugate).map (Int.cast : ℤ → ℚ)
  have hAdj : Adj * (Ma * Cb) = 1 := by
    have h1 : Adj = (Lz.map (Int.cast : ℤ → ℚ)).adjugate :=
      (RingHom.map_adjugate (Int.castRingHom ℚ) Lz)
    rw [h1, hL, Matrix.adjugate_mul, ← Int.cast_det, hLzdet]
    simp
  have hNM : Cb * (Adj * Ma) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc]
    exact hAdj
  have hle : LinEquivConfig A B ((fun x => Cbᵀ *ᵥ x) '' A) ((fun x => (Adj * Ma) *ᵥ x) '' B) :=
    linEquivConfig_iff.mpr ⟨Adj * Ma, Cb, hNM, rfl, rfl⟩
  have hc' := hle.isTwoLevelConfig hcfg
  have hCbe : ∀ j, Cb *ᵥ (Pi.single j 1 : ι → ℚ) = b (e j) := by
    intro j
    funext k
    simp [Cb, Matrix.mulVec]
  have hsingle : ∀ j, (Pi.single j 1 : ι → ℚ) ∈ (fun x => (Adj * Ma) *ᵥ x) '' B := by
    intro j
    refine ⟨b (e j), hcore.mem_right (e j), ?_⟩
    change (Adj * Ma) *ᵥ b (e j) = Pi.single j 1
    rw [← hCbe j, Matrix.mulVec_mulVec, Matrix.mul_assoc, hAdj, Matrix.one_mulVec]
  refine ⟨_, _, hle, hc', fun c hc j => ?_, ?_⟩
  · have h1 := hc'.dot_zeroOne hc (hsingle j)
    simpa using h1
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun i => ∑ k, Lz.adjugate i k * (if a (e k) ⬝ᵥ x = 0 then 0 else 1), ?_⟩
    funext i
    change ((∑ k, Lz.adjugate i k * (if a (e k) ⬝ᵥ x = 0 then 0 else 1) : ℤ) : ℚ) =
      ((Adj * Ma) *ᵥ x) i
    have h1 : ((Adj * Ma) *ᵥ x) i = ∑ k, Adj i k * (a (e k) ⬝ᵥ x) := by
      rw [← Matrix.mulVec_mulVec]
      rfl
    rw [h1]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases hcfg.dot_zeroOne (hcore.mem_left (e k)) hx with h0 | h0 <;> simp [Adj, h0]

end FlagCore

/-! ## Section 10: Lemmas 10–11 and Corollary 7 for polytopes -/

section Lemma10

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The first block of a homogenized point is the point itself. -/
theorem homogPt_comp_inl (v : ι → ℚ) : homogPt v ∘ Sum.inl = v := rfl

/-- The row `(0, -1)` has slack one at every homogenized point `(v, -1)`. -/
theorem homogRow_neg_one_dot_homogPt (v : ι → ℚ) :
    homogRow ((0 : ι → ℚ), (-1 : ℚ)) ⬝ᵥ homogPt v = 1 := by
  rw [homogRow_dot_homogPt]
  simp [slackAt]

namespace IsMaxTwoLevelPair

variable {H : Set ((ι → ℚ) × ℚ)} {V P : Set (ι → ℚ)}

/-- **Homogenized cone (alternative proof of Lemma 5).** For a maximal pair of a full-dimensional
2-level polytope, the cone `{u ∈ ℚ^{ι ⊕ Unit} | A' u ≥ 0}` is generated by the homogenized points
`(v, -1)`; it is the pointed `(d + 1)`-dimensional cone over the polytope. (The published text
writes `x ∈ ℝ^d` for the ambient space of this cone; the correct ambient dimension is `d + 1`.) -/
theorem coneOf_homogRows_subset (h : IsMaxTwoLevelPair H V P) (hfd : FullDim P) :
    coneOf (homogRows H) ⊆ conicHull (homogPts V) := by
  classical
  intro u hu
  have hrow : ∀ hh ∈ H, 0 ≤ (u ∘ Sum.inl) ⬝ᵥ hh.1 + u (Sum.inr ()) * hh.2 := by
    intro hh hhH
    have h1 := hu (homogRow hh) ⟨hh, hhH, rfl⟩
    rwa [dotProduct_comm, dot_homogRow] at h1
  have ht : u (Sum.inr ()) ≤ 0 := by
    have h1 := hrow (0, -1) h.neg_one_mem
    simp only [dotProduct_zero, zero_add, mul_neg, mul_one] at h1
    linarith
  rcases eq_or_lt_of_le ht with ht0 | htneg
  · have hy : u ∘ Sum.inl = 0 := by
      obtain ⟨x, hx⟩ := hfd.nonempty
      refine eq_zero_of_recession h.pair.V_finite (x := x) fun s hs => ?_
      rw [← h.pair.eq_hull, h.pair.eq_poly]
      intro hh hhH
      have h1 := hrow hh hhH
      rw [ht0, zero_mul, add_zero] at h1
      have hx' : hh.2 ≤ hh.1 ⬝ᵥ x := by
        rw [h.pair.eq_poly] at hx
        exact hx hh hhH
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm hh.1 (u ∘ Sum.inl)]
      have h2 := mul_nonneg hs h1
      linarith
    have hu0 : u = 0 := by
      funext z
      rcases z with i | ⟨⟩
      · exact congrFun hy i
      · exact ht0
    rw [hu0]
    exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
  · have hpos : 0 < -(u (Sum.inr ())) := by linarith
    have hxP : (-(u (Sum.inr ())))⁻¹ • (u ∘ Sum.inl) ∈ convexHull ℚ V := by
      rw [← h.pair.eq_hull, h.pair.eq_poly]
      intro hh hhH
      have h1 := hrow hh hhH
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, ← sub_nonneg]
      have h2 : (-(u (Sum.inr ())))⁻¹ * ((u ∘ Sum.inl) ⬝ᵥ hh.1) - hh.2 =
          (-(u (Sum.inr ())))⁻¹ * ((u ∘ Sum.inl) ⬝ᵥ hh.1 + u (Sum.inr ()) * hh.2) := by
        have hne : -(u (Sum.inr ())) ≠ 0 := hpos.ne'
        rw [mul_add, mul_comm (u (Sum.inr ())) hh.2, ← mul_assoc, inv_mul_eq_div,
          show (-(u (Sum.inr ()))) = -(u (Sum.inr ())) from rfl]
        have hu_ne : u (Sum.inr ()) ≠ 0 := htneg.ne
        field_simp
        ring
      rw [h2]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) h1
    rw [← h.pair.V_finite.coe_toFinset, Finset.mem_convexHull'] at hxP
    obtain ⟨w, hw0, hw1, hwx⟩ := hxP
    refine ⟨h.pair.V_finite.toFinset.image homogPt,
      fun z => -(u (Sum.inr ())) * w (z ∘ Sum.inl), ?_, ?_, ?_⟩
    · intro z hz
      rw [Finset.coe_image] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact Or.inr ⟨v, (Set.Finite.mem_toFinset _).mp hv, rfl⟩
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact mul_nonneg hpos.le (hw0 v hv)
    · rw [Finset.sum_image fun v _ v' _ hvv => homogPt_injective hvv]
      funext z
      rcases z with i | ⟨⟩
      · have h1 : ∑ v ∈ h.pair.V_finite.toFinset, w v * v i =
            (-(u (Sum.inr ())))⁻¹ * u (Sum.inl i) := by
          have h3 := congrFun hwx i
          simpa [Finset.sum_apply] using h3
        have h2 : (∑ v ∈ h.pair.V_finite.toFinset, (-(u (Sum.inr ())) * w v) • homogPt v)
            (Sum.inl i) = -(u (Sum.inr ())) * ∑ v ∈ h.pair.V_finite.toFinset, w v * v i := by
          rw [Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [homogPt, mul_assoc]
        change u (Sum.inl i) = (∑ v ∈ h.pair.V_finite.toFinset,
          (-(u (Sum.inr ())) * w v) • homogPt v) (Sum.inl i)
        rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      · have h2 : (∑ v ∈ h.pair.V_finite.toFinset, (-(u (Sum.inr ())) * w v) • homogPt v)
            (Sum.inr ()) = u (Sum.inr ()) * ∑ v ∈ h.pair.V_finite.toFinset, w v := by
          rw [Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [homogPt]
        change u (Sum.inr ()) = (∑ v ∈ h.pair.V_finite.toFinset,
          (-(u (Sum.inr ())) * w v) • homogPt v) (Sum.inr ())
        rw [h2, hw1, mul_one]

/-- **Lemma 10.** For a 2-level polytope with maximal pair `(H, V)` there is a 2-level
configuration `(C, D)` in dimension `d + 1`, linearly equivalent to the homogenization (hence
with the same slack matrix, the maximal slack matrix of the polytope), such that
`C ⊆ {0, 1}^{d+1}` and `D ⊆ ℤ^{d+1}`. The simplicial core is produced inline by the flag
induction on the homogenized cone. -/
theorem exists_zeroOne_int_config [DecidableEq ι] (h : IsMaxTwoLevelPair H V P)
    (hfd : FullDim P) :
    ∃ C D : Set (ι ⊕ Unit → ℚ), LinEquivConfig (homogRows H) (homogPts V) C D ∧
      IsTwoLevelConfig C D ∧ C ⊆ zeroOneVectors (ι ⊕ Unit) ∧ D ⊆ intVectors (ι ⊕ Unit) := by
  have hcfg := h.homog_isTwoLevelConfig hfd
  obtain ⟨m, a, b, hcore⟩ := exists_flagCore hcfg.finite_left hcfg.finite_right
    (fun a ha b hb => hcfg.dot_zeroOne ha hb) hcfg.span_left hcfg.span_right
    (h.coneOf_homogRows_subset hfd)
  exact hcore.exists_zeroOne_int_config hcfg

end IsMaxTwoLevelPair

/-- **Lemma 11.** For a 2-level cone with maximal pair `(A, V)` there is a linearly equivalent
2-level configuration `(C, D)` with `C ⊆ {0, 1}^d` and `D ⊆ ℤ^d`. -/
theorem IsMaxTwoLevelConePair.exists_zeroOne_int_config [DecidableEq ι] {A V K : Set (ι → ℚ)}
    (h : IsMaxTwoLevelConePair A V K) (hK : IsPointedFullDim K) :
    ∃ C D, LinEquivConfig A V C D ∧ IsTwoLevelConfig C D ∧ C ⊆ zeroOneVectors ι ∧
      D ⊆ intVectors ι := by
  have hcfg := h.isTwoLevelConfig hK
  have hcone : coneOf A = conicHull V := h.pair.eq_cone.symm.trans h.pair.eq_hull
  obtain ⟨m, a, b, hcore⟩ := exists_flagCore h.pair.A_finite h.pair.V_finite h.pair.slack01
    hcfg.span_left hcfg.span_right hcone.subset
  exact hcore.exists_zeroOne_int_config hcfg

/-- The last row of a flag core may be replaced by any row with slack one at the last point. For
the homogenization of a polytope this allows the last row to be `(0, -1)`, which has slack one at
every vertex, so no separate last facet is needed. -/
theorem IsFlagCore.update_last {A B : Set (ι → ℚ)} {m : ℕ} {a b : Fin (m + 1) → ι → ℚ}
    (h : IsFlagCore A B a b) {a' : ι → ℚ} (ha' : a' ∈ A) (hdot : a' ⬝ᵥ b (Fin.last m) = 1) :
    IsFlagCore A B (Function.update a (Fin.last m) a') b := by
  refine ⟨fun i => ?_, h.mem_right, fun i => ?_, fun i j hij => ?_, h.span_right⟩
  · by_cases hi : i = Fin.last m
    · rw [hi, Function.update_self]
      exact ha'
    · rw [Function.update_of_ne hi]
      exact h.mem_left i
  · by_cases hi : i = Fin.last m
    · rw [hi, Function.update_self]
      exact hdot
    · rw [Function.update_of_ne hi]
      exact h.diag i
  · have hi : i ≠ Fin.last m := fun hi => by
      rw [hi] at hij
      exact absurd hij (not_lt.mpr (Fin.le_last j))
    rw [Function.update_of_ne hi]
    exact h.lower i j hij

/-- **Corollary 7 (polytopes).** If the homogenized maximal configurations of two full-dimensional
2-level polytopes are linearly equivalent (in particular, by Lemma 6, if the polytopes have the
same maximal slack matrix up to permutations of rows and columns), then the polytopes are
affinely equivalent. -/
theorem affEquivSet_of_linEquivConfig_homog [DecidableEq ι] {H₁ H₂ : Set ((ι → ℚ) × ℚ)}
    {V₁ V₂ P₁ P₂ : Set (ι → ℚ)} (h₁ : IsMaxTwoLevelPair H₁ V₁ P₁) (_hf₁ : FullDim P₁)
    (h₂ : IsMaxTwoLevelPair H₂ V₂ P₂) (hf₂ : FullDim P₂)
    (he : LinEquivConfig (homogRows H₁) (homogPts V₁) (homogRows H₂) (homogPts V₂)) :
    AffEquivSet P₁ P₂ := by
  obtain ⟨M, N, hNM, -, hB⟩ := linEquivConfig_iff.mp he
  have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
  have hNMv : ∀ u : ι ⊕ Unit → ℚ, N *ᵥ (M *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  have hMNv : ∀ u : ι ⊕ Unit → ℚ, M *ᵥ (N *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  have hr_dot : ∀ u : ι ⊕ Unit → ℚ,
      homogRow ((0 : ι → ℚ), (-1 : ℚ)) ⬝ᵥ u = -(u (Sum.inr ())) := by
    intro u
    rw [dotProduct_comm, dot_homogRow]
    simp
  have hNr : Nᵀ *ᵥ homogRow ((0 : ι → ℚ), (-1 : ℚ)) = homogRow ((0 : ι → ℚ), (-1 : ℚ)) := by
    refine eq_of_forall_dot_eq (h₂.span_homogPts hf₂) ?_
    intro w hw
    have hw' := hw
    rw [hB] at hw'
    obtain ⟨b, hb, rfl⟩ := hw'
    change (Nᵀ *ᵥ homogRow ((0 : ι → ℚ), (-1 : ℚ))) ⬝ᵥ (M *ᵥ b) = _ ⬝ᵥ (M *ᵥ b)
    rw [dot_transpose_mulVec_mulVec hNM]
    rcases hb with rfl | ⟨v, -, rfl⟩
    · simp
    · rcases hw with h0 | ⟨v', -, hv'eq⟩
      · exfalso
        have h3 := hNMv (homogPt v)
        change M *ᵥ homogPt v = 0 at h0
        rw [h0, Matrix.mulVec_zero] at h3
        exact homogPt_ne_zero v h3.symm
      · change homogPt v' = M *ᵥ homogPt v at hv'eq
        rw [← hv'eq, homogRow_neg_one_dot_homogPt, homogRow_neg_one_dot_homogPt]
  have hlast : ∀ u : ι ⊕ Unit → ℚ, (M *ᵥ u) (Sum.inr ()) = u (Sum.inr ()) := by
    intro u
    have h1 : homogRow ((0 : ι → ℚ), (-1 : ℚ)) ⬝ᵥ (M *ᵥ u) =
        homogRow ((0 : ι → ℚ), (-1 : ℚ)) ⬝ᵥ u := by
      calc homogRow ((0 : ι → ℚ), (-1 : ℚ)) ⬝ᵥ (M *ᵥ u)
          = (Nᵀ *ᵥ homogRow ((0 : ι → ℚ), (-1 : ℚ))) ⬝ᵥ (M *ᵥ u) := by rw [hNr]
        _ = homogRow ((0 : ι → ℚ), (-1 : ℚ)) ⬝ᵥ u := dot_transpose_mulVec_mulVec hNM _ u
    rw [hr_dot, hr_dot] at h1
    exact neg_inj.mp h1
  have hlastN : ∀ u : ι ⊕ Unit → ℚ, (N *ᵥ u) (Sum.inr ()) = u (Sum.inr ()) := by
    intro u
    have h1 := hlast (N *ᵥ u)
    rw [hMNv] at h1
    exact h1.symm
  have hpt : ∀ (Q : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℚ),
      (∀ u : ι ⊕ Unit → ℚ, (Q *ᵥ u) (Sum.inr ()) = u (Sum.inr ())) → ∀ x : ι → ℚ,
      Q *ᵥ homogPt x = homogPt ((Q *ᵥ homogPt x) ∘ Sum.inl) := by
    intro Q hQ x
    funext z
    rcases z with i | ⟨⟩
    · rfl
    · exact hQ (homogPt x)
  have hvec : ∀ (Q : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℚ),
      (∀ u : ι ⊕ Unit → ℚ, (Q *ᵥ u) (Sum.inr ()) = u (Sum.inr ())) → ∀ v : ι → ℚ,
      Q *ᵥ (Sum.elim v (0 : Unit → ℚ)) =
        Sum.elim ((Q *ᵥ (Sum.elim v (0 : Unit → ℚ))) ∘ Sum.inl) (0 : Unit → ℚ) := by
    intro Q hQ v
    funext z
    rcases z with i | ⟨⟩
    · rfl
    · exact hQ _
  have helim_add : ∀ v w : ι → ℚ, (Sum.elim (v + w) (0 : Unit → ℚ) : ι ⊕ Unit → ℚ) =
      Sum.elim v 0 + Sum.elim w 0 := by
    intro v w
    funext z
    rcases z with i | ⟨⟩ <;> simp
  have helim_smul : ∀ (c : ℚ) (v : ι → ℚ), (Sum.elim (c • v) (0 : Unit → ℚ) : ι ⊕ Unit → ℚ) =
      c • Sum.elim v 0 := by
    intro c v
    funext z
    rcases z with i | ⟨⟩ <;> simp
  have hpt_add : ∀ v p : ι → ℚ, homogPt (v + p) = Sum.elim v (0 : Unit → ℚ) + homogPt p := by
    intro v p
    funext z
    rcases z with i | ⟨⟩ <;> simp [homogPt]
  let lin : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun v => (M *ᵥ Sum.elim v (0 : Unit → ℚ)) ∘ Sum.inl
      map_add' := fun v w => by
        rw [helim_add, Matrix.mulVec_add]
        rfl
      map_smul' := fun c v => by
        rw [helim_smul, Matrix.mulVec_smul]
        rfl
      invFun := fun v => (N *ᵥ Sum.elim v (0 : Unit → ℚ)) ∘ Sum.inl
      left_inv := fun v => by
        change (N *ᵥ Sum.elim ((M *ᵥ Sum.elim v (0 : Unit → ℚ)) ∘ Sum.inl) (0 : Unit → ℚ)) ∘
          Sum.inl = v
        rw [← hvec M hlast v, hNMv]
        rfl
      right_inv := fun v => by
        change (M *ᵥ Sum.elim ((N *ᵥ Sum.elim v (0 : Unit → ℚ)) ∘ Sum.inl) (0 : Unit → ℚ)) ∘
          Sum.inl = v
        rw [← hvec N hlastN v, hMNv]
        rfl }
  let μ : (ι → ℚ) ≃ᵃ[ℚ] (ι → ℚ) :=
    { toFun := fun x => (M *ᵥ homogPt x) ∘ Sum.inl
      invFun := fun y => (N *ᵥ homogPt y) ∘ Sum.inl
      left_inv := fun x => by
        change (N *ᵥ homogPt ((M *ᵥ homogPt x) ∘ Sum.inl)) ∘ Sum.inl = x
        rw [← hpt M hlast x, hNMv]
        rfl
      right_inv := fun y => by
        change (M *ᵥ homogPt ((N *ᵥ homogPt y) ∘ Sum.inl)) ∘ Sum.inl = y
        rw [← hpt N hlastN y, hMNv]
        rfl
      linear := lin
      map_vadd' := fun p v => by
        change (M *ᵥ homogPt (v + p)) ∘ Sum.inl =
          (M *ᵥ Sum.elim v (0 : Unit → ℚ)) ∘ Sum.inl + (M *ᵥ homogPt p) ∘ Sum.inl
        rw [hpt_add, Matrix.mulVec_add]
        rfl }
  have hμ : ∀ x : ι → ℚ, homogPt (μ x) = M *ᵥ homogPt x := fun x => (hpt M hlast x).symm
  refine ⟨μ, ?_⟩
  have himg : μ '' V₁ = V₂ := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h3 : M *ᵥ homogPt v ∈ homogPts V₂ := by
        rw [hB]
        exact ⟨homogPt v, Or.inr ⟨v, hv, rfl⟩, rfl⟩
      rw [← hμ v] at h3
      rcases h3 with h0 | ⟨v', hv', hv'eq⟩
      · exact absurd h0 (homogPt_ne_zero _)
      · rw [← homogPt_injective hv'eq]
        exact hv'
    · intro hy
      have h3 : homogPt y ∈ homogPts V₂ := Or.inr ⟨y, hy, rfl⟩
      rw [hB] at h3
      obtain ⟨b, hb, hbeq⟩ := h3
      rcases hb with rfl | ⟨v, hv, rfl⟩
      · exfalso
        change M *ᵥ (0 : ι ⊕ Unit → ℚ) = homogPt y at hbeq
        rw [Matrix.mulVec_zero] at hbeq
        exact homogPt_ne_zero y hbeq.symm
      · refine ⟨v, hv, homogPt_injective ?_⟩
        rw [hμ v]
        exact hbeq
  rw [h₁.pair.eq_hull, h₂.pair.eq_hull, ← himg]
  exact (μ : (ι → ℚ) →ᵃ[ℚ] (ι → ℚ)).image_convexHull V₁

end Lemma10

/-! ## Section 11: Remark 3 — slack matrices are exactly the maximal elements of `M_d` -/

section Remark3

variable {ι : Type*} [Fintype ι]

/-- A matrix of inner products `(⟨a i, y j⟩)` of two spanning families has rank equal to the
dimension of the ambient space. -/
theorem rank_of_dot_factorization {R C : Type*} [Fintype R] [Fintype C] (a : R → ι → ℚ)
    (y : C → ι → ℚ) (ha : Submodule.span ℚ (Set.range a) = ⊤)
    (hy : Submodule.span ℚ (Set.range y) = ⊤) :
    (Matrix.of fun i j => a i ⬝ᵥ y j : Matrix R C ℚ).rank = Fintype.card ι := by
  classical
  have hfac : (Matrix.of fun i j => a i ⬝ᵥ y j : Matrix R C ℚ) =
      (Matrix.of a : Matrix R ι ℚ) * (Matrix.of y : Matrix C ι ℚ)ᵀ := by
    ext i j
    rfl
  have hsurj : LinearMap.range ((Matrix.of y : Matrix C ι ℚ)ᵀ).mulVecLin = ⊤ := by
    rw [eq_top_iff, ← hy]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    funext k
    simp
  have hinj : Function.Injective (Matrix.of a : Matrix R ι ℚ).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine eq_zero_of_forall_dot ha ?_
    rintro _ ⟨i, rfl⟩
    rw [dotProduct_comm]
    exact congrFun hx i
  rw [hfac]
  change Module.finrank ℚ (LinearMap.range ((Matrix.of a : Matrix R ι ℚ) *
    (Matrix.of y : Matrix C ι ℚ)ᵀ).mulVecLin) = Fintype.card ι
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hsurj,
    LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-- **Row-maximality of slack matrices.** Let `A = polar01 B` with `A` and `B` spanning. If the
matrix of inner products of `A` and `B` embeds (via `f`, `g`) into a `0/1` matrix `S'` of the
same rank without repeated rows, then every row of `S'` is the image of a member of `A`. -/
theorem surjective_of_slack_embedding {A B : Set (ι → ℚ)} (hA : Submodule.span ℚ A = ⊤)
    (hB : Submodule.span ℚ B = ⊤) (hAeq : A = polar01 B) (hBfin : B.Finite) {m n : ℕ}
    (S' : Matrix (Fin m) (Fin n) ℚ) (h01 : ∀ i j, IsZeroOne (S' i j))
    (hrank : S'.rank = Fintype.card ι) (hrow : ∀ i i', (∀ j, S' i j = S' i' j) → i = i')
    (f : A → Fin m) (g : B → Fin n)
    (hemb : ∀ (a : A) (b : B), S' (f a) (g b) = (a : ι → ℚ) ⬝ᵥ (b : ι → ℚ)) :
    Function.Surjective f := by
  classical
  have : Finite B := hBfin.to_subtype
  let Ψ : (ι → ℚ) →ₗ[ℚ] (B → ℚ) := (Matrix.of fun b : B => (b : ι → ℚ)).mulVecLin
  have hΨ : ∀ x (b : B), Ψ x b = (b : ι → ℚ) ⬝ᵥ x := fun x b => rfl
  have hΨinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine eq_zero_of_forall_dot hB fun w hw => ?_
    rw [dotProduct_comm]
    exact congrFun hx ⟨w, hw⟩
  let Φ : (Fin n → ℚ) →ₗ[ℚ] (B → ℚ) := LinearMap.funLeft ℚ ℚ g
  have hWdim : Module.finrank ℚ ((Submodule.span ℚ (Set.range S'.row)).map Φ) ≤
      Fintype.card ι := by
    rw [← hrank, Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_map_le _ _
  have hΨW : LinearMap.range Ψ ≤ (Submodule.span ℚ (Set.range S'.row)).map Φ := by
    rw [LinearMap.range_eq_map, ← hA, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨S'.row (f ⟨a, ha⟩), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    funext b
    change S' (f ⟨a, ha⟩) (g b) = (b : ι → ℚ) ⬝ᵥ a
    rw [hemb ⟨a, ha⟩ b, dotProduct_comm]
  have hΨdim : Module.finrank ℚ (LinearMap.range Ψ) = Fintype.card ι := by
    rw [LinearMap.finrank_range_of_inj hΨinj, Module.finrank_fintype_fun_eq_card]
  have hWeq : LinearMap.range Ψ = (Submodule.span ℚ (Set.range S'.row)).map Φ :=
    Submodule.eq_of_le_of_finrank_le hΨW (by rw [hΨdim]; exact hWdim)
  have hx : ∀ i : Fin m, ∃ x ∈ A, ∀ b : B, S' i (g b) = x ⬝ᵥ (b : ι → ℚ) := by
    intro i
    have hmem : Φ (S'.row i) ∈ (Submodule.span ℚ (Set.range S'.row)).map Φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    rw [← hWeq] at hmem
    obtain ⟨x, hx⟩ := hmem
    have hxb : ∀ b : B, S' i (g b) = x ⬝ᵥ (b : ι → ℚ) := by
      intro b
      have h1 := congrFun hx b
      rw [hΨ, dotProduct_comm] at h1
      exact h1.symm
    refine ⟨x, ?_, hxb⟩
    rw [hAeq]
    intro b hb
    rw [← hxb ⟨b, hb⟩]
    exact h01 i (g ⟨b, hb⟩)
  choose xf hxfA hxf using hx
  have hxf_f : ∀ a : A, xf (f a) = a := by
    intro a
    refine eq_of_forall_dot_eq hB fun w hw => ?_
    rw [← hxf (f a) ⟨w, hw⟩, hemb a ⟨w, hw⟩]
  let Θ : (ι → ℚ) →ₗ[ℚ] (Fin m → ℚ) := (Matrix.of xf).mulVecLin
  have hΘ : ∀ y i, Θ y i = xf i ⬝ᵥ y := fun y i => rfl
  have hΘinj : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    refine eq_zero_of_forall_dot hA fun a ha => ?_
    have h1 : Θ y (f ⟨a, ha⟩) = 0 := congrFun hy (f ⟨a, ha⟩)
    rw [hΘ, hxf_f] at h1
    rwa [dotProduct_comm]
  have hΘC : LinearMap.range Θ ≤ Submodule.span ℚ (Set.range S'.col) := by
    rw [LinearMap.range_eq_map, ← hB, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.subset_span ⟨g ⟨b, hb⟩, ?_⟩
    funext i
    change S' i (g ⟨b, hb⟩) = xf i ⬝ᵥ b
    exact hxf i ⟨b, hb⟩
  have hΘeq : LinearMap.range Θ = Submodule.span ℚ (Set.range S'.col) :=
    Submodule.eq_of_le_of_finrank_le hΘC (by
      rw [LinearMap.finrank_range_of_inj hΘinj, Module.finrank_fintype_fun_eq_card, ← hrank,
        Matrix.rank_eq_finrank_span_cols])
  have hrows : ∀ i i', xf i = xf i' → i = i' := by
    intro i i' hii
    refine hrow i i' fun j => ?_
    have hmem : S'.col j ∈ LinearMap.range Θ := by
      rw [hΘeq]
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨y, hy⟩ := hmem
    have h1 : xf i ⬝ᵥ y = S' i j := congrFun hy i
    have h2 : xf i' ⬝ᵥ y = S' i' j := congrFun hy i'
    rw [← h1, ← h2, hii]
  intro i
  exact ⟨⟨xf i, hxfA i⟩, hrows _ _ (hxf_f ⟨xf i, hxfA i⟩)⟩

/-- **Remark 3.** The slack matrix of a 2-level configuration in `ℚ^ι` is a maximal element of
`M_d` with `d = |ι|`: it is a `0/1` matrix of rank `d` without repeated rows or columns which is
not a proper submatrix of any other such matrix. -/
theorem IsTwoLevelConfig.slackMatrix_isMaximalMd {A B : Set (ι → ℚ)}
    (h : IsTwoLevelConfig A B) [Fintype A] [Fintype B] :
    IsMaximalMd (Fintype.card ι) (slackMatrix A B) := by
  have hrank : (slackMatrix A B).rank = Fintype.card ι :=
    rank_of_dot_factorization (fun a : A => (a : ι → ℚ)) (fun b : B => (b : ι → ℚ))
      (by rw [Subtype.range_coe]; exact h.span_left)
      (by rw [Subtype.range_coe]; exact h.span_right)
  refine ⟨⟨fun a b => h.dot_zeroOne a.2 b.2, hrank, ?_, ?_⟩, ?_⟩
  · intro a a' haa
    exact Subtype.ext (eq_of_forall_dot_eq h.span_right fun w hw => haa ⟨w, hw⟩)
  · intro b b' hbb
    refine Subtype.ext (eq_of_forall_dot_eq h.span_left fun w hw => ?_)
    have h1 : (w : ι → ℚ) ⬝ᵥ b = w ⬝ᵥ b' := hbb ⟨w, hw⟩
    rw [dotProduct_comm, h1, dotProduct_comm]
  · intro m n S' hS' f g _ _ hemb
    constructor
    · exact surjective_of_slack_embedding h.span_left h.span_right h.left_eq h.finite_right S'
        hS'.zero_one hS'.rank_eq hS'.row_inj f g hemb
    · have hT : S'ᵀ.rank = Fintype.card ι := by
        rw [Matrix.rank_transpose]
        exact hS'.rank_eq
      refine surjective_of_slack_embedding h.span_right h.span_left h.right_eq h.finite_left S'ᵀ
        (fun i j => hS'.zero_one j i) hT (fun j j' hjj => hS'.col_inj j j' hjj) g f
        fun b a => ?_
      change S' (f a) (g b) = (b : ι → ℚ) ⬝ᵥ a
      rw [hemb a b]
      exact dotProduct_comm _ _

/-- The transpose of a matrix of `M_d` is in `M_d`. -/
theorem InMd.transpose {d : ℕ} {R C : Type*} [Fintype R] [Fintype C] {S : Matrix R C ℚ}
    (h : InMd d S) : InMd d Sᵀ :=
  ⟨fun i j => h.zero_one j i, by rw [Matrix.rank_transpose]; exact h.rank_eq,
    fun j j' hjj => h.col_inj j j' hjj, fun i i' hii => h.row_inj i i' hii⟩

/-- The transpose of a maximal element of `M_d` is maximal. -/
theorem IsMaximalMd.transpose {d : ℕ} {R C : Type*} [Fintype R] [Fintype C] {S : Matrix R C ℚ}
    (h : IsMaximalMd d S) : IsMaximalMd d Sᵀ := by
  refine ⟨h.1.transpose, fun m n S' hS' f g hf hg hemb => ?_⟩
  have h1 := h.2 n m S'ᵀ hS'.transpose g f hg hf fun i j => hemb j i
  exact ⟨h1.2, h1.1⟩

/-- In a rank factorization `S i j = ⟨a i, y j⟩` of a maximal element of `M_d` through spanning
families of `ℚ^ι` (`|ι| = d`), the rows `a i` are exactly the `0/1` polar of the columns `y j`:
otherwise a new row could be appended. -/
theorem range_eq_polar01_of_isMaximalMd {d : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    {S : Matrix R C ℚ} (hS : IsMaximalMd d S) (a : R → ι → ℚ) (y : C → ι → ℚ)
    (hd : Fintype.card ι = d) (ha : Submodule.span ℚ (Set.range a) = ⊤)
    (hy : Submodule.span ℚ (Set.range y) = ⊤) (hfac : ∀ i j, S i j = a i ⬝ᵥ y j) :
    Set.range a = polar01 (Set.range y) := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [← hfac]
    exact hS.1.zero_one i j
  · intro x hx
    by_contra hxA
    let a' : Option R → ι → ℚ := fun o => o.elim x a
    let e₁ : Option R ≃ Fin (Fintype.card (Option R)) := Fintype.equivFin _
    let e₂ : C ≃ Fin (Fintype.card C) := Fintype.equivFin _
    let S' : Matrix (Fin (Fintype.card (Option R))) (Fin (Fintype.card C)) ℚ :=
      (Matrix.of fun o j => a' o ⬝ᵥ y j : Matrix (Option R) C ℚ).submatrix e₁.symm e₂.symm
    have hS'apply : ∀ o j, S' (e₁ o) (e₂ j) = a' o ⬝ᵥ y j := by
      intro o j
      simp [S']
    have ha' : Submodule.span ℚ (Set.range a') = ⊤ :=
      top_unique (ha.ge.trans (Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩
        exact ⟨some i, rfl⟩)))
    have hainj : Function.Injective a := fun i i' h =>
      hS.1.row_inj i i' fun j => by rw [hfac, hfac, h]
    have ha'inj : Function.Injective a' := by
      intro o o' h
      cases o with
      | none =>
        cases o' with
        | none => rfl
        | some r' => exact absurd ⟨r', h.symm⟩ hxA
      | some r =>
        cases o' with
        | none => exact absurd ⟨r, h⟩ hxA
        | some r' => exact congrArg some (hainj h)
    have hrank : S'.rank = d := by
      rw [Matrix.rank_submatrix, ← hd]
      exact rank_of_dot_factorization a' y ha' hy
    have ha'01 : ∀ o j, IsZeroOne (a' o ⬝ᵥ y j) := by
      intro o j
      cases o with
      | none => exact hx _ ⟨j, rfl⟩
      | some r =>
        change IsZeroOne (a r ⬝ᵥ y j)
        rw [← hfac]
        exact hS.1.zero_one r j
    have hS' : InMd d S' := by
      refine ⟨fun i j => ?_, hrank, fun i i' hii => ?_, fun j j' hjj => ?_⟩
      · exact ha'01 (e₁.symm i) (e₂.symm j)
      · apply e₁.symm.injective
        apply ha'inj
        refine eq_of_forall_dot_eq hy ?_
        rintro _ ⟨j, rfl⟩
        have h1 := hii (e₂ j)
        rw [← e₁.apply_symm_apply i, ← e₁.apply_symm_apply i', hS'apply, hS'apply] at h1
        exact h1
      · apply e₂.symm.injective
        refine hS.1.col_inj _ _ fun r => ?_
        have h1 := hjj (e₁ (some r))
        rw [← e₂.apply_symm_apply j, ← e₂.apply_symm_apply j', hS'apply, hS'apply] at h1
        rw [hfac, hfac]
        exact h1
    have hsurj := (hS.2 _ _ S' hS' (fun r => e₁ (some r)) e₂
      (fun r r' h => Option.some_injective _ (e₁.injective h)) e₂.injective
      (fun r j => by simp [hS'apply, a', hfac])).1
    obtain ⟨r, hr⟩ := hsurj (e₁ none)
    exact Option.some_ne_none r (e₁.injective hr)

/-- **Converse of Remark 3.** Every maximal element of `M_d` is, up to re-indexing of rows and
columns, the slack matrix of a 2-level `d`-configuration (a rank factorization of the matrix). -/
theorem exists_config_of_isMaximalMd {d : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    {S : Matrix R C ℚ} (hS : IsMaximalMd d S) :
    ∃ A B : Set (Fin d → ℚ), IsTwoLevelConfig A B ∧ ∃ (σ : R ≃ A) (τ : C ≃ B),
      ∀ i j, (σ i : Fin d → ℚ) ⬝ᵥ (τ j : Fin d → ℚ) = S i j := by
  classical
  have hW : Module.finrank ℚ (Submodule.span ℚ (Set.range S.col)) = d := by
    rw [← hS.1.rank_eq, Matrix.rank_eq_finrank_span_cols]
  let bW : Module.Basis (Fin d) ℚ (Submodule.span ℚ (Set.range S.col)) :=
    Module.finBasisOfFinrankEq ℚ _ hW
  let colW : C → Submodule.span ℚ (Set.range S.col) :=
    fun j => ⟨S.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let a : R → Fin d → ℚ := fun i k => (bW k : R → ℚ) i
  let y : C → Fin d → ℚ := fun j => bW.equivFun (colW j)
  have hfac : ∀ i j, S i j = a i ⬝ᵥ y j := by
    intro i j
    have h1 := bW.sum_equivFun (colW j)
    have h2 := congrArg (fun w : Submodule.span ℚ (Set.range S.col) => (w : R → ℚ) i) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    change S i j = ∑ k, a i k * y j k
    rw [← Finset.sum_congr rfl fun k _ => mul_comm (y j k) (a i k)]
    exact h2.symm
  have ha : Submodule.span ℚ (Set.range a) = ⊤ := by
    refine span_eq_top_of_forall_dot fun c hc => ?_
    have h1 : ∑ k, c k • bW k = 0 := by
      apply Subtype.ext
      funext i
      have h2 : c ⬝ᵥ a i = 0 := hc (a i) ⟨i, rfl⟩
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      exact h2
    funext k
    exact Fintype.linearIndependent_iff.mp bW.linearIndependent c h1 k
  have hy : Submodule.span ℚ (Set.range y) = ⊤ := by
    have h1 : Submodule.span ℚ (Set.range colW) = ⊤ := by
      have h3 := Submodule.span_span_coe_preimage (R := ℚ) (s := Set.range S.col)
      have h4 : Set.range colW = ((↑) : Submodule.span ℚ (Set.range S.col) → R → ℚ) ⁻¹'
          Set.range S.col := by
        ext w
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j, rfl⟩
        · rintro ⟨j, hj⟩
          exact ⟨j, Subtype.ext hj⟩
      rw [h4]
      exact h3
    have h2 : Submodule.span ℚ (Set.range y) =
        (Submodule.span ℚ (Set.range colW)).map bW.equivFun.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h2, h1, Submodule.map_top, LinearMap.range_eq_top]
    exact bW.equivFun.surjective
  have hA := range_eq_polar01_of_isMaximalMd hS a y (Fintype.card_fin d) ha hy hfac
  have hB := range_eq_polar01_of_isMaximalMd hS.transpose y a (Fintype.card_fin d) hy ha
    fun j i => by rw [Matrix.transpose_apply, hfac, dotProduct_comm]
  have hainj : Function.Injective a := fun i i' h =>
    hS.1.row_inj i i' fun j => by rw [hfac, hfac, h]
  have hyinj : Function.Injective y := fun j j' h =>
    hS.1.col_inj j j' fun i => by rw [hfac, hfac, h]
  refine ⟨Set.range a, Set.range y, ⟨ha, hy, hA, hB⟩, Equiv.ofInjective a hainj,
    Equiv.ofInjective y hyinj, fun i j => ?_⟩
  rw [hfac]
  rfl

/-- Linearly equivalent configurations have slack matrices that agree up to permutations of rows
and columns; this is stated for any matrices `S`, `S'` re-indexing the two slack matrices. -/
theorem permEquiv_of_linEquivConfig [DecidableEq ι] {R C R' C' : Type*} {S : Matrix R C ℚ}
    {S' : Matrix R' C' ℚ} {A B A' B' : Set (ι → ℚ)} (σ : R ≃ A) (τ : C ≃ B)
    (hS : ∀ i j, (σ i : ι → ℚ) ⬝ᵥ (τ j : ι → ℚ) = S i j) (σ' : R' ≃ A') (τ' : C' ≃ B')
    (hS' : ∀ i j, (σ' i : ι → ℚ) ⬝ᵥ (τ' j : ι → ℚ) = S' i j)
    (he : LinEquivConfig A B A' B') : PermEquiv S S' := by
  obtain ⟨ρ, π, hdot⟩ := he.sameSlack
  refine ⟨σ.trans (ρ.trans σ'.symm), τ.trans (π.trans τ'.symm), fun i j => ?_⟩
  rw [← hS', ← hS]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact hdot (σ i) (τ j)

/-- **Lemma 6 for matrices.** If two matrices that agree up to permutations of rows and columns
are slack matrices of 2-level configurations, the configurations are linearly equivalent. -/
theorem linEquivConfig_of_permEquiv [DecidableEq ι] {R C R' C' : Type*} {S : Matrix R C ℚ}
    {S' : Matrix R' C' ℚ} {A B A' B' : Set (ι → ℚ)} (hc : IsTwoLevelConfig A B)
    (hc' : IsTwoLevelConfig A' B') (σ : R ≃ A) (τ : C ≃ B)
    (hS : ∀ i j, (σ i : ι → ℚ) ⬝ᵥ (τ j : ι → ℚ) = S i j) (σ' : R' ≃ A') (τ' : C' ≃ B')
    (hS' : ∀ i j, (σ' i : ι → ℚ) ⬝ᵥ (τ' j : ι → ℚ) = S' i j)
    (hp : PermEquiv S S') : LinEquivConfig A B A' B' := by
  obtain ⟨ρ, π, hperm⟩ := hp
  refine linEquivConfig_of_sameSlack hc hc'
    ⟨σ.symm.trans (ρ.trans σ'), τ.symm.trans (π.trans τ'), fun a b => ?_⟩
  simp only [Equiv.trans_apply]
  rw [hS', hperm, ← hS, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Remark3

/-! ## Section 12: Homogenized-cone ambient dimension witness (Lemma 5 erratum) -/

section DimWitness

/-- **Ambient dimension of the homogenized cone (Lemma 5 alternative proof `[FMP18-E3]`).**
The alternative proof of Lemma 5 embeds a full-dimensional 2-level `d`-polytope `P` into a
pointed full-dimensional cone `K = cone(homogPts V)` in `ℚ^{ι ⊕ Unit}` of dimension `d + 1`
(not `d`, correcting the typo `x ∈ ℝ^d` in the published remark): `span(homogPts V) = ⊤` has
`finrank = d + 1 > d`, and in particular for the 1-polytope `P = [0, 1] ⊆ ℚ^1` the
homogenized cone contains two linearly independent vectors `homogPt 0 = (0, -1)` and
`homogPt 1 = (1, -1)`, so it cannot lie in a `1`-dimensional space. -/
theorem lemma5_homogCone_finrank_and_witness {ι : Type*} [Fintype ι] {H : Set ((ι → ℚ) × ℚ)}
    {V P : Set (ι → ℚ)} (h : IsMaxTwoLevelPair H V P) (hfd : FullDim P) :
    Module.finrank ℚ (Submodule.span ℚ (homogPts V)) = Fintype.card ι + 1 ∧
      ∃ (v₀ v₁ : Fin 1 → ℚ), LinearIndependent ℚ ![homogPt v₀, homogPt v₁] := by
  refine ⟨?_, fun _ => 0, fun _ => 1, ?_⟩
  · rw [h.span_homogPts hfd, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_unit]
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrFun hc (Sum.inl 0)
    have h2 := congrFun hc (Sum.inr ())
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      Pi.add_apply, Pi.zero_apply, smul_eq_mul, homogPt, Sum.elim_inl, Sum.elim_inr] at h1 h2
    fin_cases i <;> dsimp <;> linarith

end DimWitness

end PNP.FMP18TwoLevelConfigAndSimplicialCore
