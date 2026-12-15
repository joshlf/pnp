/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.RationalPolyhedronBitSizeCore
import PNP.PY84PolytopeFacetsAndCriticalityCore

/-!
# Binary Cyclic Transversal Polytopes: Core Theory, Symmetries, & Facets

This module formalizes the foundational definitions, symmetries, lifted odd-set (LOS)
inequalities, Jeroslow parity characterization, and complete facet classification of full binary
cyclic transversal polytopes from:

- **Timo Frede, Volker Kaibel, & Matthias Merkert**, *"Binary Cyclic Transversal Polytopes"*,
  `arXiv:2404.06088v1` (2024) / *SIAM J. Discrete Math.* (2025), `doi:10.1137/24m1652027`
  (Sections 1, 2, and 4).

## Contents

1. **Block Configurations, Transversal Polytopes, & Cyclic Transversal Polytopes (§1–§2):**
   - `F2Vec d` (`Fin d → ZMod 2`), `BlockConfig d n`, `BlockConfig.size`, `BlockConfig.ambientSpan`,
     `BlockConfig.rank`, `CT B`, `TP B`, `CTP B`, and `Fin`-coordinate embeddings `tpFin`, `ctpFin`
     bridged to `PNP.RationalPolyhedronBitSizeCore` (`IsIntegerPolyhedron`, `IsRationalPolyhedron`,
     and `vertexSize` bounds).
   - H-description of `TP B` (Remark 1.2), binary subspace polytopes `BSP M` and parity polytopes
     `EVEN n` (Example 1.3), length-`2` simplex characterization (Example 2.1, Remark 2.2),
     Cartesian products (Example 2.3), and hypercubes (Example 2.4).
2. **Full CTPs, Coordinate Restrictions, Linear Pushforwards, & `σ`-Shifts (§2):**
   - `fullBlockConfig d n`, `CTP(1, n) ≃aff EVEN(n)`, `L^B` and `π^B` face isomorphism
     (Remark 2.7), `φ`-induced maps `Φ`, inequality lifting (Remark 2.9), injective
     isomorphisms onto faces of `CTP(r, n)` (Remark 2.10), and `σ`-shifts `Σ` (Remark 2.12).
3. **Odd-Set Inequalities, Lifted Odd-Set Inequalities, & Full Facet Characterization (§4):**
   - `(OS)` and `(LOS)` validity, coordinate-axis characterization (Proposition 4.2), inline `ℚ`
     proof of Jeroslow's `EVEN(n)` / `CTP(1, n)` H-description and facets (Remark 4.1), shift
     covariance of faces (Remark 4.3), and Theorem 4.4 (1)–(4) with Claim 4.4a.
   - Explicit `(d = 1, n = 3)` nonnegativity non-facet guard (`not_isFacet_nonneg_one_three`) and
     `PNP.PY84DPFacets.IsFullDim` / `IsFacet` bridges on full-dimensional reduced coordinates.
-/

set_option autoImplicit false

namespace PNP.FredeKM24CyclicTransversalCore

open scoped BigOperators Matrix Pointwise
open PNP.RationalPolyhedronBitSizeCore
open PNP.PY84DPFacets

/-! ## Section 1: Binary Vector Spaces, Block Configurations, & Polytopes -/

/-- Binary vector space `𝔽₂^d` represented as `Fin d → ZMod 2`. -/
abbrev F2Vec (d : ℕ) : Type := Fin d → ZMod 2

/-- Every vector in `𝔽₂^d` adds with itself to zero. -/
@[simp] theorem f2_add_self {d : ℕ} (u : F2Vec d) : u + u = 0 := by
  ext k
  change u k + u k = 0
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul]

/-- Negation equals identity in `𝔽₂^d`. -/
@[simp] theorem f2_neg_eq_self {d : ℕ} (u : F2Vec d) : -u = u :=
  neg_eq_iff_add_eq_zero.mpr (f2_add_self u)

/-- Subtraction equals addition in `𝔽₂^d`. -/
theorem f2_sub_eq_add {d : ℕ} (u v : F2Vec d) : u - v = u + v := by
  rw [sub_eq_add_neg, f2_neg_eq_self]

/-- Dichotomy of elements in `ZMod 2`: every element is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases z with ⟨v, hv⟩
  match v, hv with
  | 0, _ => left; rfl
  | 1, _ => right; rfl

/-- Standard `𝔽₂`-dot product on `𝔽₂^d`. -/
def f2Dot {d : ℕ} (η ω : F2Vec d) : ZMod 2 := ∑ k : Fin d, η k * ω k

/-- `f2Dot η` as an `𝔽₂`-linear form `𝔽₂^d →ₗ[ZMod 2] ZMod 2`. -/
def f2DotLin {d : ℕ} (η : F2Vec d) : F2Vec d →ₗ[ZMod 2] ZMod 2 where
  toFun := f2Dot η
  map_add' u v := by
    simp only [f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [f2Dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- Standard basis vector `e_k` in `𝔽₂^d`. -/
def f2Unit {d : ℕ} (k : Fin d) : F2Vec d := Pi.single k 1

/-- All-ones vector `𝟙` in `𝔽₂^d`. -/
def f2Ones (d : ℕ) : F2Vec d := fun _ => 1

/-- Cardinality of `𝔽₂^d` equals `2 ^ d`. -/
theorem f2Vec_card (d : ℕ) : Fintype.card (F2Vec d) = 2 ^ d := by
  simp [F2Vec, Fintype.card_pi, ZMod.card]

/-- Dot product with `f2Unit k` extracts the `k`-th coordinate. -/
@[simp] theorem f2Dot_f2Unit {d : ℕ} (k : Fin d) (ω : F2Vec d) :
    f2Dot (f2Unit k) ω = ω k := by
  unfold f2Dot f2Unit
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Symmetry of `f2Dot`. -/
theorem f2Dot_comm {d : ℕ} (u v : F2Vec d) : f2Dot u v = f2Dot v u := by
  unfold f2Dot
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Linearity of `f2Dot` in the second argument. -/
theorem f2Dot_add_right {d : ℕ} (η u v : F2Vec d) :
    f2Dot η (u + v) = f2Dot η u + f2Dot η v :=
  (f2DotLin η).map_add u v

/-- A binary block configuration of length `n` in `𝔽₂^d`, assigning a non-empty finite subset
`blocks i ⊆ 𝔽₂^d` to each block index `i : Fin n`. -/
@[ext] structure BlockConfig (d n : ℕ) where
  -- Non-empty subset of `𝔽₂^d` for each block index.
  blocks : Fin n → Finset (F2Vec d)
  -- Non-emptiness witness for every block.
  nonempty : ∀ i, (blocks i).Nonempty

/-- Total size `∑ i, |B(i)|` of a block configuration. -/
def BlockConfig.size {d n : ℕ} (B : BlockConfig d n) : ℕ :=
  ∑ i : Fin n, (B.blocks i).card

/-- Linear subspace of `𝔽₂^d` spanned by the union of all blocks of `B`. -/
def BlockConfig.ambientSpan {d n : ℕ} (B : BlockConfig d n) : Submodule (ZMod 2) (F2Vec d) :=
  Submodule.span (ZMod 2) {ω : F2Vec d | ∃ i : Fin n, ω ∈ B.blocks i}

/-- Rank of `B`, defined as `dim(span(B))`. -/
noncomputable def BlockConfig.rank {d n : ℕ} (B : BlockConfig d n) : ℕ :=
  Module.finrank (ZMod 2) B.ambientSpan

/-- Predicate asserting that `ξ : Fin n → 𝔽₂^d` is a transversal of `B`. -/
def BlockConfig.IsTransversal {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d) : Prop :=
  ∀ i : Fin n, ξ i ∈ B.blocks i

/-- Predicate asserting that `σ : Fin n → 𝔽₂^d` sums to `0`. -/
def IsCyclic {d n : ℕ} (σ : Fin n → F2Vec d) : Prop :=
  (∑ i : Fin n, σ i) = 0

instance {d n : ℕ} (σ : Fin n → F2Vec d) : Decidable (IsCyclic σ) :=
  inferInstanceAs (Decidable ((∑ i : Fin n, σ i) = 0))

/-- Predicate asserting that `ξ` is a cyclic transversal of `B`. -/
def BlockConfig.IsCyclicTransversal {d n : ℕ} (B : BlockConfig d n)
    (ξ : Fin n → F2Vec d) : Prop :=
  B.IsTransversal ξ ∧ IsCyclic ξ

/-- Finite set of all transversals of `B`. -/
def allTransversals {d n : ℕ} (B : BlockConfig d n) : Finset (Fin n → F2Vec d) :=
  Fintype.piFinset B.blocks

/-- Membership in `allTransversals B` coincides with `B.IsTransversal`. -/
@[simp] theorem mem_allTransversals_iff {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d) :
    ξ ∈ allTransversals B ↔ B.IsTransversal ξ := by
  simp [allTransversals, BlockConfig.IsTransversal]

/-- Finite set of all cyclic transversals of `B`. -/
def ctFinset {d n : ℕ} (B : BlockConfig d n) : Finset (Fin n → F2Vec d) :=
  (allTransversals B).filter (fun ξ => decide (IsCyclic ξ))

/-- Membership in `ctFinset B` coincides with `B.IsCyclicTransversal`. -/
@[simp] theorem mem_ctFinset_iff {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d) :
    ξ ∈ ctFinset B ↔ B.IsCyclicTransversal ξ := by
  simp [ctFinset, BlockConfig.IsCyclicTransversal]

/-- Set `CT(B)` of all cyclic transversals of `B`. -/
def CT {d n : ℕ} (B : BlockConfig d n) : Set (Fin n → F2Vec d) :=
  {ξ | B.IsCyclicTransversal ξ}

/-- Coordinate index type `(i, ω)` with `ω ∈ B(i)` for `ℚ^B`. -/
abbrev BCoord {d n : ℕ} (B : BlockConfig d n) : Type :=
  (i : Fin n) × {ω : F2Vec d // ω ∈ B.blocks i}

/-- Ambient rational vector space `ℚ^B` indexed by `BCoord B`. -/
abbrev BVec {d n : ℕ} (B : BlockConfig d n) : Type :=
  BCoord B → ℚ

/-- Total evaluation helper extending `x : BVec B` by `0` outside `B.blocks i`. -/
def bEval {d n : ℕ} (B : BlockConfig d n) (x : BVec B) (i : Fin n) (ω : F2Vec d) : ℚ :=
  if h : ω ∈ B.blocks i then x ⟨i, ⟨ω, h⟩⟩ else 0

/-- Simplification of `bEval` on a valid block element. -/
@[simp] theorem bEval_mem {d n : ℕ} (B : BlockConfig d n) (x : BVec B) (i : Fin n)
    {ω : F2Vec d} (h : ω ∈ B.blocks i) : bEval B x i ω = x ⟨i, ⟨ω, h⟩⟩ := by
  simp [bEval, h]

/-- Simplification of `bEval` outside `B.blocks i`. -/
@[simp] theorem bEval_not_mem {d n : ℕ} (B : BlockConfig d n) (x : BVec B) (i : Fin n)
    {ω : F2Vec d} (h : ω ∉ B.blocks i) : bEval B x i ω = 0 := by
  simp [bEval, h]

/-- Cardinality of `BCoord B` equals `B.size`. -/
theorem card_bCoord {d n : ℕ} (B : BlockConfig d n) :
    Fintype.card (BCoord B) = B.size := by
  simp [BCoord, BlockConfig.size, Fintype.card_sigma, Fintype.card_coe]

/-- Canonical linear equivalence `BVec B ≃ₗ[ℚ] (Fin B.size → ℚ)`. -/
noncomputable def toFinVec {d n : ℕ} (B : BlockConfig d n) : BVec B ≃ₗ[ℚ] (Fin B.size → ℚ) where
  toFun x c := x ((Fintype.equivFinOfCardEq (card_bCoord B)).symm c)
  invFun y b := y (Fintype.equivFinOfCardEq (card_bCoord B) b)
  left_inv x := by ext b; simp
  right_inv y := by ext c; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise formula for `toFinVec B`. -/
@[simp] theorem toFinVec_apply {d n : ℕ} (B : BlockConfig d n) (x : BVec B) (c : Fin B.size) :
    toFinVec B x c = x ((Fintype.equivFinOfCardEq (card_bCoord B)).symm c) := rfl

/-- Incidence vector `χ(ξ) ∈ ℚ^B` of a tuple `ξ : Fin n → 𝔽₂^d`. -/
def incidenceVec {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d) : BVec B :=
  fun c => if ξ c.1 = c.2.1 then 1 else 0

/-- Transversal polytope `TP(B) ⊆ ℚ^B`, the convex hull of incidence vectors of all
transversals of `B`. -/
def TP {d n : ℕ} (B : BlockConfig d n) : Set (BVec B) :=
  convexHull ℚ (incidenceVec B '' {ξ | B.IsTransversal ξ})

/-- Cyclic transversal polytope `CTP(B) ⊆ ℚ^B`, the convex hull of incidence vectors of
all cyclic transversals of `B`. -/
def CTP {d n : ℕ} (B : BlockConfig d n) : Set (BVec B) :=
  convexHull ℚ (incidenceVec B '' CT B)

/-- `TP(B)` embedded in `Fin B.size → ℚ`. -/
noncomputable def tpFin {d n : ℕ} (B : BlockConfig d n) : Set (Fin B.size → ℚ) :=
  toFinVec B '' TP B

/-- `CTP(B)` embedded in `Fin B.size → ℚ`. -/
noncomputable def ctpFin {d n : ℕ} (B : BlockConfig d n) : Set (Fin B.size → ℚ) :=
  toFinVec B '' CTP B

/-- Every cyclic transversal polytope is a subset of its transversal polytope. -/
theorem ctp_subset_tp {d n : ℕ} (B : BlockConfig d n) : CTP B ⊆ TP B :=
  convexHull_mono (Set.image_mono fun _ h => h.1)

/-- Affine isomorphism predicate between subsets `P ⊆ E` and `Q ⊆ F` over `ℚ`: two inverse
affine maps restricting to mutually inverse bijections between `P` and `Q`. -/
def AffIso {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
    (P : Set E) (Q : Set F) : Prop :=
  ∃ (f : E →ᵃ[ℚ] F) (g : F →ᵃ[ℚ] E),
    (∀ x ∈ P, f x ∈ Q ∧ g (f x) = x) ∧ (∀ y ∈ Q, g y ∈ P ∧ f (g y) = y)

/-- Reflexivity of `AffIso`. -/
theorem AffIso.refl {E : Type*} [AddCommGroup E] [Module ℚ E] (P : Set E) : AffIso P P :=
  ⟨AffineMap.id ℚ E, AffineMap.id ℚ E, fun _ hx => ⟨hx, rfl⟩, fun _ hy => ⟨hy, rfl⟩⟩

/-- Symmetry of `AffIso`. -/
theorem AffIso.symm {E F : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] {P : Set E} {Q : Set F} (h : AffIso P Q) : AffIso Q P := by
  rcases h with ⟨f, g, h1, h2⟩
  exact ⟨g, f, h2, h1⟩

/-- Transitivity of `AffIso`. -/
theorem AffIso.trans {E F G : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]
    {P : Set E} {Q : Set F} {R : Set G} (h1 : AffIso P Q) (h2 : AffIso Q R) : AffIso P R := by
  rcases h1 with ⟨f1, g1, hf1, hg1⟩
  rcases h2 with ⟨f2, g2, hf2, hg2⟩
  refine ⟨f2.comp f1, g1.comp g2, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨hfx, hgfx⟩ := hf1 x hx
    obtain ⟨hf2x, hg2x⟩ := hf2 (f1 x) hfx
    exact ⟨hf2x, by simp [hg2x, hgfx]⟩
  · obtain ⟨hgz, hfgz⟩ := hg2 z hz
    obtain ⟨hg1z, hf1z⟩ := hg1 (g2 z) hgz
    exact ⟨hg1z, by simp [hf1z, hfgz]⟩

/-- Helper: fixed-point set of an affine endomorphism is convex. -/
private theorem convex_affine_fixed {A : Type*} [AddCommGroup A] [Module ℚ A]
    (h : A →ᵃ[ℚ] A) : Convex ℚ {z : A | h z = z} := by
  intro u hu v hv a b _ _ hab
  have huv : a • u + b • v = a • (u - v) +ᵥ v := by
    rw [vadd_eq_add, smul_sub]
    have hbv : b • v = (1 - a) • v := by rw [← hab]; ring_nf
    rw [hbv, sub_smul, one_smul]
    abel
  have hlin : h.linear (u - v) = u - v := by
    rw [← vsub_eq_sub u v, AffineMap.linearMap_vsub, show h u = u from hu,
      show h v = v from hv, vsub_eq_sub]
  change h (a • u + b • v) = a • u + b • v
  rw [huv, AffineMap.map_vadd, LinearMap.map_smul, hlin, show h v = v from hv, ← huv]

/-- Affine map `f` induces an affine isomorphism on `convexHull ℚ` when `f` and `g` are
inverse on the generating sets `S` and `T`. -/
theorem affIso_convexHull_of_gens {E F : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] {S : Set E} {T : Set F}
    (f : E →ᵃ[ℚ] F) (g : F →ᵃ[ℚ] E)
    (h1 : ∀ x ∈ S, f x ∈ T ∧ g (f x) = x) (h2 : ∀ y ∈ T, g y ∈ S ∧ f (g y) = y) :
    AffIso (convexHull ℚ S) (convexHull ℚ T) := by
  refine ⟨f, g, fun x hx => ?_, fun y hy => ?_⟩
  · refine ⟨?_, ?_⟩
    · have hsub : f '' convexHull ℚ S ⊆ convexHull ℚ T := by
        rw [AffineMap.image_convexHull]
        exact convexHull_mono (Set.image_subset_iff.mpr fun u hu => (h1 u hu).1)
      exact hsub ⟨x, hx, rfl⟩
    · exact convexHull_min (fun z hz => (h1 z hz).2) (convex_affine_fixed (g.comp f)) hx
  · refine ⟨?_, ?_⟩
    · have hsub : g '' convexHull ℚ T ⊆ convexHull ℚ S := by
        rw [AffineMap.image_convexHull]
        exact convexHull_mono (Set.image_subset_iff.mpr fun u hu => (h2 u hu).1)
      exact hsub ⟨y, hy, rfl⟩
    · exact convexHull_min (fun z hz => (h2 z hz).2) (convex_affine_fixed (f.comp g)) hy

/-- Projection extension predicate: `Q ⊆ F` maps surjectively onto `P ⊆ E` via an affine
map `π : F →ᵃ[ℚ] E`. -/
def IsProjExt {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
    (P : Set E) (Q : Set F) : Prop :=
  ∃ π : F →ᵃ[ℚ] E, π '' Q = P

/-- An affine isomorphism induces a projection extension in particular. -/
theorem AffIso.isProjExt {E F : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] {P : Set E} {Q : Set F} (h : AffIso P Q) :
    IsProjExt P Q := by
  rcases h with ⟨f, g, h1, h2⟩
  refine ⟨g, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (h2 y hy).1
  · intro hx; exact ⟨f x, (h1 x hx).1, (h1 x hx).2⟩

/-- Composition of projection extensions. -/
theorem IsProjExt.trans {E F G : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]
    {P : Set E} {Q : Set F} {R : Set G} (h1 : IsProjExt P Q) (h2 : IsProjExt Q R) :
    IsProjExt P R := by
  rcases h1 with ⟨π1, hπ1⟩
  rcases h2 with ⟨π2, hπ2⟩
  refine ⟨π1.comp π2, ?_⟩
  rw [AffineMap.coe_comp, Set.image_comp, hπ2, hπ1]

/-! ### H-Description of `TP(B)` (Remark 1.2) and Bit-Size Bridge -/

/-- For any transversal `ξ` of `B`, its incidence vector satisfies nonnegativity and the
transversal equations `∑_{ω ∈ B(i)} x^i_ω = 1`. -/
theorem incidenceVec_nonneg_and_sum_eq_one {d n : ℕ} (B : BlockConfig d n)
    {ξ : Fin n → F2Vec d} (hξ : B.IsTransversal ξ) :
    (∀ c : BCoord B, 0 ≤ incidenceVec B ξ c) ∧
      (∀ i : Fin n, ∑ ω ∈ B.blocks i, bEval B (incidenceVec B ξ) i ω = 1) := by
  refine ⟨fun c => by unfold incidenceVec; split_ifs <;> norm_num, fun i => ?_⟩
  rw [Finset.sum_eq_single (ξ i)]
  · simp [incidenceVec, hξ i]
  · intro ω _ hne
    by_cases hmem : ω ∈ B.blocks i
    · simp [incidenceVec, hmem, Ne.symm hne]
    · simp [hmem]
  · intro hnot
    exact absurd (hξ i) hnot

/-- Product-distribution identity: expanding `∏ i, ∑ ω ∈ B(i), f i ω` over `allTransversals B`. -/
theorem prod_sum_eq_sum_allTransversals {d n : ℕ} (B : BlockConfig d n)
    (f : Fin n → F2Vec d → ℚ) :
    (∏ i : Fin n, ∑ ω ∈ B.blocks i, f i ω) =
      ∑ ξ ∈ allTransversals B, ∏ i : Fin n, f i (ξ i) := by
  simpa [allTransversals] using (Finset.prod_univ_sum (t := B.blocks) (f := f))

/-- **Remark 1.2 (H-description of `TP(B)`):** The transversal polytope `TP(B)` equals the
solution set of nonnegativity constraints `x^i_ω ≥ 0` and transversal equations
`∑_{ω ∈ B(i)} x^i_ω = 1`. -/
theorem tp_eq_hrep {d n : ℕ} (B : BlockConfig d n) :
    TP B = {x : BVec B | (∀ c : BCoord B, 0 ≤ x c) ∧
      ∀ i : Fin n, ∑ ω ∈ B.blocks i, bEval B x i ω = 1} := by
  ext x
  constructor
  · intro hx
    refine convexHull_min ?_ ?_ hx
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact incidenceVec_nonneg_and_sum_eq_one B hξ
    · intro u hu v hv a b ha hb hab
      refine ⟨fun c => add_nonneg (mul_nonneg ha (hu.1 c)) (mul_nonneg hb (hv.1 c)), fun i => ?_⟩
      have hev : ∀ ω ∈ B.blocks i,
          bEval B (a • u + b • v) i ω = a * bEval B u i ω + b * bEval B v i ω := fun ω h => by
        simp [h]
      rw [Finset.sum_congr rfl hev, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hu.2 i, hv.2 i, mul_one, mul_one, hab]
  · rintro ⟨hx0, hx1⟩
    let w : (Fin n → F2Vec d) → ℚ := fun ξ => ∏ i : Fin n, bEval B x i (ξ i)
    have hw_nonneg : ∀ ξ ∈ allTransversals B, 0 ≤ w ξ := fun ξ hξ =>
      Finset.prod_nonneg fun i _ => by
        have hm : ξ i ∈ B.blocks i := (mem_allTransversals_iff B ξ).mp hξ i
        simpa [hm] using hx0 ⟨i, ⟨ξ i, hm⟩⟩
    have hw_sum : ∑ ξ ∈ allTransversals B, w ξ = 1 := by
      change ∑ ξ ∈ allTransversals B, ∏ i : Fin n, bEval B x i (ξ i) = 1
      rw [← prod_sum_eq_sum_allTransversals B (bEval B x)]
      exact Finset.prod_eq_one fun i _ => hx1 i
    have hcenter : (allTransversals B).centerMass w (incidenceVec B) = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext ⟨i0, ⟨ω0, hω0⟩⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      let g : Fin n → F2Vec d → ℚ := fun i ω =>
        if i = i0 then (if ω = ω0 then bEval B x i ω else 0) else bEval B x i ω
      have hterm : ∀ ξ ∈ allTransversals B,
          w ξ * incidenceVec B ξ ⟨i0, ⟨ω0, hω0⟩⟩ = ∏ i : Fin n, g i (ξ i) := fun ξ _ => by
        have hfac : w ξ = bEval B x i0 (ξ i0) *
            ∏ i ∈ Finset.univ.erase i0, bEval B x i (ξ i) := by
          unfold w
          rw [← Finset.mul_prod_erase Finset.univ (fun i => bEval B x i (ξ i)) (Finset.mem_univ i0)]
        have hfacg : (∏ i : Fin n, g i (ξ i)) = g i0 (ξ i0) *
            ∏ i ∈ Finset.univ.erase i0, g i (ξ i) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (ξ i)) (Finset.mem_univ i0)]
        have hrest : (∏ i ∈ Finset.univ.erase i0, g i (ξ i)) =
            ∏ i ∈ Finset.univ.erase i0, bEval B x i (ξ i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [g, hne]
        rw [hfac, hfacg, hrest]
        by_cases hxi : ξ i0 = ω0
        · simp [g, incidenceVec, hxi]
        · simp [g, incidenceVec, hxi]
      rw [Finset.sum_congr rfl hterm, ← prod_sum_eq_sum_allTransversals B g]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ ω ∈ B.blocks i, g i ω)
        (Finset.mem_univ i0)]
      have h0 : ∑ ω ∈ B.blocks i0, g i0 ω = x ⟨i0, ⟨ω0, hω0⟩⟩ := by
        rw [Finset.sum_eq_single ω0]
        · simp [g, hω0]
        · intro ω _ hne; simp [g, hne]
        · intro hnot; exact absurd hω0 hnot
      have h1 : (∏ i ∈ Finset.univ.erase i0, ∑ ω ∈ B.blocks i, g i ω) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hcon : ∀ ω ∈ B.blocks i, g i ω = bEval B x i ω := fun ω _ => by simp [g, hne]
        rw [Finset.sum_congr rfl hcon, hx1 i]
      rw [h0, h1, mul_one]
    rw [← hcenter]
    exact Finset.centerMass_mem_convexHull _ hw_nonneg (by rw [hw_sum]; norm_num)
      fun ξ hξ => Set.mem_image_of_mem _ ((mem_allTransversals_iff B ξ).mp hξ)

/-- Every `x ∈ TP B` is nonnegative on every coordinate. -/
theorem tp_nonneg {d n : ℕ} {B : BlockConfig d n} {x : BVec B} (hx : x ∈ TP B)
    (c : BCoord B) : 0 ≤ x c := by
  rw [tp_eq_hrep] at hx
  exact hx.1 c

/-- Every `x ∈ TP B` satisfies every transversal equation `∑_{ω ∈ B(i)} x^i_ω = 1`. -/
theorem tp_sum_eq_one {d n : ℕ} {B : BlockConfig d n} {x : BVec B} (hx : x ∈ TP B)
    (i : Fin n) : ∑ ω ∈ B.blocks i, bEval B x i ω = 1 := by
  rw [tp_eq_hrep] at hx
  exact hx.2 i

/-- `ctpFin B` equals the convex hull of the finite image of `ctFinset B`. -/
theorem ctpFin_eq_convexHull {d n : ℕ} (B : BlockConfig d n) :
    ctpFin B = convexHull ℚ ((fun ξ => toFinVec B (incidenceVec B ξ)) '' (ctFinset B : Set _)) := by
  have hct : CT B = (ctFinset B : Set (Fin n → F2Vec d)) := by
    ext ξ; simp [CT, mem_ctFinset_iff]
  unfold ctpFin CTP
  change (toFinVec B).toAffineMap '' convexHull ℚ (incidenceVec B '' CT B) = _
  rw [hct, (toFinVec B).toAffineMap.image_convexHull, ← Set.image_comp]
  rfl

/-- Every incidence vector of a block configuration `B` has integer coordinates in `Fin B.size → ℚ`. -/
theorem toFinVec_incidenceVec_mem_integerPoints {d n : ℕ} (B : BlockConfig d n)
    (ξ : Fin n → F2Vec d) :
    toFinVec B (incidenceVec B ξ) ∈ integerPoints B.size := by
  let e := (Fintype.equivFinOfCardEq (card_bCoord B)).symm
  refine ⟨fun c => if ξ (e c).1 = (e c).2.1 then 1 else 0, funext fun c => ?_⟩
  rw [toFinVec_apply]
  unfold incidenceVec
  dsimp only [e]
  split_ifs <;> simp

/-- Explicit finite integer V-representation of `ctpFin B` via `ctFinset B`. -/
private theorem ctpFin_finite_vrep {d n : ℕ} (B : BlockConfig d n) :
    ∃ (k : ℕ) (x : Fin k → Fin B.size → ℚ) (y : Fin 0 → Fin B.size → ℚ),
      convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin B.size → ℚ)) = ctpFin B ∧
      (∀ i, vecBitSize (x i) ≤ 3 * B.size) ∧ (∀ i, x i ∈ integerPoints B.size) := by
  classical
  let xs := (ctFinset B).attach.toList.map fun ξ => toFinVec B (incidenceVec B ξ.1)
  let x : Fin xs.length → Fin B.size → ℚ := fun k => xs.get k
  let y : Fin 0 → Fin B.size → ℚ := Fin.elim0
  have hmem_elem : ∀ k : Fin xs.length, ∃ ξ ∈ ctFinset B, x k = toFinVec B (incidenceVec B ξ) := fun k => by
    have hk := List.get_mem xs k
    simp only [xs, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and, Subtype.exists] at hk
    rcases hk with ⟨ξ, hξ, hEq⟩; exact ⟨ξ, hξ, hEq.symm⟩
  have hrange : Set.range x = (fun ξ => toFinVec B (incidenceVec B ξ)) '' (ctFinset B : Set _) := by
    ext v; constructor
    · rintro ⟨k, rfl⟩; rcases hmem_elem k with ⟨ξ, hξ, hEq⟩; exact ⟨ξ, hξ, hEq.symm⟩
    · rintro ⟨ξ, hξ, rfl⟩
      exact List.mem_iff_get.mp (by
        simp only [xs, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨ξ, hξ, rfl⟩)
  have hy0 : (PointedCone.hull ℚ (Set.range y) : Set (Fin B.size → ℚ)) = {0} := by
    rw [Set.range_eq_empty]; ext z; rw [SetLike.mem_coe, PointedCone.mem_hull_set, Set.mem_singleton_iff]; constructor
    · rintro ⟨fc, hsupp, _, rfl⟩
      simp [show fc = 0 by ext u; by_contra hne; exact hsupp (Finsupp.mem_support_iff.mpr hne)]
    · rintro rfl; exact ⟨0, by simp, fun _ => le_refl 0, by simp⟩
  have hPeq : convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin B.size → ℚ)) = ctpFin B := by
    rw [hy0]; ext z; simp only [Set.mem_add, Set.mem_singleton_iff]; constructor
    · rintro ⟨a, ha, b, rfl, rfl⟩; rw [add_zero]; rwa [hrange, ← ctpFin_eq_convexHull] at ha
    · intro hz; refine ⟨z, ?_, 0, rfl, add_zero z⟩; rwa [hrange, ← ctpFin_eq_convexHull]
  have hx_bit : ∀ k : Fin xs.length, vecBitSize (x k) ≤ 3 * B.size := fun k => by
    rcases hmem_elem k with ⟨ξ, _, hxEq⟩; unfold vecBitSize
    have hcoord : ∀ c : Fin B.size, ratBitSize (x k c) ≤ 2 := fun c => by
      rw [hxEq, toFinVec_apply]; unfold incidenceVec; split_ifs <;> decide
    have hsum : ∑ c : Fin B.size, ratBitSize (x k c) ≤ 2 * B.size :=
      (Finset.sum_le_sum fun c _ => hcoord c).trans (by simp [Nat.mul_comm])
    omega
  exact ⟨xs.length, x, y, hPeq, hx_bit, fun k => by
    rcases hmem_elem k with ⟨ξ, _, hxEq⟩; rw [hxEq]; exact toFinVec_incidenceVec_mem_integerPoints B ξ⟩

/-- Every `ctpFin B` is an integer polyhedron in the sense of `RationalPolyhedronBitSizeCore`. -/
theorem ctpFin_isIntegerPolyhedron {d n : ℕ} (B : BlockConfig d n) :
    IsIntegerPolyhedron (ctpFin B) := by
  rcases ctpFin_finite_vrep B with ⟨k, x, y, hPeq, hx_bit, hx_int⟩
  have hweyl := schrijver_vrep_to_hrep_bitSize_bound x y (3 * B.size) (by omega)
    hx_bit (fun j => j.elim0)
  have hrat : IsRationalPolyhedron (ctpFin B) := by
    rw [← hPeq]
    exact hweyl.1
  refine ⟨hrat, ?_⟩
  have hconv : Convex ℚ (ctpFin B) := by
    rw [ctpFin_eq_convexHull]; exact convex_convexHull ℚ _
  have hsub_pts : Set.range x ⊆ ctpFin B ∩ integerPoints B.size := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, hx_int i⟩
    rw [← hPeq]
    exact Set.mem_add.mpr ⟨x i, subset_convexHull ℚ _ ⟨i, rfl⟩, 0, by simp, add_zero _⟩
  have hP_sub_hull : ctpFin B ⊆ convexHull ℚ (Set.range x) := by
    rw [← hPeq]
    rintro z ⟨a, ha, b, hb, rfl⟩
    have hb0 : b = 0 := by
      have hre : Set.range y = (∅ : Set (Fin B.size → ℚ)) := Set.range_eq_empty _
      rw [SetLike.mem_coe, hre, PointedCone.mem_hull_set] at hb
      rcases hb with ⟨fc, hsupp, _, rfl⟩
      have hf0 : fc = 0 := by
        ext u; by_contra hne; exact hsupp (Finsupp.mem_support_iff.mpr hne)
      simp [hf0]
    simpa [hb0] using ha
  apply le_antisymm
  · exact convexHull_min Set.inter_subset_left hconv
  · exact hP_sub_hull.trans (convexHull_mono hsub_pts)

/-- Every `ctpFin B` is a rational polyhedron (`IsRationalPolyhedron`). -/
theorem ctpFin_isRationalPolyhedron {d n : ℕ} (B : BlockConfig d n) :
    IsRationalPolyhedron (ctpFin B) :=
  (ctpFin_isIntegerPolyhedron B).1

/-- Explicit `vertexSize` upper bound (`≤ 3 * B.size`) for every `ctpFin B`. -/
theorem ctpFin_vertexSize_le {d n : ℕ} (B : BlockConfig d n) :
    vertexSize (ctpFin B) ≤ 3 * B.size := by
  rcases ctpFin_finite_vrep B with ⟨k, x, y, hPeq, hx_bit, hx_int⟩
  exact Nat.sInf_le ⟨by omega, k, 0, x, y, hPeq.symm, hx_bit, fun j => j.elim0,
    fun _ => ⟨hx_int, fun j => j.elim0⟩⟩

/-! ### Examples 1.3, 2.1, 2.3, 2.4 & Remarks 2.2, 2.6, 2.7, 2.9, 2.10, 2.12 -/

/-- Binary subspace polytope `BSP(M) = conv{x ∈ {0,1}^n | M x = 0 ∈ 𝔽₂^d}` (Example 1.3). -/
def binarySubspacePolytope {d n : ℕ} (M : Matrix (Fin d) (Fin n) (ZMod 2)) :
    Set (Fin n → ℚ) :=
  convexHull ℚ {x : Fin n → ℚ | ∃ z : Fin n → ZMod 2,
    M *ᵥ z = 0 ∧ x = fun i => if z i = 1 then 1 else 0}

/-- Parity polytope `EVEN(n)` of `0/1`-vectors of length `n` with an even number of ones. -/
def parityPolytope (n : ℕ) : Set (Fin n → ℚ) :=
  binarySubspacePolytope (Matrix.of fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod 2))

/-- Block configuration associated with matrix `M ∈ 𝔽₂^{d × n}` in Example 1.3:
`B(i) = {0, M_{*, i}}`. -/
def bspBlockConfig {d n : ℕ} (M : Matrix (Fin d) (Fin n) (ZMod 2)) : BlockConfig d n where
  blocks := fun i => {0, fun r => M r i}
  nonempty := fun i => ⟨0, by simp⟩

/-- **Example 1.3:** When matrix `M ∈ 𝔽₂^{d × n}` has no zero column, `BSP(M)` is affinely
isomorphic to `CTP(bspBlockConfig M)`. -/
theorem ex_1_3_bsp_affIso_ctp {d n : ℕ} (M : Matrix (Fin d) (Fin n) (ZMod 2))
    (hcol : ∀ i : Fin n, (fun r => M r i) ≠ 0) :
    AffIso (binarySubspacePolytope M) (CTP (bspBlockConfig M)) := by
  let B := bspBlockConfig M
  let fLin : (Fin n → ℚ) →ₗ[ℚ] BVec B := {
    toFun := fun x c => if c.2.1 = 0 then -x c.1 else x c.1
    map_add' := fun x y => by ext c; simp only [Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun r x => by ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let f : (Fin n → ℚ) →ᵃ[ℚ] BVec B := {
    toFun := fun x c => if c.2.1 = 0 then 1 - x c.1 else x c.1, linear := fLin
    map_vadd' := fun v x => by
      ext c; simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, fLin]; split_ifs <;> ring }
  let gLin : BVec B →ₗ[ℚ] (Fin n → ℚ) := {
    toFun := fun y i => y ⟨i, ⟨fun r => M r i, by simp [B, bspBlockConfig]⟩⟩
    map_add' := fun y z => by ext i; simp, map_smul' := fun r y => by ext i; simp }
  refine affIso_convexHull_of_gens f gLin.toAffineMap ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    let ξ : Fin n → F2Vec d := fun i => if z i = 1 then (fun r => M r i) else 0
    have hξT : B.IsTransversal ξ := fun i => by by_cases hz1 : z i = 1 <;> simp [B, bspBlockConfig, ξ, hz1]
    have hξC : IsCyclic ξ := by
      ext r; simp only [Finset.sum_apply, Pi.zero_apply]
      have hterm : ∀ i : Fin n, ξ i r = M r i * z i := fun i => by
        rcases zmod2_eq_zero_or_one (z i) with h0 | h1 <;>
          simp [ξ, *, show (0 : ZMod 2) ≠ 1 by decide]
      simp_rw [hterm]; simpa [Matrix.mulVec, dotProduct] using congrFun hz r
    refine ⟨⟨ξ, ⟨hξT, hξC⟩, ?_⟩, ?_⟩
    · ext ⟨i, ⟨ω, hω⟩⟩
      have hω' : ω = 0 ∨ ω = fun r => M r i := by simpa [B, bspBlockConfig] using hω
      have hM0 : (fun r => M r i) ≠ 0 := hcol i; have h0M : (0 : F2Vec d) ≠ fun r => M r i := hM0.symm
      rcases hω' with rfl | rfl <;> rcases zmod2_eq_zero_or_one (z i) with hz0 | hz1 <;>
        simp [f, incidenceVec, ξ, *, show (0 : ZMod 2) ≠ 1 by decide]
    · ext i; simp [f, gLin, hcol i]
  · rintro _ ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
    let z : Fin n → ZMod 2 := fun i => if ξ i = 0 then 0 else 1
    have hzM : M *ᵥ z = 0 := by
      ext r
      have hterm : ∀ i : Fin n, M r i * z i = ξ i r := fun i => by
        rcases show ξ i = 0 ∨ ξ i = fun r => M r i by simpa [B, bspBlockConfig] using hξT i with h0 | h1 <;>
          simp [z, *, hcol i]
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]; simp_rw [hterm]
      simpa [Finset.sum_apply] using congrFun hξC r
    refine ⟨⟨z, hzM, ?_⟩, ?_⟩
    · ext i; simp only [gLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec, z]
      rcases show ξ i = 0 ∨ ξ i = fun r => M r i by simpa [B, bspBlockConfig] using hξT i with h0 | h1 <;>
        simp [*, hcol i, (hcol i).symm]
    · ext ⟨i, ⟨ω, hω⟩⟩
      have hω' : ω = 0 ∨ ω = fun r => M r i := by simpa [B, bspBlockConfig] using hω
      have hm : ξ i = 0 ∨ ξ i = fun r => M r i := by simpa [B, bspBlockConfig] using hξT i
      have hM0 : (fun r => M r i) ≠ 0 := hcol i; have h0M : (0 : F2Vec d) ≠ fun r => M r i := hM0.symm
      simp only [f, gLin, AffineMap.coe_mk, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec]
      rcases hω' with rfl | rfl <;> rcases hm with h0 | h1 <;> simp [*]

/-- Standard `(k - 1)`-simplex `Δ_{k-1} = conv {e_0, ..., e_{k-1}} ⊆ ℚ^k`. -/
def stdSimplex (k : ℕ) : Set (Fin k → ℚ) :=
  convexHull ℚ (Set.range fun j : Fin k => Pi.single j (1 : ℚ))

/-- **Example 2.1 & Remark 2.2:** Every block configuration `B` of length `2` has `CTP(B)`
affinely isomorphic to the `(|B(0) ∩ B(1)| - 1)`-dimensional simplex `stdSimplex |B(0) ∩ B(1)|`. -/
theorem ex_2_1_length_two_simplex {d : ℕ} (B : BlockConfig d 2) :
    AffIso (CTP B) (stdSimplex (B.blocks 0 ∩ B.blocks 1).card) := by
  classical
  let I : Finset (F2Vec d) := B.blocks 0 ∩ B.blocks 1
  let e : I ≃ Fin I.card := (Fintype.equivFin I).trans (finCongr (Fintype.card_coe I))
  let fLin : BVec B →ₗ[ℚ] (Fin I.card → ℚ) := {
    toFun := fun y j => y ⟨0, ⟨(e.symm j).1, (Finset.mem_inter.mp (e.symm j).2).1⟩⟩
    map_add' := fun y z => by ext j; simp
    map_smul' := fun r y => by ext j; simp
  }
  let gLin : (Fin I.card → ℚ) →ₗ[ℚ] BVec B := {
    toFun := fun z c => if h : c.2.1 ∈ I then z (e ⟨c.2.1, h⟩) else 0
    map_add' := fun u v => by ext c; simp only [Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun r u => by
      ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
  }
  refine affIso_convexHull_of_gens fLin.toAffineMap gLin.toAffineMap ?_ ?_
  · rintro _ ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
    have h01 : ξ 0 = ξ 1 := by
      have hs : ξ 0 + ξ 1 = 0 := by simpa [IsCyclic, Fin.sum_univ_two] using hξC
      rw [← zero_add (ξ 1), ← f2_add_self (ξ 0), add_assoc, hs, add_zero]
    have hm0 : ξ 0 ∈ I := Finset.mem_inter.mpr ⟨hξT 0, h01 ▸ hξT 1⟩
    let j0 : Fin I.card := e ⟨ξ 0, hm0⟩
    refine ⟨⟨j0, funext fun j => ?_⟩, ?_⟩
    · simp only [fLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec, Pi.single_apply]
      by_cases hjj : j0 = j
      · subst hjj; simp [j0]
      · have hne : ξ 0 ≠ (e.symm j).1 := fun h => hjj (by
          apply e.symm.injective; dsimp only [j0]; rw [Equiv.symm_apply_apply]; exact Subtype.ext h)
        simp [hne, Ne.symm hjj]
    · ext ⟨i, ⟨ω, hω⟩⟩
      simp only [fLin, gLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec]
      fin_cases i <;> by_cases hm : ω ∈ I
      · by_cases hEq : ξ 0 = ω <;> simp [hm, Equiv.symm_apply_apply, hEq]
      · simp [hm, show ξ 0 ≠ ω from fun h => hm (h ▸ hm0)]
      · by_cases hEq : ξ 1 = ω <;> simp [hm, Equiv.symm_apply_apply, hEq, h01]
      · simp [hm, show ξ 1 ≠ ω from fun h => hm (h ▸ h01 ▸ hm0)]
  · rintro _ ⟨j, rfl⟩
    let ω0 : F2Vec d := (e.symm j).1
    have hω0I : ω0 ∈ I := (e.symm j).2
    let ξ : Fin 2 → F2Vec d := fun _ => ω0
    have hξT : B.IsTransversal ξ := fun i => by fin_cases i <;> [exact (Finset.mem_inter.mp hω0I).1;
      exact (Finset.mem_inter.mp hω0I).2]
    have hξC : IsCyclic ξ := by change (∑ i : Fin 2, ξ i) = 0; rw [Fin.sum_univ_two]; exact f2_add_self ω0
    refine ⟨⟨ξ, ⟨hξT, hξC⟩, ?_⟩, ?_⟩
    · ext ⟨i, ⟨ω, hω⟩⟩
      simp only [gLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec, Pi.single_apply]
      by_cases hm : ω ∈ I
      · simp only [hm, ↓reduceDIte]
        by_cases hEq : ω = ω0
        · subst hEq; simp [ξ, show e ⟨ω0, hm⟩ = j from by simp [ω0]]
        · have he : e ⟨ω, hm⟩ ≠ j := fun h => hEq (by simpa [ω0] using congrArg (fun x => (e.symm x).1) h)
          simp [ξ, Ne.symm hEq, he]
      · simp [hm, show ξ i ≠ ω from fun h => hm (h ▸ hω0I)]
    · ext j'; simp [fLin, gLin, (e.symm j').2]

/-- Embed `F2Vec d1` into `F2Vec (d1 + d2)` with zeros in the last `d2` coordinates. -/
def padLeft {d1 d2 : ℕ} (ω : F2Vec d1) : F2Vec (d1 + d2) :=
  fun k => if h : k.val < d1 then ω ⟨k.val, h⟩ else 0

/-- Embed `F2Vec d2` into `F2Vec (d1 + d2)` with zeros in the first `d1` coordinates. -/
def padRight {d1 d2 : ℕ} (ω : F2Vec d2) : F2Vec (d1 + d2) :=
  fun k => if h : k.val < d1 then 0 else ω ⟨k.val - d1, by omega⟩

/-- Injectivity of `padLeft`. -/
theorem padLeft_injective (d1 d2 : ℕ) : Function.Injective (@padLeft d1 d2) := by
  intro u v h
  ext k
  have hk := congrFun h ⟨k.val, by omega⟩
  simpa [padLeft, k.isLt] using hk

/-- Injectivity of `padRight`. -/
theorem padRight_injective (d1 d2 : ℕ) : Function.Injective (@padRight d1 d2) := by
  intro u v h
  ext k
  have hk := congrFun h ⟨d1 + k.val, by omega⟩
  have hnot : ¬ (d1 + k.val < d1) := by omega
  simpa [padRight, hnot] using hk

/-- Product block configuration `B1 × B2` in `𝔽₂^{d1 + d2}` of length `n1 + n2` (Example 2.3). -/
def BlockConfig.prod {d1 n1 d2 n2 : ℕ} (B1 : BlockConfig d1 n1) (B2 : BlockConfig d2 n2) :
    BlockConfig (d1 + d2) (n1 + n2) where
  blocks := fun i =>
    if h : i.val < n1 then (B1.blocks ⟨i.val, h⟩).image padLeft
    else (B2.blocks ⟨i.val - n1, by omega⟩).image padRight
  nonempty := fun i => by
    split_ifs with h
    · obtain ⟨ω, hω⟩ := B1.nonempty ⟨i.val, h⟩
      exact ⟨padLeft ω, Finset.mem_image_of_mem _ hω⟩
    · obtain ⟨ω, hω⟩ := B2.nonempty ⟨i.val - n1, by omega⟩
      exact ⟨padRight ω, Finset.mem_image_of_mem _ hω⟩

/-- Helper: `convexHull ℚ (S ×ˢ T) = convexHull ℚ S ×ˢ convexHull ℚ T`. -/
theorem convexHull_prod_eq {E F : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] (S : Set E) (T : Set F) :
    convexHull ℚ (S ×ˢ T) = convexHull ℚ S ×ˢ convexHull ℚ T := by
  apply le_antisymm
  · refine convexHull_min ?_ ((convex_convexHull ℚ S).prod (convex_convexHull ℚ T))
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    exact ⟨subset_convexHull ℚ S hu, subset_convexHull ℚ T hv⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have h1 : ∀ u ∈ S, ∀ v ∈ convexHull ℚ T, (u, v) ∈ convexHull ℚ (S ×ˢ T) := fun u hu v hv => by
      refine (convexHull_min (s := T) (t := {w | (u, w) ∈ convexHull ℚ (S ×ˢ T)}) ?_ ?_) hv
      · intro w hw; exact subset_convexHull ℚ (S ×ˢ T) ⟨hu, hw⟩
      · intro w1 hw1 w2 hw2 a b ha hb hab
        have hcomb : (u, a • w1 + b • w2) = a • (u, w1) + b • (u, w2) := by
          ext <;> simp [← add_smul, hab]
        change (u, a • w1 + b • w2) ∈ convexHull ℚ (S ×ˢ T)
        rw [hcomb]
        exact (convex_convexHull ℚ (S ×ˢ T)) hw1 hw2 ha hb hab
    refine (convexHull_min (s := S) (t := {u | (u, y) ∈ convexHull ℚ (S ×ˢ T)}) ?_ ?_) hx
    · intro u hu; exact h1 u hu y hy
    · intro u1 hu1 u2 hu2 a b ha hb hab
      have hcomb : (a • u1 + b • u2, y) = a • (u1, y) + b • (u2, y) := by
        ext <;> simp [← add_smul, hab]
      change (a • u1 + b • u2, y) ∈ convexHull ℚ (S ×ˢ T)
      rw [hcomb]
      exact (convex_convexHull ℚ (S ×ˢ T)) hu1 hu2 ha hb hab

/-- **Example 2.3:** `CTP(B1.prod B2)` is affinely isomorphic to `CTP B1 ×ˢ CTP B2`. -/
theorem ex_2_3_prod_affIso {d1 n1 d2 n2 : ℕ} (B1 : BlockConfig d1 n1) (B2 : BlockConfig d2 n2) :
    AffIso (CTP (B1.prod B2)) (CTP B1 ×ˢ CTP B2) := by
  let B := B1.prod B2
  let fLin : BVec B →ₗ[ℚ] BVec B1 × BVec B2 := {
    toFun := fun x =>
      (fun c => x ⟨⟨c.1.val, by omega⟩, ⟨padLeft c.2.1, by
        simp only [B, BlockConfig.prod, c.1.isLt, ↓reduceDIte]; exact Finset.mem_image_of_mem _ c.2.2⟩⟩,
       fun c => x ⟨⟨n1 + c.1.val, by omega⟩, ⟨padRight c.2.1, by
        have hn : ¬ (n1 + c.1.val < n1) := by omega
        simp only [B, BlockConfig.prod, hn, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact Finset.mem_image_of_mem _ c.2.2⟩⟩)
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let gLin : (BVec B1 × BVec B2) →ₗ[ℚ] BVec B := {
    toFun := fun p c => if h : c.1.val < n1 then bEval B1 p.1 ⟨c.1.val, h⟩ (fun k => c.2.1 ⟨k.val, by omega⟩)
      else bEval B2 p.2 ⟨c.1.val - n1, by omega⟩ (fun k => c.2.1 ⟨d1 + k.val, by omega⟩)
    map_add' := fun p q => by
      ext c; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp [bEval] <;> split_ifs <;> simp
    map_smul' := fun r p => by
      ext c; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp [bEval] }
  have hmemL : ∀ {i : Fin (n1 + n2)} (hi : i.val < n1) {ω : F2Vec (d1 + d2)},
      ω ∈ B.blocks i → ∃ ω1 ∈ B1.blocks ⟨i.val, hi⟩, @padLeft d1 d2 ω1 = ω := by
    intro i hi ω hω; simpa [B, BlockConfig.prod, hi] using hω
  have hmemR : ∀ {i : Fin (n1 + n2)} (hi : ¬ i.val < n1) {ω : F2Vec (d1 + d2)},
      ω ∈ B.blocks i → ∃ ω2 ∈ B2.blocks ⟨i.val - n1, by omega⟩, @padRight d1 d2 ω2 = ω := by
    intro i hi ω hω; simpa [B, BlockConfig.prod, hi] using hω
  have hL_eq : ∀ {ω1 : F2Vec d1} {ω : F2Vec (d1 + d2)}, @padLeft d1 d2 ω1 = ω →
      (fun k : Fin d1 => ω ⟨k.val, by omega⟩) = ω1 := fun h => by
    ext k; simpa [padLeft, k.isLt] using (congrFun h ⟨k.val, by omega⟩).symm
  have hR_eq : ∀ {ω2 : F2Vec d2} {ω : F2Vec (d1 + d2)}, @padRight d1 d2 ω2 = ω →
      (fun k : Fin d2 => ω ⟨d1 + k.val, by omega⟩) = ω2 := fun h => by
    ext k; have hn : ¬ (d1 + k.val < d1) := by omega
    simpa [padRight, hn] using (congrFun h ⟨d1 + k.val, by omega⟩).symm
  rw [show CTP B1 ×ˢ CTP B2 = convexHull ℚ ((incidenceVec B1 '' CT B1) ×ˢ (incidenceVec B2 '' CT B2)) from
    (convexHull_prod_eq _ _).symm]
  refine affIso_convexHull_of_gens fLin.toAffineMap gLin.toAffineMap ?_ ?_
  · rintro _ ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
    let ξ1 : Fin n1 → F2Vec d1 := fun i k => ξ ⟨i.val, by omega⟩ ⟨k.val, by omega⟩
    let ξ2 : Fin n2 → F2Vec d2 := fun i k => ξ ⟨n1 + i.val, by omega⟩ ⟨d1 + k.val, by omega⟩
    have hξ1T : B1.IsTransversal ξ1 := fun i => by
      rcases hmemL i.isLt (hξT ⟨i.val, by omega⟩) with ⟨ω, hω, hEq⟩
      have h1 : ξ1 i = ω := hL_eq hEq; rwa [h1]
    have hξ2T : B2.IsTransversal ξ2 := fun i => by
      rcases hmemR (by omega : ¬ (n1 + i.val < n1)) (hξT ⟨n1 + i.val, by omega⟩) with ⟨ω, hω, hEq⟩
      have hsub : (⟨n1 + i.val - n1, by omega⟩ : Fin n2) = i := Fin.ext (by dsimp; omega)
      have h2 : ξ2 ⟨n1 + i.val - n1, by omega⟩ = ω := by rw [hsub]; exact hR_eq hEq
      rw [← hsub, h2]; exact hω
    have hξ12 : ∀ i : Fin (n1 + n2), ξ i = if h : i.val < n1 then padLeft (ξ1 ⟨i.val, h⟩)
        else padRight (ξ2 ⟨i.val - n1, by omega⟩) := fun i => by
      split_ifs with h
      · rcases hmemL h (hξT i) with ⟨ω, _, hEq⟩
        have h1 : ξ1 ⟨i.val, h⟩ = ω := hL_eq hEq; rw [← hEq, h1]
      · rcases hmemR h (hξT i) with ⟨ω, _, hEq⟩
        have hsub : (⟨n1 + (i.val - n1), by omega⟩ : Fin (n1 + n2)) = i := Fin.ext (by dsimp; omega)
        have hEq' : ξ2 ⟨i.val - n1, by omega⟩ = ω := by ext k; simpa [ξ2, hsub] using congrFun (hR_eq hEq) k
        rw [← hEq, hEq']
    have hsum_split : (∑ i : Fin (n1 + n2), ξ i) =
        @padLeft d1 d2 (∑ i : Fin n1, ξ1 i) + @padRight d1 d2 (∑ i : Fin n2, ξ2 i) := by
      have hsumL : (@padLeft d1 d2 (∑ i : Fin n1, ξ1 i)) = ∑ i : Fin n1, @padLeft d1 d2 (ξ1 i) := by
        ext k; simp [padLeft, Finset.sum_apply]
      have hsumR : (@padRight d1 d2 (∑ i : Fin n2, ξ2 i)) = ∑ i : Fin n2, @padRight d1 d2 (ξ2 i) := by
        ext k; simp [padRight, Finset.sum_apply]
      rw [hsumL, hsumR, Fin.sum_univ_add]; congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [hξ12 (Fin.castAdd n2 i)]; simp [i.isLt]
      · exact Finset.sum_congr rfl fun i _ => by
          have hn : ¬ (n1 + i.val < n1) := by omega
          rw [hξ12 (Fin.natAdd n1 i)]; simp only [Fin.val_natAdd, hn, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hξ1C : IsCyclic ξ1 := funext fun k => by
      simpa [padLeft, padRight, k.isLt] using congrFun (hsum_split.symm.trans hξC) ⟨k.val, by omega⟩
    have hξ2C : IsCyclic ξ2 := funext fun k => by
      have hn : ¬ (d1 + k.val < d1) := by omega
      simpa [padLeft, padRight, hn] using congrFun (hsum_split.symm.trans hξC) ⟨d1 + k.val, by omega⟩
    refine ⟨⟨⟨ξ1, ⟨hξ1T, hξ1C⟩, ?_⟩, ⟨ξ2, ⟨hξ2T, hξ2C⟩, ?_⟩⟩, ?_⟩
    · ext ⟨i, ⟨ω, hω⟩⟩; simp only [fLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
        incidenceVec, hξ12 ⟨i.val, by omega⟩, i.isLt, ↓reduceDIte, (padLeft_injective d1 d2).eq_iff]
    · ext ⟨i, ⟨ω, hω⟩⟩; have hn : ¬ (n1 + i.val < n1) := by omega
      simp only [fLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec,
        hξ12 ⟨n1 + i.val, by omega⟩, hn, ↓reduceDIte, Nat.add_sub_cancel_left, (padRight_injective d1 d2).eq_iff]
    · ext ⟨i, ⟨ω, hω⟩⟩; change gLin (fLin (incidenceVec B ξ)) ⟨i, ⟨ω, hω⟩⟩ = incidenceVec B ξ ⟨i, ⟨ω, hω⟩⟩
      dsimp only [gLin, LinearMap.coe_mk, AddHom.coe_mk]; by_cases hi : i.val < n1
      · rcases hmemL hi hω with ⟨ω', hω', hEq⟩; simp only [hi, ↓reduceDIte]
        rw [congrArg (bEval B1 (fLin (incidenceVec B ξ)).1 ⟨i.val, hi⟩) (hL_eq hEq),
          bEval_mem B1 (fLin (incidenceVec B ξ)).1 ⟨i.val, hi⟩ hω']
        simp only [fLin, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec, hξ12 i, hi, ↓reduceDIte, ← hEq]
      · rcases hmemR hi hω with ⟨ω', hω', hEq⟩; simp only [hi, ↓reduceDIte]
        rw [congrArg (bEval B2 (fLin (incidenceVec B ξ)).2 ⟨i.val - n1, by omega⟩) (hR_eq hEq),
          bEval_mem B2 (fLin (incidenceVec B ξ)).2 ⟨i.val - n1, by omega⟩ hω']
        have hsub : (⟨n1 + (i.val - n1), by omega⟩ : Fin (n1 + n2)) = i := Fin.ext (by dsimp; omega)
        simp only [fLin, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec, hξ12 i, hi, ↓reduceDIte, ← hEq, hsub]
  · rintro ⟨_, _⟩ ⟨⟨ξ1, ⟨h1T, h1C⟩, rfl⟩, ⟨ξ2, ⟨h2T, h2C⟩, rfl⟩⟩
    let ξ : Fin (n1 + n2) → F2Vec (d1 + d2) := fun i =>
      if h : i.val < n1 then padLeft (ξ1 ⟨i.val, h⟩) else padRight (ξ2 ⟨i.val - n1, by omega⟩)
    have hξT : B.IsTransversal ξ := fun i => by
      dsimp only [ξ, B, BlockConfig.prod]; split_ifs
      · exact Finset.mem_image_of_mem _ (h1T _)
      · exact Finset.mem_image_of_mem _ (h2T _)
    have hξC : IsCyclic ξ := by
      unfold IsCyclic; rw [Fin.sum_univ_add]
      have hs1 : ∑ i : Fin n1, ξ (Fin.castAdd n2 i) = padLeft (∑ i : Fin n1, ξ1 i) := by
        ext k; simp only [Finset.sum_apply, ξ, Fin.val_castAdd, Fin.isLt, ↓reduceDIte, padLeft]; split_ifs <;> simp
      have hs2 : ∑ i : Fin n2, ξ (Fin.natAdd n1 i) = padRight (∑ i : Fin n2, ξ2 i) := by
        ext k; simp only [Finset.sum_apply, ξ, Fin.val_natAdd, show ∀ i : Fin n2, ¬ (n1 + i.val < n1) from
          fun _ => by omega, ↓reduceDIte, Nat.add_sub_cancel_left, padRight]; split_ifs <;> simp
      rw [hs1, hs2, h1C, h2C]; ext k; simp [padLeft, padRight]
    refine ⟨⟨ξ, ⟨hξT, hξC⟩, ?_⟩, ?_⟩
    · ext ⟨i, ⟨ω, hω⟩⟩; simp only [gLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec]
      by_cases hi : i.val < n1
      · rcases hmemL hi hω with ⟨ω', hω', hEq⟩; simp only [hi, ↓reduceDIte]
        rw [congrArg (bEval B1 (incidenceVec B1 ξ1) ⟨i.val, hi⟩) (hL_eq hEq),
          bEval_mem B1 (incidenceVec B1 ξ1) ⟨i.val, hi⟩ hω']
        simp [ξ, hi, ← hEq, (padLeft_injective d1 d2).eq_iff, incidenceVec]
      · rcases hmemR hi hω with ⟨ω', hω', hEq⟩; simp only [hi, ↓reduceDIte]
        rw [congrArg (bEval B2 (incidenceVec B2 ξ2) ⟨i.val - n1, by omega⟩) (hR_eq hEq),
          bEval_mem B2 (incidenceVec B2 ξ2) ⟨i.val - n1, by omega⟩ hω']
        simp [ξ, hi, ← hEq, (padRight_injective d1 d2).eq_iff, incidenceVec]
    · ext ⟨i, ⟨ω, hω⟩⟩
      · simp only [fLin, gLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, i.isLt, ↓reduceDIte]
        rw [congrArg (bEval B1 (incidenceVec B1 ξ1) i) (hL_eq rfl), bEval_mem B1 (incidenceVec B1 ξ1) i hω]
      · have hnot : ¬ (n1 + i.val < n1) := by omega
        have hsub : (⟨n1 + i.val - n1, by omega⟩ : Fin n2) = i := Fin.ext (by dsimp; omega)
        simp only [fLin, gLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte]
        have hb : bEval B2 (incidenceVec B2 ξ2) ⟨n1 + i.val - n1, by omega⟩
              (fun k => @padRight d1 d2 ω ⟨d1 + k.val, by have := k.isLt; omega⟩) =
            bEval B2 (incidenceVec B2 ξ2) i
              (fun k => @padRight d1 d2 ω ⟨d1 + k.val, by have := k.isLt; omega⟩) := by rw [hsub]
        rw [hb, congrArg (bEval B2 (incidenceVec B2 ξ2) i) (hR_eq rfl), bEval_mem B2 (incidenceVec B2 ξ2) i hω]

/-- Standard `q`-dimensional hypercube `[0, 1]^q ⊆ ℚ^q`. -/
def unitCube (q : ℕ) : Set (Fin q → ℚ) :=
  {x | ∀ k : Fin q, 0 ≤ x k ∧ x k ≤ 1}

/-- The hypercube `[0, 1]^q` equals the convex hull of `{0, 1}^q`. -/
theorem unitCube_eq_convexHull_zeroOne (q : ℕ) :
    unitCube q = convexHull ℚ {x : Fin q → ℚ | ∀ k : Fin q, x k = 0 ∨ x k = 1} := by
  refine le_antisymm (fun x hx => ?_) (convexHull_min (fun x hx k => by rcases hx k with h | h <;> rw [h] <;> norm_num)
    fun u hu v hv a b ha hb hab k => by
      rcases hu k with ⟨hu0, hu1⟩; rcases hv k with ⟨hv0, hv1⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; constructor <;> nlinarith)
  let S : Finset (Fin q → Bool) := Finset.univ
  let v : (Fin q → Bool) → (Fin q → ℚ) := fun b k => if b k then 1 else 0
  let w : (Fin q → Bool) → ℚ := fun b => ∏ k : Fin q, if b k then x k else 1 - x k
  have hw_nn : ∀ b ∈ S, 0 ≤ w b := fun b _ => Finset.prod_nonneg fun k _ => by
    rcases hx k with ⟨h0, h1⟩; split_ifs <;> linarith
  have hpi : (Fintype.piFinset fun _ : Fin q => (Finset.univ : Finset Bool)) = S := by ext b; simp [S]
  have hw_sum : ∑ b ∈ S, w b = 1 := by
    have hps := Finset.prod_univ_sum (t := fun _ : Fin q => (Finset.univ : Finset Bool))
      (f := fun k b => if b then x k else 1 - x k)
    rw [hpi] at hps; exact hps.symm.trans (Finset.prod_eq_one fun k _ => by simp)
  have hcenter : S.centerMass w v = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]; ext k0; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let g : Fin q → Bool → ℚ := fun k b => if k = k0 then (if b then x k0 else 0) else (if b then x k else 1 - x k)
    have hterm : ∀ b ∈ S, w b * v b k0 = ∏ k : Fin q, g k (b k) := fun b _ => by
      have hfw : w b = (if b k0 then x k0 else 1 - x k0) *
          ∏ k ∈ Finset.univ.erase k0, if b k then x k else 1 - x k := by
        unfold w
        exact (Finset.mul_prod_erase Finset.univ (fun k => if b k then x k else 1 - x k) (Finset.mem_univ k0)).symm
      have hfg : (∏ k : Fin q, g k (b k)) = g k0 (b k0) * ∏ k ∈ Finset.univ.erase k0, g k (b k) :=
        (Finset.mul_prod_erase Finset.univ (fun k => g k (b k)) (Finset.mem_univ k0)).symm
      have hrest : (∏ k ∈ Finset.univ.erase k0, if b k then x k else 1 - x k) =
          ∏ k ∈ Finset.univ.erase k0, g k (b k) :=
        Finset.prod_congr rfl fun k hk => by simp [g, (Finset.mem_erase.mp hk).1]
      rw [hfw, hfg, hrest]
      by_cases hbk : b k0 = true <;> [simp [v, g, hbk]; simp [v, g, Bool.eq_false_iff.mpr hbk]]
    change (∑ b ∈ S, w b * v b k0) = x k0; rw [Finset.sum_congr rfl hterm]
    have hps := Finset.prod_univ_sum (t := fun _ : Fin q => (Finset.univ : Finset Bool)) (f := g)
    rw [hpi] at hps; rw [← hps, ← Finset.mul_prod_erase Finset.univ (fun k => ∑ b : Bool, g k b) (Finset.mem_univ k0)]
    rw [show ∑ b : Bool, g k0 b = x k0 by simp [g],
      Finset.prod_eq_one fun k hk => by simp [g, (Finset.mem_erase.mp hk).1], mul_one]
  rw [← hcenter]; exact Finset.centerMass_mem_convexHull _ hw_nn (by rw [hw_sum]; norm_num)
    fun b _ k => by dsimp [v]; split_ifs <;> simp

/-- Block configuration for the `q`-cube (Example 2.4): length `2 * q`, size `4 * q`,
and blocks `2k, 2k+1` equal to `{0, e_k}` in `𝔽₂^q`. -/
def cubeBlockConfig (q : ℕ) : BlockConfig q (2 * q) where
  blocks := fun i => {0, f2Unit ⟨i.val / 2, by omega⟩}
  nonempty := fun _ => ⟨0, by simp⟩

/-- Size of `cubeBlockConfig q` equals `4 * q`. -/
theorem cubeBlockConfig_size (q : ℕ) : (cubeBlockConfig q).size = 4 * q := by
  unfold BlockConfig.size cubeBlockConfig
  have hcard : ∀ i : Fin (2 * q), ({0, f2Unit ⟨i.val / 2, by omega⟩} : Finset (F2Vec q)).card = 2 := by
    intro i
    have hne : (0 : F2Vec q) ≠ f2Unit ⟨i.val / 2, by omega⟩ := fun h => by
      have h0 := congrFun h ⟨i.val / 2, by omega⟩
      simp [f2Unit] at h0
    exact Finset.card_pair hne
  simp_rw [hcard]
  simp; ring

/-- **Example 2.4:** Every `q`-dimensional unit cube `[0, 1]^q` is affinely isomorphic to
`CTP(cubeBlockConfig q)` (of size `4 * q` and rank `q`). -/
theorem ex_2_4_cube_affIso (q : ℕ) :
    AffIso (unitCube q) (CTP (cubeBlockConfig q)) ∧ (cubeBlockConfig q).size = 4 * q := by
  refine ⟨?_, cubeBlockConfig_size q⟩
  rw [unitCube_eq_convexHull_zeroOne]
  let B := cubeBlockConfig q
  have hne0 : ∀ k : Fin q, (0 : F2Vec q) ≠ f2Unit k := fun k h => by
    have := congrFun h k; simp [f2Unit] at this
  have h01 : (0 : ℚ) ≠ 1 := by norm_num
  have hsum2k : ∀ (f : Fin (2 * q) → ZMod 2) (k : Fin q),
      (∀ i : Fin (2 * q), i.val / 2 ≠ k.val → f i = 0) →
      ∑ i : Fin (2 * q), f i = f ⟨2 * k.val, by omega⟩ + f ⟨2 * k.val + 1, by omega⟩ := fun f k hf => by
    let i0 : Fin (2 * q) := ⟨2 * k.val, by omega⟩; let i1 : Fin (2 * q) := ⟨2 * k.val + 1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hr : ∑ i ∈ (Finset.univ.erase i0).erase i1, f i = 0 := Finset.sum_eq_zero fun i hi => by
      refine hf i fun hd => ?_
      have hne1 := (Finset.mem_erase.mp hi).1
      have hne0' := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rcases show i.val = 2 * k.val ∨ i.val = 2 * k.val + 1 by omega with h | h <;>
        [exact hne0' (Fin.ext h); exact hne1 (Fin.ext h)]
    rw [hr, add_zero]
  let f : (Fin q → ℚ) →ᵃ[ℚ] BVec B := {
    toFun := fun x c => if c.2.1 = 0 then 1 - x ⟨c.1.val / 2, by omega⟩ else x ⟨c.1.val / 2, by omega⟩
    linear := { toFun := fun x c => if c.2.1 = 0 then -x ⟨c.1.val / 2, by omega⟩ else x ⟨c.1.val / 2, by omega⟩
                map_add' := fun u v => by ext c; simp only [Pi.add_apply]; split_ifs <;> ring
                map_smul' := fun r u => by
                  ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    map_vadd' := fun v x => by
      ext c; simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> ring }
  let gLin : BVec B →ₗ[ℚ] (Fin q → ℚ) := {
    toFun := fun y k => y ⟨⟨2 * k.val, by omega⟩, ⟨f2Unit k, by
      have hm : f2Unit (⟨(2 * k.val) / 2, by omega⟩ : Fin q) ∈ (cubeBlockConfig q).blocks ⟨2 * k.val, by omega⟩ := by
        simp [cubeBlockConfig]
      rwa [show (⟨(2 * k.val) / 2, by omega⟩ : Fin q) = k from Fin.ext (by dsimp; omega)] at hm⟩⟩
    map_add' := fun u v => by ext k; simp, map_smul' := fun r u => by ext k; simp }
  refine affIso_convexHull_of_gens f gLin.toAffineMap ?_ ?_
  · intro x hx
    let ξ : Fin (2 * q) → F2Vec q := fun i => if x ⟨i.val / 2, by omega⟩ = 1 then f2Unit ⟨i.val / 2, by omega⟩ else 0
    have hξT : B.IsTransversal ξ := fun i => by dsimp only [ξ, B, cubeBlockConfig]; split_ifs <;> simp
    have hξC : IsCyclic ξ := by
      ext k; simp only [Finset.sum_apply, Pi.zero_apply]
      rw [hsum2k (fun i => ξ i k) k fun i hi => by
        dsimp only [ξ]; split_ifs with hx1; exact Pi.single_eq_of_ne (fun h => hi (congrArg Fin.val h.symm)) _; rfl]
      have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin q) = k := Fin.ext (by dsimp; omega)
      have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin q) = k := Fin.ext (by dsimp; omega)
      dsimp only [ξ]; rw [hd0, hd1]; by_cases hx1 : x k = 1 <;> simp [hx1, f2Unit]; decide
    refine ⟨⟨ξ, ⟨hξT, hξC⟩, ?_⟩, ?_⟩
    · ext ⟨i, ⟨ω, hω⟩⟩; simp only [f, AffineMap.coe_mk, incidenceVec]
      have hω' : ω = 0 ∨ ω = f2Unit ⟨i.val / 2, by omega⟩ := by simpa [B, cubeBlockConfig] using hω
      have hfu := hne0 ⟨i.val / 2, by omega⟩; have huf := hfu.symm
      rcases hx ⟨i.val / 2, by omega⟩ with h0 | h1 <;> rcases hω' with rfl | rfl
      · simp [ξ, h0, h01]
      · simp [ξ, h0, h01, hfu, huf]
      · simp [ξ, h1, huf]
      · simp [ξ, h1, huf]
    · ext k; simp only [f, gLin, AffineMap.coe_mk, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
        show (2 * k.val) / 2 = k.val by omega]; split_ifs with h; exact absurd h (hne0 k).symm; rfl
  · rintro _ ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
    have hξk : ∀ k : Fin q, ξ ⟨2 * k.val, by omega⟩ = ξ ⟨2 * k.val + 1, by omega⟩ := fun k => by
      have hk := congrFun hξC k; simp only [Finset.sum_apply, Pi.zero_apply] at hk
      rw [hsum2k (fun i => ξ i k) k fun i hi => by
        rcases show ξ i = 0 ∨ ξ i = f2Unit ⟨i.val / 2, by omega⟩ by simpa [cubeBlockConfig] using hξT i with h0 | h1
        · simp [h0]
        · exact h1 ▸ Pi.single_eq_of_ne (fun h => hi (congrArg Fin.val h.symm)) _] at hk
      have heq_k : ξ ⟨2 * k.val, by omega⟩ k = ξ ⟨2 * k.val + 1, by omega⟩ k := by
        rcases zmod2_eq_zero_or_one (ξ ⟨2 * k.val, by omega⟩ k) with h0 | h1 <;>
          rcases zmod2_eq_zero_or_one (ξ ⟨2 * k.val + 1, by omega⟩ k) with h0' | h1' <;> simp_all
      have hm0 := hξT ⟨2 * k.val, by omega⟩; have hm1 := hξT ⟨2 * k.val + 1, by omega⟩
      have hf0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin q) = k := Fin.ext (by dsimp; omega)
      have hf1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin q) = k := Fin.ext (by dsimp; omega)
      simp only [cubeBlockConfig, Finset.mem_insert, Finset.mem_singleton, hf0, hf1] at hm0 hm1
      rcases hm0 with h0 | h1 <;> rcases hm1 with h0' | h1' <;> simp_all [f2Unit]
    refine ⟨fun k => ?_, ?_⟩
    · simp only [gLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec]; split_ifs <;> simp
    · ext ⟨i, ⟨ω, hω⟩⟩
      simp only [f, gLin, AffineMap.coe_mk, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec]
      let k : Fin q := ⟨i.val / 2, by omega⟩
      have hpair : ξ ⟨2 * k.val, by omega⟩ = ξ i := by
        rcases show i.val = 2 * k.val ∨ i.val = 2 * k.val + 1 by simp [k]; omega with h | h
        · congr 1; exact Fin.ext h.symm
        · rw [hξk k]; congr 1; exact Fin.ext h.symm
      have hω' : ω = 0 ∨ ω = f2Unit k := by simpa [B, cubeBlockConfig, k] using hω
      have hm' : ξ i = 0 ∨ ξ i = f2Unit k := by simpa [B, cubeBlockConfig, k] using hξT i
      rw [hpair]; dsimp only [k] at hω' hm' ⊢
      have hfu := hne0 ⟨i.val / 2, by omega⟩; have huf := hfu.symm
      rcases hω' with rfl | rfl <;> rcases hm' with h0 | h1
      · simp [h0, hfu]
      · simp [h1, huf]
      · simp [h0, hfu, huf]
      · simp [h1, huf]

/-! ## Section 2: Full CTPs, Restrictions, Linear Pushforwards, & `σ`-Shifts -/

/-- Full block configuration `B(d, n)` with every block equal to `𝔽₂^d` (Definition 2.5). -/
def fullBlockConfig (d n : ℕ) : BlockConfig d n where
  blocks := fun _ => Finset.univ
  nonempty := fun _ => ⟨0, Finset.mem_univ 0⟩

/-- Size of `B(d, n)` equals `n * 2 ^ d`. -/
theorem fullBlockConfig_size (d n : ℕ) : (fullBlockConfig d n).size = n * 2 ^ d := by
  simp [BlockConfig.size, fullBlockConfig]

/-- Full vector space `FullVec d n := Fin n → 𝔽₂^d → ℚ`, avoiding dependent block-membership
proofs when working on `B(d, n)`. -/
abbrev FullVec (d n : ℕ) : Type := Fin n → F2Vec d → ℚ

/-- Canonical linear equivalence `BVec (fullBlockConfig d n) ≃ₗ[ℚ] FullVec d n`. -/
def fullVecEquiv (d n : ℕ) : BVec (fullBlockConfig d n) ≃ₗ[ℚ] FullVec d n where
  toFun x i ω := x ⟨i, ⟨ω, Finset.mem_univ ω⟩⟩
  invFun x c := x c.1 c.2.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Full incidence vector in `FullVec d n`. -/
def fullIncidenceVec {d n : ℕ} (ξ : Fin n → F2Vec d) : FullVec d n :=
  fun i ω => if ξ i = ω then 1 else 0

/-- Set `CT(d, n)` of all cyclic transversals of `B(d, n)`. -/
def fullCT (d n : ℕ) : Set (Fin n → F2Vec d) :=
  {ξ | IsCyclic ξ}

/-- `CTP(d, n)` in `FullVec d n`. -/
def fullCTP (d n : ℕ) : Set (FullVec d n) :=
  convexHull ℚ (fullIncidenceVec '' fullCT d n)

/-- `TP(d, n)` in `FullVec d n`. -/
def fullTP (d n : ℕ) : Set (FullVec d n) :=
  convexHull ℚ (Set.range fullIncidenceVec)

/-- `fullVecEquiv` identifies `CTP (fullBlockConfig d n)` with `fullCTP d n`. -/
theorem fullVecEquiv_image_ctp (d n : ℕ) :
    fullVecEquiv d n '' CTP (fullBlockConfig d n) = fullCTP d n := by
  unfold CTP fullCTP
  change (fullVecEquiv d n).toAffineMap '' convexHull ℚ (incidenceVec (fullBlockConfig d n) '' _) = _
  rw [(fullVecEquiv d n).toAffineMap.image_convexHull, ← Set.image_comp]
  congr 1
  ext x
  simp only [Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
    refine ⟨ξ, hξC, ?_⟩
    ext i ω
    rfl
  · rintro ⟨ξ, hξC, rfl⟩
    refine ⟨ξ, ⟨fun i => Finset.mem_univ (ξ i), hξC⟩, ?_⟩
    ext i ω
    rfl

/-- `fullVecEquiv` identifies `TP (fullBlockConfig d n)` with `fullTP d n`. -/
theorem fullVecEquiv_image_tp (d n : ℕ) :
    fullVecEquiv d n '' TP (fullBlockConfig d n) = fullTP d n := by
  unfold TP fullTP
  change (fullVecEquiv d n).toAffineMap '' convexHull ℚ (incidenceVec (fullBlockConfig d n) '' _) = _
  rw [(fullVecEquiv d n).toAffineMap.image_convexHull, ← Set.image_comp]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨ξ, _, rfl⟩
    refine ⟨ξ, ?_⟩
    ext i ω
    rfl
  · rintro ⟨ξ, rfl⟩
    refine ⟨ξ, fun i => Finset.mem_univ (ξ i), ?_⟩
    ext i ω
    rfl

/-- **H-description of `fullTP d n`:** nonnegativity and transversal equations `∑ ω, x i ω = 1`. -/
theorem fullTP_eq_hrep (d n : ℕ) :
    fullTP d n = {x : FullVec d n | (∀ i ω, 0 ≤ x i ω) ∧ ∀ i, ∑ ω : F2Vec d, x i ω = 1} := by
  rw [← fullVecEquiv_image_tp]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [tp_eq_hrep] at hy
    refine ⟨fun i ω => hy.1 ⟨i, ⟨ω, Finset.mem_univ ω⟩⟩, fun i => ?_⟩
    have hsum := hy.2 i
    calc ∑ ω : F2Vec d, fullVecEquiv d n y i ω
        = ∑ ω ∈ (fullBlockConfig d n).blocks i, bEval (fullBlockConfig d n) y i ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [bEval_mem (fullBlockConfig d n) y i (Finset.mem_univ ω)]
          rfl
      _ = 1 := hsum
  · rintro ⟨h0, h1⟩
    refine ⟨(fullVecEquiv d n).symm x, ?_, (fullVecEquiv d n).apply_symm_apply x⟩
    rw [tp_eq_hrep]
    refine ⟨fun c => h0 c.1 c.2.1, fun i => ?_⟩
    calc ∑ ω ∈ (fullBlockConfig d n).blocks i,
            bEval (fullBlockConfig d n) ((fullVecEquiv d n).symm x) i ω
        = ∑ ω : F2Vec d, x i ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [bEval_mem (fullBlockConfig d n) ((fullVecEquiv d n).symm x) i (Finset.mem_univ ω)]
          rfl
      _ = 1 := h1 i

/-- **`CTP(1, n) ≃aff EVEN(n)`** via coordinate projection `x_i = x^i_1` (Section 2). -/
theorem rem_2_6_ctp_one_affIso_even (n : ℕ) :
    AffIso (fullCTP 1 n) (parityPolytope n) := by
  let M : Matrix (Fin 1) (Fin n) (ZMod 2) := Matrix.of fun _ _ => 1
  have hcol : ∀ i : Fin n, (fun r => M r i) ≠ 0 := fun i h => by
    have h0 := congrFun h 0
    simp [M] at h0
  have hbsp := (ex_1_3_bsp_affIso_ctp M hcol).symm
  have hfull : bspBlockConfig M = fullBlockConfig 1 n := by
    ext i ω
    simp only [bspBlockConfig, fullBlockConfig, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, iff_true]
    have hM : (fun r : Fin 1 => M r i) = (fun _ => 1) := by ext r; simp [M]
    rw [hM]
    rcases zmod2_eq_zero_or_one (ω 0) with h0 | h1
    · left; ext k; fin_cases k; exact h0
    · right; ext k; fin_cases k; exact h1
  have h1 : AffIso (fullCTP 1 n) (CTP (fullBlockConfig 1 n)) :=
    ⟨(fullVecEquiv 1 n).symm.toAffineMap, (fullVecEquiv 1 n).toAffineMap,
      fun x hx => by
        rw [← fullVecEquiv_image_ctp] at hx
        rcases hx with ⟨y, hy, rfl⟩
        simpa using hy,
      fun y hy => ⟨by rw [← fullVecEquiv_image_ctp]; exact ⟨y, hy, rfl⟩, rfl⟩⟩
  rw [← hfull] at h1
  exact h1.trans hbsp

/-- Linear subspace `L^B ⊆ FullVec d n` where `x^i_ω = 0` for all `ω ∉ B(i)` (Definition 2.6). -/
def subspaceL {d n : ℕ} (B : BlockConfig d n) : Submodule ℚ (FullVec d n) where
  carrier := {x | ∀ i ω, ω ∉ B.blocks i → x i ω = 0}
  add_mem' hx hy i ω h := by simp [hx i ω h, hy i ω h]
  zero_mem' _ _ _ := rfl
  smul_mem' r x hx i ω h := by simp [hx i ω h]

/-- Coordinate projection `π^B : FullVec d n →ₗ[ℚ] BVec B` (Definition 2.6). -/
def projPi {d n : ℕ} (B : BlockConfig d n) : FullVec d n →ₗ[ℚ] BVec B where
  toFun x c := x c.1 c.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Natural zero-extension section `ι^B : BVec B →ₗ[ℚ] FullVec d n` landing in `L^B`. -/
def embedL {d n : ℕ} (B : BlockConfig d n) : BVec B →ₗ[ℚ] FullVec d n where
  toFun := bEval B
  map_add' x y := by ext i ω; by_cases h : ω ∈ B.blocks i <;> simp [h]
  map_smul' r x := by ext i ω; by_cases h : ω ∈ B.blocks i <;> simp [h]

/-- `embedL B x` always lies in `subspaceL B`. -/
theorem embedL_mem_subspaceL {d n : ℕ} (B : BlockConfig d n) (x : BVec B) :
    embedL B x ∈ subspaceL B := fun i _ω h => bEval_not_mem B x i h

/-- `projPi B` is a left inverse to `embedL B`. -/
@[simp] theorem projPi_embedL {d n : ℕ} (B : BlockConfig d n) (x : BVec B) :
    projPi B (embedL B x) = x := by
  ext c; simp [projPi, embedL, c.2.2]

/-- `embedL B` is a left inverse to `projPi B` on `subspaceL B`. -/
theorem embedL_projPi_of_mem {d n : ℕ} {B : BlockConfig d n} {x : FullVec d n}
    (hx : x ∈ subspaceL B) : embedL B (projPi B x) = x := by
  ext i ω
  by_cases h : ω ∈ B.blocks i
  · simp [embedL, projPi, h]
  · simp [embedL, h, hx i ω h]

/-- Membership of `embedL B y` in `fullCTP d n` is equivalent to `y ∈ CTP B`. -/
theorem embedL_mem_fullCTP_iff {d n : ℕ} (B : BlockConfig d n) (y : BVec B) :
    embedL B y ∈ fullCTP d n ↔ y ∈ CTP B := by
  classical
  constructor
  · intro hy
    have hyL : embedL B y ∈ subspaceL B := embedL_mem_subspaceL B y
    rw [← projPi_embedL B y]; rw [fullCTP, convexHull_eq] at hy
    rcases hy with ⟨ι, s, w, zf, hw0, hw1, hzf, heq⟩
    have hsup : ∀ k ∈ s, w k ≠ 0 → zf k ∈ fullIncidenceVec '' CT B := fun k hk hwk => by
      obtain ⟨ξ, hξC, hEq⟩ := hzf k hk
      refine ⟨ξ, ⟨fun i => ?_, hξC⟩, hEq⟩; by_contra hnot
      have hzk : (s.centerMass w zf) i (ξ i) = 0 := by rw [heq]; exact hyL i (ξ i) hnot
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hzk; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hzk
      have hwpos : 0 < w k := lt_of_le_of_ne (hw0 k hk) (Ne.symm hwk)
      have h1 : zf k i (ξ i) = 1 := by rw [← hEq]; simp [fullIncidenceVec]
      have hsum_pos : 0 < ∑ j ∈ s, w j * zf j i (ξ i) := by
        have hall : ∀ j ∈ s, 0 ≤ w j * zf j i (ξ i) := fun j hj => by
          obtain ⟨ξj, _, hEqj⟩ := hzf j hj
          exact mul_nonneg (hw0 j hj) (by rw [← hEqj]; unfold fullIncidenceVec; split_ifs <;> norm_num)
        rw [← Finset.add_sum_erase s (fun j => w j * zf j i (ξ i)) hk]
        have hpos_term : 0 < w k * zf k i (ξ i) := by rw [h1, mul_one]; exact hwpos
        have hrest : 0 ≤ ∑ j ∈ s.erase k, w j * zf j i (ξ i) :=
          Finset.sum_nonneg fun j hj => hall j (Finset.mem_erase.mp hj).2
        linarith
      linarith
    let s' := s.filter (fun k => w k ≠ 0)
    have hw1' : ∑ k ∈ s', w k = 1 := by
      rw [← hw1]; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
      simp only [s', Finset.mem_filter, not_and, not_not] at hnot; exact hnot hk
    have hcenter_eq : s.centerMass w zf = s'.centerMass w zf := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.centerMass_eq_of_sum_1 _ _ hw1']
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_).symm
      simp only [Finset.mem_filter, not_and, not_not] at hnot; simp [hnot hk]
    rw [← heq, hcenter_eq, Finset.centerMass_eq_of_sum_1 _ _ hw1', map_sum]
    rw [show (∑ k ∈ s', (projPi B) (w k • zf k)) = s'.centerMass w (fun k => projPi B (zf k)) by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1']; exact Finset.sum_congr rfl fun k _ => map_smul _ _ _]
    refine Finset.centerMass_mem_convexHull s' (fun k hk => hw0 k (Finset.mem_filter.mp hk).1)
      (by rw [hw1']; norm_num) fun k hk => ?_
    obtain ⟨ξ, hξCT, hEq⟩ := hsup k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
    exact ⟨ξ, hξCT, by ext c; simp [projPi, ← hEq, fullIncidenceVec, incidenceVec]⟩
  · intro hy
    have hsub : embedL B '' CTP B ⊆ fullCTP d n := by
      change (embedL B).toAffineMap '' CTP B ⊆ fullCTP d n; rw [CTP, (embedL B).toAffineMap.image_convexHull]
      refine convexHull_mono ?_; rintro _ ⟨_, ⟨ξ, ⟨hξT, hξC⟩, rfl⟩, rfl⟩; refine ⟨ξ, hξC, ?_⟩
      ext i ω; dsimp only [LinearMap.coe_toAffineMap, embedL, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hm : ω ∈ B.blocks i
      · simp [hm, incidenceVec, fullIncidenceVec]
      · simp [hm, fullIncidenceVec, show ξ i ≠ ω from fun h => hm (h ▸ hξT i)]
    exact hsub ⟨y, hy, rfl⟩

/-- **Remark 2.7 (Face Isomorphism):** `π^B` induces an affine isomorphism between
`CTP(d, n) ∩ L^B` and `CTP(B)`. -/
theorem rem_2_7_face_iso {d n : ℕ} (B : BlockConfig d n) :
    AffIso (fullCTP d n ∩ (subspaceL B : Set (FullVec d n))) (CTP B) := by
  refine ⟨(projPi B).toAffineMap, (embedL B).toAffineMap, fun x ⟨hx, hxL⟩ => ?_, fun y hy => ?_⟩
  · dsimp only [LinearMap.coe_toAffineMap]
    rw [← embedL_mem_fullCTP_iff B, embedL_projPi_of_mem hxL]
    exact ⟨hx, rfl⟩
  · exact ⟨⟨(embedL_mem_fullCTP_iff B y).mpr hy, embedL_mem_subspaceL B y⟩, projPi_embedL B y⟩

/-- `embedL B y` belongs to `fullTP d n` whenever `y ∈ TP B`. -/
theorem embedL_mem_fullTP {d n : ℕ} {B : BlockConfig d n} {y : BVec B} (hy : y ∈ TP B) :
    embedL B y ∈ fullTP d n := by
  rw [fullTP_eq_hrep]
  rw [tp_eq_hrep] at hy
  refine ⟨fun i ω => ?_, fun i => ?_⟩
  · by_cases hm : ω ∈ B.blocks i
    · simpa [embedL, hm] using hy.1 ⟨i, ⟨ω, hm⟩⟩
    · simp [embedL, hm]
  · rw [← Finset.sum_subset (Finset.subset_univ (B.blocks i))]
    · exact hy.2 i
    · intro ω _ hnot; simp [embedL, hnot]

/-- **Remark 2.7 (Restriction of Valid Inequalities / H-Descriptions):** If `CTP(d, n)` is
described inside `TP(d, n)` by a family of linear inequalities `a_k ⬝ x ≥ β_k`, then `CTP(B)`
is described inside `TP(B)` by the `B`-restrictions `(π^B a_k) ⬝ y ≥ β_k`. -/
theorem rem_2_7_hrep_restrict {d n : ℕ} (B : BlockConfig d n) {ι : Type*}
    (a : ι → FullVec d n) (β : ι → ℚ)
    (hfull : fullCTP d n = {x ∈ fullTP d n |
      ∀ k : ι, ∑ i : Fin n, ∑ ω : F2Vec d, a k i ω * x i ω ≥ β k}) :
    CTP B = {y ∈ TP B |
      ∀ k : ι, ∑ c : BCoord B, projPi B (a k) c * y c ≥ β k} := by
  ext y
  have hsum_eq : ∀ (k : ι) (z : BVec B),
      (∑ i : Fin n, ∑ ω : F2Vec d, a k i ω * embedL B z i ω) =
        ∑ c : BCoord B, projPi B (a k) c * z c := fun k z => by
    calc (∑ i : Fin n, ∑ ω : F2Vec d, a k i ω * embedL B z i ω)
        = ∑ i : Fin n, ∑ ω ∈ B.blocks i, a k i ω * bEval B z i ω := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hz : ∀ ω ∈ (Finset.univ : Finset (F2Vec d)),
              ω ∉ B.blocks i → a k i ω * embedL B z i ω = 0 := fun ω _ hnot => by
            simp [embedL, hnot]
          exact (Finset.sum_subset (Finset.subset_univ (B.blocks i)) hz).symm
      _ = ∑ i : Fin n, ∑ ω : {ω : F2Vec d // ω ∈ B.blocks i},
            a k i ω.1 * z ⟨i, ω⟩ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_coe_sort (B.blocks i)]
          refine Finset.sum_congr rfl fun ω _ => by simp [ω.2]
      _ = ∑ c : BCoord B, projPi B (a k) c * z c := by
          rw [Fintype.sum_sigma]; rfl
  constructor
  · intro hy
    refine ⟨ctp_subset_tp B hy, fun k => ?_⟩
    have hy' : embedL B y ∈ fullCTP d n := (embedL_mem_fullCTP_iff B y).mpr hy
    rw [hfull] at hy'
    rw [← hsum_eq k y]
    exact hy'.2 k
  · rintro ⟨hyTP, hyIneq⟩
    rw [← embedL_mem_fullCTP_iff B y, hfull]
    refine ⟨embedL_mem_fullTP hyTP, fun k => ?_⟩
    rw [hsum_eq k y]
    exact hyIneq k

/-- Image block configuration `φ(B)` under an `𝔽₂`-linear map `φ : 𝔽₂^d →ₗ 𝔽₂^{d'}`
(Definition 2.8). -/
def BlockConfig.map {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) : BlockConfig d' n where
  blocks := fun i => (B.blocks i).image φ
  nonempty := fun i => (B.nonempty i).image φ

/-- The `φ`-induced linear map `Φ : ℚ^B →ₗ ℚ^{φ(B)}` (Definition 2.8). -/
def inducedPhi {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) : BVec B →ₗ[ℚ] BVec (B.map φ) where
  toFun x c := ∑ ω ∈ B.blocks c.1, if φ ω = c.2.1 then bEval B x c.1 ω else 0
  map_add' x y := by
    ext c
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω hω => ?_
    split_ifs <;> simp [hω]
  map_smul' r x := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    split_ifs <;> simp [hω]

/-- `inducedPhi φ B` maps incidence vector `χ(ξ)` to `χ(φ ∘ ξ)`. -/
theorem inducedPhi_incidenceVec {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) {ξ : Fin n → F2Vec d} (hξ : B.IsTransversal ξ) :
    inducedPhi φ B (incidenceVec B ξ) = incidenceVec (B.map φ) (fun i => φ (ξ i)) := by
  ext ⟨i, ⟨ω', hω'⟩⟩
  simp only [inducedPhi, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec]
  rw [Finset.sum_eq_single (ξ i)]
  · simp [bEval_mem B _ i (hξ i), incidenceVec]
  · intro ω hω hne
    have h0 : incidenceVec B ξ ⟨i, ⟨ω, hω⟩⟩ = 0 := by simp [incidenceVec, Ne.symm hne]
    split_ifs <;> simp [hω, h0]
  · intro hnot; exact absurd (hξ i) hnot

/-- `inducedPhi φ B` maps `TP B` into `TP (B.map φ)`. -/
theorem inducedPhi_maps_tp_subset {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) :
    inducedPhi φ B '' TP B ⊆ TP (B.map φ) := by
  change (inducedPhi φ B).toAffineMap '' TP B ⊆ TP (B.map φ)
  rw [TP, (inducedPhi φ B).toAffineMap.image_convexHull]
  refine convexHull_mono ?_
  rintro _ ⟨_, ⟨ξ, hξT, rfl⟩, rfl⟩
  dsimp only [LinearMap.coe_toAffineMap]
  rw [inducedPhi_incidenceVec φ B hξT]
  exact ⟨fun i => φ (ξ i), fun i => Finset.mem_image_of_mem _ (hξT i), rfl⟩

/-- Equation `(2.1)`: `inducedPhi φ B` maps `CTP B` into `CTP (B.map φ)`. -/
theorem inducedPhi_maps_ctp_subset {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) :
    inducedPhi φ B '' CTP B ⊆ CTP (B.map φ) := by
  change (inducedPhi φ B).toAffineMap '' CTP B ⊆ CTP (B.map φ)
  rw [CTP, (inducedPhi φ B).toAffineMap.image_convexHull]
  refine convexHull_mono ?_
  rintro _ ⟨_, ⟨ξ, ⟨hξT, hξC⟩, rfl⟩, rfl⟩
  dsimp only [LinearMap.coe_toAffineMap]
  rw [inducedPhi_incidenceVec φ B hξT]
  refine ⟨fun i => φ (ξ i), ⟨fun i => Finset.mem_image_of_mem _ (hξT i), ?_⟩, rfl⟩
  rw [IsCyclic]
  simp_rw [← map_sum]
  rw [hξC, map_zero]

/-- The `φ`-lifting of an inequality vector `a' : BVec (B.map φ)` to `BVec B`. -/
def phiLiftIneq {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) (a' : BVec (B.map φ)) : BVec B :=
  fun c => bEval (B.map φ) a' c.1 (φ c.2.1)

/-- Adjointness of `phiLiftIneq` and `inducedPhi`:
`⟨phiLiftIneq φ B a', x⟩ = ⟨a', inducedPhi φ B x⟩`. -/
theorem phiLiftIneq_dot {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) (a' : BVec (B.map φ)) (x : BVec B) :
    (∑ c : BCoord B, phiLiftIneq φ B a' c * x c) =
      ∑ c' : BCoord (B.map φ), a' c' * inducedPhi φ B x c' := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL : (∑ ω : {ω : F2Vec d // ω ∈ B.blocks i}, phiLiftIneq φ B a' ⟨i, ω⟩ * x ⟨i, ω⟩) =
      ∑ ω ∈ B.blocks i, bEval (B.map φ) a' i (φ ω) * bEval B x i ω := by
    rw [← Finset.sum_coe_sort (B.blocks i)]
    refine Finset.sum_congr rfl fun ω _ => by simp [phiLiftIneq, ω.2]
  have hR : (∑ ω' : {ω' : F2Vec d' // ω' ∈ (B.map φ).blocks i},
        a' ⟨i, ω'⟩ * inducedPhi φ B x ⟨i, ω'⟩) =
      ∑ ω' ∈ (B.map φ).blocks i,
        bEval (B.map φ) a' i ω' *
          (∑ ω ∈ B.blocks i, if φ ω = ω' then bEval B x i ω else 0) := by
    rw [← Finset.sum_coe_sort ((B.map φ).blocks i)]
    refine Finset.sum_congr rfl fun ω' _ => by
      simp [ω'.2, inducedPhi]
  rw [hL, hR]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have hmem : φ ω ∈ (B.map φ).blocks i := Finset.mem_image_of_mem φ hω
  rw [Finset.sum_eq_single (φ ω)]
  · simp [hmem]
  · intro ω' _ hne
    simp [Ne.symm hne]
  · intro hnot; exact absurd hmem hnot

/-- **Remark 2.9 (Preimage H-Description Under Linear Pushforward):** Given an H-description
`a'_k ⬝ y ≥ β_k` of `CTP(φ(B))` inside `TP(φ(B))`, the preimage `{x ∈ TP(B) | Φ(x) ∈ CTP(φ(B))}`
equals `{x ∈ TP(B) | ∀ k, ⟨phiLiftIneq φ B (a'_k), x⟩ ≥ β_k}`. -/
theorem rem_2_9_preimage_hrep {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) {ι : Type*} (a' : ι → BVec (B.map φ)) (β : ι → ℚ)
    (himg : CTP (B.map φ) = {y' ∈ TP (B.map φ) |
      ∀ k : ι, ∑ c' : BCoord (B.map φ), a' k c' * y' c' ≥ β k}) :
    {x ∈ TP B | inducedPhi φ B x ∈ CTP (B.map φ)} = {x ∈ TP B |
      ∀ k : ι, ∑ c : BCoord B, phiLiftIneq φ B (a' k) c * x c ≥ β k} := by
  ext x
  simp only [Set.mem_ofPred_eq, himg]
  refine and_congr_right fun hxTP => ?_
  have himgTP : inducedPhi φ B x ∈ TP (B.map φ) := inducedPhi_maps_tp_subset φ B ⟨x, hxTP, rfl⟩
  simp only [himgTP, true_and]
  exact forall_congr' fun k => by rw [phiLiftIneq_dot]

/-- **Remark 2.9 (Validity Preservation Under `phiLiftIneq`):** Any valid inequality
`⟨a', y'⟩ ≥ β` on `CTP(φ(B))` lifts to the valid inequality `⟨phiLiftIneq φ B a', x⟩ ≥ β`
on `CTP(B)`. -/
theorem rem_2_9_valid_lifted {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) {a' : BVec (B.map φ)} {β : ℚ}
    (hval : ∀ y' ∈ CTP (B.map φ), ∑ c' : BCoord (B.map φ), a' c' * y' c' ≥ β) :
    ∀ x ∈ CTP B, ∑ c : BCoord B, phiLiftIneq φ B a' c * x c ≥ β := fun x hx => by
  rw [phiLiftIneq_dot]
  exact hval _ (inducedPhi_maps_ctp_subset φ B ⟨x, hx, rfl⟩)

/-- **Remark 2.10 (Injective Linear Pushforward):** When `φ : 𝔽₂^d →ₗ 𝔽₂^{d'}` is injective,
`inducedPhi φ B` defines an affine isomorphism `CTP(B) ≃aff CTP(φ(B))`. -/
theorem rem_2_10_inj_iso {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (hinj : Function.Injective φ) (B : BlockConfig d n) :
    AffIso (CTP B) (CTP (B.map φ)) := by
  classical
  let gLin : BVec (B.map φ) →ₗ[ℚ] BVec B := {
    toFun := fun y' c => y' ⟨c.1, ⟨φ c.2.1, Finset.mem_image_of_mem φ c.2.2⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  refine affIso_convexHull_of_gens (inducedPhi φ B).toAffineMap gLin.toAffineMap ?_ ?_
  · rintro _ ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
    refine ⟨⟨fun i => φ (ξ i), ⟨fun i => Finset.mem_image_of_mem _ (hξT i), ?_⟩, ?_⟩, ?_⟩
    · rw [IsCyclic]; simp_rw [← map_sum]; rw [hξC, map_zero]
    · exact (inducedPhi_incidenceVec φ B hξT).symm
    · change gLin ((inducedPhi φ B) (incidenceVec B ξ)) = incidenceVec B ξ
      rw [inducedPhi_incidenceVec φ B hξT]
      ext ⟨i, ⟨ω, hω⟩⟩
      change incidenceVec (B.map φ) (fun j => φ (ξ j))
        ⟨i, ⟨φ ω, Finset.mem_image_of_mem φ hω⟩⟩ = incidenceVec B ξ ⟨i, ⟨ω, hω⟩⟩
      unfold incidenceVec
      simp [hinj.eq_iff]
  · rintro _ ⟨ξ', ⟨hξT', hξC'⟩, rfl⟩
    have hchoose : ∀ i : Fin n, ∃ ω ∈ B.blocks i, φ ω = ξ' i := fun i =>
      Finset.mem_image.mp (hξT' i)
    let ξ : Fin n → F2Vec d := fun i => Classical.choose (hchoose i)
    have hξT : B.IsTransversal ξ := fun i => (Classical.choose_spec (hchoose i)).1
    have hφξ : ∀ i, φ (ξ i) = ξ' i := fun i => (Classical.choose_spec (hchoose i)).2
    have hξC : IsCyclic ξ := by
      apply hinj
      rw [map_zero, map_sum]
      simp_rw [hφξ]
      exact hξC'
    refine ⟨⟨ξ, ⟨hξT, hξC⟩, ?_⟩, ?_⟩
    · change incidenceVec B ξ = gLin (incidenceVec (B.map φ) ξ')
      ext ⟨i, ⟨ω, hω⟩⟩
      change incidenceVec B ξ ⟨i, ⟨ω, hω⟩⟩ =
        incidenceVec (B.map φ) ξ' ⟨i, ⟨φ ω, Finset.mem_image_of_mem φ hω⟩⟩
      unfold incidenceVec
      simp [← hφξ i, hinj.eq_iff]
    · change inducedPhi φ B (gLin (incidenceVec (B.map φ) ξ')) = incidenceVec (B.map φ) ξ'
      ext ⟨i, ⟨ω', hω'⟩⟩
      dsimp only [inducedPhi, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (ξ i)]
      · rw [bEval_mem B _ i (hξT i)]
        change (if φ (ξ i) = ω' then
          incidenceVec (B.map φ) ξ' ⟨i, ⟨φ (ξ i), Finset.mem_image_of_mem φ (hξT i)⟩⟩ else 0) =
          incidenceVec (B.map φ) ξ' ⟨i, ⟨ω', hω'⟩⟩
        unfold incidenceVec
        by_cases hEq : φ (ξ i) = ω'
        · have h1 : ξ' i = φ (ξ i) := (hφξ i).symm
          have h2 : ξ' i = ω' := h1.trans hEq
          change (if φ (ξ i) = ω' then (if ξ' i = φ (ξ i) then (1 : ℚ) else 0) else 0) =
            if ξ' i = ω' then 1 else 0
          simp [hEq, h1]
        · change (if φ (ξ i) = ω' then (if ξ' i = φ (ξ i) then (1 : ℚ) else 0) else 0) =
            if ξ' i = ω' then 1 else 0
          have hne : ξ' i ≠ ω' := fun h => hEq ((hφξ i).trans h)
          simp [hEq, hne]
      · intro ω hω hne
        have h0 : gLin (incidenceVec (B.map φ) ξ') ⟨i, ⟨ω, hω⟩⟩ = 0 := by
          change incidenceVec (B.map φ) ξ' ⟨i, ⟨φ ω, Finset.mem_image_of_mem φ hω⟩⟩ = 0
          unfold incidenceVec
          rw [← hφξ i]
          exact ite_eq_right_iff.mpr fun h => absurd (hinj h).symm hne
        simp [bEval_mem B _ i hω, h0]
      · intro hnot; exact absurd (hξT i) hnot

private theorem rem_2_10_rank_face_iso_aux {d n : ℕ} [Fact (Nat.Prime 2)] (B : BlockConfig d n) :
    ∃ B' : BlockConfig B.rank n,
      B'.size = B.size ∧
      AffIso (CTP B) (CTP B') ∧
      AffIso (CTP B) (fullCTP B.rank n ∩ (subspaceL B' : Set (FullVec B.rank n))) := by
  classical
  have hb := Module.Basis.ofVectorSpace (ZMod 2) B.ambientSpan
  have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) B.ambientSpan) :=
    Finite.of_injective hb hb.injective
  have : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) B.ambientSpan) :=
    Fintype.ofFinite _
  have hcard :
      Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) B.ambientSpan) = B.rank :=
    (Module.finrank_eq_card_basis hb).symm
  let b : Module.Basis (Fin B.rank) (ZMod 2) B.ambientSpan :=
    hb.reindex (Fintype.equivFinOfCardEq hcard)
  let e : F2Vec B.rank ≃ₗ[ZMod 2] B.ambientSpan := b.equivFun.symm
  let ι : F2Vec B.rank →ₗ[ZMod 2] F2Vec d := B.ambientSpan.subtype.comp e.toLinearMap
  have hι : Function.Injective ι :=
    (Submodule.subtype_injective B.ambientSpan).comp e.injective
  let pre : ∀ i : Fin n, F2Vec d → F2Vec B.rank := fun _ ω =>
    if h : ω ∈ B.ambientSpan then e.symm ⟨ω, h⟩ else 0
  let B' : BlockConfig B.rank n := {
    blocks := fun i => (B.blocks i).image (pre i)
    nonempty := fun i => (B.nonempty i).image (pre i)
  }
  have hmap : B'.map ι = B := by
    ext i ω
    simp only [BlockConfig.map, B', Finset.mem_image]
    constructor
    · rintro ⟨ω', ⟨u, hu, rfl⟩, rfl⟩
      have hu_span : u ∈ B.ambientSpan := Submodule.subset_span ⟨i, hu⟩
      have hEq : ι (pre i u) = u := by simp [pre, hu_span, ι]
      rwa [hEq]
    · intro hω
      have hω_span : ω ∈ B.ambientSpan := Submodule.subset_span ⟨i, hω⟩
      refine ⟨pre i ω, ⟨ω, hω, rfl⟩, ?_⟩
      simp [pre, hω_span, ι]
  have hiso : AffIso (CTP B') (CTP B) := by
    have h := rem_2_10_inj_iso ι hι B'
    rwa [hmap] at h
  have hsize : B'.size = B.size := by
    have hsz : (B'.map ι).size = B'.size := by
      unfold BlockConfig.size BlockConfig.map
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.card_image_of_injective (B'.blocks i) hι
    rw [← hsz, hmap]
  exact ⟨B', hsize, hiso.symm, hiso.symm.trans (rem_2_7_face_iso B').symm⟩

/-- **Remark 2.10 (Reduction to `d = rank(B)` and Face of Full CTP):** Every block configuration
`B : BlockConfig d n` compresses without size increase to a block configuration `B'` over
`𝔽₂^{B.rank}` with `B'.size = B.size`, `AffIso (CTP B) (CTP B')`, and
`AffIso (CTP B) (fullCTP B.rank n ∩ subspaceL B')`. -/
theorem rem_2_10_rank_face_iso {d n : ℕ} (B : BlockConfig d n) :
    ∃ B' : BlockConfig B.rank n,
      B'.size = B.size ∧
      AffIso (CTP B) (CTP B') ∧
      AffIso (CTP B) (fullCTP B.rank n ∩ (subspaceL B' : Set (FullVec B.rank n))) :=
  @rem_2_10_rank_face_iso_aux d n ⟨Nat.prime_two⟩ B

/-- Transversal `σ`-shift of a block configuration `B` (`(σ ⊕ B)(i) = B(i) + σ_i`,
Remark 2.12). -/
def BlockConfig.shift {d n : ℕ} (σ : Fin n → F2Vec d) (B : BlockConfig d n) : BlockConfig d n where
  blocks := fun i => (B.blocks i).image (fun ω => ω + σ i)
  nonempty := fun i => (B.nonempty i).image _

/-- Every shifted block `B.shift σ` has the exact same total size as `B`. -/
theorem BlockConfig.shift_size {d n : ℕ} (σ : Fin n → F2Vec d) (B : BlockConfig d n) :
    (B.shift σ).size = B.size := by
  unfold BlockConfig.size BlockConfig.shift
  refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (add_left_injective (σ i))

/-- Involution helper: `(ω + v) + v = ω` in `𝔽₂^d`. -/
@[simp] theorem f2_add_add_cancel {d : ℕ} (ω v : F2Vec d) : (ω + v) + v = ω := by
  ext k
  have hz : (v k) + (v k) = 0 := by
    rcases zmod2_eq_zero_or_one (v k) with h | h
    · simp [h]
    · simp [h]; decide
  simp only [Pi.add_apply]
  rw [add_assoc, hz, add_zero]

/-- Coordinate bijection `BVec B ≃ₗ[ℚ] BVec (B.shift σ)` permuting each block `i` by `+ σ_i`
(Remark 2.12). -/
def shiftVecEquiv {d n : ℕ} (σ : Fin n → F2Vec d) (B : BlockConfig d n) :
    BVec B ≃ₗ[ℚ] BVec (B.shift σ) where
  toFun x c := x ⟨c.1, ⟨c.2.1 + σ c.1, by
    obtain ⟨ω, hω, hEq⟩ := Finset.mem_image.mp c.2.2
    have hEq' : c.2.1 + σ c.1 = ω := by rw [← hEq, f2_add_add_cancel]
    exact hEq' ▸ hω⟩⟩
  invFun y c := y ⟨c.1, ⟨c.2.1 + σ c.1, Finset.mem_image_of_mem _ c.2.2⟩⟩
  left_inv x := by
    ext c
    simp only [f2_add_add_cancel]
  right_inv y := by
    ext c
    simp only [f2_add_add_cancel]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `shiftVecEquiv σ B` sends `TP B` onto `TP (B.shift σ)`. -/
theorem shiftVecEquiv_image_tp {d n : ℕ} (σ : Fin n → F2Vec d) (B : BlockConfig d n) :
    shiftVecEquiv σ B '' TP B = TP (B.shift σ) := by
  unfold TP
  change (shiftVecEquiv σ B).toAffineMap '' convexHull ℚ _ = _
  rw [(shiftVecEquiv σ B).toAffineMap.image_convexHull, ← Set.image_comp]
  congr 1
  ext y
  simp only [Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨ξ, hξT, rfl⟩
    refine ⟨fun i => ξ i + σ i, fun i => Finset.mem_image_of_mem _ (hξT i), ?_⟩
    ext ⟨i, ⟨ω', hω'⟩⟩
    have hEq : (ξ i = ω' + σ i) ↔ (ξ i + σ i = ω') := by
      constructor <;> intro h <;> [rw [h, f2_add_add_cancel]; rw [← h, f2_add_add_cancel]]
    change incidenceVec (B.shift σ) (fun i => ξ i + σ i) ⟨i, ⟨ω', hω'⟩⟩ =
      incidenceVec B ξ ⟨i, ⟨ω' + σ i, _⟩⟩
    unfold incidenceVec
    simp [hEq]
  · rintro ⟨ξ', hξT', rfl⟩
    have hT : B.IsTransversal (fun i => ξ' i + σ i) := fun i => by
      obtain ⟨ω, hω, hEq⟩ := Finset.mem_image.mp (hξT' i)
      have h' : ξ' i + σ i = ω := by rw [← hEq, f2_add_add_cancel]
      simpa [h'] using hω
    refine ⟨fun i => ξ' i + σ i, hT, ?_⟩
    ext ⟨i, ⟨ω', hω'⟩⟩
    have hEq : (ξ' i + σ i = ω' + σ i) ↔ (ξ' i = ω') := (add_left_injective (σ i)).eq_iff
    change incidenceVec B (fun i => ξ' i + σ i) ⟨i, ⟨ω' + σ i, _⟩⟩ =
      incidenceVec (B.shift σ) ξ' ⟨i, ⟨ω', hω'⟩⟩
    unfold incidenceVec
    simp [hEq]

/-- **Remark 2.12 (Cyclic `σ`-Shift Automorphism):** Whenever `IsCyclic σ` (`∑ i, σ i = 0`),
`shiftVecEquiv σ B` sends `CTP B` onto `CTP (B.shift σ)` and induces an affine isomorphism
`CTP B ≃aff CTP (B.shift σ)`. -/
theorem rem_2_12_cyclic_shift {d n : ℕ} {σ : Fin n → F2Vec d} (hσ : IsCyclic σ)
    (B : BlockConfig d n) :
    shiftVecEquiv σ B '' CTP B = CTP (B.shift σ) ∧ AffIso (CTP B) (CTP (B.shift σ)) := by
  have himg : shiftVecEquiv σ B '' CTP B = CTP (B.shift σ) := by
    unfold CTP
    change (shiftVecEquiv σ B).toAffineMap '' convexHull ℚ _ = _
    rw [(shiftVecEquiv σ B).toAffineMap.image_convexHull, ← Set.image_comp]
    congr 1
    ext y
    simp only [Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
      refine ⟨fun i => ξ i + σ i, ⟨fun i => Finset.mem_image_of_mem _ (hξT i), ?_⟩, ?_⟩
      · unfold IsCyclic; rw [Finset.sum_add_distrib, hξC, hσ, add_zero]
      · ext ⟨i, ⟨ω', hω'⟩⟩
        have hEq : (ξ i = ω' + σ i) ↔ (ξ i + σ i = ω') := by
          constructor <;> intro h <;> [rw [h, f2_add_add_cancel]; rw [← h, f2_add_add_cancel]]
        change incidenceVec (B.shift σ) (fun i => ξ i + σ i) ⟨i, ⟨ω', hω'⟩⟩ =
          incidenceVec B ξ ⟨i, ⟨ω' + σ i, _⟩⟩
        unfold incidenceVec
        simp [hEq]
    · rintro ⟨ξ', ⟨hξT', hξC'⟩, rfl⟩
      have hT : B.IsTransversal (fun i => ξ' i + σ i) := fun i => by
        obtain ⟨ω, hω, hEq⟩ := Finset.mem_image.mp (hξT' i)
        have h' : ξ' i + σ i = ω := by rw [← hEq, f2_add_add_cancel]
        simpa [h'] using hω
      have hC : IsCyclic (fun i => ξ' i + σ i) := by
        unfold IsCyclic; rw [Finset.sum_add_distrib, hξC', hσ, add_zero]
      refine ⟨fun i => ξ' i + σ i, ⟨hT, hC⟩, ?_⟩
      ext ⟨i, ⟨ω', hω'⟩⟩
      have hEq : (ξ' i + σ i = ω' + σ i) ↔ (ξ' i = ω') := (add_left_injective (σ i)).eq_iff
      change incidenceVec B (fun i => ξ' i + σ i) ⟨i, ⟨ω' + σ i, _⟩⟩ =
        incidenceVec (B.shift σ) ξ' ⟨i, ⟨ω', hω'⟩⟩
      unfold incidenceVec
      simp [hEq]
  refine ⟨himg, ?_⟩
  exact ⟨(shiftVecEquiv σ B).toAffineMap, (shiftVecEquiv σ B).symm.toAffineMap,
    fun x hx => ⟨himg ▸ ⟨x, hx, rfl⟩, (shiftVecEquiv σ B).symm_apply_apply x⟩,
    fun y hy => ⟨by
      rw [← himg] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa using hx, (shiftVecEquiv σ B).apply_symm_apply y⟩⟩

/-- Coordinate `σ`-shift automorphism on `FullVec d n` (`x^i_ω ↦ x^i_{ω + σ_i}`). -/
def fullSigmaShift {d n : ℕ} (σ : Fin n → F2Vec d) : FullVec d n ≃ₗ[ℚ] FullVec d n where
  toFun x i ω := x i (ω + σ i)
  invFun x i ω := x i (ω + σ i)
  left_inv x := by ext i ω; simp [f2_add_add_cancel]
  right_inv x := by ext i ω; simp [f2_add_add_cancel]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When `IsCyclic σ`, `fullSigmaShift σ` maps `fullCTP d n` onto itself (and `fullTP d n` onto
itself for all `σ`). -/
theorem fullSigmaShift_preserves {d n : ℕ} (σ : Fin n → F2Vec d) :
    fullSigmaShift σ '' fullTP d n = fullTP d n ∧
      (IsCyclic σ → fullSigmaShift σ '' fullCTP d n = fullCTP d n) := by
  refine ⟨?_, fun hσ => ?_⟩
  · unfold fullTP
    change (fullSigmaShift σ).toAffineMap '' convexHull ℚ _ = _
    rw [(fullSigmaShift σ).toAffineMap.image_convexHull, ← Set.range_comp]
    congr 1; ext y
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨ξ, rfl⟩
      refine ⟨fun i => ξ i + σ i, ?_⟩
      ext i ω
      change fullIncidenceVec (fun i => ξ i + σ i) i ω = fullIncidenceVec ξ i (ω + σ i)
      unfold fullIncidenceVec
      have hEq : (ξ i = ω + σ i) ↔ (ξ i + σ i = ω) := by
        constructor <;> intro h <;> [rw [h, f2_add_add_cancel]; rw [← h, f2_add_add_cancel]]
      simp [hEq]
    · rintro ⟨ξ', rfl⟩
      refine ⟨fun i => ξ' i + σ i, ?_⟩
      ext i ω
      change fullIncidenceVec (fun i => ξ' i + σ i) i (ω + σ i) = fullIncidenceVec ξ' i ω
      unfold fullIncidenceVec
      simp [(add_left_injective (σ i)).eq_iff]
  · unfold fullCTP
    change (fullSigmaShift σ).toAffineMap '' convexHull ℚ _ = _
    rw [(fullSigmaShift σ).toAffineMap.image_convexHull, ← Set.image_comp]
    congr 1; ext y
    simp only [Set.mem_image, fullCT, Function.comp_apply]
    constructor
    · rintro ⟨ξ, hξC, rfl⟩
      refine ⟨fun i => ξ i + σ i, ?_, ?_⟩
      · change (∑ i : Fin n, (ξ i + σ i)) = 0
        have hξC' : (∑ i : Fin n, ξ i) = 0 := hξC
        rw [Finset.sum_add_distrib, hξC', hσ, add_zero]
      · ext i ω
        change fullIncidenceVec (fun i => ξ i + σ i) i ω = fullIncidenceVec ξ i (ω + σ i)
        unfold fullIncidenceVec
        have hEq : (ξ i = ω + σ i) ↔ (ξ i + σ i = ω) := by
          constructor <;> intro h <;> [rw [h, f2_add_add_cancel]; rw [← h, f2_add_add_cancel]]
        simp [hEq]
    · rintro ⟨ξ', hξC', rfl⟩
      refine ⟨fun i => ξ' i + σ i, ?_, ?_⟩
      · change (∑ i : Fin n, (ξ' i + σ i)) = 0
        have hξC'' : (∑ i : Fin n, ξ' i) = 0 := hξC'
        rw [Finset.sum_add_distrib, hξC'', hσ, add_zero]
      · ext i ω
        change fullIncidenceVec (fun i => ξ' i + σ i) i (ω + σ i) = fullIncidenceVec ξ' i ω
        unfold fullIncidenceVec
        simp [(add_left_injective (σ i)).eq_iff]

/-! ## Section 3: Odd-Set Inequalities, LOS Inequalities, and Facets (Paper §4) -/

/-- Constructive `ℚ`-separation: if `x` is outside the convex hull of a finite family of points
`v : Fin k → (Fin D → ℚ)`, `farkas_homogeneous_iff` yields a hyperplane `(c, β)` separating `x`
strictly from `Set.range v`. -/
theorem not_mem_convexHull_fin_sep {D k : ℕ} (v : Fin k → (Fin D → ℚ))
    {x : Fin D → ℚ} (hx : x ∉ convexHull ℚ (Set.range v)) :
    ∃ (c : Fin D → ℚ) (β : ℚ), (∀ i : Fin k, ∑ j : Fin D, c j * v i j ≤ β) ∧
      β < ∑ j : Fin D, c j * x j := by
  classical
  let w : Fin k → Fin (D + 1) → ℚ := fun i => Fin.cons 1 (v i)
  let x' : Fin (D + 1) → ℚ := Fin.cons 1 x
  let A : Matrix (Fin k) (Fin (D + 1)) ℚ := Matrix.of w
  have hno : ¬ ∃ y : Fin k → ℚ, (∀ i, 0 ≤ y i) ∧ Aᵀ *ᵥ y = x' := by
    rintro ⟨y, hy0, hyEq⟩
    have h0 : ∑ i : Fin k, y i = 1 := by
      have h := congrFun hyEq 0
      simpa [A, Matrix.mulVec, dotProduct, w, x'] using h
    have hxEq : (Finset.univ : Finset (Fin k)).centerMass y v = x := by
      rw [Finset.centerMass, h0, inv_one, one_smul]
      ext j
      have hj := congrFun hyEq j.succ
      simpa [A, Matrix.mulVec, dotProduct, w, x', Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm] using hj
    apply hx
    rw [← hxEq]
    refine Finset.centerMass_mem_convexHull _ (fun i _ => hy0 i) ?_ (fun i _ => Set.mem_range_self i)
    linarith
  have hnot := (farkas_homogeneous_iff A x').not.mpr hno
  push Not at hnot
  rcases hnot with ⟨a, haA, haPos⟩
  refine ⟨fun j => a j.succ, -a 0, fun i => ?_, ?_⟩
  · have hi := haA i
    have hi' : a 0 + ∑ j : Fin D, a j.succ * v i j ≤ 0 := by
      simpa [A, Matrix.mulVec, dotProduct, w, Fin.sum_univ_succ, mul_comm] using hi
    linarith
  · have hx'' : 0 < a 0 + ∑ j : Fin D, a j.succ * x j := by
      simpa [dotProduct, x', Fin.sum_univ_succ, mul_comm (a _)] using haPos
    linarith

/-- Odd-set inequality sum `∑ i ∈ I, (1 - x i) + ∑ i ∉ I, x i` on `Fin n → ℚ`. -/
def osSum {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ℚ) : ℚ :=
  ∑ i ∈ I, (1 - x i) + ∑ i ∈ Iᶜ, x i

private theorem natCast_zmod2_eq_zero_iff_even (k : ℕ) : (k : ZMod 2) = 0 ↔ Even k := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hz : (k : ZMod 2) = 0 := by
      rw [hm]; push_cast
      rw [show (m : ZMod 2) + m = 2 * m from by ring, h2, zero_mul]
    rw [hz]
    exact iff_of_true rfl ⟨m, hm⟩
  · have hz : (k : ZMod 2) = 1 := by
      rw [hm]; push_cast; rw [h2, zero_mul, zero_add]
    rw [hz]
    exact iff_of_false one_ne_zero (fun ⟨t, ht⟩ => by omega)

private theorem zmod2_sum_eq_zero_iff_even {n : ℕ} (S : Finset (Fin n)) :
    (∑ i : Fin n, (if i ∈ S then (1 : ZMod 2) else 0)) = 0 ↔ Even S.card := by
  have hs : (∑ i : Fin n, (if i ∈ S then (1 : ZMod 2) else 0)) = (S.card : ZMod 2) := by
    simp [Finset.sum_ite_mem]
  rw [hs, natCast_zmod2_eq_zero_iff_even]

private theorem even_polytope_subset_hrep (n : ℕ) :
    parityPolytope n ⊆ {x : Fin n → ℚ |
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ I : Finset (Fin n), Odd I.card → 1 ≤ osSum I x} := by
  let H : Set (Fin n → ℚ) := {x |
    (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ I : Finset (Fin n), Odd I.card → 1 ≤ osSum I x}
  have hM : ∀ z : Fin n → ZMod 2,
      (Matrix.of fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod 2)) *ᵥ z = 0 ↔ ∑ i, z i = 0 := by
    intro z; constructor
    · intro h; simpa [Matrix.mulVec, dotProduct] using congrFun h 0
    · intro h; ext r; fin_cases r; simpa [Matrix.mulVec, dotProduct] using h
  have hConvH : Convex ℚ H := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ⟨?_, ?_⟩, fun I hI => ?_⟩
    · change 0 ≤ a * x i + b * y i; nlinarith [(hx.1 i).1, (hy.1 i).1]
    · change a * x i + b * y i ≤ 1; nlinarith [(hx.1 i).2, (hy.1 i).2]
    · have hid : osSum I (a • x + b • y) = a * osSum I x + b * osSum I y := by
        simp only [osSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsub : ∀ i, 1 - (a * x i + b * y i) = a * (1 - x i) + b * (1 - y i) := fun i => by
          calc 1 - (a * x i + b * y i) = (a + b) - (a * x i + b * y i) := by rw [hab]
            _ = a * (1 - x i) + b * (1 - y i) := by ring
        simp_rw [hsub, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hid]; nlinarith [hx.2 I hI, hy.2 I hI]
  apply convexHull_min _ hConvH
  rintro _ ⟨z, hz, rfl⟩
  rw [hM] at hz
  refine ⟨fun i => by dsimp only; split_ifs <;> norm_num, fun I hI => ?_⟩
  let cnt : ℕ :=
    ∑ i ∈ I, (if z i = 1 then 0 else 1) + ∑ i ∈ Iᶜ, (if z i = 1 then 1 else 0)
  have hcntQ : (cnt : ℚ) = osSum I (fun i => if z i = 1 then 1 else 0) := by
    simp only [cnt, osSum, Nat.cast_add, Nat.cast_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> split_ifs <;> norm_num
  have hcntMod : (cnt : ZMod 2) = 1 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    have ht1 : ∀ i, ((if z i = 1 then (0 : ℕ) else 1 : ℕ) : ZMod 2) = 1 + z i := fun i => by
      rcases zmod2_eq_zero_or_one (z i) with h | h <;> simp [h, h11]
    have ht2 : ∀ i, ((if z i = 1 then (1 : ℕ) else 0 : ℕ) : ZMod 2) = z i := fun i => by
      rcases zmod2_eq_zero_or_one (z i) with h | h <;> simp [h]
    have hsum : (cnt : ZMod 2) = (I.card : ZMod 2) + ∑ i : Fin n, z i := by
      simp only [cnt, Nat.cast_add, Nat.cast_sum]
      simp_rw [ht1, ht2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [add_assoc, Finset.sum_add_sum_compl]
    rw [hsum, hz, add_zero]
    rcases hI with ⟨t, ht⟩
    rw [ht]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have hne0 : cnt ≠ 0 := fun h0 => by rw [h0] at hcntMod; norm_num at hcntMod
  rw [← hcntQ]
  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne0)

private theorem exists_sep_even_sub {n : ℕ} (x : Fin n → ℚ) (hxnot : x ∉ parityPolytope n) :
    ∃ (c : Fin n → ℚ) (β : ℚ),
      (∀ z : Fin n → ZMod 2, ∑ i, z i = 0 → ∑ i, c i * (if z i = 1 then (1 : ℚ) else 0) ≤ β) ∧
      β < ∑ i, c i * x i := by
  classical
  let Z := {z : Fin n → ZMod 2 // ∑ i, z i = 0}
  obtain ⟨e⟩ : ∃ _ : Fin (Fintype.card Z) ≃ Z, True := ⟨(Fintype.equivFin Z).symm, trivial⟩
  let v : Fin (Fintype.card Z) → (Fin n → ℚ) := fun j i => if (e j).1 i = 1 then 1 else 0
  have hrange : Set.range v = {y | ∃ z : Fin n → ZMod 2,
      (Matrix.of fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod 2)) *ᵥ z = 0 ∧
      y = fun i => if z i = 1 then 1 else 0} := by
    ext y; constructor
    · rintro ⟨j, rfl⟩
      refine ⟨(e j).1, ?_, rfl⟩
      ext r; fin_cases r; simpa [Matrix.mulVec, dotProduct] using (e j).2
    · rintro ⟨z, hz, rfl⟩
      have hz' : ∑ i, z i = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hz 0
      refine ⟨e.symm ⟨z, hz'⟩, ?_⟩
      ext i; simp [v]
  have hxnot' : x ∉ convexHull ℚ (Set.range v) := by rw [hrange]; exact hxnot
  rcases not_mem_convexHull_fin_sep v hxnot' with ⟨c, β, hcVert, hxGt⟩
  refine ⟨c, β, fun z hz => ?_, hxGt⟩
  simpa [v] using hcVert (e.symm ⟨z, hz⟩)

/-- **Remark 4.1(1):** Full H-representation of the even-parity polytope `EVEN(n)` by bounds
`0 ≤ x i ≤ 1` and all odd-set inequalities `osSum I x ≥ 1` (`Odd I.card`). -/
theorem rem_4_1_even_hrep (n : ℕ) :
    parityPolytope n = {x : Fin n → ℚ |
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ I : Finset (Fin n), Odd I.card → 1 ≤ osSum I x} := by
  classical
  refine Set.Subset.antisymm (even_polytope_subset_hrep n) fun x hx => ?_
  by_contra hxnot
  rcases exists_sep_even_sub x hxnot with ⟨c, β, hzBound, hxGt⟩
  let I0 : Finset (Fin n) := Finset.univ.filter fun i => 0 < c i
  have hI0sum : ∀ S : Finset (Fin n), Even S.card → ∑ i ∈ S, c i ≤ β := fun S hS => by
    let z : Fin n → ZMod 2 := fun i => if i ∈ S then 1 else 0
    have h := hzBound z ((zmod2_sum_eq_zero_iff_even S).mpr hS)
    have hs : ∑ i, c i * (if z i = 1 then (1 : ℚ) else 0) = ∑ i ∈ S, c i := by
      have : ∀ i, c i * (if z i = 1 then (1 : ℚ) else 0) = if i ∈ S then c i else 0 := fun i => by
        by_cases hi : i ∈ S <;> simp [z, hi]
      simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
    rwa [hs] at h
  let s0 : ℚ := ∑ i ∈ I0, c i; let sx : ℚ := ∑ i : Fin n, c i * x i
  let rhs : ℚ := ∑ i ∈ I0, |c i| * (1 - x i) + ∑ i ∈ I0ᶜ, |c i| * x i
  have hdiff : s0 - sx = rhs := by
    have hsplit : sx = ∑ i ∈ I0, c i * x i + ∑ i ∈ I0ᶜ, c i * x i := (Finset.sum_add_sum_compl I0 _).symm
    have ht1 : ∑ i ∈ I0, (c i - c i * x i) = ∑ i ∈ I0, |c i| * (1 - x i) :=
      Finset.sum_congr rfl fun i hi => by rw [abs_of_pos (Finset.mem_filter.mp hi).2]; ring
    have ht2 : ∑ i ∈ I0ᶜ, (-(c i * x i)) = ∑ i ∈ I0ᶜ, |c i| * x i :=
      Finset.sum_congr rfl fun i hi => by rw [abs_of_nonpos (by simpa [I0] using hi)]; ring
    have h1 := Finset.sum_sub_distrib (f := c) (g := fun i => c i * x i) (s := I0)
    have h2 := Finset.sum_neg_distrib (f := fun i => c i * x i) (s := I0ᶜ)
    change s0 - sx = rhs; dsimp only [s0, sx, rhs] at *; linarith only [hsplit, ht1, ht2, h1, h2]
  have hlt : β < sx := hxGt
  rcases Nat.even_or_odd I0.card with hEven | hOdd
  · have hpos : 0 ≤ rhs := add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
        (by linarith [(hx.1 i).2])) (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hx.1 i).1)
    exact lt_irrefl sx (lt_of_le_of_lt (by linarith only [hpos, hdiff] : sx ≤ s0)
      (lt_of_le_of_lt (hI0sum I0 hEven) hlt))
  · have hneU : (Finset.univ : Finset (Fin n)).Nonempty := by
      rcases hOdd with ⟨k, _⟩; rcases Finset.card_pos.mp (by omega : 0 < I0.card) with ⟨i0, _⟩
      exact ⟨i0, Finset.mem_univ _⟩
    rcases Finset.exists_min_image (Finset.univ : Finset (Fin n)) (fun i => |c i|) hneU with ⟨k0, _, hk0min⟩
    have hminSum : |c k0| * osSum I0 x ≤ rhs := by
      rw [osSum, mul_add, Finset.mul_sum, Finset.mul_sum]
      exact add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hk0min i (Finset.mem_univ i))
          (by linarith [(hx.1 i).2])) (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hk0min i (Finset.mem_univ i)) (hx.1 i).1)
    have hminOne : |c k0| ≤ s0 - sx :=
      hdiff ▸ le_trans (by simpa using mul_le_mul_of_nonneg_left (hx.2 I0 hOdd) (abs_nonneg _)) hminSum
    by_cases hk0 : k0 ∈ I0
    · have hEven : Even (I0.erase k0).card := by
        rw [Finset.card_erase_of_mem hk0]; rcases hOdd with ⟨t, _⟩; exact ⟨t, by omega⟩
      have hle : s0 - c k0 ≤ β := by rw [← Finset.sum_erase_eq_sub hk0 (f := c)]; exact hI0sum _ hEven
      have hc1 : c k0 ≤ s0 - sx := (abs_of_pos (Finset.mem_filter.mp hk0).2) ▸ hminOne
      exact lt_irrefl sx (lt_of_le_of_lt (by linarith only [hc1] : sx ≤ s0 - c k0) (lt_of_le_of_lt hle hlt))
    · have hEven : Even (insert k0 I0).card := by
        rw [Finset.card_insert_of_notMem hk0]; rcases hOdd with ⟨t, _⟩; exact ⟨t + 1, by omega⟩
      have hle : s0 + c k0 ≤ β := by
        rw [show s0 + c k0 = ∑ i ∈ insert k0 I0, c i by rw [Finset.sum_insert hk0]; ring]; exact hI0sum _ hEven
      have hc1 : -c k0 ≤ s0 - sx := (abs_of_nonpos (by simpa [I0] using hk0)) ▸ hminOne
      exact lt_irrefl sx (lt_of_le_of_lt (by linarith only [hc1] : sx ≤ s0 + c k0) (lt_of_le_of_lt hle hlt))

/-- Coefficient vector on `FullVec d n` of the lifted odd-set inequality `LOS(η, I)`. -/
def losVec {d n : ℕ} (η : F2Vec d) (I : Finset (Fin n)) : FullVec d n :=
  fun i ω => if i ∈ I then (if f2Dot η ω = 0 then 1 else 0)
    else (if f2Dot η ω = 1 then 1 else 0)

/-- Evaluation of the lifted odd-set inequality `LOS(η, I)` on `FullVec d n` (Paper `(LOS)`). -/
def losEval {d n : ℕ} (η : F2Vec d) (I : Finset (Fin n)) (x : FullVec d n) : ℚ :=
  ∑ i ∈ I, (∑ ω : F2Vec d, if f2Dot η ω = 0 then x i ω else 0) +
    ∑ i ∈ Iᶜ, (∑ ω : F2Vec d, if f2Dot η ω = 1 then x i ω else 0)

/-- Evaluation of `losVec η I` matches `losEval η I`. -/
theorem losEval_eq_sum_losVec {d n : ℕ} (η : F2Vec d) (I : Finset (Fin n)) (x : FullVec d n) :
    losEval η I x = ∑ i : Fin n, ∑ ω : F2Vec d, losVec η I i ω * x i ω := by
  classical
  unfold losEval
  rw [← Finset.sum_add_sum_compl I (fun i => ∑ ω : F2Vec d, losVec η I i ω * x i ω)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun ω _ => ?_
    by_cases h0 : f2Dot η ω = 0 <;> simp [losVec, hi, h0]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun ω _ => ?_
    have hiI : i ∉ I := Finset.mem_compl.mp hi
    by_cases h1 : f2Dot η ω = 1 <;> simp [losVec, hiI, h1]

/-- Coefficient vector on `BVec B` of `LOS(η, I)` restricted to `B` (`BlockConfig d n`). -/
def losBVec {d n : ℕ} (B : BlockConfig d n) (η : F2Vec d) (I : Finset (Fin n)) : BVec B :=
  fun c => losVec η I c.1 c.2.1

/-- Evaluation of `LOS(η, I)` on `BVec B`. -/
def losEvalB {d n : ℕ} (B : BlockConfig d n) (η : F2Vec d) (I : Finset (Fin n))
    (x : BVec B) : ℚ :=
  ∑ i ∈ I, (∑ ω ∈ B.blocks i, if f2Dot η ω = 0 then bEval B x i ω else 0) +
    ∑ i ∈ Iᶜ, (∑ ω ∈ B.blocks i, if f2Dot η ω = 1 then bEval B x i ω else 0)

/-- `losEvalB B η I x` equals `losEval η I (embedL B x)` (Paper §4 observation). -/
theorem losEvalB_eq_losEval_embedL {d n : ℕ} (B : BlockConfig d n) (η : F2Vec d)
    (I : Finset (Fin n)) (x : BVec B) :
    losEvalB B η I x = losEval η I (embedL B x) := by
  classical
  simp only [losEvalB, losEval, embedL, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_subset (Finset.subset_univ (B.blocks i)) fun ω _ hω => by
      simp [bEval, hω]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_subset (Finset.subset_univ (B.blocks i)) fun ω _ hω => by
      simp [bEval, hω]

/-- Every `LOS(η, I)` inequality (`Odd I.card`) is valid for `fullCTP d n`. -/
theorem los_valid_fullCTP {d n : ℕ} (η : F2Vec d) {I : Finset (Fin n)} (hI : Odd I.card)
    {x : FullVec d n} (hx : x ∈ fullCTP d n) : 1 ≤ losEval η I x := by
  classical
  let H : Set (FullVec d n) := {y | 1 ≤ losEval η I y}
  have hConv : Convex ℚ H := by
    intro y hy z hz a b ha hb hab
    change 1 ≤ losEval η I (a • y + b • z)
    have hlin : losEval η I (a • y + b • z) = a * losEval η I y + b * losEval η I z := by
      simp only [losEval_eq_sum_losVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by ring
    rw [hlin]
    nlinarith [show (1 : ℚ) ≤ losEval η I y from hy, show (1 : ℚ) ≤ losEval η I z from hz]
  refine (convexHull_min ?_ hConv) hx
  rintro _ ⟨ξ, hξC, rfl⟩
  change 1 ≤ losEval η I (fullIncidenceVec ξ)
  have hdotSum : ∑ i : Fin n, f2Dot η (ξ i) = 0 := by
    have : ∑ i : Fin n, f2Dot η (ξ i) = f2Dot η (∑ i : Fin n, ξ i) := by
      change ∑ i : Fin n, f2DotLin η (ξ i) = f2DotLin η (∑ i : Fin n, ξ i)
      rw [map_sum]
    rw [this, show ∑ i : Fin n, ξ i = 0 from hξC]
    change f2DotLin η 0 = 0
    exact map_zero _
  let cnt : ℕ :=
    ∑ i ∈ I, (if f2Dot η (ξ i) = 0 then 1 else 0) +
      ∑ i ∈ Iᶜ, (if f2Dot η (ξ i) = 1 then 1 else 0)
  have hcntQ : (cnt : ℚ) = losEval η I (fullIncidenceVec ξ) := by
    simp only [cnt, losEval, fullIncidenceVec, Nat.cast_add, Nat.cast_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [Finset.sum_eq_single (ξ i)]
      · simp
      · intro ω _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single (ξ i)]
      · simp
      · intro ω _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hcntMod : (cnt : ZMod 2) = 1 := by
    have ht1 : ∀ i, ((if f2Dot η (ξ i) = 0 then (1 : ℕ) else 0 : ℕ) : ZMod 2) =
        1 + f2Dot η (ξ i) := fun i => by
      rcases zmod2_eq_zero_or_one (f2Dot η (ξ i)) with h | h <;> rw [h] <;> norm_num
      exact (show (1 : ZMod 2) + 1 = 0 from rfl).symm
    have ht2 : ∀ i, ((if f2Dot η (ξ i) = 1 then (1 : ℕ) else 0 : ℕ) : ZMod 2) =
        f2Dot η (ξ i) := fun i => by
      rcases zmod2_eq_zero_or_one (f2Dot η (ξ i)) with h | h <;> rw [h] <;> norm_num
    have hsum : (cnt : ZMod 2) = (I.card : ZMod 2) + ∑ i : Fin n, f2Dot η (ξ i) := by
      simp only [cnt, Nat.cast_add, Nat.cast_sum]
      simp_rw [ht1, ht2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [add_assoc, Finset.sum_add_sum_compl]
    rw [hsum, hdotSum, add_zero]
    rcases hI with ⟨t, ht⟩
    rw [ht]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have hne0 : cnt ≠ 0 := fun h0 => by rw [h0] at hcntMod; norm_num at hcntMod
  rw [← hcntQ]
  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne0)

/-- Every `LOS(η, I)` inequality (`Odd I.card`) is valid for `CTP B`. -/
theorem los_valid_ctp {d n : ℕ} (B : BlockConfig d n) (η : F2Vec d) {I : Finset (Fin n)}
    (hI : Odd I.card) {x : BVec B} (hx : x ∈ CTP B) : 1 ≤ losEvalB B η I x := by
  rw [losEvalB_eq_losEval_embedL]
  exact los_valid_fullCTP η hI ((embedL_mem_fullCTP_iff B x).mpr hx)

/-- **Proposition 4.2:** For every block configuration `B` in `𝔽₂^d`, `CTP B` is the convex hull
of all `0/1`-vectors in `TP B` that satisfy all `LOS` inequalities associated with the standard
basis vectors `f2Unit 0, ..., f2Unit (d - 1)`. -/
theorem prop_4_2_los_characterization {d n : ℕ} (B : BlockConfig d n) :
    CTP B = convexHull ℚ {x ∈ TP B |
      (∀ c : BCoord B, x c = 0 ∨ x c = 1) ∧
      ∀ k : Fin d, ∀ I : Finset (Fin n), Odd I.card → 1 ≤ losEvalB B (f2Unit k) I x} := by
  classical
  let S : Set (BVec B) := {x ∈ TP B |
    (∀ c : BCoord B, x c = 0 ∨ x c = 1) ∧
    ∀ k : Fin d, ∀ I : Finset (Fin n), Odd I.card → 1 ≤ losEvalB B (f2Unit k) I x}
  refine Set.Subset.antisymm (convexHull_mono ?_) (convexHull_min ?_ (convex_convexHull ℚ _))
  · rintro _ ⟨ξ, hξ, rfl⟩
    refine ⟨subset_convexHull ℚ _ ⟨ξ, hξ.1, rfl⟩, ⟨fun c => by simp only [incidenceVec]; split_ifs <;> simp,
      fun k I hI => los_valid_ctp B (f2Unit k) hI (subset_convexHull ℚ _ ⟨ξ, hξ, rfl⟩)⟩⟩
  · rintro x ⟨hxTP, h01, hLOS⟩
    rw [tp_eq_hrep B] at hxTP
    have hξex : ∀ i : Fin n, ∃ ω, ∃ hω : ω ∈ B.blocks i, x ⟨i, ⟨ω, hω⟩⟩ = 1 ∧
        ∀ ω' (hω' : ω' ∈ B.blocks i), ω' ≠ ω → x ⟨i, ⟨ω', hω'⟩⟩ = 0 := fun i => by
      have hsum : ∑ ω : B.blocks i, x ⟨i, ω⟩ = 1 := by
        have hs := hxTP.2 i; rw [← Finset.sum_coe_sort (B.blocks i) (bEval B x i)] at hs
        exact (Finset.sum_congr rfl fun ω _ => bEval_mem B x i ω.2).symm.trans hs
      have hmem : ∃ ω : B.blocks i, x ⟨i, ω⟩ ≠ 0 := by
        by_contra hnone; push Not at hnone
        have hs0 : (∑ ω : B.blocks i, x ⟨i, ω⟩) = 0 := Finset.sum_eq_zero fun ω _ => hnone ω
        linarith
      rcases hmem with ⟨⟨ω0, hω0⟩, hne0⟩
      have hx1 : x ⟨i, ⟨ω0, hω0⟩⟩ = 1 := (h01 ⟨i, ⟨ω0, hω0⟩⟩).resolve_left hne0
      refine ⟨ω0, hω0, hx1, fun ω' hω' hne => ?_⟩; by_contra hne0'
      have hx1' : x ⟨i, ⟨ω', hω'⟩⟩ = 1 := (h01 ⟨i, ⟨ω', hω'⟩⟩).resolve_left hne0'
      have hnepair : (⟨ω0, hω0⟩ : B.blocks i) ≠ ⟨ω', hω'⟩ := fun h => hne (congrArg Subtype.val h).symm
      have hsumSub := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({⟨ω0, hω0⟩, ⟨ω', hω'⟩} : Finset (B.blocks i))) fun ω _ _ => hxTP.1 ⟨i, ω⟩
      rw [Finset.sum_pair hnepair, hx1, hx1'] at hsumSub; linarith
    choose ξ hξmem hξ1 hξ0 using hξex
    have hxEq : x = incidenceVec B ξ := by
      ext ⟨i, ⟨ω, hω⟩⟩; simp only [incidenceVec]
      by_cases hEq : ξ i = ω
      · simp only [hEq, ↓reduceIte]; subst hEq; exact hξ1 i
      · simp only [hEq, ↓reduceIte]; exact hξ0 i ω hω (Ne.symm hEq)
    rw [hxEq]; refine subset_convexHull ℚ _ ⟨ξ, ⟨hξmem, ?_⟩, rfl⟩
    ext k; simp only [Finset.sum_apply, Pi.zero_apply]; by_contra hsum1
    have hsumOne : (∑ i : Fin n, ξ i k) = 1 := (zmod2_eq_zero_or_one _).resolve_left hsum1
    let I : Finset (Fin n) := Finset.univ.filter fun i => ξ i k = 1
    have hOdd : Odd I.card := by
      have hc : (I.card : ZMod 2) = ∑ i : Fin n, ξ i k := by
        have ht : ∀ i : Fin n, (if ξ i k = 1 then (1 : ZMod 2) else 0) = ξ i k := fun i => by
          rcases zmod2_eq_zero_or_one (ξ i k) with h | h <;> simp [h]
        calc (I.card : ZMod 2) = ∑ i ∈ I, (1 : ZMod 2) := by simp
          _ = ∑ i : Fin n, (if ξ i k = 1 then (1 : ZMod 2) else 0) := by simp [I]
          _ = ∑ i : Fin n, ξ i k := by simp_rw [ht]
      rw [hsumOne] at hc
      rcases Nat.even_or_odd I.card with ⟨t, ht⟩ | hO
      · have h0 : (I.card : ZMod 2) = 0 := (natCast_zmod2_eq_zero_iff_even I.card).mpr ⟨t, ht⟩
        rw [h0] at hc; norm_num at hc
      · exact hO
    have hLOSk := hLOS k I hOdd; rw [hxEq] at hLOSk
    have hzero : losEvalB B (f2Unit k) I (incidenceVec B ξ) = 0 := by
      have hdotk : ∀ i : Fin n, f2Dot (f2Unit k) (ξ i) = ξ i k := fun i => by simp [f2Dot, f2Unit, Pi.single_apply]
      simp only [losEvalB]
      have hs1 : ∑ i ∈ I, ∑ ω ∈ B.blocks i,
          (if f2Dot (f2Unit k) ω = 0 then bEval B (incidenceVec B ξ) i ω else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun ω hω => by
          have hik : ξ i k = 1 := (Finset.mem_filter.mp hi).2
          by_cases hEq : ξ i = ω
          · subst hEq; simp [hdotk i, hik]
          · simp [bEval, hω, incidenceVec, hEq]
      have hs2 : ∑ i ∈ Iᶜ, ∑ ω ∈ B.blocks i,
          (if f2Dot (f2Unit k) ω = 1 then bEval B (incidenceVec B ξ) i ω else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun ω hω => by
          have hik : ξ i k ≠ 1 := by simpa [I] using hi
          have hik0 : ξ i k = 0 := (zmod2_eq_zero_or_one (ξ i k)).resolve_right hik
          by_cases hEq : ξ i = ω
          · subst hEq; simp [hdotk i, hik0]
          · simp [bEval, hω, incidenceVec, hEq]
      rw [hs1, hs2, add_zero]
    linarith

/-- **Remark 4.3(1):** Shifting an inequality `(a, β)` by a cyclic transversal `σ` (`∑ σ = 0`)
preserves validity and maps the defined face of `fullCTP d n` via `fullSigmaShift σ`. -/
theorem rem_4_3_sigmaShift_face {d n : ℕ} {σ : Fin n → F2Vec d} (hσ : ∑ i, σ i = 0)
    (a : FullVec d n) (β : ℚ) :
    (∀ x ∈ fullCTP d n, β ≤ ∑ i, ∑ ω, a i ω * x i ω) ↔
      (∀ x ∈ fullCTP d n, β ≤ ∑ i, ∑ ω, fullSigmaShift σ a i ω * x i ω) ∧
    (fullSigmaShift σ '' {x ∈ fullCTP d n | ∑ i, ∑ ω, a i ω * x i ω = β} =
      {x ∈ fullCTP d n | ∑ i, ∑ ω, fullSigmaShift σ a i ω * x i ω = β}) := by
  have hinv := (fullSigmaShift_preserves σ).2 hσ
  have hss : ∀ v : FullVec d n, fullSigmaShift σ (fullSigmaShift σ v) = v := fun v => by
    ext i ω
    change v i ((ω + σ i) + σ i) = v i ω
    rw [f2_add_add_cancel]
  have hdot : ∀ u v : FullVec d n,
      (∑ i, ∑ ω, fullSigmaShift σ u i ω * v i ω) =
        (∑ i, ∑ ω, u i ω * fullSigmaShift σ v i ω) := fun u v => by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (σ i)) _ _ fun ω => ?_
    change u i (ω + σ i) * v i ω = u i (ω + σ i) * v i ((ω + σ i) + σ i)
    rw [f2_add_add_cancel]
  have hdot' : ∀ u v : FullVec d n,
      (∑ i, ∑ ω, fullSigmaShift σ u i ω * fullSigmaShift σ v i ω) =
        (∑ i, ∑ ω, u i ω * v i ω) := fun u v => by
    rw [hdot u (fullSigmaShift σ v), hss v]
  constructor
  · intro hval
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hdot]
      refine hval _ ?_
      have hx' : x ∈ fullSigmaShift σ '' fullCTP d n := by rw [hinv]; exact hx
      rcases hx' with ⟨y, hy, rfl⟩
      rw [hss]
      exact hy
    · ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨hy, hyEq⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← hinv]; exact Set.mem_image_of_mem _ hy
        · rw [hdot']; exact hyEq
      · rintro ⟨hx, hxEq⟩
        refine ⟨fullSigmaShift σ x, ⟨?_, ?_⟩, hss x⟩
        · rw [← hinv]; exact Set.mem_image_of_mem _ hx
        · rw [← hdot a x]; exact hxEq
  · rintro ⟨hval', _⟩ x hx
    rw [← hdot' a x]
    exact hval' _ (by rw [← hinv]; exact Set.mem_image_of_mem _ hx)

/-- **Remark 4.3(2):** Applying `fullSigmaShift σ` (`∑ σ = 0`) to `losEval η I` yields
`losEval η (symmDiff I {i | f2Dot η (σ i) = 1})`, with the shifted subset still of odd size. -/
theorem rem_4_3_sigmaShift_los {d n : ℕ} {σ : Fin n → F2Vec d} (hσ : ∑ i, σ i = 0)
    (η : F2Vec d) {I : Finset (Fin n)} (hI : Odd I.card) (x : FullVec d n) :
    let S := Finset.univ.filter fun i : Fin n => f2Dot η (σ i) = 1
    Odd (symmDiff I S).card ∧
      losEval η I (fullSigmaShift σ x) = losEval η (symmDiff I S) x := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => f2Dot η (σ i) = 1
  have hEvenS : Even S.card := by
    rw [← zmod2_sum_eq_zero_iff_even]
    have ht : ∀ i : Fin n, (if i ∈ S then (1 : ZMod 2) else 0) = f2Dot η (σ i) := fun i => by
      rcases zmod2_eq_zero_or_one (f2Dot η (σ i)) with h | h <;> simp [S, h]
    simp_rw [ht]
    change ∑ i : Fin n, f2DotLin η (σ i) = 0
    rw [← map_sum, hσ, map_zero]
  have hOddSD : Odd (symmDiff I S).card := by
    have hcard : (symmDiff I S).card + 2 * (I ∩ S).card = I.card + S.card := by
      have hs : symmDiff I S = (I \ S) ∪ (S \ I) := rfl
      rw [hs, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      have h1 := Finset.card_sdiff_add_card_inter I S
      have h2 := Finset.card_sdiff_add_card_inter S I
      rw [Finset.inter_comm S I] at h2
      omega
    rcases hI with ⟨a, ha⟩
    rcases hEvenS with ⟨b, hb⟩
    exact ⟨a + b - (I ∩ S).card, by omega⟩
  refine ⟨hOddSD, ?_⟩
  rw [losEval_eq_sum_losVec, losEval_eq_sum_losVec]
  refine Finset.sum_congr rfl fun i _ => Fintype.sum_equiv (Equiv.addRight (σ i)) _ _ fun ω => ?_
  change losVec η I i ω * x i (ω + σ i) =
    losVec η (symmDiff I S) i (ω + σ i) * x i (ω + σ i)
  congr 1
  have hadd : f2Dot η (ω + σ i) = f2Dot η ω + f2Dot η (σ i) := f2Dot_add_right η ω (σ i)
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  by_cases hiI : i ∈ I <;> by_cases hiS : i ∈ S
  · have hiSD : i ∉ symmDiff I S := by simp [Finset.mem_symmDiff, hiI, hiS]
    have hησ : f2Dot η (σ i) = 1 := (Finset.mem_filter.mp hiS).2
    simp only [losVec, hiI, ↓reduceIte, hiSD, hadd, hησ]
    rcases zmod2_eq_zero_or_one (f2Dot η ω) with h | h <;> simp [h, h11]
  · have hiSD : i ∈ symmDiff I S := by simp [Finset.mem_symmDiff, hiI, hiS]
    have hησ : f2Dot η (σ i) = 0 := by
      by_cases h1 : f2Dot η (σ i) = 1
      · have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        exact absurd hm hiS
      · rcases zmod2_eq_zero_or_one (f2Dot η (σ i)) with h0 | h1'
        · exact h0
        · exact absurd h1' h1
    simp only [losVec, hiI, ↓reduceIte, hiSD, hadd, hησ, add_zero]
  · have hiSD : i ∈ symmDiff I S := by simp [Finset.mem_symmDiff, hiI, hiS]
    have hησ : f2Dot η (σ i) = 1 := (Finset.mem_filter.mp hiS).2
    simp only [losVec, hiI, ↓reduceIte, hiSD, hadd, hησ]
    rcases zmod2_eq_zero_or_one (f2Dot η ω) with h | h <;> simp [h, h11]
  · have hiSD : i ∉ symmDiff I S := by simp [Finset.mem_symmDiff, hiI, hiS]
    have hησ : f2Dot η (σ i) = 0 := by
      by_cases h1 : f2Dot η (σ i) = 1
      · have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        exact absurd hm hiS
      · rcases zmod2_eq_zero_or_one (f2Dot η (σ i)) with h0 | h1'
        · exact h0
        · exact absurd h1' h1
    simp only [losVec, hiI, ↓reduceIte, hiSD, hadd, hησ, add_zero]

/-- Nonzero elements of `𝔽₂^d`, indexing the non-redundant coordinates of `fullCTP d n`. -/
abbrev NonZeroF2 (d : ℕ) : Type := {ω : F2Vec d // ω ≠ 0}

/-- Dimension `n * (2^d - 1)` of `fullCTP d n` for `d ≥ 1, n ≥ 3`. -/
def ctpRedDim (d n : ℕ) : ℕ := n * (2 ^ d - 1)

/-- Cardinality of `NonZeroF2 d` is `2^d - 1`. -/
theorem card_nonZeroF2 (d : ℕ) : Fintype.card (NonZeroF2 d) = 2 ^ d - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun ω : F2Vec d => ω = 0)
  have h1 : Fintype.card {ω : F2Vec d // ω = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, rfl⟩, fun ⟨ω, hω⟩ => Subtype.ext hω⟩
  rw [f2Vec_card, h1] at h
  exact h

/-- Explicit bijection `(Fin n × NonZeroF2 d) ≃ Fin (ctpRedDim d n)`. -/
noncomputable def redCoordEquiv (d n : ℕ) : (Fin n × NonZeroF2 d) ≃ Fin (ctpRedDim d n) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, card_nonZeroF2, ctpRedDim])

/-- Coordinate projection dropping `ω = 0` from `FullVec d n` to `Fin (ctpRedDim d n) → ℚ`. -/
noncomputable def redProj (d n : ℕ) : FullVec d n →ₗ[ℚ] (Fin (ctpRedDim d n) → ℚ) where
  toFun x c := x ((redCoordEquiv d n).symm c).1 ((redCoordEquiv d n).symm c).2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
/-- Affine section lifting `Fin (ctpRedDim d n) → ℚ` back into the transversal hyperplane
`{x : FullVec d n | ∀ i, ∑ ω, x i ω = 1}`. -/
noncomputable def redLift (d n : ℕ) : (Fin (ctpRedDim d n) → ℚ) →ᵃ[ℚ] FullVec d n where
  toFun y i ω := if h : ω = 0 then
      1 - ∑ ω' : NonZeroF2 d, y (redCoordEquiv d n (i, ω'))
    else y (redCoordEquiv d n (i, ⟨ω, h⟩))
  linear := {
    toFun y i ω := if h : ω = 0 then
        -(∑ ω' : NonZeroF2 d, y (redCoordEquiv d n (i, ω')))
      else y (redCoordEquiv d n (i, ⟨ω, h⟩))
    map_add' y z := by
      ext i ω; simp only [Pi.add_apply]; split_ifs
      · simp [Finset.sum_add_distrib]; ring
      · rfl
    map_smul' r y := by
      ext i ω; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
      · simp [← Finset.mul_sum]
      · rfl }
  map_vadd' v y := by
    ext i ω; dsimp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · simp [Finset.sum_add_distrib]; ring
    · rfl

/-- `redProj d n (redLift d n y) = y`. -/
theorem redProj_redLift (d n : ℕ) (y : Fin (ctpRedDim d n) → ℚ) :
    redProj d n (redLift d n y) = y := by
  classical
  ext c
  change (redLift d n y) ((redCoordEquiv d n).symm c).1 ((redCoordEquiv d n).symm c).2.1 = y c
  dsimp only [redLift, AffineMap.coe_mk]
  have hne : ((redCoordEquiv d n).symm c).2.1 ≠ 0 := ((redCoordEquiv d n).symm c).2.2
  split_ifs with h0
  · exact (hne h0).elim
  · have hp : (((redCoordEquiv d n).symm c).1,
        (⟨((redCoordEquiv d n).symm c).2.1, h0⟩ : NonZeroF2 d)) =
        (redCoordEquiv d n).symm c := by ext <;> rfl
    rw [hp, Equiv.apply_symm_apply]

/-- `redLift d n (redProj d n x) = x` whenever `x` satisfies the transversal equations. -/
theorem redLift_redProj {d n : ℕ} {x : FullVec d n} (hx : ∀ i : Fin n, ∑ ω : F2Vec d, x i ω = 1) :
    redLift d n (redProj d n x) = x := by
  classical
  ext i ω
  dsimp only [redLift, AffineMap.coe_mk, redProj, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h0
  · subst h0
    have hsplit : ∑ ω' : F2Vec d, x i ω' = x i 0 + ∑ ω' : NonZeroF2 d, x i ω'.1 :=
      Fintype.sum_eq_add_sum_subtype_ne (fun ω' => x i ω') 0
    have hs' : ∑ ω' : NonZeroF2 d,
        x ((redCoordEquiv d n).symm (redCoordEquiv d n (i, ω'))).1
          ((redCoordEquiv d n).symm (redCoordEquiv d n (i, ω'))).2.1 =
        ∑ ω' : NonZeroF2 d, x i ω'.1 :=
      Finset.sum_congr rfl fun ω' _ => by rw [Equiv.symm_apply_apply]
    rw [hs']
    linarith [hx i, hsplit]
  · rw [Equiv.symm_apply_apply]

/-- Reduced vertex set of `fullCTP d n` in `Fin (ctpRedDim d n) → ℚ`. -/
noncomputable def ctpRedVerts (d n : ℕ) : Set (Fin (ctpRedDim d n) → ℚ) :=
  redProj d n '' (fullIncidenceVec '' fullCT d n)

/-- Full-dimensional reduced realization `ctpRed d n = redProj d n '' fullCTP d n` of
`fullCTP d n` inside `Fin (ctpRedDim d n) → ℚ`. -/
noncomputable def ctpRed (d n : ℕ) : Set (Fin (ctpRedDim d n) → ℚ) :=
  redProj d n '' fullCTP d n

/-- `ctpRed d n = convexHull ℚ (ctpRedVerts d n)`. -/
theorem ctpRed_eq_convexHull (d n : ℕ) :
    ctpRed d n = convexHull ℚ (ctpRedVerts d n) := by
  unfold ctpRed ctpRedVerts fullCTP
  change (redProj d n).toAffineMap '' convexHull ℚ _ = _
  rw [(redProj d n).toAffineMap.image_convexHull]
  rfl

/-- Every vector in `fullCTP d n` satisfies the transversal equations `∑ ω, x i ω = 1`. -/
theorem fullCTP_transversal {d n : ℕ} {x : FullVec d n} (hx : x ∈ fullCTP d n) (i : Fin n) :
    ∑ ω : F2Vec d, x i ω = 1 := by
  have hconv : Convex ℚ {y : FullVec d n | ∀ j : Fin n, ∑ ω : F2Vec d, y j ω = 1} := by
    intro u hu v hv a b _ _ hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hu j, hv j]
    linarith
  refine (convexHull_min ?_ hconv) hx i
  rintro _ ⟨ξ, _, rfl⟩ j
  change ∑ ω : F2Vec d, (if ξ j = ω then (1 : ℚ) else 0) = 1
  simp

/-- Affine isomorphism `AffIso (fullCTP d n) (ctpRed d n)`. -/
theorem fullCTP_affIso_ctpRed (d n : ℕ) : AffIso (fullCTP d n) (ctpRed d n) := by
  refine ⟨(redProj d n).toAffineMap, redLift d n, ?_, ?_⟩
  · intro x hx
    exact ⟨Set.mem_image_of_mem _ hx, redLift_redProj (fullCTP_transversal hx)⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · change redLift d n (redProj d n x) ∈ fullCTP d n
      rw [redLift_redProj (fullCTP_transversal hx)]; exact hx
    · exact redProj_redLift d n (redProj d n x)

/-- Linear functional `dot a` on `Fin D → ℚ` matching `PY84DPFacets.dot`. -/
private def redDotLin {D : ℕ} (a : Fin D → ℚ) : (Fin D → ℚ) →ₗ[ℚ] ℚ where
  toFun x := PY84DPFacets.dot a x
  map_add' x y := by simp [PY84DPFacets.dot, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [PY84DPFacets.dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

private theorem redDotLin_eq_from_single {D : ℕ} (f : (Fin D → ℚ) →ₗ[ℚ] ℚ) (x : Fin D → ℚ) :
    f x = PY84DPFacets.dot (fun j => f (Pi.single j 1)) x := by
  have hx : x = ∑ j : Fin D, x j • Pi.single j (1 : ℚ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, PY84DPFacets.dot]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem span_vsub_eq_vectorSpan {D : ℕ} {F : Set (Fin D → ℚ)} {y0 : Fin D → ℚ}
    (hy0 : y0 ∈ F) :
    Submodule.span ℚ ((fun y => y - y0) '' F) = vectorSpan ℚ F := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact vsub_mem_vectorSpan ℚ hy hy0
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change u - v ∈ Submodule.span ℚ ((fun y => y - y0) '' F)
    rw [show u - v = (u - y0) - (v - y0) from by ring]
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_image_of_mem _ hu))
      (Submodule.subset_span (Set.mem_image_of_mem _ hv))

private theorem exists_basis_fin_of_basis {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (b : Module.Basis ι ℚ V) :
    ∃ bf : Fin (Module.finrank ℚ V) → V, (∀ j, bf j ∈ Set.range b) ∧ LinearIndependent ℚ bf := by
  rcases b.nonempty_fintype_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℚ V) with ⟨hfty⟩
  let _ : Fintype ι := hfty
  let e := (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm
  exact ⟨b ∘ e, fun j => ⟨e j, rfl⟩, b.linearIndependent.comp e e.injective⟩

private theorem exists_basis_fin_of_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (S : Set V) (hspan : (⊤ : Submodule ℚ V) ≤ Submodule.span ℚ S) :
    ∃ b : Fin (Module.finrank ℚ V) → V, (∀ j, b j ∈ S) ∧ LinearIndependent ℚ b := by
  rcases exists_basis_fin_of_basis (Module.Basis.ofSpan hspan) with ⟨bf, hmem, hind⟩
  exact ⟨bf, fun j => Module.Basis.ofSpan_subset hspan (hmem j), hind⟩

/-- If every affine equation holding on `V` vanishes identically, `V` is full-dimensional in
`Fin D → ℚ` (`PY84DPFacets.IsFullDim V`). -/
theorem isFullDim_of_annihilator_eq_bot {D : ℕ} (V : Set (Fin D → ℚ))
    (hnonempty : V.Nonempty)
    (huniq : ∀ (c : Fin D → ℚ) (γ : ℚ),
      (∀ y ∈ V, PY84DPFacets.dot c y = γ) → c = 0 ∧ γ = 0) :
    PY84DPFacets.IsFullDim V := by
  classical
  rcases hnonempty with ⟨y0, hy0⟩
  let W : Submodule ℚ (Fin D → ℚ) := vectorSpan ℚ V
  have htop : W = ⊤ := by
    by_contra hne
    rcases Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hne) with ⟨f, hfne, hWker⟩
    let c : Fin D → ℚ := fun j => f (Pi.single j 1)
    have hc0 : c ≠ 0 := by
      intro hc; apply hfne; apply LinearMap.ext; intro x
      rw [redDotLin_eq_from_single f x]
      change PY84DPFacets.dot c x = 0
      rw [hc]; simp [PY84DPFacets.dot]
    have hEq : ∀ y ∈ V, PY84DPFacets.dot c y = PY84DPFacets.dot c y0 := fun y hy => by
      have h0 : f (y - y0) = 0 := hWker (vsub_mem_vectorSpan ℚ hy hy0)
      have h1 : f (y - y0) = PY84DPFacets.dot c y - PY84DPFacets.dot c y0 := by
        rw [map_sub, redDotLin_eq_from_single f y, redDotLin_eq_from_single f y0]
      linarith
    exact hc0 (huniq c (PY84DPFacets.dot c y0) hEq).1
  have hspan : (⊤ : Submodule ℚ (Fin D → ℚ)) ≤ Submodule.span ℚ ((fun y => y - y0) '' V) := by
    rw [span_vsub_eq_vectorSpan hy0]; exact le_of_eq htop.symm
  rcases exists_basis_fin_of_span _ hspan with ⟨bf, hbfMem, hbfInd⟩
  let ec := finCongr (Module.finrank_fin_fun ℚ : Module.finrank ℚ (Fin D → ℚ) = D)
  have hmem : ∀ j : Fin D, bf (ec.symm j) ∈ (fun y => y - y0) '' V := fun j => hbfMem _
  choose w hwV hwEq using hmem
  let v : Fin (D + 1) → (Fin D → ℚ) := Fin.cons y0 w
  refine ⟨v, Fin.cases hy0 hwV, ?_⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℚ v 0]
  let e0 : {i : Fin (D + 1) // i ≠ 0} ≃ Fin D :=
    { toFun := fun i => ⟨i.1.val - 1, by have := Fin.pos_iff_ne_zero.mpr i.2; omega⟩
      invFun := fun j => ⟨j.succ, Fin.succ_ne_zero j⟩
      left_inv := fun i => Subtype.ext (Fin.ext (by
        have := Fin.pos_iff_ne_zero.mpr i.2; simp; omega))
      right_inv := fun j => Fin.ext (by simp) }
  have hpt : ∀ j : Fin D, v (e0.symm j).1 -ᵥ v 0 = bf (ec.symm j) := fun j => by
    simp [v, e0, hwEq, vsub_eq_sub]
  have hcomp : (fun i : {i : Fin (D + 1) // i ≠ 0} => v i.1 -ᵥ v 0) =
      (fun j : Fin D => bf (ec.symm j)) ∘ e0 :=
    funext fun i => by dsimp only [Function.comp_apply]; rw [← hpt (e0 i), Equiv.symm_apply_apply]
  rw [hcomp]
  exact (hbfInd.comp ec.symm ec.symm.injective).comp e0 e0.injective

/-- If every affine equation holding on `PY84DPFacets.face V a b` is a scalar multiple of
`(a, b)`, then `(a, b)` defines a facet of `V` (`PY84DPFacets.IsFacet V a b`). -/
theorem isFacet_of_annihilator_eq_span {D : ℕ} (V : Set (Fin D → ℚ))
    (a : Fin D → ℚ) (b : ℚ) (hvalid : PY84DPFacets.IsValidIneq V a b)
    (hneStrict : ∃ x ∈ V, PY84DPFacets.dot a x < b)
    (hfaceNE : (PY84DPFacets.face V a b).Nonempty)
    (huniq : ∀ (c : Fin D → ℚ) (γ : ℚ),
      (∀ y ∈ PY84DPFacets.face V a b, PY84DPFacets.dot c y = γ) →
      ∃ t : ℚ, c = t • a ∧ γ = t * b) :
    PY84DPFacets.IsFacet V a b := by
  classical
  refine ⟨hvalid, hneStrict, ?_⟩
  rcases hfaceNE with ⟨y0, hy0⟩
  rcases hneStrict with ⟨x0, hx0V, hx0lt⟩
  let F := PY84DPFacets.face V a b
  let W : Submodule ℚ (Fin D → ℚ) := vectorSpan ℚ F
  let f := redDotLin a; let K : Submodule ℚ (Fin D → ℚ) := LinearMap.ker f
  have hWK : W ≤ K := by
    change vectorSpan ℚ F ≤ K; rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change PY84DPFacets.dot a (u - v) = 0
    rw [show PY84DPFacets.dot a (u - v) = f u - f v from map_sub f u v]
    have h1 : f u = b := hu.2; have h2 : f v = b := hv.2; linarith
  have hWeqK : W = K := by
    refine le_antisymm hWK fun u huK => by_contra fun huW => ?_
    rcases Submodule.exists_le_ker_of_notMem huW with ⟨g, hgu, hWker⟩
    let c : Fin D → ℚ := fun j => g (Pi.single j 1)
    have hEq : ∀ y ∈ F, PY84DPFacets.dot c y = PY84DPFacets.dot c y0 := fun y hy => by
      have h0 : g (y - y0) = 0 := hWker (vsub_mem_vectorSpan ℚ hy hy0)
      have h1 : g (y - y0) = PY84DPFacets.dot c y - PY84DPFacets.dot c y0 := by
        rw [map_sub, redDotLin_eq_from_single g y, redDotLin_eq_from_single g y0]
      linarith
    rcases huniq c (PY84DPFacets.dot c y0) hEq with ⟨t, hct, _⟩
    exact hgu (by
      rw [redDotLin_eq_from_single g u, show (fun j => g (Pi.single j 1)) = t • a from hct,
        show PY84DPFacets.dot (t • a) u = t * PY84DPFacets.dot a u by
          simp [PY84DPFacets.dot, mul_assoc, Finset.mul_sum],
        show PY84DPFacets.dot a u = 0 from huK, mul_zero])
  have hnef : f (y0 - x0) ≠ 0 := by
    change PY84DPFacets.dot a (y0 - x0) ≠ 0
    rw [show PY84DPFacets.dot a (y0 - x0) = f y0 - f x0 from map_sub f y0 x0]
    have hy0b : f y0 = b := hy0.2; have hx0b : f x0 < b := hx0lt; linarith
  have hrange : LinearMap.range f = ⊤ := eq_top_iff.mpr fun r _ =>
    ⟨(r / f (y0 - x0)) • (y0 - x0), by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hnef]⟩
  have hdimSum := LinearMap.finrank_range_add_finrank_ker f
  have hrangeDim : Module.finrank ℚ (LinearMap.range f) = 1 := by rw [hrange, finrank_top, Module.finrank_self]
  have hDpos : 1 ≤ D := by
    by_contra h0; have hD0 : D = 0 := by omega
    subst hD0; apply hnef; simp [f, redDotLin, PY84DPFacets.dot]
  have hWdim : Module.finrank ℚ W = D - 1 := by
    change Module.finrank ℚ (LinearMap.range f) + Module.finrank ℚ K = Module.finrank ℚ (Fin D → ℚ) at hdimSum
    rw [hrangeDim, Module.finrank_fin_fun] at hdimSum; rw [hWeqK]; omega
  let SF : Set ↥W := {u : ↥W | ∃ y ∈ F, (u : Fin D → ℚ) = y - y0}
  have hspanW : (⊤ : Submodule ℚ ↥W) ≤ Submodule.span ℚ SF := fun ⟨u, huW⟩ _ => by
    have huSpan : u ∈ Submodule.span ℚ ((fun y => y - y0) '' F) := by rw [span_vsub_eq_vectorSpan hy0]; exact huW
    have hmap : Submodule.map W.subtype (Submodule.span ℚ SF) = Submodule.span ℚ ((fun y => y - y0) '' F) := by
      rw [Submodule.map_span]; congr 1; ext z; simp only [Set.mem_image, SF, Set.mem_ofPred_eq]; constructor
      · rintro ⟨w, ⟨y, hy, hwEq⟩, rfl⟩; exact ⟨y, hy, hwEq.symm⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y - y0, vsub_mem_vectorSpan ℚ hy hy0⟩, ⟨y, hy, rfl⟩, rfl⟩
    have huIn : u ∈ Submodule.map W.subtype (Submodule.span ℚ SF) := by rw [hmap]; exact huSpan
    rcases Submodule.mem_map.mp huIn with ⟨u', hu'Span, hu'Eq⟩
    rwa [← (Subtype.ext hu'Eq : u' = ⟨u, huW⟩)]
  rcases exists_basis_fin_of_span SF hspanW with ⟨bf, hbfMem, hbfInd⟩
  let ew := finCongr hWdim
  have hmem : ∀ j : Fin (D - 1), ∃ y ∈ F, ((bf (ew.symm j) : ↥W) : Fin D → ℚ) = y - y0 := fun j => hbfMem _
  choose w hwF hwEq using hmem
  let v0 : Fin ((D - 1) + 1) → (Fin D → ℚ) := Fin.cons y0 w
  have hv0Aff : AffineIndependent ℚ v0 := by
    rw [affineIndependent_iff_linearIndependent_vsub ℚ v0 0]
    let e0 : {i : Fin ((D - 1) + 1) // i ≠ 0} ≃ Fin (D - 1) :=
      { toFun := fun i => ⟨i.1.val - 1, by have := Fin.pos_iff_ne_zero.mpr i.2; omega⟩
        invFun := fun j => ⟨j.succ, Fin.succ_ne_zero j⟩
        left_inv := fun i => Subtype.ext (Fin.ext (by have := Fin.pos_iff_ne_zero.mpr i.2; simp; omega))
        right_inv := fun j => Fin.ext (by simp) }
    have hpt : ∀ j : Fin (D - 1), v0 (e0.symm j).1 -ᵥ v0 0 = W.subtype (bf (ew.symm j)) := fun j => by
      simp [v0, e0, hwEq, vsub_eq_sub]
    have hcomp : (fun i : {i : Fin ((D - 1) + 1) // i ≠ 0} => v0 i.1 -ᵥ v0 0) =
        (W.subtype ∘ (fun j : Fin (D - 1) => bf (ew.symm j))) ∘ e0 :=
      funext fun i => by dsimp only [Function.comp_apply]; rw [← hpt (e0 i), Equiv.symm_apply_apply]
    rw [hcomp]
    exact ((hbfInd.comp ew.symm ew.symm.injective).map' W.subtype W.ker_subtype).comp e0 e0.injective
  let ec : Fin ((D - 1) + 1) ≃ Fin D := finCongr (by omega)
  refine ⟨v0 ∘ ec.symm, fun i => Fin.cases (motive := fun k => v0 k ∈ F) hy0 hwF (ec.symm i),
    (affineIndependent_equiv ec.symm).mpr hv0Aff⟩

/-- Helper: cyclic transversal taking `ω` on two distinct blocks `p ≠ q` and `0` elsewhere,
with evaluation `f p ω + f q ω` whenever `∀ i, f i 0 = 0`. -/
private theorem fullCT_pair {d n : ℕ} {p q : Fin n} (hpq : p ≠ q) (ω : F2Vec d) :
    let ξ : Fin n → F2Vec d := fun i => if i = p ∨ i = q then ω else 0
    ξ ∈ fullCT d n ∧ ∀ (f : FullVec d n), (∀ i, f i 0 = 0) →
      ∑ i : Fin n, f i (ξ i) = f p ω + f q ω := by
  intro ξ
  have hp' : p ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ p
  have hq' : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  refine ⟨?_, fun f hf0 => ?_⟩
  · change ∑ i : Fin n, ξ i = 0
    rw [← Finset.add_sum_erase Finset.univ ξ hp',
      ← Finset.add_sum_erase (Finset.univ.erase p) ξ hq']
    have hr : ∑ i ∈ (Finset.univ.erase p).erase q, ξ i = 0 := Finset.sum_eq_zero fun i hi => by
      simp [ξ, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
    simp [ξ, hr, f2_add_self]
  · rw [← Finset.add_sum_erase Finset.univ (fun i => f i (ξ i)) hp',
      ← Finset.add_sum_erase (Finset.univ.erase p) (fun i => f i (ξ i)) hq']
    have hr : ∑ i ∈ (Finset.univ.erase p).erase q, f i (ξ i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp [ξ, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
          hf0]
    simp [ξ, hr]

/-- Helper: cyclic transversal taking `u, v, w` (`u + v + w = 0`) on pairwise distinct blocks
`p, q, r` and `0` elsewhere, with evaluation `f p u + f q v + f r w` when `∀ i, f i 0 = 0`. -/
private theorem fullCT_triple {d n : ℕ} {p q r : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {u v w : F2Vec d} (hsum : u + v + w = 0) :
    let ξ : Fin n → F2Vec d := fun i =>
      if i = p then u else if i = q then v else if i = r then w else 0
    ξ ∈ fullCT d n ∧ ∀ (f : FullVec d n), (∀ i, f i 0 = 0) →
      ∑ i : Fin n, f i (ξ i) = f p u + f q v + f r w := by
  intro ξ
  have hp' : p ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ p
  have hq' : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  have hr' : r ∈ (Finset.univ.erase p).erase q :=
    Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, Finset.mem_univ r⟩⟩
  refine ⟨?_, fun f hf0 => ?_⟩
  · change ∑ i : Fin n, ξ i = 0
    rw [← Finset.add_sum_erase Finset.univ ξ hp',
      ← Finset.add_sum_erase _ ξ hq', ← Finset.add_sum_erase _ ξ hr']
    have h0 : ∑ i ∈ ((Finset.univ.erase p).erase q).erase r, ξ i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h1 := (Finset.mem_erase.mp hi).1
        have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have h3 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
        simp [ξ, h1, h2, h3]
    simp only [ξ, ↓reduceIte, hpq.symm, hpr.symm, hqr.symm, h0, add_zero]
    rw [← add_assoc]; exact hsum
  · rw [← Finset.add_sum_erase Finset.univ (fun i => f i (ξ i)) hp',
      ← Finset.add_sum_erase _ (fun i => f i (ξ i)) hq',
      ← Finset.add_sum_erase _ (fun i => f i (ξ i)) hr']
    have h0 : ∑ i ∈ ((Finset.univ.erase p).erase q).erase r, f i (ξ i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h1 := (Finset.mem_erase.mp hi).1
        have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have h3 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
        simp [ξ, h1, h2, h3, hf0]
    simp [ξ, hpq.symm, hpr.symm, hqr.symm, h0, add_assoc]

/-- **Theorem 4.4(1):** For `d ≥ 1` and `n ≥ 3`, any affine equation `∑ i ω, a i ω * x i ω = β`
holding on all of `fullCTP d n` is a linear combination of the `n` transversal equations
`∑ ω, x i ω = 1`. -/
theorem thm_4_4_1_affHull_fullCTP {d n : ℕ} (_hd : 1 ≤ d) (hn : 3 ≤ n)
    (a : FullVec d n) (β : ℚ)
    (hhold : ∀ ξ ∈ fullCT d n, ∑ i : Fin n, a i (ξ i) = β) :
    (∀ (i : Fin n) (ω : F2Vec d), a i ω = a i 0) ∧ β = ∑ i : Fin n, a i 0 := by
  let a' : FullVec d n := fun i ω => a i ω - a i 0
  let β' : ℚ := β - ∑ i : Fin n, a i 0
  have ha0 : ∀ i : Fin n, a' i 0 = 0 := fun i => sub_self (a i 0)
  have hhold' : ∀ ξ ∈ fullCT d n, ∑ i : Fin n, a' i (ξ i) = β' := fun ξ hξ => by
    have hs : ∑ i : Fin n, a' i (ξ i) = (∑ i : Fin n, a i (ξ i)) - ∑ i : Fin n, a i 0 := by
      simp [a', Finset.sum_sub_distrib]
    rw [hs, hhold ξ hξ]
  have hβ' : β' = 0 := by simpa [ha0] using (hhold' 0 Finset.sum_const_zero).symm
  have hpair : ∀ (p q : Fin n), p ≠ q → ∀ ω : F2Vec d, a' p ω = -a' q ω := fun p q hpq ω => by
    rcases fullCT_pair hpq ω with ⟨hmem, heval⟩
    linarith [hhold' _ hmem, heval a' ha0, hβ']
  have haZero : ∀ (i : Fin n) (ω : F2Vec d), a' i ω = 0 := fun i ω => by
    let j : Fin n := ⟨if i.val + 1 < n then i.val + 1 else 0, by split_ifs <;> omega⟩
    let k : Fin n := ⟨if i.val + 2 < n then i.val + 2 else i.val + 2 - n, by split_ifs <;> omega⟩
    have hij : i ≠ j := by
      intro h; have hv := congrArg Fin.val h; dsimp [j] at hv; split_ifs at hv <;> omega
    have hjk : j ≠ k := by
      intro h; have hv := congrArg Fin.val h; dsimp [j, k] at hv; split_ifs at hv <;> omega
    have hik : i ≠ k := by
      intro h; have hv := congrArg Fin.val h; dsimp [k] at hv; split_ifs at hv <;> omega
    linarith [hpair i j hij ω, hpair j k hjk ω, hpair k i hik.symm ω]
  exact ⟨fun i ω => by have := haZero i ω; dsimp [a'] at this; linarith,
    by dsimp [β'] at hβ'; linarith⟩

/-- **Theorem 4.4(2) & Remark 4.1(2):** Both `ctpRedVerts d n` and `ctpRed d n` are
full-dimensional of dimension `n * (2^d - 1)` for `d ≥ 1, n ≥ 3` (`EVEN(n)` has dimension `n`). -/
theorem thm_4_4_2_dim_fullCTP {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n) :
    PY84DPFacets.IsFullDim (ctpRedVerts d n) ∧ PY84DPFacets.IsFullDim (ctpRed d n) := by
  have hverts : PY84DPFacets.IsFullDim (ctpRedVerts d n) := by
    apply isFullDim_of_annihilator_eq_bot
    · exact ⟨redProj d n (fullIncidenceVec 0), fullIncidenceVec 0, ⟨0, Finset.sum_const_zero, rfl⟩, rfl⟩
    · intro c γ hEq
      let a : FullVec d n := fun i ω => if h : ω = 0 then 0 else c (redCoordEquiv d n (i, ⟨ω, h⟩))
      have hdot : ∀ y : Fin (ctpRedDim d n) → ℚ,
          PY84DPFacets.dot c y = ∑ i : Fin n, ∑ ω : F2Vec d, a i ω * redLift d n y i ω := fun y => by
        have h1 : ∀ i : Fin n, ∑ ω : F2Vec d, a i ω * redLift d n y i ω =
            ∑ ω' : NonZeroF2 d, c (redCoordEquiv d n (i, ω')) * y (redCoordEquiv d n (i, ω')) := by
          intro i
          rw [Fintype.sum_eq_add_sum_subtype_ne (fun ω => a i ω * redLift d n y i ω) 0]
          simp only [a, ↓reduceDIte, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun ω' _ => ?_
          simp only [ω'.2, ↓reduceDIte, redLift, AffineMap.coe_mk]
        simp_rw [h1]
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv (redCoordEquiv d n)
          (fun p => c (redCoordEquiv d n p) * y (redCoordEquiv d n p))
          (fun q => c q * y q) (fun _ => rfl)).symm
      have hhold : ∀ ξ ∈ fullCT d n, ∑ i : Fin n, a i (ξ i) = γ := fun ξ hξ => by
        have hξEq := hEq (redProj d n (fullIncidenceVec ξ)) ⟨fullIncidenceVec ξ, ⟨ξ, hξ, rfl⟩, rfl⟩
        have htr : ∀ i : Fin n, ∑ ω : F2Vec d, fullIncidenceVec ξ i ω = 1 := fun i => by
          change ∑ ω : F2Vec d, (if ξ i = ω then (1 : ℚ) else 0) = 1; simp
        rw [hdot, redLift_redProj htr] at hξEq
        have hinc : ∑ i : Fin n, ∑ ω : F2Vec d, a i ω * fullIncidenceVec ξ i ω =
            ∑ i : Fin n, a i (ξ i) := Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single (ξ i)]
          · simp [fullIncidenceVec]
          · intro ω _ hne; simp [fullIncidenceVec, hne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        linarith
      rcases thm_4_4_1_affHull_fullCTP hd hn a γ hhold with ⟨ha, hγ⟩
      refine ⟨?_, ?_⟩
      · ext k; rcases heq : (redCoordEquiv d n).symm k with ⟨i, ω'⟩
        have h1 := ha i ω'.1; simp only [a, ω'.2, ↓reduceDIte] at h1
        have hkk : redCoordEquiv d n (i, ω') = k := by rw [← heq, Equiv.apply_symm_apply]
        rwa [← hkk]
      · simp [a] at hγ; exact hγ
  refine ⟨hverts, ?_⟩
  rcases hverts with ⟨v, hv, hvInd⟩
  exact ⟨v, fun i => by
    rcases hv i with ⟨x, hx, hxEq⟩; rw [← hxEq]
    exact ⟨x, subset_convexHull ℚ _ hx, rfl⟩, hvInd⟩

/-- Reduced normal vector of `β ≤ ∑ i ω, a i ω * x i ω` on `Fin (ctpRedDim d n) → ℚ`
(using `PY84DPFacets.dot c y ≤ redIneqRhs n a β`). -/
noncomputable def redIneqVec (d n : ℕ) (a : FullVec d n) : Fin (ctpRedDim d n) → ℚ :=
  fun c => let p := (redCoordEquiv d n).symm c; a p.1 0 - a p.1 p.2.1

private theorem redLift_mem_fullCTP {d n : ℕ} {y : Fin (ctpRedDim d n) → ℚ} (hy : y ∈ ctpRed d n) :
    redLift d n y ∈ fullCTP d n := by
  rcases hy with ⟨x, hx, rfl⟩; rwa [redLift_redProj (fullCTP_transversal hx)]

/-- Reduced right-hand side of `β ≤ ∑ i ω, a i ω * x i ω` on `ctpRed d n`. -/
def redIneqRhs {d : ℕ} (n : ℕ) (a : FullVec d n) (β : ℚ) : ℚ := (∑ i : Fin n, a i 0) - β

private theorem redIneq_dot_lift (d n : ℕ) (a : FullVec d n) (y : Fin (ctpRedDim d n) → ℚ) :
    PY84DPFacets.dot (redIneqVec d n a) y =
      (∑ i : Fin n, a i 0) - ∑ i : Fin n, ∑ ω : F2Vec d, a i ω * redLift d n y i ω := by
  classical
  have h1 : ∀ i : Fin n, ∑ ω : F2Vec d, a i ω * redLift d n y i ω =
      a i 0 - ∑ ω' : NonZeroF2 d, (a i 0 - a i ω'.1) * y (redCoordEquiv d n (i, ω')) := fun i => by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun ω => a i ω * redLift d n y i ω) 0]
    have ht0 : a i 0 * redLift d n y i 0 =
        a i 0 - ∑ ω' : NonZeroF2 d, a i 0 * y (redCoordEquiv d n (i, ω')) := by
      change a i 0 * (if h : (0 : F2Vec d) = 0 then _ else _) = _; simp [mul_sub, Finset.mul_sum]
    have htNZ : ∑ ω' : NonZeroF2 d, a i ω'.1 * redLift d n y i ω'.1 =
        ∑ ω' : NonZeroF2 d, a i ω'.1 * y (redCoordEquiv d n (i, ω')) :=
      Finset.sum_congr rfl fun ω' _ => by
        change a i ω'.1 * (if h : ω'.1 = 0 then _ else _) = _; simp [ω'.2]
    rw [ht0, htNZ]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  simp_rw [h1, Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin n, ∑ ω' : NonZeroF2 d, (a i 0 - a i ω'.1) * y (redCoordEquiv d n (i, ω')) =
      PY84DPFacets.dot (redIneqVec d n a) y := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (redCoordEquiv d n) _ (fun c => redIneqVec d n a c * y c) fun p => by
      simp [redIneqVec]
  linarith [hsum]

/-- Paper-style equation-uniqueness certificate on `fullCT d n` implying a facet of `ctpRed`. -/
def FullFacetClaim (d n : ℕ) (a : FullVec d n) (β : ℚ) : Prop :=
  (∀ ξ ∈ fullCT d n, β ≤ ∑ i : Fin n, a i (ξ i)) ∧
  (∃ ξ ∈ fullCT d n, β < ∑ i : Fin n, a i (ξ i)) ∧
  (∃ ξ ∈ fullCT d n, ∑ i : Fin n, a i (ξ i) = β) ∧
  ∀ (c : FullVec d n) (γ : ℚ),
    (∀ ξ ∈ fullCT d n, ∑ i : Fin n, a i (ξ i) = β → ∑ i : Fin n, c i (ξ i) = γ) →
    ∃ (t : ℚ) (μ : Fin n → ℚ), (∀ i ω, c i ω = t * a i ω + μ i) ∧ γ = t * β + ∑ i : Fin n, μ i

private theorem fullFacetClaim_pull {d n : ℕ} (p : Fin n ≃ Fin n)
    (φ : F2Vec d ≃ₗ[ZMod 2] F2Vec d) (σ : Fin n → F2Vec d) (hσ : ∑ i, σ i = 0)
    {a : FullVec d n} {β : ℚ} (h : FullFacetClaim d n a β) :
    FullFacetClaim d n (fun i ω => a (p.symm i) (φ ω + σ (p.symm i))) β := by
  let f (ξ : Fin n → F2Vec d) (i : Fin n) : F2Vec d := φ (ξ (p i)) + σ i
  let g (ξ' : Fin n → F2Vec d) (i : Fin n) : F2Vec d := φ.symm (ξ' (p.symm i) + σ (p.symm i))
  have hfg : ∀ ξ', f (g ξ') = ξ' := fun ξ' => by
    have hz : ∀ x : ZMod 2, x + x = 0 := by decide
    ext i k; simp only [f, g, map_add, LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply, Pi.add_apply]
    rw [add_assoc, hz, add_zero]
  have hfMem : ∀ ξ, ξ ∈ fullCT d n ↔ f ξ ∈ fullCT d n := fun ξ => by
    change ∑ i, ξ i = 0 ↔ ∑ i, (φ (ξ (p i)) + σ i) = 0
    rw [Finset.sum_add_distrib, hσ, add_zero, ← map_sum, Equiv.sum_comp p, map_eq_zero_iff φ φ.injective]
  have hdot : ∀ (u : FullVec d n) (ξ : Fin n → F2Vec d),
      (∑ i, u (p.symm i) (φ (ξ i) + σ (p.symm i))) = ∑ j, u j (f ξ j) := fun u ξ =>
    (Finset.sum_congr rfl fun i _ => by simp [f]).trans (Equiv.sum_comp p.symm fun j => u j (f ξ j))
  refine ⟨fun ξ hξ => by rw [hdot]; exact h.1 (f ξ) ((hfMem ξ).mp hξ), ?_, ?_, ?_⟩
  · rcases h.2.1 with ⟨ξ', hξ', hlt⟩
    exact ⟨g ξ', (hfMem _).mpr (by simpa [hfg] using hξ'), by rw [hdot, hfg]; exact hlt⟩
  · rcases h.2.2.1 with ⟨ξ', hξ', heq⟩
    exact ⟨g ξ', (hfMem _).mpr (by simpa [hfg] using hξ'), by rw [hdot, hfg]; exact heq⟩
  · intro c γ hhold
    let c' : FullVec d n := fun j ω => c (p j) (φ.symm (ω + σ j))
    have hhold' : ∀ ξ' ∈ fullCT d n, ∑ j, a j (ξ' j) = β → ∑ j, c' j (ξ' j) = γ := fun ξ' hξ' hEq => by
      have hgMem : g ξ' ∈ fullCT d n := (hfMem (g ξ')).mpr (by simpa [hfg] using hξ')
      have hRes := hhold (g ξ') hgMem (by rw [hdot, hfg]; exact hEq)
      rw [← hRes]
      exact (Finset.sum_congr rfl fun j _ => by simp [c', g]).trans
        (Equiv.sum_comp p fun i => c i (g ξ' i))
    rcases h.2.2.2 c' γ hhold' with ⟨t, μ, hc', hγ⟩
    refine ⟨t, fun i => μ (p.symm i), fun i ω => ?_, by rw [hγ, Equiv.sum_comp p.symm μ]⟩
    simpa [c', f2_add_add_cancel] using hc' (p.symm i) (φ ω + σ (p.symm i))

/-- Any `FullFacetClaim d n a β` certifies `PY84DPFacets.IsFacet` on both `ctpRedVerts d n`
and `ctpRed d n`. -/
theorem isFacet_of_fullFacetClaim {d n : ℕ} {a : FullVec d n} {β : ℚ} (h : FullFacetClaim d n a β) :
    PY84DPFacets.IsFacet (ctpRedVerts d n) (redIneqVec d n a) (redIneqRhs n a β) ∧
      PY84DPFacets.IsFacet (ctpRed d n) (redIneqVec d n a) (redIneqRhs n a β) := by
  classical
  have htr : ∀ ξ : Fin n → F2Vec d, ∀ i, ∑ ω : F2Vec d, fullIncidenceVec ξ i ω = 1 := fun ξ i => by
    change ∑ ω : F2Vec d, (if ξ i = ω then (1 : ℚ) else 0) = 1; simp
  have hincDot : ∀ (u : FullVec d n) (ξ : Fin n → F2Vec d),
      (∑ i, ∑ ω, u i ω * fullIncidenceVec ξ i ω) = ∑ i, u i (ξ i) := fun u ξ =>
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_eq_single (ξ i) (fun ω _ hne => by simp [fullIncidenceVec, hne.symm])
        (fun hm => (hm (Finset.mem_univ _)).elim)]; simp [fullIncidenceVec]
  have hdotVert : ∀ ξ : Fin n → F2Vec d,
      PY84DPFacets.dot (redIneqVec d n a) (redProj d n (fullIncidenceVec ξ)) =
        (∑ i : Fin n, a i 0) - ∑ i : Fin n, a i (ξ i) := fun ξ => by
    rw [redIneq_dot_lift, redLift_redProj (htr ξ), hincDot]
  have hverts : PY84DPFacets.IsFacet (ctpRedVerts d n) (redIneqVec d n a) (redIneqRhs n a β) := by
    apply isFacet_of_annihilator_eq_span
    · rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩; rw [hdotVert]; unfold redIneqRhs; linarith [h.1 ξ hξ]
    · rcases h.2.1 with ⟨ξ, hξ, hlt⟩
      exact ⟨redProj d n (fullIncidenceVec ξ), ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩, by rw [hdotVert]; unfold redIneqRhs; linarith⟩
    · rcases h.2.2.1 with ⟨ξ, hξ, heq⟩
      exact ⟨redProj d n (fullIncidenceVec ξ), ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩, by rw [hdotVert]; unfold redIneqRhs; linarith⟩
    · intro cR γR hEqR
      let cF : FullVec d n := fun i ω => if h0 : ω = 0 then 0 else -cR (redCoordEquiv d n (i, ⟨ω, h0⟩))
      have hcDot : ∀ y : Fin (ctpRedDim d n) → ℚ,
          PY84DPFacets.dot cR y = -(∑ i, ∑ ω, cF i ω * redLift d n y i ω) := fun y => by
        have hy := redIneq_dot_lift d n cF y
        have hcIneq : redIneqVec d n cF = cR := by ext k; simp [redIneqVec, cF, (redCoordEquiv d n).symm k |>.2.2]
        have hc0 : ∑ i : Fin n, cF i 0 = 0 := Finset.sum_eq_zero fun i _ => by simp [cF]
        rw [hcIneq, hc0, zero_sub] at hy; exact hy
      have hhold : ∀ ξ ∈ fullCT d n, ∑ i, a i (ξ i) = β → ∑ i, cF i (ξ i) = -γR := fun ξ hξ hA => by
        have hce := hEqR _ ⟨⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩, by rw [hdotVert, hA]; rfl⟩
        have hd := hcDot (redProj d n (fullIncidenceVec ξ))
        rw [hce, redLift_redProj (htr ξ), hincDot] at hd; linarith
      rcases h.2.2.2 cF (-γR) hhold with ⟨t, μ, hcF, hγF⟩
      have hμ : ∀ i, μ i = -t * a i 0 := fun i => by have h0 := hcF i 0; simp [cF] at h0; linarith
      refine ⟨t, funext fun k' => ?_, by
        have hsumμ : ∑ i, μ i = -t * ∑ i, a i 0 := by simp [hμ, ← Finset.mul_sum]
        unfold redIneqRhs; linarith⟩
      rcases heq : (redCoordEquiv d n).symm k' with ⟨i, ω'⟩
      have hk := hcF i ω'.1; simp only [cF, ω'.2, ↓reduceDIte] at hk
      have hkk : redCoordEquiv d n (i, ω') = k' := by rw [← heq, Equiv.apply_symm_apply]
      have hval : cR k' = t * (a i 0 - a i ω'.1) := by rw [← hkk]; linarith [hμ i]
      change cR k' = t * redIneqVec d n a k'; rw [hval, redIneqVec, heq]
  refine ⟨hverts, ?_⟩; rw [ctpRed_eq_convexHull]; refine ⟨fun y hy => ?_, ?_, ?_⟩
  · exact (convexHull_min hverts.1 fun u hu v hv s r hs hr hsr => by
      change PY84DPFacets.dot _ (s • u + r • v) ≤ _
      have hl : PY84DPFacets.dot (redIneqVec d n a) (s • u + r • v) =
          s * PY84DPFacets.dot (redIneqVec d n a) u + r * PY84DPFacets.dot (redIneqVec d n a) v := by
        simp only [PY84DPFacets.dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
      have h1 := mul_nonneg hs (sub_nonneg.mpr hu); have h2 := mul_nonneg hr (sub_nonneg.mpr hv)
      have hR : s * redIneqRhs n a β + r * redIneqRhs n a β = redIneqRhs n a β := by rw [← add_mul, hsr, one_mul]
      linarith only [hl, h1, h2, hR]) hy
  · rcases hverts.2.1 with ⟨x, hx, hlt⟩; exact ⟨x, subset_convexHull ℚ _ hx, hlt⟩
  · rcases hverts.2.2 with ⟨v, hv, hvInd⟩; exact ⟨v, fun i => ⟨subset_convexHull ℚ _ (hv i).1, (hv i).2⟩, hvInd⟩

/-- Coefficient vector on `FullVec d n` of the nonnegativity inequality `x i0 ω0 ≥ 0`. -/
def nonnegFullVec {d n : ℕ} (i0 : Fin n) (ω0 : F2Vec d) : FullVec d n :=
  fun i ω => if i = i0 ∧ ω = ω0 then 1 else 0

private theorem claim_nonneg_zero_ones {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n) (hdn : ¬ (d = 1 ∧ n = 3)) :
    FullFacetClaim d n (nonnegFullVec ⟨0, by omega⟩ (f2Ones d)) 0 := by
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
  have h1ne0 : f2Ones d ≠ 0 := fun h => by have := congrFun h ⟨0, hd⟩; simp [f2Ones] at this
  refine ⟨fun ξ _ => Finset.sum_nonneg fun i _ => by simp [nonnegFullVec]; split_ifs <;> norm_num,
    ?_, ⟨0, Finset.sum_const_zero, Finset.sum_eq_zero fun i _ => by simp [nonnegFullVec, h1ne0.symm]⟩, ?_⟩
  · rcases fullCT_pair hz01 (f2Ones d) with ⟨hmem, _⟩
    let ξ := fun i => if i = z0 ∨ i = z1 then f2Ones d else 0
    refine ⟨ξ, hmem, ?_⟩; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase z0, nonnegFullVec z0 (f2Ones d) i (ξ i) :=
      Finset.sum_nonneg fun i _ => by dsimp [nonnegFullVec]; split_ifs <;> norm_num
    linarith [show nonnegFullVec z0 (f2Ones d) z0 (ξ z0) = 1 by simp [nonnegFullVec, ξ]]
  · intro c γ hhold
    let μ : Fin n → ℚ := fun i => c i 0; let t : ℚ := c z0 (f2Ones d) - c z0 0
    let c' : FullVec d n := fun i ω => c i ω - t * nonnegFullVec z0 (f2Ones d) i ω - μ i
    let γ' : ℚ := γ - ∑ i : Fin n, μ i
    have hc'0 : ∀ i, c' i 0 = 0 := fun i => by simp [c', μ, nonnegFullVec, h1ne0.symm]
    have hc'01 : c' z0 (f2Ones d) = 0 := by simp [c', t, μ, nonnegFullVec]
    have hhold' : ∀ ξ ∈ fullCT d n, ξ z0 ≠ f2Ones d → ∑ i, c' i (ξ i) = γ' := fun ξ hξ hne => by
      have hA : ∑ i, nonnegFullVec z0 (f2Ones d) i (ξ i) = 0 := Finset.sum_eq_zero fun i _ => by
        by_cases hi : i = z0 <;> simp [nonnegFullVec, hi, hne]
      have hs := hhold ξ hξ hA
      simp only [c', Finset.sum_sub_distrib, ← Finset.mul_sum, hA, mul_zero, sub_zero]; linarith
    have hγ' : γ' = 0 := by simpa [hc'0] using (hhold' 0 Finset.sum_const_zero (fun h => h1ne0 h.symm)).symm
    have hpairNE : ∀ p q : Fin n, p ≠ q → ∀ ω : F2Vec d, ω ≠ f2Ones d → c' p ω = -c' q ω := fun p q hpq ω hω => by
      rcases fullCT_pair hpq ω with ⟨hmem, hev⟩
      have hne : (if z0 = p ∨ z0 = q then ω else 0) ≠ f2Ones d := by split_ifs <;> simp [hω, h1ne0.symm]
      linarith [hhold' _ hmem hne, hev c' hc'0, hγ']
    have hc'NE : ∀ (i : Fin n) (ω : F2Vec d), ω ≠ f2Ones d → c' i ω = 0 := fun i ω hω => by
      let j : Fin n := ⟨if i.val + 1 < n then i.val + 1 else 0, by split_ifs <;> omega⟩
      let k : Fin n := ⟨if i.val + 2 < n then i.val + 2 else i.val + 2 - n, by split_ifs <;> omega⟩
      have hij : i ≠ j := fun h => by simp [j, Fin.ext_iff] at h; split_ifs at h <;> omega
      have hjk : j ≠ k := fun h => by simp [j, k, Fin.ext_iff] at h; split_ifs at h <;> omega
      have hik : i ≠ k := fun h => by simp [k, Fin.ext_iff] at h; split_ifs at h <;> omega
      linarith [hpairNE i j hij ω hω, hpairNE j k hjk ω hω, hpairNE k i hik.symm ω hω]
    have hc'1 : ∀ i : Fin n, c' i (f2Ones d) = 0 := fun i => by
      by_cases hi0 : i = z0
      · subst hi0; exact hc'01
      · by_cases hn4 : 4 ≤ n
        · let j : Fin n := ⟨if i.val = 1 then 2 else 1, by split_ifs <;> omega⟩
          let k : Fin n := ⟨if i.val = 1 then 3 else if i.val = 2 then 3 else 2, by split_ifs <;> omega⟩
          have hz0i : z0 ≠ i := Ne.symm hi0
          have hz0j : z0 ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp [z0, j] at this; split_ifs at this
          have hz0k : z0 ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp [z0, k] at this; split_ifs at this
          have hij : i ≠ j := fun h => by simp [j, Fin.ext_iff] at h; split_ifs at h <;> omega
          have hjk : j ≠ k := fun h => by simp [j, k, Fin.ext_iff] at h; split_ifs at h <;> omega
          have hik : i ≠ k := fun h => by simp [k, Fin.ext_iff] at h; split_ifs at h <;> omega
          have hp1 : ∀ p q : Fin n, p ≠ z0 → q ≠ z0 → p ≠ q → c' p (f2Ones d) = -c' q (f2Ones d) :=
            fun p q hp0 hq0 hpq => by
              rcases fullCT_pair hpq (f2Ones d) with ⟨hmem, hev⟩
              linarith [hhold' _ hmem (by simp [hp0.symm, hq0.symm, h1ne0.symm]), hev c' hc'0, hγ']
          linarith [hp1 i j hz0i.symm hz0j.symm hij, hp1 j k hz0j.symm hz0k.symm hjk,
            hp1 k i hz0k.symm hz0i.symm hik.symm]
        · have hn3 : n = 3 := by omega
          have hd2 : 2 ≤ d := by omega
          have hi0' : i.val ≠ 0 := fun hv => hi0 (Fin.ext (by simpa [z0] using hv))
          have hiLt : i.val < 3 := hn3 ▸ i.isLt; let u0 : F2Vec d := f2Unit ⟨0, hd⟩
          have hu0ne1 : u0 ≠ f2Ones d := fun h => absurd (congrFun h ⟨1, hd2⟩) (by simp [u0, f2Unit, f2Ones])
          have haddNe1 : f2Ones d + u0 ≠ f2Ones d := fun h => by
            have := congrFun h ⟨0, hd⟩; simp [u0, f2Unit, f2Ones] at this
          let j : Fin n := ⟨3 - i.val, by omega⟩
          have hjz0 : j ≠ z0 := fun h => by simp [j, z0, Fin.ext_iff] at h; omega
          have hij : i ≠ j := fun h => by simp [j, Fin.ext_iff] at h; omega
          rcases fullCT_triple (u := f2Ones d) (v := u0) (w := f2Ones d + u0) hi0 hij hjz0.symm
            (by ext q; exact (show ∀ x y : ZMod 2, x + y + (x + y) = 0 by decide) _ _) with ⟨hmem, hev⟩
          have hh := hhold' _ hmem (by simp [Ne.symm hi0, hu0ne1]); have hev' := hev c' hc'0
          dsimp only at hh hev'; linarith [hh, hev', hc'NE z0 u0 hu0ne1, hc'NE j (f2Ones d + u0) haddNe1, hγ']
    refine ⟨t, μ, fun i ω => ?_, by linarith⟩
    have hzero : c' i ω = 0 := by by_cases h1 : ω = f2Ones d <;> [subst h1; exact hc'NE i ω h1]; exact hc'1 i
    dsimp [c'] at hzero; linarith

/-- **Theorem 4.4(3):** For `d ≥ 1`, `n ≥ 3`, and `(d, n) ≠ (1, 3)`, every nonnegativity
inequality `x i0 ω0 ≥ 0` defines a facet of `ctpRedVerts d n` and `ctpRed d n`. -/
theorem thm_4_4_3_nonneg_isFacet {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n) (hdn : ¬ (d = 1 ∧ n = 3))
    (i0 : Fin n) (ω0 : F2Vec d) :
    PY84DPFacets.IsFacet (ctpRedVerts d n)
        (redIneqVec d n (nonnegFullVec i0 ω0)) (redIneqRhs n (nonnegFullVec i0 ω0) 0) ∧
      PY84DPFacets.IsFacet (ctpRed d n)
        (redIneqVec d n (nonnegFullVec i0 ω0)) (redIneqRhs n (nonnegFullVec i0 ω0) 0) := by
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
  let p := Equiv.swap z0 i0; let δ := ω0 + f2Ones d
  let σ : Fin n → F2Vec d := fun i => if i = z0 ∨ i = z1 then δ else 0
  have hσ : ∑ i, σ i = 0 := by
    rw [← Finset.add_sum_erase Finset.univ σ (Finset.mem_univ z0),
      ← Finset.add_sum_erase _ σ (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z1⟩)]
    have hr : ∑ i ∈ (Finset.univ.erase z0).erase z1, σ i = 0 := Finset.sum_eq_zero fun i hi => by
      simp [σ, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
    simp [σ, hr, f2_add_self]
  have hpull := fullFacetClaim_pull p (LinearEquiv.refl (ZMod 2) (F2Vec d)) σ hσ
    (claim_nonneg_zero_ones hd hn hdn)
  have heq : (fun i ω => nonnegFullVec z0 (f2Ones d) (p.symm i) (ω + σ (p.symm i))) =
      nonnegFullVec i0 ω0 := by
    ext i ω
    have hpsym : p.symm i = z0 ↔ i = i0 := by rw [Equiv.symm_apply_eq]; simp [p]
    have hpz : p.symm i0 = z0 := by simp [p]
    simp only [nonnegFullVec, hpsym]
    by_cases hi : i = i0
    · rw [hi, hpz]
      have hzA : ∀ a b : ZMod 2, b + (a + b) = a := by decide
      have hzB : ∀ a b : ZMod 2, a + (a + b) = b := by decide
      have hω : (ω + σ z0 = f2Ones d) ↔ (ω = ω0) := by
        simp only [σ, δ, true_or, ↓reduceIte]; constructor <;> intro h
        · exact (f2_add_add_cancel ω (ω0 + f2Ones d)).symm.trans
            (by rw [h]; exact funext fun k => hzA _ _)
        · rw [h]; exact funext fun k => hzB _ _
      simp [hω]
    · simp [hi]
  dsimp only [LinearEquiv.refl_apply] at hpull; rw [heq] at hpull; exact isFacet_of_fullFacetClaim hpull

/-- Explicit guard for **Theorem 4.4(3):** When `(d, n) = (1, 3)`, nonnegativity `x i0 ω0 ≥ 0`
never defines a facet of `ctpRed 1 3`. -/
theorem not_isFacet_nonneg_one_three (i0 : Fin 3) (ω0 : F2Vec 1) :
    ¬ PY84DPFacets.IsFacet (ctpRed 1 3)
        (redIneqVec 1 3 (nonnegFullVec i0 ω0)) (redIneqRhs 3 (nonnegFullVec i0 ω0) 0) := by
  rintro ⟨_, _, v, hv, hvInd⟩
  let j1 : Fin 3 := ⟨(i0.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let j2 : Fin 3 := ⟨(i0.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hj1ne : j1 ≠ i0 := by fin_cases i0 <;> decide
  have hj2ne : j2 ≠ i0 := by fin_cases i0 <;> decide
  have hj12 : j1 ≠ j2 := by fin_cases i0 <;> decide
  let ω1 : F2Vec 1 := fun _ => 1
  have hω1ne : ω1 ≠ 0 := fun h => absurd (congrFun h 0) (by simp [ω1])
  let c0 := redCoordEquiv 1 3 (i0, ⟨ω1, hω1ne⟩); let c1 := redCoordEquiv 1 3 (j1, ⟨ω1, hω1ne⟩)
  let c2 := redCoordEquiv 1 3 (j2, ⟨ω1, hω1ne⟩)
  have hunNZ : (Finset.univ : Finset (NonZeroF2 1)) = {⟨ω1, hω1ne⟩} := by
    ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; apply Subtype.ext; ext q; fin_cases q
    exact (zmod2_eq_zero_or_one _).resolve_left fun h0 => ω.2 (funext fun q' => by fin_cases q'; exact h0)
  have hcov : ∀ k : Fin (ctpRedDim 1 3), k = c0 ∨ k = c1 ∨ k = c2 := fun k => by
    rcases he : (redCoordEquiv 1 3).symm k with ⟨r, ω'⟩
    have hk : k = redCoordEquiv 1 3 (r, ⟨ω1, hω1ne⟩) := by
      rw [← (by simpa [hunNZ] using Finset.mem_univ ω' : ω' = ⟨ω1, hω1ne⟩), ← he, Equiv.apply_symm_apply]
    rcases show r = i0 ∨ r = j1 ∨ r = j2 by fin_cases i0 <;> fin_cases r <;> decide with rfl | rfl | rfl <;>
      [exact Or.inl hk; exact Or.inr (Or.inl hk); exact Or.inr (Or.inr hk)]
  have hf1 : ∀ x : FullVec 1 3, (∀ i, x i 0 + x i ω1 = 1) →
      ∀ (I : Finset (Fin 3)), losEval ω1 I x = ∑ i ∈ I, (1 - x i ω1) + ∑ i ∈ Iᶜ, x i ω1 := fun x hx I => by
    unfold losEval; congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [Fintype.sum_eq_add_sum_subtype_ne (fun ω => if f2Dot ω1 ω = 0 then x i ω else 0) 0,
        hunNZ, Finset.sum_singleton]; simp [f2Dot, ω1]; linarith [hx i]
    · rw [Fintype.sum_eq_add_sum_subtype_ne (fun ω => if f2Dot ω1 ω = 1 then x i ω else 0) 0,
        hunNZ, Finset.sum_singleton]; simp [f2Dot, ω1]
  have heval : ∀ y ∈ ctpRed 1 3, (redLift 1 3 y) ∈ fullCTP 1 3 ∧ (∀ i, (redLift 1 3 y) i 0 + (redLift 1 3 y) i ω1 = 1) ∧
      (redLift 1 3 y) i0 ω1 = y c0 ∧ (redLift 1 3 y) j1 ω1 = y c1 ∧ (redLift 1 3 y) j2 ω1 = y c2 := fun y hy => by
    have hx := redLift_mem_fullCTP hy
    have htr : ∀ i, (redLift 1 3 y) i 0 + (redLift 1 3 y) i ω1 = 1 := fun i => by
      have hs := fullCTP_transversal hx i
      rwa [Fintype.sum_eq_add_sum_subtype_ne (fun ω => redLift 1 3 y i ω) 0, hunNZ, Finset.sum_singleton] at hs
    have hyc : ∀ r : Fin 3, (redLift 1 3 y) r ω1 = y (redCoordEquiv 1 3 (r, ⟨ω1, hω1ne⟩)) := fun r => by
      dsimp only [redLift, AffineMap.coe_mk]; simp [hω1ne]
    exact ⟨hx, htr, hyc i0, hyc j1, hyc j2⟩
  have hface : ∃ a0 s b0 : ℚ, (s = 1 ∨ s = -1) ∧ ∀ y ∈ PY84DPFacets.face (ctpRed 1 3)
      (redIneqVec 1 3 (nonnegFullVec i0 ω0)) (redIneqRhs 3 (nonnegFullVec i0 ω0) 0),
      y c0 = a0 ∧ y c1 + s * y c2 = b0 := by
    have hx0 : ∀ (y : Fin (ctpRedDim 1 3) → ℚ) (ωt : F2Vec 1), ωt = ω0 →
        PY84DPFacets.dot (redIneqVec 1 3 (nonnegFullVec i0 ω0)) y = redIneqRhs 3 (nonnegFullVec i0 ω0) 0 →
        (redLift 1 3 y) i0 ωt = 0 := fun y ωt hωt hd => by
      subst hωt; have hl := redIneq_dot_lift 1 3 (nonnegFullVec i0 ωt) y; rw [hd] at hl; unfold redIneqRhs at hl
      have hs : ∑ i, ∑ ω, nonnegFullVec i0 ωt i ω * redLift 1 3 y i ω = redLift 1 3 y i0 ωt := by
        rw [Finset.sum_eq_single i0 (fun i _ hne => Finset.sum_eq_zero fun ω _ => by simp [nonnegFullVec, hne])
          (fun hm => (hm (Finset.mem_univ _)).elim), Finset.sum_eq_single ωt (fun ω _ hne => by
            simp [nonnegFullVec, hne]) (fun hm => (hm (Finset.mem_univ _)).elim)]; simp [nonnegFullVec]
      linarith
    by_cases hω0 : ω0 = ω1
    · refine ⟨0, -1, 0, Or.inr rfl, fun y hy => ?_⟩
      rcases heval y hy.1 with ⟨hx, htr, _, hy1, hy2⟩; have hxEq := hx0 y ω1 hω0.symm hy.2
      have hl1 := los_valid_fullCTP ω1 (by simp : Odd ({j1} : Finset (Fin 3)).card) hx
      have hl2 := los_valid_fullCTP ω1 (by simp : Odd ({j2} : Finset (Fin 3)).card) hx; rw [hf1 _ htr] at hl1 hl2
      rw [(by fin_cases i0 <;> decide : ({j1}ᶜ : Finset (Fin 3)) = {i0, j2}),
        Finset.sum_singleton, Finset.sum_pair hj2ne.symm] at hl1
      rw [(by fin_cases i0 <;> decide : ({j2}ᶜ : Finset (Fin 3)) = {i0, j1}),
        Finset.sum_singleton, Finset.sum_pair hj1ne.symm] at hl2
      exact ⟨by linarith, by linarith⟩
    · have hω00 : ω0 = 0 := funext fun q : Fin 1 => by
        fin_cases q; exact (zmod2_eq_zero_or_one (ω0 0)).resolve_right
          fun h1 => hω0 (funext fun q' => by fin_cases q'; exact h1)
      refine ⟨1, 1, 1, Or.inl rfl, fun y hy => ?_⟩
      rcases heval y hy.1 with ⟨hx, htr, _, hy1, hy2⟩; have hxEq := hx0 y 0 hω00.symm hy.2
      have hl0 := los_valid_fullCTP ω1 (by simp : Odd ({i0} : Finset (Fin 3)).card) hx
      have hlU := los_valid_fullCTP ω1 (show Odd (Finset.univ : Finset (Fin 3)).card from ⟨1, rfl⟩) hx
      rw [hf1 _ htr] at hl0 hlU
      have hu3 : ∑ i : Fin 3, (1 - redLift 1 3 y i ω1) =
          (1 - redLift 1 3 y i0 ω1) + (1 - redLift 1 3 y j1 ω1) + (1 - redLift 1 3 y j2 ω1) := by
        fin_cases i0 <;> simp [j1, j2, Fin.sum_univ_three] <;> ring
      rw [(by fin_cases i0 <;> decide : ({i0}ᶜ : Finset (Fin 3)) = {j1, j2}),
        Finset.sum_singleton, Finset.sum_pair hj12] at hl0
      simp only [Finset.compl_univ, Finset.sum_empty, add_zero, hu3] at hlU
      have hy0' : redLift 1 3 y i0 ω1 = 1 := by linarith [htr i0, hxEq]
      exact ⟨by linarith, by linarith⟩
  rcases hface with ⟨a0, s, b0, hs, hfaceEq⟩
  let e : Fin 3 ≃ Fin (ctpRedDim 1 3) := finCongr (by decide : 3 = ctpRedDim 1 3)
  let w : Fin 3 → Fin (ctpRedDim 1 3) → ℚ := fun r => v (e r)
  have hw0 := hfaceEq (w 0) (hv (e 0)); have hw1 := hfaceEq (w 1) (hv (e 1)); have hw2 := hfaceEq (w 2) (hv (e 2))
  let α1 : ℚ := if w 1 c1 - w 0 c1 = 0 then 1 else w 2 c1 - w 0 c1
  let α2 : ℚ := if w 1 c1 - w 0 c1 = 0 then 0 else -(w 1 c1 - w 0 c1)
  have hcomb : α1 • (w 1 -ᵥ w 0) + α2 • (w 2 -ᵥ w 0) = 0 := by
    ext k
    have hc12 : ∀ r : Fin 3, r = 1 ∨ r = 2 → (w r c1 - w 0 c1) + s * (w r c2 - w 0 c2) = 0 :=
      fun r hr => by rcases hr with rfl | rfl <;> linarith [hw0.2, hw1.2, hw2.2]
    simp only [Pi.add_apply, Pi.smul_apply, vsub_eq_sub, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    rcases hcov k with rfl | rfl | rfl
    · dsimp [α1, α2]; split_ifs <;> simp [hw0.1, hw1.1, hw2.1]
    · dsimp [α1, α2]; split_ifs with h0
      · linarith
      · ring
    · have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have hsu : s * (α1 * (w 1 c2 - w 0 c2) + α2 * (w 2 c2 - w 0 c2)) = 0 := by
        have h1 := hc12 1 (Or.inl rfl); have h2 := hc12 2 (Or.inr rfl)
        dsimp [α1, α2]; split_ifs with h0
        · linear_combination h1 - h0
        · linear_combination (w 2 c1 - w 0 c1) * h1 - (w 1 c1 - w 0 c1) * h2
      exact (mul_eq_zero.mp hsu).resolve_left hs0
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℚ w 0).mp (hvInd.comp_embedding e.toEmbedding)
  have hcoeffs := (Fintype.linearIndependent_iff.mp hlin) (fun idx => if idx.1 = 1 then α1 else α2) (by
    have hun : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨i, hi⟩; fin_cases i; exact absurd rfl hi; simp; simp
    rw [hun, Finset.sum_pair (by decide)]; simpa [vsub_eq_sub] using hcomb)
  have h1 := hcoeffs ⟨1, by decide⟩; have h2 := hcoeffs ⟨2, by decide⟩
  dsimp [α1, α2] at h1 h2; split_ifs at h1 h2 with h0; exact absurd h1 one_ne_zero; exact h0 (by linarith [h2])

private theorem claim_4_4a_eq (d' n : ℕ) (hn : 3 ≤ n) (c : FullVec (d' + 1) n) (γ : ℚ)
    (hhold : ∀ ξ ∈ fullCT (d' + 1) n,
      ∑ i : Fin n, losVec (f2Unit ⟨0, by omega⟩) {⟨0, by omega⟩} i (ξ i) = 1 → ∑ i : Fin n, c i (ξ i) = γ) :
    ∃ (t : ℚ) (μ : Fin n → ℚ),
      (∀ i ω, c i ω = t * losVec (f2Unit ⟨0, by omega⟩) {⟨0, by omega⟩} i ω + μ i) ∧
      γ = t * 1 + ∑ i : Fin n, μ i := by
  induction d' generalizing γ with
  | zero =>
    let z0 : Fin n := ⟨0, by omega⟩; let e0 : F2Vec 1 := f2Unit ⟨0, by omega⟩
    let a := losVec e0 {z0}; let t := c z0 0 - c z0 e0; let μ : Fin n → ℚ := fun i => c i 0 - t * a i 0
    let c' : FullVec 1 n := fun i ω => c i ω - t * a i ω - μ i; let γ' := γ - t * 1 - ∑ i : Fin n, μ i
    have ha0 : ∀ i, a i 0 = if i = z0 then 1 else 0 := fun i => by simp [a, losVec, f2Dot]
    have ha1 : ∀ i, a i e0 = if i = z0 then 0 else 1 := fun i => by
      dsimp [a, losVec, e0]; rw [f2Dot_f2Unit]; simp [f2Unit]
    have hc'0 : ∀ i, c' i 0 = 0 := fun i => by simp [c', μ]
    have hc'z0e : c' z0 e0 = 0 := by dsimp [c', t, μ]; rw [ha0 z0, ha1 z0]; simp
    have hγ' : γ' = 0 := by
      have hA0 : ∑ i : Fin n, a i 0 = 1 := by simp [ha0]
      have hhold0 : ∑ i, c i 0 = γ := hhold 0 Finset.sum_const_zero hA0
      have hcs0 : ∑ i : Fin n, c' i 0 = 0 := Finset.sum_eq_zero fun i _ => hc'0 i
      simp only [c', Finset.sum_sub_distrib, ← Finset.mul_sum, hA0, hhold0, mul_one] at hcs0
      dsimp [γ']; linarith
    have hc'je : ∀ j : Fin n, j ≠ z0 → c' j e0 = 0 := fun j hj => by
      rcases fullCT_pair hj.symm e0 with ⟨hmem, hev⟩
      have ha' := hev (fun i ω => a i ω - a i 0) (fun i => sub_self _)
      simp only [Finset.sum_sub_distrib, ha0, ha1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ha'
      have hA : ∑ i : Fin n, a i (if i = z0 ∨ i = j then e0 else 0) = 1 := by
        have hnz : j ≠ z0 := hj
        have h10' : (if j = z0 then (0 : ℚ) else 1) - (if j = z0 then 1 else 0) = 1 := by simp [hnz]
        linarith [ha', h10']
      have hce := hhold _ hmem hA
      have hcev := hev c' hc'0; simp only [c', Finset.sum_sub_distrib, ← Finset.mul_sum, hA, mul_one, hce] at hcev
      dsimp [c', γ'] at hc'z0e hγ' ⊢; linarith
    have h01 : ∀ ω : F2Vec 1, ω = 0 ∨ ω = e0 := fun ω => by
      rcases zmod2_eq_zero_or_one (ω 0) with h | h <;> [left; right] <;> ext k <;> fin_cases k <;> simp [e0, f2Unit, h]
    refine ⟨t, μ, fun i ω => ?_, by dsimp [γ'] at hγ'; linarith⟩
    have hzero : c' i ω = 0 := by
      rcases h01 ω with rfl | rfl; exact hc'0 i; by_cases hi : i = z0 <;> [exact hi ▸ hc'z0e; exact hc'je i hi]
    dsimp [c'] at hzero; linarith
  | succ d' ih =>
    let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩; let z2 : Fin n := ⟨2, by omega⟩
    have hz01 : z0 ≠ z1 := fun h => by simp [z0, z1, Fin.ext_iff] at h
    have hz02 : z0 ≠ z2 := fun h => by simp [z0, z2, Fin.ext_iff] at h
    have hz12 : z1 ≠ z2 := fun h => by simp [z1, z2, Fin.ext_iff] at h
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    let e0 : F2Vec (d' + 2) := f2Unit 0; let e0' : F2Vec (d' + 1) := f2Unit 0
    let snoc0 : F2Vec (d' + 1) → F2Vec (d' + 2) := fun ω => Fin.snoc ω 0
    have hlos_snoc : ∀ i ω', losVec e0 {z0} i (snoc0 ω') = losVec e0' {z0} i ω' := fun i ω' => by
      have hd : f2Dot e0 (snoc0 ω') = f2Dot e0' ω' := by
        rw [f2Dot_f2Unit, f2Dot_f2Unit]; dsimp [snoc0]
        rw [← Fin.castSucc_zero (n := d' + 1), Fin.snoc_castSucc]
      simp [losVec, hd]
    have hsnoc_ct : ∀ ξ' ∈ fullCT (d' + 1) n, (fun i => snoc0 (ξ' i)) ∈ fullCT (d' + 2) n := fun ξ' hξ' => by
      change ∑ i, snoc0 (ξ' i) = 0; ext q
      induction q using Fin.lastCases with
      | last => simp [snoc0]
      | cast r => simpa [snoc0, Finset.sum_apply] using congrFun hξ' r
    rcases ih (fun i ω' => c i (snoc0 ω')) γ (fun ξ' hξ' hEq =>
        hhold _ (hsnoc_ct ξ' hξ') (by simpa [e0, e0', z0, hlos_snoc] using hEq)) with ⟨t, μ, hct, hγ⟩
    let a := losVec e0 {z0}; let c' : FullVec (d' + 2) n := fun i ω => c i ω - t * a i ω - μ i
    have haEval : ∀ r ω', a r ω' = if ω' 0 = 0 then (if r = z0 then 1 else 0) else (if r = z0 then 0 else 1) :=
      fun r ω' => by
        dsimp [a, losVec, e0]; rw [f2Dot_f2Unit]
        by_cases hr : r = z0 <;> rcases zmod2_eq_zero_or_one (ω' 0) with h | h <;> simp [hr, h, h10]
    have hhold' : ∀ ξ ∈ fullCT (d' + 2) n, ∑ i, a i (ξ i) = 1 → ∑ i, c' i (ξ i) = 0 := fun ξ hξ hEq => by
      have hh := hhold ξ hξ hEq
      simp only [c', Finset.sum_sub_distrib, ← Finset.mul_sum, hEq, mul_one, hh]; linarith
    have hc'last0 : ∀ i (ω : F2Vec (d' + 2)), ω (Fin.last (d' + 1)) = 0 → c' i ω = 0 := fun i ω hlast => by
      have hω : ω = snoc0 (Fin.init ω) := by
        ext q; induction q using Fin.lastCases with
        | last => simpa [snoc0] using hlast | cast r => simp [snoc0, Fin.init]
      rw [hω]; dsimp only [c', a]; rw [hlos_snoc]; rw [hct i (Fin.init ω)]; dsimp [e0', z0]; ring
    have hc'0 : ∀ i, c' i 0 = 0 := fun i => hc'last0 i 0 rfl
    have hc'01 : ∀ i (ω : F2Vec (d' + 2)), ω 0 = 0 → c' i ω = 0 := fun i ω h0 => by
      have hpair : ∀ p q : Fin n, p ≠ q → c' p ω = -c' q ω := fun p q hpq => by
        rcases fullCT_pair hpq ω with ⟨hmem, hev⟩
        have hif0 : ∀ r : Fin n, (if r = p ∨ r = q then ω else 0) (0 : Fin (d' + 2)) = 0 := fun r => by
          split_ifs <;> simp [h0]
        linarith [hhold' _ hmem (by simp [haEval, hif0]), hev c' hc'0]
      let j : Fin n := ⟨if i.val + 1 < n then i.val + 1 else 0, by split_ifs <;> omega⟩
      let k : Fin n := ⟨if i.val + 2 < n then i.val + 2 else i.val + 2 - n, by split_ifs <;> omega⟩
      have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; split_ifs at this <;> omega
      have hjk : j ≠ k := fun h => by have := congrArg Fin.val h; dsimp [j, k] at this; split_ifs at this <;> omega
      have hik : i ≠ k := fun h => by have := congrArg Fin.val h; dsimp [k] at this; split_ifs at this <;> omega
      linarith [hpair i j hij, hpair j k hjk, hpair k i hik.symm]
    have hc'11 : ∀ i (ω : F2Vec (d' + 2)), ω 0 = 1 → ω (Fin.last (d' + 1)) = 1 →
        c' i ω = 0 := fun i ω h0 hlast => by
      let uL : F2Vec (d' + 2) := f2Unit (Fin.last (d' + 1))
      have huL0 : uL 0 = 0 := by simp [uL, f2Unit, Fin.ext_iff]
      have huLL : uL (Fin.last (d' + 1)) = 1 := by simp [uL, f2Unit]
      have hwu0 : (ω + uL) 0 = 1 := by change ω 0 + uL 0 = 1; rw [h0, huL0]; decide
      have hwuL : (ω + uL) (Fin.last (d' + 1)) = 0 := by
        change ω (Fin.last (d' + 1)) + uL (Fin.last (d' + 1)) = 0; rw [hlast, huLL]; decide
      have hsum : ω + (ω + uL) + uL = 0 := by
        ext q; exact (show ∀ x y : ZMod 2, x + (x + y) + y = 0 from by decide) _ _
      by_cases hi0 : i = z0
      · subst hi0; rcases fullCT_triple (u := ω) (v := ω + uL) (w := uL) hz01 hz02 hz12 hsum with ⟨hmem, hev⟩
        have hA : ∑ r, a r (if r = z0 then ω else if r = z1 then ω + uL else if r = z2 then uL else 0) = 1 := by
          rw [Finset.sum_eq_single z1]
          · simp [haEval, hwu0, hz01.symm, h10]
          · intro r _ hr1; by_cases hr0 : r = z0
            · subst hr0; simp [haEval, h0, h10]
            · by_cases hr2 : r = z2
              · subst hr2; simp [haEval, hr0, hr1, huL0]
              · simp [haEval, hr0, hr1, hr2]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hev' := hev c' hc'0; dsimp only at hev'
        linarith [hhold' _ hmem hA, hev', hc'last0 z1 (ω + uL) hwuL, hc'01 z2 uL huL0]
      · let j := if i = z1 then z2 else z1
        have hij : i ≠ j := by dsimp [j]; split_ifs <;> simp [*]
        have hj0 : j ≠ z0 := by dsimp [j]; split_ifs <;> simp [hz01.symm, hz02.symm]
        rcases fullCT_triple (u := ω) (v := ω + uL) (w := uL) hi0 hij hj0.symm hsum with ⟨hmem, hev⟩
        have hA : ∑ r, a r (if r = i then ω else if r = z0 then ω + uL else if r = j then uL else 0) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [haEval, hi0, h0, h10]
          · intro r _ hri; by_cases hr0 : r = z0
            · subst hr0; simp [haEval, hri, hwu0, h10]
            · by_cases hrj : r = j
              · subst hrj; simp [haEval, hri, hr0, huL0]
              · simp [haEval, hri, hr0, hrj]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hev' := hev c' hc'0; dsimp only at hev'
        linarith [hhold' _ hmem hA, hev', hc'last0 z0 (ω + uL) hwuL, hc'01 j uL huL0]
    refine ⟨t, μ, fun i ω => ?_, hγ⟩
    have hzero : c' i ω = 0 := by
      rcases zmod2_eq_zero_or_one (ω (Fin.last (d' + 1))) with hl | hl
      · exact hc'last0 i ω hl
      · rcases zmod2_eq_zero_or_one (ω 0) with h0 | h0
        · exact hc'01 i ω h0
        · exact hc'11 i ω h0 hl
    dsimp [c', a, e0, z0] at hzero
    rw [show (0 : Fin (d' + 2)) = ⟨0, by omega⟩ from rfl] at hzero; linarith

/-- **Claim 4.4a:** Canonical LOS facet certificate `losVec (f2Unit 0) {0} ≥ 1` on `fullCT d n`. -/
theorem claim_4_4a {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n) :
    FullFacetClaim d n (losVec (f2Unit ⟨0, hd⟩) {⟨0, by omega⟩}) 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd) with ⟨d', rfl⟩
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩; let z2 : Fin n := ⟨2, by omega⟩
  have hz12 : z1 ≠ z2 := fun h => by simp [z1, z2, Fin.ext_iff] at h
  have hz01 : z0 ≠ z1 := fun h => by simp [z0, z1, Fin.ext_iff] at h
  have hz02 : z0 ≠ z2 := fun h => by simp [z0, z2, Fin.ext_iff] at h
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let e0 : F2Vec (d' + 1) := f2Unit 0
  have hdot : ∀ ξ : Fin n → F2Vec (d' + 1), (∑ i, losVec e0 {z0} i (ξ i)) =
      losEval e0 {z0} (fullIncidenceVec ξ) := fun ξ => by
    rw [losEval_eq_sum_losVec]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (ξ i) (fun ω _ hne => by simp [fullIncidenceVec, hne.symm])
      (fun hm => (hm (Finset.mem_univ _)).elim)]; simp [fullIncidenceVec]
  refine ⟨fun ξ hξ => ?_, ?_, ⟨0, Finset.sum_const_zero, by simp [losVec, f2Dot]⟩, claim_4_4a_eq d' n hn⟩
  · change 1 ≤ ∑ i, losVec e0 {z0} i (ξ i); rw [hdot]
    exact los_valid_fullCTP e0 (by simp) (subset_convexHull ℚ _ ⟨ξ, hξ, rfl⟩)
  · rcases fullCT_pair hz12 e0 with ⟨hmem, _⟩; refine ⟨_, hmem, ?_⟩
    have haEval : ∀ r ω', losVec e0 {z0} r ω' = if ω' 0 = 0 then (if r = z0 then 1 else 0)
        else (if r = z0 then 0 else 1) := fun r ω' => by
      dsimp [losVec, e0]; rw [f2Dot_f2Unit]
      by_cases hr : r = z0 <;> rcases zmod2_eq_zero_or_one (ω' 0) with h | h <;> simp [hr, h, h10]
    have he0 : e0 0 = 1 := by simp [e0, f2Unit]
    have haR : ∀ r, losVec e0 {z0} r (if r = z1 ∨ r = z2 then e0 else 0) =
        if r = z0 ∨ r = z1 ∨ r = z2 then 1 else 0 := fun r => by
      rw [haEval]; by_cases hr1 : r = z1
      · subst hr1; simp [he0, hz01.symm, h10]
      · by_cases hr2 : r = z2
        · subst hr2; simp [he0, hz02.symm, h10]
        · by_cases hr0 : r = z0
          · subst hr0; simp [hz01, hz02]
          · simp [hr0, hr1, hr2]
    change 1 < ∑ i, losVec e0 {z0} i (if i = z1 ∨ i = z2 then e0 else 0); simp only [haR, Finset.sum_boole]
    have hnotmem : z0 ∉ ({z1, z2} : Finset (Fin n)) := by simp [hz01, hz02]
    have hcard : 3 ≤ ({z0, z1, z2} : Finset (Fin n)).card := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair hz12]
    have hle : (({z0, z1, z2} : Finset (Fin n)).card : ℚ) ≤
        ((Finset.univ.filter fun r : Fin n => r = z0 ∨ r = z1 ∨ r = z2).card : ℚ) :=
      Nat.cast_le.mpr (Finset.card_le_card fun r hr => by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hr)
    have hgt : (1 : ℚ) < (({z0, z1, z2} : Finset (Fin n)).card : ℚ) := by exact_mod_cast (by omega : 1 < 3)
    linarith

/-- **Theorem 4.4(4):** Every lifted odd-set inequality `LOS(η, I)` (`η ≠ 0`, `Odd I.card`)
defines a facet of both `ctpRedVerts d n` and `ctpRed d n` for `d ≥ 1, n ≥ 3`. -/
theorem thm_4_4_4_los_isFacet {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n) {η : F2Vec d} (hη : η ≠ 0)
    {I : Finset (Fin n)} (hI : Odd I.card) :
    PY84DPFacets.IsFacet (ctpRedVerts d n)
        (redIneqVec d n (losVec η I)) (redIneqRhs n (losVec η I) 1) ∧
      PY84DPFacets.IsFacet (ctpRed d n)
        (redIneqVec d n (losVec η I)) (redIneqRhs n (losVec η I) 1) := by
  rcases show ∃ k0 : Fin d, η k0 = 1 from by
      by_contra h; push Not at h
      exact hη (funext fun k => (zmod2_eq_zero_or_one (η k)).resolve_right (h k)) with ⟨k0, hk0⟩
  let s : Fin d ≃ Fin d := Equiv.swap ⟨0, hd⟩ k0
  have hs2 : ∀ r, s (s r) = r := fun r => Equiv.swap_apply_self ⟨0, hd⟩ k0 r
  let χ : F2Vec d →ₗ[ZMod 2] F2Vec d := {
    toFun := fun ω q => if q = k0 then f2Dot η ω else ω q
    map_add' := fun u v => by ext q; by_cases h : q = k0 <;> simp [h]; exact (f2DotLin η).map_add u v
    map_smul' := fun r u => by ext q; by_cases h : q = k0 <;> simp [h]; exact (f2DotLin η).map_smul r u }
  have hχ_dot : ∀ ω, f2Dot η (χ ω) = ω k0 := fun ω => by
    unfold f2Dot; rw [Fintype.sum_eq_add_sum_subtype_ne (fun q => η q * χ ω q) k0]
    have hrest : ∑ q : {q : Fin d // q ≠ k0}, η q.1 * χ ω q.1 = ∑ q : {q : Fin d // q ≠ k0}, η q.1 * ω q.1 :=
      Finset.sum_congr rfl fun q _ => by simp [χ, q.2]
    rw [hrest]; simp only [χ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hk0, one_mul]; unfold f2Dot
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun q => η q * ω q) k0, hk0, one_mul, add_assoc]
    rw [(by decide : ∀ x : ZMod 2, x + x = 0), add_zero]
  have hχ_inv : ∀ ω, χ (χ ω) = ω := fun ω => by
    ext q; dsimp [χ]; split_ifs with h
    · subst h; exact hχ_dot ω
    · rfl
  let φ : F2Vec d ≃ₗ[ZMod 2] F2Vec d := {
    toFun := fun ω q => χ ω (s q), invFun := fun ω q => χ (fun r => ω (s r)) q
    map_add' := fun u v => by ext q; simp [map_add], map_smul' := fun r u => by ext q; simp [map_smul]
    left_inv := fun ω => by ext q; simp [hs2, hχ_inv]
    right_inv := fun ω => by ext q; simpa [hs2] using congrFun (hχ_inv (fun r => ω (s r))) (s q) }
  rcases Finset.card_pos.mp hI.pos with ⟨i0, hi0⟩
  let z0 : Fin n := ⟨0, by omega⟩; let p := Equiv.swap z0 i0
  let σ : Fin n → F2Vec d := fun j => if p j ∈ I.erase i0 then f2Unit ⟨0, hd⟩ else 0
  have hσ : ∑ j, σ j = 0 := by
    have hcard : (Finset.univ.filter fun j => p j ∈ I.erase i0).card = (I.erase i0).card :=
      Finset.card_bij (fun j _ => p j) (fun _ hj => (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h => p.injective h)
        (fun b hb => ⟨p.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩, by simp⟩)
    have heven : Even (Finset.univ.filter fun j => p j ∈ I.erase i0).card := by
      rw [hcard, Finset.card_erase_of_mem hi0]; rcases hI with ⟨m, _⟩; exact ⟨m, by omega⟩
    ext q; simp only [Finset.sum_apply]
    have ht : ∀ c, σ c q = if p c ∈ I.erase i0 then (if q = ⟨0, hd⟩ then 1 else 0) else 0 := fun c => by
      dsimp [σ]; by_cases hc : p c ∈ I.erase i0 <;> by_cases hq : q = ⟨0, hd⟩ <;> simp [hc, hq, f2Unit]
    simp_rw [ht]; by_cases hq : q = ⟨0, hd⟩
    · simp only [hq, ↓reduceIte, Finset.sum_boole]; exact (natCast_zmod2_eq_zero_iff_even _).mpr heven
    · simp [hq]
  have hpull := fullFacetClaim_pull p φ σ hσ (claim_4_4a hd hn)
  have heq : (fun i ω => losVec (f2Unit ⟨0, hd⟩) {z0} (p.symm i) (φ ω + σ (p.symm i))) = losVec η I := by
    ext i ω
    have hdot_eq : f2Dot (f2Unit ⟨0, hd⟩) (φ ω + σ (p.symm i)) = f2Dot η ω + if i ∈ I.erase i0 then 1 else 0 := by
      rw [f2Dot_add_right, f2Dot_f2Unit, f2Dot_f2Unit, show φ ω ⟨0, hd⟩ = f2Dot η ω by
        simp [φ, s, χ, Equiv.swap_apply_left], show σ (p.symm i) ⟨0, hd⟩ = if i ∈ I.erase i0 then 1 else 0 by
        dsimp [σ]; rw [Equiv.apply_symm_apply]; split_ifs <;> simp [f2Unit]]
    have hpin : p.symm i ∈ ({z0} : Finset (Fin n)) ↔ i = i0 := by
      simp only [Finset.mem_singleton, p, Equiv.symm_swap]
      exact ⟨fun h => (Equiv.swap z0 i0).injective (by simpa [Equiv.swap_apply_left] using h),
        fun h => by rw [h, Equiv.swap_apply_right]⟩
    dsimp [losVec]; simp only [hdot_eq, hpin]; by_cases hi : i ∈ I <;> by_cases hiz : i = i0
    · subst hiz; simp [hi, Finset.notMem_erase i I]
    · simp only [hi, hiz, Finset.mem_erase.mpr ⟨hiz, hi⟩, ↓reduceIte]
      rcases zmod2_eq_zero_or_one (f2Dot η ω) with hd0 | hd0 <;> simp [hd0, show (1 : ZMod 2) + 1 ≠ 1 by decide]
    · exact absurd (hiz ▸ hi0) hi
    · simp [hi, hiz, show i ∉ I.erase i0 from fun h => hi (Finset.mem_erase.mp h).2]
  rw [heq] at hpull; exact isFacet_of_fullFacetClaim hpull

private noncomputable def ctpOneCoordEquiv (n : ℕ) : Fin (ctpRedDim 1 n) ≃ Fin n :=
  let ω1 : F2Vec 1 := fun _ => 1
  let hω1 : ω1 ≠ 0 := fun h => absurd (congrFun h 0) (by simp [ω1])
  { toFun := fun c => ((redCoordEquiv 1 n).symm c).1
    invFun := fun i => redCoordEquiv 1 n (i, ⟨ω1, hω1⟩)
    left_inv := fun c => by
      let q0 := (redCoordEquiv 1 n).symm c
      have hq0 : q0 = (q0.1, ⟨ω1, hω1⟩) := Prod.ext rfl (Subtype.ext (funext fun q => by
        fin_cases q; exact (zmod2_eq_zero_or_one _).resolve_left
          fun h0 => q0.2.2 (funext fun q' => by fin_cases q'; exact h0)))
      dsimp only; rw [← hq0]; exact Equiv.apply_symm_apply _ c
    right_inv := fun i => by simp }

/-- **Remark 4.1(2)–(4):** For `EVEN(n) = parityPolytope n`, dimension is `n` for `n ≥ 3`,
the nonnegativity bounds `0 ≤ x i ≤ 1` define facets for `n ≥ 4`, and every odd-set inequality
`osSum I x ≥ 1` (`Odd I.card`) defines a facet for `n ≥ 3`. -/
theorem rem_4_1_even_facets {n : ℕ} (hn : 3 ≤ n) :
    PY84DPFacets.IsFullDim (parityPolytope n) ∧
    (4 ≤ n → ∀ i0 : Fin n,
      PY84DPFacets.IsFacet (parityPolytope n) (fun j => if j = i0 then -1 else 0) 0 ∧
      PY84DPFacets.IsFacet (parityPolytope n) (fun j => if j = i0 then 1 else 0) 1) ∧
    ∀ I : Finset (Fin n), Odd I.card →
      PY84DPFacets.IsFacet (parityPolytope n) (fun j => if j ∈ I then 1 else -1) ((I.card : ℚ) - 1) := by
  let ω1 : F2Vec 1 := fun _ => 1
  let hω1 : ω1 ≠ 0 := fun h => absurd (congrFun h 0) (by simp [ω1])
  let e := ctpOneCoordEquiv n
  let L : (Fin (ctpRedDim 1 n) → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := {
    toFun := fun y i => y (e.symm i), invFun := fun z c => z (e c)
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    left_inv := fun y => by ext c; simp [e.symm_apply_apply]
    right_inv := fun z => by ext i; simp [e.apply_symm_apply] }
  have heSym : ∀ i : Fin n, e.symm i = redCoordEquiv 1 n (i, ⟨ω1, hω1⟩) := fun _ => rfl
  have hLimg : L.toLinearMap.toAffineMap '' ctpRed 1 n = parityPolytope n := by
    unfold parityPolytope binarySubspacePolytope
    rw [ctpRed_eq_convexHull, AffineMap.image_convexHull]
    congr 1; ext z; simp only [Set.mem_image, ctpRedVerts, exists_exists_and_eq_and]; constructor
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨fun i => ξ i 0, ?_, funext fun i => ?_⟩
      · ext r; fin_cases r; simpa [Matrix.mulVec, dotProduct] using congrFun hξ 0
      · simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe]
        dsimp only [L, redProj, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [heSym, Equiv.symm_apply_apply]
        change fullIncidenceVec ξ i ω1 = if ξ i 0 = 1 then 1 else 0
        rcases zmod2_eq_zero_or_one (ξ i 0) with h0 | h1
        · have hne : ξ i ≠ ω1 := fun h => by have := congrFun h 0; simp [ω1, h0] at this
          simp [fullIncidenceVec, h0, hne]
        · have heq : ξ i = ω1 := funext fun q => by fin_cases q; exact h1
          simp [fullIncidenceVec, h1, heq]
    · rintro ⟨w, hw, rfl⟩
      let ξ : Fin n → F2Vec 1 := fun i _ => w i
      have hξ : ξ ∈ fullCT 1 n := funext fun q => by
        fin_cases q; simpa [Matrix.mulVec, dotProduct] using congrFun hw 0
      refine ⟨ξ, hξ, funext fun i => ?_⟩
      simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe]
      dsimp only [L, redProj, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [heSym, Equiv.symm_apply_apply]
      change fullIncidenceVec ξ i ω1 = if w i = 1 then 1 else 0
      rcases zmod2_eq_zero_or_one (w i) with h0 | h0 <;> simp [fullIncidenceVec, ξ, ω1, h0, funext_iff]
  have hdotPerm : ∀ c y, PY84DPFacets.dot (fun i => c (e.symm i)) (L y) = PY84DPFacets.dot c y := fun c y => by
    unfold PY84DPFacets.dot
    exact Fintype.sum_equiv e.symm (fun i => c (e.symm i) * L y i) (fun k => c k * y k) fun _ => rfl
  have hFacetPush : ∀ {cR : Fin (ctpRedDim 1 n) → ℚ} {β : ℚ}, PY84DPFacets.IsFacet (ctpRed 1 n) cR β →
      PY84DPFacets.IsFacet (parityPolytope n) (fun i => cR (e.symm i)) β := by
    intro cR β ⟨hval, ⟨x, hx, hlt⟩, v, hv, hvInd⟩; rw [← hLimg]
    refine ⟨?_, ⟨L x, Set.mem_image_of_mem _ hx, ?_⟩, fun i => L (v (e.symm i)), fun i =>
        ⟨Set.mem_image_of_mem _ (hv _).1, ?_⟩,
      (hvInd.comp_embedding e.symm.toEmbedding).map' L.toLinearMap.toAffineMap L.injective⟩
    · rintro _ ⟨y, hy, rfl⟩; simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe]; rw [hdotPerm]; exact hval y hy
    · rwa [hdotPerm]
    · rw [hdotPerm]; exact (hv _).2
  refine ⟨?_, ?_, ?_⟩
  · rcases (thm_4_4_2_dim_fullCTP (by omega : 1 ≤ 1) hn).2 with ⟨v, hv, hvInd⟩
    let e1 : Fin (n + 1) ≃ Fin (ctpRedDim 1 n + 1) := finCongr (by simp [ctpRedDim])
    rw [← hLimg]; exact ⟨fun i => L (v (e1 i)), fun i => Set.mem_image_of_mem _ (hv _),
      (hvInd.comp_embedding e1.toEmbedding).map' L.toLinearMap.toAffineMap L.injective⟩
  · intro hn4 i0
    have h1 := hFacetPush (thm_4_4_3_nonneg_isFacet (by omega : 1 ≤ 1) hn (by omega) i0 ω1).2
    have h0 := hFacetPush (thm_4_4_3_nonneg_isFacet (by omega : 1 ≤ 1) hn (by omega) i0 0).2
    have h1c : (fun j => redIneqVec 1 n (nonnegFullVec i0 ω1) (e.symm j)) = fun j => if j = i0 then -1 else 0 := by
      ext j; by_cases hj : j = i0 <;> simp [redIneqVec, heSym, nonnegFullVec, hj, hω1.symm]
    have h0c : (fun j => redIneqVec 1 n (nonnegFullVec i0 0) (e.symm j)) = fun j => if j = i0 then 1 else 0 := by
      ext j; by_cases hj : j = i0 <;> simp [redIneqVec, heSym, nonnegFullVec, hj, hω1]
    rw [h1c, show redIneqRhs n (nonnegFullVec i0 ω1) 0 = 0 by simp [redIneqRhs, nonnegFullVec, hω1.symm]] at h1
    rw [h0c, show redIneqRhs n (nonnegFullVec i0 (0 : F2Vec 1)) 0 = 1 by simp [redIneqRhs, nonnegFullVec]] at h0
    exact ⟨h1, h0⟩
  · intro I hI
    have hf := hFacetPush (thm_4_4_4_los_isFacet (by omega : 1 ≤ 1) hn hω1 hI).2
    have hc : (fun j => redIneqVec 1 n (losVec ω1 I) (e.symm j)) = fun j => if j ∈ I then 1 else -1 := by
      ext j; by_cases hj : j ∈ I <;> simp [redIneqVec, heSym, losVec, f2Dot, ω1, hj]
    rwa [hc, show redIneqRhs n (losVec ω1 I) 1 = (I.card : ℚ) - 1 by
      simp [redIneqRhs, losVec, f2Dot, Finset.sum_ite_mem]] at hf

end PNP.FredeKM24CyclicTransversalCore
