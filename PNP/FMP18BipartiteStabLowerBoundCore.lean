/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FMP18TwoLevelConfigAndSimplicialCore
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card

/-!
# Bipartite Stable Set Polytopes and the `2^{Ω(d²)}` Lower Bound

This module formalizes Section 3 of Samuel Fiorini, Marco Macchia, and Kanstantsin Pashkovich,
*Bounds on the Number of 2-Level Polytopes, Cones, and Configurations*, *Discrete &
Computational Geometry* **65**(2):463–474 (2021), `doi:10.1007/s00454-020-00181-4`
(`arXiv:1806.06011`), entirely over `ℚ`, `ℤ`, and `ℕ` (no real numbers, no measure theory).

## Main definitions

* `stabVerts G`, `STAB G`: the characteristic vectors of stable sets of a simple graph `G` and
  their convex hull `STAB(G)`.
* `edgePolytope G`, `boxEdgePolytope G`: the outer polyhedral description of equation (4) and its
  unit-cube truncation.
* `IsSideMap G side`, `MinDegTwo G`: explicit bipartition map and minimum-degree-at-least-two
  condition.
* `IsFacetDefining P φ`, `facetSet P φ`, `facets P`, `facetsThrough P w`, `IsSimpleVertex P w`,
  `SpansEdge P u w`: affine-invariant notions of facets, simple vertices, and polytope edges.
* `bipGraph g`, `GoodMatrix g`: bipartite graphs on `α ⊕ β` encoded by biadjacency matrices, and
  the property that every vertex has degree at least two.

## Main results

* **Integrality (equation (4))** (`STAB_eq_boxEdgePolytope`, `STAB_eq_edgePolytope`): for a
  bipartite graph (with no isolated vertex for `edgePolytope`), `STAB(G)` coincides with its edge
  relaxation, proved by self-contained strong induction on the number of fractional coordinates.
* **2-level polytope** (`isTwoLevelPolytope_STAB`, `extremePoints_STAB`): `STAB(G)` is a
  full-dimensional 2-level polytope whose vertices are the stable vectors.
* **Facets** (`isFacetDefining_coordFn`, `isFacetDefining_edgeFn`, `facetsThrough_STAB_zero`):
  nonnegativity inequalities always define facets, edge inequalities define facets when `G` is
  bipartite, and the facets through `0` are exactly the nonnegativity facets. As witnessed by
  `not_isFacetDefining_edgeFn_triangle`, edge-facetness genuinely requires bipartiteness.
* **Claim 12 (repaired)** (`card_add_support_le_encard_facetsThrough`,
  `ncard_facetsThrough_STAB_ge`, `isSimpleVertex_STAB_iff`, `ncard_facetsThrough_STAB_eq_iff`):
  for a bipartite graph of minimum degree at least two, `0` is the unique simple vertex of
  `STAB(G)`. The published statement omits bipartiteness; `claim12_fails_for_triangle`,
  `ncard_facetsThrough_STAB_triangle`, and `exists_affineAut_triangle_moving_zero` show that `K₃`
  violates the unguarded statement and has an affine automorphism moving `0`.
* **Claim 13 and Lemma 14 (repaired)** (`spansEdge_zero_iff`, `affEquivSet_STAB_iff_iso`): the
  origin is adjacent in `STAB(G)` exactly to the unit vectors `e_v`; for bipartite graphs of
  minimum degree at least two, `STAB(G₁)` and `STAB(G₂)` are affinely equivalent iff `G₁ ≃g G₂`.
* **Inline balanced-bipartition counting** (`two_pow_le_two_mul_card_good`, `badBound_sixteen`):
  replacing the external reference to Erdős–Kleitman–Rothschild, at least half of all `a × b`
  biadjacency matrices for a balanced split of `d ≥ 17` have minimum degree at least two, while
  the union bound exceeds half at `d = 16`.
* **Theorem 15 and Corollary 16** (`theorem15`, `exists_many_inequiv_twoLevelPolytopes`,
  `corollary16`, `corollary16_succ`): for `d ≥ 17`, there are at least `2^{⌊d²/4⌋} / (2 · d!)`
  pairwise affinely inequivalent 2-level `d`-polytopes, and homogenizing yields at least
  `2^{⌊(d-1)²/4⌋} / (2 · (d-1)!)` pairwise linearly inequivalent 2-level `d`-configurations for
  `d ≥ 18`.

All statements are exact algebraic statements over `ℚ`, `ℤ`, and `ℕ`; no complexity-class
separation is claimed.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace PNP.FMP18BipartiteStabLowerBoundCore

open PNP.FMP18TwoLevelConfigAndSimplicialCore

/-! ## Section 1: unit vectors and affine functionals on `ℚ^V` -/

section Affine

variable {V : Type*}

/-- The unit vector `e_v ∈ ℚ^V`. -/
def unitVec [DecidableEq V] (v : V) : V → ℚ := fun w => if w = v then 1 else 0

/-- Coordinates of a unit vector. -/
@[simp] theorem unitVec_apply [DecidableEq V] (v w : V) :
    unitVec v w = if w = v then 1 else 0 := rfl

/-- Distinct indices give distinct unit vectors. -/
theorem unitVec_injective [DecidableEq V] : Function.Injective (unitVec : V → V → ℚ) := by
  intro u v h
  by_contra huv
  have := congrFun h u
  simp [huv] at this

/-- A unit vector is nonzero. -/
theorem unitVec_ne_zero [DecidableEq V] (v : V) : unitVec v ≠ 0 := fun h => by
  have := congrFun h v
  simp at this

/-- The inner product of `e_v` with `x` is the coordinate `x v`. -/
@[simp] theorem unitVec_dotProduct [Fintype V] [DecidableEq V] (v : V) (x : V → ℚ) :
    unitVec v ⬝ᵥ x = x v := by
  simp [dotProduct, unitVec]

/-- An affine map between rational vector spaces satisfies `f (x + y) = f x + f y - f 0`. -/
theorem affineMap_apply_add {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F]
    [Module ℚ F] (f : E →ᵃ[ℚ] F) (x y : E) : f (x + y) = f x + f y - f 0 := by
  have h1 : ∀ z, f z = f.linear z + f 0 := fun z => by
    have := f.map_vadd 0 z
    simpa using this
  rw [h1 (x + y), h1 x, h1 y, map_add]
  abel

/-- **Coordinate expansion of an affine functional.** An affine functional on `ℚ^V` is
determined by its values at the origin and at the unit vectors. -/
theorem affine_apply_eq_sum [Fintype V] [DecidableEq V] (ψ : (V → ℚ) →ᵃ[ℚ] ℚ) (x : V → ℚ) :
    ψ x = ψ 0 + ∑ w, x w * (ψ (unitVec w) - ψ 0) := by
  have h1 : ∀ z, ψ z = ψ.linear z + ψ 0 := fun z => by
    have := ψ.map_vadd 0 z
    simpa using this
  have h2 : ψ.linear x = ∑ w, x w * ψ.linear (unitVec w) := by
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ ψ.linear x]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_eq_mul]
    congr 2
    funext j
    simp [unitVec, eq_comm]
  rw [h1 x, h2, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h1 (unitVec w)]
  ring

/-- Two affine functionals on `ℚ^V` that agree at the origin and at all unit vectors agree
everywhere. -/
theorem affine_eq_of_eq_on_unitVec [Fintype V] [DecidableEq V] {ψ₁ ψ₂ : (V → ℚ) →ᵃ[ℚ] ℚ}
    (h0 : ψ₁ 0 = ψ₂ 0) (h : ∀ w, ψ₁ (unitVec w) = ψ₂ (unitVec w)) (x : V → ℚ) :
    ψ₁ x = ψ₂ x := by
  rw [affine_apply_eq_sum ψ₁, affine_apply_eq_sum ψ₂, h0]
  simp only [h]

/-- The coordinate functional `x ↦ x v`, as an affine map. -/
def coordFn (v : V) : (V → ℚ) →ᵃ[ℚ] ℚ := (LinearMap.proj v : (V → ℚ) →ₗ[ℚ] ℚ).toAffineMap

/-- Evaluation of the coordinate functional. -/
@[simp] theorem coordFn_apply (v : V) (x : V → ℚ) : coordFn v x = x v := rfl

/-- The edge functional `x ↦ 1 - x u - x v`, as an affine map. -/
def edgeFn (u v : V) : (V → ℚ) →ᵃ[ℚ] ℚ :=
  AffineMap.const ℚ (V → ℚ) 1 - coordFn u - coordFn v

/-- Evaluation of the edge functional. -/
@[simp] theorem edgeFn_apply (u v : V) (x : V → ℚ) : edgeFn u v x = 1 - x u - x v := rfl

end Affine

/-! ## Section 2: the stable set polytope -/

section Stab

variable {V : Type*} (G : SimpleGraph V)

/-- The characteristic vectors of the stable sets of `G`: the `0/1` vectors `x` such that no
edge has both endpoints in the support of `x`. -/
def stabVerts : Set (V → ℚ) :=
  {x | x ∈ zeroOneVectors V ∧ ∀ u v, G.Adj u v → ¬(x u = 1 ∧ x v = 1)}

/-- **The stable set polytope** `STAB(G)`: the convex hull of the characteristic vectors of the
stable sets of `G`. -/
def STAB : Set (V → ℚ) := convexHull ℚ (stabVerts G)

/-- The polyhedron on the right-hand side of equation (4) of the paper: nonnegativity and the
edge inequalities `x u + x v ≤ 1`. -/
def edgePolytope : Set (V → ℚ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1}

/-- The polytope cut out by nonnegativity, the bounds `x v ≤ 1`, and the edge inequalities.
It coincides with `edgePolytope G` when `G` has no isolated vertex. -/
def boxEdgePolytope : Set (V → ℚ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∀ v, x v ≤ 1) ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1}

/-- `G` is bipartite with respect to the explicit side map `side`. -/
def IsSideMap (side : V → Bool) : Prop := ∀ u v, G.Adj u v → side u ≠ side v

/-- **Minimum degree at least two**, stated without degrees: every vertex has two distinct
neighbours. -/
def MinDegTwo : Prop := ∀ v, ∃ u w, u ≠ w ∧ G.Adj v u ∧ G.Adj v w

/-- A graph has a side map iff it is 2-colourable, i.e. bipartite in the sense of
Mathlib. -/
theorem exists_isSideMap_iff_colorable : (∃ side, IsSideMap G side) ↔ G.Colorable 2 := by
  constructor
  · rintro ⟨side, hside⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if side v then (0 : Fin 2) else 1) ?_⟩
    intro u v h heq
    refine hside u v h ?_
    cases hu : side u <;> cases hv : side v <;> simp_all
  · rintro ⟨C⟩
    refine ⟨fun v => decide (C v = 0), fun u v h heq => C.valid h ?_⟩
    have h1 : (C u = 0) ↔ (C v = 0) := by simpa using heq
    have h2 : ∀ a b : Fin 2, ((a = 0) ↔ (b = 0)) → a = b := by decide
    exact h2 _ _ h1

/-- With decidable adjacency, `MinDegTwo` says that every degree is at least two. -/
theorem minDegTwo_iff_degree [Fintype V] [DecidableRel G.Adj] :
    MinDegTwo G ↔ ∀ v, 2 ≤ G.degree v := by
  refine forall_congr' fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Nat.succ_le_iff, Finset.one_lt_card]
  constructor
  · rintro ⟨u, w, huw, hu, hw⟩
    exact ⟨u, by simpa using hu, w, by simpa using hw, huw⟩
  · rintro ⟨u, hu, w, hw, huw⟩
    exact ⟨u, w, huw, by simpa using hu, by simpa using hw⟩

/-- A graph of minimum degree at least two has no isolated vertex. -/
theorem MinDegTwo.exists_adj {G : SimpleGraph V} (h : MinDegTwo G) (v : V) : ∃ u, G.Adj v u := by
  obtain ⟨u, _, _, hu, _⟩ := h v
  exact ⟨u, hu⟩

/-- The origin is the characteristic vector of the empty stable set. -/
theorem zero_mem_stabVerts : (0 : V → ℚ) ∈ stabVerts G :=
  ⟨fun _ => isZeroOne_zero, fun _ _ _ h => by simp at h⟩

/-- Every unit vector is the characteristic vector of a (singleton) stable set. -/
theorem unitVec_mem_stabVerts [DecidableEq V] (v : V) : unitVec v ∈ stabVerts G := by
  refine ⟨fun w => ?_, fun a b hab h => ?_⟩
  · by_cases hw : w = v
    · exact Or.inr (by simp [hw])
    · exact Or.inl (by simp [hw])
  · have ha : a = v := by by_contra hne; simp [hne] at h
    have hb : b = v := by by_contra hne; simp [hne] at h
    exact G.ne_of_adj hab (ha.trans hb.symm)

/-- For distinct `u`, `v`, the vector `e_u + e_v` is a stable vector iff `u` and `v` are not
adjacent. -/
theorem unitVec_add_mem_stabVerts_iff [DecidableEq V] {u v : V} (huv : u ≠ v) :
    unitVec u + unitVec v ∈ stabVerts G ↔ ¬G.Adj u v := by
  constructor
  · intro h hadj
    refine h.2 u v hadj ⟨?_, ?_⟩
    · simp [huv]
    · simp [huv.symm]
  · intro hadj
    refine ⟨fun w => ?_, fun a b hab h => ?_⟩
    · by_cases hwu : w = u
      · exact Or.inr (by simp [hwu, huv])
      · by_cases hwv : w = v
        · exact Or.inr (by simp [hwv, huv.symm])
        · exact Or.inl (by simp [hwu, hwv])
    · have key : ∀ c : V, (unitVec u + unitVec v) c = 1 → c = u ∨ c = v := by
        intro c hc
        by_contra hne
        rw [not_or] at hne
        simp [hne.1, hne.2] at hc
      rcases key a h.1 with rfl | rfl <;> rcases key b h.2 with rfl | rfl
      · exact G.ne_of_adj hab rfl
      · exact hadj hab
      · exact hadj hab.symm
      · exact G.ne_of_adj hab rfl

/-- Stable vectors satisfy all inequalities of the box–edge description. -/
theorem stabVerts_subset_boxEdgePolytope : stabVerts G ⊆ boxEdgePolytope G := by
  intro x hx
  refine ⟨fun v => (hx.1 v).nonneg, fun v => (hx.1 v).le_one, fun u v huv => ?_⟩
  have h := hx.2 u v huv
  rcases hx.1 u with hu | hu <;> rcases hx.1 v with hv | hv
  · rw [hu, hv]; norm_num
  · rw [hu, hv]; norm_num
  · rw [hu, hv]; norm_num
  · exact absurd ⟨hu, hv⟩ h

/-- The box–edge polytope is convex. -/
theorem convex_boxEdgePolytope : Convex ℚ (boxEdgePolytope G) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => ?_, fun v => ?_, fun u v huv => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx.2.1 v) ha, mul_le_mul_of_nonneg_left (hy.2.1 v) hb]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx.2.2 u v huv) ha,
      mul_le_mul_of_nonneg_left (hy.2.2 u v huv) hb]

/-- Stable vectors lie in the stable set polytope. -/
theorem stabVerts_subset_STAB : stabVerts G ⊆ STAB G := subset_convexHull ℚ _

/-- The easy inclusion of equation (4), valid for every graph. -/
theorem STAB_subset_boxEdgePolytope : STAB G ⊆ boxEdgePolytope G :=
  convexHull_min (stabVerts_subset_boxEdgePolytope G) (convex_boxEdgePolytope G)

/-- The origin lies in `STAB(G)`. -/
theorem zero_mem_STAB : (0 : V → ℚ) ∈ STAB G := stabVerts_subset_STAB G (zero_mem_stabVerts G)

/-- Every unit vector lies in `STAB(G)`. -/
theorem unitVec_mem_STAB [DecidableEq V] (v : V) : unitVec v ∈ STAB G :=
  stabVerts_subset_STAB G (unitVec_mem_stabVerts G v)

/-- Points of `STAB(G)` have nonnegative coordinates. -/
theorem STAB_nonneg {x : V → ℚ} (hx : x ∈ STAB G) (v : V) : 0 ≤ x v :=
  (STAB_subset_boxEdgePolytope G hx).1 v

/-- Points of `STAB(G)` have coordinates at most one. -/
theorem STAB_le_one {x : V → ℚ} (hx : x ∈ STAB G) (v : V) : x v ≤ 1 :=
  (STAB_subset_boxEdgePolytope G hx).2.1 v

/-- Points of `STAB(G)` satisfy the edge inequalities. -/
theorem STAB_edge {x : V → ℚ} (hx : x ∈ STAB G) {u v : V} (huv : G.Adj u v) : x u + x v ≤ 1 :=
  (STAB_subset_boxEdgePolytope G hx).2.2 u v huv

/-- Without isolated vertices the bounds `x v ≤ 1` are implied by the inequalities of (4). -/
theorem edgePolytope_eq_boxEdgePolytope (hiso : ∀ v, ∃ u, G.Adj v u) :
    edgePolytope G = boxEdgePolytope G := by
  ext x
  constructor
  · rintro ⟨h0, he⟩
    refine ⟨h0, fun v => ?_, he⟩
    obtain ⟨u, hu⟩ := hiso v
    linarith [he v u hu, h0 u]
  · rintro ⟨h0, _, he⟩
    exact ⟨h0, he⟩

end Stab

/-! ## Section 3: integrality of the edge description for bipartite graphs (equation (4)) -/

section Integrality

variable {V : Type*} (G : SimpleGraph V)

/-- The set of fractional coordinates of `x`. -/
private def fracSet [Fintype V] (x : V → ℚ) : Finset V :=
  Finset.univ.filter fun v => 0 < x v ∧ x v < 1

private theorem mem_fracSet [Fintype V] (x : V → ℚ) (v : V) :
    v ∈ fracSet x ↔ 0 < x v ∧ x v < 1 := by
  simp [fracSet]

/-- Move every fractional coordinate by `ε`: up on the `true` side, down on the `false` side. -/
private def shift (side : V → Bool) (ε : ℚ) (x : V → ℚ) : V → ℚ := fun v =>
  if 0 < x v ∧ x v < 1 then (if side v = true then x v + ε else x v - ε) else x v

private theorem shift_true {side : V → Bool} {ε : ℚ} {x : V → ℚ} {v : V}
    (hf : 0 < x v ∧ x v < 1) (hs : side v = true) : shift side ε x v = x v + ε := by
  simp [shift, hf, hs]

private theorem shift_false {side : V → Bool} {ε : ℚ} {x : V → ℚ} {v : V}
    (hf : 0 < x v ∧ x v < 1) (hs : side v = false) : shift side ε x v = x v - ε := by
  simp [shift, hf, hs]

private theorem shift_not_frac {side : V → Bool} {ε : ℚ} {x : V → ℚ} {v : V}
    (hf : ¬(0 < x v ∧ x v < 1)) : shift side ε x v = x v := by
  simp [shift, hf]

/-- A point of the box–edge polytope without fractional coordinates is a stable vector. -/
private theorem mem_stabVerts_of_fracSet_eq_empty [Fintype V] {x : V → ℚ}
    (hx : x ∈ boxEdgePolytope G) (he : fracSet x = ∅) : x ∈ stabVerts G := by
  refine ⟨fun v => ?_, fun u v huv h => ?_⟩
  · have hv : ¬(0 < x v ∧ x v < 1) := by
      rw [← mem_fracSet, he]
      exact Finset.notMem_empty v
    by_cases h0 : x v = 0
    · exact Or.inl h0
    · refine Or.inr (le_antisymm (hx.2.1 v) (not_lt.mp fun hlt => hv ⟨?_, hlt⟩))
      exact lt_of_le_of_ne (hx.1 v) (Ne.symm h0)
  · have := hx.2.2 u v huv
    rw [h.1, h.2] at this
    norm_num at this

/-- The key step: starting from a point with a fractional coordinate, shifting by a suitable
`ε > 0` stays in the box–edge polytope and removes at least one fractional coordinate. -/
private theorem exists_shift [Fintype V] {side : V → Bool} (hside : IsSideMap G side)
    {x : V → ℚ} (hx : x ∈ boxEdgePolytope G) (hne : (fracSet x).Nonempty) :
    ∃ ε : ℚ, 0 < ε ∧ shift side ε x ∈ boxEdgePolytope G ∧
      (fracSet (shift side ε x)).card < (fracSet x).card := by
  obtain ⟨h0, h1, he⟩ := hx
  let m : V → ℚ := fun v => if side v = true then 1 - x v else x v
  obtain ⟨v₁, hv₁, hmin⟩ := Finset.exists_min_image (fracSet x) m hne
  have hmt : ∀ v, 0 < x v ∧ x v < 1 → side v = true → m v₁ ≤ 1 - x v := fun v hf hs => by
    have := hmin v ((mem_fracSet x v).2 hf)
    simpa [m, hs] using this
  have hmf : ∀ v, 0 < x v ∧ x v < 1 → side v = false → m v₁ ≤ x v := fun v hf hs => by
    have := hmin v ((mem_fracSet x v).2 hf)
    simpa [m, hs] using this
  have hf₁ : 0 < x v₁ ∧ x v₁ < 1 := (mem_fracSet x v₁).1 hv₁
  have hpos : 0 < m v₁ := by
    cases hs : side v₁
    · simp only [m, hs]; simpa using hf₁.1
    · simp only [m, hs]; simpa using hf₁.2
  have hint : ∀ v, ¬(0 < x v ∧ x v < 1) → x v = 0 ∨ x v = 1 := fun v hf => by
    by_cases hz : x v = 0
    · exact Or.inl hz
    · exact Or.inr (le_antisymm (h1 v) (not_lt.mp fun hlt =>
        hf ⟨lt_of_le_of_ne (h0 v) (Ne.symm hz), hlt⟩))
  -- the edge inequality for an edge oriented from the `true` side to the `false` side
  have key : ∀ u v, G.Adj u v → side u = true → side v = false →
      shift side (m v₁) x u + shift side (m v₁) x v ≤ 1 := by
    intro u v huv hu hv
    have hle := he u v huv
    by_cases fu : 0 < x u ∧ x u < 1 <;> by_cases fv : 0 < x v ∧ x v < 1
    · rw [shift_true fu hu, shift_false fv hv]; linarith
    · rw [shift_true fu hu, shift_not_frac fv]
      rcases hint v fv with hz | hz
      · linarith [hmt u fu hu]
      · linarith [fu.1]
    · rw [shift_not_frac fu, shift_false fv hv]; linarith
    · rw [shift_not_frac fu, shift_not_frac fv]; exact hle
  refine ⟨m v₁, hpos, ⟨fun v => ?_, fun v => ?_, fun u v huv => ?_⟩, ?_⟩
  · by_cases fv : 0 < x v ∧ x v < 1
    · cases hs : side v
      · rw [shift_false fv hs]; linarith [hmf v fv hs]
      · rw [shift_true fv hs]; linarith [fv.1]
    · rw [shift_not_frac fv]; exact h0 v
  · by_cases fv : 0 < x v ∧ x v < 1
    · cases hs : side v
      · rw [shift_false fv hs]; linarith [fv.2]
      · rw [shift_true fv hs]; linarith [hmt v fv hs]
    · rw [shift_not_frac fv]; exact h1 v
  · have hne' := hside u v huv
    cases hu : side u <;> cases hv : side v
    · exact absurd (hu.trans hv.symm) hne'
    · rw [add_comm]; exact key v u huv.symm hv hu
    · exact key u v huv hu hv
    · exact absurd (hu.trans hv.symm) hne'
  · refine Finset.card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩
    · by_contra hv'
      rw [mem_fracSet] at hv hv'
      rw [shift_not_frac hv'] at hv
      exact hv' hv
    · have := hsub hv₁
      rw [mem_fracSet] at this
      cases hs : side v₁
      · rw [shift_false hf₁ hs] at this
        simp only [m, hs] at this
        simp at this
      · rw [shift_true hf₁ hs] at this
        simp only [m, hs] at this
        simp at this

/-- **Integrality of the box–edge description (the hard inclusion of equation (4)).** For a
bipartite graph, every point satisfying nonnegativity, the bounds `x v ≤ 1`, and the edge
inequalities is a convex combination of stable vectors. The proof is self-contained: induct on
the number of fractional coordinates, writing a fractional point as a convex combination of two
points obtained by shifting the fractional coordinates in opposite directions on the two
sides of the bipartition. -/
theorem boxEdgePolytope_subset_STAB [Fintype V] {side : V → Bool} (hside : IsSideMap G side) :
    boxEdgePolytope G ⊆ STAB G := by
  suffices h : ∀ n : ℕ, ∀ x ∈ boxEdgePolytope G, (fracSet x).card = n → x ∈ STAB G from
    fun x hx => h _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    rcases (fracSet x).eq_empty_or_nonempty with he | hne
    · exact stabVerts_subset_STAB G (mem_stabVerts_of_fracSet_eq_empty G hx he)
    · obtain ⟨ε₂, hε₂, hmem₂, hlt₂⟩ := exists_shift G hside hx hne
      have hside' : IsSideMap G fun v => !side v := fun u v h => by
        simpa using hside u v h
      obtain ⟨ε₁, hε₁, hmem₁, hlt₁⟩ := exists_shift G hside' hx hne
      have h₂ := ih _ (hn ▸ hlt₂) _ hmem₂ rfl
      have h₁ := ih _ (hn ▸ hlt₁) _ hmem₁ rfl
      refine (convex_convexHull ℚ _).segment_subset h₂ h₁ ?_
      have hpos : ε₁ + ε₂ ≠ 0 := by positivity
      refine ⟨ε₁ / (ε₁ + ε₂), ε₂ / (ε₁ + ε₂), by positivity, by positivity, ?_, ?_⟩
      · field_simp
      · funext v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hf : 0 < x v ∧ x v < 1
        · cases hs : side v
          · rw [shift_false hf hs, shift_true hf (by simp [hs])]
            field_simp
            ring
          · rw [shift_true hf hs, shift_false hf (by simp [hs])]
            field_simp
            ring
        · rw [shift_not_frac hf, shift_not_frac hf]
          field_simp

/-- For a bipartite graph, `STAB(G)` is cut out by nonnegativity, the bounds `x v ≤ 1`, and
the edge inequalities. -/
theorem STAB_eq_boxEdgePolytope [Fintype V] {side : V → Bool} (hside : IsSideMap G side) :
    STAB G = boxEdgePolytope G :=
  Set.Subset.antisymm (STAB_subset_boxEdgePolytope G) (boxEdgePolytope_subset_STAB G hside)

/-- **Equation (4).** For a bipartite graph `G` with no isolated vertex,
`STAB(G) = {x | x ≥ 0, x u + x v ≤ 1 for all edges uv}`. -/
theorem STAB_eq_edgePolytope [Fintype V] {side : V → Bool} (hside : IsSideMap G side)
    (hiso : ∀ v, ∃ u, G.Adj v u) : STAB G = edgePolytope G := by
  rw [edgePolytope_eq_boxEdgePolytope G hiso, STAB_eq_boxEdgePolytope G hside]

end Integrality

/-! ## Section 4: `STAB(G)` is a 2-level polytope -/

section TwoLevel

variable {V : Type*} (G : SimpleGraph V)

/-- The inequality system `x v ≥ 0`, `-x v ≥ -1`, `-x u - x v ≥ -1` (for edges `uv`), in the
format `(a, β)` standing for `a ⬝ᵥ x ≥ β`. -/
def stabIneqs [DecidableEq V] : Set ((V → ℚ) × ℚ) :=
  Set.range (fun v : V => (unitVec v, (0 : ℚ))) ∪
    Set.range (fun v : V => (-unitVec v, (-1 : ℚ))) ∪
    {h | ∃ u v, G.Adj u v ∧ h = (-unitVec u - unitVec v, (-1 : ℚ))}

/-- The system `stabIneqs G` cuts out the box–edge polytope. -/
theorem polyhedronOf_stabIneqs [Fintype V] [DecidableEq V] :
    polyhedronOf (stabIneqs G) = boxEdgePolytope G := by
  ext x
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, fun u v huv => ?_⟩
    · have := h (unitVec v, 0) (Or.inl (Or.inl ⟨v, rfl⟩))
      simpa using this
    · have := h (-unitVec v, -1) (Or.inl (Or.inr ⟨v, rfl⟩))
      simp only [neg_dotProduct, unitVec_dotProduct] at this
      linarith
    · have := h (-unitVec u - unitVec v, -1) (Or.inr ⟨u, v, huv, rfl⟩)
      simp only [sub_dotProduct, neg_dotProduct, unitVec_dotProduct] at this
      linarith
  · rintro ⟨h0, h1, he⟩ h ((⟨v, rfl⟩ | ⟨v, rfl⟩) | ⟨u, v, huv, rfl⟩)
    · simpa using h0 v
    · simp only [neg_dotProduct, unitVec_dotProduct]
      linarith [h1 v]
    · simp only [sub_dotProduct, neg_dotProduct, unitVec_dotProduct]
      linarith [he u v huv]

/-- The inequality system is finite. -/
theorem stabIneqs_finite [Finite V] [DecidableEq V] : (stabIneqs G).Finite := by
  refine ((Set.finite_range _).union (Set.finite_range _)).union ?_
  refine (Set.finite_range fun p : V × V => (-unitVec p.1 - unitVec p.2, (-1 : ℚ))).subset ?_
  rintro h ⟨u, v, -, rfl⟩
  exact ⟨(u, v), rfl⟩

/-- There are finitely many `0/1` vectors. -/
theorem zeroOneVectors_finite [Finite V] : (zeroOneVectors V).Finite := by
  classical
  refine (Set.finite_range fun (f : V → Bool) (v : V) => if f v then (1 : ℚ) else 0).subset ?_
  intro x hx
  refine ⟨fun v => decide (x v = 1), ?_⟩
  funext v
  rcases hx v with h | h <;> simp [h]

/-- There are finitely many stable vectors. -/
theorem stabVerts_finite [Finite V] : (stabVerts G).Finite :=
  zeroOneVectors_finite.subset fun _ hx => hx.1

/-- All slacks of stable vectors in the inequality system are `0` or `1`. -/
theorem stabIneqs_slack01 [Fintype V] [DecidableEq V] :
    ∀ h ∈ stabIneqs G, ∀ x ∈ stabVerts G, IsZeroOne (slackAt h x) := by
  rintro h ((⟨v, rfl⟩ | ⟨v, rfl⟩) | ⟨u, v, huv, rfl⟩) x hx
  · simpa [slackAt] using hx.1 v
  · simp only [slackAt, neg_dotProduct, unitVec_dotProduct]
    rcases hx.1 v with h | h
    · exact Or.inr (by rw [h]; norm_num)
    · exact Or.inl (by rw [h]; norm_num)
  · simp only [slackAt, sub_dotProduct, neg_dotProduct, unitVec_dotProduct]
    have hs := hx.2 u v huv
    rcases hx.1 u with hu | hu <;> rcases hx.1 v with hv | hv
    · exact Or.inr (by rw [hu, hv]; norm_num)
    · exact Or.inl (by rw [hu, hv]; norm_num)
    · exact Or.inl (by rw [hu, hv]; norm_num)
    · exact absurd ⟨hu, hv⟩ hs

/-- A set containing the origin and all unit vectors is full-dimensional. -/
theorem fullDim_of_zero_of_unitVec [Fintype V] [DecidableEq V] {P : Set (V → ℚ)}
    (h0 : (0 : V → ℚ) ∈ P) (h : ∀ v, unitVec v ∈ P) : FullDim P := by
  unfold FullDim
  have hne : ((affineSpan ℚ P : AffineSubspace ℚ (V → ℚ)) : Set (V → ℚ)).Nonempty :=
    ⟨0, subset_affineSpan ℚ _ h0⟩
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne, direction_affineSpan, eq_top_iff,
    ← (Pi.basisFun ℚ V).span_eq, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  have hv : unitVec v -ᵥ (0 : V → ℚ) ∈ vectorSpan ℚ P := vsub_mem_vectorSpan ℚ (h v) h0
  have he : (Pi.basisFun ℚ V) v = unitVec v -ᵥ (0 : V → ℚ) := by
    ext w
    simp [unitVec, Pi.single_apply]
  rw [SetLike.mem_coe, he]
  exact hv

/-- `STAB(G)` is full-dimensional. -/
theorem fullDim_STAB [Fintype V] [DecidableEq V] : FullDim (STAB G) :=
  fullDim_of_zero_of_unitVec (zero_mem_STAB G) (unitVec_mem_STAB G)

/-- For a bipartite graph, `(stabIneqs G, stabVerts G)` is a pair of 2-level descriptions of
`STAB(G)`. -/
theorem isTwoLevelPair_STAB [Fintype V] [DecidableEq V] {side : V → Bool}
    (hside : IsSideMap G side) : IsTwoLevelPair (stabIneqs G) (stabVerts G) (STAB G) where
  H_finite := stabIneqs_finite G
  V_finite := stabVerts_finite G
  eq_poly := by rw [polyhedronOf_stabIneqs, STAB_eq_boxEdgePolytope G hside]
  eq_hull := rfl
  slack01 := stabIneqs_slack01 G

/-- **Stable set polytopes of bipartite graphs are 2-level polytopes.** -/
theorem isTwoLevelPolytope_STAB [Fintype V] [DecidableEq V] {side : V → Bool}
    (hside : IsSideMap G side) : IsTwoLevelPolytope (STAB G) :=
  ⟨fullDim_STAB G, stabIneqs G, stabVerts G, isTwoLevelPair_STAB G hside⟩

end TwoLevel

/-! ## Section 5: vertices of `STAB(G)` -/

section Vertices

variable {V : Type*} (G : SimpleGraph V)

/-- **Vertices of `STAB(G)`.** The extreme points of the stable set polytope are exactly the
characteristic vectors of stable sets (for every graph). -/
theorem extremePoints_STAB : Set.extremePoints ℚ (STAB G) = stabVerts G := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun x hx => ?_
  rw [mem_extremePoints]
  refine ⟨stabVerts_subset_STAB G hx, ?_⟩
  rintro a ha b hb ⟨s, t, hs, ht, hst, rfl⟩
  have key : ∀ v, a v = (s • a + t • b) v ∧ b v = (s • a + t • b) v := by
    intro v
    have ha0 := STAB_nonneg G ha v
    have ha1 := STAB_le_one G ha v
    have hb0 := STAB_nonneg G hb v
    have hb1 := STAB_le_one G hb v
    have hv := hx.1 v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
    rcases hv with h | h
    · have h1 : s * a v = 0 := by nlinarith [mul_nonneg hs.le ha0, mul_nonneg ht.le hb0]
      have h2 : t * b v = 0 := by nlinarith [mul_nonneg hs.le ha0, mul_nonneg ht.le hb0]
      have ha' : a v = 0 := (mul_eq_zero.mp h1).resolve_left hs.ne'
      have hb' : b v = 0 := (mul_eq_zero.mp h2).resolve_left ht.ne'
      rw [ha', hb']
      simp
    · have h1 : s * (1 - a v) = 0 := by
        nlinarith [mul_nonneg hs.le (sub_nonneg.2 ha1), mul_nonneg ht.le (sub_nonneg.2 hb1)]
      have h2 : t * (1 - b v) = 0 := by
        nlinarith [mul_nonneg hs.le (sub_nonneg.2 ha1), mul_nonneg ht.le (sub_nonneg.2 hb1)]
      have ha' : a v = 1 := by linarith [(mul_eq_zero.mp h1).resolve_left hs.ne']
      have hb' : b v = 1 := by linarith [(mul_eq_zero.mp h2).resolve_left ht.ne']
      rw [ha', hb']
      constructor <;> linarith
  exact ⟨funext fun v => (key v).1, funext fun v => (key v).2⟩

/-- A bijective affine map sends extreme points to extreme points. -/
theorem affineEquiv_image_extremePoints {E F : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] (μ : E ≃ᵃ[ℚ] F) (s : Set E) :
    μ '' s.extremePoints ℚ = (μ '' s).extremePoints ℚ := by
  ext b
  obtain ⟨a, rfl⟩ := μ.surjective b
  have h : ∀ x y, μ '' openSegment ℚ x y = openSegment ℚ (μ x) (μ y) :=
    image_openSegment _ μ.toAffineMap
  simp only [mem_extremePoints, μ.surjective.forall, μ.injective.mem_set_image,
    μ.injective.eq_iff, ← h]

/-- An affine equivalence between two stable set polytopes maps stable vectors onto stable
vectors. -/
theorem image_stabVerts_of_image_STAB {W : Type*} {H : SimpleGraph W}
    (μ : (V → ℚ) ≃ᵃ[ℚ] (W → ℚ)) (h : μ '' STAB G = STAB H) :
    μ '' stabVerts G = stabVerts H := by
  rw [← extremePoints_STAB G, ← extremePoints_STAB H, affineEquiv_image_extremePoints, h]

end Vertices

/-! ## Section 6: facets, intrinsically -/

section Facets

variable {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]

/-- An affine functional `φ` is **facet-defining** for a (full-dimensional) set `P` when
`φ ≥ 0` on `P`, `φ` is not identically zero, and every affine functional vanishing on the
face `{x ∈ P | φ x = 0}` is a scalar multiple of `φ` (so the face affinely spans the hyperplane
`{φ = 0}`). The notion only refers to the affine structure, hence is invariant under affine
equivalences. -/
def IsFacetDefining (P : Set E) (φ : E →ᵃ[ℚ] ℚ) : Prop :=
  (∀ x ∈ P, 0 ≤ φ x) ∧ (∃ x, φ x ≠ 0) ∧
    ∀ ψ : E →ᵃ[ℚ] ℚ, (∀ x ∈ P, φ x = 0 → ψ x = 0) → ∃ c : ℚ, ∀ x, ψ x = c * φ x

/-- The face `{x ∈ P | φ x = 0}` of `P` cut out by the affine functional `φ`. -/
def facetSet (P : Set E) (φ : E →ᵃ[ℚ] ℚ) : Set E := {x | x ∈ P ∧ φ x = 0}

/-- The set of facets of `P`. -/
def facets (P : Set E) : Set (Set E) := {S | ∃ φ, IsFacetDefining P φ ∧ S = facetSet P φ}

/-- The set of facets of `P` containing the point `w`. -/
def facetsThrough (P : Set E) (w : E) : Set (Set E) := {S | S ∈ facets P ∧ w ∈ S}

/-- Facet-defining functionals are transported by affine equivalences. -/
theorem IsFacetDefining.map (μ : E ≃ᵃ[ℚ] F) {P : Set E} {φ : E →ᵃ[ℚ] ℚ}
    (h : IsFacetDefining P φ) : IsFacetDefining (μ '' P) (φ.comp μ.symm.toAffineMap) := by
  obtain ⟨h1, ⟨x₀, hx₀⟩, h3⟩ := h
  refine ⟨?_, ⟨μ x₀, by simpa using hx₀⟩, fun ψ hψ => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using h1 x hx
  · obtain ⟨c, hc⟩ := h3 (ψ.comp μ.toAffineMap) fun x hx hφ => by
      have := hψ (μ x) ⟨x, hx, rfl⟩ (by simpa using hφ)
      simpa using this
    refine ⟨c, fun y => ?_⟩
    have := hc (μ.symm y)
    simpa using this

/-- The face cut out by the transported functional is the image of the face. -/
theorem facetSet_map (μ : E ≃ᵃ[ℚ] F) (P : Set E) (φ : E →ᵃ[ℚ] ℚ) :
    facetSet (μ '' P) (φ.comp μ.symm.toAffineMap) = μ '' facetSet P φ := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, by simpa using hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hφ⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by simpa using hφ⟩

/-- The image of a facet under an affine equivalence is a facet of the image. -/
theorem image_mem_facets (μ : E ≃ᵃ[ℚ] F) {P : Set E} {S : Set E} (h : S ∈ facets P) :
    μ '' S ∈ facets (μ '' P) := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact ⟨_, hφ.map μ, (facetSet_map μ P φ).symm⟩

/-- An affine equivalence induces a bijection between the facets through `w` and the facets
of the image through the image of `w`. -/
theorem facetsThrough_image (μ : E ≃ᵃ[ℚ] F) (P : Set E) (w : E) :
    facetsThrough (μ '' P) (μ w) = (fun S => μ '' S) '' facetsThrough P w := by
  ext T
  constructor
  · rintro ⟨hT, hw⟩
    refine ⟨μ.symm '' T, ⟨?_, ?_⟩, ?_⟩
    · have := image_mem_facets μ.symm hT
      have hP : (μ.symm : F → E) '' (μ '' P) = P := μ.toEquiv.symm_image_image P
      rwa [hP] at this
    · exact ⟨μ w, hw, by simp⟩
    · exact μ.toEquiv.image_symm_image T
  · rintro ⟨S, ⟨hS, hw⟩, rfl⟩
    exact ⟨image_mem_facets μ hS, w, hw, rfl⟩

/-- **Affine invariance of the number of facets through a point.** -/
theorem encard_facetsThrough_image (μ : E ≃ᵃ[ℚ] F) (P : Set E) (w : E) :
    (facetsThrough (μ '' P) (μ w)).encard = (facetsThrough P w).encard := by
  rw [facetsThrough_image]
  exact (Set.image_injective.mpr μ.injective).injOn.encard_image

/-- A **simple vertex** of a polytope `P ⊆ ℚ^ι`: an extreme point contained in exactly
`|ι|` facets. -/
def IsSimpleVertex {ι : Type*} [Fintype ι] (P : Set (ι → ℚ)) (w : ι → ℚ) : Prop :=
  w ∈ Set.extremePoints ℚ P ∧ (facetsThrough P w).encard = Fintype.card ι

/-- Simple vertices are preserved by affine equivalences. -/
theorem IsSimpleVertex.map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : (ι → ℚ) ≃ᵃ[ℚ] (κ → ℚ)) {P : Set (ι → ℚ)} {w : ι → ℚ} (h : IsSimpleVertex P w) :
    IsSimpleVertex (μ '' P) (μ w) := by
  refine ⟨?_, ?_⟩
  · rw [← affineEquiv_image_extremePoints]
    exact ⟨w, h.1, rfl⟩
  · rw [encard_facetsThrough_image, h.2]
    have := μ.linear.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at this
    rw [this]

end Facets

/-! ## Section 7: the facets of `STAB(G)` -/

section StabFacets

variable {V : Type*} (G : SimpleGraph V)

/-- Membership of a point of `STAB(G)` in the face `{x v = 0}`. -/
theorem mem_facetSet_coordFn {x : V → ℚ} {v : V} :
    x ∈ facetSet (STAB G) (coordFn v) ↔ x ∈ STAB G ∧ x v = 0 := Iff.rfl

/-- Membership of a point of `STAB(G)` in the face `{x u + x v = 1}`. -/
theorem mem_facetSet_edgeFn {x : V → ℚ} {u v : V} :
    x ∈ facetSet (STAB G) (edgeFn u v) ↔ x ∈ STAB G ∧ x u + x v = 1 := by
  simp only [facetSet, Set.mem_ofPred_eq, edgeFn_apply]
  refine and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Nonnegativity facets.** For every graph and every vertex `v`, the inequality `x v ≥ 0`
is facet-defining for `STAB(G)`. -/
theorem isFacetDefining_coordFn [Fintype V] [DecidableEq V] (v : V) :
    IsFacetDefining (STAB G) (coordFn v) := by
  refine ⟨fun x hx => STAB_nonneg G hx v, ⟨unitVec v, by simp⟩, fun ψ hψ => ?_⟩
  refine ⟨ψ (unitVec v), fun x => ?_⟩
  have h0 : ψ 0 = 0 := hψ 0 (zero_mem_STAB G) (by simp)
  have hw : ∀ w, w ≠ v → ψ (unitVec w) = 0 := fun w hwv =>
    hψ _ (unitVec_mem_STAB G w) (by simp [hwv.symm])
  have key := affine_eq_of_eq_on_unitVec (ψ₁ := ψ) (ψ₂ := ψ (unitVec v) • coordFn v)
    (by simp [h0]) (fun w => ?_) x
  · simpa using key
  · by_cases hwv : w = v
    · subst hwv
      simp
    · simp [hw w hwv, Ne.symm hwv]

/-- **Edge facets need bipartiteness.** For a bipartite graph and an edge `uv`, the inequality
`x u + x v ≤ 1` is facet-defining for `STAB(G)`: besides `e_u` and `e_v`, every other vertex `w`
is non-adjacent to one of `u`, `v`, giving the tight stable vector `e_u + e_w` or
`e_v + e_w`. -/
theorem isFacetDefining_edgeFn [Fintype V] [DecidableEq V] {side : V → Bool}
    (hside : IsSideMap G side) {u v : V} (huv : G.Adj u v) :
    IsFacetDefining (STAB G) (edgeFn u v) := by
  have hne : u ≠ v := G.ne_of_adj huv
  refine ⟨fun x hx => ?_, ⟨0, by simp⟩, fun ψ hψ => ?_⟩
  · have := STAB_edge G hx huv
    simp only [edgeFn_apply]
    linarith
  refine ⟨ψ 0, fun x => ?_⟩
  have hu : ψ (unitVec u) = 0 := hψ _ (unitVec_mem_STAB G u) (by simp [hne.symm])
  have hv : ψ (unitVec v) = 0 := hψ _ (unitVec_mem_STAB G v) (by simp [hne])
  have hw : ∀ w, w ≠ u → w ≠ v → ψ (unitVec w) = ψ 0 := by
    intro w hwu hwv
    have hcases : ¬G.Adj u w ∨ ¬G.Adj v w := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have h1 := hside u w hcon.1
      have h2 := hside v w hcon.2
      have h3 := hside u v huv
      cases hsu : side u <;> cases hsv : side v <;> cases hsw : side w <;> simp_all
    rcases hcases with h | h
    · have hmem := (unitVec_add_mem_stabVerts_iff G (Ne.symm hwu)).2 h
      have := hψ _ (stabVerts_subset_STAB G hmem)
        (by simp [hne.symm, Ne.symm hwu, Ne.symm hwv])
      rw [affineMap_apply_add, hu] at this
      linarith
    · have hmem := (unitVec_add_mem_stabVerts_iff G (Ne.symm hwv)).2 h
      have := hψ _ (stabVerts_subset_STAB G hmem)
        (by simp [hne, Ne.symm hwu, Ne.symm hwv])
      rw [affineMap_apply_add, hv] at this
      linarith
  have key := affine_eq_of_eq_on_unitVec (ψ₁ := ψ) (ψ₂ := ψ 0 • edgeFn u v)
    (by simp) (fun w => ?_) x
  · simpa using key
  · by_cases hwu : w = u
    · subst hwu
      simp [hu, hne.symm]
    · by_cases hwv : w = v
      · subst hwv
        simp [hv, hne]
      · simp [hw w hwu hwv, Ne.symm hwu, Ne.symm hwv]

/-- Points of the stable set polytope of the triangle satisfy the clique inequality. -/
theorem triangle_sum_le {x : Fin 3 → ℚ} (hx : x ∈ STAB (⊤ : SimpleGraph (Fin 3))) :
    x 0 + x 1 + x 2 ≤ 1 := by
  have hconv : Convex ℚ {y : Fin 3 → ℚ | y 0 + y 1 + y 2 ≤ 1} := by
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hz ⊢
    nlinarith [mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_left hz hb]
  refine convexHull_min (fun y hy => ?_) hconv hx
  have hb := stabVerts_subset_boxEdgePolytope _ hy
  have h01 := hb.2.2 0 1 (by simp)
  have h02 := hb.2.2 0 2 (by simp)
  have h12 := hb.2.2 1 2 (by simp)
  show y 0 + y 1 + y 2 ≤ 1
  rcases hy.1 0 with h0 | h0 <;> linarith

/-- **Edge inequalities are not facet-defining without bipartiteness.** For the triangle
`K₃`, the edge inequality `x 0 + x 1 ≤ 1` is tight only on the segment `[e₀, e₁]` and is not
facet-defining for `STAB(K₃)`. The published remark that every inequality of (4) defines a
facet thus genuinely uses the bipartiteness hypothesis. -/
theorem not_isFacetDefining_edgeFn_triangle :
    ¬IsFacetDefining (STAB (⊤ : SimpleGraph (Fin 3))) (edgeFn 0 1) := by
  rintro ⟨-, -, h⟩
  obtain ⟨c, hc⟩ := h (coordFn 2) fun x hx h01 => by
    have hsum := triangle_sum_le hx
    have h2 := STAB_nonneg _ hx 2
    simp only [edgeFn_apply, coordFn_apply] at h01 ⊢
    linarith
  have h0 := hc 0
  have h2 := hc (unitVec 2)
  simp at h0 h2
  rw [← h0] at h2
  simp at h2

/-- Distinct nonnegativity inequalities define distinct facets. -/
theorem facetSet_coordFn_injective [DecidableEq V] :
    Function.Injective fun v : V => facetSet (STAB G) (coordFn v) := by
  intro u v h
  by_contra huv
  have hmem : unitVec v ∈ facetSet (STAB G) (coordFn u) :=
    ⟨unitVec_mem_STAB G v, by simp [huv]⟩
  have hmem' : unitVec v ∈ facetSet (STAB G) (coordFn v) := by
    have h' : facetSet (STAB G) (coordFn u) = facetSet (STAB G) (coordFn v) := h
    rwa [h'] at hmem
  have := hmem'.2
  simp at this

/-- A nonnegativity facet is never an edge facet: the former contains the origin, the latter
does not. -/
theorem facetSet_coordFn_ne_edgeFn (w u v : V) :
    facetSet (STAB G) (coordFn w) ≠ facetSet (STAB G) (edgeFn u v) := by
  intro h
  have hmem : (0 : V → ℚ) ∈ facetSet (STAB G) (coordFn w) := ⟨zero_mem_STAB G, by simp⟩
  rw [h] at hmem
  have := hmem.2
  simp at this

/-- Edge inequalities with the same face come from the same unordered pair. -/
theorem eq_of_facetSet_edgeFn_eq [DecidableEq V] {u v u' v' : V} (huv : u ≠ v)
    (h : facetSet (STAB G) (edgeFn u v) = facetSet (STAB G) (edgeFn u' v')) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  have hu : unitVec u ∈ facetSet (STAB G) (edgeFn u v) :=
    ⟨unitVec_mem_STAB G u, by simp [huv.symm]⟩
  have hv : unitVec v ∈ facetSet (STAB G) (edgeFn u v) :=
    ⟨unitVec_mem_STAB G v, by simp [huv]⟩
  rw [h] at hu hv
  have hu2 : unitVec u u' + unitVec u v' = 1 := by
    have := hu.2
    simp only [edgeFn_apply] at this
    linarith
  have hv2 : unitVec v u' + unitVec v v' = 1 := by
    have := hv.2
    simp only [edgeFn_apply] at this
    linarith
  have hu3 : u' = u ∨ v' = u := by
    by_contra hcon
    rw [not_or] at hcon
    simp [hcon.1, hcon.2] at hu2
  have hv3 : u' = v ∨ v' = v := by
    by_contra hcon
    rw [not_or] at hcon
    simp [hcon.1, hcon.2] at hv2
  rcases hu3 with h1 | h1 <;> rcases hv3 with h2 | h2
  · exact absurd (h1.symm.trans h2) huv
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩
  · exact absurd (h1.symm.trans h2) huv

/-- **Completeness at the origin.** For every graph, the facets of `STAB(G)` through the origin
are exactly the nonnegativity facets `{x u = 0}`. -/
theorem facetsThrough_STAB_zero [Fintype V] [DecidableEq V] :
    facetsThrough (STAB G) 0 = Set.range fun u : V => facetSet (STAB G) (coordFn u) := by
  ext S
  constructor
  · rintro ⟨⟨φ, ⟨hnn, ⟨x₀, hx₀⟩, hmax⟩, rfl⟩, h0⟩
    have hφ0 : φ 0 = 0 := h0.2
    have hexp : ∀ x, φ x = ∑ w, x w * φ (unitVec w) := fun x => by
      rw [affine_apply_eq_sum φ x, hφ0]
      simp
    have hc : ∀ w, 0 ≤ φ (unitVec w) := fun w => hnn _ (unitVec_mem_STAB G w)
    obtain ⟨u, hu⟩ : ∃ u, φ (unitVec u) ≠ 0 := by
      by_contra hcon
      rw [not_exists] at hcon
      apply hx₀
      rw [hexp]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [not_not.mp (hcon w), mul_zero]
    have hzero : ∀ x ∈ STAB G, φ x = 0 → coordFn u x = 0 := by
      intro x hx hφx
      rw [hexp] at hφx
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun w _ => mul_nonneg (STAB_nonneg G hx w) (hc w))).1 hφx u (Finset.mem_univ u)
      exact (mul_eq_zero.mp hterm).resolve_right hu
    obtain ⟨c, hcφ⟩ := hmax (coordFn u) hzero
    have hc1 : c * φ (unitVec u) = 1 := by
      have := hcφ (unitVec u)
      simpa using this.symm
    have hcne : c ≠ 0 := by
      rintro rfl
      simp at hc1
    refine ⟨u, ?_⟩
    ext x
    simp only [facetSet, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    rw [hcφ x]
    simp [hcne]
  · rintro ⟨u, rfl⟩
    exact ⟨⟨coordFn u, isFacetDefining_coordFn G u, rfl⟩, zero_mem_STAB G, by simp⟩

/-- For every graph on `d` vertices, the origin lies in exactly `d` facets of `STAB(G)`. -/
theorem encard_facetsThrough_STAB_zero [Fintype V] [DecidableEq V] :
    (facetsThrough (STAB G) 0).encard = Fintype.card V := by
  rw [facetsThrough_STAB_zero, ← Set.image_univ,
    (facetSet_coordFn_injective G).injOn.encard_image, Set.encard_univ,
    ENat.card_eq_coe_fintype_card]

/-- The same count with natural-number cardinality. -/
theorem ncard_facetsThrough_STAB_zero [Fintype V] [DecidableEq V] :
    (facetsThrough (STAB G) 0).ncard = Fintype.card V := by
  rw [Set.ncard_def, encard_facetsThrough_STAB_zero, ENat.toNat_natCast]

/-- For every graph, the origin is a simple vertex of `STAB(G)`. -/
theorem isSimpleVertex_STAB_zero [Fintype V] [DecidableEq V] :
    IsSimpleVertex (STAB G) 0 :=
  ⟨by rw [extremePoints_STAB]; exact zero_mem_stabVerts G, encard_facetsThrough_STAB_zero G⟩

end StabFacets

/-! ## Section 8: Claim 12 — the origin is the unique simple vertex -/

section Claim12

variable {V : Type*} (G : SimpleGraph V)

/-- In a stable vector, a neighbour of a vertex of the support is outside the support. -/
theorem stabVerts_eq_zero_of_adj {x : V → ℚ} (hx : x ∈ stabVerts G) {u v : V}
    (huv : G.Adj u v) (hu : x u = 1) : x v = 0 := by
  rcases hx.1 v with h | h
  · exact h
  · exact absurd ⟨hu, h⟩ (hx.2 u v huv)

/-- **Claim 12, counting part.** Let `G` be bipartite with minimum degree at least two on `d`
vertices, and let `x = χ_S` be a vertex of `STAB(G)`. Then `x` lies in at least `d + |S|`
facets: the `d - |S|` nonnegativity facets `{x w = 0}`, `w ∉ S`, and two distinct edge facets
`{x w + x u = 1}` for every `w ∈ S` (one for each of two chosen neighbours `u` of `w`). -/
theorem card_add_support_le_encard_facetsThrough [Fintype V] [DecidableEq V] {side : V → Bool}
    (hside : IsSideMap G side) (hmin : MinDegTwo G) {x : V → ℚ} (hx : x ∈ stabVerts G) :
    ((Fintype.card V + (Finset.univ.filter fun w => x w = 1).card : ℕ) : ℕ∞) ≤
      (facetsThrough (STAB G) x).encard := by
  choose nb hnb using fun v => hmin.exists_adj v
  have hsecond : ∀ v, ∃ u, G.Adj v u ∧ u ≠ nb v := by
    intro v
    obtain ⟨a, b, hab, ha, hb⟩ := hmin v
    by_cases h : a = nb v
    · exact ⟨b, hb, fun hb' => hab (h.trans hb'.symm)⟩
    · exact ⟨a, ha, h⟩
  choose nb' hnb' hne' using hsecond
  have hxS := stabVerts_subset_STAB G hx
  let f : V ⊕ {w : V // x w = 1} → Set (V → ℚ) := Sum.elim
    (fun w => if x w = 0 then facetSet (STAB G) (coordFn w)
      else facetSet (STAB G) (edgeFn w (nb w)))
    (fun w => facetSet (STAB G) (edgeFn w.1 (nb' w.1)))
  have hf0 : ∀ w, x w = 0 → f (Sum.inl w) = facetSet (STAB G) (coordFn w) := fun w hw => by
    simp [f, hw]
  have hf1 : ∀ w, x w ≠ 0 → f (Sum.inl w) = facetSet (STAB G) (edgeFn w (nb w)) :=
    fun w hw => by simp [f, hw]
  have hf2 : ∀ w : {w : V // x w = 1},
      f (Sum.inr w) = facetSet (STAB G) (edgeFn w.1 (nb' w.1)) := fun _ => rfl
  -- an edge facet at a vertex of the support contains `x`
  have hedge_mem : ∀ w u, x w = 1 → G.Adj w u →
      facetSet (STAB G) (edgeFn w u) ∈ facetsThrough (STAB G) x := by
    intro w u hw hwu
    refine ⟨⟨_, isFacetDefining_edgeFn G hside hwu, rfl⟩, (mem_facetSet_edgeFn G).2 ⟨hxS, ?_⟩⟩
    rw [hw, stabVerts_eq_zero_of_adj G hx hwu hw]
    norm_num
  -- two edge facets at vertices of the support coincide only for the same oriented edge
  have hedge_inj : ∀ w u w' u', x w = 1 → G.Adj w u → x w' = 1 → G.Adj w' u' →
      facetSet (STAB G) (edgeFn w u) = facetSet (STAB G) (edgeFn w' u') → w = w' ∧ u = u' := by
    intro w u w' u' hw hwu hw' hwu' h
    rcases eq_of_facetSet_edgeFn_eq G (G.ne_of_adj hwu) h with h1 | ⟨h1, -⟩
    · exact h1
    · have := stabVerts_eq_zero_of_adj G hx hwu' hw'
      rw [← h1, hw] at this
      norm_num at this
  have hf_mem : ∀ o, f o ∈ facetsThrough (STAB G) x := by
    rintro (w | w)
    · by_cases hw : x w = 0
      · rw [hf0 w hw]
        exact ⟨⟨_, isFacetDefining_coordFn G w, rfl⟩, hxS, hw⟩
      · rw [hf1 w hw]
        exact hedge_mem w _ ((hx.1 w).resolve_left hw) (hnb w)
    · rw [hf2]
      exact hedge_mem w.1 _ w.2 (hnb' w.1)
  have hf_mix : ∀ (w : V) (w' : {w : V // x w = 1}), f (Sum.inl w) ≠ f (Sum.inr w') := by
    intro w w' h
    by_cases hw : x w = 0
    · rw [hf0 w hw, hf2] at h
      exact facetSet_coordFn_ne_edgeFn G _ _ _ h
    · rw [hf1 w hw, hf2] at h
      obtain ⟨h1, h2⟩ := hedge_inj _ _ _ _ ((hx.1 w).resolve_left hw) (hnb w) w'.2
        (hnb' w'.1) h
      exact hne' w'.1 (by rw [← h2, h1])
  have hf_inj : Function.Injective f := by
    rintro (w | w) (w' | w') h
    · by_cases hw : x w = 0 <;> by_cases hw' : x w' = 0
      · rw [hf0 w hw, hf0 w' hw'] at h
        exact congrArg Sum.inl (facetSet_coordFn_injective G h)
      · rw [hf0 w hw, hf1 w' hw'] at h
        exact absurd h (facetSet_coordFn_ne_edgeFn G _ _ _)
      · rw [hf1 w hw, hf0 w' hw'] at h
        exact absurd h.symm (facetSet_coordFn_ne_edgeFn G _ _ _)
      · rw [hf1 w hw, hf1 w' hw'] at h
        exact congrArg Sum.inl (hedge_inj _ _ _ _ ((hx.1 w).resolve_left hw) (hnb w)
          ((hx.1 w').resolve_left hw') (hnb w') h).1
    · exact absurd h (hf_mix w w')
    · exact absurd h.symm (hf_mix w' w)
    · rw [hf2, hf2] at h
      exact congrArg Sum.inr
        (Subtype.ext (hedge_inj _ _ _ _ w.2 (hnb' w.1) w'.2 (hnb' w'.1) h).1)
  calc ((Fintype.card V + (Finset.univ.filter fun w => x w = 1).card : ℕ) : ℕ∞)
      = (Set.range f).encard := by
        rw [← Set.image_univ, hf_inj.injOn.encard_image, Set.encard_univ,
          ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_subtype]
    _ ≤ (facetsThrough (STAB G) x).encard :=
        Set.encard_le_encard (Set.range_subset_iff.2 hf_mem)

/-- Under the hypotheses of Claim 12, every nonzero vertex of `STAB(G)` lies in at least
`d + 1` facets. -/
theorem card_add_one_le_encard_facetsThrough [Fintype V] [DecidableEq V] {side : V → Bool}
    (hside : IsSideMap G side) (hmin : MinDegTwo G) {x : V → ℚ} (hx : x ∈ stabVerts G)
    (hne : x ≠ 0) :
    ((Fintype.card V + 1 : ℕ) : ℕ∞) ≤ (facetsThrough (STAB G) x).encard := by
  obtain ⟨u₀, hu₀⟩ : ∃ u, x u ≠ 0 := by
    by_contra h
    rw [not_exists] at h
    exact hne (funext fun v => not_not.mp (h v))
  have hpos : 1 ≤ (Finset.univ.filter fun w => x w = 1).card :=
    Finset.card_pos.2 ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hx.1 u₀).resolve_left hu₀⟩⟩
  refine le_trans ?_ (card_add_support_le_encard_facetsThrough G hside hmin hx)
  exact Nat.cast_le.2 (Nat.add_le_add_left hpos _)

/-- **Claim 12 (with the bipartiteness hypothesis made explicit).** Let `G` be a bipartite graph
with minimum degree at least two. Then the origin is the unique simple vertex of `STAB(G)`:
a point `x` is an extreme point of `STAB(G)` lying in exactly `d` facets iff `x = 0`.

The published statement omits bipartiteness; it is needed, see
`claim12_fails_for_triangle`. -/
theorem isSimpleVertex_STAB_iff [Fintype V] [DecidableEq V] {side : V → Bool}
    (hside : IsSideMap G side) (hmin : MinDegTwo G) (x : V → ℚ) :
    IsSimpleVertex (STAB G) x ↔ x = 0 := by
  constructor
  · rintro ⟨hx, hcard⟩
    by_contra hne
    rw [extremePoints_STAB] at hx
    have h := card_add_one_le_encard_facetsThrough G hside hmin hx hne
    rw [hcard] at h
    have h' := Nat.cast_le.1 h
    omega
  · rintro rfl
    exact isSimpleVertex_STAB_zero G

/-- The linear part `x ↦ (-x 0 - x 1 - x 2, x 1, x 2)` of `triangleFlip`. -/
private def triangleLin : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![-x 0 - x 1 - x 2, x 1, x 2]
  map_add' x y := by
    ext i
    fin_cases i
    · show -(x 0 + y 0) - (x 1 + y 1) - (x 2 + y 2) = -x 0 - x 1 - x 2 + (-y 0 - y 1 - y 2)
      ring
    · rfl
    · rfl
  map_smul' c x := by
    ext i
    fin_cases i
    · show -(c * x 0) - c * x 1 - c * x 2 = c * (-x 0 - x 1 - x 2)
      ring
    · rfl
    · rfl

private theorem triangleLin_involutive : Function.Involutive triangleLin := by
  intro x
  ext i
  fin_cases i
  · show -(-x 0 - x 1 - x 2) - x 1 - x 2 = x 0
    ring
  · rfl
  · rfl

/-- The affine involution `x ↦ (1 - x 0 - x 1 - x 2, x 1, x 2)` of `ℚ³`. It maps the simplex
`STAB(K₃) = conv {0, e₀, e₁, e₂}` onto itself, exchanging the origin with `e₀`. -/
def triangleFlip : (Fin 3 → ℚ) ≃ᵃ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![1 - x 0 - x 1 - x 2, x 1, x 2]
  invFun x := ![1 - x 0 - x 1 - x 2, x 1, x 2]
  left_inv x := by
    ext i
    fin_cases i
    · show 1 - (1 - x 0 - x 1 - x 2) - x 1 - x 2 = x 0
      ring
    · rfl
    · rfl
  right_inv x := by
    ext i
    fin_cases i
    · show 1 - (1 - x 0 - x 1 - x 2) - x 1 - x 2 = x 0
      ring
    · rfl
    · rfl
  linear := LinearEquiv.ofInvolutive triangleLin triangleLin_involutive
  map_vadd' p v := by
    ext i
    fin_cases i
    · show 1 - (v 0 + p 0) - (v 1 + p 1) - (v 2 + p 2) =
        -v 0 - v 1 - v 2 + (1 - p 0 - p 1 - p 2)
      ring
    · rfl
    · rfl

/-- The defining formula of `triangleFlip`. -/
theorem triangleFlip_apply (x : Fin 3 → ℚ) :
    triangleFlip x = ![1 - x 0 - x 1 - x 2, x 1, x 2] := rfl

/-- The stable vectors of the triangle are the `0/1` vectors with at most one nonzero
coordinate. -/
theorem mem_stabVerts_triangle {x : Fin 3 → ℚ} :
    x ∈ stabVerts (⊤ : SimpleGraph (Fin 3)) ↔
      x ∈ zeroOneVectors (Fin 3) ∧ x 0 + x 1 + x 2 ≤ 1 := by
  constructor
  · intro hx
    exact ⟨hx.1, triangle_sum_le (stabVerts_subset_STAB _ hx)⟩
  · rintro ⟨h01, hsum⟩
    refine ⟨h01, fun u v huv h => ?_⟩
    have huv' : u ≠ v := by simpa using huv
    have hpair : x u + x v ≤ ∑ i, x i := by
      rw [← Finset.sum_pair huv']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => (h01 i).nonneg
    rw [Fin.sum_univ_three, h.1, h.2] at hpair
    linarith

/-- `triangleFlip` maps stable vectors of the triangle to stable vectors. -/
theorem triangleFlip_mem_stabVerts {x : Fin 3 → ℚ}
    (hx : x ∈ stabVerts (⊤ : SimpleGraph (Fin 3))) :
    triangleFlip x ∈ stabVerts (⊤ : SimpleGraph (Fin 3)) := by
  rw [mem_stabVerts_triangle] at hx ⊢
  obtain ⟨h01, hsum⟩ := hx
  have h0 := (h01 0).nonneg
  have h1 := (h01 1).nonneg
  have h2 := (h01 2).nonneg
  have key : IsZeroOne (1 - x 0 - x 1 - x 2) := by
    rcases h01 0 with a0 | a0 <;> rcases h01 1 with a1 | a1 <;> rcases h01 2 with a2 | a2
    · exact Or.inr (by rw [a0, a1, a2]; norm_num)
    · exact Or.inl (by rw [a0, a1, a2]; norm_num)
    · exact Or.inl (by rw [a0, a1, a2]; norm_num)
    · linarith
    · exact Or.inl (by rw [a0, a1, a2]; norm_num)
    · linarith
    · linarith
    · linarith
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact key
    · exact h01 1
    · exact h01 2
  · show (1 - x 0 - x 1 - x 2) + x 1 + x 2 ≤ 1
    linarith

/-- `triangleFlip` is an affine automorphism of `STAB(K₃)`. -/
theorem triangleFlip_image_STAB :
    triangleFlip '' STAB (⊤ : SimpleGraph (Fin 3)) = STAB (⊤ : SimpleGraph (Fin 3)) := by
  have hinv : ∀ x, triangleFlip (triangleFlip x) = x := fun x => triangleFlip.left_inv x
  have hS : triangleFlip '' stabVerts (⊤ : SimpleGraph (Fin 3)) = stabVerts ⊤ := by
    refine Set.Subset.antisymm ?_ fun x hx =>
      ⟨triangleFlip x, triangleFlip_mem_stabVerts hx, hinv x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact triangleFlip_mem_stabVerts hx
  have h := AffineMap.image_convexHull triangleFlip.toAffineMap
    (stabVerts (⊤ : SimpleGraph (Fin 3)))
  rw [AffineEquiv.coe_toAffineMap, hS] at h
  exact h

/-- `triangleFlip` moves the origin to `e₀`. -/
theorem triangleFlip_zero : triangleFlip 0 = unitVec 0 := by
  ext i
  fin_cases i <;> simp [triangleFlip_apply]

/-- The triangle has minimum degree two. -/
theorem minDegTwo_triangle : MinDegTwo (⊤ : SimpleGraph (Fin 3)) := by
  intro v
  refine ⟨v + 1, v + 2, ?_, ?_, ?_⟩
  · revert v; decide
  · rw [SimpleGraph.top_adj]; revert v; decide
  · rw [SimpleGraph.top_adj]; revert v; decide

/-- In `STAB(K₃)` the vertex `e₀` is simple, although it is not the origin. -/
theorem isSimpleVertex_triangle_unitVec :
    IsSimpleVertex (STAB (⊤ : SimpleGraph (Fin 3))) (unitVec 0) := by
  have h := (isSimpleVertex_STAB_zero (⊤ : SimpleGraph (Fin 3))).map triangleFlip
  rwa [triangleFlip_image_STAB, triangleFlip_zero] at h

/-- **The literal Claim 12 fails for the triangle.** `K₃` has minimum degree two, yet
`STAB(K₃)` (a simplex) has a simple vertex other than the origin. Hence the hypothesis
"minimum degree at least 2" of the published Claim 12 does not suffice, and bipartiteness is
added in `isSimpleVertex_STAB_iff`. -/
theorem claim12_fails_for_triangle :
    MinDegTwo (⊤ : SimpleGraph (Fin 3)) ∧
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧ IsSimpleVertex (STAB (⊤ : SimpleGraph (Fin 3))) x :=
  ⟨minDegTwo_triangle, unitVec 0, unitVec_ne_zero 0, isSimpleVertex_triangle_unitVec⟩

/-- **No affinely invariant property singles out the origin of `STAB(K₃)`.** There is an affine
automorphism of `STAB(K₃)` moving the origin, so the step "`μ(0) = 0` by Claim 12" in the
published proof of Lemma 14 is not available for non-bipartite graphs. -/
theorem exists_affineAut_triangle_moving_zero :
    ∃ μ : (Fin 3 → ℚ) ≃ᵃ[ℚ] (Fin 3 → ℚ),
      μ '' STAB (⊤ : SimpleGraph (Fin 3)) = STAB (⊤ : SimpleGraph (Fin 3)) ∧ μ 0 ≠ 0 :=
  ⟨triangleFlip, triangleFlip_image_STAB, by rw [triangleFlip_zero]; exact unitVec_ne_zero 0⟩

end Claim12

/-! ## Section 9: Claim 13 — the neighbours of the origin -/

section Claim13

/-- Two points `u`, `w` of `P` **span an edge** of `P` when the segment `[u, w]` is a face of
`P`, i.e. it is cut out by a valid affine inequality. For vertices `u ≠ w` this is the usual
adjacency in the graph of the polytope. -/
def SpansEdge {E : Type*} [AddCommGroup E] [Module ℚ E] (P : Set E) (u w : E) : Prop :=
  ∃ φ : E →ᵃ[ℚ] ℚ, (∀ x ∈ P, 0 ≤ φ x) ∧ facetSet P φ = segment ℚ u w

/-- Edges are preserved by affine equivalences. -/
theorem SpansEdge.map {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F]
    [Module ℚ F] (μ : E ≃ᵃ[ℚ] F) {P : Set E} {u w : E} (h : SpansEdge P u w) :
    SpansEdge (μ '' P) (μ u) (μ w) := by
  obtain ⟨φ, hnn, hseg⟩ := h
  refine ⟨φ.comp μ.symm.toAffineMap, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hnn x hx
  · rw [facetSet_map, hseg]
    exact image_segment ℚ μ.toAffineMap u w

variable {V : Type*} (G : SimpleGraph V)

/-- For every graph and every vertex `v`, the origin and `e_v` span an edge of `STAB(G)`. -/
theorem spansEdge_zero_unitVec [Fintype V] [DecidableEq V] (v : V) :
    SpansEdge (STAB G) 0 (unitVec v) := by
  let L : (V → ℚ) →ₗ[ℚ] ℚ := ∑ w ∈ Finset.univ.erase v, LinearMap.proj w
  have hL : ∀ x : V → ℚ, L x = ∑ w ∈ Finset.univ.erase v, x w := fun x => by
    simp [L, LinearMap.sum_apply]
  refine ⟨L.toAffineMap, fun x hx => ?_, ?_⟩
  · rw [LinearMap.coe_toAffineMap, hL]
    exact Finset.sum_nonneg fun w _ => STAB_nonneg G hx w
  · ext x
    constructor
    · rintro ⟨hx, hφ⟩
      rw [LinearMap.coe_toAffineMap, hL] at hφ
      have hz : ∀ w, w ≠ v → x w = 0 := fun w hw =>
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ => STAB_nonneg G hx w).1 hφ w
          (Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩)
      refine ⟨1 - x v, x v, by linarith [STAB_le_one G hx v], STAB_nonneg G hx v, by ring, ?_⟩
      funext w
      by_cases hw : w = v
      · subst hw
        simp
      · simp [hw, hz w hw]
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨(convex_convexHull ℚ _).segment_subset (zero_mem_STAB G) (unitVec_mem_STAB G v)
        ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
      rw [LinearMap.coe_toAffineMap, hL]
      refine Finset.sum_eq_zero fun w hw => ?_
      simp [(Finset.mem_erase.1 hw).1]

/-- For every graph, a nonzero vertex of `STAB(G)` spanning an edge with the origin is a unit
vector. -/
theorem eq_unitVec_of_spansEdge_zero [Fintype V] [DecidableEq V] {x : V → ℚ}
    (hx : x ∈ stabVerts G) (hne : x ≠ 0) (h : SpansEdge (STAB G) 0 x) :
    ∃ v, x = unitVec v := by
  obtain ⟨φ, hnn, hseg⟩ := h
  have h0 : (0 : V → ℚ) ∈ facetSet (STAB G) φ := by
    rw [hseg]
    exact left_mem_segment ℚ 0 x
  have hxm : x ∈ facetSet (STAB G) φ := by
    rw [hseg]
    exact right_mem_segment ℚ 0 x
  have hexp : ∀ y, φ y = ∑ w, y w * φ (unitVec w) := fun y => by
    rw [affine_apply_eq_sum φ y, h0.2]
    simp
  have hc : ∀ w, 0 ≤ φ (unitVec w) := fun w => hnn _ (unitVec_mem_STAB G w)
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra hcon
    rw [not_exists] at hcon
    exact hne (funext fun v => not_not.mp (hcon v))
  have hv1 : x v = 1 := (hx.1 v).resolve_left hv
  have hφv : φ (unitVec v) = 0 := by
    have hφx := hxm.2
    rw [hexp] at hφx
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => mul_nonneg (hx.1 w).nonneg (hc w))).1 hφx v (Finset.mem_univ v)
    rwa [hv1, one_mul] at hterm
  have hmem : unitVec v ∈ segment ℚ 0 x := by
    rw [← hseg]
    exact ⟨unitVec_mem_STAB G v, hφv⟩
  obtain ⟨a, b, -, -, -, hz⟩ := hmem
  have hb1 : b = 1 := by
    have := congrFun hz v
    simpa [hv1] using this
  refine ⟨v, ?_⟩
  rw [← hz, hb1]
  simp

/-- **Claim 13.** For every graph, the vertices of `STAB(G)` adjacent to the origin are
exactly the unit vectors `e_v`. -/
theorem spansEdge_zero_iff [Fintype V] [DecidableEq V] {x : V → ℚ} (hx : x ∈ stabVerts G)
    (hne : x ≠ 0) : SpansEdge (STAB G) 0 x ↔ ∃ v, x = unitVec v :=
  ⟨eq_unitVec_of_spansEdge_zero G hx hne, by rintro ⟨v, rfl⟩; exact spansEdge_zero_unitVec G v⟩

end Claim13

/-! ## Section 10: Lemma 14 — affine equivalence of `STAB` is graph isomorphism -/

section Lemma14

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Isomorphic graphs have affinely (indeed linearly) equivalent stable set polytopes: relabel
the coordinates. -/
theorem affEquivSet_STAB_of_iso (e : G₁ ≃g G₂) :
    AffEquivSet (STAB G₁) (STAB G₂) := by
  let L : (V₁ → ℚ) ≃ₗ[ℚ] (V₂ → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm.toEquiv
  have hL : ∀ (x : V₁ → ℚ) (v : V₂), L x v = x (e.symm v) := fun _ _ => rfl
  have hS : L '' stabVerts G₁ = stabVerts G₂ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun v => hx.1 _, fun u v huv h =>
        hx.2 (e.symm u) (e.symm v) (e.symm.map_adj_iff.2 huv) h⟩
    · intro hy
      refine ⟨fun v => y (e v), ⟨fun v => hy.1 _, fun u v huv h =>
        hy.2 (e u) (e v) (e.map_adj_iff.2 huv) h⟩, ?_⟩
      funext v
      simp [hL]
  refine ⟨L.toAffineEquiv, ?_⟩
  show L '' convexHull ℚ (stabVerts G₁) = convexHull ℚ (stabVerts G₂)
  rw [← hS]
  exact L.toLinearMap.image_convexHull (stabVerts G₁)

/-- **Lemma 14, the hard direction.** If the stable set polytopes of two bipartite graphs of
minimum degree at least two are affinely equivalent, the graphs are isomorphic. An affine
equivalence `μ` maps vertices to vertices; it fixes the origin, the unique simple vertex
(Claim 12); it permutes the unit vectors, the neighbours of the origin (Claim 13); and
`e_u + e_v` is a vertex iff `u` and `v` are non-adjacent. -/
theorem iso_of_affEquivSet_STAB [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {side₂ : V₂ → Bool} (h₂ : IsSideMap G₂ side₂) (m₂ : MinDegTwo G₂)
    (h : AffEquivSet (STAB G₁) (STAB G₂)) : Nonempty (G₁ ≃g G₂) := by
  obtain ⟨μ, hμ⟩ := h
  have hverts : μ '' stabVerts G₁ = stabVerts G₂ := image_stabVerts_of_image_STAB G₁ μ hμ
  have hcard : Fintype.card V₁ = Fintype.card V₂ := by
    have := μ.linear.finrank_eq
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at this
  have hμ0 : μ 0 = 0 := by
    have hs : IsSimpleVertex (STAB G₂) (μ 0) := by
      have := (isSimpleVertex_STAB_zero G₁).map μ
      rwa [hμ] at this
    exact (isSimpleVertex_STAB_iff G₂ h₂ m₂ _).1 hs
  have hunit : ∀ v, ∃ v', μ (unitVec v) = unitVec v' := by
    intro v
    have hmem : μ (unitVec v) ∈ stabVerts G₂ := by
      rw [← hverts]
      exact ⟨_, unitVec_mem_stabVerts G₁ v, rfl⟩
    have hne : μ (unitVec v) ≠ 0 := by
      rw [← hμ0]
      exact fun h => unitVec_ne_zero v (μ.injective h)
    have hadj : SpansEdge (STAB G₂) 0 (μ (unitVec v)) := by
      have := (spansEdge_zero_unitVec G₁ v).map μ
      rwa [hμ, hμ0] at this
    exact eq_unitVec_of_spansEdge_zero G₂ hmem hne hadj
  choose π hπ using hunit
  have hπinj : Function.Injective π := by
    intro u v huv
    apply unitVec_injective
    apply μ.injective
    rw [hπ, hπ, huv]
  have hπbij : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).2 ⟨hπinj, hcard⟩
  have hadj : ∀ u v, G₂.Adj (π u) (π v) ↔ G₁.Adj u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    · have hπne : π u ≠ π v := fun h => huv (hπinj h)
      have himg : μ (unitVec u + unitVec v) = unitVec (π u) + unitVec (π v) := by
        have := affineMap_apply_add μ.toAffineMap (unitVec u) (unitVec v)
        rw [AffineEquiv.coe_toAffineMap] at this
        rw [this, hπ, hπ, hμ0, sub_zero]
      have key : unitVec u + unitVec v ∈ stabVerts G₁ ↔
          unitVec (π u) + unitVec (π v) ∈ stabVerts G₂ := by
        rw [← himg, ← hverts]
        exact μ.injective.mem_set_image.symm
      rw [unitVec_add_mem_stabVerts_iff G₁ huv, unitVec_add_mem_stabVerts_iff G₂ hπne] at key
      exact (not_iff_not.1 key).symm
  exact ⟨{ toEquiv := Equiv.ofBijective π hπbij, map_rel_iff' := fun {u v} => hadj u v }⟩

/-- **Lemma 14 (with the bipartiteness hypothesis made explicit).** Let `G₂` be a bipartite
graph of minimum degree at least two. Then, for every graph `G₁`, the polytopes `STAB(G₁)` and
`STAB(G₂)` are affinely equivalent iff `G₁` and `G₂` are isomorphic. In particular this holds
when both graphs are bipartite of minimum degree at least two. The published statement omits
bipartiteness, which its proof uses through Claim 12. -/
theorem affEquivSet_STAB_iff_iso [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {side₂ : V₂ → Bool} (h₂ : IsSideMap G₂ side₂) (m₂ : MinDegTwo G₂) :
    AffEquivSet (STAB G₁) (STAB G₂) ↔ Nonempty (G₁ ≃g G₂) :=
  ⟨iso_of_affEquivSet_STAB h₂ m₂, fun ⟨e⟩ => affEquivSet_STAB_of_iso e⟩

/-- Lemma 14, phrased with Mathlib's 2-colourability and vertex degrees. -/
theorem affEquivSet_STAB_iff_iso_of_colorable [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableRel G₂.Adj] (h₂ : G₂.Colorable 2) (m₂ : ∀ v, 2 ≤ G₂.degree v) :
    AffEquivSet (STAB G₁) (STAB G₂) ↔ Nonempty (G₁ ≃g G₂) := by
  obtain ⟨side₂, hside₂⟩ := (exists_isSideMap_iff_colorable G₂).2 h₂
  exact affEquivSet_STAB_iff_iso hside₂ ((minDegTwo_iff_degree G₂).2 m₂)

end Lemma14

/-! ## Section 11: counting bipartite graphs of minimum degree at least two -/

section BipGraph

variable {α β : Type*}

/-- The relation "`x` is on the left, `y` on the right, and the biadjacency entry is set". -/
def bipRel (g : α → β → Bool) : α ⊕ β → α ⊕ β → Prop
  | Sum.inl i, Sum.inr j => g i j = true
  | _, _ => False

/-- The bipartite graph on `α ⊕ β` with biadjacency matrix `g`. -/
def bipGraph (g : α → β → Bool) : SimpleGraph (α ⊕ β) := SimpleGraph.fromRel (bipRel g)

/-- Left–right adjacency in `bipGraph g`. -/
@[simp] theorem bipGraph_adj_inl_inr (g : α → β → Bool) (i : α) (j : β) :
    (bipGraph g).Adj (Sum.inl i) (Sum.inr j) ↔ g i j = true := by
  simp [bipGraph, bipRel]

/-- Right–left adjacency in `bipGraph g`. -/
@[simp] theorem bipGraph_adj_inr_inl (g : α → β → Bool) (i : α) (j : β) :
    (bipGraph g).Adj (Sum.inr j) (Sum.inl i) ↔ g i j = true := by
  simp [bipGraph, bipRel]

/-- No two left vertices are adjacent. -/
@[simp] theorem bipGraph_not_adj_inl_inl (g : α → β → Bool) (i i' : α) :
    ¬(bipGraph g).Adj (Sum.inl i) (Sum.inl i') := by
  simp [bipGraph, bipRel]

/-- No two right vertices are adjacent. -/
@[simp] theorem bipGraph_not_adj_inr_inr (g : α → β → Bool) (j j' : β) :
    ¬(bipGraph g).Adj (Sum.inr j) (Sum.inr j') := by
  simp [bipGraph, bipRel]

/-- `bipGraph g` is bipartite, with the left vertices as one side. -/
theorem isSideMap_bipGraph (g : α → β → Bool) : IsSideMap (bipGraph g) Sum.isLeft := by
  rintro (i | j) (i' | j') h
  · exact absurd h (bipGraph_not_adj_inl_inl g i i')
  · simp
  · simp
  · exact absurd h (bipGraph_not_adj_inr_inr g j j')

/-- The biadjacency matrix is determined by the graph. -/
theorem bipGraph_injective : Function.Injective (bipGraph : (α → β → Bool) → _) := by
  intro g g' h
  funext i j
  have h1 := bipGraph_adj_inl_inr g i j
  rw [h, bipGraph_adj_inl_inr] at h1
  cases hg : g i j <;> cases hg' : g' i j <;> simp_all

/-- A row (or column) of a `0/1` matrix is *deficient* when it has at most one entry set, i.e.
the corresponding vertex has degree at most one. -/
def Deficient (r : β → Bool) : Prop := ∀ j j', r j = true → r j' = true → j = j'

/-- A biadjacency matrix is *good* when every row and every column has two entries set, i.e.
the bipartite graph has minimum degree at least two. -/
def GoodMatrix (g : α → β → Bool) : Prop :=
  (∀ i, ¬Deficient (g i)) ∧ ∀ j, ¬Deficient fun i => g i j

/-- Deficiency of a row is decidable. -/
instance Deficient.instDecidable [Fintype β] [DecidableEq β] (r : β → Bool) :
    Decidable (Deficient r) := by
  unfold Deficient
  infer_instance

/-- Goodness of a matrix is decidable. -/
instance GoodMatrix.instDecidable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (g : α → β → Bool) : Decidable (GoodMatrix g) := by
  unfold GoodMatrix
  infer_instance

/-- A non-deficient row has two distinct entries set. -/
theorem exists_two_of_not_deficient {r : β → Bool} (h : ¬Deficient r) :
    ∃ j j', j ≠ j' ∧ r j = true ∧ r j' = true := by
  by_contra hcon
  refine h fun j j' hj hj' => ?_
  by_contra hne
  exact hcon ⟨j, j', hne, hj, hj'⟩

/-- Good matrices give graphs of minimum degree at least two. -/
theorem minDegTwo_bipGraph {g : α → β → Bool} (hg : GoodMatrix g) : MinDegTwo (bipGraph g) := by
  rintro (i | j)
  · obtain ⟨j, j', hne, hj, hj'⟩ := exists_two_of_not_deficient (hg.1 i)
    exact ⟨Sum.inr j, Sum.inr j', fun h => hne (Sum.inr_injective h), by simpa using hj,
      by simpa using hj'⟩
  · obtain ⟨i, i', hne, hi, hi'⟩ := exists_two_of_not_deficient (hg.2 j)
    exact ⟨Sum.inl i, Sum.inl i', fun h => hne (Sum.inl_injective h), by simpa using hi,
      by simpa using hi'⟩

end BipGraph

section Counting

/-- There are at most `|β| + 1` deficient rows: the zero row and the rows with a single
entry. -/
theorem card_deficient_le (β : Type*) [Fintype β] [DecidableEq β] :
    (Finset.univ.filter fun r : β → Bool => Deficient r).card ≤ Fintype.card β + 1 := by
  have hsub : (Finset.univ.filter fun r : β → Bool => Deficient r) ⊆
      Finset.univ.image fun o : Option β => fun j => decide (o = some j) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_image]
    by_cases h : ∃ j, r j = true
    · obtain ⟨j₀, hj₀⟩ := h
      refine ⟨some j₀, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : r j = true
      · have := hr.2 j₀ j hj₀ hj
        subst this
        simp [hj]
      · have hne : j₀ ≠ j := fun h => hj (h ▸ hj₀)
        simp only [Bool.not_eq_true] at hj
        simp [hne, hj]
    · refine ⟨none, Finset.mem_univ _, ?_⟩
      funext j
      rw [not_exists] at h
      have := h j
      simp only [Bool.not_eq_true] at this
      simp [this]
  calc (Finset.univ.filter fun r : β → Bool => Deficient r).card
      ≤ (Finset.univ.image fun o : Option β => fun j => decide (o = some j)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Option β)).card := Finset.card_image_le
    _ = Fintype.card β + 1 := by rw [Finset.card_univ, Fintype.card_option]

/-- The number of functions `g : α → R` with `g i` in a prescribed set `T`. -/
theorem card_filter_apply_mem {α R : Type*} [Fintype α] [DecidableEq α] [Fintype R]
    [DecidableEq R] (i : α) (T : Finset R) :
    (Finset.univ.filter fun g : α → R => g i ∈ T).card =
      T.card * Fintype.card R ^ (Fintype.card α - 1) := by
  have h1 : (Finset.univ.filter fun g : α → R => g i ∈ T) =
      Fintype.piFinset fun j => if j = i then T else Finset.univ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj
        simpa using h
      · simp [hj]
    · intro h
      simpa using h i
  have h2 : ∀ j, (if j = i then T else (Finset.univ : Finset R)).card =
      if j = i then T.card else Fintype.card R := fun j => by
    split_ifs <;> simp
  have h3 : (Finset.univ.filter fun j : α => j = i) = {i} := by
    ext j
    simp
  have h4 : (Finset.univ.filter fun j : α => ¬j = i) = Finset.univ.erase i := by
    ext j
    simp
  rw [h1, Fintype.card_piFinset]
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h3, h4, Finset.card_singleton,
    pow_one, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- **Union bound for deficient rows.** The number of `α × β` `0/1` matrices having a row with
at most one entry is at most `|α| (|β| + 1) 2^{|β| (|α| - 1)}`. -/
theorem card_exists_deficient_row_le (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] :
    (Finset.univ.filter fun g : α → β → Bool => ∃ i, Deficient (g i)).card ≤
      Fintype.card α * ((Fintype.card β + 1) * (2 ^ Fintype.card β) ^ (Fintype.card α - 1)) := by
  have hsub : (Finset.univ.filter fun g : α → β → Bool => ∃ i, Deficient (g i)) ⊆
      Finset.univ.biUnion fun i => Finset.univ.filter fun g : α → β → Bool =>
        g i ∈ Finset.univ.filter fun r : β → Bool => Deficient r := by
    intro g hg
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hg).2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, by simpa using hi⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hterm : ∀ i ∈ (Finset.univ : Finset α), (Finset.univ.filter fun g : α → β → Bool =>
      g i ∈ Finset.univ.filter fun r : β → Bool => Deficient r).card ≤
      (Fintype.card β + 1) * (2 ^ Fintype.card β) ^ (Fintype.card α - 1) := by
    intro i _
    rw [card_filter_apply_mem]
    have hR : Fintype.card (β → Bool) = 2 ^ Fintype.card β := by simp
    rw [hR]
    exact Nat.mul_le_mul_right _ (card_deficient_le β)
  calc ∑ i, (Finset.univ.filter fun g : α → β → Bool =>
        g i ∈ Finset.univ.filter fun r : β → Bool => Deficient r).card
      ≤ ∑ _i : α, (Fintype.card β + 1) * (2 ^ Fintype.card β) ^ (Fintype.card α - 1) :=
        Finset.sum_le_sum hterm
    _ = Fintype.card α *
        ((Fintype.card β + 1) * (2 ^ Fintype.card β) ^ (Fintype.card α - 1)) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Union bound for bad matrices.** With `a = |α|`, `b = |β|`, the number of `0/1` matrices
that are not good (some vertex of the bipartite graph has degree at most one) is at most
`a (b + 1) 2^{b (a - 1)} + b (a + 1) 2^{a (b - 1)}`. -/
theorem card_not_goodMatrix_le (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] :
    (Finset.univ.filter fun g : α → β → Bool => ¬GoodMatrix g).card ≤
      Fintype.card α * ((Fintype.card β + 1) * (2 ^ Fintype.card β) ^ (Fintype.card α - 1)) +
      Fintype.card β * ((Fintype.card α + 1) * (2 ^ Fintype.card α) ^ (Fintype.card β - 1)) := by
  have hsub : (Finset.univ.filter fun g : α → β → Bool => ¬GoodMatrix g) ⊆
      (Finset.univ.filter fun g : α → β → Bool => ∃ i, Deficient (g i)) ∪
      (Finset.univ.filter fun g : α → β → Bool => ∃ j, Deficient fun i => g i j) := by
    intro g hg
    have hg' := (Finset.mem_filter.1 hg).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hcon
    rw [not_or] at hcon
    refine hg' ⟨fun i hi => hcon.1 ⟨Finset.mem_univ g, i, hi⟩,
      fun j hj => hcon.2 ⟨Finset.mem_univ g, j, hj⟩⟩
  have hswap : (Finset.univ.filter fun g : α → β → Bool => ∃ j, Deficient fun i => g i j).card =
      (Finset.univ.filter fun g : β → α → Bool => ∃ j, Deficient (g j)).card :=
    Finset.card_equiv (Equiv.piComm fun _ _ => Bool) fun g => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [hswap]
  exact Nat.add_le_add (card_exists_deficient_row_le α β) (card_exists_deficient_row_le β α)

/-- Polynomial versus exponential, first form. -/
theorem poly_le_pow_a (n : ℕ) (hn : 7 ≤ n) :
    (n + 1) * (n + 3) + 2 * (n + 2) ^ 2 ≤ 2 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (n + 1 + 1) * (n + 1 + 3) + 2 * (n + 1 + 2) ^ 2 ≤
        2 * ((n + 1) * (n + 3) + 2 * (n + 2) ^ 2) := by nlinarith
    calc (n + 1 + 1) * (n + 1 + 3) + 2 * (n + 1 + 2) ^ 2
        ≤ 2 * ((n + 1) * (n + 3) + 2 * (n + 2) ^ 2) := h
      _ ≤ 2 * (2 * 2 ^ n) := Nat.mul_le_mul_left _ ih
      _ = 2 * 2 ^ (n + 1) := by ring

/-- Polynomial versus exponential, second form. -/
theorem poly_le_pow_b (n : ℕ) (hn : 8 ≤ n) : 4 * ((n + 1) * (n + 2)) ≤ 2 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 4 * ((n + 1 + 1) * (n + 1 + 2)) ≤ 2 * (4 * ((n + 1) * (n + 2))) := by nlinarith
    calc 4 * ((n + 1 + 1) * (n + 1 + 2)) ≤ 2 * (4 * ((n + 1) * (n + 2))) := h
      _ ≤ 2 * (2 * 2 ^ n) := Nat.mul_le_mul_left _ ih
      _ = 2 * 2 ^ (n + 1) := by ring

/-- **The union bound leaves at least half of all matrices.** For a balanced bipartition with
parts of sizes `a ≤ b ≤ a + 1`, `a + b ≥ 17`, twice the union bound for the number of bad
matrices is at most the number `2^{ab}` of all matrices. -/
theorem two_mul_badBound_le {a b : ℕ} (ha : 8 ≤ a) (hb : b = a + 1 ∨ (b = a ∧ 9 ≤ a)) :
    2 * (a * ((b + 1) * (2 ^ b) ^ (a - 1)) + b * ((a + 1) * (2 ^ a) ^ (b - 1))) ≤
      (2 ^ b) ^ a := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  rcases hb with rfl | ⟨rfl, h9⟩
  · have hpoly := poly_le_pow_a n (by omega)
    have e1 : (2 ^ (n + 1 + 1)) ^ (n + 1 - 1) = 2 ^ n * 2 ^ (n * (n + 1)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      simp only [Nat.add_sub_cancel]
      ring
    have e2 : (2 ^ (n + 1)) ^ (n + 1 + 1 - 1) = 2 * 2 ^ n * 2 ^ (n * (n + 1)) := by
      rw [Nat.add_sub_cancel, ← pow_mul, ← pow_succ', ← pow_add]
      congr 1
      ring
    have e3 : (2 ^ (n + 1 + 1)) ^ (n + 1) = 4 * 2 ^ n * 2 ^ n * 2 ^ (n * (n + 1)) := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [e1, e2, e3]
    calc 2 * ((n + 1) * ((n + 1 + 1 + 1) * (2 ^ n * 2 ^ (n * (n + 1)))) +
          (n + 1 + 1) * ((n + 1 + 1) * (2 * 2 ^ n * 2 ^ (n * (n + 1)))))
        = 2 ^ n * 2 ^ (n * (n + 1)) * (2 * ((n + 1) * (n + 3) + 2 * (n + 2) ^ 2)) := by ring
      _ ≤ 2 ^ n * 2 ^ (n * (n + 1)) * (2 * (2 * 2 ^ n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpoly)
      _ = 4 * 2 ^ n * 2 ^ n * 2 ^ (n * (n + 1)) := by ring
  · have hpoly := poly_le_pow_b n (by omega)
    have e1 : (2 ^ (n + 1)) ^ (n + 1) = 2 * 2 ^ n * (2 ^ (n + 1)) ^ (n + 1 - 1) := by
      rw [Nat.add_sub_cancel, pow_succ (2 ^ (n + 1)) n, pow_succ 2 n]
      ring
    rw [e1]
    calc 2 * ((n + 1) * ((n + 1 + 1) * (2 ^ (n + 1)) ^ (n + 1 - 1)) +
          (n + 1) * ((n + 1 + 1) * (2 ^ (n + 1)) ^ (n + 1 - 1)))
        = 4 * ((n + 1) * (n + 2)) * (2 ^ (n + 1)) ^ (n + 1 - 1) := by ring
      _ ≤ 2 * 2 ^ n * (2 ^ (n + 1)) ^ (n + 1 - 1) := Nat.mul_le_mul_right _ hpoly

/-- **Sharpness of the estimate at `d = 16`.** For the balanced bipartition `8 + 8` the union
bound exceeds half of the number of matrices, so the threshold `d ≥ 17` is exactly the range
in which this counting argument applies. -/
theorem badBound_sixteen :
    (2 ^ 8) ^ 8 < 2 * (8 * ((8 + 1) * (2 ^ 8) ^ (8 - 1)) + 8 * ((8 + 1) * (2 ^ 8) ^ (8 - 1))) := by
  norm_num

/-- For `d ≥ 17`, the balanced bipartition `a = ⌊d/2⌋`, `b = d - ⌊d/2⌋` satisfies the hypotheses
of `two_mul_badBound_le`. -/
theorem balanced_split (d : ℕ) (hd : 17 ≤ d) :
    8 ≤ d / 2 ∧ (d - d / 2 = d / 2 + 1 ∨ (d - d / 2 = d / 2 ∧ 9 ≤ d / 2)) := by
  omega

/-- `⌊d/2⌋ · ⌈d/2⌉ = ⌊d²/4⌋`. -/
theorem half_mul_half (d : ℕ) : (d - d / 2) * (d / 2) = d ^ 2 / 4 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · have h1 : 2 * k / 2 = k := by omega
    have h2 : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
    have h3 : 2 * k - k = k := by omega
    rw [h3]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1) ^ 2 = 1 + 4 * (k * k + k) := by ring
    rw [h1, h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 4)]
    have h3 : 2 * k + 1 - k = k + 1 := by omega
    rw [h3]
    norm_num
    ring

/-- **At least half of the balanced bipartite graphs have minimum degree two.** For finite
types `α`, `β` whose cardinalities form a balanced split of some `d ≥ 17`, at least
`2^{|α||β| - 1}` of the `2^{|α||β|}` biadjacency matrices are good. -/
theorem two_pow_le_two_mul_card_good (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (ha : 8 ≤ Fintype.card α)
    (hb : Fintype.card β = Fintype.card α + 1 ∨
      (Fintype.card β = Fintype.card α ∧ 9 ≤ Fintype.card α)) :
    (2 ^ Fintype.card β) ^ Fintype.card α ≤
      2 * (Finset.univ.filter fun g : α → β → Bool => GoodMatrix g).card := by
  have hall : (Finset.univ.filter fun g : α → β → Bool => GoodMatrix g).card +
      (Finset.univ.filter fun g : α → β → Bool => ¬GoodMatrix g).card =
      (2 ^ Fintype.card β) ^ Fintype.card α := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    simp
  have hbad := card_not_goodMatrix_le α β
  have hnum := two_mul_badBound_le ha hb
  omega

end Counting

/-! ## Section 12: Theorem 15 — `2^{Ω(d²)}` affine classes of 2-level polytopes -/

section Theorem15

variable {α β ι : Type*}

/-- The bipartite graph with biadjacency matrix `g`, transported to the vertex set `ι` along
a bijection `e : α ⊕ β ≃ ι`. -/
def bipGraphOn (e : α ⊕ β ≃ ι) (g : α → β → Bool) : SimpleGraph ι :=
  (bipGraph g).comap e.symm

/-- Adjacency in the transported graph. -/
theorem bipGraphOn_adj (e : α ⊕ β ≃ ι) (g : α → β → Bool) (u v : ι) :
    (bipGraphOn e g).Adj u v ↔ (bipGraph g).Adj (e.symm u) (e.symm v) := Iff.rfl

/-- The transported graph is bipartite. -/
theorem isSideMap_bipGraphOn (e : α ⊕ β ≃ ι) (g : α → β → Bool) :
    IsSideMap (bipGraphOn e g) fun x => (e.symm x).isLeft :=
  fun _ _ h => isSideMap_bipGraph g _ _ h

/-- The transported graph of a good matrix has minimum degree at least two. -/
theorem minDegTwo_bipGraphOn (e : α ⊕ β ≃ ι) {g : α → β → Bool} (hg : GoodMatrix g) :
    MinDegTwo (bipGraphOn e g) := by
  intro v
  obtain ⟨u, w, huw, hu, hw⟩ := minDegTwo_bipGraph hg (e.symm v)
  refine ⟨e u, e w, fun h => huw (e.injective h), ?_, ?_⟩
  · rw [bipGraphOn_adj, e.symm_apply_apply]
    exact hu
  · rw [bipGraphOn_adj, e.symm_apply_apply]
    exact hw

/-- The transported graph determines the matrix. -/
theorem bipGraphOn_injective (e : α ⊕ β ≃ ι) :
    Function.Injective (bipGraphOn e : (α → β → Bool) → SimpleGraph ι) := by
  intro g g' h
  apply bipGraph_injective
  ext x y
  have h1 := bipGraphOn_adj e g (e x) (e y)
  rw [h, bipGraphOn_adj, e.symm_apply_apply, e.symm_apply_apply] at h1
  exact h1.symm

/-- **From labelled graphs to affine classes.** Fix a bipartition `ι ≃ α ⊕ β` of a finite
vertex set. There is a family of pairwise affinely inequivalent 2-level polytopes in `ℚ^ι`
(stable set polytopes of bipartite graphs of minimum degree at least two) with at least
`#good / |ι|!` members, where `#good` is the number of good biadjacency matrices: each
isomorphism class of labelled graphs has at most `|ι|!` members. This replaces the appeal to
asymptotic counts of unlabelled bipartite graphs in the published proof. -/
theorem exists_inequiv_STAB_family {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype ι] [DecidableEq ι] (e : α ⊕ β ≃ ι) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Set (ι → ℚ)),
      (∀ i, IsTwoLevelPolytope (P i)) ∧ (∀ i j, i ≠ j → ¬AffEquivSet (P i) (P j)) ∧
      (Finset.univ.filter fun g : α → β → Bool => GoodMatrix g).card ≤
        (Fintype.card ι).factorial * Fintype.card I := by
  classical
  let Good := {g : α → β → Bool // GoodMatrix g}
  let s : Setoid Good :=
    { r := fun g g' => Nonempty (bipGraphOn e g.1 ≃g bipGraphOn e g'.1)
      iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨f⟩ => ⟨f.symm⟩,
        fun ⟨f⟩ ⟨f'⟩ => ⟨f.trans f'⟩⟩ }
  let I := Quotient s
  have hI : Fintype I := Fintype.ofFinite I
  refine ⟨I, hI, fun q => STAB (bipGraphOn e q.out.1), fun q => ?_,
    fun q q' hne h => ?_, ?_⟩
  · exact isTwoLevelPolytope_STAB _ (isSideMap_bipGraphOn e _)
  · obtain ⟨f⟩ := iso_of_affEquivSet_STAB (isSideMap_bipGraphOn e _)
      (minDegTwo_bipGraphOn e q'.out.2) h
    have hq : q.out ≈ q'.out := ⟨f⟩
    exact hne (Quotient.out_equiv_out.1 hq)
  · have hiso : ∀ g : Good,
        Nonempty (bipGraphOn e g.1 ≃g bipGraphOn e (Quotient.mk s g).out.1) := fun g =>
      Setoid.symm (Quotient.mk_out g)
    let code : Good → I × Equiv.Perm ι := fun g =>
      (Quotient.mk s g, (Classical.choice (hiso g)).toEquiv)
    have hinj : Function.Injective code := by
      intro g g' h
      have h1 : Quotient.mk s g = Quotient.mk s g' := congrArg Prod.fst h
      have h2 : (Classical.choice (hiso g)).toEquiv = (Classical.choice (hiso g')).toEquiv :=
        congrArg Prod.snd h
      have hu : ∀ w, Classical.choice (hiso g) w = Classical.choice (hiso g') w :=
        fun w => Equiv.congr_fun h2 w
      have key : bipGraphOn e g.1 = bipGraphOn e g'.1 := by
        ext u v
        rw [← (Classical.choice (hiso g)).map_adj_iff, ← (Classical.choice (hiso g')).map_adj_iff,
          hu u, hu v, h1]
      exact Subtype.ext (bipGraphOn_injective e key)
    have hcard := Fintype.card_le_of_injective code hinj
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_subtype, mul_comm] at hcard
    exact hcard

/-- **Theorem 15, for an arbitrary index type.** If `|ι| = d ≥ 17`, there is a family of
pairwise affinely inequivalent 2-level polytopes in `ℚ^ι` with at least
`2^{⌊d²/4⌋} / (2 · d!)` members. -/
theorem exists_many_inequiv_twoLevelPolytopes (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    (hcard : Fintype.card ι = d) (hd : 17 ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Set (ι → ℚ)),
      (∀ i, IsTwoLevelPolytope (P i)) ∧ (∀ i j, i ≠ j → ¬AffEquivSet (P i) (P j)) ∧
      2 ^ (d ^ 2 / 4) ≤ 2 * d.factorial * Fintype.card I := by
  have hsplit := balanced_split d hd
  let e : Fin (d / 2) ⊕ Fin (d - d / 2) ≃ ι :=
    (finSumFinEquiv.trans (finCongr (by omega))).trans (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨I, hI, P, h1, h2, h3⟩ := exists_inequiv_STAB_family e
  refine ⟨I, hI, P, h1, h2, ?_⟩
  have hgood := two_pow_le_two_mul_card_good (Fin (d / 2)) (Fin (d - d / 2))
    (by rw [Fintype.card_fin]; exact hsplit.1)
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact hsplit.2)
  rw [Fintype.card_fin, Fintype.card_fin, ← pow_mul, half_mul_half] at hgood
  rw [hcard] at h3
  calc 2 ^ (d ^ 2 / 4)
      ≤ 2 * (Finset.univ.filter fun g : Fin (d / 2) → Fin (d - d / 2) → Bool =>
          GoodMatrix g).card := hgood
    _ ≤ 2 * (d.factorial * Fintype.card I) := Nat.mul_le_mul_left _ h3
    _ = 2 * d.factorial * Fintype.card I := by ring

/-- **Theorem 15 (lower bound on the number of 2-level polytopes).** For every `d ≥ 17` there
are at least `2^{⌊d²/4⌋} / (2 · d!)` pairwise affinely inequivalent 2-level `d`-polytopes:
a finite family `P` of 2-level polytopes in `ℚ^d`, no two of them affinely equivalent, with
`2^{⌊d²/4⌋} ≤ 2 · d! · |I|`. Since `d! ≤ 2^{d log₂ d}`, this is `2^{d²/4 - o(d²)} = 2^{Ω(d²)}`
classes. -/
theorem theorem15 (d : ℕ) (hd : 17 ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Set (Fin d → ℚ)),
      (∀ i, IsTwoLevelPolytope (P i)) ∧ (∀ i j, i ≠ j → ¬AffEquivSet (P i) (P j)) ∧
      2 ^ (d ^ 2 / 4) ≤ 2 * d.factorial * Fintype.card I :=
  exists_many_inequiv_twoLevelPolytopes (Fin d) d (Fintype.card_fin d) hd

end Theorem15

/-! ## Section 13: facet finiteness, natural-number Claim 12, and `K₃` facet counts -/

section FacetFiniteness

/-- On a convex hull, an affine functional that is nonnegative on the generators and vanishes at
a point must vanish at all generators appearing with positive weight; hence any affine functional
vanishing on those generators also vanishes at the point. -/
private theorem convexHull_eq_zero_of_nonneg {E : Type*} [AddCommGroup E] [Module ℚ E]
    {V : Set E} {φ ψ : E →ᵃ[ℚ] ℚ} (hnn : ∀ v ∈ V, 0 ≤ φ v)
    (hzero : ∀ v ∈ V, φ v = 0 → ψ v = 0) {x : E} (hx : x ∈ convexHull ℚ V)
    (hφ : φ x = 0) : ψ x = 0 := by
  have affine_comb : ∀ (f : E →ᵃ[ℚ] ℚ) (a b : ℚ) (x y : E), a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y := by
    intro f a b x y hab
    have h1 : ∀ z, f z = f.linear z + f 0 := fun z => by
      have := f.map_vadd 0 z
      simpa using this
    rw [h1 (a • x + b • y), h1 x, h1 y, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * f.linear x + b * f.linear y + f 0
        = a * f.linear x + b * f.linear y + (a + b) * f 0 := by rw [hab, one_mul]
      _ = a * (f.linear x + f 0) + b * (f.linear y + f 0) := by ring
  have hconv : Convex ℚ {x : E | 0 ≤ φ x ∧ (φ x = 0 → ψ x = 0)} := by
    rintro x ⟨hx0, hximp⟩ y ⟨hy0, hyimp⟩ a b ha hb hab
    refine ⟨?_, fun hz => ?_⟩
    · rw [affine_comb φ a b x y hab]
      exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    · rw [affine_comb φ a b x y hab] at hz
      have hax : a * φ x = 0 := by
        linarith [mul_nonneg ha hx0, mul_nonneg hb hy0]
      have hby : b * φ y = 0 := by
        linarith [mul_nonneg ha hx0, mul_nonneg hb hy0]
      have hax' : a * ψ x = 0 := by
        rcases mul_eq_zero.mp hax with rfl | hx'
        · simp
        · rw [hximp hx', mul_zero]
      have hby' : b * ψ y = 0 := by
        rcases mul_eq_zero.mp hby with rfl | hy'
        · simp
        · rw [hyimp hy', mul_zero]
      rw [affine_comb ψ a b x y hab, hax', hby', add_zero]
  have hsub : V ⊆ {x : E | 0 ≤ φ x ∧ (φ x = 0 → ψ x = 0)} :=
    fun v hv => ⟨hnn v hv, hzero v hv⟩
  exact (convexHull_min hsub hconv hx).2 hφ

/-- A face of `STAB(G)` cut out by a nonnegative affine functional is uniquely determined by
the stable vectors it contains. -/
private theorem facetSet_STAB_eq_of_inter_eq {V : Type*} (G : SimpleGraph V)
    {φ₁ φ₂ : (V → ℚ) →ᵃ[ℚ] ℚ} (h₁ : ∀ x ∈ STAB G, 0 ≤ φ₁ x) (h₂ : ∀ x ∈ STAB G, 0 ≤ φ₂ x)
    (heq : facetSet (STAB G) φ₁ ∩ stabVerts G = facetSet (STAB G) φ₂ ∩ stabVerts G) :
    facetSet (STAB G) φ₁ = facetSet (STAB G) φ₂ := by
  have hiff : ∀ v ∈ stabVerts G, φ₁ v = 0 ↔ φ₂ v = 0 := by
    intro v hv
    have hm : v ∈ facetSet (STAB G) φ₁ ∩ stabVerts G ↔
        v ∈ facetSet (STAB G) φ₂ ∩ stabVerts G := by rw [heq]
    simpa [facetSet, stabVerts_subset_STAB G hv, hv] using hm
  ext x
  refine and_congr_right fun hx => ⟨fun hφ₁ => ?_, fun hφ₂ => ?_⟩
  · exact convexHull_eq_zero_of_nonneg (fun v hv => h₁ v (stabVerts_subset_STAB G hv))
      (fun v hv h => (hiff v hv).1 h) hx hφ₁
  · exact convexHull_eq_zero_of_nonneg (fun v hv => h₂ v (stabVerts_subset_STAB G hv))
      (fun v hv h => (hiff v hv).2 h) hx hφ₂

/-- Every graph on a finite vertex set has finitely many facets of `STAB(G)`. -/
theorem facets_STAB_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    (facets (STAB G)).Finite := by
  have hsub : (fun S : Set (V → ℚ) => S ∩ stabVerts G) '' facets (STAB G) ⊆
      {T | T ⊆ stabVerts G} := by
    rintro _ ⟨S, -, rfl⟩
    exact Set.inter_subset_right
  refine Set.Finite.of_finite_image ((stabVerts_finite G).finite_subsets.subset hsub) ?_
  intro S₁ hS₁ S₂ hS₂ heq
  obtain ⟨φ₁, hφ₁, rfl⟩ := hS₁
  obtain ⟨φ₂, hφ₂, rfl⟩ := hS₂
  exact facetSet_STAB_eq_of_inter_eq G hφ₁.1 hφ₂.1 heq

/-- Every point lies in finitely many facets of `STAB(G)`. -/
theorem facetsThrough_STAB_finite {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → ℚ) :
    (facetsThrough (STAB G) w).Finite :=
  (facets_STAB_finite G).subset fun _ h => h.1

/-- **Claim 12, natural-number counting part.** For a bipartite graph with minimum degree at
least two on `d` vertices, every stable vector `x = χ_S` lies in at least `d + |S|` facets
of `STAB(G)`. -/
theorem ncard_facetsThrough_STAB_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {side : V → Bool} (hside : IsSideMap G side) (hmin : MinDegTwo G) {x : V → ℚ}
    (hx : x ∈ stabVerts G) :
    Fintype.card V + (Finset.univ.filter fun w => x w = 1).card ≤
      (facetsThrough (STAB G) x).ncard := by
  have h := card_add_support_le_encard_facetsThrough G hside hmin hx
  rw [← (facetsThrough_STAB_finite G x).cast_ncard_eq] at h
  exact Nat.cast_le.1 h

/-- Under the hypotheses of Claim 12, every nonzero vertex of `STAB(G)` lies in at least
`d + 1` facets. -/
theorem ncard_facetsThrough_STAB_add_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {side : V → Bool} (hside : IsSideMap G side) (hmin : MinDegTwo G)
    {x : V → ℚ} (hx : x ∈ stabVerts G) (hne : x ≠ 0) :
    Fintype.card V + 1 ≤ (facetsThrough (STAB G) x).ncard := by
  have h := card_add_one_le_encard_facetsThrough G hside hmin hx hne
  rw [← (facetsThrough_STAB_finite G x).cast_ncard_eq] at h
  exact Nat.cast_le.1 h

/-- Claim 12 phrased with `ncard`: for a bipartite graph with minimum degree at least two, a
vertex `x` of `STAB(G)` lies in `d` facets iff `x = 0`. -/
theorem ncard_facetsThrough_STAB_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {side : V → Bool} (hside : IsSideMap G side) (hmin : MinDegTwo G)
    {x : V → ℚ} (hx : x ∈ stabVerts G) :
    (facetsThrough (STAB G) x).ncard = Fintype.card V ↔ x = 0 := by
  constructor
  · intro hcard
    by_contra hne
    have h := ncard_facetsThrough_STAB_add_one_le G hside hmin hx hne
    omega
  · rintro rfl
    exact ncard_facetsThrough_STAB_zero G

/-- Coordinate relabeling by a graph isomorphism maps `STAB(G₁)` onto `STAB(G₂)`. -/
private theorem funCongrLeft_image_STAB {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    LinearEquiv.funCongrLeft ℚ ℚ e.symm.toEquiv '' STAB G₁ = STAB G₂ := by
  let L : (V₁ → ℚ) ≃ₗ[ℚ] (V₂ → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm.toEquiv
  have hS : L '' stabVerts G₁ = stabVerts G₂ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun v => hx.1 _, fun u v huv h =>
        hx.2 (e.symm u) (e.symm v) (e.symm.map_adj_iff.2 huv) h⟩
    · intro hy
      refine ⟨fun v => y (e v), ⟨fun v => hy.1 _, fun u v huv h =>
        hy.2 (e u) (e v) (e.map_adj_iff.2 huv) h⟩, ?_⟩
      funext v
      simp [L]
  show L '' convexHull ℚ (stabVerts G₁) = convexHull ℚ (stabVerts G₂)
  rw [← hS]
  exact L.toLinearMap.image_convexHull (stabVerts G₁)

/-- All four vertices of `STAB(K₃)` lie in `3` facets (all four are simple vertices), directly
exhibiting that `0` cannot be distinguished by facet count in `STAB(K₃)`. -/
theorem ncard_facetsThrough_STAB_triangle {x : Fin 3 → ℚ}
    (hx : x ∈ stabVerts (⊤ : SimpleGraph (Fin 3))) :
    (facetsThrough (STAB (⊤ : SimpleGraph (Fin 3))) x).ncard = 3 := by
  have hunit : ∀ i : Fin 3,
      (facetsThrough (STAB (⊤ : SimpleGraph (Fin 3))) (unitVec i)).ncard = 3 := by
    intro i
    let e : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)) :=
      { toEquiv := Equiv.swap 0 i
        map_rel_iff' := fun {a b} => by simp }
    let L : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm.toEquiv
    have hL : L (unitVec 0) = unitVec i := by
      ext j
      simp [L, e, Equiv.swap_comm, Equiv.swap_apply_eq_iff]
    have hSTAB : L '' STAB (⊤ : SimpleGraph (Fin 3)) = STAB ⊤ := funCongrLeft_image_STAB e
    have h0 : (facetsThrough (STAB (⊤ : SimpleGraph (Fin 3))) (unitVec 0)).ncard = 3 := by
      rw [Set.ncard_def, isSimpleVertex_triangle_unitVec.2, Fintype.card_fin]
      rfl
    have hmap := encard_facetsThrough_image L.toAffineEquiv (STAB (⊤ : SimpleGraph (Fin 3)))
      (unitVec 0)
    rw [LinearEquiv.coe_toAffineEquiv] at hmap
    rw [hSTAB, hL] at hmap
    rw [Set.ncard_def, hmap, ← Set.ncard_def]
    exact h0
  rw [mem_stabVerts_triangle] at hx
  rcases hx.1 0 with h0 | h0 <;> rcases hx.1 1 with h1 | h1 <;> rcases hx.1 2 with h2 | h2
  · have hx0 : x = 0 := by ext i; fin_cases i <;> assumption
    rw [hx0, ncard_facetsThrough_STAB_zero, Fintype.card_fin]
  · have hx2 : x = unitVec 2 := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [hx2]; exact hunit 2
  · have hx1 : x = unitVec 1 := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [hx1]; exact hunit 1
  · linarith
  · have hx0 : x = unitVec 0 := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [hx0]; exact hunit 0
  · linarith
  · linarith
  · linarith

end FacetFiniteness

/-! ## Section 14: Corollary 16 — `2^{Ω(d²)}` linear classes of 2-level configurations -/

section Corollary16

/-- Reindexing of coordinate spaces preserves inner products. -/
private theorem funCongrLeft_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (x y : ι → ℚ) :
    (LinearEquiv.funCongrLeft ℚ ℚ e.symm x) ⬝ᵥ (LinearEquiv.funCongrLeft ℚ ℚ e.symm y) =
      x ⬝ᵥ y := by
  simp only [dotProduct, LinearEquiv.funCongrLeft_apply]
  exact Equiv.sum_comp e.symm fun i => x i * y i

/-- Reindexing coordinates transports 2-level configurations to 2-level configurations. -/
private theorem isTwoLevelConfig_relabel {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {A B : Set (ι → ℚ)} (h : IsTwoLevelConfig A B) :
    IsTwoLevelConfig (LinearEquiv.funCongrLeft ℚ ℚ e.symm '' A)
      (LinearEquiv.funCongrLeft ℚ ℚ e.symm '' B) := by
  let T : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  have hspan : ∀ S : Set (ι → ℚ), Submodule.span ℚ S = ⊤ → Submodule.span ℚ (T '' S) = ⊤ := by
    intro S hS
    have hmap : T '' S = T.toLinearMap '' S := rfl
    rw [hmap, ← Submodule.map_span, hS]
    rw [Submodule.map_top, LinearMap.range_eq_top]; exact T.surjective
  refine ⟨hspan A h.span_left, hspan B h.span_right, ?_, ?_⟩
  · ext a'
    obtain ⟨a, rfl⟩ := T.surjective a'
    constructor
    · rintro ⟨a₀, ha₀, h0⟩ b' ⟨b, hb, rfl⟩
      rw [← h0, funCongrLeft_dotProduct]
      exact h.dot_zeroOne ha₀ hb
    · intro ha'
      refine ⟨a, ?_, rfl⟩
      rw [h.left_eq]
      intro b hb
      have h1 := ha' (T b) ⟨b, hb, rfl⟩
      rwa [funCongrLeft_dotProduct] at h1
  · ext b'
    obtain ⟨b, rfl⟩ := T.surjective b'
    constructor
    · rintro ⟨b₀, hb₀, h0⟩ a' ⟨a, ha, rfl⟩
      rw [← h0, dotProduct_comm, funCongrLeft_dotProduct]
      exact h.dot_zeroOne ha hb₀
    · intro hb'
      refine ⟨b, ?_, rfl⟩
      rw [h.right_eq]
      intro a ha
      have h1 := hb' (T a) ⟨a, ha, rfl⟩
      rwa [funCongrLeft_dotProduct] at h1

/-- Reindexing coordinates preserves linear equivalence of configurations. -/
private theorem linEquivConfig_of_relabel {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {A₁ B₁ A₂ B₂ : Set (ι → ℚ)}
    (h : LinEquivConfig (LinearEquiv.funCongrLeft ℚ ℚ e.symm '' A₁)
      (LinearEquiv.funCongrLeft ℚ ℚ e.symm '' B₁)
      (LinearEquiv.funCongrLeft ℚ ℚ e.symm '' A₂)
      (LinearEquiv.funCongrLeft ℚ ℚ e.symm '' B₂)) :
    LinEquivConfig A₁ B₁ A₂ B₂ := by
  let T : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  obtain ⟨M, N, hNM, hA, hB⟩ := linEquivConfig_iff.mp h
  let M' : Matrix ι ι ℚ := M.submatrix e e
  let N' : Matrix ι ι ℚ := N.submatrix e e
  have hN'M' : N' * M' = 1 := by
    ext i j
    change ∑ k : ι, N (e i) (e k) * M (e k) (e j) = (1 : Matrix ι ι ℚ) i j
    rw [Equiv.sum_comp e fun k => N (e i) k * M k (e j)]
    have h1 := congrFun (congrFun hNM (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h1
  have hMmul : ∀ x : ι → ℚ, M' *ᵥ x = T.symm (M *ᵥ T x) := fun x => by
    funext i
    change ∑ j : ι, M (e i) (e j) * x j = ∑ k : κ, M (e i) k * x (e.symm k)
    rw [← Equiv.sum_comp e fun k => M (e i) k * x (e.symm k)]
    simp
  have hNmul : ∀ a : ι → ℚ, N'ᵀ *ᵥ a = T.symm (Nᵀ *ᵥ T a) := fun a => by
    funext i
    change ∑ j : ι, N (e j) (e i) * a j = ∑ k : κ, N k (e i) * a (e.symm k)
    rw [← Equiv.sum_comp e fun k => N k (e i) * a (e.symm k)]
    simp
  refine linEquivConfig_iff.mpr ⟨M', N', hN'M', ?_, ?_⟩
  · ext a
    constructor
    · intro ha
      have ha' : T a ∈ T '' A₂ := ⟨a, ha, rfl⟩
      rw [hA] at ha'
      obtain ⟨b', ⟨b, hb, rfl⟩, hbeq⟩ := ha'
      refine ⟨b, hb, ?_⟩
      have hbeq' : Nᵀ *ᵥ T b = T a := hbeq
      change N'ᵀ *ᵥ b = a
      rw [hNmul, hbeq']
      exact T.symm_apply_apply a
    · rintro ⟨b, hb, rfl⟩
      have hm : Nᵀ *ᵥ T b ∈ T '' A₂ := by
        rw [hA]
        exact ⟨T b, ⟨b, hb, rfl⟩, rfl⟩
      obtain ⟨c, hc, hceq⟩ := hm
      have hceq' : T c = Nᵀ *ᵥ T b := hceq
      change N'ᵀ *ᵥ b ∈ A₂
      rw [hNmul, ← hceq', T.symm_apply_apply]
      exact hc
  · ext b
    constructor
    · intro hb
      have hb' : T b ∈ T '' B₂ := ⟨b, hb, rfl⟩
      rw [hB] at hb'
      obtain ⟨a', ⟨a, ha, rfl⟩, haeq⟩ := hb'
      refine ⟨a, ha, ?_⟩
      have haeq' : M *ᵥ T a = T b := haeq
      change M' *ᵥ a = b
      rw [hMmul, haeq']
      exact T.symm_apply_apply b
    · rintro ⟨a, ha, rfl⟩
      have hm : M *ᵥ T a ∈ T '' B₂ := by
        rw [hB]
        exact ⟨T a, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨c, hc, hceq⟩ := hm
      have hceq' : T c = M *ᵥ T a := hceq
      change M' *ᵥ a ∈ B₂
      rw [hMmul, ← hceq', T.symm_apply_apply]
      exact hc

/-- **Corollary 16 in dimension `d + 1` (homogenized on `Fin d ⊕ Unit`).** For `d ≥ 17`,
homogenizing the maximal pairs of the polytopes from Theorem 15 yields at least
`2^{⌊d²/4⌋} / (2 · d!)` pairwise linearly inequivalent 2-level configurations in
`ℚ^{Fin d ⊕ Unit}`. -/
theorem exists_many_inequiv_twoLevelConfigs_homog (d : ℕ) (hd : 17 ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Set (Fin d ⊕ Unit → ℚ)),
      (∀ i, IsTwoLevelConfig (A i) (B i)) ∧
      (∀ i j, i ≠ j → ¬LinEquivConfig (A i) (B i) (A j) (B j)) ∧
      2 ^ (d ^ 2 / 4) ≤ 2 * d.factorial * Fintype.card I := by
  obtain ⟨I, hI, P, hP, hneq, hcard⟩ := theorem15 d hd
  choose H V hmax using fun i => (hP i).exists_maxPair
  refine ⟨I, hI, fun i => homogRows (H i), fun i => homogPts (V i), fun i => ?_,
    fun i j hij hle => ?_, hcard⟩
  · exact (hmax i).homog_isTwoLevelConfig (hP i).1
  · exact hneq i j hij (affEquivSet_of_linEquivConfig_homog (hmax i) (hP i).1
      (hmax j) (hP j).1 hle)

/-- **Corollary 16 in dimension `d + 1`.** For every `d ≥ 17` there are at least
`2^{⌊d²/4⌋} / (2 · d!)` pairwise linearly inequivalent 2-level `(d + 1)`-configurations. -/
theorem corollary16_succ (d : ℕ) (hd : 17 ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Set (Fin (d + 1) → ℚ)),
      (∀ i, IsTwoLevelConfig (A i) (B i)) ∧
      (∀ i j, i ≠ j → ¬LinEquivConfig (A i) (B i) (A j) (B j)) ∧
      2 ^ (d ^ 2 / 4) ≤ 2 * d.factorial * Fintype.card I := by
  obtain ⟨I, hI, A, B, hcfg, hneq, hcard⟩ := exists_many_inequiv_twoLevelConfigs_homog d hd
  let eUnit : Unit ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun () => rfl
      right_inv := fun i => Subsingleton.elim _ i }
  let e : Fin d ⊕ Unit ≃ Fin (d + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin d)) eUnit).trans finSumFinEquiv
  let T := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  refine ⟨I, hI, fun i => T '' A i, fun i => T '' B i,
    fun i => isTwoLevelConfig_relabel e (hcfg i), fun i j hij hle => ?_, hcard⟩
  exact hneq i j hij (linEquivConfig_of_relabel e hle)

/-- **Corollary 16 (lower bound on the number of 2-level configurations).** For every `d ≥ 18`
there are at least `2^{⌊(d-1)²/4⌋} / (2 · (d-1)!) = 2^{Ω(d²)}` pairwise linearly inequivalent
2-level `d`-configurations. -/
theorem corollary16 (d : ℕ) (hd : 18 ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Set (Fin d → ℚ)),
      (∀ i, IsTwoLevelConfig (A i) (B i)) ∧
      (∀ i j, i ≠ j → ¬LinEquivConfig (A i) (B i) (A j) (B j)) ∧
      2 ^ ((d - 1) ^ 2 / 4) ≤ 2 * (d - 1).factorial * Fintype.card I := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simpa using corollary16_succ k (by omega)

end Corollary16

end PNP.FMP18BipartiteStabLowerBoundCore
