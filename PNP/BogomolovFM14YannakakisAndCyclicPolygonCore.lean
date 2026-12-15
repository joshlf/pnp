/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BogomolovFM14GaleEvennessAndCyclicCore
import PNP.BB23PolyhedralCircuitsCore

/-!
# Rational Yannakakis Theorem, Hadamard Rank Bound, and 2D Reflection Extension (`Lemma 1–2`)

This module formalizes the polyhedral extended-formulation infrastructure and `d = 2` cyclic
polygon bound of Bogomolov, Fiorini, Maksimenko, and Pashkovich (*DCG* **53**(4):809–816, 2015,
`doi:10.1007/s00454-015-9682-1`, `arXiv:1401.8138v2`) strictly over `ℚ` / `ℤ` / `ℕ` with zero
external black boxes:

1. **Rational Polytope Extensions & Affine Invariance (`Section 1`):**
   - `RationalPolytopeExt P f` and `xcLe P b`, proving monotonicity and transport along affine
     equivalences `AffEquivSet P P'`.
2. **Inline Rational Yannakakis Factorization Theorem (`Section 2`):**
   - `slackMat v A b` and `HasNonnegFactRank M r` (`rk_+(M) ≤ r`).
   - Forward direction (`hasNonnegFactRank_of_ext`) via `linSys_farkas_affine_iff`.
   - Reverse direction (`xcLe_of_hasNonnegFactRank`) with zero-row pruning of `W` to guarantee
     boundedness (`IsBoundedRationalSet Q`), together with an explicit counterexample witness
     (`bfm14_e1_zero_col_unbounded_witness`) when zero rows are not pruned.
   - Column selection, nonnegative row scaling, disjoint column partitioning, and `Lemma 2`
     (`lemma2_hadamard_nnRank`: `rk_+(A ∘ B) ≤ rk_+(A) · rk_+(B)`).
3. **Constructive `d = 2` Reflection Relations & `Lemma 1` (`Section 3`):**
   - Proves `isGaleEven_dimTwo_iff` (the `n` facets `{1, n}` and `{i, i + 1}` of `P_n^2`).
   - Proves the odd reflection step `P_{[-k, k]}^2` from `P_{[0, k]}^2` (`dimTwo_odd_reflection_step`,
     handling `z₁ = 0` without division) and the sheared even reflection step `P_{[-k+1, k]}^2`
     from `P_{[1, k]}^2` (`dimTwo_even_reflection_step`, with `4 z₁ - 2 ≥ 2 > 0`).
   - Establishes `lemma1_cyclicPoly_dimTwo_xcLe`: `xc(P_n^2) ≤ 2 ⌊log₂(n - 1)⌋ + 2` for all
     `n ≥ 3`.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.BogomolovFM14YannakakisAndCyclicPolygonCore

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open PNP.Pashkovich14SymExtensionStructCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.BogomolovFM14GaleEvennessAndCyclicCore

/-! ## Section 1: Block-Vector Helpers, Rational Extensions, and Affine Invariance -/

section RationalExtensions

-- Left slice of a concatenated vector `Fin (a + b) → ℚ`.
private def vecLeft {a b : ℕ} (z : Fin (a + b) → ℚ) : Fin a → ℚ :=
  fun i => z (Fin.castAdd b i)

-- Right slice of a concatenated vector `Fin (a + b) → ℚ`.
private def vecRight {a b : ℕ} (z : Fin (a + b) → ℚ) : Fin b → ℚ :=
  fun j => z (Fin.natAdd a j)

-- Concatenation `Fin.append u v` of two rational vectors.
private def vecJoin {a b : ℕ} (u : Fin a → ℚ) (v : Fin b → ℚ) : Fin (a + b) → ℚ :=
  Fin.append u v

private theorem vecLeft_vecJoin {a b : ℕ} (u : Fin a → ℚ) (v : Fin b → ℚ) :
    vecLeft (vecJoin u v) = u := by
  ext i
  simp [vecLeft, vecJoin, Fin.append_left]

private theorem vecRight_vecJoin {a b : ℕ} (u : Fin a → ℚ) (v : Fin b → ℚ) :
    vecRight (vecJoin u v) = v := by
  ext j
  simp [vecRight, vecJoin, Fin.append_right]

private theorem vecJoin_vecLeft_vecRight {a b : ℕ} (z : Fin (a + b) → ℚ) :
    vecJoin (vecLeft z) (vecRight z) = z := by
  ext k
  by_cases hk : k.val < a
  · have hk_eq : Fin.castAdd b ⟨k.val, hk⟩ = k := Fin.ext rfl
    rw [← hk_eq, vecJoin, Fin.append_left]
    rfl
  · have hk_eq : Fin.natAdd a ⟨k.val - a, by omega⟩ = k := Fin.ext (by dsimp; omega)
    rw [← hk_eq, vecJoin, Fin.append_right]
    rfl

private theorem vecJoin_dotProduct {a b : ℕ} (u : Fin a → ℚ) (v : Fin b → ℚ)
    (z : Fin (a + b) → ℚ) :
    vecJoin u v ⬝ᵥ z = u ⬝ᵥ vecLeft z + v ⬝ᵥ vecRight z := by
  simp only [dotProduct, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [vecJoin, vecLeft, Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [vecJoin, vecRight, Fin.append_right]

/-- **Rational polytope extended formulation of `P ⊆ ℚ^d` of size `f`.** Consists of a bounded
rational polyhedron `Q = {y ∈ ℚ^{dimQ} | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le}` with `f`
inequality constraints and an affine map `y ↦ proj y + shift` mapping `Q` onto `P`. -/
structure RationalPolytopeExt {d : ℕ} (P : Set (Fin d → ℚ)) (f : ℕ) where
  -- Ambient dimension `d'` of the extended polyhedron `Q`.
  dimQ : ℕ
  -- Number of equality constraints defining the affine subspace.
  numEq : ℕ
  -- Equality constraint matrix `A_eq`.
  A_eq : Matrix (Fin numEq) (Fin dimQ) ℚ
  -- Equality right-hand side `b_eq`.
  b_eq : Fin numEq → ℚ
  -- Inequality constraint matrix `A_le` (`f` rows).
  A_le : Matrix (Fin f) (Fin dimQ) ℚ
  -- Inequality right-hand side `b_le`.
  b_le : Fin f → ℚ
  -- Boundedness of `Q` (so `Q` is a polytope).
  bounded : IsBoundedRationalSet {y : Fin dimQ → ℚ | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le}
  -- Linear part of the affine projection `ℚ^{dimQ} → ℚ^d`.
  proj : (Fin dimQ → ℚ) →ₗ[ℚ] (Fin d → ℚ)
  -- Constant translation vector of the affine projection.
  shift : Fin d → ℚ
  -- Projection onto `P`.
  proj_eq : (fun y => proj y + shift) ''
    {y : Fin dimQ → ℚ | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le} = P

/-- **The underlying extended polytope `Q ⊆ ℚ^{dimQ}` of a `RationalPolytopeExt`.** -/
def RationalPolytopeExt.poly {d f : ℕ} {P : Set (Fin d → ℚ)}
    (E : RationalPolytopeExt P f) : Set (Fin E.dimQ → ℚ) :=
  {y | E.A_eq *ᵥ y = E.b_eq ∧ E.A_le *ᵥ y ≤ E.b_le}

/-- **The `LinSys` packaging the equations and inequalities of `E`.** -/
def RationalPolytopeExt.linSys {d f : ℕ} {P : Set (Fin d → ℚ)}
    (E : RationalPolytopeExt P f) : LinSys E.numEq f E.dimQ :=
  ⟨E.A_eq, E.b_eq, E.A_le, E.b_le⟩

/-- **Membership in `E.linSys.poly` coincides with `E.poly`.** -/
theorem RationalPolytopeExt.linSys_poly_eq {d f : ℕ} {P : Set (Fin d → ℚ)}
    (E : RationalPolytopeExt P f) : E.linSys.poly = E.poly := by
  ext y
  rfl

/-- **Extension-complexity upper bound predicate `xc(P) ≤ b`: `P` admits a bounded rational
polytope extended formulation with `f ≤ b` inequality constraints.** -/
def xcLe {d : ℕ} (P : Set (Fin d → ℚ)) (b : ℕ) : Prop :=
  ∃ f ≤ b, Nonempty (RationalPolytopeExt P f)

/-- **Monotonicity of `xcLe` in the size bound `b`.** -/
theorem xcLe_mono {d b₁ b₂ : ℕ} {P : Set (Fin d → ℚ)} (h : xcLe P b₁) (hle : b₁ ≤ b₂) :
    xcLe P b₂ := by
  rcases h with ⟨f, hf, hE⟩
  exact ⟨f, le_trans hf hle, hE⟩

/-- **Every bounded rational H-polyhedron `{x | A *ᵥ x ≤ b}` has extension complexity at most
the number of rows `m`.** -/
theorem xcLe_of_hrep {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hbnd : IsBoundedRationalSet {x : Fin d → ℚ | A *ᵥ x ≤ b}) :
    xcLe {x : Fin d → ℚ | A *ᵥ x ≤ b} m := by
  refine ⟨m, le_rfl, ⟨{
    dimQ := d
    numEq := 0
    A_eq := 0
    b_eq := 0
    A_le := A
    b_le := b
    bounded := by
      convert hbnd using 1
      ext x
      simp
    proj := LinearMap.id
    shift := 0
    proj_eq := by
      ext x
      simp
  }⟩⟩

/-- **Transport of `xcLe` along an affine equivalence `AffEquivSet P P'`.** -/
theorem xcLe_of_affEquiv {d d' b : ℕ} {P : Set (Fin d → ℚ)} {P' : Set (Fin d' → ℚ)}
    (haff : AffEquivSet P P') (hxc : xcLe P b) : xcLe P' b := by
  rcases haff with ⟨μ, hμ⟩
  rcases hxc with ⟨f, hf, ⟨E⟩⟩
  refine ⟨f, hf, ⟨{
    dimQ := E.dimQ
    numEq := E.numEq
    A_eq := E.A_eq
    b_eq := E.b_eq
    A_le := E.A_le
    b_le := E.b_le
    bounded := E.bounded
    proj := μ.linear.toLinearMap.comp E.proj
    shift := μ E.shift
    proj_eq := by
      calc (fun y => (μ.linear.toLinearMap.comp E.proj) y + μ E.shift) ''
            {y : Fin E.dimQ → ℚ | E.A_eq *ᵥ y = E.b_eq ∧ E.A_le *ᵥ y ≤ E.b_le}
          = μ '' ((fun y => E.proj y + E.shift) ''
              {y : Fin E.dimQ → ℚ | E.A_eq *ᵥ y = E.b_eq ∧ E.A_le *ᵥ y ≤ E.b_le}) := by
            rw [Set.image_image]
            refine Set.image_congr fun y _ => ?_
            change μ.linear (E.proj y) + μ E.shift = μ (E.proj y + E.shift)
            have hmap := μ.map_vadd E.shift (E.proj y)
            simp only [vadd_eq_add, add_comm] at hmap ⊢
            exact hmap.symm
        _ = μ '' P := congrArg (Set.image μ) E.proj_eq
        _ = P' := hμ
  }⟩⟩

end RationalExtensions

/-! ## Section 2: Slack Matrices, Inline Yannakakis over `ℚ`, and `Lemma 2` (Hadamard) -/

section YannakakisAndHadamard

/-- **Slack matrix `M(i, j) = b_j - A_j ⬝ᵥ v_i` of points `v` relative to `A x ≤ b`.** -/
def slackMat {n m d : ℕ} (v : Fin n → Fin d → ℚ) (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) : Matrix (Fin n) (Fin m) ℚ :=
  Matrix.of fun i j => b j - A j ⬝ᵥ v i

/-- **Nonnegative factorization rank bound `rk_+(M) ≤ r` over `ℚ`: `M = F * W` with entrywise
nonnegative `F : ℚ^{n × r}` and `W : ℚ^{r × m}`.** -/
def HasNonnegFactRank {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℚ) (r : ℕ) : Prop :=
  ∃ (F : Matrix (Fin n) (Fin r) ℚ) (W : Matrix (Fin r) (Fin m) ℚ),
    (∀ i k, 0 ≤ F i k) ∧ (∀ k j, 0 ≤ W k j) ∧ F * W = M

/-- **Monotonicity of `HasNonnegFactRank` in the rank bound `r`.** -/
theorem hasNonnegFactRank_mono {n m r₁ r₂ : ℕ} {M : Matrix (Fin n) (Fin m) ℚ}
    (hle : r₁ ≤ r₂) (h : HasNonnegFactRank M r₁) : HasNonnegFactRank M r₂ := by
  rcases h with ⟨F, W, hF, hW, hFW⟩
  let F' : Matrix (Fin n) (Fin r₂) ℚ := Matrix.of fun i k =>
    if hk : k.val < r₁ then F i ⟨k.val, hk⟩ else 0
  let W' : Matrix (Fin r₂) (Fin m) ℚ := Matrix.of fun k j =>
    if hk : k.val < r₁ then W ⟨k.val, hk⟩ j else 0
  refine ⟨F', W', fun i k => ?_, fun k j => ?_, ?_⟩
  · dsimp only [F', Matrix.of_apply]
    split_ifs with hk
    · exact hF i ⟨k.val, hk⟩
    · exact le_rfl
  · dsimp only [W', Matrix.of_apply]
    split_ifs with hk
    · exact hW ⟨k.val, hk⟩ j
    · exact le_rfl
  · ext i j
    rw [← hFW]
    let term : Fin r₂ → ℚ := fun x => F' i x * W' x j
    change (∑ x : Fin r₂, term x) = ∑ k : Fin r₁, F i k * W k j
    have hsub : (Finset.univ.image (Fin.castLE hle) : Finset (Fin r₂)) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (g := Fin.castLE hle) (f := term)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [term, F', W', k.isLt]
    · intro k _ hk
      have hnot : ¬ k.val < r₁ := by
        intro hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [term, F', W', hnot]

/-- **Forward Yannakakis Theorem over `ℚ` (eliminating external citation `[6]`):**
if `P = {x | A *ᵥ x ≤ b}` is nonempty, every row of `(A, b)` is attained on `P`, `v i ∈ P` for
all `i`, and `P` has a bounded rational extension of size `f`, then `rk_+(slackMat v A b) ≤ f`. -/
theorem hasNonnegFactRank_of_ext {n m d f : ℕ} {P : Set (Fin d → ℚ)}
    (v : Fin n → Fin d → ℚ) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hP_eq : P = {x | A *ᵥ x ≤ b}) (hP_ne : P.Nonempty)
    (hv_mem : ∀ i : Fin n, v i ∈ P)
    (hatt : ∀ j : Fin m, ∃ x ∈ P, A j ⬝ᵥ x = b j)
    (E : RationalPolytopeExt P f) :
    HasNonnegFactRank (slackMat v A b) f := by
  classical
  have hQ_ne : E.linSys.poly.Nonempty := by
    rcases hP_ne with ⟨x₀, hx₀⟩
    rw [← E.proj_eq] at hx₀
    rcases hx₀ with ⟨y₀, hy₀, _⟩
    exact ⟨y₀, hy₀⟩
  let adjRow : Fin m → Fin E.dimQ → ℚ := fun j k => A j ⬝ᵥ E.proj (Pi.single k 1)
  have hadj_dot : ∀ (j : Fin m) (y : Fin E.dimQ → ℚ),
      A j ⬝ᵥ E.proj y = adjRow j ⬝ᵥ y := by
    intro j y
    have hy_sum : y = ∑ k : Fin E.dimQ, y k • Pi.single k (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hproj_y : E.proj y = ∑ k : Fin E.dimQ, y k • E.proj (Pi.single k 1) := by
      conv_lhs => rw [hy_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => LinearMap.map_smul E.proj (y k) _
    rw [hproj_y, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
  have hfarkas : ∀ j : Fin m, ∃ (u : Fin E.numEq → ℚ) (α : Fin f → ℚ),
      (∀ k, 0 ≤ α k) ∧ E.A_eqᵀ *ᵥ u + E.A_leᵀ *ᵥ α = adjRow j ∧
      u ⬝ᵥ E.b_eq + α ⬝ᵥ E.b_le = b j - A j ⬝ᵥ E.shift := by
    intro j
    have hvalid : ∀ y ∈ E.linSys.poly, adjRow j ⬝ᵥ y ≤ b j - A j ⬝ᵥ E.shift := by
      intro y hy
      have hx_mem : E.proj y + E.shift ∈ P := by
        have hx' : E.proj y + E.shift ∈
            (fun y => E.proj y + E.shift) ''
              {y : Fin E.dimQ → ℚ | E.A_eq *ᵥ y = E.b_eq ∧ E.A_le *ᵥ y ≤ E.b_le} :=
          ⟨y, hy, rfl⟩
        exact (Set.ext_iff.mp E.proj_eq _).mp hx'
      have hx_mem' : E.proj y + E.shift ∈ {x | A *ᵥ x ≤ b} :=
        (Set.ext_iff.mp hP_eq _).mp hx_mem
      have hrow := hx_mem' j
      change A j ⬝ᵥ (E.proj y + E.shift) ≤ b j at hrow
      rw [dotProduct_add, hadj_dot] at hrow
      linarith
    obtain ⟨u, α, hα_nn, hdual_eq, hdual_le⟩ :=
      (linSys_farkas_affine_iff E.linSys hQ_ne (adjRow j) (b j - A j ⬝ᵥ E.shift)).mp hvalid
    obtain ⟨x_j, hx_j, hx_att⟩ := hatt j
    rw [← E.proj_eq] at hx_j
    rcases hx_j with ⟨y_j, hy_j, hy_eq⟩
    have hslack0 : b j - A j ⬝ᵥ E.shift - adjRow j ⬝ᵥ y_j = 0 := by
      change E.proj y_j + E.shift = x_j at hy_eq
      have hdot_y : A j ⬝ᵥ E.proj y_j + A j ⬝ᵥ E.shift = b j := by
        rw [← dotProduct_add, hy_eq, hx_att]
      rw [← hadj_dot]
      linarith
    have hcomb : adjRow j ⬝ᵥ y_j = u ⬝ᵥ E.b_eq + α ⬝ᵥ (E.A_le *ᵥ y_j) := by
      rw [← hdual_eq, add_dotProduct, transpose_mulVec_dotProduct, transpose_mulVec_dotProduct]
      have hy1 : E.linSys.A *ᵥ y_j = E.b_eq := hy_j.1
      rw [hy1]
      rfl
    have hα_slack : 0 ≤ α ⬝ᵥ (E.b_le - E.A_le *ᵥ y_j) := by
      refine Finset.sum_nonneg fun k _ => ?_
      exact mul_nonneg (hα_nn k) (sub_nonneg.mpr (hy_j.2 k))
    have hdot_sub : α ⬝ᵥ (E.b_le - E.A_le *ᵥ y_j) = α ⬝ᵥ E.b_le - α ⬝ᵥ (E.A_le *ᵥ y_j) :=
      dotProduct_sub _ _ _
    have hdual_le' : u ⬝ᵥ E.b_eq + α ⬝ᵥ E.b_le ≤ b j - A j ⬝ᵥ E.shift := hdual_le
    have htight : u ⬝ᵥ E.b_eq + α ⬝ᵥ E.b_le = b j - A j ⬝ᵥ E.shift := by
      linarith only [hslack0, hcomb, hα_slack, hdot_sub, hdual_le']
    exact ⟨u, α, hα_nn, hdual_eq, htight⟩
  let uChoice : Fin m → Fin E.numEq → ℚ := fun j => Classical.choose (hfarkas j)
  let αChoice : Fin m → Fin f → ℚ := fun j => Classical.choose (Classical.choose_spec (hfarkas j))
  have hα_spec : ∀ j : Fin m, (∀ k, 0 ≤ αChoice j k) ∧
      E.A_eqᵀ *ᵥ uChoice j + E.A_leᵀ *ᵥ αChoice j = adjRow j ∧
      uChoice j ⬝ᵥ E.b_eq + αChoice j ⬝ᵥ E.b_le = b j - A j ⬝ᵥ E.shift :=
    fun j => Classical.choose_spec (Classical.choose_spec (hfarkas j))
  have hy_lift : ∀ i : Fin n, ∃ y ∈ E.poly, E.proj y + E.shift = v i := by
    intro i
    have hvi := hv_mem i
    rw [← E.proj_eq] at hvi
    exact hvi
  let yChoice : Fin n → Fin E.dimQ → ℚ := fun i => Classical.choose (hy_lift i)
  have hy_spec : ∀ i : Fin n, yChoice i ∈ E.poly ∧ E.proj (yChoice i) + E.shift = v i :=
    fun i => Classical.choose_spec (hy_lift i)
  let F : Matrix (Fin n) (Fin f) ℚ := Matrix.of fun i k => E.b_le k - (E.A_le *ᵥ yChoice i) k
  let W : Matrix (Fin f) (Fin m) ℚ := Matrix.of fun k j => αChoice j k
  refine ⟨F, W, fun i k => sub_nonneg.mpr ((hy_spec i).1.2 k), fun k j => (hα_spec j).1 k, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, F, W, Matrix.of_apply, slackMat]
  have hsum : (∑ k : Fin f, (E.b_le k - (E.A_le *ᵥ yChoice i) k) * αChoice j k) =
      αChoice j ⬝ᵥ E.b_le - (E.A_leᵀ *ᵥ αChoice j) ⬝ᵥ yChoice i := by
    rw [transpose_mulVec_dotProduct]
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have h1 : (E.A_eqᵀ *ᵥ uChoice j) ⬝ᵥ yChoice i = uChoice j ⬝ᵥ E.b_eq := by
    rw [transpose_mulVec_dotProduct, (hy_spec i).1.1]
  have h2 : (E.A_eqᵀ *ᵥ uChoice j + E.A_leᵀ *ᵥ αChoice j) ⬝ᵥ yChoice i = adjRow j ⬝ᵥ yChoice i := by
    rw [(hα_spec j).2.1]
  rw [add_dotProduct, h1] at h2
  have h3 : A j ⬝ᵥ v i = adjRow j ⬝ᵥ yChoice i + A j ⬝ᵥ E.shift := by
    rw [← (hy_spec i).2, dotProduct_add, hadj_dot]
  linarith [(hα_spec j).2.2]

/-- **Reverse Yannakakis Theorem over `ℚ` (with zero-row pruning of `W` ensuring boundedness):**
if `P = {x | A *ᵥ x ≤ b} = convexHull ℚ (Set.range v)` is bounded and `rk_+(slackMat v A b) ≤ r`,
then `xcLe P r`. -/
theorem xcLe_of_hasNonnegFactRank {n m d r : ℕ} {P : Set (Fin d → ℚ)}
    (v : Fin n → Fin d → ℚ) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hP_eq : P = {x | A *ᵥ x ≤ b})
    (hP_conv : P = convexHull ℚ (Set.range v))
    (hbnd : IsBoundedRationalSet P)
    (hfact : HasNonnegFactRank (slackMat v A b) r) :
    xcLe P r := by
  classical
  rcases hfact with ⟨F, W, hF_nn, hW_nn, hFW⟩
  let act : Finset (Fin r) := Finset.univ.filter fun k => ∃ j : Fin m, 0 < W k j
  let f : ℕ := act.card
  have hf_le : f ≤ r := by
    have hle := Finset.card_le_univ act
    simpa [f] using hle
  let e : Fin f ≃ act := (Finset.equivFin act).symm
  let A_eq : Matrix (Fin m) (Fin (d + f)) ℚ :=
    Matrix.of fun j => vecJoin (A j) (fun t => W (e t).1 j)
  let A_le : Matrix (Fin f) (Fin (d + f)) ℚ :=
    Matrix.of fun t => vecJoin 0 (-Pi.single t (1 : ℚ))
  let Q : Set (Fin (d + f) → ℚ) := {z | A_eq *ᵥ z = b ∧ A_le *ᵥ z ≤ 0}
  have hQ_iff : ∀ z : Fin (d + f) → ℚ, z ∈ Q ↔
      (∀ j : Fin m, A j ⬝ᵥ vecLeft z + (fun t => W (e t).1 j) ⬝ᵥ vecRight z = b j) ∧
      (∀ t : Fin f, 0 ≤ vecRight z t) := by
    intro z
    constructor
    · rintro ⟨heq, hle⟩
      refine ⟨fun j => ?_, fun t => ?_⟩
      · have hj := congrFun heq j
        change vecJoin (A j) (fun t => W (e t).1 j) ⬝ᵥ z = b j at hj
        rwa [vecJoin_dotProduct] at hj
      · have ht := hle t
        change vecJoin (0 : Fin d → ℚ) (-Pi.single t (1 : ℚ)) ⬝ᵥ z ≤ 0 at ht
        rw [vecJoin_dotProduct, zero_dotProduct, zero_add, neg_dotProduct,
          single_dotProduct, one_mul] at ht
        linarith
    · rintro ⟨heq, hle⟩
      refine ⟨funext fun j => ?_, fun t => ?_⟩
      · change vecJoin (A j) (fun t => W (e t).1 j) ⬝ᵥ z = b j
        rw [vecJoin_dotProduct]
        exact heq j
      · change vecJoin (0 : Fin d → ℚ) (-Pi.single t (1 : ℚ)) ⬝ᵥ z ≤ 0
        rw [vecJoin_dotProduct, zero_dotProduct, zero_add, neg_dotProduct,
          single_dotProduct, one_mul]
        linarith [hle t]
  let proj : (Fin (d + f) → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := vecLeft
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hproj_eq : (fun z => proj z + 0) '' Q = P := by
    ext x
    simp only [Set.mem_image, add_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hP_eq]
      intro j
      change A j ⬝ᵥ vecLeft z ≤ b j
      rcases (hQ_iff z).mp hz with ⟨heq, hnn⟩
      have hdot_nn : 0 ≤ (fun t => W (e t).1 j) ⬝ᵥ vecRight z :=
        Finset.sum_nonneg fun t _ => mul_nonneg (hW_nn (e t).1 j) (hnn t)
      linarith [heq j]
    · intro hx
      rw [hP_conv, convexHull_range_eq_exists_affineCombination] at hx
      rcases hx with ⟨s, μ, hμ_nn, hμ_sum, rfl⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum]
      let x₀ : Fin d → ℚ := ∑ i ∈ s, μ i • v i
      let y₀ : Fin f → ℚ := fun t => ∑ i ∈ s, μ i * F i (e t).1
      refine ⟨vecJoin x₀ y₀, (hQ_iff _).mpr ⟨fun j => ?_, fun t => ?_⟩, ?_⟩
      · rw [vecLeft_vecJoin, vecRight_vecJoin]
        have hx_dot : A j ⬝ᵥ x₀ = ∑ i ∈ s, μ i * (A j ⬝ᵥ v i) := by
          simp only [x₀, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        have hy_dot : (fun t => W (e t).1 j) ⬝ᵥ y₀ =
            ∑ i ∈ s, μ i * ∑ t : Fin f, F i (e t).1 * W (e t).1 j := by
          simp only [dotProduct, y₀, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_congr rfl fun t _ => by ring
        have hF_act : ∀ i : Fin n,
            ∑ t : Fin f, F i (e t).1 * W (e t).1 j = slackMat v A b i j := by
          intro i
          have hM := congrFun (congrFun hFW i) j
          simp only [Matrix.mul_apply, slackMat, Matrix.of_apply] at hM
          change _ = b j - A j ⬝ᵥ v i
          rw [← hM]
          have hsum_act : (∑ t : Fin f, F i (e t).1 * W (e t).1 j) =
              ∑ k ∈ act, F i k * W k j := by
            have hbij := Equiv.sum_comp e (fun a : act => F i a.1 * W a.1 j)
            rw [hbij]
            exact Finset.sum_coe_sort act (fun k => F i k * W k j)
          rw [hsum_act]
          refine Finset.sum_subset (Finset.subset_univ act) fun k _ hk => ?_
          have hW0 : W k j = 0 := by
            have hnot : ¬ ∃ j', 0 < W k j' := by
              intro h; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
            push Not at hnot
            exact le_antisymm (hnot j) (hW_nn k j)
          rw [hW0, mul_zero]
        rw [hx_dot, hy_dot]
        simp_rw [hF_act, slackMat, Matrix.of_apply]
        have hsum_eq : ∑ i ∈ s, μ i * (A j ⬝ᵥ v i) + ∑ i ∈ s, μ i * (b j - A j ⬝ᵥ v i) =
            ∑ i ∈ s, μ i * b j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_eq, ← Finset.sum_mul, hμ_sum, one_mul]
      · rw [vecRight_vecJoin]
        exact Finset.sum_nonneg fun i hi => mul_nonneg (hμ_nn i hi) (hF_nn i (e t).1)
      · change vecLeft (vecJoin x₀ y₀) = x₀
        exact vecLeft_vecJoin x₀ y₀
  have hQ_bdd : IsBoundedRationalSet Q := by
    rcases hbnd with ⟨BP, hBP⟩
    have hact_pos : ∀ t : Fin f, ∃ j : Fin m, 0 < W (e t).1 j := fun t =>
      (Finset.mem_filter.mp (e t).2).2
    let jWit : Fin f → Fin m := fun t => Classical.choose (hact_pos t)
    have hj_pos : ∀ t : Fin f, 0 < W (e t).1 (jWit t) :=
      fun t => Classical.choose_spec (hact_pos t)
    let yBnd : Fin f → ℚ := fun t =>
      (|b (jWit t)| + ∑ c : Fin d, |A (jWit t) c| * |BP|) / W (e t).1 (jWit t)
    let M : ℚ := max |BP| (∑ t : Fin f, |yBnd t|)
    refine ⟨M, fun z hz k => ?_⟩
    have hleft_mem : vecLeft z ∈ P := by
      rw [← hproj_eq]
      exact ⟨z, hz, add_zero _⟩
    by_cases hk : k.val < d
    · have hk_eq : z k = vecLeft z ⟨k.val, hk⟩ := rfl
      rw [hk_eq]
      exact le_trans (le_trans (hBP _ hleft_mem ⟨k.val, hk⟩) (le_abs_self BP)) (le_max_left _ _)
    · let t : Fin f := ⟨k.val - d, by omega⟩
      have hk_eq : z k = vecRight z t := congrArg z (Fin.ext (by dsimp [t]; omega))
      rw [hk_eq]
      rcases (hQ_iff z).mp hz with ⟨heq, hnn⟩
      have hjt := heq (jWit t)
      have hterm_le : W (e t).1 (jWit t) * vecRight z t ≤
          (fun s => W (e s).1 (jWit t)) ⬝ᵥ vecRight z := by
        refine Finset.single_le_sum (fun s _ => mul_nonneg (hW_nn (e s).1 (jWit t)) (hnn s))
          (Finset.mem_univ t)
      have hdot_le : |A (jWit t) ⬝ᵥ vecLeft z| ≤ ∑ c : Fin d, |A (jWit t) c| * |BP| := by
        calc |A (jWit t) ⬝ᵥ vecLeft z|
            ≤ ∑ c : Fin d, |A (jWit t) c * vecLeft z c| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ c : Fin d, |A (jWit t) c| * |vecLeft z c| :=
              Finset.sum_congr rfl fun c _ => abs_mul _ _
          _ ≤ ∑ c : Fin d, |A (jWit t) c| * |BP| :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
                (le_trans (hBP _ hleft_mem c) (le_abs_self BP)) (abs_nonneg _)
      have hnum_le : W (e t).1 (jWit t) * vecRight z t ≤
          |b (jWit t)| + ∑ c : Fin d, |A (jWit t) c| * |BP| := by
        have hb_le := le_abs_self (b (jWit t))
        have hneg_le := neg_le_abs (A (jWit t) ⬝ᵥ vecLeft z)
        linarith
      have hy_le : vecRight z t ≤ yBnd t :=
        (le_div_iff₀ (hj_pos t)).mpr (by rw [mul_comm]; exact hnum_le)
      have hy_abs : |vecRight z t| ≤ |yBnd t| := by
        rw [abs_of_nonneg (hnn t)]
        exact le_trans hy_le (le_abs_self _)
      have hsum_le : |yBnd t| ≤ ∑ s : Fin f, |yBnd s| :=
        Finset.single_le_sum (fun s _ => abs_nonneg (yBnd s)) (Finset.mem_univ t)
      exact le_trans hy_abs (le_trans hsum_le (le_max_right _ _))
  exact ⟨f, hf_le, ⟨{
    dimQ := d + f
    numEq := m
    A_eq := A_eq
    b_eq := b
    A_le := A_le
    b_le := 0
    bounded := hQ_bdd
    proj := proj
    shift := 0
    proj_eq := hproj_eq
  }⟩⟩

/-- **Witness showing why zero-row pruning in Reverse Yannakakis is mandatory:**
without dropping an identically zero row of `W`, `Q = {(x, y₀, y₁) | x + y₀ + 0·y₁ = 1, y ≥ 0}`
contains `(0, 1, t)` for every `t ≥ 0` and fails `IsBoundedRationalSet`. -/
theorem bfm14_e1_zero_col_unbounded_witness :
    let F : Matrix (Fin 1) (Fin 2) ℚ := !![1, 1]
    let W : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]
    let M : Matrix (Fin 1) (Fin 1) ℚ := !![1]
    let Q_unpruned : Set (Fin 3 → ℚ) :=
      {z | z 0 + z 1 + 0 * z 2 = 1 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2}
    (∀ i k, 0 ≤ F i k) ∧ (∀ k j, 0 ≤ W k j) ∧ F * W = M ∧
    (∀ t : ℚ, 0 ≤ t → ![0, 1, t] ∈ Q_unpruned) ∧
    ¬ IsBoundedRationalSet Q_unpruned := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k; fin_cases i; fin_cases k <;> norm_num
  · intro k j; fin_cases k <;> (fin_cases j; norm_num)
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  · intro t ht
    refine ⟨?_, by norm_num, ht⟩
    norm_num
  · rintro ⟨B, hB⟩
    have hmem := hB ![0, 1, |B| + 1] (by
      refine ⟨by norm_num, by norm_num, ?_⟩
      change (0 : ℚ) ≤ |B| + 1
      positivity) 2
    have h2 : (![0, 1, |B| + 1] : Fin 3 → ℚ) 2 = |B| + 1 := rfl
    rw [h2] at hmem
    have hle := le_abs_self B
    have hpos : (0 : ℚ) ≤ |B| + 1 := by positivity
    rw [abs_of_nonneg hpos] at hmem
    linarith

/-- **Column-selection invariance of `HasNonnegFactRank`:** if every column of `M'` equals
some column of `M`, then `rk_+(M') ≤ rk_+(M)`. -/
theorem hasNonnegFactRank_colSelect {n m m' r : ℕ}
    {M : Matrix (Fin n) (Fin m) ℚ} {M' : Matrix (Fin n) (Fin m') ℚ}
    (colMap : Fin m' → Fin m)
    (hcol : ∀ i j', M' i j' = M i (colMap j'))
    (h : HasNonnegFactRank M r) : HasNonnegFactRank M' r := by
  rcases h with ⟨F, W, hF, hW, hFW⟩
  let W' : Matrix (Fin r) (Fin m') ℚ := Matrix.of fun k j' => W k (colMap j')
  refine ⟨F, W', hF, fun k j' => hW k (colMap j'), ?_⟩
  ext i j'
  have h1 := congrFun (congrFun hFW i) (colMap j')
  simpa [Matrix.mul_apply, W', hcol i j'] using h1

/-- **Nonnegative row-scaling, zero-row insertion, and column selection preserve `HasNonnegFactRank`.** -/
theorem hasNonnegFactRank_rowScaleColSelect {n n' m m' r : ℕ}
    {M : Matrix (Fin n) (Fin m) ℚ} {M' : Matrix (Fin n') (Fin m') ℚ}
    (colMap : Fin m' → Fin m) (rowScale : Fin n' → ℚ)
    (hscale_nn : ∀ i', 0 ≤ rowScale i')
    (hmap : ∀ i', (∀ j', M' i' j' = 0) ∨ ∃ i : Fin n, ∀ j', M' i' j' = rowScale i' * M i (colMap j'))
    (h : HasNonnegFactRank M r) : HasNonnegFactRank M' r := by
  classical
  rcases h with ⟨F, W, hF, hW, hFW⟩
  let F' : Matrix (Fin n') (Fin r) ℚ := Matrix.of fun i' k =>
    if h0 : ∀ j', M' i' j' = 0 then 0
    else rowScale i' * F (Classical.choose ((hmap i').resolve_left h0)) k
  let W' : Matrix (Fin r) (Fin m') ℚ := Matrix.of fun k j' => W k (colMap j')
  refine ⟨F', W', fun i' k => ?_, fun k j' => hW k (colMap j'), ?_⟩
  · dsimp only [F', Matrix.of_apply]
    split_ifs with h0
    · exact le_rfl
    · exact mul_nonneg (hscale_nn i') (hF _ k)
  · ext i' j'
    simp only [Matrix.mul_apply, F', W', Matrix.of_apply]
    by_cases h0 : ∀ j'', M' i' j'' = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      let i := Classical.choose ((hmap i').resolve_left h0)
      have hi : ∀ j'', M' i' j'' = rowScale i' * M i (colMap j'') :=
        Classical.choose_spec ((hmap i').resolve_left h0)
      have hmul : (∑ k : Fin r, rowScale i' * F i k * W k (colMap j')) =
          rowScale i' * ∑ k : Fin r, F i k * W k (colMap j') := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hmul]
      have hFW_entry := congrFun (congrFun hFW i) (colMap j')
      simp only [Matrix.mul_apply] at hFW_entry
      rw [hFW_entry, ← hi j']

/-- **Disjoint column-partition additivity for `HasNonnegFactRank`:** if every column of `M`
appears in `M₁` (when `pred j = true`) or in `M₂` (when `pred j = false`), then
`rk_+(M) ≤ r₁ + r₂`. -/
theorem hasNonnegFactRank_colPartition {n m m₁ m₂ r₁ r₂ : ℕ}
    {M : Matrix (Fin n) (Fin m) ℚ}
    {M₁ : Matrix (Fin n) (Fin m₁) ℚ} {M₂ : Matrix (Fin n) (Fin m₂) ℚ}
    (pred : Fin m → Bool)
    (h1 : ∀ j : Fin m, pred j = true → ∃ j₁ : Fin m₁, ∀ i, M i j = M₁ i j₁)
    (h2 : ∀ j : Fin m, pred j = false → ∃ j₂ : Fin m₂, ∀ i, M i j = M₂ i j₂)
    (hf1 : HasNonnegFactRank M₁ r₁) (hf2 : HasNonnegFactRank M₂ r₂) :
    HasNonnegFactRank M (r₁ + r₂) := by
  classical
  rcases hf1 with ⟨F₁, W₁, hF₁, hW₁, hFW₁⟩
  rcases hf2 with ⟨F₂, W₂, hF₂, hW₂, hFW₂⟩
  let F : Matrix (Fin n) (Fin (r₁ + r₂)) ℚ := Matrix.of fun i => vecJoin (F₁ i) (F₂ i)
  let colW : Fin m → Fin (r₁ + r₂) → ℚ := fun j =>
    if hp : pred j = true then vecJoin (fun k => W₁ k (Classical.choose (h1 j hp))) 0
    else vecJoin 0 (fun k => W₂ k (Classical.choose (h2 j (Bool.eq_false_iff.mpr hp))))
  let W : Matrix (Fin (r₁ + r₂)) (Fin m) ℚ := Matrix.of fun k j => colW j k
  refine ⟨F, W, fun i k => ?_, fun k j => ?_, ?_⟩
  · dsimp only [F, Matrix.of_apply]
    by_cases hk : k.val < r₁
    · have hk_eq : k = Fin.castAdd r₂ ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hk_eq, vecJoin, Fin.append_left]
      exact hF₁ i ⟨k.val, hk⟩
    · have hk_eq : k = Fin.natAdd r₁ ⟨k.val - r₁, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq, vecJoin, Fin.append_right]
      exact hF₂ i ⟨k.val - r₁, by omega⟩
  · dsimp only [W, Matrix.of_apply, colW]
    split_ifs with hp
    · by_cases hk : k.val < r₁
      · have hk_eq : k = Fin.castAdd r₂ ⟨k.val, hk⟩ := Fin.ext rfl
        rw [hk_eq, vecJoin, Fin.append_left]
        exact hW₁ ⟨k.val, hk⟩ _
      · have hk_eq : k = Fin.natAdd r₁ ⟨k.val - r₁, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, vecJoin, Fin.append_right]
        exact le_rfl
    · by_cases hk : k.val < r₁
      · have hk_eq : k = Fin.castAdd r₂ ⟨k.val, hk⟩ := Fin.ext rfl
        rw [hk_eq, vecJoin, Fin.append_left]
        exact le_rfl
      · have hk_eq : k = Fin.natAdd r₁ ⟨k.val - r₁, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, vecJoin, Fin.append_right]
        exact hW₂ ⟨k.val - r₁, by omega⟩ _
  · ext i j
    change (∑ k : Fin (r₁ + r₂), vecJoin (F₁ i) (F₂ i) k * colW j k) = M i j
    change (vecJoin (F₁ i) (F₂ i) ⬝ᵥ colW j) = M i j
    rw [vecJoin_dotProduct]
    by_cases hp : pred j = true
    · have hcolW : colW j = vecJoin (fun k => W₁ k (Classical.choose (h1 j hp))) 0 := by
        simp [colW, hp]
      rw [hcolW, vecLeft_vecJoin, vecRight_vecJoin, dotProduct_zero, add_zero]
      have hj := congrFun (congrFun hFW₁ i) (Classical.choose (h1 j hp))
      have hcol := Classical.choose_spec (h1 j hp) i
      simpa [Matrix.mul_apply, dotProduct, hcol] using hj
    · have hcolW : colW j =
          vecJoin 0 (fun k => W₂ k (Classical.choose (h2 j (Bool.eq_false_iff.mpr hp)))) := by
        simp [colW, hp]
      rw [hcolW, vecLeft_vecJoin, vecRight_vecJoin, dotProduct_zero, zero_add]
      have hj := congrFun (congrFun hFW₂ i) (Classical.choose (h2 j (Bool.eq_false_iff.mpr hp)))
      have hcol := Classical.choose_spec (h2 j (Bool.eq_false_iff.mpr hp)) i
      simpa [Matrix.mul_apply, dotProduct, hcol] using hj

/-- **Entrywise (Hadamard) product `(A ∘ B)(i, j) = A(i, j) * B(i, j)`.** -/
def hadamard {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℚ) : Matrix (Fin n) (Fin m) ℚ :=
  Matrix.of fun i j => A i j * B i j

/-- **`Lemma 2` (Bogomolov–Fiorini–Maksimenko–Pashkovich):** for matrices `A, B` of the same
dimensions, `rk_+(A ∘ B) ≤ rk_+(A) · rk_+(B)`. -/
theorem lemma2_hadamard_nnRank {n m r s : ℕ}
    {A B : Matrix (Fin n) (Fin m) ℚ}
    (hA : HasNonnegFactRank A r) (hB : HasNonnegFactRank B s) :
    HasNonnegFactRank (hadamard A B) (r * s) := by
  rcases hA with ⟨F₁, W₁, hF₁, hW₁, hFW₁⟩
  rcases hB with ⟨F₂, W₂, hF₂, hW₂, hFW₂⟩
  let e : Fin r × Fin s ≃ Fin (r * s) := finProdFinEquiv
  let F : Matrix (Fin n) (Fin (r * s)) ℚ :=
    Matrix.of fun i k => F₁ i (e.symm k).1 * F₂ i (e.symm k).2
  let W : Matrix (Fin (r * s)) (Fin m) ℚ :=
    Matrix.of fun k j => W₁ (e.symm k).1 j * W₂ (e.symm k).2 j
  refine ⟨F, W, fun i k => mul_nonneg (hF₁ i _) (hF₂ i _),
    fun k j => mul_nonneg (hW₁ _ j) (hW₂ _ j), ?_⟩
  ext i j
  simp only [Matrix.mul_apply, F, W, hadamard, Matrix.of_apply]
  have hsum_pair : (∑ k : Fin (r * s),
      (F₁ i (e.symm k).1 * F₂ i (e.symm k).2) * (W₁ (e.symm k).1 j * W₂ (e.symm k).2 j)) =
      ∑ p : Fin r × Fin s, (F₁ i p.1 * W₁ p.1 j) * (F₂ i p.2 * W₂ p.2 j) := by
    rw [← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_pair, Fintype.sum_prod_type]
  have hfact : (∑ a : Fin r, ∑ b : Fin s, (F₁ i a * W₁ a j) * (F₂ i b * W₂ b j)) =
      (∑ a : Fin r, F₁ i a * W₁ a j) * (∑ b : Fin s, F₂ i b * W₂ b j) :=
    (Finset.sum_mul_sum _ _ _ _).symm
  rw [hfact]
  have h1 := congrFun (congrFun hFW₁ i) j
  have h2 := congrFun (congrFun hFW₂ i) j
  simp only [Matrix.mul_apply] at h1 h2
  rw [h1, h2]

end YannakakisAndHadamard

/-! ## Section 3: 2D Reflection Relations and `Lemma 1` -/

section DimTwoReflection

/-- **Exact classification of 2-element Gale-even sets on `[1, n]` (`n ≥ 3`):**
`S` is Gale-even iff `S = {1, n}` or `S = {i, i + 1}` for some `1 ≤ i ≤ n - 1`. -/
theorem isGaleEven_dimTwo_iff {n : ℕ} (hn : 3 ≤ n) (S : Finset ℤ) :
    IsGaleEven 1 n 2 S ↔
      S = {1, (n : ℤ)} ∨ ∃ i : ℤ, 1 ≤ i ∧ i + 1 ≤ n ∧ S = {i, i + 1} := by
  constructor
  · rintro ⟨hsub, hcard, hcond⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hne
    let y := S.max' hne
    have hx_mem : x ∈ S := Finset.min'_mem S hne
    have hy_mem : y ∈ S := Finset.max'_mem S hne
    have hxy : x < y := by
      by_contra hle
      have heq : x = y := le_antisymm (Finset.min'_le S y hy_mem) (not_lt.mp hle)
      have hS_sub : S ⊆ {x} := fun z hz => by
        rw [Finset.mem_singleton]
        exact le_antisymm (heq ▸ Finset.le_max' S z hz) (Finset.min'_le S z hz)
      have hcard_le := Finset.card_le_card hS_sub
      simp at hcard_le
      omega
    have hS_eq : S = {x, y} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hneither
        push Not at hneither
        have hxz : x < z := lt_of_le_of_ne (Finset.min'_le S z hz) hneither.1.symm
        have hzy : z < y := lt_of_le_of_ne (Finset.le_max' S z hz) hneither.2
        have h3 : ({x, z, y} : Finset ℤ) ⊆ S := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hx_mem
          · rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hz
            · rw [Finset.mem_singleton.mp hw]; exact hy_mem
        have hc3 : ({x, z, y} : Finset ℤ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hzy.ne]
          simp [hxz.ne, hxy.ne]
        have hle := Finset.card_le_card h3
        omega
      · rw [Finset.card_pair hxy.ne, hcard]
    have hx_icc := Finset.mem_Icc.mp (hsub hx_mem)
    have hy_icc := Finset.mem_Icc.mp (hsub hy_mem)
    by_cases hconsec : x + 1 = y
    · right; refine ⟨x, hx_icc.1, hconsec ▸ hy_icc.2, by rw [hS_eq, hconsec]⟩
    · have hgap : x + 1 < y := by omega
      have hx1_nmem : x + 1 ∉ S := by rw [hS_eq]; simp; omega
      have hx1_icc : x + 1 ∈ Finset.Icc (1 : ℤ) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      by_cases hx1 : x = 1
      · by_cases hyn : y = (n : ℤ)
        · left; rw [hS_eq, hx1, hyn]
        · have hy1_icc : y + 1 ∈ Finset.Icc (1 : ℤ) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hy1_nmem : y + 1 ∉ S := by rw [hS_eq]; simp; omega
          have hev := hcond (x + 1) hx1_icc (y + 1) hy1_icc (by omega) hx1_nmem hy1_nmem
          have hfil : S.filter (fun j => x + 1 ≤ j ∧ j ≤ y + 1) = {y} := by
            ext j; rw [hS_eq]; simp only [Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hj1, hj2⟩
              · omega
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, by omega, by omega⟩
          rw [hfil, Finset.card_singleton] at hev
          exact absurd hev (by decide)
      · have xm1_icc : x - 1 ∈ Finset.Icc (1 : ℤ) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have xm1_nmem : x - 1 ∉ S := by rw [hS_eq]; simp; omega
        have hev := hcond (x - 1) xm1_icc (x + 1) hx1_icc (by omega) xm1_nmem hx1_nmem
        have hfil : S.filter (fun j => x - 1 ≤ j ∧ j ≤ x + 1) = {x} := by
          ext j; rw [hS_eq]; simp only [Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hj1, hj2⟩
            · rfl
            · omega
          · rintro rfl; exact ⟨Or.inl rfl, by omega, by omega⟩
        rw [hfil, Finset.card_singleton] at hev
        exact absurd hev (by decide)
  · rintro (rfl | ⟨i, hi1, hin, rfl⟩)
    · refine ⟨fun j hj => ?_, Finset.card_pair (by omega), fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1 hn2 => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hℓ₁_icc := Finset.mem_Icc.mp hℓ₁
        have hℓ₂_icc := Finset.mem_Icc.mp hℓ₂
        have h1 : 1 ∉ ({1, (n : ℤ)} : Finset ℤ) → False := fun h => h (by simp)
        have hn1' : ℓ₁ ≠ 1 ∧ ℓ₁ ≠ (n : ℤ) := by simpa using hn1
        have hn2' : ℓ₂ ≠ 1 ∧ ℓ₂ ≠ (n : ℤ) := by simpa using hn2
        have hfil : (({1, (n : ℤ)} : Finset ℤ).filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro (rfl | rfl) <;> omega
        rw [hfil, Finset.card_empty]
        exact ⟨0, rfl⟩
    · refine ⟨fun j hj => ?_, Finset.card_pair (by omega), fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1 hn2 => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hn1' : ℓ₁ ≠ i ∧ ℓ₁ ≠ i + 1 := by simpa using hn1
        have hn2' : ℓ₂ ≠ i ∧ ℓ₂ ≠ i + 1 := by simpa using hn2
        by_cases hmid : ℓ₁ < i ∧ i + 1 < ℓ₂
        · have hfil : (({i, i + 1} : Finset ℤ).filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) = {i, i + 1} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨h, _⟩; exact h
            · rintro (rfl | rfl) <;> exact ⟨by simp, by omega, by omega⟩
          rw [hfil, Finset.card_pair (by omega)]
          exact even_two
        · have hfil : (({i, i + 1} : Finset ℤ).filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) <;> omega
          rw [hfil, Finset.card_empty]
          exact ⟨0, rfl⟩

/-- **Every 2-dimensional cyclic polytope `P_n^2` (`n ≥ 3`) has at most `n` Gale-even facets.** -/
theorem galeSets_dimTwo_card_le {n : ℕ} (hn : 3 ≤ n) : (galeSets 1 n 2).card ≤ n := by
  let S₀ : Finset (Finset ℤ) :=
    insert {1, (n : ℤ)} ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).image fun i => {i, i + 1})
  have hsub : galeSets 1 n 2 ⊆ S₀ := by
    intro S hS
    rcases (isGaleEven_dimTwo_iff hn S).mp (mem_galeSets_iff.mp hS) with rfl | ⟨i, hi1, hin, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, by omega⟩, rfl⟩)
  have hcard : S₀.card ≤ n := by
    calc S₀.card
        ≤ ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).image fun i => ({i, i + 1} : Finset ℤ)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).card + 1 := by
          gcongr; exact Finset.card_image_le
      _ = n := by rw [Int.card_Icc]; omega
  exact le_trans (Finset.card_le_card hsub) hcard

/-- **Any interval cyclic polytope `cyclicPolyIcc a b d` with `a ≤ b` and `d < (b - a + 1).toNat`
has `xcLe (cyclicPolyIcc a b d) (galeSets a b d).card`.** -/
theorem cyclicPolyIcc_xcLe_galeSets_card {a b : ℤ} {d : ℕ} (hab : a ≤ b)
    (hd : d < (b - a + 1).toNat) :
    xcLe (cyclicPolyIcc a b d) (galeSets a b d).card := by
  classical
  let L : List (Finset ℤ) := (galeSets a b d).toList
  let m : ℕ := L.length
  have hm_eq : m = (galeSets a b d).card := Finset.length_toList _
  let A : Matrix (Fin m) (Fin d) ℚ := Matrix.of fun i => polyCoeffsVec d (galePoly a b L[i])
  let rhs : Fin m → ℚ := fun i => (galePoly a b L[i]).coeff 0
  have hset : {x : Fin d → ℚ | A *ᵥ x ≤ rhs} = cyclicPolyIcc a b d := by
    rw [cyclicPolyIcc_eq_galePolyhedron hab hd]
    ext x
    simp only [Set.mem_ofPred_eq, galePolyhedron]
    constructor
    · intro h S hS
      rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hS) with ⟨i, hi, rfl⟩
      have hi_le := h ⟨i, hi⟩
      change A ⟨i, hi⟩ ⬝ᵥ x ≤ rhs ⟨i, hi⟩ at hi_le
      dsimp only [A, Matrix.of_apply, rhs] at hi_le
      exact (zero_le_polyEvalVec_iff _ x).mpr hi_le
    · intro h i
      change A i ⬝ᵥ x ≤ rhs i
      dsimp only [A, Matrix.of_apply, rhs]
      exact (zero_le_polyEvalVec_iff _ x).mp (h L[i.val] (Finset.mem_toList.mp (List.getElem_mem _)))
  have hbnd : IsBoundedRationalSet {x : Fin d → ℚ | A *ᵥ x ≤ rhs} := by
    rw [hset]; exact cyclicPolyIcc_bounded a b d
  have hxc := xcLe_of_hrep A rhs hbnd
  rw [hset, hm_eq] at hxc
  exact hxc

/-- **Direct Gale H-rep upper bound `xc(P_n^2) ≤ n` for all `n ≥ 3` (covering `[BFM14-E3]` base cases
`n = 3..6`).** -/
theorem cyclicPoly_dimTwo_xcLe_n {n : ℕ} (hn : 3 ≤ n) : xcLe (cyclicPoly n 2) n := by
  have h1 := cyclicPolyIcc_xcLe_galeSets_card (a := 1) (b := (n : ℤ)) (d := 2) (by omega) (by omega)
  exact xcLe_mono h1 (galeSets_dimTwo_card_le hn)

/-- **Points in `cyclicPolyIcc 0 k 2` satisfy `0 ≤ z 0` and `z 0 = 0 → z = 0` (`[BFM14-E2]`
zero-guard preventing division by zero at `z₁ = 0`).** -/
theorem cyclicPolyIcc_zero_first_coord {k : ℕ} {z : Fin 2 → ℚ}
    (hz : z ∈ cyclicPolyIcc 0 k 2) :
    0 ≤ z 0 ∧ (z 0 = 0 → z = 0) := by
  classical
  rw [cyclicPolyIcc, Finset.convexHull_eq] at hz
  rcases hz with ⟨w, hw_nn, hw_sum, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
  have hv_nn : ∀ v ∈ cyclicVertsIcc 0 k 2, 0 ≤ v 0 := by
    intro v hv
    simp only [cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hv
    rcases hv with ⟨i, hi, rfl⟩
    simp only [momentPt, Fin.val_zero, zero_add, pow_one]
    exact_mod_cast hi.1
  have hv_zero : ∀ v ∈ cyclicVertsIcc 0 k 2, v 0 = 0 → v = 0 := by
    intro v hv hv0
    simp only [cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hv
    rcases hv with ⟨i, _, rfl⟩
    simp only [momentPt, Fin.val_zero, zero_add, pow_one] at hv0
    have hi0 : i = 0 := Int.cast_eq_zero.mp hv0
    subst hi0
    ext c
    simp [momentPt]
  have hz0_nn : 0 ≤ (∑ v ∈ cyclicVertsIcc 0 k 2, w v • v) 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun v hv => mul_nonneg (hw_nn v hv) (hv_nn v hv)
  refine ⟨hz0_nn, fun hz0 => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz0
  have hall0 : ∀ v ∈ cyclicVertsIcc 0 k 2, w v • v = 0 := by
    intro v hv
    by_cases hv0 : v 0 = 0
    · rw [hv_zero v hv hv0, smul_zero]
    · have hprod0 : w v * v 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
          mul_nonneg (hw_nn u hu) (hv_nn u hu)).mp hz0 v hv
      have hw0 : w v = 0 := (mul_eq_zero.mp hprod0).resolve_right hv0
      rw [hw0, zero_smul]
  exact Finset.sum_eq_zero hall0

-- Standard basis vector over `ℚ` indexed by `Fin k` using `Nat` equality (diamond-free).
private def stdBasis (k : ℕ) (j : Fin k) : Fin k → ℚ :=
  fun i => if i.val = j.val then 1 else 0

-- Bound `|L y c + s c|` via the basis weights and uniform bound `hy` on `y`.
private theorem abs_linearMap_add_shift_le {k d : ℕ}
    (L : (Fin k → ℚ) →ₗ[ℚ] (Fin d → ℚ)) (s : Fin d → ℚ) (c : Fin d)
    (y : Fin k → ℚ) (B : ℚ) (hy : ∀ j, |y j| ≤ B) :
    |L y c + s c| ≤ (∑ j : Fin k, |L (stdBasis k j) c| * |B|) + |s c| := by
  have hy_sum : y = ∑ j : Fin k, y j • stdBasis k j := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis]
    rw [Finset.sum_eq_single i
      (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  have hLy : L y = ∑ j : Fin k, y j • L (stdBasis k j) := by
    conv_lhs => rw [hy_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => LinearMap.map_smul L (y j) _
  have hdot : |L y c| ≤ ∑ j : Fin k, |L (stdBasis k j) c| * |B| := by
    rw [hLy, Finset.sum_apply]
    calc |∑ j : Fin k, (y j • L (stdBasis k j)) c|
        ≤ ∑ j : Fin k, |(y j • L (stdBasis k j)) c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin k, |L (stdBasis k j) c| * |y j| :=
          Finset.sum_congr rfl fun j _ => by
            simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_comm]
      _ ≤ ∑ j : Fin k, |L (stdBasis k j) c| * |B| :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (le_trans (hy j) (le_abs_self B)) (abs_nonneg _)
  exact le_trans (abs_add_le (L y c) (s c)) (add_le_add hdot le_rfl)

/-- **Odd Reflection Step (`Lemma 1`, `[5]` inlined, `[BFM14-E2]`):**
for every `k ≥ 1`, `xcLe (cyclicPolyIcc 0 k 2) f → xcLe (cyclicPolyIcc (-k) k 2) (f + 2)`. -/
theorem dimTwo_odd_reflection_step {k f : ℕ} (hk : 1 ≤ k)
    (hxc : xcLe (cyclicPolyIcc 0 k 2) f) :
    xcLe (cyclicPolyIcc (-k) k 2) (f + 2) := by
  classical
  rcases hxc with ⟨f₀, hf₀, ⟨E⟩⟩
  let rowA_le : Fin (f₀ + 2) → Fin (E.dimQ + 1) → ℚ := fun r =>
    if h : r.val < f₀ then vecJoin (E.A_le ⟨r.val, h⟩) 0
    else if r.val = f₀ then vecJoin (-fun j => E.proj (stdBasis E.dimQ j) 0) (fun _ => -1)
    else vecJoin (-fun j => E.proj (stdBasis E.dimQ j) 0) (fun _ => 1)
  let A_le' : Matrix (Fin (f₀ + 2)) (Fin (E.dimQ + 1)) ℚ := Matrix.of rowA_le
  let b_le' : Fin (f₀ + 2) → ℚ := fun r =>
    if h : r.val < f₀ then E.b_le ⟨r.val, h⟩
    else if r.val = f₀ then E.shift 0
    else E.shift 0
  let rowA_eq : Fin E.numEq → Fin (E.dimQ + 1) → ℚ := fun r => vecJoin (E.A_eq r) 0
  let A_eq' : Matrix (Fin E.numEq) (Fin (E.dimQ + 1)) ℚ := Matrix.of rowA_eq
  let proj' : (Fin (E.dimQ + 1) → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun z => ![vecRight z 0, E.proj (vecLeft z) 1]
      map_add' := fun a b => by
        have hL : vecLeft (a + b) = vecLeft a + vecLeft b := rfl
        ext c; fin_cases c
        · simp [vecRight]
        · simp [hL, map_add]
      map_smul' := fun c a => by
        have hL : vecLeft (c • a) = c • vecLeft a := rfl
        ext i; fin_cases i
        · simp [vecRight, smul_eq_mul]
        · simp [hL, map_smul, smul_eq_mul] }
  let shift' : Fin 2 → ℚ := ![0, E.shift 1]
  let Q' : Set (Fin (E.dimQ + 1) → ℚ) := {z | A_eq' *ᵥ z = E.b_eq ∧ A_le' *ᵥ z ≤ b_le'}
  have hproj_dot0 : ∀ y : Fin E.dimQ → ℚ,
      (fun j => E.proj (stdBasis E.dimQ j) 0) ⬝ᵥ y = E.proj y 0 := by
    intro y
    have hy_sum : y = ∑ j : Fin E.dimQ, y j • stdBasis E.dimQ j := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis]
      rw [Finset.sum_eq_single i
        (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    conv_rhs => rw [hy_sum, map_sum, Finset.sum_apply]
    simp only [dotProduct, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hQ'_iff : ∀ z : Fin (E.dimQ + 1) → ℚ, z ∈ Q' ↔
      vecLeft z ∈ E.poly ∧
      -(E.proj (vecLeft z) 0 + E.shift 0) ≤ vecRight z 0 ∧
      vecRight z 0 ≤ E.proj (vecLeft z) 0 + E.shift 0 := by
    intro z
    constructor
    · rintro ⟨heq, hle⟩
      refine ⟨⟨funext fun r => ?_, fun r => ?_⟩, ?_, ?_⟩
      · have hr := congrFun heq r
        change rowA_eq r ⬝ᵥ z = E.b_eq r at hr
        dsimp only [rowA_eq] at hr
        rwa [vecJoin_dotProduct, zero_dotProduct, add_zero] at hr
      · have hr := hle ⟨r.val, by omega⟩
        change rowA_le ⟨r.val, by omega⟩ ⬝ᵥ z ≤ b_le' ⟨r.val, by omega⟩ at hr
        simp only [rowA_le, b_le', r.isLt, ↓reduceDIte] at hr
        rwa [vecJoin_dotProduct, zero_dotProduct, add_zero] at hr
      · have hr := hle ⟨f₀, by omega⟩
        change rowA_le ⟨f₀, by omega⟩ ⬝ᵥ z ≤ b_le' ⟨f₀, by omega⟩ at hr
        have hnot : ¬ (f₀ < f₀) := Nat.lt_irrefl f₀
        simp only [rowA_le, b_le', hnot, ↓reduceDIte, ↓reduceIte] at hr
        rw [vecJoin_dotProduct, neg_dotProduct, hproj_dot0] at hr
        have h1 : (fun _ : Fin 1 => (-1 : ℚ)) ⬝ᵥ vecRight z = -vecRight z 0 := by
          simp [dotProduct]
        rw [h1] at hr
        linarith only [hr]
      · have hr := hle ⟨f₀ + 1, by omega⟩
        change rowA_le ⟨f₀ + 1, by omega⟩ ⬝ᵥ z ≤ b_le' ⟨f₀ + 1, by omega⟩ at hr
        have hnot1 : ¬ (f₀ + 1 < f₀) := by omega
        have hnot2 : ¬ (f₀ + 1 = f₀) := by omega
        simp only [rowA_le, b_le', hnot1, hnot2, ↓reduceDIte, ↓reduceIte] at hr
        rw [vecJoin_dotProduct, neg_dotProduct, hproj_dot0] at hr
        have h1 : (fun _ : Fin 1 => (1 : ℚ)) ⬝ᵥ vecRight z = vecRight z 0 := by
          simp [dotProduct]
        rw [h1] at hr
        linarith only [hr]
    · rintro ⟨hy, hlo, hhi⟩
      refine ⟨funext fun r => ?_, fun r => ?_⟩
      · change rowA_eq r ⬝ᵥ z = E.b_eq r
        dsimp only [rowA_eq]
        rw [vecJoin_dotProduct, zero_dotProduct, add_zero]
        exact congrFun hy.1 r
      · change rowA_le r ⬝ᵥ z ≤ b_le' r
        dsimp only [rowA_le, b_le']
        split_ifs with h1 h2
        · rw [vecJoin_dotProduct, zero_dotProduct, add_zero]
          exact hy.2 ⟨r.val, h1⟩
        · rw [vecJoin_dotProduct, neg_dotProduct, hproj_dot0]
          have hdot : (fun _ : Fin 1 => (-1 : ℚ)) ⬝ᵥ vecRight z = -vecRight z 0 := by
            simp [dotProduct]
          rw [hdot]
          linarith only [hlo]
        · rw [vecJoin_dotProduct, neg_dotProduct, hproj_dot0]
          have hdot : (fun _ : Fin 1 => (1 : ℚ)) ⬝ᵥ vecRight z = vecRight z 0 := by
            simp [dotProduct]
          rw [hdot]
          linarith only [hhi]
  have hQ'_bdd : IsBoundedRationalSet Q' := by
    rcases E.bounded with ⟨B, hB⟩
    let Bz : ℚ := (∑ j : Fin E.dimQ, |E.proj (stdBasis E.dimQ j) 0| * |B|) + |E.shift 0|
    let M : ℚ := max |B| Bz
    refine ⟨M, fun z hz j => ?_⟩
    rcases (hQ'_iff z).mp hz with ⟨hy, hlo, hhi⟩
    by_cases hj : j.val < E.dimQ
    · have hj_eq : z j = vecLeft z ⟨j.val, hj⟩ := rfl
      rw [hj_eq]
      exact le_trans (le_trans (hB _ hy ⟨j.val, hj⟩) (le_abs_self B)) (le_max_left _ _)
    · have hj0 : j = Fin.natAdd E.dimQ 0 := Fin.ext (by dsimp; omega)
      rw [hj0]
      change |vecRight z 0| ≤ M
      have habs_z1 : |E.proj (vecLeft z) 0 + E.shift 0| ≤ Bz :=
        abs_linearMap_add_shift_le E.proj E.shift 0 (vecLeft z) B (hB _ hy)
      have hB_abs : |vecRight z 0| ≤ |E.proj (vecLeft z) 0 + E.shift 0| :=
        abs_le.mpr ⟨le_trans (neg_le_neg (le_abs_self _)) hlo, le_trans hhi (le_abs_self _)⟩
      exact le_trans (le_trans hB_abs habs_z1) (le_max_right _ _)
  have hQ'_conv : Convex ℚ Q' := by
    intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
    rcases (hQ'_iff a).mp ha with ⟨ha_poly, ha_lo, ha_hi⟩
    rcases (hQ'_iff b).mp hb with ⟨hb_poly, hb_lo, hb_hi⟩
    refine (hQ'_iff _).mpr ⟨?_, ?_, ?_⟩
    · have hlin_conv : Convex ℚ E.poly := by
        rw [← E.linSys_poly_eq]
        exact E.linSys.poly_convex
      exact hlin_conv ha_poly hb_poly ht₁ ht₂ hsum
    · have h1 : vecLeft (t₁ • a + t₂ • b) = t₁ • vecLeft a + t₂ • vecLeft b := rfl
      have h2 : vecRight (t₁ • a + t₂ • b) 0 = t₁ * vecRight a 0 + t₂ * vecRight b 0 := rfl
      rw [h1, h2, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      calc -(t₁ * E.proj (vecLeft a) 0 + t₂ * E.proj (vecLeft b) 0 + E.shift 0)
          = t₁ * (-(E.proj (vecLeft a) 0 + E.shift 0)) +
            t₂ * (-(E.proj (vecLeft b) 0 + E.shift 0)) := by
              conv_lhs => rw [show E.shift 0 = (t₁ + t₂) * E.shift 0 by rw [hsum, one_mul]]
              ring
        _ ≤ t₁ * vecRight a 0 + t₂ * vecRight b 0 :=
            add_le_add (mul_le_mul_of_nonneg_left ha_lo ht₁) (mul_le_mul_of_nonneg_left hb_lo ht₂)
    · have h1 : vecLeft (t₁ • a + t₂ • b) = t₁ • vecLeft a + t₂ • vecLeft b := rfl
      have h2 : vecRight (t₁ • a + t₂ • b) 0 = t₁ * vecRight a 0 + t₂ * vecRight b 0 := rfl
      rw [h1, h2, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      calc t₁ * vecRight a 0 + t₂ * vecRight b 0
          ≤ t₁ * (E.proj (vecLeft a) 0 + E.shift 0) +
            t₂ * (E.proj (vecLeft b) 0 + E.shift 0) :=
            add_le_add (mul_le_mul_of_nonneg_left ha_hi ht₁) (mul_le_mul_of_nonneg_left hb_hi ht₂)
        _ = t₁ * E.proj (vecLeft a) 0 + t₂ * E.proj (vecLeft b) 0 + E.shift 0 := by
              conv_rhs => rw [show E.shift 0 = (t₁ + t₂) * E.shift 0 by rw [hsum, one_mul]]
              ring
  have hproj_eq : (fun z => proj' z + shift') '' Q' = cyclicPolyIcc (-k) k 2 := by
    apply Set.eq_of_subset_of_subset
    · rintro x ⟨z, hz, rfl⟩
      rcases (hQ'_iff z).mp hz with ⟨hy, hlo, hhi⟩
      let w : Fin 2 → ℚ := E.proj (vecLeft z) + E.shift
      have hw_mem : w ∈ cyclicPolyIcc 0 k 2 :=
        (Set.ext_iff.mp E.proj_eq _).mp ⟨vecLeft z, hy, rfl⟩
      obtain ⟨hw0_nn, hw0_zero⟩ := cyclicPolyIcc_zero_first_coord hw_mem
      have hpx : proj' z + shift' = ![vecRight z 0, w 1] := by
        ext c; fin_cases c
        · simp [proj', shift']
        · simp [proj', shift', w]
      change proj' z + shift' ∈ cyclicPolyIcc (-k) k 2
      rw [hpx]
      by_cases hz1 : w 0 = 0
      · have hw_zero : w = 0 := hw0_zero hz1
        have hw0_def : w 0 = E.proj (vecLeft z) 0 + E.shift 0 := rfl
        have hx1 : vecRight z 0 = 0 := by linarith only [hz1, hw0_def, hlo, hhi]
        have hx2 : w 1 = 0 := by simp [hw_zero]
        have heq0 : (![vecRight z 0, w 1] : Fin 2 → ℚ) = momentPt 2 ((0 : ℤ) : ℚ) := by
          ext c; fin_cases c <;> simp [hx1, hx2, momentPt]
        rw [heq0]
        exact momentPt_mem_cyclicPolyIcc (by omega) (by omega) 2
      · have hw0_pos : 0 < w 0 := lt_of_le_of_ne hw0_nn (Ne.symm hz1)
        let α : ℚ := (w 0 + vecRight z 0) / (2 * w 0)
        have hα0 : 0 ≤ α := div_nonneg (by linarith [show w 0 = E.proj (vecLeft z) 0 + E.shift 0 from rfl])
          (by linarith)
        have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr
          (by linarith [show w 0 = E.proj (vecLeft z) 0 + E.shift 0 from rfl])
        have hw_in : w ∈ cyclicPolyIcc (-k) k 2 := by
          refine convexHull_mono (fun v hv => ?_) hw_mem
          simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hv ⊢
          rcases hv with ⟨i, hi, rfl⟩
          exact ⟨i, ⟨by omega, hi.2⟩, rfl⟩
        let w_refl : Fin 2 → ℚ := ![-w 0, w 1]
        have hw_refl_in : w_refl ∈ cyclicPolyIcc (-k) k 2 := by
          let reflMap : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
            { toFun := fun u => ![-u 0, u 1]
              map_add' := fun a b => by
                ext c; fin_cases c
                · simp; ring
                · simp
              map_smul' := fun r a => by ext c; fin_cases c <;> simp [smul_eq_mul] }
          have hsub_v : reflMap '' (cyclicVertsIcc 0 k 2 : Set (Fin 2 → ℚ)) ⊆
              (cyclicVertsIcc (-k) k 2 : Set (Fin 2 → ℚ)) := by
            rintro _ ⟨u, hu, rfl⟩
            simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hu ⊢
            rcases hu with ⟨i, hi, rfl⟩
            refine ⟨-i, ⟨by omega, by omega⟩, ?_⟩
            ext c; fin_cases c <;> simp [reflMap, momentPt]
          have himg : w_refl ∈ reflMap '' cyclicPolyIcc 0 k 2 := ⟨w, hw_mem, by
            ext c; fin_cases c <;> rfl⟩
          rw [cyclicPolyIcc, LinearMap.image_convexHull] at himg
          exact convexHull_mono hsub_v himg
        have hcomb : α • w + (1 - α) • w_refl = ![vecRight z 0, w 1] := by
          have hden_ne : 2 * w 0 ≠ 0 := ne_of_gt (by linarith only [hw0_pos])
          have hnum : α * (2 * w 0) = w 0 + vecRight z 0 := div_mul_cancel₀ _ hden_ne
          ext c; fin_cases c
          · change α * w 0 + (1 - α) * (-w 0) = vecRight z 0
            apply mul_right_cancel₀ hden_ne
            calc (α * w 0 + (1 - α) * (-w 0)) * (2 * w 0)
                = (α * (2 * w 0)) * (2 * w 0) - w 0 * (2 * w 0) := by ring
              _ = (w 0 + vecRight z 0) * (2 * w 0) - w 0 * (2 * w 0) := by rw [hnum]
              _ = vecRight z 0 * (2 * w 0) := by ring
          · change α * w 1 + (1 - α) * w 1 = w 1
            ring
        rw [← hcomb]
        exact convex_convexHull ℚ _ hw_in hw_refl_in hα0 (sub_nonneg.mpr hα1) (by ring)
    · rw [cyclicPolyIcc]
      apply convexHull_min
      · rintro _ hv
        simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hv
        rcases hv with ⟨i, hi, rfl⟩
        have h_abs_mem : momentPt 2 (|(i : ℚ)|) ∈ cyclicPolyIcc 0 k 2 := by
          by_cases hi0 : 0 ≤ i
          · rw [abs_of_nonneg (by exact_mod_cast hi0)]
            exact momentPt_mem_cyclicPolyIcc hi0 hi.2 2
          · have hneg : (i : ℚ) ≤ 0 := by exact_mod_cast (by omega : i ≤ 0)
            rw [abs_of_nonpos hneg]
            exact_mod_cast momentPt_mem_cyclicPolyIcc (by omega) (by omega) 2
        rw [← E.proj_eq] at h_abs_mem
        rcases h_abs_mem with ⟨y, hy, hy_eq⟩
        refine ⟨vecJoin y (fun _ => (i : ℚ)),
          (hQ'_iff _).mpr ⟨by rw [vecLeft_vecJoin]; exact hy, ?_, ?_⟩, ?_⟩
        · rw [vecLeft_vecJoin, vecRight_vecJoin]
          have h0 := congrFun hy_eq 0
          simp only [Pi.add_apply, momentPt, Fin.val_zero, zero_add, pow_one] at h0
          rw [h0]
          exact neg_abs_le _
        · rw [vecLeft_vecJoin, vecRight_vecJoin]
          have h0 := congrFun hy_eq 0
          simp only [Pi.add_apply, momentPt, Fin.val_zero, zero_add, pow_one] at h0
          rw [h0]
          exact le_abs_self _
        · have h1 := congrFun hy_eq 1
          simp only [Pi.add_apply, momentPt, Fin.val_one, Nat.reduceAdd] at h1
          ext c; fin_cases c
          · simp [proj', shift', vecRight_vecJoin, momentPt]
          · simp [proj', shift', vecLeft_vecJoin, momentPt, h1]
      · have haff_conv : Convex ℚ ((fun z => proj' z + shift') '' Q') := by
          let Φ : (Fin (E.dimQ + 1) → ℚ) →ᵃ[ℚ] (Fin 2 → ℚ) :=
            { toFun := fun z => proj' z + shift'
              linear := proj'
              map_vadd' := fun p v => by simp [vadd_eq_add]; abel }
          change Convex ℚ (Φ '' Q')
          exact hQ'_conv.affine_image Φ
        exact haff_conv
  exact ⟨f₀ + 2, by omega, ⟨{
    dimQ := E.dimQ + 1
    numEq := E.numEq
    A_eq := A_eq'
    b_eq := E.b_eq
    A_le := A_le'
    b_le := b_le'
    bounded := hQ'_bdd
    proj := proj'
    shift := shift'
    proj_eq := hproj_eq
  }⟩⟩

/-- **Points in `cyclicPolyIcc 1 k 2` satisfy `1 ≤ z 0` (`[BFM14-E2]` guard
guaranteeing `4 z₁ - 2 ≥ 2 > 0`).** -/
theorem cyclicPolyIcc_one_first_coord_ge_one {k : ℕ} {z : Fin 2 → ℚ}
    (hz : z ∈ cyclicPolyIcc 1 k 2) : 1 ≤ z 0 := by
  have hle : ∀ v ∈ (cyclicVertsIcc 1 k 2 : Set (Fin 2 → ℚ)), 1 ≤ v 0 := by
    intro v hv
    simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hv
    rcases hv with ⟨i, hi, rfl⟩
    simp only [momentPt, Fin.val_zero, zero_add, pow_one]
    exact_mod_cast hi.1
  have h1 := le_dot_of_mem_convexHull (c := Pi.single 0 1) (R := 1) (fun v hv => by
    simpa [dotProduct_single] using hle v hv) hz
  simpa [dotProduct_single] using h1

/-- **Even Sheared-Reflection Step (`Lemma 1`, `[5]` inlined, `[BFM14-E2]`):**
for every `k ≥ 1`, `xcLe (cyclicPolyIcc 1 k 2) f → xcLe (cyclicPolyIcc (-k + 1) k 2) (f + 2)`. -/
theorem dimTwo_even_reflection_step {k f : ℕ} (_hk : 1 ≤ k)
    (hxc : xcLe (cyclicPolyIcc 1 k 2) f) :
    xcLe (cyclicPolyIcc (-k + 1) k 2) (f + 2) := by
  classical
  rcases hxc with ⟨f₀, hf₀, ⟨E⟩⟩
  let p0 : Fin E.dimQ → ℚ := fun j => E.proj (stdBasis E.dimQ j) 0
  let p1 : Fin E.dimQ → ℚ := fun j => E.proj (stdBasis E.dimQ j) 1
  let rowA_eq : Fin (E.numEq + 1) → Fin (E.dimQ + 2) → ℚ := fun r =>
    if h : r.val < E.numEq then vecJoin (E.A_eq ⟨r.val, h⟩) 0
    else vecJoin (p1 - p0) ![1, -1]
  let A_eq' : Matrix (Fin (E.numEq + 1)) (Fin (E.dimQ + 2)) ℚ := Matrix.of rowA_eq
  let b_eq' : Fin (E.numEq + 1) → ℚ := fun r =>
    if h : r.val < E.numEq then E.b_eq ⟨r.val, h⟩
    else E.shift 0 - E.shift 1
  let rowA_le : Fin (f₀ + 2) → Fin (E.dimQ + 2) → ℚ := fun r =>
    if h : r.val < f₀ then vecJoin (E.A_le ⟨r.val, h⟩) 0
    else if r.val = f₀ then vecJoin (fun j => (-3 : ℚ) * p0 j + p1 j) ![-1, -1]
    else vecJoin (-p0 - p1) ![1, 1]
  let A_le' : Matrix (Fin (f₀ + 2)) (Fin (E.dimQ + 2)) ℚ := Matrix.of rowA_le
  let b_le' : Fin (f₀ + 2) → ℚ := fun r =>
    if h : r.val < f₀ then E.b_le ⟨r.val, h⟩
    else if r.val = f₀ then -2 + 3 * E.shift 0 - E.shift 1
    else E.shift 0 + E.shift 1
  let proj' : (Fin (E.dimQ + 2) → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := vecRight
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Q' : Set (Fin (E.dimQ + 2) → ℚ) := {z | A_eq' *ᵥ z = b_eq' ∧ A_le' *ᵥ z ≤ b_le'}
  have hp_dot : ∀ (c : Fin 2) (y : Fin E.dimQ → ℚ),
      (fun j => E.proj (stdBasis E.dimQ j) c) ⬝ᵥ y = E.proj y c := by
    intro c y
    have hy_sum : y = ∑ j : Fin E.dimQ, y j • stdBasis E.dimQ j := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis]
      rw [Finset.sum_eq_single i
        (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    conv_rhs => rw [hy_sum, map_sum, Finset.sum_apply]
    simp only [dotProduct, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hQ'_iff : ∀ z : Fin (E.dimQ + 2) → ℚ, z ∈ Q' ↔
      vecLeft z ∈ E.poly ∧
      (E.proj (vecLeft z) 1 + E.shift 1) - (E.proj (vecLeft z) 0 + E.shift 0) =
        vecRight z 1 - vecRight z 0 ∧
      2 - 3 * (E.proj (vecLeft z) 0 + E.shift 0) + (E.proj (vecLeft z) 1 + E.shift 1) ≤
        vecRight z 0 + vecRight z 1 ∧
      vecRight z 0 + vecRight z 1 ≤
        (E.proj (vecLeft z) 0 + E.shift 0) + (E.proj (vecLeft z) 1 + E.shift 1) := by
    intro z
    have hdot_x : (![1, (-1 : ℚ)] : Fin 2 → ℚ) ⬝ᵥ vecRight z = vecRight z 0 - vecRight z 1 := by
      simp [dotProduct, Fin.sum_univ_two]; ring
    have hdot_m : (![-1, (-1 : ℚ)] : Fin 2 → ℚ) ⬝ᵥ vecRight z = -(vecRight z 0 + vecRight z 1) := by
      simp [dotProduct, Fin.sum_univ_two]; ring
    have hdot_p : (![1, (1 : ℚ)] : Fin 2 → ℚ) ⬝ᵥ vecRight z = vecRight z 0 + vecRight z 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hdot_lin : (fun j => (-3 : ℚ) * p0 j + p1 j) ⬝ᵥ vecLeft z =
        (-3 : ℚ) * (p0 ⬝ᵥ vecLeft z) + p1 ⬝ᵥ vecLeft z := by
      simp only [dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    constructor
    · rintro ⟨heq, hle⟩
      refine ⟨⟨funext fun r => ?_, fun r => ?_⟩, ?_, ?_, ?_⟩
      · have hr := congrFun heq ⟨r.val, by omega⟩
        change rowA_eq ⟨r.val, by omega⟩ ⬝ᵥ z = b_eq' ⟨r.val, by omega⟩ at hr
        simp only [rowA_eq, b_eq', r.isLt, ↓reduceDIte] at hr
        rwa [vecJoin_dotProduct, zero_dotProduct, add_zero] at hr
      · have hr := hle ⟨r.val, by omega⟩
        change rowA_le ⟨r.val, by omega⟩ ⬝ᵥ z ≤ b_le' ⟨r.val, by omega⟩ at hr
        simp only [rowA_le, b_le', r.isLt, ↓reduceDIte] at hr
        rwa [vecJoin_dotProduct, zero_dotProduct, add_zero] at hr
      · have hr := congrFun heq ⟨E.numEq, by omega⟩
        change rowA_eq ⟨E.numEq, by omega⟩ ⬝ᵥ z = b_eq' ⟨E.numEq, by omega⟩ at hr
        have hnot : ¬ (E.numEq < E.numEq) := Nat.lt_irrefl _
        simp only [rowA_eq, b_eq', hnot, ↓reduceDIte] at hr
        rw [vecJoin_dotProduct, sub_dotProduct, hp_dot 1, hp_dot 0, hdot_x] at hr
        linarith only [hr]
      · have hr := hle ⟨f₀, by omega⟩
        change rowA_le ⟨f₀, by omega⟩ ⬝ᵥ z ≤ b_le' ⟨f₀, by omega⟩ at hr
        have hnot : ¬ (f₀ < f₀) := Nat.lt_irrefl _
        simp only [rowA_le, b_le', hnot, ↓reduceDIte, ↓reduceIte] at hr
        rw [vecJoin_dotProduct, hdot_lin, hp_dot 0, hp_dot 1, hdot_m] at hr
        linarith only [hr]
      · have hr := hle ⟨f₀ + 1, by omega⟩
        change rowA_le ⟨f₀ + 1, by omega⟩ ⬝ᵥ z ≤ b_le' ⟨f₀ + 1, by omega⟩ at hr
        have hnot1 : ¬ (f₀ + 1 < f₀) := by omega
        have hnot2 : ¬ (f₀ + 1 = f₀) := by omega
        simp only [rowA_le, b_le', hnot1, hnot2, ↓reduceDIte, ↓reduceIte] at hr
        rw [vecJoin_dotProduct, sub_dotProduct, neg_dotProduct, hp_dot 0, hp_dot 1, hdot_p] at hr
        linarith only [hr]
    · rintro ⟨hy, heq_diff, hlo, hhi⟩
      refine ⟨funext fun r => ?_, fun r => ?_⟩
      · change rowA_eq r ⬝ᵥ z = b_eq' r
        dsimp only [rowA_eq, b_eq']
        split_ifs with hr
        · rw [vecJoin_dotProduct, zero_dotProduct, add_zero]
          exact congrFun hy.1 ⟨r.val, hr⟩
        · rw [vecJoin_dotProduct, sub_dotProduct, hp_dot 1, hp_dot 0, hdot_x]
          linarith only [heq_diff]
      · change rowA_le r ⬝ᵥ z ≤ b_le' r
        dsimp only [rowA_le, b_le']
        split_ifs with h1 h2
        · rw [vecJoin_dotProduct, zero_dotProduct, add_zero]
          exact hy.2 ⟨r.val, h1⟩
        · rw [vecJoin_dotProduct, hdot_lin, hp_dot 0, hp_dot 1, hdot_m]
          linarith only [hlo]
        · rw [vecJoin_dotProduct, sub_dotProduct, neg_dotProduct, hp_dot 0, hp_dot 1, hdot_p]
          linarith only [hhi]
  have hQ'_bdd : IsBoundedRationalSet Q' := by
    rcases E.bounded with ⟨B, hB⟩
    let Bz0 : ℚ := (∑ c : Fin E.dimQ, |p0 c| * |B|) + |E.shift 0|
    let Bz1 : ℚ := (∑ c : Fin E.dimQ, |p1 c| * |B|) + |E.shift 1|
    let Bx : ℚ := 3 * Bz0 + 2 * Bz1 + 2
    let M : ℚ := max |B| Bx
    refine ⟨M, fun z hz j => ?_⟩
    rcases (hQ'_iff z).mp hz with ⟨hy, heq_diff, hlo, hhi⟩
    by_cases hj : j.val < E.dimQ
    · have hj_eq : z j = vecLeft z ⟨j.val, hj⟩ := rfl
      rw [hj_eq]
      exact le_trans (le_trans (hB _ hy ⟨j.val, hj⟩) (le_abs_self B)) (le_max_left _ _)
    · have hp_le0 : |E.proj (vecLeft z) 0 + E.shift 0| ≤ Bz0 :=
        abs_linearMap_add_shift_le E.proj E.shift 0 (vecLeft z) B (hB _ hy)
      have hp_le1 : |E.proj (vecLeft z) 1 + E.shift 1| ≤ Bz1 :=
        abs_linearMap_add_shift_le E.proj E.shift 1 (vecLeft z) B (hB _ hy)
      have hz0_abs := abs_le.mp hp_le0
      have hz1_abs := abs_le.mp hp_le1
      have hBx : 3 * Bz0 + 2 * Bz1 + 2 = Bx := rfl
      have hj_cases : j.val - E.dimQ = 0 ∨ j.val - E.dimQ = 1 := by omega
      rcases hj_cases with h0 | h1
      · have hj_eq : z j = vecRight z 0 := congrArg z (Fin.ext (by dsimp [vecRight]; omega))
        rw [hj_eq]
        have hbd0 : |vecRight z 0| ≤ Bx := abs_le.mpr
          ⟨by linarith only [heq_diff, hlo, hhi, hz0_abs.1, hz0_abs.2, hz1_abs.1, hz1_abs.2, hBx],
           by linarith only [heq_diff, hlo, hhi, hz0_abs.1, hz0_abs.2, hz1_abs.1, hz1_abs.2, hBx]⟩
        exact le_trans hbd0 (le_max_right _ _)
      · have hj_eq : z j = vecRight z 1 := congrArg z (Fin.ext (by dsimp [vecRight]; omega))
        rw [hj_eq]
        have hbd1 : |vecRight z 1| ≤ Bx := abs_le.mpr
          ⟨by linarith only [heq_diff, hlo, hhi, hz0_abs.1, hz0_abs.2, hz1_abs.1, hz1_abs.2, hBx],
           by linarith only [heq_diff, hlo, hhi, hz0_abs.1, hz0_abs.2, hz1_abs.1, hz1_abs.2, hBx]⟩
        exact le_trans hbd1 (le_max_right _ _)
  have hQ'_conv : Convex ℚ Q' := by
    intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
    rcases (hQ'_iff a).mp ha with ⟨ha_poly, ha_eq, ha_lo, ha_hi⟩
    rcases (hQ'_iff b).mp hb with ⟨hb_poly, hb_eq, hb_lo, hb_hi⟩
    refine (hQ'_iff _).mpr ⟨?_, ?_, ?_, ?_⟩
    · have hlin_conv : Convex ℚ E.poly := by
        rw [← E.linSys_poly_eq]
        exact E.linSys.poly_convex
      exact hlin_conv ha_poly hb_poly ht₁ ht₂ hsum
    · have hL : vecLeft (t₁ • a + t₂ • b) = t₁ • vecLeft a + t₂ • vecLeft b := rfl
      have hR0 : vecRight (t₁ • a + t₂ • b) 0 = t₁ * vecRight a 0 + t₂ * vecRight b 0 := rfl
      have hR1 : vecRight (t₁ • a + t₂ • b) 1 = t₁ * vecRight a 1 + t₂ * vecRight b 1 := rfl
      rw [hL, hR0, hR1, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      calc (t₁ * E.proj (vecLeft a) 1 + t₂ * E.proj (vecLeft b) 1 + E.shift 1) -
            (t₁ * E.proj (vecLeft a) 0 + t₂ * E.proj (vecLeft b) 0 + E.shift 0)
          = t₁ * ((E.proj (vecLeft a) 1 + E.shift 1) - (E.proj (vecLeft a) 0 + E.shift 0)) +
            t₂ * ((E.proj (vecLeft b) 1 + E.shift 1) - (E.proj (vecLeft b) 0 + E.shift 0)) := by
              conv_lhs =>
                rw [show E.shift 0 = (t₁ + t₂) * E.shift 0 by rw [hsum, one_mul],
                  show E.shift 1 = (t₁ + t₂) * E.shift 1 by rw [hsum, one_mul]]
              ring
        _ = t₁ * (vecRight a 1 - vecRight a 0) + t₂ * (vecRight b 1 - vecRight b 0) := by
              rw [ha_eq, hb_eq]
        _ = (t₁ * vecRight a 1 + t₂ * vecRight b 1) - (t₁ * vecRight a 0 + t₂ * vecRight b 0) := by
              ring
    · have hL : vecLeft (t₁ • a + t₂ • b) = t₁ • vecLeft a + t₂ • vecLeft b := rfl
      have hR0 : vecRight (t₁ • a + t₂ • b) 0 = t₁ * vecRight a 0 + t₂ * vecRight b 0 := rfl
      have hR1 : vecRight (t₁ • a + t₂ • b) 1 = t₁ * vecRight a 1 + t₂ * vecRight b 1 := rfl
      rw [hL, hR0, hR1, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      calc 2 - 3 * (t₁ * E.proj (vecLeft a) 0 + t₂ * E.proj (vecLeft b) 0 + E.shift 0) +
            (t₁ * E.proj (vecLeft a) 1 + t₂ * E.proj (vecLeft b) 1 + E.shift 1)
          = t₁ * (2 - 3 * (E.proj (vecLeft a) 0 + E.shift 0) +
              (E.proj (vecLeft a) 1 + E.shift 1)) +
            t₂ * (2 - 3 * (E.proj (vecLeft b) 0 + E.shift 0) +
              (E.proj (vecLeft b) 1 + E.shift 1)) := by
              conv_lhs =>
                rw [show (2 : ℚ) = (t₁ + t₂) * 2 by rw [hsum, one_mul],
                  show E.shift 0 = (t₁ + t₂) * E.shift 0 by rw [hsum, one_mul],
                  show E.shift 1 = (t₁ + t₂) * E.shift 1 by rw [hsum, one_mul]]
              ring
        _ ≤ t₁ * (vecRight a 0 + vecRight a 1) + t₂ * (vecRight b 0 + vecRight b 1) :=
            add_le_add (mul_le_mul_of_nonneg_left ha_lo ht₁) (mul_le_mul_of_nonneg_left hb_lo ht₂)
        _ = (t₁ * vecRight a 0 + t₂ * vecRight b 0) + (t₁ * vecRight a 1 + t₂ * vecRight b 1) := by
            ring
    · have hL : vecLeft (t₁ • a + t₂ • b) = t₁ • vecLeft a + t₂ • vecLeft b := rfl
      have hR0 : vecRight (t₁ • a + t₂ • b) 0 = t₁ * vecRight a 0 + t₂ * vecRight b 0 := rfl
      have hR1 : vecRight (t₁ • a + t₂ • b) 1 = t₁ * vecRight a 1 + t₂ * vecRight b 1 := rfl
      rw [hL, hR0, hR1, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      calc (t₁ * vecRight a 0 + t₂ * vecRight b 0) + (t₁ * vecRight a 1 + t₂ * vecRight b 1)
          = t₁ * (vecRight a 0 + vecRight a 1) + t₂ * (vecRight b 0 + vecRight b 1) := by ring
        _ ≤ t₁ * ((E.proj (vecLeft a) 0 + E.shift 0) + (E.proj (vecLeft a) 1 + E.shift 1)) +
            t₂ * ((E.proj (vecLeft b) 0 + E.shift 0) + (E.proj (vecLeft b) 1 + E.shift 1)) :=
            add_le_add (mul_le_mul_of_nonneg_left ha_hi ht₁) (mul_le_mul_of_nonneg_left hb_hi ht₂)
        _ = (t₁ * E.proj (vecLeft a) 0 + t₂ * E.proj (vecLeft b) 0 + E.shift 0) +
            (t₁ * E.proj (vecLeft a) 1 + t₂ * E.proj (vecLeft b) 1 + E.shift 1) := by
              conv_rhs =>
                rw [show E.shift 0 = (t₁ + t₂) * E.shift 0 by rw [hsum, one_mul],
                  show E.shift 1 = (t₁ + t₂) * E.shift 1 by rw [hsum, one_mul]]
              ring
  have hproj_eq : (fun z => proj' z + 0) '' Q' = cyclicPolyIcc (-k + 1) k 2 := by
    apply Set.eq_of_subset_of_subset
    · rintro x ⟨z, hz, rfl⟩
      rcases (hQ'_iff z).mp hz with ⟨hy, heq_diff, hlo, hhi⟩
      let w : Fin 2 → ℚ := E.proj (vecLeft z) + E.shift
      have hw_mem : w ∈ cyclicPolyIcc 1 k 2 :=
        (Set.ext_iff.mp E.proj_eq _).mp ⟨vecLeft z, hy, rfl⟩
      have hw0_ge1 : 1 ≤ w 0 := cyclicPolyIcc_one_first_coord_ge_one hw_mem
      have hdenom_pos : 0 < 4 * w 0 - 2 := by linarith
      let α : ℚ := (vecRight z 0 + vecRight z 1 - (2 - 3 * w 0 + w 1)) / (4 * w 0 - 2)
      have hw0_def : w 0 = E.proj (vecLeft z) 0 + E.shift 0 := rfl
      have hw1_def : w 1 = E.proj (vecLeft z) 1 + E.shift 1 := rfl
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hdenom_pos)
      have hα1 : α ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith)
      have hw_in : w ∈ cyclicPolyIcc (-k + 1) k 2 := by
        refine convexHull_mono (fun v hv => ?_) hw_mem
        simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hv ⊢
        rcases hv with ⟨i, hi, rfl⟩
        exact ⟨i, ⟨by omega, hi.2⟩, rfl⟩
      let w_sheared : Fin 2 → ℚ := ![1 - w 0, w 1 - 2 * w 0 + 1]
      have hw_sheared_in : w_sheared ∈ cyclicPolyIcc (-k + 1) k 2 := by
        let shearMap : (Fin 2 → ℚ) →ᵃ[ℚ] (Fin 2 → ℚ) :=
          { toFun := fun u => ![1 - u 0, u 1 - 2 * u 0 + 1]
            linear :=
              { toFun := fun u => ![-u 0, u 1 - 2 * u 0]
                map_add' := fun a b => by
                  ext c; fin_cases c
                  · simp; ring
                  · simp; ring
                map_smul' := fun r a => by
                  ext c; fin_cases c
                  · simp [smul_eq_mul]
                  · simp [smul_eq_mul]; ring }
            map_vadd' := fun p v => by
              ext c; fin_cases c
              · simp [vadd_eq_add]; ring
              · simp [vadd_eq_add]; ring }
        have hsub_v : shearMap '' (cyclicVertsIcc 1 k 2 : Set (Fin 2 → ℚ)) ⊆
            (cyclicVertsIcc (-k + 1) k 2 : Set (Fin 2 → ℚ)) := by
          rintro _ ⟨u, hu, rfl⟩
          simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hu ⊢
          rcases hu with ⟨i, hi, rfl⟩
          refine ⟨1 - i, ⟨by omega, by omega⟩, ?_⟩
          ext c; fin_cases c
          · dsimp [shearMap, momentPt]; push_cast; ring
          · dsimp [shearMap, momentPt]; push_cast; ring
        have himg : w_sheared ∈ shearMap '' cyclicPolyIcc 1 k 2 :=
          ⟨w, hw_mem, by ext c; fin_cases c <;> rfl⟩
        rw [cyclicPolyIcc, shearMap.image_convexHull] at himg
        exact convexHull_mono hsub_v himg
      have hcomb : α • w + (1 - α) • w_sheared = vecRight z := by
        let d : ℚ := 4 * w 0 - 2
        have hd_ne : d ≠ 0 := ne_of_gt hdenom_pos
        have hnum_raw : α * d = vecRight z 0 + vecRight z 1 - (2 - 3 * w 0 + w 1) :=
          div_mul_cancel₀ _ hd_ne
        have hdiff : w 1 - w 0 = vecRight z 1 - vecRight z 0 := heq_diff
        have hnum0 : α * d = 2 * (vecRight z 0 + w 0 - 1) := by
          dsimp only [d] at hnum_raw ⊢
          linarith only [hnum_raw, hdiff]
        have hnum1 : α * d = 2 * (vecRight z 1 - w 1 + 2 * w 0 - 1) := by
          dsimp only [d] at hnum_raw ⊢
          linarith only [hnum_raw, hdiff]
        ext c; fin_cases c
        · change α * w 0 + (1 - α) * (1 - w 0) = vecRight z 0
          apply mul_right_cancel₀ hd_ne
          calc (α * w 0 + (1 - α) * (1 - w 0)) * d
              = (α * d) * (2 * w 0 - 1) + (1 - w 0) * d := by ring
            _ = 2 * (vecRight z 0 + w 0 - 1) * (2 * w 0 - 1) + (1 - w 0) * (4 * w 0 - 2) := by
                rw [hnum0]
            _ = vecRight z 0 * d := by dsimp only [d]; ring
        · change α * w 1 + (1 - α) * (w 1 - 2 * w 0 + 1) = vecRight z 1
          apply mul_right_cancel₀ hd_ne
          calc (α * w 1 + (1 - α) * (w 1 - 2 * w 0 + 1)) * d
              = (α * d) * (2 * w 0 - 1) + (w 1 - 2 * w 0 + 1) * d := by ring
            _ = 2 * (vecRight z 1 - w 1 + 2 * w 0 - 1) * (2 * w 0 - 1) +
                (w 1 - 2 * w 0 + 1) * (4 * w 0 - 2) := by
                rw [hnum1]
            _ = vecRight z 1 * d := by dsimp only [d]; ring
      have hadd0 : proj' z + 0 = vecRight z := add_zero _
      change proj' z + 0 ∈ cyclicPolyIcc (-k + 1) k 2
      rw [hadd0, ← hcomb]
      exact convex_convexHull ℚ _ hw_in hw_sheared_in hα0 (sub_nonneg.mpr hα1) (by ring)
    · rw [cyclicPolyIcc]
      apply convexHull_min
      · rintro _ hv
        simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hv
        rcases hv with ⟨i, hi, rfl⟩
        by_cases hi1 : 1 ≤ i
        · have hw_mem : momentPt 2 (i : ℚ) ∈ cyclicPolyIcc 1 k 2 :=
            momentPt_mem_cyclicPolyIcc hi1 hi.2 2
          rw [← E.proj_eq] at hw_mem
          rcases hw_mem with ⟨y, hy, hy_eq⟩
          refine ⟨vecJoin y (momentPt 2 (i : ℚ)),
            (hQ'_iff _).mpr ⟨by rw [vecLeft_vecJoin]; exact hy, ?_, ?_, ?_⟩, ?_⟩
          · rw [vecLeft_vecJoin, vecRight_vecJoin]
            have h0 := congrFun hy_eq 0
            have h1 := congrFun hy_eq 1
            simp only [Pi.add_apply] at h0 h1
            rw [h0, h1]
          · rw [vecLeft_vecJoin, vecRight_vecJoin]
            have h0 := congrFun hy_eq 0
            have h1 := congrFun hy_eq 1
            simp only [Pi.add_apply] at h0 h1
            rw [h0, h1]
            have hi_q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
            simp only [momentPt, Fin.val_zero, zero_add, pow_one, Fin.val_one, Nat.reduceAdd]
            linarith
          · rw [vecLeft_vecJoin, vecRight_vecJoin]
            have h0 := congrFun hy_eq 0
            have h1 := congrFun hy_eq 1
            simp only [Pi.add_apply] at h0 h1
            rw [h0, h1]
          · dsimp only
            rw [add_zero]
            exact vecRight_vecJoin _ _
        · have hi0 : i ≤ 0 := by omega
          have hw_mem : momentPt 2 ((1 - i : ℤ) : ℚ) ∈ cyclicPolyIcc 1 k 2 :=
            momentPt_mem_cyclicPolyIcc (by omega) (by omega) 2
          rw [← E.proj_eq] at hw_mem
          rcases hw_mem with ⟨y, hy, hy_eq⟩
          refine ⟨vecJoin y (momentPt 2 (i : ℚ)),
            (hQ'_iff _).mpr ⟨by rw [vecLeft_vecJoin]; exact hy, ?_, ?_, ?_⟩, ?_⟩
          · rw [vecLeft_vecJoin, vecRight_vecJoin]
            have h0 := congrFun hy_eq 0
            have h1 := congrFun hy_eq 1
            simp only [Pi.add_apply, momentPt, Fin.val_zero, zero_add, pow_one, Fin.val_one,
              Nat.reduceAdd, Int.cast_sub, Int.cast_one] at h0 h1 ⊢
            rw [h0, h1]
            ring
          · rw [vecLeft_vecJoin, vecRight_vecJoin]
            have h0 := congrFun hy_eq 0
            have h1 := congrFun hy_eq 1
            simp only [Pi.add_apply, momentPt, Fin.val_zero, zero_add, pow_one, Fin.val_one,
              Nat.reduceAdd, Int.cast_sub, Int.cast_one] at h0 h1 ⊢
            rw [h0, h1]
            linarith [show (1 - (i : ℚ)) ^ 2 - (1 - (i : ℚ)) = (i : ℚ) ^ 2 - (i : ℚ) by ring]
          · rw [vecLeft_vecJoin, vecRight_vecJoin]
            have h0 := congrFun hy_eq 0
            have h1 := congrFun hy_eq 1
            simp only [Pi.add_apply, momentPt, Fin.val_zero, zero_add, pow_one, Fin.val_one,
              Nat.reduceAdd, Int.cast_sub, Int.cast_one] at h0 h1 ⊢
            rw [h0, h1]
            have hi_q : (i : ℚ) ≤ 0 := by exact_mod_cast hi0
            nlinarith
          · dsimp only
            rw [add_zero]
            exact vecRight_vecJoin _ _
      · let Φ : (Fin (E.dimQ + 2) → ℚ) →ᵃ[ℚ] (Fin 2 → ℚ) := proj'.toAffineMap
        have himg : (fun z => proj' z + 0) '' Q' = Φ '' Q' := by ext x; simp [Φ]
        rw [himg]
        exact hQ'_conv.affine_image Φ
  exact ⟨f₀ + 2, by omega, ⟨{
    dimQ := E.dimQ + 2
    numEq := E.numEq + 1
    A_eq := A_eq'
    b_eq := b_eq'
    A_le := A_le'
    b_le := b_le'
    bounded := hQ'_bdd
    proj := proj'
    shift := 0
    proj_eq := hproj_eq
  }⟩⟩

/-- **`Lemma 1` (Bogomolov–Fiorini–Maksimenko–Pashkovich, `[5]` inlined, `[BFM14-E2, E3]`):**
for every `n ≥ 3`, `xc(P_n^2) ≤ 2 ⌊log₂(n - 1)⌋ + 2`. -/
theorem lemma1_cyclicPoly_dimTwo_xcLe :
    ∀ n : ℕ, 3 ≤ n → xcLe (cyclicPoly n 2) (2 * Nat.log 2 (n - 1) + 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn_le : n ≤ 6
    · have hbase : n ≤ 2 * Nat.log 2 (n - 1) + 2 := by
        interval_cases n <;> decide
      exact xcLe_mono (cyclicPoly_dimTwo_xcLe_n hn) hbase
    · have hn7 : 7 ≤ n := by omega
      by_cases heven : Even n
      · rcases heven with ⟨k, rfl⟩
        have hk4 : 4 ≤ k := by omega
        have hk_lt : k < k + k := by omega
        have hprev := ih k hk_lt (by omega)
        have hstep := dimTwo_even_reflection_step (k := k) (by omega) hprev
        have haff : AffEquivSet (cyclicPolyIcc (-(k : ℤ) + 1) (k : ℤ) 2) (cyclicPoly (k + k) 2) := by
          apply eq2_cyclicPolyIcc_affEquiv
          omega
        have hxc := xcLe_of_affEquiv haff hstep
        have hlog : Nat.log 2 (k + k - 1) = Nat.log 2 (k - 1) + 1 := by
          rw [Nat.log_of_one_lt_of_le (by omega) (by omega)]
          have hdiv : (k + k - 1) / 2 = k - 1 := by omega
          rw [hdiv]
        have hbound : 2 * Nat.log 2 (k - 1) + 2 + 2 = 2 * Nat.log 2 (k + k - 1) + 2 := by
          omega
        rwa [hbound] at hxc
      · have hodd := Nat.not_even_iff_odd.mp heven
        rcases hodd with ⟨k, rfl⟩
        have hk3 : 3 ≤ k := by omega
        have hk1_lt : k + 1 < 2 * k + 1 := by omega
        have hprev := ih (k + 1) hk1_lt (by omega)
        have haff0 : AffEquivSet (cyclicPoly (k + 1) 2) (cyclicPolyIcc 0 (k : ℤ) 2) := by
          apply eq2_cyclicPolyIcc_affEquiv
          omega
        have hstep := dimTwo_odd_reflection_step (k := k) (by omega) (xcLe_of_affEquiv haff0 hprev)
        have haff1 : AffEquivSet (cyclicPolyIcc (-(k : ℤ)) (k : ℤ) 2) (cyclicPoly (2 * k + 1) 2) := by
          apply eq2_cyclicPolyIcc_affEquiv
          omega
        have hxc := xcLe_of_affEquiv haff1 hstep
        have hlog : Nat.log 2 (2 * k + 1 - 1) = Nat.log 2 (k + 1 - 1) + 1 := by
          rw [Nat.log_of_one_lt_of_le (by omega) (by omega)]
          have hdiv : (2 * k + 1 - 1) / 2 = k + 1 - 1 := by omega
          rw [hdiv]
        have hbound : 2 * Nat.log 2 (k + 1 - 1) + 2 + 2 = 2 * Nat.log 2 (2 * k + 1 - 1) + 2 := by
          omega
        rwa [hbound] at hxc

end DimTwoReflection

end PNP.BogomolovFM14YannakakisAndCyclicPolygonCore
