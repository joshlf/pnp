/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import PNP.Pashkovich14SymGroupAndBochertCore

/-!
# Symmetric Extended Formulations, Slack Normalization, Farkas Duality, and Orbit Structure

This module formalizes Sections 2–3 of Kanstantsin Pashkovich, *"Tight Lower Bounds on the Sizes
of Symmetric Extensions of Permutahedra and Similar Results"*, *Mathematics of Operations Research*
**39**(4):1330–1339 (2014), `doi:10.1287/moor.2014.0659`, `arXiv:0912.3446`, strictly over `ℚ`
anchored on `PNP.RationalPolyhedronBitSizeCore` (`IsRationalPolyhedron`, `farkas_homogeneous_iff`,
`farkas_affine_iff`) and `PNP.Pashkovich14SymGroupAndBochertCore`:

1. **Affine Automorphisms, `FacetDescription`, `SymExtendedFormulation`, `SymExtension`, and
   `SubspaceExtension` (`Section 1`):**
   - Defines rational affine automorphisms `AffineAuto d`, coordinate permutations
     `coordPermVec`, bounded rational sets `IsBoundedRationalSet`, extreme points
     `IsExtremePoint`, and bundled facet descriptions `FacetDescription` (with relative-interior
     point, facet-attainment witnesses, and positive-scalar facet uniqueness modulo the affine
     hull) bridging directly to `PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron`.
   - Proves `Lemma 1` (`lemma1_symExtendedFormulation_to_invariant`): every symmetric extended
     formulation leaves its polyhedron invariant under all symmetry automorphisms.
   - Proves `Lemma 2` (`lemma2_symExtension_to_coordSymSubspace`) via invariant-barycenter slack
     normalization (both vertex-barycenter `vertex_barycenter_fixed_and_strict` for arbitrary
     non-homomorphic `κ_π` and finite-group barycenter `group_barycenter_fixed_and_strict` for
     homomorphic `G`-actions): every symmetric extension of size `f` of a non-singleton polytope
     induces a coordinate-symmetric subspace extension in ambient dimension `f`.
2. **Coordinate-Symmetric Sections via Fiber-Stabilizer Averaging (`Section 2`):**
   - Proves that every coordinate-symmetric subspace extension admits a coordinate-symmetric
     section `s : X → Q` (`exists_coordSymSection`), using orbit representatives and averaging
     over the finite fiber-stabilizer subgroup in `S_d`.
3. **Farkas Non-Feasibility Equations (5)–(6) and Singleton Refutation (`Section 3`,
   `[Pashkovich14-E3]`):**
   - Derives Pashkovich's non-feasibility criterion Eq. (5)–(6) directly from
     `farkas_affine_iff` and `farkas_homogeneous_iff`: proved unconditionally when `∑ λ_x ≥ 0`
     (`farkas_eq5_eq6_unsat_of_sum_nonneg`) and for arbitrary `λ` whenever `Q` is bounded and
     `Q ≠ {0}` (`farkas_bounded_ne_zero_unit_weight`, `farkas_eq5_eq6_unsat_of_ne_zero`).
   - Refutes the unguarded statement at `Q = {0}` (`singleton_zero_refutes_unguarded_eq5_eq6`).
4. **Quadratic-Size `A_n`-Orbit Partition (`Lemma 4`, `Theorem 5`, `Theorem 6`, `Section 4`,
   `[Pashkovich14-E4]`):**
   - Establishes the isotropy index bound `(S_n : iso(s_j)) ≤ d` (`compIso_index_le`), Pashkovich
     `Lemma 4` for sections (`pashkovich_lemma4_section`), `Theorem 5` (`pashkovich_theorem5`,
     handling duplicate component functions via equal orbit multiplicities), and `Theorem 6`
     (`pashkovich_theorem6`) with its exact `n ≥ 4` binary-symmetry helper
     (`exists_even_perm_fixing_binary_vec`) and `n = 3` refutation (`binary_even_perm_fails_at_3`).
-/

set_option autoImplicit false

namespace PNP.Pashkovich14SymExtensionStructCore

open Equiv Equiv.Perm Subgroup MulAction
open PNP.RationalPolyhedronBitSizeCore
open PNP.Pashkovich14SymGroupAndBochertCore
open scoped BigOperators Matrix Pointwise

/-! ## Section 1: Affine Automorphisms, Polytopes, and `Lemmas 1–2` -/

section ExtensionsAndLemmas12

/-- **Coordinate permutation action of `S_d` on `ℚ^d`.** Sends `y` to `(σ • y)_i = y (σ⁻¹ i)`,
forming a left group action `MulAction (Perm (Fin d)) (Fin d → ℚ)`. -/
def coordPermVec {d : ℕ} (σ : Perm (Fin d)) (y : Fin d → ℚ) : Fin d → ℚ :=
  fun i => y (σ⁻¹ i)

/-- **`coordPermVec` is a left group action (`1 • y = y`).** -/
theorem coordPermVec_one {d : ℕ} (y : Fin d → ℚ) : coordPermVec 1 y = y := by
  ext i; rfl

/-- **`coordPermVec` respects composition (`(σ * τ) • y = σ • (τ • y)`).** -/
theorem coordPermVec_mul {d : ℕ} (σ τ : Perm (Fin d)) (y : Fin d → ℚ) :
    coordPermVec (σ * τ) y = coordPermVec σ (coordPermVec τ y) := by
  ext i; simp [coordPermVec]

/-- **`coordPermVec` is linear over `ℚ` (preserves addition).** -/
theorem coordPermVec_add {d : ℕ} (σ : Perm (Fin d)) (y z : Fin d → ℚ) :
    coordPermVec σ (y + z) = coordPermVec σ y + coordPermVec σ z := by
  ext i; rfl

/-- **`coordPermVec` is linear over `ℚ` (preserves scalar multiplication).** -/
theorem coordPermVec_smul {d : ℕ} (σ : Perm (Fin d)) (c : ℚ) (y : Fin d → ℚ) :
    coordPermVec σ (c • y) = c • coordPermVec σ y := by
  ext i; rfl

/-- **`coordPermVec` preserves finite sums.** -/
theorem coordPermVec_sum {d : ℕ} {ι : Type*} (σ : Perm (Fin d)) (s : Finset ι)
    (f : ι → Fin d → ℚ) :
    coordPermVec σ (∑ i ∈ s, f i) = ∑ i ∈ s, coordPermVec σ (f i) := by
  ext j; simp [coordPermVec]

/-- **`coordPermVec` is injective for every `σ ∈ S_d`.** -/
theorem coordPermVec_injective {d : ℕ} (σ : Perm (Fin d)) :
    Function.Injective (coordPermVec σ) := by
  intro y z h
  ext i
  have := congrFun h (σ i)
  simpa [coordPermVec] using this

/-- **Rational affine automorphism `κ(y) = C *ᵥ y + c` of `ℚ^d`.** -/
structure AffineAuto (d : ℕ) where
  -- Invertible linear part `C ∈ GL(d, ℚ)`.
  lin : (Matrix (Fin d) (Fin d) ℚ)ˣ
  -- Translation vector `c ∈ ℚ^d`.
  trans : Fin d → ℚ

/-- **Evaluation of an affine automorphism `κ(y) = κ.lin *ᵥ y + κ.trans`.** -/
def AffineAuto.apply {d : ℕ} (κ : AffineAuto d) (y : Fin d → ℚ) : Fin d → ℚ :=
  κ.lin.val *ᵥ y + κ.trans

/-- **Inverse of an affine automorphism `κ⁻¹(y) = C⁻¹ *ᵥ (y - c)`.** -/
def AffineAuto.symm {d : ℕ} (κ : AffineAuto d) : AffineAuto d where
  lin := κ.lin⁻¹
  trans := -((κ.lin⁻¹).val *ᵥ κ.trans)

/-- **Left inverse law `κ.symm (κ y) = y`.** -/
theorem AffineAuto.symm_apply {d : ℕ} (κ : AffineAuto d) (y : Fin d → ℚ) :
    κ.symm.apply (κ.apply y) = y := by
  simp only [AffineAuto.apply, AffineAuto.symm, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have h1 : (κ.lin⁻¹).val * κ.lin.val = 1 := by exact_mod_cast Units.inv_mul κ.lin
  rw [h1, Matrix.one_mulVec]
  ext i; simp

/-- **Right inverse law `κ (κ.symm y) = y`.** -/
theorem AffineAuto.apply_symm {d : ℕ} (κ : AffineAuto d) (y : Fin d → ℚ) :
    κ.apply (κ.symm.apply y) = y := by
  simp only [AffineAuto.apply, AffineAuto.symm, Matrix.mulVec_add, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec]
  have h1 : κ.lin.val * (κ.lin⁻¹).val = 1 := by exact_mod_cast Units.mul_inv κ.lin
  rw [h1, Matrix.one_mulVec]
  ext i; simp

/-- **`AffineAuto.apply` is bijective.** -/
theorem AffineAuto.bijective {d : ℕ} (κ : AffineAuto d) : Function.Bijective κ.apply :=
  ⟨fun _ _ h => by have := congrArg κ.symm.apply h; simpa [κ.symm_apply] using this,
   fun y => ⟨κ.symm.apply y, κ.apply_symm y⟩⟩

/-- **Affine automorphisms preserve affine combinations `t • y + (1 - t) • z`.** -/
theorem AffineAuto.apply_affine_comb {d : ℕ} (κ : AffineAuto d) (t : ℚ) (y z : Fin d → ℚ) :
    κ.apply (t • y + (1 - t) • z) = t • κ.apply y + (1 - t) • κ.apply z := by
  ext i
  simp only [AffineAuto.apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **Affine automorphisms preserve finite uniform barycenters `|s|⁻¹ • ∑ v ∈ s, f v`.** -/
theorem AffineAuto.apply_barycenter {d : ℕ} {ι : Type*} (κ : AffineAuto d)
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Fin d → ℚ) :
    κ.apply ((s.card : ℚ)⁻¹ • ∑ v ∈ s, f v) = (s.card : ℚ)⁻¹ • ∑ v ∈ s, κ.apply (f v) := by
  have hne : (s.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
  ext i
  simp only [AffineAuto.apply, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Finset.sum_add_distrib]
  have hlin : (κ.lin.val *ᵥ ∑ v ∈ s, f v) i = ∑ v ∈ s, (κ.lin.val *ᵥ f v) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hconst : ∑ _v ∈ s, κ.trans i = (s.card : ℚ) * κ.trans i := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hlin, hconst, mul_add, inv_mul_cancel_left₀ hne]

/-- **Matrix-vector product of a scaled finite sum: `(A *ᵥ (c • ∑ v ∈ s, f v)) r = c * ∑ v ∈ s, (A *ᵥ f v) r`.** -/
theorem mulVec_smul_sum {k d : ℕ} {ι : Type*} (A : Matrix (Fin k) (Fin d) ℚ) (c : ℚ)
    (s : Finset ι) (f : ι → Fin d → ℚ) (r : Fin k) :
    (A *ᵥ (c • ∑ v ∈ s, f v)) r = c * ∑ v ∈ s, (A *ᵥ f v) r := by
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Coordinate permutation matrix `P_σ` with `(P_σ *ᵥ y)_i = y (σ⁻¹ i)`.** -/
def permMatrix (d : ℕ) (σ : Perm (Fin d)) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => if σ⁻¹ i = j then 1 else 0

/-- **`permMatrix d σ *ᵥ y = coordPermVec σ y`.** -/
theorem permMatrix_mulVec {d : ℕ} (σ : Perm (Fin d)) (y : Fin d → ℚ) :
    permMatrix d σ *ᵥ y = coordPermVec σ y := by
  ext i
  simp [permMatrix, coordPermVec, Matrix.mulVec, dotProduct]

/-- **Coordinate permutation as an `AffineAuto d`.** -/
def coordPermAuto {d : ℕ} (σ : Perm (Fin d)) : AffineAuto d where
  lin :=
    { val := permMatrix d σ
      inv := permMatrix d σ⁻¹
      val_inv := by
        ext i j
        have h : (permMatrix d σ * permMatrix d σ⁻¹) *ᵥ Pi.single j 1 = Pi.single j 1 := by
          rw [← Matrix.mulVec_mulVec, permMatrix_mulVec, permMatrix_mulVec, ← coordPermVec_mul,
            mul_inv_cancel, coordPermVec_one]
        have hi := congrFun h i
        simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using hi
      inv_val := by
        ext i j
        have h : (permMatrix d σ⁻¹ * permMatrix d σ) *ᵥ Pi.single j 1 = Pi.single j 1 := by
          rw [← Matrix.mulVec_mulVec, permMatrix_mulVec, permMatrix_mulVec, ← coordPermVec_mul,
            inv_mul_cancel, coordPermVec_one]
        have hi := congrFun h i
        simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using hi }
  trans := 0

/-- **`(coordPermAuto σ).apply y = coordPermVec σ y`.** -/
theorem coordPermAuto_apply {d : ℕ} (σ : Perm (Fin d)) (y : Fin d → ℚ) :
    (coordPermAuto σ).apply y = coordPermVec σ y := by
  simp [coordPermAuto, AffineAuto.apply, permMatrix_mulVec]

/-- **Bounded subset of `ℚ^d`.** Every coordinate of every point in `Q` is bounded in absolute
value by a common rational `M`. -/
def IsBoundedRationalSet {d : ℕ} (Q : Set (Fin d → ℚ)) : Prop :=
  ∃ M : ℚ, ∀ y ∈ Q, ∀ j : Fin d, |y j| ≤ M

/-- **No nonzero recession ray in a bounded set.** If `Q` is bounded and `y₀ + t • r ∈ Q` for
all nonnegative rationals `t ≥ 0`, then `r = 0`. -/
theorem eq_zero_of_ray_mem_bounded {d : ℕ} {Q : Set (Fin d → ℚ)} (hb : IsBoundedRationalSet Q)
    {y₀ r : Fin d → ℚ} (hray : ∀ t : ℚ, 0 ≤ t → y₀ + t • r ∈ Q) : r = 0 := by
  rcases hb with ⟨M, hM⟩
  ext j
  by_contra hrj
  have habs_pos : 0 < |r j| := abs_pos.mpr hrj
  let t : ℚ := (|M| + |y₀ j| + 1) / |r j|
  have ht_nonneg : 0 ≤ t := by
    apply div_nonneg
    · have := abs_nonneg M; have := abs_nonneg (y₀ j); linarith
    · exact le_of_lt habs_pos
  have hmem := hM (y₀ + t • r) (hray t ht_nonneg) j
  have hval : (y₀ + t • r) j = y₀ j + t * r j := rfl
  rw [hval] at hmem
  have htr : |t * r j| = |M| + |y₀ j| + 1 := by
    rw [abs_mul, abs_of_nonneg ht_nonneg]
    exact div_mul_cancel₀ _ (ne_of_gt habs_pos)
  have htri : |t * r j| - |y₀ j| ≤ |y₀ j + t * r j| := by
    have h1 := abs_sub_abs_le_abs_sub (t * r j) (-y₀ j)
    rw [abs_neg, sub_neg_eq_add, add_comm] at h1
    exact h1
  have hMle : M ≤ |M| := le_abs_self M
  linarith

/-- **Extreme point (vertex) of a rational set `Q ⊆ ℚ^d`.** -/
def IsExtremePoint {d : ℕ} (Q : Set (Fin d → ℚ)) (v : Fin d → ℚ) : Prop :=
  v ∈ Q ∧ ∀ y ∈ Q, ∀ z ∈ Q, ∀ t : ℚ, 0 < t → t < 1 →
    v = t • y + (1 - t) • z → y = v ∧ z = v

/-- **Affine automorphisms preserve extreme points.** If `κ '' Q = Q`, then `κ v` is an extreme
point of `Q` if and only if `v` is an extreme point of `Q`. -/
theorem isExtremePoint_image_iff {d : ℕ} {Q : Set (Fin d → ℚ)} (κ : AffineAuto d)
    (hQ : κ.apply '' Q = Q) (v : Fin d → ℚ) :
    IsExtremePoint Q (κ.apply v) ↔ IsExtremePoint Q v := by
  have hsymm_Q : κ.symm.apply '' Q = Q := by
    ext y
    constructor
    · rintro ⟨w, hwQ, rfl⟩
      rw [← hQ] at hwQ
      rcases hwQ with ⟨u, huQ, rfl⟩
      rwa [κ.symm_apply]
    · intro hyQ
      refine ⟨κ.apply y, ?_, κ.symm_apply y⟩
      rw [← hQ]; exact ⟨y, hyQ, rfl⟩
  have hdir : ∀ (φ : AffineAuto d), φ.apply '' Q = Q →
      ∀ u, IsExtremePoint Q u → IsExtremePoint Q (φ.apply u) := by
    intro φ hφ u ⟨huQ, huext⟩
    refine ⟨hφ ▸ ⟨u, huQ, rfl⟩, fun y hy z hz t ht0 ht1 heq => ?_⟩
    have hy' : φ.symm.apply y ∈ Q := by
      rw [← hφ] at hy; rcases hy with ⟨y', hy', rfl⟩; rwa [φ.symm_apply]
    have hz' : φ.symm.apply z ∈ Q := by
      rw [← hφ] at hz; rcases hz with ⟨z', hz', rfl⟩; rwa [φ.symm_apply]
    have hu_comb : u = t • φ.symm.apply y + (1 - t) • φ.symm.apply z := by
      have h1 := congrArg φ.symm.apply heq
      rw [φ.symm_apply, φ.symm.apply_affine_comb] at h1
      exact h1
    obtain ⟨hyu, hzu⟩ := huext _ hy' _ hz' t ht0 ht1 hu_comb
    exact ⟨by have := congrArg φ.apply hyu; rwa [φ.apply_symm] at this,
           by have := congrArg φ.apply hzu; rwa [φ.apply_symm] at this⟩
  constructor
  · intro h
    have := hdir κ.symm hsymm_Q (κ.apply v) h
    rwa [κ.symm_apply] at this
  · exact hdir κ hQ v

/-- **Bundled facet description of a rational polytope `Q ⊆ ℚ^d` with `f` facets
(`[Pashkovich14-P2-1]`).** Records the affine-hull equations `A_eq y = b_eq`, the `f` facet
inequalities `A_le y ≤ b_le`, a strictly interior point `relint`, attainment witnesses on every
facet, the finite extreme-point vertex set generating `Q`, and positive-scalar uniqueness of
facet slacks under affine automorphisms of `Q`. -/
structure FacetDescription {d : ℕ} (Q : Set (Fin d → ℚ)) (f : ℕ) where
  -- Number of defining linear equations.
  numEq : ℕ
  -- Equality matrix `A_eq`.
  A_eq : Matrix (Fin numEq) (Fin d) ℚ
  -- Equality right-hand side `b_eq`.
  b_eq : Fin numEq → ℚ
  -- Facet inequality matrix `A_le`.
  A_le : Matrix (Fin f) (Fin d) ℚ
  -- Facet inequality right-hand side `b_le`.
  b_le : Fin f → ℚ
  -- Exact H-description `Q = {y | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le}`.
  eq_set : Q = {y | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le}
  -- Relative-interior point of `Q`.
  relint : Fin d → ℚ
  -- `relint ∈ Q`.
  relint_mem : relint ∈ Q
  -- Every facet inequality is strictly satisfied at `relint`.
  relint_strict : ∀ i : Fin f, A_le i ⬝ᵥ relint < b_le i
  -- Every facet `F_i = {y ∈ Q | A_le i ⬝ᵥ y = b_le i}` is nonempty.
  facet_witness : ∀ i : Fin f, ∃ y ∈ Q, A_le i ⬝ᵥ y = b_le i
  -- Finite vertex set of `Q` (characterized as the extreme points of `Q`).
  verts : Finset (Fin d → ℚ)
  -- `verts` is precisely the set of extreme points of `Q`.
  mem_verts_iff : ∀ v, v ∈ verts ↔ IsExtremePoint Q v
  -- `Q` equals the convex hull of its vertices.
  eq_convexHull_verts : Q = convexHull ℚ (verts : Set (Fin d → ℚ))
  -- Every affine automorphism of `Q` permutes the `f` facets and rescales each facet slack
  -- by a positive rational on the affine hull `{y | A_eq *ᵥ y = b_eq}`.
  facet_aut_unique : ∀ (κ : AffineAuto d), κ.apply '' Q = Q →
    ∃ σ : Perm (Fin f), ∀ i : Fin f, ∃ μ : ℚ, 0 < μ ∧
      ∀ y : Fin d → ℚ, A_eq *ᵥ y = b_eq →
        b_le i - A_le i ⬝ᵥ (κ.apply y) = μ * (b_le (σ⁻¹ i) - A_le (σ⁻¹ i) ⬝ᵥ y)

/-- **Membership characterization for a `FacetDescription` without dependent rewrites.** -/
theorem FacetDescription.mem_iff {d f : ℕ} {Q : Set (Fin d → ℚ)}
    (desc : FacetDescription Q f) {y : Fin d → ℚ} :
    y ∈ Q ↔ desc.A_eq *ᵥ y = desc.b_eq ∧ desc.A_le *ᵥ y ≤ desc.b_le := by
  conv_lhs => rw [desc.eq_set]
  rfl

/-- **Bridge to `PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron`:** every polyhedron
described by `A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le` is a rational polyhedron. -/
theorem eq_le_isRationalPolyhedron {k f d : ℕ}
    (A_eq : Matrix (Fin k) (Fin d) ℚ) (b_eq : Fin k → ℚ)
    (A_le : Matrix (Fin f) (Fin d) ℚ) (b_le : Fin f → ℚ) :
    IsRationalPolyhedron {y : Fin d → ℚ | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le} := by
  let idx : Fin (k + k + f) ≃ (Fin k ⊕ Fin k) ⊕ Fin f :=
    (finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let A_row : (Fin k ⊕ Fin k) ⊕ Fin f → Fin d → ℚ
    | Sum.inl (Sum.inl i) => A_eq i
    | Sum.inl (Sum.inr i) => -(A_eq i)
    | Sum.inr i => A_le i
  let b_row : (Fin k ⊕ Fin k) ⊕ Fin f → ℚ
    | Sum.inl (Sum.inl i) => b_eq i
    | Sum.inl (Sum.inr i) => -(b_eq i)
    | Sum.inr i => b_le i
  let A : Matrix (Fin (k + k + f)) (Fin d) ℚ := Matrix.of fun r => A_row (idx r)
  let b : Fin (k + k + f) → ℚ := fun r => b_row (idx r)
  refine ⟨k + k + f, A, b, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨heq, hle⟩ r
    change A_row (idx r) ⬝ᵥ y ≤ b_row (idx r)
    cases hidx : idx r with
    | inl s =>
      cases s with
      | inl i => exact le_of_eq (congrFun heq i)
      | inr i =>
        change (-(A_eq i)) ⬝ᵥ y ≤ -(b_eq i)
        rw [neg_dotProduct]
        exact neg_le_neg (le_of_eq (congrFun heq i).symm)
    | inr i => exact hle i
  · intro hA
    constructor
    · ext i
      have h1 := hA (idx.symm (Sum.inl (Sum.inl i)))
      have h2 := hA (idx.symm (Sum.inl (Sum.inr i)))
      simp only [A, b, Matrix.mulVec, Matrix.of_apply, Equiv.apply_symm_apply, A_row, b_row] at h1 h2
      rw [neg_dotProduct] at h2
      change A_eq i ⬝ᵥ y = b_eq i
      linarith
    · intro i
      have h3 := hA (idx.symm (Sum.inr i))
      simp only [A, b, Matrix.mulVec, Matrix.of_apply, Equiv.apply_symm_apply, A_row, b_row] at h3
      exact h3

/-- **Every `FacetDescription` defines an `IsRationalPolyhedron`.** -/
theorem FacetDescription.isRationalPolyhedron {d f : ℕ} {Q : Set (Fin d → ℚ)}
    (desc : FacetDescription Q f) : IsRationalPolyhedron Q := by
  rw [desc.eq_set]
  exact eq_le_isRationalPolyhedron desc.A_eq desc.b_eq desc.A_le desc.b_le

/-- **Vertex barycenter invariance and strict interiority.** For any polytope with a
`FacetDescription`, the uniform average `y_c = |V|⁻¹ • ∑ v ∈ V, v` of its extreme points lies
in `Q`, strictly satisfies every facet inequality, and is fixed by every affine automorphism of
`Q`. -/
theorem vertex_barycenter_fixed_and_strict {d f : ℕ} {Q : Set (Fin d → ℚ)}
    (desc : FacetDescription Q f) :
    ∃ y_c : Fin d → ℚ,
      y_c ∈ Q ∧
      (∀ i : Fin f, desc.A_le i ⬝ᵥ y_c < desc.b_le i) ∧
      (∀ κ : AffineAuto d, κ.apply '' Q = Q → κ.apply y_c = y_c) := by
  classical
  have hVne : desc.verts.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hQempty : Q = ∅ := by rw [desc.eq_convexHull_verts, h]; simp
    exact Set.eq_empty_iff_forall_notMem.mp hQempty desc.relint desc.relint_mem
  let y_c : Fin d → ℚ := (desc.verts.card : ℚ)⁻¹ • ∑ v ∈ desc.verts, v
  have hcard_pos : (0 : ℚ) < (desc.verts.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hVne)
  have hv_memQ : ∀ v ∈ desc.verts, v ∈ Q := fun v hv => (desc.mem_verts_iff v).mp hv |>.1
  have hyc_eq : desc.A_eq *ᵥ y_c = desc.b_eq := by
    ext r
    rw [show (desc.A_eq *ᵥ y_c) r =
        (desc.verts.card : ℚ)⁻¹ * ∑ v ∈ desc.verts, (desc.A_eq *ᵥ v) r from
      mulVec_smul_sum desc.A_eq _ desc.verts id r]
    have hsum : ∑ v ∈ desc.verts, (desc.A_eq *ᵥ v) r = (desc.verts.card : ℚ) * desc.b_eq r := by
      have hall : ∀ v ∈ desc.verts, (desc.A_eq *ᵥ v) r = desc.b_eq r := fun v hv =>
        congrFun (desc.mem_iff.mp (hv_memQ v hv)).1 r
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ (ne_of_gt hcard_pos)]
  have hyc_strict : ∀ i : Fin f, desc.A_le i ⬝ᵥ y_c < desc.b_le i := by
    intro i
    have hex_lt : ∃ v ∈ desc.verts, desc.A_le i ⬝ᵥ v < desc.b_le i := by
      by_contra hno
      push Not at hno
      have hconv : Convex ℚ {y : Fin d → ℚ | desc.b_le i ≤ desc.A_le i ⬝ᵥ y} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        calc desc.b_le i = a * desc.b_le i + b * desc.b_le i := by
              rw [← add_mul, hab, one_mul]
          _ ≤ a * (desc.A_le i ⬝ᵥ x) + b * (desc.A_le i ⬝ᵥ y) :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      have hsub : (desc.verts : Set (Fin d → ℚ)) ⊆
          {y : Fin d → ℚ | desc.b_le i ≤ desc.A_le i ⬝ᵥ y} := fun v hv => hno v hv
      have hrel : desc.relint ∈ convexHull ℚ (desc.verts : Set (Fin d → ℚ)) := by
        rw [← desc.eq_convexHull_verts]; exact desc.relint_mem
      have hge : desc.b_le i ≤ desc.A_le i ⬝ᵥ desc.relint :=
        convexHull_min hsub hconv hrel
      exact not_lt_of_ge hge (desc.relint_strict i)
    obtain ⟨v0, hv0, hv0_lt⟩ := hex_lt
    have hall_le : ∀ v ∈ desc.verts, desc.A_le i ⬝ᵥ v ≤ desc.b_le i := fun v hv =>
      (desc.mem_iff.mp (hv_memQ v hv)).2 i
    have hsum_lt : ∑ v ∈ desc.verts, desc.A_le i ⬝ᵥ v <
        ∑ _v ∈ desc.verts, desc.b_le i :=
      Finset.sum_lt_sum hall_le ⟨v0, hv0, hv0_lt⟩
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have hdot : desc.A_le i ⬝ᵥ y_c =
        (desc.verts.card : ℚ)⁻¹ * ∑ v ∈ desc.verts, desc.A_le i ⬝ᵥ v := by
      simp only [y_c, dotProduct_smul, smul_eq_mul, dotProduct_sum]
    rw [hdot]
    calc (desc.verts.card : ℚ)⁻¹ * ∑ v ∈ desc.verts, desc.A_le i ⬝ᵥ v
        < (desc.verts.card : ℚ)⁻¹ * ((desc.verts.card : ℚ) * desc.b_le i) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
      _ = desc.b_le i := inv_mul_cancel_left₀ (ne_of_gt hcard_pos) (desc.b_le i)
  have hyc_mem : y_c ∈ Q := desc.mem_iff.mpr ⟨hyc_eq, fun i => le_of_lt (hyc_strict i)⟩
  refine ⟨y_c, hyc_mem, hyc_strict, fun κ hκ => ?_⟩
  dsimp only [y_c]
  rw [κ.apply_barycenter desc.verts hVne (fun v => v)]
  have himg : desc.verts.image κ.apply = desc.verts := by
    ext w
    simp only [Finset.mem_image, desc.mem_verts_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (isExtremePoint_image_iff κ hκ v).mpr hv
    · intro hw
      refine ⟨κ.symm.apply w, ?_, κ.apply_symm w⟩
      have hpre := (isExtremePoint_image_iff κ hκ (κ.symm.apply w)).mp
      rw [κ.apply_symm] at hpre
      exact hpre hw
  have hsum_eq : ∑ v ∈ desc.verts, κ.apply v = ∑ v ∈ desc.verts, v := by
    calc ∑ v ∈ desc.verts, κ.apply v
        = ∑ w ∈ desc.verts.image κ.apply, w :=
          (Finset.sum_image (f := fun w => w) (fun _ _ _ _ h => κ.bijective.1 h)).symm
      _ = ∑ w ∈ desc.verts, w := by rw [himg]
  rw [hsum_eq]

/-- **Finite-group `G`-barycenter invariance and strict interiority.** When a finite group `G`
acts on `Q` via affine automorphisms `κ : G → AffineAuto d` with `κ g (κ h y) = κ (g * h) y`
and `κ g '' Q = Q`, the `G`-barycenter `y_bar = |G|⁻¹ • ∑ g : G, κ g relint` lies in `Q`,
strictly satisfies every facet inequality, and is fixed by every `κ g`. -/
theorem group_barycenter_fixed_and_strict {d f : ℕ} {G : Type*} [Group G] [Fintype G]
    {Q : Set (Fin d → ℚ)} (desc : FacetDescription Q f)
    (κ : G → AffineAuto d) (hκQ : ∀ g : G, (κ g).apply '' Q = Q)
    (hκmul : ∀ g h : G, ∀ y, (κ g).apply ((κ h).apply y) = (κ (g * h)).apply y) :
    let y_bar : Fin d → ℚ := (Fintype.card G : ℚ)⁻¹ • ∑ g : G, (κ g).apply desc.relint
    y_bar ∈ Q ∧
    (∀ i : Fin f, desc.A_le i ⬝ᵥ y_bar < desc.b_le i) ∧
    (∀ g : G, (κ g).apply y_bar = y_bar) := by
  intro y_bar
  have hGne : (Finset.univ : Finset G).Nonempty := ⟨1, Finset.mem_univ 1⟩
  have hGpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmem_g : ∀ g : G, (κ g).apply desc.relint ∈ Q := fun g =>
    (Set.ext_iff.mp (hκQ g) ((κ g).apply desc.relint)).mp ⟨desc.relint, desc.relint_mem, rfl⟩
  have hybar_eq : desc.A_eq *ᵥ y_bar = desc.b_eq := by
    ext r
    rw [show (desc.A_eq *ᵥ y_bar) r =
        (Fintype.card G : ℚ)⁻¹ * ∑ g : G, (desc.A_eq *ᵥ (κ g).apply desc.relint) r from
      mulVec_smul_sum desc.A_eq _ Finset.univ (fun g => (κ g).apply desc.relint) r]
    have hall : ∀ g ∈ (Finset.univ : Finset G),
        (desc.A_eq *ᵥ (κ g).apply desc.relint) r = desc.b_eq r := fun g _ =>
      congrFun (desc.mem_iff.mp (hmem_g g)).1 r
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (ne_of_gt hGpos)]
  have hybar_strict : ∀ i : Fin f, desc.A_le i ⬝ᵥ y_bar < desc.b_le i := by
    intro i
    have hall_le : ∀ g ∈ (Finset.univ : Finset G),
        desc.A_le i ⬝ᵥ (κ g).apply desc.relint ≤ desc.b_le i := fun g _ =>
      (desc.mem_iff.mp (hmem_g g)).2 i
    have h1_id : (κ 1).apply desc.relint = desc.relint := by
      have h11 := hκmul 1 1 desc.relint
      rw [one_mul] at h11
      exact (κ 1).bijective.1 h11
    have hsum_lt : ∑ g : G, desc.A_le i ⬝ᵥ (κ g).apply desc.relint <
        ∑ _g : G, desc.b_le i :=
      Finset.sum_lt_sum hall_le ⟨1, Finset.mem_univ 1, by rw [h1_id]; exact desc.relint_strict i⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    have hdot : desc.A_le i ⬝ᵥ y_bar =
        (Fintype.card G : ℚ)⁻¹ * ∑ g : G, desc.A_le i ⬝ᵥ (κ g).apply desc.relint := by
      simp only [y_bar, dotProduct_smul, smul_eq_mul, dotProduct_sum]
    rw [hdot]
    calc (Fintype.card G : ℚ)⁻¹ * ∑ g : G, desc.A_le i ⬝ᵥ (κ g).apply desc.relint
        < (Fintype.card G : ℚ)⁻¹ * ((Fintype.card G : ℚ) * desc.b_le i) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hGpos)
      _ = desc.b_le i := inv_mul_cancel_left₀ (ne_of_gt hGpos) (desc.b_le i)
  refine ⟨desc.mem_iff.mpr ⟨hybar_eq, fun i => le_of_lt (hybar_strict i)⟩,
    hybar_strict, fun g => ?_⟩
  change (κ g).apply (((Finset.univ : Finset G).card : ℚ)⁻¹ •
      ∑ h ∈ (Finset.univ : Finset G), (κ h).apply desc.relint) = y_bar
  rw [(κ g).apply_barycenter Finset.univ hGne (fun h => (κ h).apply desc.relint)]
  have hsum : ∑ h : G, (κ g).apply ((κ h).apply desc.relint) =
      ∑ h : G, (κ h).apply desc.relint := by
    calc ∑ h : G, (κ g).apply ((κ h).apply desc.relint)
        = ∑ h : G, (κ (g * h)).apply desc.relint :=
          Finset.sum_congr rfl fun h _ => hκmul g h desc.relint
      _ = ∑ h : G, (κ h).apply desc.relint :=
          Equiv.sum_comp (Equiv.mulLeft g) (fun h => (κ h).apply desc.relint)
  simp only [y_bar, Finset.card_univ, hsum]

/-- **Symmetric extended formulation of `P ⊆ ℚ^m` of size `f` (Pashkovich Section 2, p. 5).** -/
structure SymExtendedFormulation (G : Type*) [Group G] {m : ℕ}
    (X : Set (Fin m → ℚ)) [MulAction G (Fin m → ℚ)] (P : Set (Fin m → ℚ)) (d f : ℕ) where
  -- Number of defining linear equations.
  numEq : ℕ
  -- Equality matrix `A_eq`.
  A_eq : Matrix (Fin numEq) (Fin d) ℚ
  -- Equality right-hand side `b_eq`.
  b_eq : Fin numEq → ℚ
  -- Inequality matrix `A_le`.
  A_le : Matrix (Fin f) (Fin d) ℚ
  -- Inequality right-hand side `b_le`.
  b_le : Fin f → ℚ
  -- Linear projection `p : ℚ^d → ℚ^m`.
  proj : (Fin d → ℚ) →ₗ[ℚ] (Fin m → ℚ)
  -- Projection onto `P`.
  proj_eq : proj '' {y | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le} = P
  -- For every `π ∈ G`, an affine automorphism `κ_π` equivariant over `X` that reorders the
  -- rows of `(A_eq, b_eq)` and `(A_le, b_le)`.
  sym : ∀ π : G, ∃ (κ : AffineAuto d) (σ_eq : Perm (Fin numEq)) (σ_le : Perm (Fin f)),
    (∀ y, proj y ∈ X → proj (κ.apply y) = π • proj y) ∧
    (∀ r, (A_eq * κ.lin.val) r = A_eq (σ_eq r) ∧
      (b_eq - A_eq *ᵥ κ.trans) r = b_eq (σ_eq r)) ∧
    (∀ i, (A_le * κ.lin.val) i = A_le (σ_le i) ∧
      (b_le - A_le *ᵥ κ.trans) i = b_le (σ_le i))

/-- **Polyhedron `Q` described by a `SymExtendedFormulation`.** -/
def SymExtendedFormulation.polyhedron {G : Type*} [Group G] {m d f : ℕ}
    {X : Set (Fin m → ℚ)} [MulAction G (Fin m → ℚ)] {P : Set (Fin m → ℚ)}
    (E : SymExtendedFormulation G X P d f) : Set (Fin d → ℚ) :=
  {y | E.A_eq *ᵥ y = E.b_eq ∧ E.A_le *ᵥ y ≤ E.b_le}

/-- **`Lemma 1` (Pashkovich Section 2, p. 5):** For every symmetric extended formulation, each
symmetry automorphism `κ_π` maps the described polyhedron `Q` onto itself (`κ_π '' Q = Q`),
so every symmetric extended formulation describes a symmetric extension. -/
theorem lemma1_symExtendedFormulation_to_invariant {G : Type*} [Group G] {m d f : ℕ}
    {X : Set (Fin m → ℚ)} [MulAction G (Fin m → ℚ)] {P : Set (Fin m → ℚ)}
    (E : SymExtendedFormulation G X P d f) :
    IsRationalPolyhedron E.polyhedron ∧
    ∀ π : G, ∃ κ : AffineAuto d,
      κ.apply '' E.polyhedron = E.polyhedron ∧
      ∀ y, E.proj y ∈ X → E.proj (κ.apply y) = π • E.proj y := by
  refine ⟨eq_le_isRationalPolyhedron E.A_eq E.b_eq E.A_le E.b_le, fun π => ?_⟩
  obtain ⟨κ, σ_eq, σ_le, hproj, heq_rows, hle_rows⟩ := E.sym π
  have hmem_iff : ∀ y, κ.apply y ∈ E.polyhedron ↔ y ∈ E.polyhedron := by
    intro y
    simp only [SymExtendedFormulation.polyhedron, Set.mem_ofPred_eq]
    have heq_iff : E.A_eq *ᵥ κ.apply y = E.b_eq ↔ E.A_eq *ᵥ y = E.b_eq := by
      have hcalc : ∀ r, (E.A_eq *ᵥ κ.apply y) r = E.b_eq r ↔
          (E.A_eq *ᵥ y) (σ_eq r) = E.b_eq (σ_eq r) := by
        intro r
        have hr1 : ((E.A_eq * κ.lin.val) *ᵥ y) r = (E.A_eq *ᵥ y) (σ_eq r) := by
          change (E.A_eq * κ.lin.val) r ⬝ᵥ y = E.A_eq (σ_eq r) ⬝ᵥ y
          rw [(heq_rows r).1]
        have hr2 : E.b_eq r - (E.A_eq *ᵥ κ.trans) r = E.b_eq (σ_eq r) := (heq_rows r).2
        have hstep : (E.A_eq *ᵥ κ.apply y) r =
            ((E.A_eq * κ.lin.val) *ᵥ y) r + (E.A_eq *ᵥ κ.trans) r := by
          simp [AffineAuto.apply, Matrix.mulVec_add, Matrix.mulVec_mulVec]
        rw [hstep, hr1]
        constructor <;> intro h <;> linarith
      constructor
      · intro h; ext s
        have := (hcalc (σ_eq⁻¹ s)).mp (congrFun h (σ_eq⁻¹ s))
        simpa using this
      · intro h; ext r; exact (hcalc r).mpr (congrFun h (σ_eq r))
    have hle_iff : E.A_le *ᵥ κ.apply y ≤ E.b_le ↔ E.A_le *ᵥ y ≤ E.b_le := by
      have hcalc : ∀ i, (E.A_le *ᵥ κ.apply y) i ≤ E.b_le i ↔
          (E.A_le *ᵥ y) (σ_le i) ≤ E.b_le (σ_le i) := by
        intro i
        have hi1 : ((E.A_le * κ.lin.val) *ᵥ y) i = (E.A_le *ᵥ y) (σ_le i) := by
          change (E.A_le * κ.lin.val) i ⬝ᵥ y = E.A_le (σ_le i) ⬝ᵥ y
          rw [(hle_rows i).1]
        have hi2 : E.b_le i - (E.A_le *ᵥ κ.trans) i = E.b_le (σ_le i) := (hle_rows i).2
        have hstep : (E.A_le *ᵥ κ.apply y) i =
            ((E.A_le * κ.lin.val) *ᵥ y) i + (E.A_le *ᵥ κ.trans) i := by
          simp [AffineAuto.apply, Matrix.mulVec_add, Matrix.mulVec_mulVec]
        rw [hstep, hi1]
        constructor <;> intro h <;> linarith
      constructor
      · intro h j
        have := (hcalc (σ_le⁻¹ j)).mp (h (σ_le⁻¹ j))
        simpa using this
      · intro h i; exact (hcalc i).mpr (h (σ_le i))
    exact and_congr heq_iff hle_iff
  refine ⟨κ, ?_, hproj⟩
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (hmem_iff y).mpr hy
  · intro hw
    refine ⟨κ.symm.apply w, (hmem_iff (κ.symm.apply w)).mp (by rwa [κ.apply_symm]), κ.apply_symm w⟩

/-- **Symmetric extension of `P ⊆ ℚ^m` of size `f` (Pashkovich Section 2, p. 4).** -/
structure SymExtension (G : Type*) [Group G] {m : ℕ}
    (X : Set (Fin m → ℚ)) [MulAction G (Fin m → ℚ)] (P : Set (Fin m → ℚ)) (d f : ℕ) where
  -- Ambient polytope `Q ⊆ ℚ^d`.
  Q : Set (Fin d → ℚ)
  -- Bundled facet description with `f` facets.
  desc : FacetDescription Q f
  -- `Q` is bounded (a polytope).
  bounded : IsBoundedRationalSet Q
  -- Linear projection `p : ℚ^d → ℚ^m`.
  proj : (Fin d → ℚ) →ₗ[ℚ] (Fin m → ℚ)
  -- Projection onto `P`.
  proj_eq : proj '' Q = P
  -- `G`-symmetry by affine automorphisms of `Q`.
  sym : ∀ π : G, ∃ κ : AffineAuto d,
    κ.apply '' Q = Q ∧ ∀ y, proj y ∈ X → proj (κ.apply y) = π • proj y

/-- **Subspace extension of `P ⊆ ℚ^m` in ambient dimension `d` (Pashkovich Section 2, p. 4).**
Defined as the intersection of a rational affine subspace `{y | A_eq *ᵥ y = b_eq}` with the
nonnegative orthant `ℚ^d_+`. -/
structure SubspaceExtension {m : ℕ} (P : Set (Fin m → ℚ)) (d : ℕ) where
  -- Number of defining linear equations.
  numEq : ℕ
  -- Equality matrix `A_eq`.
  A_eq : Matrix (Fin numEq) (Fin d) ℚ
  -- Equality right-hand side `b_eq`.
  b_eq : Fin numEq → ℚ
  -- Linear projection `p : ℚ^d → ℚ^m`.
  proj : (Fin d → ℚ) →ₗ[ℚ] (Fin m → ℚ)
  -- Boundedness of the subspace polyhedron `Q`.
  bounded : IsBoundedRationalSet {y : Fin d → ℚ | A_eq *ᵥ y = b_eq ∧ ∀ j, 0 ≤ y j}
  -- Projection onto `P`.
  proj_eq : proj '' {y : Fin d → ℚ | A_eq *ᵥ y = b_eq ∧ ∀ j, 0 ≤ y j} = P

/-- **Polytope `Q = L ∩ ℚ^d_+` of a `SubspaceExtension`.** -/
def SubspaceExtension.Q {m d : ℕ} {P : Set (Fin m → ℚ)} (E : SubspaceExtension P d) :
    Set (Fin d → ℚ) :=
  {y : Fin d → ℚ | E.A_eq *ᵥ y = E.b_eq ∧ ∀ j, 0 ≤ y j}

/-- **Every `SubspaceExtension` defines an `IsRationalPolyhedron`.** -/
theorem SubspaceExtension.isRationalPolyhedron {m d : ℕ} {P : Set (Fin m → ℚ)}
    (E : SubspaceExtension P d) : IsRationalPolyhedron E.Q := by
  have hQ : E.Q =
      {y : Fin d → ℚ | E.A_eq *ᵥ y = E.b_eq ∧ (-1 : Matrix (Fin d) (Fin d) ℚ) *ᵥ y ≤ 0} := by
    ext y
    simp only [SubspaceExtension.Q, Set.mem_ofPred_eq, Matrix.neg_mulVec, Matrix.one_mulVec]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j => by change -y j ≤ 0; linarith [h2 j]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j => by have := h2 j; change -y j ≤ 0 at this; linarith⟩
  rw [hQ]
  exact eq_le_isRationalPolyhedron E.A_eq E.b_eq (-1) 0

/-- **Image membership helper for a `SubspaceExtension`.** -/
theorem SubspaceExtension.mem_proj {m d : ℕ} {P : Set (Fin m → ℚ)}
    (E : SubspaceExtension P d) {y : Fin d → ℚ} (hy : y ∈ E.Q) : E.proj y ∈ P :=
  (Set.ext_iff.mp E.proj_eq (E.proj y)).mp ⟨y, hy, rfl⟩

/-- **Coordinate-symmetric subspace extension of `P ⊆ ℚ^m` in ambient dimension `d`.** -/
structure CoordSymSubspaceExtension (G : Type*) [Group G] {m : ℕ}
    (X : Set (Fin m → ℚ)) [MulAction G (Fin m → ℚ)] (P : Set (Fin m → ℚ)) (d : ℕ)
    extends SubspaceExtension P d where
  -- Every `π ∈ G` is lifted by a coordinate permutation `σ ∈ S_d` preserving `Q` and equivariant
  -- on `Q ∩ p⁻¹(X)`.
  coord_sym : ∀ π : G, ∃ σ : Perm (Fin d),
    coordPermVec σ '' toSubspaceExtension.Q = toSubspaceExtension.Q ∧
    ∀ y ∈ toSubspaceExtension.Q, proj y ∈ X → proj (coordPermVec σ y) = π • proj y

/-- **Linear-algebra helper: every linear subspace `V ≤ (Fin f → ℚ)` is the kernel of a finite
rational matrix `M : Matrix (Fin k) (Fin f) ℚ`.** -/
theorem exists_matrix_ker_eq_submodule {f : ℕ} (V : Submodule ℚ (Fin f → ℚ)) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin f) ℚ), ∀ v : Fin f → ℚ, M *ᵥ v = 0 ↔ v ∈ V := by
  classical
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let projW : (Fin f → ℚ) →ₗ[ℚ] (Fin f → ℚ) := W.projection V hVW.symm
  let M : Matrix (Fin f) (Fin f) ℚ := Matrix.of fun i j => projW (Pi.single j 1) i
  have hMv : ∀ v : Fin f → ℚ, M *ᵥ v = projW v := by
    intro v
    have hv_sum : v = ∑ j : Fin f, v j • Pi.single j (1 : ℚ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    ext i
    conv_rhs => rw [hv_sum, map_sum, Finset.sum_apply]
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  refine ⟨f, M, fun v => ?_⟩
  rw [hMv v]
  exact Submodule.projection_apply_eq_zero_iff hVW.symm

/-- **Linear-algebra helper: extending a linear functional vanishing on `V` to `ℚ^f` with value
`1` at `s₀ ∉ V`.** -/
theorem exists_linearFunctional_eq_one_on_coset {f : ℕ} (V : Submodule ℚ (Fin f → ℚ))
    (s₀ : Fin f → ℚ) (hs₀ : s₀ ∉ V) :
    ∃ u : Fin f → ℚ, (∀ v ∈ V, u ⬝ᵥ v = 0) ∧ u ⬝ᵥ s₀ = 1 := by
  classical
  let V' : Submodule ℚ (Fin f → ℚ) := V ⊔ Submodule.span ℚ {s₀}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V'
  have hdisj : Disjoint V (Submodule.span ℚ {s₀}) := by
    rw [Submodule.disjoint_def]
    intro x hxV hxS
    rw [Submodule.mem_span_singleton] at hxS
    rcases hxS with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have hsc : s₀ = c⁻¹ • (c • s₀) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hmem : s₀ ∈ V := by rw [hsc]; exact V.smul_mem c⁻¹ hxV
      exact hs₀ hmem
  have hcomplV : IsCompl (V.comap V'.subtype) ((Submodule.span ℚ {s₀}).comap V'.subtype) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hdisj x.val hx1 hx2
    · rw [codisjoint_iff, eq_top_iff]
      intro ⟨x, hx⟩ _
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      have ha' : (⟨a, Submodule.mem_sup_left ha⟩ : V') ∈ V.comap V'.subtype := ha
      have hb' : (⟨b, Submodule.mem_sup_right hb⟩ : V') ∈
          (Submodule.span ℚ {s₀}).comap V'.subtype := hb
      exact Submodule.add_mem_sup ha' hb'
  let pS : V' →ₗ[ℚ] (Submodule.span ℚ {s₀}).comap V'.subtype :=
    Submodule.projectionOnto _ _ hcomplV.symm
  have hs₀_ne : s₀ ≠ 0 := fun h0 => hs₀ (h0 ▸ V.zero_mem)
  have hcoord : ∀ x ∈ Submodule.span ℚ {s₀}, ∃! c : ℚ, c • s₀ = x := by
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    refine ⟨c, rfl, fun c' hc' => ?_⟩
    have hsub : (c' - c) • s₀ = 0 := by rw [sub_smul, hc', sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · linarith
    · exact absurd h0 hs₀_ne
  let coordMap : (Submodule.span ℚ {s₀}).comap V'.subtype →ₗ[ℚ] ℚ :=
    { toFun := fun x => Classical.choose (hcoord x.val.val x.prop)
      map_add' := fun x y => by
        have hx : Classical.choose (hcoord x.val.val x.prop) • s₀ = x.val.val :=
          (Classical.choose_spec (hcoord x.val.val x.prop)).1
        have hy : Classical.choose (hcoord y.val.val y.prop) • s₀ = y.val.val :=
          (Classical.choose_spec (hcoord y.val.val y.prop)).1
        have hxy := (Classical.choose_spec (hcoord (x + y).val.val (x + y).prop)).2
        have hsum : (Classical.choose (hcoord x.val.val x.prop) +
            Classical.choose (hcoord y.val.val y.prop)) • s₀ = (x + y).val.val := by
          rw [add_smul, hx, hy]; rfl
        exact (hxy _ hsum).symm
      map_smul' := fun r x => by
        have hx : Classical.choose (hcoord x.val.val x.prop) • s₀ = x.val.val :=
          (Classical.choose_spec (hcoord x.val.val x.prop)).1
        have hrx := (Classical.choose_spec (hcoord (r • x).val.val (r • x).prop)).2
        have hmul : (r * Classical.choose (hcoord x.val.val x.prop)) • s₀ = (r • x).val.val := by
          rw [mul_smul, hx]; rfl
        exact (hrx _ hmul).symm }
  let φ : (Fin f → ℚ) →ₗ[ℚ] ℚ :=
    (coordMap.comp pS).comp (Submodule.projectionOnto V' W hW)
  refine ⟨fun j => φ (Pi.single j 1), ?_, ?_⟩
  · intro v hv
    have hdot : (fun j => φ (Pi.single j 1)) ⬝ᵥ v = φ v := by
      have hv_sum : v = ∑ j : Fin f, v j • Pi.single j (1 : ℚ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv_sum, map_sum]
      simp [dotProduct, map_smul, mul_comm]
    rw [hdot]
    have hv' : v ∈ V' := Submodule.mem_sup_left hv
    have hproj1 : Submodule.projectionOnto V' W hW v = ⟨v, hv'⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨v, hv'⟩
    have hproj2 : pS ⟨v, hv'⟩ = 0 :=
      Submodule.projectionOnto_apply_right hcomplV.symm ⟨⟨v, hv'⟩, hv⟩
    simp [φ, hproj1, hproj2]
  · have hdot : (fun j => φ (Pi.single j 1)) ⬝ᵥ s₀ = φ s₀ := by
      have hv_sum : s₀ = ∑ j : Fin f, s₀ j • Pi.single j (1 : ℚ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv_sum, map_sum]
      simp [dotProduct, map_smul, mul_comm]
    rw [hdot]
    have hs' : s₀ ∈ V' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self s₀)
    have hproj1 : Submodule.projectionOnto V' W hW s₀ = ⟨s₀, hs'⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨s₀, hs'⟩
    have hs_mem : (⟨s₀, hs'⟩ : V') ∈ (Submodule.span ℚ {s₀}).comap V'.subtype :=
      Submodule.mem_span_singleton_self s₀
    have hproj2 : pS ⟨s₀, hs'⟩ = ⟨⟨s₀, hs'⟩, hs_mem⟩ :=
      Submodule.projectionOnto_apply_left hcomplV.symm ⟨⟨s₀, hs'⟩, hs_mem⟩
    change coordMap (pS (Submodule.projectionOnto V' W hW s₀)) = 1
    rw [hproj1, hproj2]
    exact ((Classical.choose_spec (hcoord s₀ hs_mem)).2 1 (one_smul ℚ s₀)).symm

/-- **`Lemma 2` (Pashkovich Section 2, p. 5):** Every symmetric extension of size `f` of a
non-singleton polytope `P` (`∃ x₁ x₂ ∈ P, x₁ ≠ x₂`) induces a coordinate-symmetric subspace
extension of `P` in ambient dimension `f` (hence size at most `f`). Proved completely
constructively via invariant vertex-barycenter slack normalization (`[Pashkovich14-P2-1]`). -/
theorem lemma2_symExtension_to_coordSymSubspace {G : Type*} [Group G] {m d f : ℕ}
    {X : Set (Fin m → ℚ)} [MulAction G (Fin m → ℚ)] {P : Set (Fin m → ℚ)}
    (E : SymExtension G X P d f) (hP_nontriv : ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂) :
    Nonempty (CoordSymSubspaceExtension G X P f) := by
  classical
  obtain ⟨y_c, hyc_mem, hyc_strict, hyc_fix⟩ := vertex_barycenter_fixed_and_strict E.desc
  have hdenom_pos : ∀ i : Fin f, 0 < E.desc.b_le i - E.desc.A_le i ⬝ᵥ y_c := fun i =>
    sub_pos.mpr (hyc_strict i)
  let Φ : (Fin d → ℚ) → (Fin f → ℚ) := fun y i =>
    (E.desc.b_le i - E.desc.A_le i ⬝ᵥ y) / (E.desc.b_le i - E.desc.A_le i ⬝ᵥ y_c)
  let L_lin : (Fin d → ℚ) →ₗ[ℚ] (Fin f → ℚ) :=
    { toFun := fun v i => -(E.desc.A_le i ⬝ᵥ v) / (E.desc.b_le i - E.desc.A_le i ⬝ᵥ y_c)
      map_add' := fun u v => by
        ext i; simp only [dotProduct_add, Pi.add_apply]; ring
      map_smul' := fun c v => by
        ext i; simp only [dotProduct_smul, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]; ring }
  have hΦ_shift : ∀ y : Fin d → ℚ, Φ y = Φ y_c + L_lin (y - y_c) := by
    intro y; ext i
    simp only [Φ, L_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, dotProduct_sub]
    have hd_ne : E.desc.b_le i - E.desc.A_le i ⬝ᵥ y_c ≠ 0 := ne_of_gt (hdenom_pos i)
    field_simp [hd_ne]
    ring
  have hyc_eq : E.desc.A_eq *ᵥ y_c = E.desc.b_eq := by
    have hm := hyc_mem; rw [E.desc.eq_set] at hm; exact hm.1
  let K_eq : Submodule ℚ (Fin d → ℚ) := LinearMap.ker (Matrix.mulVecLin E.desc.A_eq)
  have hL_inj_on_K : ∀ v ∈ K_eq, L_lin v = 0 → v = 0 := by
    intro v hvK hLv
    have hAeq : E.desc.A_eq *ᵥ v = 0 := hvK
    have hAle : ∀ i : Fin f, E.desc.A_le i ⬝ᵥ v = 0 := by
      intro i
      have hi := congrFun hLv i
      simp only [L_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
      have hd_ne : E.desc.b_le i - E.desc.A_le i ⬝ᵥ y_c ≠ 0 := ne_of_gt (hdenom_pos i)
      have hneg := (div_eq_zero_iff.mp hi).resolve_right hd_ne
      linarith
    apply eq_zero_of_ray_mem_bounded E.bounded (y₀ := y_c)
    intro t _
    rw [E.desc.eq_set]
    refine ⟨?_, fun i => ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hyc_eq, hAeq, smul_zero, add_zero]
    · change E.desc.A_le i ⬝ᵥ (y_c + t • v) ≤ E.desc.b_le i
      rw [dotProduct_add, dotProduct_smul, hAle i, smul_zero, add_zero]
      exact le_of_lt (hyc_strict i)
  let V : Submodule ℚ (Fin f → ℚ) := K_eq.map L_lin
  have hΦ_yc_not_V : Φ y_c ∉ V := by
    intro hmem
    rcases Submodule.mem_map.mp hmem with ⟨v, hvK, hv_eq⟩
    let y₀ : Fin d → ℚ := y_c - v
    have hy₀_eq : E.desc.A_eq *ᵥ y₀ = E.desc.b_eq := by
      have hAv : E.desc.A_eq *ᵥ v = 0 := hvK
      rw [Matrix.mulVec_sub, hyc_eq, hAv, sub_zero]
    have hy₀_le : E.desc.A_le *ᵥ y₀ = E.desc.b_le := by
      ext i
      have h0 : Φ y₀ i = 0 := by
        have hsh := congrFun (hΦ_shift y₀) i
        have hy0_sub : y₀ - y_c = -v := by simp [y₀]
        rw [hy0_sub, map_neg, Pi.add_apply, Pi.neg_apply, hv_eq] at hsh
        linarith
      have hd_ne : E.desc.b_le i - E.desc.A_le i ⬝ᵥ y_c ≠ 0 := ne_of_gt (hdenom_pos i)
      have hnum : E.desc.b_le i - E.desc.A_le i ⬝ᵥ y₀ = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hd_ne
      change E.desc.A_le i ⬝ᵥ y₀ = E.desc.b_le i
      linarith
    have hQ_sub : ∀ y ∈ E.Q, y = y₀ := by
      intro y hy
      have hr : y - y₀ = 0 := by
        apply eq_zero_of_ray_mem_bounded E.bounded (y₀ := y₀)
        intro t ht
        have hy_ab := E.desc.mem_iff.mp hy
        refine E.desc.mem_iff.mpr ⟨?_, fun i => ?_⟩
        · have hsub_eq : E.desc.A_eq *ᵥ (y - y₀) = 0 := by
            rw [Matrix.mulVec_sub, hy_ab.1, hy₀_eq, sub_self]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hy₀_eq, hsub_eq, smul_zero, add_zero]
        · have hy0i : E.desc.A_le i ⬝ᵥ y₀ = E.desc.b_le i := congrFun hy₀_le i
          have hyi : E.desc.A_le i ⬝ᵥ y ≤ E.desc.b_le i := hy_ab.2 i
          have hsub_le : E.desc.A_le i ⬝ᵥ (y - y₀) = E.desc.A_le i ⬝ᵥ y - E.desc.b_le i := by
            rw [dotProduct_sub, hy0i]
          change E.desc.A_le i ⬝ᵥ (y₀ + t • (y - y₀)) ≤ E.desc.b_le i
          rw [dotProduct_add, dotProduct_smul, hy0i, hsub_le, smul_eq_mul]
          have hneg : t * (E.desc.A_le i ⬝ᵥ y - E.desc.b_le i) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
          linarith
      exact sub_eq_zero.mp hr
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hP_nontriv
    rw [← E.proj_eq] at hx₁ hx₂
    rcases hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases hx₂ with ⟨y₂, hy₂, rfl⟩
    exact hne (by rw [hQ_sub y₁ hy₁, hQ_sub y₂ hy₂])
  obtain ⟨k', M, hM_ker⟩ := exists_matrix_ker_eq_submodule V
  let b' : Fin k' → ℚ := M *ᵥ Φ y_c
  let Q' : Set (Fin f → ℚ) := {s | M *ᵥ s = b' ∧ ∀ i, 0 ≤ s i}
  have hQ'_eq : Φ '' E.Q = Q' := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [E.desc.eq_set] at hy
      refine ⟨?_, fun i => div_nonneg (sub_nonneg.mpr (hy.2 i)) (le_of_lt (hdenom_pos i))⟩
      have hdiff : y - y_c ∈ K_eq := by
        change E.desc.A_eq *ᵥ (y - y_c) = 0
        rw [Matrix.mulVec_sub, hy.1, hyc_eq, sub_self]
      have hLmem : L_lin (y - y_c) ∈ V := Submodule.mem_map.mpr ⟨y - y_c, hdiff, rfl⟩
      rw [hΦ_shift y, Matrix.mulVec_add, (hM_ker _).mpr hLmem, add_zero]
    · rintro ⟨hsM, hs_nn⟩
      have hsV : s - Φ y_c ∈ V := by
        rw [← hM_ker, Matrix.mulVec_sub, hsM, sub_self]
      rcases Submodule.mem_map.mp hsV with ⟨v, hvK, hv_eq⟩
      refine ⟨y_c + v, ?_, ?_⟩
      · have hΦ_yv : Φ (y_c + v) = s := by
          rw [hΦ_shift (y_c + v), add_sub_cancel_left, hv_eq, add_sub_cancel]
        rw [E.desc.eq_set]
        refine ⟨?_, fun i => ?_⟩
        · have hAv : E.desc.A_eq *ᵥ v = 0 := hvK
          rw [Matrix.mulVec_add, hyc_eq, hAv, add_zero]
        · have hsi : 0 ≤ Φ (y_c + v) i := hΦ_yv ▸ hs_nn i
          have hnum := (div_nonneg_iff.mp hsi).resolve_right
            (not_and.mpr fun _ h => not_lt_of_ge h (hdenom_pos i))
          change E.desc.A_le i ⬝ᵥ (y_c + v) ≤ E.desc.b_le i
          linarith [hnum.1]
      · rw [hΦ_shift (y_c + v), add_sub_cancel_left, hv_eq, add_sub_cancel]
  obtain ⟨u, huV, hu1⟩ := exists_linearFunctional_eq_one_on_coset V (Φ y_c) hΦ_yc_not_V
  let eVK : K_eq ≃ₗ[ℚ] V :=
    LinearEquiv.ofBijective
      { toFun := fun v => ⟨L_lin v.val, Submodule.mem_map.mpr ⟨v.val, v.prop, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add L_lin a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul L_lin c a.val) }
      ⟨fun a b h => Subtype.ext (sub_eq_zero.mp (hL_inj_on_K (a.val - b.val)
          (K_eq.sub_mem a.prop b.prop)
          (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h))),
       fun ⟨w, hw⟩ => by
         rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
         exact ⟨⟨v, hv⟩, rfl⟩⟩
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let projV : (Fin f → ℚ) →ₗ[ℚ] V := Submodule.projectionOnto V W hVW
  let linPart : (Fin f → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    ((E.proj.comp K_eq.subtype).comp eVK.symm.toLinearMap).comp projV
  let uLin : (Fin f → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun s => u ⬝ᵥ s
      map_add' := fun a b => dotProduct_add u a b
      map_smul' := fun c a => by simp [dotProduct_smul] }
  let proj' : (Fin f → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun s => linPart (s - (uLin s) • Φ y_c) + (uLin s) • E.proj y_c
      map_add' := fun a b => by
        have harg : a + b - (uLin a + uLin b) • Φ y_c =
            (a - (uLin a) • Φ y_c) + (b - (uLin b) • Φ y_c) := by
          rw [add_smul]; abel
        rw [map_add uLin, harg, map_add linPart, add_smul]
        abel
      map_smul' := fun c a => by
        have harg : c • a - (c * uLin a) • Φ y_c = c • (a - (uLin a) • Φ y_c) := by
          rw [mul_smul, smul_sub]
        change linPart (c • a - (uLin (c • a)) • Φ y_c) + (uLin (c • a)) • E.proj y_c =
          c • (linPart (a - (uLin a) • Φ y_c) + (uLin a) • E.proj y_c)
        rw [map_smul uLin, smul_eq_mul, harg, map_smul linPart, mul_smul, smul_add] }
  have hproj'_Φ : ∀ y : Fin d → ℚ, E.desc.A_eq *ᵥ y = E.desc.b_eq → proj' (Φ y) = E.proj y := by
    intro y hy
    have hdiff : y - y_c ∈ K_eq := by
      change E.desc.A_eq *ᵥ (y - y_c) = 0
      rw [Matrix.mulVec_sub, hy, hyc_eq, sub_self]
    have hLmem : L_lin (y - y_c) ∈ V := Submodule.mem_map.mpr ⟨y - y_c, hdiff, rfl⟩
    have huΦ : uLin (Φ y) = 1 := by
      rw [hΦ_shift y]
      change u ⬝ᵥ (Φ y_c + L_lin (y - y_c)) = 1
      rw [dotProduct_add, hu1, huV _ hLmem, add_zero]
    have hsub : Φ y - (uLin (Φ y)) • Φ y_c = L_lin (y - y_c) := by
      rw [huΦ, one_smul, hΦ_shift y, add_sub_cancel_left]
    have hlin_val : linPart (L_lin (y - y_c)) = E.proj (y - y_c) := by
      have hpV : projV (L_lin (y - y_c)) = eVK ⟨y - y_c, hdiff⟩ :=
        Submodule.projectionOnto_apply_left hVW ⟨L_lin (y - y_c), hLmem⟩
      change E.proj (K_eq.subtype (eVK.symm (projV (L_lin (y - y_c))))) = E.proj (y - y_c)
      rw [hpV, LinearEquiv.symm_apply_apply]
      rfl
    change linPart (Φ y - (uLin (Φ y)) • Φ y_c) + (uLin (Φ y)) • E.proj y_c = E.proj y
    rw [hsub, huΦ, one_smul, hlin_val, map_sub, sub_add_cancel]
  have hQ'_bdd : IsBoundedRationalSet Q' := by
    rcases E.bounded with ⟨M0, hM0⟩
    let boundI : Fin f → ℚ := fun i =>
      (|E.desc.b_le i| + ∑ j : Fin d, |E.desc.A_le i j| * |M0|) /
        (E.desc.b_le i - E.desc.A_le i ⬝ᵥ y_c)
    let M' : ℚ := ∑ i : Fin f, |boundI i|
    refine ⟨M', fun s hs i => ?_⟩
    rw [← hQ'_eq] at hs
    rcases hs with ⟨y, hy, rfl⟩
    have hdot_le : |E.desc.A_le i ⬝ᵥ y| ≤ ∑ j : Fin d, |E.desc.A_le i j| * |M0| := by
      calc |E.desc.A_le i ⬝ᵥ y|
          ≤ ∑ j : Fin d, |E.desc.A_le i j * y j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |E.desc.A_le i j| * |y j| :=
            Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j : Fin d, |E.desc.A_le i j| * |M0| :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (le_trans (hM0 y hy j) (le_abs_self M0)) (abs_nonneg _)
    have hnum_le : |E.desc.b_le i - E.desc.A_le i ⬝ᵥ y| ≤
        |E.desc.b_le i| + ∑ j : Fin d, |E.desc.A_le i j| * |M0| := by
      have htri : |E.desc.b_le i - E.desc.A_le i ⬝ᵥ y| ≤
          |E.desc.b_le i| + |E.desc.A_le i ⬝ᵥ y| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith
    have hi_le : |Φ y i| ≤ boundI i := by
      dsimp only [Φ, boundI]
      rw [abs_div, abs_of_pos (hdenom_pos i)]
      exact div_le_div_of_nonneg_right hnum_le (le_of_lt (hdenom_pos i))
    have hbi_le : boundI i ≤ M' :=
      le_trans (le_abs_self _) (Finset.single_le_sum (f := fun j => |boundI j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    exact le_trans hi_le hbi_le
  have hproj'_eq : proj' '' Q' = P := by
    have hEproj := Set.ext_iff.mp E.proj_eq
    ext x
    rw [← hEproj x, ← hQ'_eq, Set.image_image]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyeq : E.desc.A_eq *ᵥ y = E.desc.b_eq := (E.desc.mem_iff.mp hy).1
      exact ⟨y, hy, (hproj'_Φ y hyeq).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have hyeq : E.desc.A_eq *ᵥ y = E.desc.b_eq := (E.desc.mem_iff.mp hy).1
      exact ⟨y, hy, hproj'_Φ y hyeq⟩
  have hcoord_sym : ∀ π : G, ∃ σ : Perm (Fin f),
      coordPermVec σ '' Q' = Q' ∧
      ∀ s ∈ Q', proj' s ∈ X → proj' (coordPermVec σ s) = π • proj' s := by
    intro π
    obtain ⟨κ, hκQ, hκproj⟩ := E.sym π
    obtain ⟨σ, hσ⟩ := E.desc.facet_aut_unique κ hκQ
    have hΦ_comm : ∀ y : Fin d → ℚ, E.desc.A_eq *ᵥ y = E.desc.b_eq →
        Φ (κ.apply y) = coordPermVec σ (Φ y) := by
      intro y hy
      ext i
      obtain ⟨μ, hμ_pos, hμ_eq⟩ := hσ i
      have h1 := hμ_eq y hy
      have h2 := hμ_eq y_c hyc_eq
      rw [hyc_fix κ hκQ] at h2
      dsimp only [Φ, coordPermVec]
      rw [h1, h2]
      exact mul_div_mul_left _ _ (ne_of_gt hμ_pos)
    refine ⟨σ, ?_, ?_⟩
    · ext s
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [← hQ'_eq] at ht ⊢
        rcases ht with ⟨y, hy, rfl⟩
        have hyeq : E.desc.A_eq *ᵥ y = E.desc.b_eq := by rw [E.desc.eq_set] at hy; exact hy.1
        rw [← hΦ_comm y hyeq]
        exact ⟨κ.apply y, hκQ ▸ ⟨y, hy, rfl⟩, rfl⟩
      · intro hs
        rw [← hQ'_eq] at hs
        rcases hs with ⟨w, hw, rfl⟩
        have hw' : w ∈ κ.apply '' E.Q := hκQ.symm ▸ hw
        rcases hw' with ⟨y, hy, rfl⟩
        have hyeq : E.desc.A_eq *ᵥ y = E.desc.b_eq := by rw [E.desc.eq_set] at hy; exact hy.1
        exact ⟨Φ y, hQ'_eq ▸ ⟨y, hy, rfl⟩, (hΦ_comm y hyeq).symm⟩
    · intro s hs hsX
      rw [← hQ'_eq] at hs
      rcases hs with ⟨y, hy, rfl⟩
      have hyeq : E.desc.A_eq *ᵥ y = E.desc.b_eq := by rw [E.desc.eq_set] at hy; exact hy.1
      have hκyQ : κ.apply y ∈ E.Q := hκQ ▸ ⟨y, hy, rfl⟩
      have hκyeq : E.desc.A_eq *ᵥ κ.apply y = E.desc.b_eq := by
        rw [E.desc.eq_set] at hκyQ; exact hκyQ.1
      rw [hproj'_Φ y hyeq] at hsX ⊢
      rw [← hΦ_comm y hyeq, hproj'_Φ (κ.apply y) hκyeq]
      exact hκproj y hsX
  exact ⟨{
    numEq := k'
    A_eq := M
    b_eq := b'
    proj := proj'
    bounded := hQ'_bdd
    proj_eq := hproj'_eq
    coord_sym := hcoord_sym }⟩

end ExtensionsAndLemmas12

/-! ## Section 2: Coordinate-Symmetric Sections via Fiber-Stabilizer Averaging -/

section Sections

/-- **Coordinate-symmetric section `s : X → Q` of a subspace extension (Pashkovich Section 2,
p. 5).** -/
structure CoordSymSection (G : Type*) [Group G] {m d : ℕ}
    (X : Set (Fin m → ℚ)) [MulAction G (Fin m → ℚ)]
    (hXinv : ∀ (π : G) {x : Fin m → ℚ}, x ∈ X → π • x ∈ X)
    (Q : Set (Fin d → ℚ)) (proj : (Fin d → ℚ) →ₗ[ℚ] (Fin m → ℚ)) where
  -- Section map lifting every vertex `x ∈ X` to `s x ∈ Q`.
  toFun : X → Fin d → ℚ
  -- Every lifted point belongs to `Q`.
  mem_Q : ∀ x : X, toFun x ∈ Q
  -- Every lifted point projects back to `x`.
  proj_eq : ∀ x : X, proj (toFun x) = x.val
  -- Coordinate symmetry: every `π ∈ G` acts on `s(X)` via some coordinate permutation `κ ∈ S_d`.
  coord_sym : ∀ π : G, ∃ κ : Perm (Fin d), ∀ x : X,
    toFun ⟨π • x.val, hXinv π x.prop⟩ = coordPermVec κ (toFun x)

/-- **Every coordinate-symmetric subspace extension admits a coordinate-symmetric section
(Pashkovich Section 2, p. 5).** Proved constructively using finite order in `Perm (Fin d)` to
form the symmetry subgroup `H_Q ≤ S_d`, choosing orbit representatives on `X`, and averaging each
representative's lift over its finite fiber stabilizer in `H_Q`. -/
theorem exists_coordSymSection {G : Type*} [Group G] {m d : ℕ}
    {X : Set (Fin m → ℚ)} [MulAction G (Fin m → ℚ)]
    (hXinv : ∀ (π : G) {x : Fin m → ℚ}, x ∈ X → π • x ∈ X)
    {P : Set (Fin m → ℚ)} (hXP : X ⊆ P)
    (E : CoordSymSubspaceExtension G X P d) :
    Nonempty (CoordSymSection G X hXinv E.toSubspaceExtension.Q E.proj) := by
  classical
  let Q := E.toSubspaceExtension.Q
  -- Helper: powers of a symmetry permutation act by powers of `π`.
  have hpow : ∀ (σ : Perm (Fin d)) (π : G),
      coordPermVec σ '' Q = Q →
      (∀ y ∈ Q, E.proj y ∈ X → E.proj (coordPermVec σ y) = π • E.proj y) →
      ∀ (k : ℕ) (y : Fin d → ℚ), y ∈ Q → E.proj y ∈ X →
        coordPermVec (σ ^ k) y ∈ Q ∧ E.proj (coordPermVec (σ ^ k) y) = (π ^ k) • E.proj y := by
    intro σ π hσQ hσp k
    induction k with
    | zero =>
      intro y hyQ _
      simp [coordPermVec_one, hyQ]
    | succ k ih =>
      intro y hyQ hyX
      obtain ⟨hkQ, hkp⟩ := ih y hyQ hyX
      have hkX : E.proj (coordPermVec (σ ^ k) y) ∈ X := by
        rw [hkp]; exact hXinv (π ^ k) hyX
      rw [pow_succ', pow_succ', coordPermVec_mul, mul_smul]
      exact ⟨hσQ ▸ ⟨_, hkQ, rfl⟩, by rw [hσp _ hkQ hkX, hkp]⟩
  -- Symmetry subgroup `H_Q ≤ Perm (Fin d)`.
  let H_Q : Subgroup (Perm (Fin d)) :=
    { carrier := {σ : Perm (Fin d) | coordPermVec σ '' Q = Q ∧
        ∃ π : G, ∀ y ∈ Q, E.proj y ∈ X → E.proj (coordPermVec σ y) = π • E.proj y}
      one_mem' := ⟨by simp [coordPermVec_one], 1, fun y _ _ => by simp [coordPermVec_one]⟩
      mul_mem' := by
        rintro σ τ ⟨hσQ, π₁, hσp⟩ ⟨hτQ, π₂, hτp⟩
        refine ⟨?_, π₁ * π₂, ?_⟩
        · ext z
          constructor
          · rintro ⟨y, hy, rfl⟩
            rw [coordPermVec_mul, ← hσQ]
            exact ⟨coordPermVec τ y, by rw [← hτQ]; exact ⟨y, hy, rfl⟩, rfl⟩
          · intro hz
            rw [← hσQ] at hz
            rcases hz with ⟨w, hw, rfl⟩
            rw [← hτQ] at hw
            rcases hw with ⟨y, hy, rfl⟩
            exact ⟨y, hy, (coordPermVec_mul σ τ y).symm⟩
        · intro y hyQ hyX
          have hτyQ : coordPermVec τ y ∈ Q := hτQ ▸ ⟨y, hyQ, rfl⟩
          have hτyX : E.proj (coordPermVec τ y) ∈ X := by rw [hτp y hyQ hyX]; exact hXinv π₂ hyX
          rw [coordPermVec_mul, hσp _ hτyQ hτyX, hτp y hyQ hyX, mul_smul]
      inv_mem' := by
        rintro σ ⟨hσQ, π, hσp⟩
        have hord_pos : 0 < orderOf σ := orderOf_pos σ
        have hpow_inv : σ⁻¹ = σ ^ (orderOf σ - 1) := by
          apply mul_left_cancel (a := σ)
          rw [mul_inv_cancel, ← pow_succ', show orderOf σ - 1 + 1 = orderOf σ by omega,
            pow_orderOf_eq_one]
        have hinvQ : coordPermVec σ⁻¹ '' Q = Q := by
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩
            rw [← hσQ] at hw
            rcases hw with ⟨y, hy, rfl⟩
            rwa [← coordPermVec_mul, inv_mul_cancel, coordPermVec_one]
          · intro hz
            refine ⟨coordPermVec σ z, hσQ ▸ ⟨z, hz, rfl⟩, ?_⟩
            rw [← coordPermVec_mul, inv_mul_cancel, coordPermVec_one]
        refine ⟨hinvQ, π⁻¹, fun y hyQ hyX => ?_⟩
        have hr := (hpow σ π hσQ hσp (orderOf σ) y hyQ hyX).2
        rw [pow_orderOf_eq_one, coordPermVec_one] at hr
        have hr1 := (hpow σ π hσQ hσp (orderOf σ - 1) y hyQ hyX).2
        rw [← hpow_inv] at hr1
        rw [hr1]
        have hstep : π * π ^ (orderOf σ - 1) = π ^ orderOf σ := by
          rw [← pow_succ', show orderOf σ - 1 + 1 = orderOf σ by omega]
        calc π ^ (orderOf σ - 1) • E.proj y
            = π⁻¹ • ((π * π ^ (orderOf σ - 1)) • E.proj y) := by
              rw [mul_smul, inv_smul_smul]
          _ = π⁻¹ • ((π ^ orderOf σ) • E.proj y) := by rw [hstep]
          _ = π⁻¹ • E.proj y := by rw [← hr] }
  -- Induced action of `G` on the subtype `X`.
  let _ : MulAction G X :=
    { smul := fun π x => ⟨π • x.val, hXinv π x.prop⟩
      one_smul := fun x => Subtype.ext (one_smul G x.val)
      mul_smul := fun π₁ π₂ x => Subtype.ext (mul_smul π₁ π₂ x.val) }
  -- Choose one representative `rep x` in each `G`-orbit on `X` via `MulAction.orbitRel G X`.
  let orbitQ := Quotient (MulAction.orbitRel G X)
  let rep : orbitQ → X := fun q => Quotient.out q
  have hrep_rel : ∀ x : X, ∃ π : G, π • (rep ⟦x⟧) = x := fun x => by
    rcases Quotient.exact (Quotient.out_eq (⟦x⟧ : orbitQ)) with ⟨π, hπ⟩
    dsimp only at hπ
    refine ⟨π⁻¹, ?_⟩
    change π⁻¹ • (⟦x⟧ : orbitQ).out = x
    rw [← hπ, inv_smul_smul]
  -- For each `x₀ : X`, define its finite fiber-stabilizer subgroup `K x₀ ≤ H_Q`.
  let K : X → Subgroup H_Q := fun x₀ =>
    { carrier := {σ : H_Q | ∀ y ∈ Q, E.proj y = x₀.val → E.proj (coordPermVec σ.val y) = x₀.val}
      one_mem' := fun y _ hy => by simpa [coordPermVec_one] using hy
      mul_mem' := fun {σ τ} hσ hτ y hyQ hy => by
        have hτyQ : coordPermVec τ.val y ∈ Q := τ.prop.1 ▸ ⟨y, hyQ, rfl⟩
        have hτyp : E.proj (coordPermVec τ.val y) = x₀.val := hτ y hyQ hy
        change E.proj (coordPermVec (σ.val * τ.val) y) = x₀.val
        rw [coordPermVec_mul]
        exact hσ _ hτyQ hτyp
      inv_mem' := fun {σ} hσ y hyQ hy => by
        have hord_pos : 0 < orderOf σ := orderOf_pos σ
        have hpowK : ∀ k : ℕ, ∀ z ∈ Q, E.proj z = x₀.val →
            coordPermVec (σ.val ^ k) z ∈ Q ∧ E.proj (coordPermVec (σ.val ^ k) z) = x₀.val := by
          intro k
          induction k with
          | zero => intro z hzQ hz; simp [coordPermVec_one, hzQ, hz]
          | succ k ih =>
            intro z hzQ hz
            obtain ⟨hkQ, hkp⟩ := ih z hzQ hz
            rw [pow_succ', coordPermVec_mul]
            exact ⟨σ.prop.1 ▸ ⟨_, hkQ, rfl⟩, hσ _ hkQ hkp⟩
        have hinv_eq : σ.val⁻¹ = σ.val ^ (orderOf σ - 1) := by
          have h1 : σ⁻¹ = σ ^ (orderOf σ - 1) := by
            apply mul_left_cancel (a := σ)
            rw [mul_inv_cancel, ← pow_succ', show orderOf σ - 1 + 1 = orderOf σ by omega,
              pow_orderOf_eq_one]
          have h2 := congrArg Subtype.val h1
          simpa using h2
        change E.proj (coordPermVec σ.val⁻¹ y) = x₀.val
        rw [hinv_eq]
        exact (hpowK (orderOf σ - 1) y hyQ hy).2 }
  -- Averaged lift `sRep x₀ ∈ Q ∩ proj⁻¹(x₀)` fixed by every `σ ∈ K x₀`.
  have hex_lift : ∀ x₀ : X, ∃ y ∈ Q, E.proj y = x₀.val := fun x₀ => by
    have hxP : x₀.val ∈ E.proj '' Q := E.proj_eq.symm ▸ hXP x₀.prop
    exact hxP
  let yLift : X → Fin d → ℚ := fun x₀ => Classical.choose (hex_lift x₀)
  have hyLift_mem : ∀ x₀, yLift x₀ ∈ Q := fun x₀ => (Classical.choose_spec (hex_lift x₀)).1
  have hyLift_proj : ∀ x₀, E.proj (yLift x₀) = x₀.val := fun x₀ =>
    (Classical.choose_spec (hex_lift x₀)).2
  let sRep : X → Fin d → ℚ := fun x₀ =>
    (Fintype.card (K x₀) : ℚ)⁻¹ • ∑ σ : K x₀, coordPermVec σ.val.val (yLift x₀)
  have hsRep_spec : ∀ x₀ : X,
      sRep x₀ ∈ Q ∧ E.proj (sRep x₀) = x₀.val ∧
      ∀ σ : K x₀, coordPermVec σ.val.val (sRep x₀) = sRep x₀ := by
    intro x₀
    have hKpos : (0 : ℚ) < (Fintype.card (K x₀) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hKinv_nn : 0 ≤ (Fintype.card (K x₀) : ℚ)⁻¹ := inv_nonneg.mpr (le_of_lt hKpos)
    have hterm_Q : ∀ σ : K x₀, coordPermVec σ.val.val (yLift x₀) ∈ Q := fun σ =>
      σ.val.prop.1 ▸ ⟨yLift x₀, hyLift_mem x₀, rfl⟩
    have hterm_proj : ∀ σ : K x₀, E.proj (coordPermVec σ.val.val (yLift x₀)) = x₀.val := fun σ =>
      σ.prop (yLift x₀) (hyLift_mem x₀) (hyLift_proj x₀)
    have hmem : sRep x₀ ∈ Q := by
      refine ⟨?_, fun j => ?_⟩
      · ext r
        rw [show (E.A_eq *ᵥ sRep x₀) r =
            (Fintype.card (K x₀) : ℚ)⁻¹ *
              ∑ σ : K x₀, (E.A_eq *ᵥ coordPermVec σ.val.val (yLift x₀)) r from
          mulVec_smul_sum E.A_eq _ Finset.univ (fun σ : K x₀ => coordPermVec σ.val.val (yLift x₀)) r]
        have hall : ∀ σ ∈ (Finset.univ : Finset (K x₀)),
            (E.A_eq *ᵥ coordPermVec σ.val.val (yLift x₀)) r = E.b_eq r := fun σ _ =>
          congrFun (hterm_Q σ).1 r
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ (ne_of_gt hKpos)]
      · simp only [sRep, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        exact mul_nonneg hKinv_nn (Finset.sum_nonneg fun σ _ => (hterm_Q σ).2 j)
    have hproj : E.proj (sRep x₀) = x₀.val := by
      simp only [sRep, map_smul, map_sum]
      have hall : ∀ σ ∈ (Finset.univ : Finset (K x₀)),
          E.proj (coordPermVec σ.val.val (yLift x₀)) = x₀.val := fun σ _ => hterm_proj σ
      rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (ne_of_gt hKpos), one_smul]
    have hfix : ∀ σ : K x₀, coordPermVec σ.val.val (sRep x₀) = sRep x₀ := by
      intro σ
      dsimp only [sRep]
      rw [coordPermVec_smul, coordPermVec_sum]
      congr 1
      calc ∑ τ : K x₀, coordPermVec σ.val.val (coordPermVec τ.val.val (yLift x₀))
          = ∑ τ : K x₀, coordPermVec (σ * τ).val.val (yLift x₀) :=
            Finset.sum_congr rfl fun τ _ => (coordPermVec_mul σ.val.val τ.val.val _).symm
        _ = ∑ τ : K x₀, coordPermVec τ.val.val (yLift x₀) :=
            Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : K x₀ => coordPermVec τ.val.val (yLift x₀))
    exact ⟨hmem, hproj, hfix⟩
  -- For every `π : G`, pick a symmetry lift `liftPerm π ∈ H_Q`.
  let liftPerm : G → H_Q := fun π =>
    ⟨Classical.choose (E.coord_sym π),
      ⟨(Classical.choose_spec (E.coord_sym π)).1, π, (Classical.choose_spec (E.coord_sym π)).2⟩⟩
  have hlift_proj : ∀ (π : G) (y : Fin d → ℚ), y ∈ Q → E.proj y ∈ X →
      E.proj (coordPermVec (liftPerm π).val y) = π • E.proj y := fun π =>
    (Classical.choose_spec (E.coord_sym π)).2
  -- Define `s x := coordPermVec (liftPerm π_x).val (sRep (rep ⟦x⟧))`.
  let πOf : X → G := fun x => Classical.choose (hrep_rel x)
  have hπOf : ∀ x : X, (πOf x) • (rep ⟦x⟧) = x := fun x => Classical.choose_spec (hrep_rel x)
  let sFun : X → Fin d → ℚ := fun x => coordPermVec (liftPerm (πOf x)).val (sRep (rep ⟦x⟧))
  have hsFun_Q : ∀ x : X, sFun x ∈ Q := fun x =>
    (liftPerm (πOf x)).prop.1 ▸ ⟨sRep (rep ⟦x⟧), (hsRep_spec (rep ⟦x⟧)).1, rfl⟩
  have hsFun_proj : ∀ x : X, E.proj (sFun x) = x.val := fun x => by
    have hrep_Q := (hsRep_spec (rep ⟦x⟧)).1
    have hrep_p := (hsRep_spec (rep ⟦x⟧)).2.1
    rw [hlift_proj (πOf x) (sRep (rep ⟦x⟧)) hrep_Q (hrep_p.symm ▸ (rep ⟦x⟧).prop), hrep_p]
    exact congrArg Subtype.val (hπOf x)
  refine ⟨{
    toFun := sFun
    mem_Q := hsFun_Q
    proj_eq := hsFun_proj
    coord_sym := fun ρ => ?_ }⟩
  refine ⟨(liftPerm ρ).val, fun x => ?_⟩
  let x' : X := ρ • x
  have hq : (⟦x'⟧ : orbitQ) = ⟦x⟧ := Quotient.sound ⟨ρ, rfl⟩
  let x₀ : X := rep ⟦x⟧
  have hx₀_eq : rep ⟦x'⟧ = x₀ := by simp [x₀, hq]
  -- Show `τ := (liftPerm (πOf x'))⁻¹ * (liftPerm ρ * liftPerm (πOf x))` belongs to `K x₀`.
  let τ : H_Q := (liftPerm (πOf x'))⁻¹ * (liftPerm ρ * liftPerm (πOf x))
  have hτK : τ ∈ K x₀ := by
    intro y hyQ hyp
    have h1Q : coordPermVec (liftPerm (πOf x)).val y ∈ Q :=
      (liftPerm (πOf x)).prop.1 ▸ ⟨y, hyQ, rfl⟩
    have h1p : E.proj (coordPermVec (liftPerm (πOf x)).val y) = x.val := by
      rw [hlift_proj (πOf x) y hyQ (hyp.symm ▸ x₀.prop), hyp]
      exact congrArg Subtype.val (hπOf x)
    have h2Q : coordPermVec (liftPerm ρ * liftPerm (πOf x)).val y ∈ Q := by
      change coordPermVec ((liftPerm ρ).val * (liftPerm (πOf x)).val) y ∈ Q
      rw [coordPermVec_mul]
      exact (liftPerm ρ).prop.1 ▸ ⟨_, h1Q, rfl⟩
    have h2p : E.proj (coordPermVec (liftPerm ρ * liftPerm (πOf x)).val y) = x'.val := by
      change E.proj (coordPermVec ((liftPerm ρ).val * (liftPerm (πOf x)).val) y) = ρ • x.val
      rw [coordPermVec_mul, hlift_proj ρ _ h1Q (h1p.symm ▸ x.prop), h1p]
    -- Apply `(liftPerm (πOf x'))⁻¹`: its image on `z` with `E.proj z = x'.val` projects to `x₀.val`.
    have hinv_proj : ∀ z ∈ Q, E.proj z = x'.val →
        E.proj (coordPermVec ((liftPerm (πOf x'))⁻¹).val z) = x₀.val := by
      intro z hzQ hzp
      -- Use finite order of `liftPerm (πOf x')` in `H_Q`!
      set σ := liftPerm (πOf x')
      have hord_pos : 0 < orderOf σ := orderOf_pos σ
      have hpow_σ := hpow σ.val (πOf x') σ.prop.1 (hlift_proj (πOf x'))
      have hr := (hpow_σ (orderOf σ) z hzQ (hzp.symm ▸ x'.prop)).2
      have hσ_pow1 : σ.val ^ orderOf σ = 1 := by
        simpa only [Subgroup.coe_pow, Subgroup.coe_one] using
          congrArg Subtype.val (pow_orderOf_eq_one σ)
      rw [hσ_pow1, coordPermVec_one] at hr
      have hr1 := (hpow_σ (orderOf σ - 1) z hzQ (hzp.symm ▸ x'.prop)).2
      have hinv_pow : (σ⁻¹).val = σ.val ^ (orderOf σ - 1) := by
        have h1 : σ⁻¹ = σ ^ (orderOf σ - 1) := by
          apply mul_left_cancel (a := σ)
          rw [mul_inv_cancel, ← pow_succ', show orderOf σ - 1 + 1 = orderOf σ by omega,
            pow_orderOf_eq_one]
        simpa using congrArg Subtype.val h1
      rw [hinv_pow, hr1]
      have hmul_pow : (πOf x') * (πOf x') ^ (orderOf σ - 1) = (πOf x') ^ orderOf σ := by
        rw [← pow_succ', show orderOf σ - 1 + 1 = orderOf σ by omega]
      have hx'_eq : x'.val = (πOf x') • x₀.val := by
        have h := congrArg Subtype.val (hπOf x')
        rw [hx₀_eq] at h
        exact h.symm
      calc (πOf x') ^ (orderOf σ - 1) • E.proj z
          = (πOf x')⁻¹ • (((πOf x') * (πOf x') ^ (orderOf σ - 1)) • E.proj z) := by
            rw [mul_smul, inv_smul_smul]
        _ = (πOf x')⁻¹ • (((πOf x') ^ orderOf σ) • E.proj z) := by rw [hmul_pow]
        _ = (πOf x')⁻¹ • E.proj z := by rw [← hr]
        _ = (πOf x')⁻¹ • ((πOf x') • x₀.val) := by rw [hzp, hx'_eq]
        _ = x₀.val := inv_smul_smul (πOf x') x₀.val
    change E.proj (coordPermVec (((liftPerm (πOf x'))⁻¹).val *
      (liftPerm ρ * liftPerm (πOf x)).val) y) = x₀.val
    rw [coordPermVec_mul]
    exact hinv_proj _ h2Q h2p
  have hfix := (hsRep_spec x₀).2.2 ⟨τ, hτK⟩
  have hcomm : coordPermVec (liftPerm ρ).val (sFun x) =
      coordPermVec (liftPerm (πOf x')).val (sRep x₀) := by
    dsimp only [sFun]
    rw [← coordPermVec_mul]
    calc coordPermVec ((liftPerm ρ).val * (liftPerm (πOf x)).val) (sRep x₀)
        = coordPermVec ((liftPerm (πOf x')).val * τ.val) (sRep x₀) := by
          have h : (liftPerm (πOf x')) * τ = liftPerm ρ * liftPerm (πOf x) := by
            simp [τ]
          have h' := congrArg Subtype.val h
          simpa using congrArg (fun p => coordPermVec p (sRep x₀)) h'.symm
      _ = coordPermVec (liftPerm (πOf x')).val (coordPermVec τ.val (sRep x₀)) :=
          coordPermVec_mul _ _ _
      _ = coordPermVec (liftPerm (πOf x')).val (sRep x₀) := by rw [hfix]
  change sFun x' = coordPermVec (liftPerm ρ).val (sFun x)
  rw [hcomm]
  simp only [sFun, hx₀_eq]

end Sections

/-! ## Section 3: Farkas Non-Feasibility Equations (5)–(6) and Singleton Refutation -/

section FarkasEquations56

/-- **Farkas decomposition of a valid inequality on a subspace extension.**
Anchored directly on `PNP.RationalPolyhedronBitSizeCore.farkas_affine_iff`: whenever
`Q = {y | A_eq *ᵥ y = b_eq ∧ 0 ≤ y}` is nonempty and `a ⬝ᵥ p y ≤ b` holds on `Q`, there exist
nonnegative `w : Fin d → ℚ` and `α ≥ 0` such that `b - a ⬝ᵥ p y = α + w ⬝ᵥ y` for all `y ∈ Q`. -/
theorem farkas_subspace_valid_ineq {k d m : ℕ}
    (A_eq : Matrix (Fin k) (Fin d) ℚ) (b_eq : Fin k → ℚ)
    (proj : (Fin d → ℚ) →ₗ[ℚ] (Fin m → ℚ))
    (a : Fin m → ℚ) (b : ℚ)
    (hne : ∃ y₀ : Fin d → ℚ, A_eq *ᵥ y₀ = b_eq ∧ ∀ j, 0 ≤ y₀ j)
    (hvalid : ∀ y : Fin d → ℚ, A_eq *ᵥ y = b_eq → (∀ j, 0 ≤ y j) → a ⬝ᵥ proj y ≤ b) :
    ∃ (w : Fin d → ℚ) (α : ℚ), (∀ j, 0 ≤ w j) ∧ 0 ≤ α ∧
      ∀ y : Fin d → ℚ, A_eq *ᵥ y = b_eq → b - a ⬝ᵥ proj y = α + w ⬝ᵥ y := by
  let idx : Fin (k + k + d) ≃ (Fin k ⊕ Fin k) ⊕ Fin d :=
    (finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let A_row : (Fin k ⊕ Fin k) ⊕ Fin d → Fin d → ℚ
    | Sum.inl (Sum.inl i) => A_eq i
    | Sum.inl (Sum.inr i) => -(A_eq i)
    | Sum.inr j => -(Pi.single j 1)
  let rhs_row : (Fin k ⊕ Fin k) ⊕ Fin d → ℚ
    | Sum.inl (Sum.inl i) => b_eq i
    | Sum.inl (Sum.inr i) => -(b_eq i)
    | Sum.inr _ => 0
  let A : Matrix (Fin (k + k + d)) (Fin d) ℚ := Matrix.of fun r => A_row (idx r)
  let rhs : Fin (k + k + d) → ℚ := fun r => rhs_row (idx r)
  let c : Fin d → ℚ := fun j => a ⬝ᵥ proj (Pi.single j 1)
  have hc_dot : ∀ y : Fin d → ℚ, c ⬝ᵥ y = a ⬝ᵥ proj y := by
    intro y
    have hy_sum : y = ∑ j : Fin d, y j • Pi.single j (1 : ℚ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy_sum, map_sum, dotProduct_sum]
    simp only [dotProduct, c]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hmem_iff : ∀ y : Fin d → ℚ, A *ᵥ y ≤ rhs ↔ A_eq *ᵥ y = b_eq ∧ ∀ j, 0 ≤ y j := by
    intro y
    constructor
    · intro hA
      refine ⟨?_, ?_⟩
      · ext i
        have h1 := hA (idx.symm (Sum.inl (Sum.inl i)))
        have h2 := hA (idx.symm (Sum.inl (Sum.inr i)))
        simp only [A, rhs, Matrix.mulVec, Matrix.of_apply, Equiv.apply_symm_apply,
          A_row, rhs_row] at h1 h2
        rw [neg_dotProduct] at h2
        change A_eq i ⬝ᵥ y = b_eq i
        linarith
      · intro j
        have h3 := hA (idx.symm (Sum.inr j))
        simp only [A, rhs, Matrix.mulVec, Matrix.of_apply, Equiv.apply_symm_apply,
          A_row, rhs_row] at h3
        rw [neg_dotProduct, single_dotProduct, one_mul] at h3
        linarith
    · rintro ⟨heq, hnn⟩ r
      change A_row (idx r) ⬝ᵥ y ≤ rhs_row (idx r)
      cases hidx : idx r with
      | inl s =>
        cases s with
        | inl i => exact le_of_eq (congrFun heq i)
        | inr i =>
          change (-(A_eq i)) ⬝ᵥ y ≤ -(b_eq i)
          rw [neg_dotProduct]
          exact neg_le_neg (le_of_eq (congrFun heq i).symm)
      | inr j =>
        change (-(Pi.single j (1 : ℚ))) ⬝ᵥ y ≤ 0
        rw [neg_dotProduct, single_dotProduct, one_mul]
        linarith [hnn j]
  have hne' : ∃ y₀ : Fin d → ℚ, A *ᵥ y₀ ≤ rhs := by
    rcases hne with ⟨y₀, h1, h2⟩
    exact ⟨y₀, (hmem_iff y₀).mpr ⟨h1, h2⟩⟩
  have himp : ∀ y : Fin d → ℚ, A *ᵥ y ≤ rhs → c ⬝ᵥ y ≤ b := by
    intro y hy
    rw [hc_dot y]
    have h12 := (hmem_iff y).mp hy
    exact hvalid y h12.1 h12.2
  obtain ⟨u, hu_nn, hAu, hurhs⟩ := (farkas_affine_iff A rhs c b hne').mp himp
  let z : Fin k → ℚ := fun i =>
    u (idx.symm (Sum.inl (Sum.inl i))) - u (idx.symm (Sum.inl (Sum.inr i)))
  let w : Fin d → ℚ := fun j => u (idx.symm (Sum.inr j))
  have hsum_idx : ∀ f : Fin (k + k + d) → ℚ,
      ∑ r : Fin (k + k + d), f r =
        (∑ i : Fin k, f (idx.symm (Sum.inl (Sum.inl i)))) +
        (∑ i : Fin k, f (idx.symm (Sum.inl (Sum.inr i)))) +
        (∑ j : Fin d, f (idx.symm (Sum.inr j))) := by
    intro f
    rw [← Equiv.sum_comp idx.symm, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hAz_eq : ∀ j : Fin d, (A_eqᵀ *ᵥ z) j - w j = c j := by
    intro j
    have hj := congrFun hAu j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj ⊢
    rw [hsum_idx] at hj
    have h1 : ∀ i : Fin k, A (idx.symm (Sum.inl (Sum.inl i))) j = A_eq i j := fun i => by
      simp [A, A_row]
    have h2 : ∀ i : Fin k, A (idx.symm (Sum.inl (Sum.inr i))) j = -(A_eq i j) := fun i => by
      simp [A, A_row]
    have h3 : ∑ l : Fin d, A (idx.symm (Sum.inr l)) j * u (idx.symm (Sum.inr l)) = -w j := by
      have hterm : ∀ l : Fin d,
          A (idx.symm (Sum.inr l)) j * u (idx.symm (Sum.inr l)) =
            if j = l then -w l else 0 := by
        intro l
        simp only [A, Matrix.of_apply, Equiv.apply_symm_apply, A_row, Pi.neg_apply,
          Pi.single_apply, w]
        by_cases hjl : j = l
        · subst hjl; simp
        · simp [hjl]
      rw [Finset.sum_congr rfl (fun l _ => hterm l)]
      simp
    simp only [h1, h2] at hj
    rw [h3] at hj
    have hcomb : ∑ i : Fin k, A_eq i j * z i =
        (∑ i : Fin k, A_eq i j * u (idx.symm (Sum.inl (Sum.inl i)))) +
        (∑ i : Fin k, -(A_eq i j) * u (idx.symm (Sum.inl (Sum.inr i)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [z]; ring
    linarith
  have hzb : z ⬝ᵥ b_eq ≤ b := by
    have hdot : u ⬝ᵥ rhs = z ⬝ᵥ b_eq := by
      simp only [dotProduct]
      rw [hsum_idx]
      have h1 : ∀ i : Fin k, rhs (idx.symm (Sum.inl (Sum.inl i))) = b_eq i := fun i => by
        simp [rhs, rhs_row]
      have h2 : ∀ i : Fin k, rhs (idx.symm (Sum.inl (Sum.inr i))) = -(b_eq i) := fun i => by
        simp [rhs, rhs_row]
      have h3 : ∀ j : Fin d, rhs (idx.symm (Sum.inr j)) = 0 := fun j => by
        simp [rhs, rhs_row]
      simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [z]; ring
    linarith
  refine ⟨w, b - z ⬝ᵥ b_eq, fun j => hu_nn _, sub_nonneg.mpr hzb, fun y hy => ?_⟩
  have hcy : c ⬝ᵥ y = (A_eqᵀ *ᵥ z) ⬝ᵥ y - w ⬝ᵥ y := by
    have hc_eq : c = A_eqᵀ *ᵥ z - w := by ext j; exact (hAz_eq j).symm
    rw [hc_eq, sub_dotProduct]
  have htrans : (A_eqᵀ *ᵥ z) ⬝ᵥ y = z ⬝ᵥ (A_eq *ᵥ y) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← hc_dot y, hcy, htrans, hy]
  ring

/-- **Unit-weight functional on every bounded subspace polyhedron `Q ≠ {0}` (`[Pashkovich14-E3]`).**
Anchored directly on `PNP.RationalPolyhedronBitSizeCore.farkas_homogeneous_iff`: if
`Q = {y | A_eq *ᵥ y = b_eq ∧ 0 ≤ y}` is bounded and contains a nonzero point `y₁ ∈ Q`, then
there exists `w₀ ≥ 0` such that `w₀ ⬝ᵥ y = 1` for every `y ∈ Q`. -/
theorem farkas_bounded_ne_zero_unit_weight {k d : ℕ}
    (A_eq : Matrix (Fin k) (Fin d) ℚ) (b_eq : Fin k → ℚ)
    (hbdd : IsBoundedRationalSet {y : Fin d → ℚ | A_eq *ᵥ y = b_eq ∧ ∀ j, 0 ≤ y j})
    (hne0 : ∃ y₁ : Fin d → ℚ, A_eq *ᵥ y₁ = b_eq ∧ (∀ j, 0 ≤ y₁ j) ∧ y₁ ≠ 0) :
    ∃ w₀ : Fin d → ℚ, (∀ j, 0 ≤ w₀ j) ∧
      ∀ y : Fin d → ℚ, A_eq *ᵥ y = b_eq → w₀ ⬝ᵥ y = 1 := by
  let idx : Fin (k + k + d) ≃ (Fin k ⊕ Fin k) ⊕ Fin d :=
    (finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  -- Variables `z : Fin (d + 1) → ℚ` represent `(t, v)` via `t = z 0`, `v = Fin.tail z`.
  let M : Matrix (Fin (k + k + d)) (Fin (d + 1)) ℚ :=
    Matrix.of fun r =>
      match idx r with
      | Sum.inl (Sum.inl i) => Fin.cons (-(b_eq i)) (A_eq i)
      | Sum.inl (Sum.inr i) => Fin.cons (b_eq i) (-(A_eq i))
      | Sum.inr j => Fin.cons 0 (-(Pi.single j 1))
  let c' : Fin (d + 1) → ℚ := Fin.cons (-1) 0
  have hhom : ∀ z : Fin (d + 1) → ℚ, M *ᵥ z ≤ 0 → c' ⬝ᵥ z ≤ 0 := by
    intro z hz
    let t : ℚ := z 0
    let v : Fin d → ℚ := Fin.tail z
    have hv_eq : A_eq *ᵥ v = t • b_eq := by
      ext i
      have h1 := hz (idx.symm (Sum.inl (Sum.inl i)))
      have h2 := hz (idx.symm (Sum.inl (Sum.inr i)))
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.apply_symm_apply,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply] at h1 h2
      have hv1 : -(b_eq i) * t + A_eq i ⬝ᵥ v ≤ 0 := h1
      have hv2 : b_eq i * t + (-(A_eq i)) ⬝ᵥ v ≤ 0 := h2
      rw [neg_dotProduct] at hv2
      change A_eq i ⬝ᵥ v = t * b_eq i
      linarith
    have hv_nn : ∀ j : Fin d, 0 ≤ v j := by
      intro j
      have h3 := hz (idx.symm (Sum.inr j))
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.apply_symm_apply,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_mul, zero_add] at h3
      have hv3 : (-(Pi.single j (1 : ℚ))) ⬝ᵥ v ≤ 0 := h3
      rw [neg_dotProduct, single_dotProduct, one_mul] at hv3
      linarith
    have hc'z : c' ⬝ᵥ z = -t := by
      simp [c', t, dotProduct, Fin.sum_univ_succ]
    rw [hc'z]
    -- Must have `0 ≤ t`, else `r = v + (-t) • y₁` is a nonzero recession ray of `Q`!
    by_contra ht_neg
    have ht_lt : t < 0 := by linarith
    obtain ⟨y₁, hy₁_eq, hy₁_nn, hy₁_ne⟩ := hne0
    let r : Fin d → ℚ := v + (-t) • y₁
    have hr0 : r = 0 := by
      apply eq_zero_of_ray_mem_bounded hbdd (y₀ := y₁)
      intro s hs
      refine ⟨?_, fun j => ?_⟩
      · have hAr : A_eq *ᵥ r = 0 := by
          simp only [r, Matrix.mulVec_add, Matrix.mulVec_smul, hv_eq, hy₁_eq]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hy₁_eq, hAr, smul_zero, add_zero]
      · have hrj : 0 ≤ r j := add_nonneg (hv_nn j) (mul_nonneg (by linarith) (hy₁_nn j))
        exact add_nonneg (hy₁_nn j) (mul_nonneg hs hrj)
    apply hy₁_ne
    ext j
    have hrj0 : v j + (-t) * y₁ j = 0 := congrFun hr0 j
    have h1 : 0 ≤ v j := hv_nn j
    have h2 : 0 ≤ (-t) * y₁ j := mul_nonneg (by linarith) (hy₁_nn j)
    have hmul0 : (-t) * y₁ j = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (by linarith)
  obtain ⟨u, hu_nn, hMu⟩ := (farkas_homogeneous_iff M c').mp hhom
  let z₀ : Fin k → ℚ := fun i =>
    u (idx.symm (Sum.inl (Sum.inl i))) - u (idx.symm (Sum.inl (Sum.inr i)))
  let w₀ : Fin d → ℚ := fun j => u (idx.symm (Sum.inr j))
  have hsum_idx : ∀ f : Fin (k + k + d) → ℚ,
      ∑ r : Fin (k + k + d), f r =
        (∑ i : Fin k, f (idx.symm (Sum.inl (Sum.inl i)))) +
        (∑ i : Fin k, f (idx.symm (Sum.inl (Sum.inr i)))) +
        (∑ j : Fin d, f (idx.symm (Sum.inr j))) := by
    intro f
    rw [← Equiv.sum_comp idx.symm, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hw₀_eq : A_eqᵀ *ᵥ z₀ = w₀ := by
    ext j
    have hj := congrFun hMu j.succ
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, c', Fin.cons_succ,
      Pi.zero_apply] at hj ⊢
    rw [hsum_idx] at hj
    have h1 : ∀ i : Fin k, M (idx.symm (Sum.inl (Sum.inl i))) j.succ = A_eq i j := fun i => by
      simp [M]
    have h2 : ∀ i : Fin k, M (idx.symm (Sum.inl (Sum.inr i))) j.succ = -(A_eq i j) := fun i => by
      simp [M]
    have h3 : ∑ l : Fin d, M (idx.symm (Sum.inr l)) j.succ * u (idx.symm (Sum.inr l)) = -w₀ j := by
      have hterm : ∀ l : Fin d,
          M (idx.symm (Sum.inr l)) j.succ * u (idx.symm (Sum.inr l)) =
            if j = l then -w₀ l else 0 := by
        intro l
        simp only [M, Matrix.of_apply, Equiv.apply_symm_apply, Fin.cons_succ, Pi.neg_apply,
          Pi.single_apply, w₀]
        by_cases hjl : j = l
        · subst hjl; simp
        · simp [hjl]
      rw [Finset.sum_congr rfl (fun l _ => hterm l)]
      simp
    simp only [h1, h2] at hj
    rw [h3] at hj
    have hcomb : ∑ i : Fin k, A_eq i j * z₀ i =
        (∑ i : Fin k, A_eq i j * u (idx.symm (Sum.inl (Sum.inl i)))) +
        (∑ i : Fin k, -(A_eq i j) * u (idx.symm (Sum.inl (Sum.inr i)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [z₀]; ring
    linarith
  have hz₀b : z₀ ⬝ᵥ b_eq = 1 := by
    have h0 := congrFun hMu 0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, c', Fin.cons_zero] at h0
    rw [hsum_idx] at h0
    have h1 : ∀ i : Fin k, M (idx.symm (Sum.inl (Sum.inl i))) 0 = -(b_eq i) := fun i => by simp [M]
    have h2 : ∀ i : Fin k, M (idx.symm (Sum.inl (Sum.inr i))) 0 = b_eq i := fun i => by simp [M]
    have h3 : ∀ j : Fin d, M (idx.symm (Sum.inr j)) 0 = 0 := fun j => by simp [M]
    simp only [h1, h2, h3, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hcomb : z₀ ⬝ᵥ b_eq =
        -((∑ i : Fin k, -(b_eq i) * u (idx.symm (Sum.inl (Sum.inl i)))) +
          (∑ i : Fin k, b_eq i * u (idx.symm (Sum.inl (Sum.inr i))))) := by
      simp only [dotProduct]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [z₀]; ring
    linarith
  refine ⟨w₀, fun j => hu_nn _, fun y hy => ?_⟩
  have htrans : (A_eqᵀ *ᵥ z₀) ⬝ᵥ y = z₀ ⬝ᵥ (A_eq *ᵥ y) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← hw₀_eq, htrans, hy, hz₀b]

/-- **Pashkovich Equations (5)–(6) non-feasibility (`∑ λ_x ≥ 0` form).**
For any nonempty subspace extension `E` of `P`, any finite set of vertices `X_fin` with section
`s`, and any valid inequality `a ⬝ᵥ x ≤ b` on `P`, there is no weight vector `λ` with
`∑_{x ∈ X_fin} λ x ≥ 0` satisfying both Eq. (5) and Eq. (6). -/
theorem farkas_eq5_eq6_unsat_of_sum_nonneg {m d : ℕ} {P : Set (Fin m → ℚ)}
    (E : SubspaceExtension P d) (X_fin : Finset (Fin m → ℚ))
    (s : (Fin m → ℚ) → Fin d → ℚ)
    (hsQ : ∀ x ∈ X_fin, s x ∈ E.Q) (hsp : ∀ x ∈ X_fin, E.proj (s x) = x)
    (a : Fin m → ℚ) (b : ℚ) (hvalid : ∀ x ∈ P, a ⬝ᵥ x ≤ b)
    (lam : (Fin m → ℚ) → ℚ)
    (hsum_nn : 0 ≤ ∑ x ∈ X_fin, lam x)
    (heq5 : ∀ j : Fin d, 0 ≤ ∑ x ∈ X_fin, s x j * lam x) :
    0 ≤ ∑ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x := by
  by_cases hX : X_fin.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX
    have hne : ∃ y₀ : Fin d → ℚ, E.A_eq *ᵥ y₀ = E.b_eq ∧ ∀ j, 0 ≤ y₀ j :=
      ⟨s x₀, hsQ x₀ hx₀⟩
    have hvalQ : ∀ y : Fin d → ℚ, E.A_eq *ᵥ y = E.b_eq → (∀ j, 0 ≤ y j) →
        a ⬝ᵥ E.proj y ≤ b := fun y h1 h2 => hvalid (E.proj y) (E.mem_proj ⟨h1, h2⟩)
    obtain ⟨w, α, hw_nn, hα_nn, hdecomp⟩ :=
      farkas_subspace_valid_ineq E.A_eq E.b_eq E.proj a b hne hvalQ
    have hrew : ∑ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x =
        α * (∑ x ∈ X_fin, lam x) + ∑ j : Fin d, w j * (∑ x ∈ X_fin, s x j * lam x) := by
      have h1 : ∀ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x =
          α * lam x + ∑ j : Fin d, w j * (s x j * lam x) := by
        intro x hx
        have hdecomp_x : b - a ⬝ᵥ x = α + w ⬝ᵥ s x := by
          conv_lhs => rw [← hsp x hx]
          exact hdecomp (s x) (hsQ x hx).1
        rw [hdecomp_x]
        simp only [dotProduct, add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    rw [hrew]
    exact add_nonneg (mul_nonneg hα_nn hsum_nn)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn j) (heq5 j))
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    simp [hX]

/-- **Pashkovich Equations (5)–(6) non-feasibility (bounded `Q ≠ {0}` form, `[Pashkovich14-E3]`).**
When the bounded subspace extension `E` satisfies `E.Q ≠ {0}` (in particular whenever `P` has at
least two distinct points or a nonzero point), Eq. (5) implies `∑ (b - a ⬝ᵥ x) λ_x ≥ 0` for
EVERY weight vector `λ` (without needing `∑ λ_x ≥ 0`), refuting Eq. (6). -/
theorem farkas_eq5_eq6_unsat_of_ne_zero {m d : ℕ} {P : Set (Fin m → ℚ)}
    (E : SubspaceExtension P d) (hne0 : ∃ y₁ ∈ E.Q, y₁ ≠ 0)
    (X_fin : Finset (Fin m → ℚ))
    (s : (Fin m → ℚ) → Fin d → ℚ)
    (hsQ : ∀ x ∈ X_fin, s x ∈ E.Q) (hsp : ∀ x ∈ X_fin, E.proj (s x) = x)
    (a : Fin m → ℚ) (b : ℚ) (hvalid : ∀ x ∈ P, a ⬝ᵥ x ≤ b)
    (lam : (Fin m → ℚ) → ℚ)
    (heq5 : ∀ j : Fin d, 0 ≤ ∑ x ∈ X_fin, s x j * lam x) :
    0 ≤ ∑ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x := by
  obtain ⟨y₁, hy₁, hy₁_ne⟩ := hne0
  have hvalQ : ∀ y : Fin d → ℚ, E.A_eq *ᵥ y = E.b_eq → (∀ j, 0 ≤ y j) →
      a ⬝ᵥ E.proj y ≤ b := fun y h1 h2 => hvalid (E.proj y) (E.mem_proj ⟨h1, h2⟩)
  obtain ⟨w, α, hw_nn, hα_nn, hdecomp⟩ :=
    farkas_subspace_valid_ineq E.A_eq E.b_eq E.proj a b ⟨y₁, hy₁⟩ hvalQ
  obtain ⟨w₀, hw₀_nn, hw₀_one⟩ :=
    farkas_bounded_ne_zero_unit_weight E.A_eq E.b_eq E.bounded ⟨y₁, hy₁.1, hy₁.2, hy₁_ne⟩
  let w' : Fin d → ℚ := fun j => w j + α * w₀ j
  have hw'_nn : ∀ j, 0 ≤ w' j := fun j => add_nonneg (hw_nn j) (mul_nonneg hα_nn (hw₀_nn j))
  have hrew : ∑ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x =
      ∑ j : Fin d, w' j * (∑ x ∈ X_fin, s x j * lam x) := by
    have h1 : ∀ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x =
        ∑ j : Fin d, w' j * (s x j * lam x) := by
      intro x hx
      have hdecomp_x : b - a ⬝ᵥ x = α + w ⬝ᵥ s x := by
        conv_lhs => rw [← hsp x hx]
        exact hdecomp (s x) (hsQ x hx).1
      have h1' : α = α * (w₀ ⬝ᵥ s x) := by rw [hw₀_one (s x) (hsQ x hx).1, mul_one]
      rw [hdecomp_x, h1']
      simp only [dotProduct, w', Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
  rw [hrew]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hw'_nn j) (heq5 j)

/-- **Erratum `[Pashkovich14-E3]` refutation:** On the degenerate singleton subspace extension
`P = {0}, Q = {0} ⊆ ℚ^1_+` with valid inequality `0 ⬝ᵥ x ≤ 1`, the weight `λ(0) = -1` satisfies
BOTH Eq. (5) (`0 ≥ 0`) and Eq. (6) (`-1 < 0`), proving that `Q ≠ {0}` (or `∑ λ_x ≥ 0`) is
strictly necessary. -/
theorem singleton_zero_refutes_unguarded_eq5_eq6 :
    ∃ (E : SubspaceExtension ({(0 : Fin 1 → ℚ)} : Set (Fin 1 → ℚ)) 1)
      (X_fin : Finset (Fin 1 → ℚ)) (s : (Fin 1 → ℚ) → Fin 1 → ℚ)
      (a : Fin 1 → ℚ) (b : ℚ) (lam : (Fin 1 → ℚ) → ℚ),
      (∀ x ∈ X_fin, s x ∈ E.Q ∧ E.proj (s x) = x) ∧
      (∀ x ∈ ({(0 : Fin 1 → ℚ)} : Set (Fin 1 → ℚ)), a ⬝ᵥ x ≤ b) ∧
      (∀ j : Fin 1, 0 ≤ ∑ x ∈ X_fin, s x j * lam x) ∧
      (∑ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x < 0) := by
  let E : SubspaceExtension ({(0 : Fin 1 → ℚ)} : Set (Fin 1 → ℚ)) 1 :=
    { numEq := 1
      A_eq := (1 : Matrix (Fin 1) (Fin 1) ℚ)
      b_eq := 0
      proj := LinearMap.id
      bounded := ⟨0, fun y hy j => by
        have h0 : y = 0 := by simpa using hy.1
        simp [h0]⟩
      proj_eq := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.id_coe, id_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨y, ⟨h1, _⟩, rfl⟩; simpa using h1
        · rintro rfl; exact ⟨0, ⟨by simp, fun _ => le_rfl⟩, rfl⟩ }
  refine ⟨E, {0}, fun _ => 0, 0, 1, fun _ => -1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨⟨by simp [E], fun _ => le_rfl⟩, rfl⟩
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]; norm_num
  · intro j; simp
  · norm_num

end FarkasEquations56

/-! ## Section 4: `S_n`-Action, `Lemma 4`, `Theorem 5`, and `Theorem 6` -/

section OrbitPartitionAndTheorems56

/-- **Left action of `S_n` permuting the first `n` coordinates of `ℚ^(n + m)`.**
Maps `(x₁, ..., x_n, z₁, ..., z_m)` to `(x_{π⁻¹(1)}, ..., x_{π⁻¹(n)}, z₁, ..., z_m)`. -/
def permFirstN {n m : ℕ} (π : Perm (Fin n)) (x : Fin (n + m) → ℚ) : Fin (n + m) → ℚ :=
  Fin.addCases (fun v => x (Fin.castAdd m (π⁻¹ v))) (fun k => x (Fin.natAdd n k))

/-- **`permFirstN` on the first `n` coordinates.** -/
@[simp]
theorem permFirstN_castAdd {n m : ℕ} (π : Perm (Fin n)) (x : Fin (n + m) → ℚ) (v : Fin n) :
    permFirstN π x (Fin.castAdd m v) = x (Fin.castAdd m (π⁻¹ v)) := by
  simp [permFirstN]

/-- **`permFirstN` fixes the last `m` coordinates.** -/
@[simp]
theorem permFirstN_natAdd {n m : ℕ} (π : Perm (Fin n)) (x : Fin (n + m) → ℚ) (k : Fin m) :
    permFirstN π x (Fin.natAdd n k) = x (Fin.natAdd n k) := by
  simp [permFirstN]

/-- **`permFirstN 1 x = x`.** -/
theorem permFirstN_one {n m : ℕ} (x : Fin (n + m) → ℚ) : permFirstN 1 x = x := by
  ext i
  refine Fin.addCases (fun v => by simp) (fun k => by simp) i

/-- **`permFirstN (π * σ) x = permFirstN π (permFirstN σ x)`.** -/
theorem permFirstN_mul {n m : ℕ} (π σ : Perm (Fin n)) (x : Fin (n + m) → ℚ) :
    permFirstN (π * σ) x = permFirstN π (permFirstN σ x) := by
  ext i
  refine Fin.addCases (fun v => by simp) (fun k => by simp) i

/-- **`MulAction` instance for `Perm (Fin n)` acting on `Fin (n + m) → ℚ` by `permFirstN`.** -/
@[instance_reducible]
def permFirstNMulAction (n m : ℕ) : MulAction (Perm (Fin n)) (Fin (n + m) → ℚ) where
  smul := permFirstN
  one_smul := permFirstN_one
  mul_smul := permFirstN_mul

attribute [scoped instance] permFirstNMulAction

/-- **Component isotropy subgroup `iso(s_j) ≤ S_n` (Pashkovich Section 2, p. 6).** -/
def compIso {n m d : ℕ} {X : Set (Fin (n + m) → ℚ)}
    (hXinv : ∀ (π : Perm (Fin n)) {x}, x ∈ X → permFirstN π x ∈ X)
    {Q : Set (Fin d → ℚ)} {proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ)}
    (s : CoordSymSection (Perm (Fin n)) X hXinv Q proj)
    (j : Fin d) : Subgroup (Perm (Fin n)) where
  carrier := {π : Perm (Fin n) | ∀ x : X, s.toFun ⟨permFirstN π x.val, hXinv π x.prop⟩ j = s.toFun x j}
  one_mem' := fun x => by
    have h1 : (⟨permFirstN 1 x.val, hXinv 1 x.prop⟩ : X) = x := Subtype.ext (permFirstN_one x.val)
    rw [h1]
  mul_mem' := fun {π σ} hπ hσ x => by
    have h1 : (⟨permFirstN (π * σ) x.val, hXinv (π * σ) x.prop⟩ : X) =
        ⟨permFirstN π (permFirstN σ x.val), hXinv π (hXinv σ x.prop)⟩ :=
      Subtype.ext (permFirstN_mul π σ x.val)
    rw [h1, hπ ⟨permFirstN σ x.val, hXinv σ x.prop⟩, hσ x]
  inv_mem' := fun {π} hπ x => by
    have h1 : x = ⟨permFirstN π (permFirstN π⁻¹ x.val), hXinv π (hXinv π⁻¹ x.prop)⟩ :=
      Subtype.ext (by dsimp only; rw [← permFirstN_mul, mul_inv_cancel, permFirstN_one])
    conv_rhs => rw [h1]
    exact (hπ ⟨permFirstN π⁻¹ x.val, hXinv π⁻¹ x.prop⟩).symm

/-- **Index bound `(S_n : iso(s_j)) ≤ d` (Pashkovich Section 2, p. 6).**
The left-action orbit of component function `s_j` lies inside `{s_0, ..., s_{d-1}}`, so the
index of its isotropy group is at most `d`. -/
theorem compIso_index_le {n m d : ℕ} {X : Set (Fin (n + m) → ℚ)}
    (hXinv : ∀ (π : Perm (Fin n)) {x}, x ∈ X → permFirstN π x ∈ X)
    {Q : Set (Fin d → ℚ)} {proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ)}
    (s : CoordSymSection (Perm (Fin n)) X hXinv Q proj)
    (j : Fin d) : (compIso hXinv s j).index ≤ d := by
  classical
  let f : Perm (Fin n) → (X → ℚ) := fun π x =>
    s.toFun ⟨permFirstN π⁻¹ x.val, hXinv π⁻¹ x.prop⟩ j
  have hf_eq : ∀ π σ : Perm (Fin n), f π = f σ ↔ π⁻¹ * σ ∈ compIso hXinv s j := by
    intro π σ
    constructor
    · intro heq x
      have hx := congrFun heq ⟨permFirstN σ x.val, hXinv σ x.prop⟩
      dsimp only [f] at hx
      have h1 : (⟨permFirstN π⁻¹ (permFirstN σ x.val), hXinv π⁻¹ (hXinv σ x.prop)⟩ : X) =
          ⟨permFirstN (π⁻¹ * σ) x.val, hXinv (π⁻¹ * σ) x.prop⟩ :=
        Subtype.ext (permFirstN_mul π⁻¹ σ x.val).symm
      have h2 : (⟨permFirstN σ⁻¹ (permFirstN σ x.val), hXinv σ⁻¹ (hXinv σ x.prop)⟩ : X) = x :=
        Subtype.ext (by dsimp only; rw [← permFirstN_mul, inv_mul_cancel, permFirstN_one])
      rw [h1, h2] at hx
      exact hx
    · intro hmem
      funext x
      have hx := hmem ⟨permFirstN σ⁻¹ x.val, hXinv σ⁻¹ x.prop⟩
      have h1 : (⟨permFirstN (π⁻¹ * σ) (permFirstN σ⁻¹ x.val),
          hXinv (π⁻¹ * σ) (hXinv σ⁻¹ x.prop)⟩ : X) =
          ⟨permFirstN π⁻¹ x.val, hXinv π⁻¹ x.prop⟩ :=
        Subtype.ext (by dsimp only; rw [← permFirstN_mul, mul_assoc, mul_inv_cancel, mul_one])
      rw [h1] at hx
      exact hx
  -- Lift `f` to `Finset.image (fun l => fun x => s.toFun x l) Finset.univ` (cardinality `≤ d`).
  let compSet : Finset (X → ℚ) := Finset.univ.image (fun l : Fin d => fun x : X => s.toFun x l)
  have hf_mem : ∀ π : Perm (Fin n), f π ∈ compSet := by
    intro π
    obtain ⟨κ, hκ⟩ := s.coord_sym π⁻¹
    refine Finset.mem_image.mpr ⟨κ⁻¹ j, Finset.mem_univ _, ?_⟩
    funext x
    exact (congrFun (hκ x) j).symm
  let g : Perm (Fin n) ⧸ compIso hXinv s j → compSet :=
    Quotient.lift (fun π => ⟨f π, hf_mem π⟩) (by
      intro π σ hrel
      apply Subtype.ext
      exact (hf_eq π σ).mpr (QuotientGroup.leftRel_apply.mp hrel))
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun π σ h => ?_) hq
    exact QuotientGroup.eq.mpr ((hf_eq π σ).mp (congrArg Subtype.val h))
  let _ : Fintype (Perm (Fin n) ⧸ compIso hXinv s j) := Fintype.ofFinite _
  calc (compIso hXinv s j).index
      = Fintype.card (Perm (Fin n) ⧸ compIso hXinv s j) := by
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    _ ≤ Fintype.card compSet := Fintype.card_le_of_injective g hg_inj
    _ = compSet.card := Fintype.card_coe compSet
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
    _ = d := Finset.card_fin d

/-- **Pashkovich `Lemma 4` for coordinate-symmetric sections (`n ≥ 9`, `2 * d < n * (n - 1)`).**
For each coordinate `j : Fin d`, there exists `v_j : Fin n` such that every even permutation
fixing `v_j` lies in `iso(s_j)`, uniquely determined unless `A_n ≤ iso(s_j)`. -/
theorem pashkovich_lemma4_section {n m d : ℕ} (hn : 9 ≤ n) (hd : 2 * d < n * (n - 1))
    {X : Set (Fin (n + m) → ℚ)}
    (hXinv : ∀ (π : Perm (Fin n)) {x}, x ∈ X → permFirstN π x ∈ X)
    {Q : Set (Fin d → ℚ)} {proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ)}
    (s : CoordSymSection (Perm (Fin n)) X hXinv Q proj)
    (j : Fin d) :
    (∃ v : Fin n, ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ compIso hXinv s j) ∧
      (¬ alternatingGroup (Fin n) ≤ compIso hXinv s j →
        ∃! v : Fin n, ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ compIso hXinv s j) :=
  pashkovich_lemma4_two_mul_lt hn hd (compIso hXinv s j) (compIso_index_le hXinv s j)

/-- **Orbit partition of `[d]` into `ι` blocks `A_1, ..., A_ι` of size `n` and invariant set `B`
(Pashkovich `Theorem 5`, Eq. (9)).** -/
structure SectionPartition {n m d : ℕ} {X : Set (Fin (n + m) → ℚ)}
    (hXinv : ∀ (π : Perm (Fin n)) {x}, x ∈ X → permFirstN π x ∈ X)
    {Q : Set (Fin d → ℚ)} {proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ)}
    (s : CoordSymSection (Perm (Fin n)) X hXinv Q proj) where
  -- Number of size-`n` alternating-orbit blocks `A_1, ..., A_ι`.
  iota : ℕ
  -- Block indexing `a i t ∈ Fin d` for `i : Fin iota` and `t : Fin n`.
  a : Fin iota → Fin n → Fin d
  -- Set `B ⊆ Fin d` of `A_n`-invariant coordinate indices.
  B : Finset (Fin d)
  -- Injectivity across all `(i, t)`: the blocks `A_1, ..., A_ι` are pairwise disjoint of size `n`.
  a_inj : ∀ i₁ t₁ i₂ t₂, a i₁ t₁ = a i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂
  -- Disjointness of `A_1, ..., A_ι` from `B`.
  a_notMem_B : ∀ i t, a i t ∉ B
  -- Complete partition of `Fin d`.
  cover : ∀ j : Fin d, j ∈ B ∨ ∃ i t, a i t = j
  -- Exact cardinality identity `iota * n + B.card = d`.
  card_eq : iota * n + B.card = d
  -- Pashkovich Eq. (9a): `s_{a_{i, t}}(π • x) = s_{a_{i, π⁻¹ t}}(x)` for all `π ∈ A_n`.
  eq9_a : ∀ (i : Fin iota) (t : Fin n) (x : X) (π : alternatingGroup (Fin n)),
    s.toFun ⟨permFirstN π.val x.val, hXinv π.val x.prop⟩ (a i t) = s.toFun x (a i (π.val⁻¹ t))
  -- Pashkovich Eq. (9b): `s_b(π • x) = s_b(x)` for all `b ∈ B`, `π ∈ A_n`.
  eq9_b : ∀ b ∈ B, ∀ (x : X) (π : alternatingGroup (Fin n)),
    s.toFun ⟨permFirstN π.val x.val, hXinv π.val x.prop⟩ b = s.toFun x b

/-- **Upper bound `2 * ι < n - 1` whenever `2 * d < n * (n - 1)` (used in `Lemmas 8` and `10`).** -/
theorem SectionPartition.two_mul_iota_lt {n m d : ℕ} (hd : 2 * d < n * (n - 1))
    {X : Set (Fin (n + m) → ℚ)}
    (hXinv : ∀ (π : Perm (Fin n)) {x}, x ∈ X → permFirstN π x ∈ X)
    {Q : Set (Fin d → ℚ)} {proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ)}
    {s : CoordSymSection (Perm (Fin n)) X hXinv Q proj}
    (part : SectionPartition hXinv s) : 2 * part.iota < n - 1 := by
  have h1 : part.iota * n ≤ d := by have := part.card_eq; omega
  have h2 : (2 * part.iota) * n < (n - 1) * n := by
    calc (2 * part.iota) * n = 2 * (part.iota * n) := by ring
      _ ≤ 2 * d := Nat.mul_le_mul_left 2 h1
      _ < n * (n - 1) := hd
      _ = (n - 1) * n := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

/-- **`Theorem 5` (Pashkovich Section 3, p. 8):** For `n ≥ 9` and `2 * d < n * (n - 1)`,
every coordinate-symmetric section `s : X → Q ⊆ ℚ^d` admits an exact partition of `Fin d` into
`ι` blocks `A_1, ..., A_ι` of size `n` and an `A_n`-invariant set `B` satisfying Eq. (9).
Handles duplicate component functions cleanly via constant orbit multiplicities. -/
theorem pashkovich_theorem5 {n m d : ℕ} (hn : 9 ≤ n) (hd : 2 * d < n * (n - 1))
    {X : Set (Fin (n + m) → ℚ)}
    (hXinv : ∀ (π : Perm (Fin n)) {x}, x ∈ X → permFirstN π x ∈ X)
    {Q : Set (Fin d → ℚ)} {proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ)}
    (s : CoordSymSection (Perm (Fin n)) X hXinv Q proj) :
    Nonempty (SectionPartition hXinv s) := by
  classical
  let compFn : Fin d → (X → ℚ) := fun j x => s.toFun x j
  let actFn : Perm (Fin n) → (X → ℚ) → (X → ℚ) := fun π φ x =>
    φ ⟨permFirstN π⁻¹ x.val, hXinv π⁻¹ x.prop⟩
  have hact_one : ∀ φ, actFn 1 φ = φ := fun φ => by
    funext x
    have h1 : (⟨permFirstN (1 : Perm (Fin n))⁻¹ x.val, hXinv _ x.prop⟩ : X) = x :=
      Subtype.ext (by dsimp only; simp [permFirstN_one])
    exact congrArg φ h1
  have hact_mul : ∀ π σ φ, actFn (π * σ) φ = actFn π (actFn σ φ) := fun π σ φ => by
    funext x
    have h1 : (⟨permFirstN (π * σ)⁻¹ x.val, hXinv _ x.prop⟩ : X) =
        ⟨permFirstN σ⁻¹ (permFirstN π⁻¹ x.val), hXinv σ⁻¹ (hXinv π⁻¹ x.prop)⟩ :=
      Subtype.ext (by dsimp only; rw [mul_inv_rev, permFirstN_mul])
    exact congrArg φ h1
  have hiso_iff : ∀ (j : Fin d) (π : Perm (Fin n)),
      π ∈ compIso hXinv s j ↔ actFn π (compFn j) = compFn j := by
    intro j π
    constructor
    · intro hπ
      funext x
      have := (compIso hXinv s j).inv_mem hπ x
      exact this
    · intro hact x
      have hx := congrFun hact ⟨permFirstN π x.val, hXinv π x.prop⟩
      dsimp only [actFn, compFn] at hx
      have h1 : (⟨permFirstN π⁻¹ (permFirstN π x.val), hXinv π⁻¹ (hXinv π x.prop)⟩ : X) = x :=
        Subtype.ext (by dsimp only; rw [← permFirstN_mul, inv_mul_cancel, permFirstN_one])
      rw [h1] at hx
      exact hx.symm
  have hcard_orbit_eq : ∀ (π : Perm (Fin n)) (φ : X → ℚ),
      (Finset.univ.filter fun j : Fin d => compFn j = actFn π φ).card =
        (Finset.univ.filter fun j : Fin d => compFn j = φ).card := by
    intro π φ
    obtain ⟨κ, hκ⟩ := s.coord_sym π⁻¹
    have hκ_act : ∀ j : Fin d, actFn π (compFn j) = compFn (κ⁻¹ j) := fun j =>
      funext fun x => congrFun (hκ x) j
    refine Finset.card_bij (fun j _ => κ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have h1 := hκ_act (κ j)
      rw [perm_inv_apply, hj] at h1
      have h2 := congrArg (actFn π⁻¹) h1
      rw [← hact_mul π⁻¹ π (compFn (κ j)), ← hact_mul π⁻¹ π φ, inv_mul_cancel,
        hact_one, hact_one] at h2
      exact h2
    · intro j₁ _ j₂ _ h; exact κ.injective h
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      refine ⟨κ⁻¹ l, ?_, perm_apply_inv κ l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hκ_act l, hl]
  let B : Finset (Fin d) := Finset.univ.filter fun j => alternatingGroup (Fin n) ≤ compIso hXinv s j
  have hv_ex : ∀ j : Fin d, j ∉ B →
      ∃! v : Fin n, ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ compIso hXinv s j := fun j hj => by
    have hno : ¬ alternatingGroup (Fin n) ≤ compIso hXinv s j := by
      simpa [B] using hj
    exact (pashkovich_lemma4_section hn hd hXinv s j).2 hno
  let vOf : ∀ j : Fin d, j ∉ B → Fin n := fun j hj => Classical.choose (hv_ex j hj)
  have hvOf_spec : ∀ (j : Fin d) (hj : j ∉ B) (π : Perm (Fin n)),
      π ∈ alternatingGroup (Fin n) → π (vOf j hj) = vOf j hj → π ∈ compIso hXinv s j :=
    fun j hj => (Classical.choose_spec (hv_ex j hj)).1
  have hvOf_uniq : ∀ (j : Fin d) (hj : j ∉ B) (w : Fin n),
      (∀ π ∈ alternatingGroup (Fin n), π w = w → π ∈ compIso hXinv s j) → w = vOf j hj :=
    fun j hj => (Classical.choose_spec (hv_ex j hj)).2
  have hvOf_transport : ∀ (j j' : Fin d) (hj : j ∉ B) (π : Perm (Fin n))
      (hπA : π ∈ alternatingGroup (Fin n)),
      compFn j' = actFn π (compFn j) →
      ∃ hj' : j' ∉ B, vOf j' hj' = π (vOf j hj) := by
    intro j j' hj π hπA hcomp
    have hiso_conj : ∀ σ : Perm (Fin n),
        σ ∈ compIso hXinv s j' ↔ π⁻¹ * σ * π ∈ compIso hXinv s j := by
      intro σ
      rw [hiso_iff j' σ, hiso_iff j (π⁻¹ * σ * π), hcomp, ← hact_mul σ π (compFn j)]
      constructor
      · intro h
        have h1 := congrArg (actFn π⁻¹) h
        rw [← hact_mul π⁻¹ (σ * π) (compFn j), ← hact_mul π⁻¹ π (compFn j),
          inv_mul_cancel, hact_one] at h1
        simpa [mul_assoc] using h1
      · intro h
        have h1 := congrArg (actFn π) h
        rw [← hact_mul π (π⁻¹ * σ * π) (compFn j)] at h1
        have heq : π * (π⁻¹ * σ * π) = σ * π := by group
        rwa [heq] at h1
    have hj' : j' ∉ B := by
      intro hmem
      have hAlt' : alternatingGroup (Fin n) ≤ compIso hXinv s j' := by simpa [B] using hmem
      apply hj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      intro τ hτA
      have hconjA : π * τ * π⁻¹ ∈ alternatingGroup (Fin n) :=
        (alternatingGroup (Fin n)).mul_mem
          ((alternatingGroup (Fin n)).mul_mem hπA hτA) ((alternatingGroup (Fin n)).inv_mem hπA)
      have h1 := (hiso_conj (π * τ * π⁻¹)).mp (hAlt' hconjA)
      have h2 : π⁻¹ * (π * τ * π⁻¹) * π = τ := by group
      rwa [h2] at h1
    refine ⟨hj', (hvOf_uniq j' hj' (π (vOf j hj)) fun σ hσA hσfix => ?_).symm⟩
    rw [hiso_conj σ]
    have hτA : π⁻¹ * σ * π ∈ alternatingGroup (Fin n) :=
      (alternatingGroup (Fin n)).mul_mem
        ((alternatingGroup (Fin n)).mul_mem ((alternatingGroup (Fin n)).inv_mem hπA) hσA) hπA
    exact hvOf_spec j hj _ hτA (by simp [Perm.mul_apply, hσfix])
  let v0 : Fin n := ⟨0, by omega⟩
  have htransA : IsPretransitive (alternatingGroup (Fin n)) (Fin n) :=
    alternating_isPretransitive (by omega)
  let πt : Fin n → alternatingGroup (Fin n) := fun t =>
    Classical.choose (MulAction.exists_smul_eq (alternatingGroup (Fin n)) v0 t)
  have hπt : ∀ t : Fin n, (πt t).val v0 = t := fun t =>
    Classical.choose_spec (MulAction.exists_smul_eq (alternatingGroup (Fin n)) v0 t)
  let S₀ : Finset (X → ℚ) :=
    (Finset.univ.filter fun j : Fin d => ∃ hj : j ∉ B, vOf j hj = v0).image compFn
  have hS₀_spec : ∀ φ ∈ S₀, ∃ (j₀ : Fin d) (hj₀ : j₀ ∉ B), compFn j₀ = φ ∧ vOf j₀ hj₀ = v0 := by
    intro φ hφ
    rcases Finset.mem_image.mp hφ with ⟨j₀, hj₀_f, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_f
    rcases hj₀_f with ⟨hj₀, hv⟩
    exact ⟨j₀, hj₀, rfl, hv⟩
  have hact_S₀_inj : ∀ φ₁ ∈ S₀, ∀ t₁ : Fin n, ∀ φ₂ ∈ S₀, ∀ t₂ : Fin n,
      actFn (πt t₁).val φ₁ = actFn (πt t₂).val φ₂ → φ₁ = φ₂ ∧ t₁ = t₂ := by
    intro φ₁ hφ₁ t₁ φ₂ hφ₂ t₂ heq
    obtain ⟨j₁, hj₁, rfl, hv₁⟩ := hS₀_spec φ₁ hφ₁
    obtain ⟨j₂, hj₂, rfl, hv₂⟩ := hS₀_spec φ₂ hφ₂
    obtain ⟨κ, hκ⟩ := s.coord_sym (πt t₁).val⁻¹
    have hl : compFn (κ⁻¹ j₁) = actFn (πt t₁).val (compFn j₁) :=
      funext fun x => (congrFun (hκ x) j₁).symm
    obtain ⟨hl_notB, hvl1⟩ := hvOf_transport j₁ (κ⁻¹ j₁) hj₁ (πt t₁).val (πt t₁).prop hl
    obtain ⟨hl_notB', hvl2⟩ := hvOf_transport j₂ (κ⁻¹ j₁) hj₂ (πt t₂).val (πt t₂).prop (hl.trans heq)
    have ht_eq : t₁ = t₂ := by
      have h1 : vOf (κ⁻¹ j₁) hl_notB = t₁ := by rw [hvl1, hv₁, hπt t₁]
      have h2 : vOf (κ⁻¹ j₁) hl_notB = t₂ := by rw [hvl2, hv₂, hπt t₂]
      exact h1.symm.trans h2
    subst ht_eq
    have hφ_eq : compFn j₁ = compFn j₂ := by
      have h := congrArg (actFn (πt t₁).val⁻¹) heq
      rwa [← hact_mul (πt t₁).val⁻¹ (πt t₁).val (compFn j₁),
        ← hact_mul (πt t₁).val⁻¹ (πt t₁).val (compFn j₂),
        inv_mul_cancel, hact_one, hact_one] at h
    exact ⟨hφ_eq, rfl⟩
  let M : (X → ℚ) → Fin n → Finset (Fin d) := fun φ t =>
    Finset.univ.filter fun j : Fin d => compFn j = actFn (πt t).val φ
  have hM_card : ∀ (φ : X → ℚ) (t : Fin n), (M φ t).card = (M φ v0).card := fun φ t => by
    dsimp only [M]
    rw [hcard_orbit_eq (πt t).val φ, hcard_orbit_eq (πt v0).val φ]
  have hM_notB : ∀ φ ∈ S₀, ∀ t : Fin n, ∀ j ∈ M φ t, j ∉ B := by
    intro φ hφ t j hj
    obtain ⟨j₀, hj₀, rfl, _⟩ := hS₀_spec φ hφ
    have hcomp : compFn j = actFn (πt t).val (compFn j₀) := by simpa [M] using hj
    exact (hvOf_transport j₀ j hj₀ (πt t).val (πt t).prop hcomp).1
  let BlockIdx := Σ φ : S₀, Fin (M φ.val v0).card
  let ι : ℕ := Fintype.card BlockIdx
  let eBlock : Fin ι ≃ BlockIdx := (Fintype.equivFin BlockIdx).symm
  let eM : ∀ (φ : S₀) (t : Fin n), Fin (M φ.val v0).card ≃ M φ.val t := fun φ t =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM_card φ.val t])).symm
  let a : Fin ι → Fin n → Fin d := fun i t =>
    (eM (eBlock i).1 t (eBlock i).2).val
  have ha_mem_M : ∀ (i : Fin ι) (t : Fin n), a i t ∈ M (eBlock i).1.val t := fun i t =>
    (eM (eBlock i).1 t (eBlock i).2).prop
  have ha_comp : ∀ (i : Fin ι) (t : Fin n),
      compFn (a i t) = actFn (πt t).val (eBlock i).1.val := fun i t => by
    have hm := ha_mem_M i t
    simpa [M] using hm
  have ha_inj : ∀ i₁ t₁ i₂ t₂, a i₁ t₁ = a i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂ := by
    intro i₁ t₁ i₂ t₂ heq
    have hcomp_eq : actFn (πt t₁).val (eBlock i₁).1.val = actFn (πt t₂).val (eBlock i₂).1.val := by
      rw [← ha_comp i₁ t₁, ← ha_comp i₂ t₂, heq]
    obtain ⟨hφ_eq, ht_eq⟩ :=
      hact_S₀_inj (eBlock i₁).1.val (eBlock i₁).1.prop t₁ (eBlock i₂).1.val (eBlock i₂).1.prop
        t₂ hcomp_eq
    subst ht_eq
    have hφ_sub : (eBlock i₁).1 = (eBlock i₂).1 := Subtype.ext hφ_eq
    have hi_eq : i₁ = i₂ := by
      apply eBlock.injective
      rcases h1 : eBlock i₁ with ⟨φ₁, r₁⟩
      rcases h2 : eBlock i₂ with ⟨φ₂, r₂⟩
      rw [h1, h2] at hφ_sub
      dsimp only at hφ_sub
      subst hφ_sub
      congr 1
      apply (eM φ₁ t₁).injective
      apply Subtype.ext
      dsimp only [a] at heq
      rw [h1, h2] at heq
      exact heq
    exact ⟨hi_eq, rfl⟩
  have ha_notMem_B : ∀ i t, a i t ∉ B := fun i t =>
    hM_notB (eBlock i).1.val (eBlock i).1.prop t (a i t) (ha_mem_M i t)
  have hcover : ∀ j : Fin d, j ∈ B ∨ ∃ i t, a i t = j := by
    intro j
    by_cases hjB : j ∈ B
    · exact Or.inl hjB
    · right
      let t : Fin n := vOf j hjB
      let φ : X → ℚ := actFn (πt t).val⁻¹ (compFn j)
      have hφ_mem : φ ∈ S₀ := by
        obtain ⟨κ, hκ⟩ := s.coord_sym (πt t).val
        have hcomp_k : compFn (κ⁻¹ j) = φ := by
          funext x
          have h1 := congrFun (hκ x) j
          simp only [coordPermVec, φ, actFn, compFn] at h1 ⊢
          have hinv : (πt t).val⁻¹⁻¹ = (πt t).val := inv_inv _
          rw [hinv]
          exact h1.symm
        have hπinvA : (πt t).val⁻¹ ∈ alternatingGroup (Fin n) :=
          (alternatingGroup (Fin n)).inv_mem (πt t).prop
        obtain ⟨hk_notB, hvk⟩ := hvOf_transport j (κ⁻¹ j) hjB (πt t).val⁻¹ hπinvA hcomp_k
        have hv0_eq : vOf (κ⁻¹ j) hk_notB = v0 := by
          rw [hvk]
          have : (πt t).val⁻¹ ((πt t).val v0) = v0 := perm_inv_apply _ _
          simpa [t, hπt t] using this
        exact Finset.mem_image.mpr ⟨κ⁻¹ j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨hk_notB, hv0_eq⟩⟩, hcomp_k⟩
      have hjM : j ∈ M φ t := by
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, φ, ← hact_mul, mul_inv_cancel,
          hact_one]
      let r : Fin (M φ v0).card := (eM ⟨φ, hφ_mem⟩ t).symm ⟨j, hjM⟩
      let i : Fin ι := eBlock.symm ⟨⟨φ, hφ_mem⟩, r⟩
      refine ⟨i, t, ?_⟩
      dsimp only [a, i]
      rw [Equiv.apply_symm_apply]
      simp [r]
  have hcard_eq : ι * n + B.card = d := by
    let eCov : (Fin ι × Fin n) ⊕ B ≃ Fin d :=
      Equiv.ofBijective (fun z => match z with | Sum.inl p => a p.1 p.2 | Sum.inr b => b.val)
        ⟨fun z₁ z₂ h => by
          cases z₁ with
          | inl p₁ =>
            cases z₂ with
            | inl p₂ =>
              rcases p₁ with ⟨i₁, t₁⟩
              rcases p₂ with ⟨i₂, t₂⟩
              obtain ⟨h1, h2⟩ := ha_inj i₁ t₁ i₂ t₂ h
              subst h1; subst h2; rfl
            | inr b₂ =>
              change a p₁.1 p₁.2 = b₂.val at h
              exact absurd (h ▸ b₂.prop) (ha_notMem_B p₁.1 p₁.2)
          | inr b₁ =>
            cases z₂ with
            | inl p₂ =>
              change b₁.val = a p₂.1 p₂.2 at h
              exact absurd (h.symm ▸ b₁.prop) (ha_notMem_B p₂.1 p₂.2)
            | inr b₂ => exact congrArg Sum.inr (Subtype.ext h),
         fun j => by
          rcases hcover j with hjB | ⟨i, t, rfl⟩
          · exact ⟨Sum.inr ⟨j, hjB⟩, rfl⟩
          · exact ⟨Sum.inl (i, t), rfl⟩⟩
    have hcard := Fintype.card_congr eCov
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard
  have heq9_a : ∀ (i : Fin ι) (t : Fin n) (x : X) (π : alternatingGroup (Fin n)),
      s.toFun ⟨permFirstN π.val x.val, hXinv π.val x.prop⟩ (a i t) =
        s.toFun x (a i (π.val⁻¹ t)) := by
    intro i t x π
    obtain ⟨j₀, hj₀, hj₀_eq, hv₀⟩ := hS₀_spec (eBlock i).1.val (eBlock i).1.prop
    have hstab : ((πt (π.val⁻¹ t)).val⁻¹ * (π.val⁻¹ * (πt t).val)) ∈ compIso hXinv s j₀ := by
      have hA : (πt (π.val⁻¹ t)).val⁻¹ * (π.val⁻¹ * (πt t).val) ∈ alternatingGroup (Fin n) :=
        (alternatingGroup (Fin n)).mul_mem
          ((alternatingGroup (Fin n)).inv_mem (πt (π.val⁻¹ t)).prop)
          ((alternatingGroup (Fin n)).mul_mem ((alternatingGroup (Fin n)).inv_mem π.prop) (πt t).prop)
      refine hvOf_spec j₀ hj₀ _ hA ?_
      rw [hv₀]
      simp only [Perm.mul_apply, hπt t]
      have h := hπt (π.val⁻¹ t)
      have hinv := congrArg (fun u => ((πt (π.val⁻¹ t)).val⁻¹ : Perm (Fin n)) u) h
      simpa using hinv.symm
    have hact_eq : actFn (π.val⁻¹ * (πt t).val) (compFn j₀) =
        actFn (πt (π.val⁻¹ t)).val (compFn j₀) := by
      have h1 := (hiso_iff j₀ _).mp hstab
      have h2 := congrArg (actFn (πt (π.val⁻¹ t)).val) h1
      rw [← hact_mul (πt (π.val⁻¹ t)).val ((πt (π.val⁻¹ t)).val⁻¹ * (π.val⁻¹ * (πt t).val))
        (compFn j₀)] at h2
      have hcancel : (πt (π.val⁻¹ t)).val * ((πt (π.val⁻¹ t)).val⁻¹ * (π.val⁻¹ * (πt t).val)) =
          π.val⁻¹ * (πt t).val := by group
      rwa [hcancel] at h2
    have hstep1 : s.toFun ⟨permFirstN π.val x.val, hXinv π.val x.prop⟩ (a i t) =
        actFn (π.val⁻¹ * (πt t).val) (compFn j₀) x := by
      change compFn (a i t) ⟨permFirstN π.val x.val, hXinv π.val x.prop⟩ = _
      rw [ha_comp i t, ← hj₀_eq, hact_mul]
      dsimp only [actFn]
      exact congrArg (compFn j₀) (Subtype.ext (by dsimp only; rw [inv_inv]))
    rw [hstep1, hact_eq, hj₀_eq, ← ha_comp i (π.val⁻¹ t)]
  have heq9_b : ∀ b ∈ B, ∀ (x : X) (π : alternatingGroup (Fin n)),
      s.toFun ⟨permFirstN π.val x.val, hXinv π.val x.prop⟩ b = s.toFun x b := by
    intro b hb x π
    have hAlt : alternatingGroup (Fin n) ≤ compIso hXinv s b := by simpa [B] using hb
    exact hAlt π.prop x
  exact ⟨{
    iota := ι
    a := a
    B := B
    a_inj := ha_inj
    a_notMem_B := ha_notMem_B
    cover := hcover
    card_eq := hcard_eq
    eq9_a := heq9_a
    eq9_b := heq9_b }⟩

/-- **Binary-vector even-permutation symmetry (`n ≥ 4`, `[Pashkovich14-E4]`).**
For any `n ≥ 4`, any `{0, 1}`-valued vector `x : Fin n → ℚ`, and any `v, w : Fin n` with
`x v = x w`, there exists an even permutation `π ∈ alternatingGroup (Fin n)` fixing `x`
(`∀ u, x (π⁻¹ u) = x u`) and mapping `π v = w`. -/
theorem exists_even_perm_fixing_binary_vec {n : ℕ} (hn : 4 ≤ n)
    (x : Fin n → ℚ) (hbin : ∀ u : Fin n, x u = 0 ∨ x u = 1)
    {v w : Fin n} (hvw : x v = x w) :
    ∃ π : alternatingGroup (Fin n), (∀ u : Fin n, x (π.val⁻¹ u) = x u) ∧ π.val v = w := by
  classical
  by_cases heq : v = w
  · subst heq
    exact ⟨1, fun u => rfl, rfl⟩
  · have hcompl_ge2 : 2 ≤ (({v, w} : Finset (Fin n))ᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair heq]
      omega
    by_cases hex3 : ∃ u ∈ ({v, w} : Finset (Fin n))ᶜ, x u = x v
    · obtain ⟨u, hu, hxu⟩ := hex3
      have huv : u ≠ v := fun h => (Finset.mem_compl.mp hu) (by simp [h])
      have huw : u ≠ w := fun h => (Finset.mem_compl.mp hu) (by simp [h])
      let σ : Perm (Fin n) := Equiv.swap v u * Equiv.swap v w
      have hσA : σ ∈ alternatingGroup (Fin n) :=
        (isThreeCycle_swap_mul_swap_same huv.symm heq huw).mem_alternatingGroup
      refine ⟨⟨σ, hσA⟩, ?_, ?_⟩
      · intro r
        have hσinv : σ⁻¹ = Equiv.swap v w * Equiv.swap v u := by
          simp [σ, mul_inv_rev]
        rw [hσinv, Perm.mul_apply]
        by_cases hrv : r = v
        · subst hrv; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv huw, hxu]
        · by_cases hrw : r = w
          · subst hrw
            simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm heq) huw.symm, Equiv.swap_apply_right, hvw]
          · by_cases hru : r = u
            · subst hru; simp [Equiv.swap_apply_right, Equiv.swap_apply_left, hxu, hvw]
            · simp [Equiv.swap_apply_of_ne_of_ne hrv hru, Equiv.swap_apply_of_ne_of_ne hrv hrw]
      · simp [σ, Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm heq) huw.symm]
    · push Not at hex3
      obtain ⟨u, hu, z, hz, huz⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (({v, w} : Finset (Fin n))ᶜ).card)
      have huv : u ≠ v := fun h => (Finset.mem_compl.mp hu) (by simp [h])
      have huw : u ≠ w := fun h => (Finset.mem_compl.mp hu) (by simp [h])
      have hzv : z ≠ v := fun h => (Finset.mem_compl.mp hz) (by simp [h])
      have hzw : z ≠ w := fun h => (Finset.mem_compl.mp hz) (by simp [h])
      have hxuz : x u = x z := by
        have h1 := hex3 u hu
        have h2 := hex3 z hz
        rcases hbin v with hv0 | hv1 <;> rcases hbin u with hu0 | hu1 <;>
          rcases hbin z with hz0 | hz1 <;> simp_all
      let σ : Perm (Fin n) := Equiv.swap v w * Equiv.swap u z
      have hσA : σ ∈ alternatingGroup (Fin n) :=
        Perm.mul_mem_alternatingGroup_of_isSwap ⟨v, w, heq, rfl⟩ ⟨u, z, huz, rfl⟩
      refine ⟨⟨σ, hσA⟩, ?_, ?_⟩
      · intro r
        have hσinv : σ⁻¹ = Equiv.swap u z * Equiv.swap v w := by simp [σ, mul_inv_rev]
        rw [hσinv, Perm.mul_apply]
        by_cases hrv : r = v
        · subst hrv; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huw.symm hzw.symm, hvw]
        · by_cases hrw : r = w
          · subst hrw; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne huv.symm hzv.symm, hvw]
          · rw [Equiv.swap_apply_of_ne_of_ne hrv hrw]
            by_cases hru : r = u
            · subst hru; simp [Equiv.swap_apply_left, hxuz]
            · by_cases hrz : r = z
              · subst hrz; simp [Equiv.swap_apply_right, hxuz]
              · simp [Equiv.swap_apply_of_ne_of_ne hru hrz]
      · simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv.symm hzv.symm,
          Equiv.swap_apply_left]

/-- **Erratum `[Pashkovich14-E4]` refutation at `n = 3`:** On `x = ![1, 1, 0] : Fin 3 → ℚ`,
`x 0 = x 1`, yet NO even permutation `π ∈ A_3` fixes `x` and maps `0 ↦ 1`, proving that the
`n ≥ 4` hypothesis in `exists_even_perm_fixing_binary_vec` (used in `Theorem 6`) is sharp. -/
theorem binary_even_perm_fails_at_3 :
    let x : Fin 3 → ℚ := ![1, 1, 0]
    (∀ u : Fin 3, x u = 0 ∨ x u = 1) ∧
    x 0 = x 1 ∧
    ¬ ∃ π : alternatingGroup (Fin 3), (∀ u : Fin 3, x (π.val⁻¹ u) = x u) ∧ π.val 0 = 1 := by
  intro x
  refine ⟨fun u => by fin_cases u <;> simp [x], by simp [x], ?_⟩
  rintro ⟨⟨π, hπA⟩, hfix, h01⟩
  have hfix2 : π 2 = 2 := by
    have h := hfix (π 2)
    rw [perm_inv_apply] at h
    have h2 : x 2 = 0 := by simp [x]
    rw [h2] at h
    generalize hπ2 : π 2 = c at h ⊢
    fin_cases c
    · norm_num [x] at h
    · norm_num [x] at h
    · rfl
  have h10 : π 1 = 0 := by
    generalize hπ1 : π 1 = c
    fin_cases c
    · rfl
    · exact absurd (π.injective (h01.trans hπ1.symm)) (by decide)
    · exact absurd (π.injective (hπ1.trans hfix2.symm)) (by decide)
  have hswap : π = Equiv.swap (0 : Fin 3) 1 := by
    refine Equiv.ext fun i => ?_
    fin_cases i
    · simpa using h01
    · simpa using h10
    · change π 2 = (Equiv.swap (0 : Fin 3) 1) 2
      rw [hfix2]; decide
  rw [Perm.mem_alternatingGroup, hswap, Perm.sign_swap (by decide)] at hπA
  exact absurd hπA (by decide)

/-- **`Theorem 6` (Pashkovich Section 3, p. 8–9, with `[Pashkovich14-E4]` `n ≥ 4` guard):**
For `n ≥ 9` (and `2 * d < n * (n - 1)`), if every vertex `x ∈ X` has binary first `n`
coordinates (`x_v ∈ {0, 1}`), then the partition `A_1, ..., A_ι, B` of `Theorem 5` satisfies:
- Eq. (10): `x_v = x_w → s_{a_{i, v}}(x) = s_{a_{i, w}}(x)` for all `x ∈ X, i ∈ [ι], v, w ∈ [n]`;
- Eq. (11): `x = π • y` (for some `π ∈ A_n`) `→ s_b(x) = s_b(y)` for all `x, y ∈ X, b ∈ B`. -/
theorem pashkovich_theorem6 {n m d : ℕ} (hn : 9 ≤ n) (hd : 2 * d < n * (n - 1))
    {X : Set (Fin (n + m) → ℚ)}
    (hXinv : ∀ (π : Perm (Fin n)) {x}, x ∈ X → permFirstN π x ∈ X)
    (hXbin : ∀ x ∈ X, ∀ v : Fin n, x (Fin.castAdd m v) = 0 ∨ x (Fin.castAdd m v) = 1)
    {Q : Set (Fin d → ℚ)} {proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ)}
    (s : CoordSymSection (Perm (Fin n)) X hXinv Q proj) :
    ∃ part : SectionPartition hXinv s,
      (∀ (x : X) (i : Fin part.iota) (v w : Fin n),
        x.val (Fin.castAdd m v) = x.val (Fin.castAdd m w) →
          s.toFun x (part.a i v) = s.toFun x (part.a i w)) ∧
      (∀ (x y : X) (b : Fin d), b ∈ part.B →
        (∃ π : alternatingGroup (Fin n), x.val = permFirstN π.val y.val) →
          s.toFun x b = s.toFun y b) := by
  obtain ⟨part⟩ := pashkovich_theorem5 hn hd hXinv s
  refine ⟨part, ?_, ?_⟩
  · intro x i v w hvw
    let x1 : Fin n → ℚ := fun u => x.val (Fin.castAdd m u)
    obtain ⟨π, hπ_fix, hπ_vw⟩ :=
      exists_even_perm_fixing_binary_vec (by omega) x1 (hXbin x.val x.prop) hvw
    have hperm_eq : permFirstN π.val x.val = x.val := by
      ext r
      refine Fin.addCases (fun u => ?_) (fun k => ?_) r
      · simp only [permFirstN_castAdd]; exact hπ_fix u
      · simp only [permFirstN_natAdd]
    have h9 := part.eq9_a i w x π
    have hsub_x : (⟨permFirstN π.val x.val, hXinv π.val x.prop⟩ : X) = x := Subtype.ext hperm_eq
    have hinv_w : π.val⁻¹ w = v := by rw [← hπ_vw, perm_inv_apply]
    rw [hsub_x, hinv_w] at h9
    exact h9.symm
  · rintro x y b hb ⟨π, hxy⟩
    have h9 := part.eq9_b b hb y π
    have hsub_x : (⟨permFirstN π.val y.val, hXinv π.val y.prop⟩ : X) = x := Subtype.ext hxy.symm
    rwa [hsub_x] at h9

end OrbitPartitionAndTheorems56

/-! ## Section 5: Convex Combinations and Polyhedral Exposed-Face Counting -/

section ConvexAndFaceCount

/-- **Finite convex combination membership in a convex rational set.** -/
theorem convex_sum_mem {d : ℕ} {ι : Type*} {S : Set (Fin d → ℚ)} (hconv : Convex ℚ S)
    (t : Finset ι) (w : ι → ℚ) (f : ι → Fin d → ℚ)
    (hw_nn : ∀ i ∈ t, 0 ≤ w i) (hw_sum : ∑ i ∈ t, w i = 1)
    (hf : ∀ i ∈ t, f i ∈ S) : (∑ i ∈ t, w i • f i) ∈ S := by
  classical
  induction t using Finset.induction_on generalizing w with
  | empty => simp at hw_sum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw_sum ⊢
    have hwa : 0 ≤ w a := hw_nn a (Finset.mem_insert_self a s)
    have hws_nn : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw_nn i (Finset.mem_insert_of_mem hi)
    have hfa : f a ∈ S := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ∈ S := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    by_cases hrem : ∑ i ∈ s, w i = 0
    · have hwa1 : w a = 1 := by linarith
      have hzero : ∀ i ∈ s, w i = 0 := fun i hi =>
        le_antisymm (by have hle := Finset.single_le_sum hws_nn hi; linarith) (hws_nn i hi)
      have hsum0 : ∑ i ∈ s, w i • f i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      rw [hwa1, one_smul, hsum0, add_zero]
      exact hfa
    · have hrem_pos : 0 < ∑ i ∈ s, w i :=
        lt_of_le_of_ne (Finset.sum_nonneg hws_nn) (Ne.symm hrem)
      let W : ℚ := ∑ i ∈ s, w i
      have hW_pos : 0 < W := hrem_pos
      have hW_ne : W ≠ 0 := ne_of_gt hW_pos
      have hsub_mem : (∑ i ∈ s, (w i / W) • f i) ∈ S := by
        apply ih (fun i => w i / W)
        · intro i hi; exact div_nonneg (hws_nn i hi) (le_of_lt hW_pos)
        · simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
          exact mul_inv_cancel₀ hW_ne
        · exact hfs
      have hcomb : w a • f a + ∑ i ∈ s, w i • f i =
          w a • f a + W • ∑ i ∈ s, (w i / W) • f i := by
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hW_ne]
      rw [hcomb]
      exact hconv hfa hsub_mem hwa (le_of_lt hW_pos) hw_sum

/-- **Exposed face of a rational set `P ⊆ ℚ^m`:** `F = {x ∈ P | c ⬝ᵥ x = γ}` for a valid linear
inequality `c ⬝ᵥ x ≤ γ` on `P`. -/
def IsExposedFace {m : ℕ} (P F : Set (Fin m → ℚ)) : Prop :=
  ∃ (c : Fin m → ℚ) (γ : ℚ), (∀ x ∈ P, c ⬝ᵥ x ≤ γ) ∧ F = {x ∈ P | c ⬝ᵥ x = γ}

/-- **Polyhedral Face-Count Theorem (`N ≤ 2^f`):** If `P = proj '' Q` where
`Q = {y : Fin d → ℚ | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le}` is defined by `f` linear inequalities,
then any finite family of pairwise-distinct nonempty exposed faces of `P` has cardinality at most
`2 ^ f`. -/
theorem polyhedral_extension_face_count_le {m d k f : ℕ} {P : Set (Fin m → ℚ)}
    (A_eq : Matrix (Fin k) (Fin d) ℚ) (b_eq : Fin k → ℚ)
    (A_le : Matrix (Fin f) (Fin d) ℚ) (b_le : Fin f → ℚ)
    (proj : (Fin d → ℚ) →ₗ[ℚ] (Fin m → ℚ))
    (hproj_eq : proj '' {y | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le} = P)
    {ι : Type*} [Fintype ι] (F : ι → Set (Fin m → ℚ))
    (hface : ∀ a : ι, IsExposedFace P (F a))
    (hne : ∀ a : ι, (F a).Nonempty)
    (hinj : Function.Injective F) :
    Fintype.card ι ≤ 2 ^ f := by
  classical
  let Q : Set (Fin d → ℚ) := {y | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le}
  let QF : ι → Set (Fin d → ℚ) := fun a => {y ∈ Q | proj y ∈ F a}
  let active : ι → Finset (Fin f) := fun a =>
    Finset.univ.filter fun i : Fin f => ∀ y ∈ QF a, A_le i ⬝ᵥ y = b_le i
  have hQF_eq_active : ∀ a : ι, QF a = {y ∈ Q | ∀ i ∈ active a, A_le i ⬝ᵥ y = b_le i} := by
    intro a
    obtain ⟨c, γ, hc_valid, hFa_eq⟩ := hface a
    obtain ⟨x₀, hx₀⟩ := hne a
    have hx₀P : x₀ ∈ P := by rw [hFa_eq] at hx₀; exact hx₀.1
    rw [← hproj_eq] at hx₀P
    obtain ⟨y₀, hy₀Q, hy₀p⟩ := hx₀P
    have hy₀F : y₀ ∈ QF a := ⟨hy₀Q, hy₀p.symm ▸ hx₀⟩
    have hcQ_valid : ∀ y ∈ Q, c ⬝ᵥ proj y ≤ γ := fun y hy =>
      hc_valid (proj y) (hproj_eq ▸ ⟨y, hy, rfl⟩)
    have hex_strict : ∀ i : Fin f, i ∉ active a → ∃ y ∈ QF a, A_le i ⬝ᵥ y < b_le i := by
      intro i hi
      have hnot : ¬ ∀ y ∈ QF a, A_le i ⬝ᵥ y = b_le i := by simpa [active] using hi
      push Not at hnot
      obtain ⟨y, hyF, hne_i⟩ := hnot
      exact ⟨y, hyF, lt_of_le_of_ne (hyF.1.2 i) hne_i⟩
    let inact : Finset (Fin f) := (active a)ᶜ
    let yWit : Fin f → Fin d → ℚ := fun i =>
      if h : i ∈ active a then y₀ else Classical.choose (hex_strict i h)
    have hyWit_mem : ∀ i : Fin f, yWit i ∈ QF a := fun i => by
      dsimp only [yWit]
      split_ifs with h
      · exact hy₀F
      · exact (Classical.choose_spec (hex_strict i h)).1
    have hyWit_lt : ∀ i : Fin f, i ∉ active a → A_le i ⬝ᵥ yWit i < b_le i := fun i h => by
      have hval : yWit i = Classical.choose (hex_strict i h) := by
        dsimp only [yWit]; split_ifs; rfl
      rw [hval]
      exact (Classical.choose_spec (hex_strict i h)).2
    let N : ℕ := inact.card + 1
    have hN_pos : (0 : ℚ) < (N : ℚ) := by positivity
    let y_mid : Fin d → ℚ := (N : ℚ)⁻¹ • (y₀ + ∑ i ∈ inact, yWit i)
    have hy_mid_eq : A_eq *ᵥ y_mid = b_eq := by
      ext r
      have hsum_mv : (A_eq *ᵥ ∑ i ∈ inact, yWit i) r = ∑ i ∈ inact, (A_eq *ᵥ yWit i) r := by
        simpa using mulVec_smul_sum A_eq 1 inact yWit r
      have h1 : (A_eq *ᵥ (y₀ + ∑ i ∈ inact, yWit i)) r =
          (A_eq *ᵥ y₀) r + ∑ i ∈ inact, (A_eq *ᵥ yWit i) r := by
        rw [Matrix.mulVec_add, Pi.add_apply, hsum_mv]
      have h2 : (A_eq *ᵥ y_mid) r = (N : ℚ)⁻¹ * (A_eq *ᵥ (y₀ + ∑ i ∈ inact, yWit i)) r := by
        simp only [y_mid, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [h2, h1, congrFun hy₀Q.1 r]
      have hall : ∀ i ∈ inact, (A_eq *ᵥ yWit i) r = b_eq r := fun i _ =>
        congrFun (hyWit_mem i).1.1 r
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
      have hNcast : (N : ℚ) = (inact.card : ℚ) + 1 := by simp [N]
      have hsum : b_eq r + (inact.card : ℚ) * b_eq r = (N : ℚ) * b_eq r := by rw [hNcast]; ring
      rw [hsum, inv_mul_cancel_left₀ (ne_of_gt hN_pos)]
    have hy_mid_strict : ∀ i : Fin f, i ∉ active a → A_le i ⬝ᵥ y_mid < b_le i := by
      intro i hi
      have hdot : A_le i ⬝ᵥ y_mid =
          (N : ℚ)⁻¹ * (A_le i ⬝ᵥ y₀ + ∑ j ∈ inact, A_le i ⬝ᵥ yWit j) := by
        simp only [y_mid, dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_sum]
      rw [hdot]
      have hi_in : i ∈ inact := Finset.mem_compl.mpr hi
      have hlt_sum : ∑ j ∈ inact, A_le i ⬝ᵥ yWit j < ∑ _j ∈ inact, b_le i :=
        Finset.sum_lt_sum (fun j _ => (hyWit_mem j).1.2 i) ⟨i, hi_in, hyWit_lt i hi⟩
      rw [Finset.sum_const, nsmul_eq_mul] at hlt_sum
      have hNcast : (N : ℚ) = (inact.card : ℚ) + 1 := by simp [N]
      have htot : A_le i ⬝ᵥ y₀ + ∑ j ∈ inact, A_le i ⬝ᵥ yWit j < (N : ℚ) * b_le i := by
        have h1 : A_le i ⬝ᵥ y₀ ≤ b_le i := hy₀Q.2 i
        rw [hNcast]; linarith
      calc (N : ℚ)⁻¹ * (A_le i ⬝ᵥ y₀ + ∑ j ∈ inact, A_le i ⬝ᵥ yWit j)
          < (N : ℚ)⁻¹ * ((N : ℚ) * b_le i) :=
            mul_lt_mul_of_pos_left htot (inv_pos.mpr hN_pos)
        _ = b_le i := inv_mul_cancel_left₀ (ne_of_gt hN_pos) (b_le i)
    have hy_mid_obj : c ⬝ᵥ proj y_mid = γ := by
      have h0 : c ⬝ᵥ proj y₀ = γ := by
        have hm := hy₀F.2; rw [hFa_eq] at hm; exact hm.2
      have hall : ∀ j ∈ inact, c ⬝ᵥ proj (yWit j) = γ := fun j _ => by
        have hm := (hyWit_mem j).2; rw [hFa_eq] at hm; exact hm.2
      simp only [y_mid, map_smul, map_add, map_sum, dotProduct_smul, smul_eq_mul,
        dotProduct_add, dotProduct_sum]
      rw [h0, Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
      have hNcast : (N : ℚ) = (inact.card : ℚ) + 1 := by simp [N]
      have hsum : γ + (inact.card : ℚ) * γ = (N : ℚ) * γ := by rw [hNcast]; ring
      rw [hsum, inv_mul_cancel_left₀ (ne_of_gt hN_pos)]
    have hy_mid_act : ∀ i ∈ active a, A_le i ⬝ᵥ y_mid = b_le i := by
      intro i hi
      have hact : ∀ y ∈ QF a, A_le i ⬝ᵥ y = b_le i := (Finset.mem_filter.mp hi).2
      have hdot : A_le i ⬝ᵥ y_mid =
          (N : ℚ)⁻¹ * (A_le i ⬝ᵥ y₀ + ∑ j ∈ inact, A_le i ⬝ᵥ yWit j) := by
        simp only [y_mid, dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_sum]
      rw [hdot, hact y₀ hy₀F, Finset.sum_congr rfl fun j _ => hact (yWit j) (hyWit_mem j),
        Finset.sum_const, nsmul_eq_mul]
      have hNcast : (N : ℚ) = (inact.card : ℚ) + 1 := by simp [N]
      have hsum : b_le i + (inact.card : ℚ) * b_le i = (N : ℚ) * b_le i := by rw [hNcast]; ring
      rw [hsum, inv_mul_cancel_left₀ (ne_of_gt hN_pos)]
    ext y
    constructor
    · intro hyF
      refine ⟨hyF.1, fun i hi => (Finset.mem_filter.mp hi).2 y hyF⟩
    · rintro ⟨hyQ, hy_act⟩
      refine ⟨hyQ, ?_⟩
      rw [hFa_eq]
      refine ⟨hproj_eq ▸ ⟨y, hyQ, rfl⟩, ?_⟩
      let cands : Finset ℚ :=
        insert 1 (inact.image fun i =>
          (b_le i - A_le i ⬝ᵥ y_mid) / (|A_le i ⬝ᵥ (y_mid - y)| + 1))
      have hcands_ne : cands.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
      let eps : ℚ := cands.min' hcands_ne
      have heps_pos : 0 < eps := by
        rw [Finset.lt_min'_iff]
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · norm_num
        · rcases Finset.mem_image.mp hq' with ⟨i, hi, rfl⟩
          exact div_pos (sub_pos.mpr (hy_mid_strict i (Finset.mem_compl.mp hi)))
            (by linarith [abs_nonneg (A_le i ⬝ᵥ (y_mid - y))])
      let z : Fin d → ℚ := y_mid + eps • (y_mid - y)
      have hzQ : z ∈ Q := by
        refine ⟨?_, fun i => ?_⟩
        · have hsub_eq : A_eq *ᵥ (y_mid - y) = 0 := by
            rw [Matrix.mulVec_sub, hy_mid_eq, hyQ.1, sub_self]
          have hadd_eq : A_eq *ᵥ z = A_eq *ᵥ y_mid + eps • (A_eq *ᵥ (y_mid - y)) := by
            simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [hadd_eq, hy_mid_eq, hsub_eq, smul_zero, add_zero]
        · have hdot_z : A_le i ⬝ᵥ z = A_le i ⬝ᵥ y_mid + eps * (A_le i ⬝ᵥ (y_mid - y)) := by
            simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul]
          change A_le i ⬝ᵥ z ≤ b_le i
          rw [hdot_z]
          by_cases hi : i ∈ active a
          · have hsub_le : A_le i ⬝ᵥ (y_mid - y) = 0 := by
              rw [dotProduct_sub, hy_mid_act i hi, hy_act i hi, sub_self]
            rw [hy_mid_act i hi, hsub_le, mul_zero, add_zero]
          · have hi_in : i ∈ inact := Finset.mem_compl.mpr hi
            have heps_le : eps ≤ (b_le i - A_le i ⬝ᵥ y_mid) / (|A_le i ⬝ᵥ (y_mid - y)| + 1) :=
              Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi_in, rfl⟩))
            have hden_pos : 0 < |A_le i ⬝ᵥ (y_mid - y)| + 1 := by
              linarith [abs_nonneg (A_le i ⬝ᵥ (y_mid - y))]
            have hmul : eps * (|A_le i ⬝ᵥ (y_mid - y)| + 1) ≤ b_le i - A_le i ⬝ᵥ y_mid :=
              (le_div_iff₀ hden_pos).mp heps_le
            have hle1 : eps * (A_le i ⬝ᵥ (y_mid - y)) ≤ eps * (|A_le i ⬝ᵥ (y_mid - y)| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [le_abs_self (A_le i ⬝ᵥ (y_mid - y))])
                (le_of_lt heps_pos)
            linarith
      have hz_le : c ⬝ᵥ proj z ≤ γ := hcQ_valid z hzQ
      have hz_val : c ⬝ᵥ proj z = γ + eps * (γ - c ⬝ᵥ proj y) := by
        simp only [z, map_add, map_smul, map_sub, dotProduct_add, dotProduct_smul, dotProduct_sub,
          smul_eq_mul, hy_mid_obj]
      rw [hz_val] at hz_le
      have hge : γ ≤ c ⬝ᵥ proj y := by
        have hnonpos : eps * (γ - c ⬝ᵥ proj y) ≤ 0 := by linarith
        have hdiff : γ - c ⬝ᵥ proj y ≤ 0 :=
          nonpos_of_mul_nonpos_right hnonpos heps_pos
        linarith
      exact le_antisymm (hcQ_valid y hyQ) hge
  have hact_inj : Function.Injective active := by
    intro a₁ a₂ hact_eq
    have hQF_eq : QF a₁ = QF a₂ := by
      rw [hQF_eq_active a₁, hQF_eq_active a₂, hact_eq]
    have hF_eq : F a₁ = F a₂ := by
      ext x
      have hmem : ∀ a : ι, x ∈ F a ↔ ∃ y ∈ QF a, proj y = x := by
        intro a
        constructor
        · intro hxF
          obtain ⟨c, γ, _, hFa_eq⟩ := hface a
          have hxP : x ∈ P := by rw [hFa_eq] at hxF; exact hxF.1
          rw [← hproj_eq] at hxP
          rcases hxP with ⟨y, hyQ, rfl⟩
          exact ⟨y, ⟨hyQ, hxF⟩, rfl⟩
        · rintro ⟨y, hyQF, rfl⟩; exact hyQF.2
      rw [hmem a₁, hmem a₂, hQF_eq]
    exact hinj hF_eq
  calc Fintype.card ι
      ≤ Fintype.card (Finset (Fin f)) := Fintype.card_le_of_injective active hact_inj
    _ = 2 ^ f := by rw [Fintype.card_finset, Fintype.card_fin]

end ConvexAndFaceCount

end PNP.Pashkovich14SymExtensionStructCore
