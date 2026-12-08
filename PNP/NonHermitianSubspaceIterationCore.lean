/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# Non-Hermitian Subspace Iteration & Schur-Vector Convergence (`Stewart '76`, `Saad '11`)

This module formalizes columnwise Gram–Schmidt QR convergence of non-Hermitian subspace iteration
to ordered Schur vectors, together with step-by-step simultaneous-iteration equivalence,
quantitative geometric convergence rates, and an exact non-normal transient-growth counterexample.

## Main Results

1. **Spectral Projectors & Unitary Equivariance (`Section 1`–`Section 2`):**
   - `spectralProjector`: spectral projection onto the maximal generalized eigenspace of a square
     complex matrix `A : Matrix (Fin n) (Fin n) ℂ` at scalar `μ`, defined from the internal direct
     sum of maximal generalized eigenspaces over `ℂ` (`Saad '11`, §1.8.2).
   - `gramSchmidt_comp_linearIsometry` and `gramSchmidtNormed_comp_linearIsometry`: equivariance of
     Gram–Schmidt orthogonalization and normalization under linear isometries.
   - `gramSchmidt_add_mem_prev_span`: invariance of the `j`-th Gram–Schmidt vector under adding any
     linear combination of the preceding vectors `0, ..., j - 1`.
   - `saad_alg_5_1_eq_alg_5_2_phase`: columnwise equivalence (up to unit-modulus phases) between
     single-shot QR of `A ^ k * X₀` and step-by-step orthogonalized subspace iteration
     (`Saad '11`, Algorithms 5.1–5.2).
2. **Upper-Triangular Dominant Eigenvectors & Trailing Nilpotent Decay (`Section 3`):**
   - `triEigenvector`: explicit backward-recursive construction of unit-diagonal dominant
     eigenvectors for an upper-triangular Schur factor `T`.
   - `tri_maxGenEigenspace_eq_span`: exact 1-dimensional characterization of each dominant maximal
     generalized eigenspace without Jordan normal form.
   - `tri_trailing_pow_div_tendsto_zero`: decay of `‖T ^ k *ᵥ w‖ / ‖μ j‖ ^ k → 0` for any vector
     `w` in the trailing spectral subspace `ker (P_T m)`, handling arbitrary Jordan blocks.
3. **Essential Schur-Vector Convergence & Non-Normal Transients (`Section 4`):**
   - `subspace_iteration_convergence`: full proof discharging the open columnwise Gram–Schmidt QR
     Schur-vector phase convergence specification (`Stewart '76` `doi:10.1007/BF01462265`;
     `Saad '11` `doi:10.1137/1.9781611970739`, §5.1, Theorem 5.1, eqs. (5.2)–(5.3)).
   - `stewart76_nonnormal_transient_growth_witness`: concrete exact-rational non-normal `2 × 2`
     upper-triangular matrix proving that the dominant-subspace angle strictly increases at step 1
     (`sin² θ₁ > sin² θ₀`) before asymptotically decaying to `0`, separating non-Hermitian
     subspace iteration from Hermitian monotonic projection-gap decay.

## Prior-Art Attribution

Strictly advances beyond the Hermitian projection-gap decay in `TauCetiProject/TauCeti`
(`SubspaceIteration.lean`) and 1-step trace ascent in `google-deepmind/formal-papers`, and
discharges the open non-Hermitian Schur-vector convergence specification in
`facebookresearch/atlas-lean` (`WantedExt/Analysis/SubspaceIterationWanted.lean`).

## References

- G. W. Stewart, *Simultaneous iteration for computing invariant subspaces of non-Hermitian
  matrices*, *Numerische Mathematik* 25(2):123–136, 1976 (`doi:10.1007/BF01462265`).
- Y. Saad, *Numerical Methods for Large Eigenvalue Problems* (Revised Edition), SIAM, 2011
  (`doi:10.1137/1.9781611970739`).
-/

set_option autoImplicit false

namespace PNP.NonHermitianSubspaceIterationCore

open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Filter Topology

/-! ## Section 1: Spectral Projectors from Internal Generalized-Eigenspace Direct Sums -/

section SpectralProjectors

/-- Spectral projection endomorphism onto the maximal generalized eigenspace at `μ` in the
internal direct-sum decomposition of `f : Module.End ℂ (Fin n → ℂ)` (`Saad '11`, §1.8.2). -/
noncomputable def spectralProjectorLin {n : ℕ} (f : Module.End ℂ (Fin n → ℂ)) (μ : ℂ) :
    Module.End ℂ (Fin n → ℂ) := by
  classical
  let E : ℂ → Submodule ℂ (Fin n → ℂ) := fun lam => f.maxGenEigenspace lam
  have h : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.independent_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top f)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  exact (E μ).subtype.comp
    ((DirectSum.component ℂ ℂ (fun lam => E lam) μ).comp (DirectSum.decomposeLinearEquiv E).toLinearMap)

/-- Spectral projector matrix of `A : Matrix (Fin n) (Fin n) ℂ` at scalar `μ`, sending each vector
to its component in the maximal generalized eigenspace `maxGenEigenspace A μ` (and to `0` when `μ`
is not an eigenvalue). -/
noncomputable def spectralProjector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.toLinAlgEquiv'.symm (spectralProjectorLin (Matrix.toLinAlgEquiv' A) μ)

/-- Applying `spectralProjectorLin f μ` always lands in `f.maxGenEigenspace μ`. -/
theorem spectralProjectorLin_apply_mem {n : ℕ} (f : Module.End ℂ (Fin n → ℂ)) (μ : ℂ)
    (v : Fin n → ℂ) :
    spectralProjectorLin f μ v ∈ f.maxGenEigenspace μ := by
  classical
  let E : ℂ → Submodule ℂ (Fin n → ℂ) := fun lam => f.maxGenEigenspace lam
  have h : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.independent_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top f)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  exact (DirectSum.decompose E v μ).property

/-- `spectralProjectorLin f μ` fixes every vector in `f.maxGenEigenspace μ`. -/
theorem spectralProjectorLin_apply_of_mem {n : ℕ} (f : Module.End ℂ (Fin n → ℂ)) {μ : ℂ}
    {v : Fin n → ℂ} (hv : v ∈ f.maxGenEigenspace μ) :
    spectralProjectorLin f μ v = v := by
  classical
  let E : ℂ → Submodule ℂ (Fin n → ℂ) := fun lam => f.maxGenEigenspace lam
  have h : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.independent_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top f)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  exact DirectSum.decompose_of_mem_same E hv

/-- `spectralProjectorLin f μ` vanishes on `f.maxGenEigenspace ν` for `ν ≠ μ`. -/
theorem spectralProjectorLin_apply_of_mem_ne {n : ℕ} (f : Module.End ℂ (Fin n → ℂ)) {μ ν : ℂ}
    (hνμ : ν ≠ μ) {v : Fin n → ℂ} (hv : v ∈ f.maxGenEigenspace ν) :
    spectralProjectorLin f μ v = 0 := by
  classical
  let E : ℂ → Submodule ℂ (Fin n → ℂ) := fun lam => f.maxGenEigenspace lam
  have h : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.independent_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top f)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  exact DirectSum.decompose_of_mem_ne E hv hνμ

/-- Every vector decomposes as the finite sum of its nonzero spectral projections. -/
theorem eq_sum_spectralProjectorLin {n : ℕ} (f : Module.End ℂ (Fin n → ℂ)) (v : Fin n → ℂ) :
    ∃ S : Finset ℂ, v = ∑ lam ∈ S, spectralProjectorLin f lam v := by
  classical
  let E : ℂ → Submodule ℂ (Fin n → ℂ) := fun lam => f.maxGenEigenspace lam
  have h : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.independent_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top f)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  let d := DirectSum.decompose E v
  refine ⟨d.support, ?_⟩
  exact (DirectSum.sum_support_decompose E v).symm

/-- Matrix-vector action of `spectralProjector A μ` equals `spectralProjectorLin`. -/
theorem spectralProjector_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (v : Fin n → ℂ) :
    (spectralProjector A μ) *ᵥ v = spectralProjectorLin (Matrix.toLinAlgEquiv' A) μ v := by
  unfold spectralProjector
  rw [← Matrix.toLinAlgEquiv'_apply, Matrix.toLinAlgEquiv'.apply_symm_apply]

/-- Uniqueness of spectral decomposition: if `v = ∑ lam ∈ S, w lam` with
`w lam ∈ maxGenEigenspace f lam`, then `spectralProjectorLin f μ v` equals `w μ` if `μ ∈ S` and
`0` otherwise. -/
theorem spectralProjectorLin_sum_of_mem {n : ℕ} (f : Module.End ℂ (Fin n → ℂ))
    (S : Finset ℂ) (w : ℂ → (Fin n → ℂ)) (hw : ∀ lam ∈ S, w lam ∈ f.maxGenEigenspace lam) (μ : ℂ) :
    spectralProjectorLin f μ (∑ lam ∈ S, w lam) = if μ ∈ S then w μ else 0 := by
  classical
  rw [map_sum]
  by_cases hμ : μ ∈ S
  · simp only [hμ, ↓reduceIte]
    rw [Finset.sum_eq_single μ]
    · exact spectralProjectorLin_apply_of_mem f (hw μ hμ)
    · intro lam hlam hne
      exact spectralProjectorLin_apply_of_mem_ne f hne (hw lam hlam)
    · intro h; exact absurd hμ h
  · simp only [hμ, ↓reduceIte]
    refine Finset.sum_eq_zero fun lam hlam => ?_
    have hne : lam ≠ μ := fun heq => hμ (heq ▸ hlam)
    exact spectralProjectorLin_apply_of_mem_ne f hne (hw lam hlam)

/-- Helper connecting `(Matrix.toLinAlgEquiv' M - μ • 1) ^ k` to `(M - μ • 1) ^ k *ᵥ x`. -/
private theorem toLinAlgEquiv'_sub_smul_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (k : ℕ) (x : Fin n → ℂ) :
    ((Matrix.toLinAlgEquiv' M - μ • (1 : Module.End ℂ (Fin n → ℂ))) ^ k) x =
      ((M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) *ᵥ x := by
  have hsub : Matrix.toLinAlgEquiv' M - μ • (1 : Module.End ℂ (Fin n → ℂ)) =
      Matrix.toLinAlgEquiv' (M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [map_sub, map_smul, map_one]
  rw [hsub, ← map_pow, Matrix.toLinAlgEquiv'_apply]

/-- Similarity conjugation of maximal generalized eigenspaces under an invertible matrix `Q`. -/
theorem mem_maxGenEigenspace_conj {n : ℕ} {Q T : Matrix (Fin n) (Fin n) ℂ}
    (hQ1 : Q * star Q = 1) (hQ2 : star Q * Q = 1) {μ : ℂ} {v : Fin n → ℂ} :
    v ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' T) μ ↔
      Q *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' (Q * T * star Q)) μ := by
  let A := Q * T * star Q
  have hpow : ∀ k : ℕ, ((A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) *ᵥ (Q *ᵥ v) =
      Q *ᵥ (((T - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) *ᵥ v) := by
    intro k
    have hconj : A - μ • (1 : Matrix (Fin n) (Fin n) ℂ) =
        Q * (T - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) * star Q := by
      simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hQ1]
    have hcpow : (Q * (T - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) * star Q) ^ k =
        Q * ((T - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) * star Q := by
      induction k with
      | zero => simp [hQ1]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        calc
          Q * (T - μ • 1) ^ k * star Q * (Q * (T - μ • 1) * star Q)
              = Q * (T - μ • 1) ^ k * (star Q * Q) * (T - μ • 1) * star Q := by
                simp only [Matrix.mul_assoc]
          _ = Q * ((T - μ • 1) ^ k * (T - μ • 1)) * star Q := by
                rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    calc
      ((A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) *ᵥ (Q *ᵥ v)
          = (Q * ((T - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) * star Q * Q) *ᵥ v := by
            rw [hconj, hcpow, Matrix.mulVec_mulVec]
      _ = (Q * ((T - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k)) *ᵥ v := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ2, Matrix.mul_one]
      _ = Q *ᵥ (((T - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
  simp only [Module.End.mem_maxGenEigenspace]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [toLinAlgEquiv'_sub_smul_pow] at hk ⊢
    rw [hpow, hk, Matrix.mulVec_zero]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [toLinAlgEquiv'_sub_smul_pow] at hk ⊢
    rw [hpow] at hk
    have hstar := congrArg (fun x => star Q *ᵥ x) hk
    rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec, Matrix.mulVec_zero] at hstar
    exact hstar

/-- Unitary similarity covariance of `spectralProjector`: for `Q ∈ unitaryGroup (Fin n) ℂ`,
`spectralProjector (Q * T * star Q) μ = Q * spectralProjector T μ * star Q`. -/
theorem spectralProjector_unitary_conj {n : ℕ} {Q T : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) (μ : ℂ) :
    spectralProjector (Q * T * star Q) μ = Q * spectralProjector T μ * star Q := by
  have hQ1 : Q * star Q = 1 := (Matrix.mem_unitaryGroup_iff).1 hQ
  have hQ2 : star Q * Q = 1 := (Matrix.mem_unitaryGroup_iff').1 hQ
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLinAlgEquiv'_apply]
  rw [spectralProjector_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    spectralProjector_mulVec]
  let y := star Q *ᵥ x
  obtain ⟨S, hSy⟩ := eq_sum_spectralProjectorLin (Matrix.toLinAlgEquiv' T) y
  have hx : x = ∑ lam ∈ S, Q *ᵥ spectralProjectorLin (Matrix.toLinAlgEquiv' T) lam y := by
    have h1 : x = Q *ᵥ y := by simp [y, Matrix.mulVec_mulVec, hQ1]
    calc
      x = Q *ᵥ y := h1
      _ = Q *ᵥ (∑ lam ∈ S, spectralProjectorLin (Matrix.toLinAlgEquiv' T) lam y) :=
        congrArg (Q *ᵥ ·) hSy
      _ = ∑ lam ∈ S, Q *ᵥ spectralProjectorLin (Matrix.toLinAlgEquiv' T) lam y := Matrix.mulVec_sum _ _ _
  have hL : spectralProjectorLin (Matrix.toLinAlgEquiv' (Q * T * star Q)) μ x =
      if μ ∈ S then Q *ᵥ spectralProjectorLin (Matrix.toLinAlgEquiv' T) μ y else 0 := by
    conv_lhs => rw [hx]
    exact spectralProjectorLin_sum_of_mem _ S _ (fun lam _ =>
      (mem_maxGenEigenspace_conj hQ1 hQ2).1 (spectralProjectorLin_apply_mem _ lam y)) μ
  rw [hL]
  change (if μ ∈ S then Q *ᵥ spectralProjectorLin (Matrix.toLinAlgEquiv' T) μ y else 0) =
    Q *ᵥ spectralProjectorLin (Matrix.toLinAlgEquiv' T) μ y
  by_cases hμ : μ ∈ S
  · simp [hμ]
  · simp only [hμ, ↓reduceIte]
    have h0 : spectralProjectorLin (Matrix.toLinAlgEquiv' T) μ y = 0 := by
      have hdecomp := spectralProjectorLin_sum_of_mem (Matrix.toLinAlgEquiv' T) S
        (fun lam => spectralProjectorLin (Matrix.toLinAlgEquiv' T) lam y)
        (fun lam _ => spectralProjectorLin_apply_mem _ lam y) μ
      rw [← hSy] at hdecomp
      simpa [hμ] using hdecomp
    rw [h0, Matrix.mulVec_zero]

end SpectralProjectors

/-! ## Section 2: Unitary Equivariance & Invariance of Gram–Schmidt QR -/

section GramSchmidtEquivariance

/-- Unitary matrix `Q ∈ Matrix.unitaryGroup (Fin n) ℂ` acting as a linear isometry equivalence
on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def unitaryLinearIsometryEquiv {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := by
  have hQ1 : Q * star Q = 1 := (Matrix.mem_unitaryGroup_iff).1 hQ
  have hQ2 : star Q * Q = 1 := (Matrix.mem_unitaryGroup_iff').1 hQ
  refine
    { toFun := fun x => WithLp.toLp 2 (Q *ᵥ x.ofLp)
      invFun := fun x => WithLp.toLp 2 (star Q *ᵥ x.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul]
      left_inv := fun x => by ext i; simp [Matrix.mulVec_mulVec, hQ2]
      right_inv := fun x => by ext i; simp [Matrix.mulVec_mulVec, hQ1]
      norm_map' := fun x => ?_ }
  have hsq : ‖WithLp.toLp 2 (Q *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hinner : ∑ i : Fin n, ‖(Q *ᵥ x.ofLp) i‖ ^ 2 = ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 := by
      have hC : ((∑ i : Fin n, ‖(Q *ᵥ x.ofLp) i‖ ^ 2 : ℝ) : ℂ) =
          ((∑ i : Fin n, ‖x.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        have hL : ∑ i : Fin n, ((‖(Q *ᵥ x.ofLp) i‖ : ℂ) ^ 2) =
            dotProduct (star (Q *ᵥ x.ofLp)) (Q *ᵥ x.ofLp) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hR : ∑ i : Fin n, ((‖x.ofLp i‖ : ℂ) ^ 2) =
            dotProduct (star x.ofLp) x.ofLp := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hL, hR]
        calc
          dotProduct (star (Q *ᵥ x.ofLp)) (Q *ᵥ x.ofLp)
              = dotProduct (star x.ofLp ᵥ* star Q) (Q *ᵥ x.ofLp) := by
                rw [Matrix.star_mulVec]; rfl
          _ = dotProduct (star x.ofLp) ((star Q * Q) *ᵥ x.ofLp) := by
                rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
          _ = dotProduct (star x.ofLp) x.ofLp := by rw [hQ2, Matrix.one_mulVec]
      exact Complex.ofReal_injective hC
    exact hinner
  change ‖WithLp.toLp 2 (Q *ᵥ x.ofLp)‖ = ‖x‖
  have h1 : 0 ≤ ‖WithLp.toLp 2 (Q *ᵥ x.ofLp)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

/-- Pointwise evaluation of `unitaryLinearIsometryEquiv hQ`. -/
@[simp] theorem unitaryLinearIsometryEquiv_apply {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    unitaryLinearIsometryEquiv hQ x = WithLp.toLp 2 (Q *ᵥ x.ofLp) := rfl

/-- Gram–Schmidt orthogonalization commutes with any linear isometry equivalence. -/
theorem gramSchmidt_comp_linearIsometry {ι E F : Type*} [LinearOrder ι] [WellFoundedLT ι]
    [LocallyFiniteOrderBot ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : E ≃ₗᵢ[ℂ] F) (f : ι → E) (j : ι) :
    InnerProductSpace.gramSchmidt ℂ (fun i => U (f i)) j =
      U (InnerProductSpace.gramSchmidt ℂ f j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [InnerProductSpace.gramSchmidt_def, InnerProductSpace.gramSchmidt_def, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i < j := Finset.mem_Iio.1 hi
    rw [ih i hij]
    simp only [Submodule.starProjection_singleton, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map, map_smul]

/-- Normalized Gram–Schmidt commutes with any linear isometry equivalence. -/
theorem gramSchmidtNormed_comp_linearIsometry {ι E F : Type*} [LinearOrder ι] [WellFoundedLT ι]
    [LocallyFiniteOrderBot ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : E ≃ₗᵢ[ℂ] F) (f : ι → E) (j : ι) :
    InnerProductSpace.gramSchmidtNormed ℂ (fun i => U (f i)) j =
      U (InnerProductSpace.gramSchmidtNormed ℂ f j) := by
  unfold InnerProductSpace.gramSchmidtNormed
  rw [gramSchmidt_comp_linearIsometry, LinearIsometryEquiv.norm_map, map_smul]

/-- Rank-1 orthogonal projection formula using `gramSchmidtNormed`: for any `i`,
`(ℂ ∙ gramSchmidt ℂ f i).starProjection v = ⟪gramSchmidtNormed ℂ f i, v⟫_ℂ • gramSchmidtNormed ℂ f i`. -/
theorem starProjection_gramSchmidt_eq_normed {ι E : Type*} [LinearOrder ι] [WellFoundedLT ι]
    [LocallyFiniteOrderBot ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : ι → E) (i : ι) (v : E) :
    (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection v =
      ⟪InnerProductSpace.gramSchmidtNormed ℂ f i, v⟫_ℂ •
        InnerProductSpace.gramSchmidtNormed ℂ f i := by
  rw [Submodule.starProjection_singleton]
  unfold InnerProductSpace.gramSchmidtNormed
  by_cases h0 : InnerProductSpace.gramSchmidt ℂ f i = 0
  · simp [h0]
  · have hn : (‖InnerProductSpace.gramSchmidt ℂ f i‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    rw [inner_smul_left, smul_smul]
    congr 1
    simp only [map_inv₀, RCLike.conj_ofReal]
    field_simp [hn]
    norm_cast

/-- Explicit expansion of `gramSchmidt ℂ f j` in terms of `gramSchmidtNormed ℂ f i` (`i < j`). -/
theorem gramSchmidt_eq_sub_sum_normed {ι E : Type*} [LinearOrder ι] [WellFoundedLT ι]
    [LocallyFiniteOrderBot ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : ι → E) (j : ι) :
    InnerProductSpace.gramSchmidt ℂ f j =
      f j - ∑ i ∈ Finset.Iio j,
        ⟪InnerProductSpace.gramSchmidtNormed ℂ f i, f j⟫_ℂ •
          InnerProductSpace.gramSchmidtNormed ℂ f i := by
  rw [InnerProductSpace.gramSchmidt_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ => starProjection_gramSchmidt_eq_normed f i (f j)

/-- Every `f k` for `k < j` is reproduced by the sum of its projections onto `gramSchmidt ℂ f i`
for `i < j`. -/
theorem sum_starProjection_gramSchmidt_self {ι E : Type*} [LinearOrder ι] [WellFoundedLT ι]
    [LocallyFiniteOrderBot ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : ι → E) {k j : ι} (hkj : k < j) :
    ∑ i ∈ Finset.Iio j, (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection (f k) = f k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have hdecomp := InnerProductSpace.gramSchmidt_def' ℂ f k
    have hsplit : ∀ i ∈ Finset.Iio j,
        (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection (f k) =
          (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection
            (InnerProductSpace.gramSchmidt ℂ f k) +
          ∑ p ∈ Finset.Iio k,
            (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection
              ((ℂ ∙ InnerProductSpace.gramSchmidt ℂ f p).starProjection (f k)) := by
      intro i _
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ Finset.Iio j,
        (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection
          (InnerProductSpace.gramSchmidt ℂ f k) = InnerProductSpace.gramSchmidt ℂ f k := by
      rw [Finset.sum_eq_single k]
      · exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self _)
      · intro i _ hik
        rw [Submodule.starProjection_singleton,
          InnerProductSpace.gramSchmidt_orthogonal ℂ f hik, zero_div, zero_smul]
      · intro h; exact absurd (Finset.mem_Iio.2 hkj) h
    have h2 : ∑ i ∈ Finset.Iio j, ∑ p ∈ Finset.Iio k,
        (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection
          ((ℂ ∙ InnerProductSpace.gramSchmidt ℂ f p).starProjection (f k)) =
        ∑ p ∈ Finset.Iio k,
          (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f p).starProjection (f k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpk : p < k := Finset.mem_Iio.1 hp
      rw [Finset.sum_eq_single p]
      · exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
      · intro i _ hip
        rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton,
          inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℂ f hip, mul_zero,
          zero_div, zero_smul]
      · intro h; exact absurd (Finset.mem_Iio.2 (hpk.trans hkj)) h
    rw [h1, h2, ← hdecomp]

/-- **Shift Invariance of Gram–Schmidt:** adding any linear combination of `{f i | i < j}` to `f j`
leaves the `j`-th Gram–Schmidt orthogonalized residual unchanged. -/
theorem gramSchmidt_eq_of_sub_mem_prev_span {ι E : Type*} [LinearOrder ι] [WellFoundedLT ι]
    [LocallyFiniteOrderBot ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : ι → E) (j : ι) (z : E) (γ : ι → ℂ)
    (hz : z = f j + ∑ k ∈ Finset.Iio j, γ k • f k) :
    InnerProductSpace.gramSchmidt ℂ f j =
      z - ∑ i ∈ Finset.Iio j,
        ⟪InnerProductSpace.gramSchmidtNormed ℂ f i, z⟫_ℂ •
          InnerProductSpace.gramSchmidtNormed ℂ f i := by
  have hproj_sum : ∑ i ∈ Finset.Iio j,
      ⟪InnerProductSpace.gramSchmidtNormed ℂ f i, ∑ k ∈ Finset.Iio j, γ k • f k⟫_ℂ •
        InnerProductSpace.gramSchmidtNormed ℂ f i = ∑ k ∈ Finset.Iio j, γ k • f k := by
    calc
      ∑ i ∈ Finset.Iio j,
          ⟪InnerProductSpace.gramSchmidtNormed ℂ f i, ∑ k ∈ Finset.Iio j, γ k • f k⟫_ℂ •
            InnerProductSpace.gramSchmidtNormed ℂ f i
          = ∑ i ∈ Finset.Iio j,
              (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection
                (∑ k ∈ Finset.Iio j, γ k • f k) :=
            Finset.sum_congr rfl fun i _ => (starProjection_gramSchmidt_eq_normed f i _).symm
      _ = ∑ i ∈ Finset.Iio j, ∑ k ∈ Finset.Iio j,
            γ k • (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection (f k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
      _ = ∑ k ∈ Finset.Iio j, γ k •
            ∑ i ∈ Finset.Iio j, (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection (f k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.smul_sum).symm
      _ = ∑ k ∈ Finset.Iio j, γ k • f k :=
          Finset.sum_congr rfl fun k hk => by
            rw [sum_starProjection_gramSchmidt_self f (Finset.mem_Iio.1 hk)]
  rw [hz]
  have hlin : ∑ i ∈ Finset.Iio j,
      ⟪InnerProductSpace.gramSchmidtNormed ℂ f i,
        f j + ∑ k ∈ Finset.Iio j, γ k • f k⟫_ℂ •
        InnerProductSpace.gramSchmidtNormed ℂ f i =
      (∑ i ∈ Finset.Iio j,
        ⟪InnerProductSpace.gramSchmidtNormed ℂ f i, f j⟫_ℂ •
          InnerProductSpace.gramSchmidtNormed ℂ f i) +
      (∑ i ∈ Finset.Iio j,
        ⟪InnerProductSpace.gramSchmidtNormed ℂ f i, ∑ k ∈ Finset.Iio j, γ k • f k⟫_ℂ •
          InnerProductSpace.gramSchmidtNormed ℂ f i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_add_right, add_smul]
  rw [hlin, hproj_sum, gramSchmidt_eq_sub_sum_normed]
  abel

/-- Right-multiplying a column basis by an invertible upper-triangular matrix `R` preserves
`gramSchmidtNormed` up to explicit unit-modulus column phases `R j j / ‖R j j‖` (`Saad '11`,
equivalence of Algorithms 5.1 and 5.2). -/
theorem gramSchmidtNormed_right_upperTriangular_phase {n m : ℕ}
    (X : Fin m → EuclideanSpace ℂ (Fin n)) (_hInd : LinearIndependent ℂ X)
    (R : Matrix (Fin m) (Fin m) ℂ) (hRtri : R.IsUpperTriangular)
    (hRdiag : ∀ j : Fin m, R j j ≠ 0) :
    let Y : Fin m → EuclideanSpace ℂ (Fin n) := fun j => ∑ i : Fin m, R i j • X i
    ∀ j : Fin m,
      InnerProductSpace.gramSchmidtNormed ℂ Y j =
        (R j j / (‖R j j‖ : ℂ)) • InnerProductSpace.gramSchmidtNormed ℂ X j := by
  intro Y
  have hYspan : ∀ j : Fin m, ∀ k < j,
      InnerProductSpace.gramSchmidtNormed ℂ Y k =
        (R k k / (‖R k k‖ : ℂ)) • InnerProductSpace.gramSchmidtNormed ℂ X k →
      ∀ v : EuclideanSpace ℂ (Fin n),
        ⟪InnerProductSpace.gramSchmidtNormed ℂ Y k, v⟫_ℂ •
          InnerProductSpace.gramSchmidtNormed ℂ Y k =
        ⟪InnerProductSpace.gramSchmidtNormed ℂ X k, v⟫_ℂ •
          InnerProductSpace.gramSchmidtNormed ℂ X k := by
    intro j k _ hEq v
    rw [hEq, inner_smul_left, smul_smul]
    congr 1
    have hne : (‖R k k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hRdiag k))
    have hunit : (starRingEnd ℂ (R k k / (‖R k k‖ : ℂ))) * (R k k / (‖R k k‖ : ℂ)) = 1 := by
      rw [map_div₀, Complex.conj_ofReal]
      have hmul : starRingEnd ℂ (R k k) * R k k = (‖R k k‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp [hne]
      exact hmul
    calc
      (starRingEnd ℂ) (R k k / ↑‖R k k‖) * ⟪InnerProductSpace.gramSchmidtNormed ℂ X k, v⟫_ℂ *
          (R k k / ↑‖R k k‖)
          = ((starRingEnd ℂ) (R k k / ↑‖R k k‖) * (R k k / ↑‖R k k‖)) *
              ⟪InnerProductSpace.gramSchmidtNormed ℂ X k, v⟫_ℂ := by ring
      _ = ⟪InnerProductSpace.gramSchmidtNormed ℂ X k, v⟫_ℂ := by rw [hunit, one_mul]
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hYj : Y j = R j j • X j + ∑ i ∈ Finset.Iio j, R i j • X i := by
      change ∑ i : Fin m, R i j • X i = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      refine (Finset.sum_subset (fun i hi => Finset.mem_erase.2 ⟨(Finset.mem_Iio.1 hi).ne,
        Finset.mem_univ i⟩) fun i hi hnot => ?_).symm
      have hij : j < i := lt_of_le_of_ne (not_lt.1 (by simpa [Finset.mem_Iio] using hnot))
        (Finset.mem_erase.1 hi).1.symm
      rw [hRtri hij, zero_smul]
    have hgs : InnerProductSpace.gramSchmidt ℂ Y j =
        R j j • InnerProductSpace.gramSchmidt ℂ X j := by
      rw [gramSchmidt_eq_sub_sum_normed]
      have hsum_eq : ∑ i ∈ Finset.Iio j,
          ⟪InnerProductSpace.gramSchmidtNormed ℂ Y i, Y j⟫_ℂ •
            InnerProductSpace.gramSchmidtNormed ℂ Y i =
          ∑ i ∈ Finset.Iio j,
            ⟪InnerProductSpace.gramSchmidtNormed ℂ X i, Y j⟫_ℂ •
              InnerProductSpace.gramSchmidtNormed ℂ X i :=
        Finset.sum_congr rfl fun i hi => hYspan j i (Finset.mem_Iio.1 hi) (ih i (Finset.mem_Iio.1 hi)) (Y j)
      rw [hsum_eq, hYj]
      have hsub_zero : (∑ i ∈ Finset.Iio j, R i j • X i) -
          ∑ p ∈ Finset.Iio j,
            ⟪InnerProductSpace.gramSchmidtNormed ℂ X p, ∑ i ∈ Finset.Iio j, R i j • X i⟫_ℂ •
              InnerProductSpace.gramSchmidtNormed ℂ X p = 0 := by
        have hrepr : ∑ p ∈ Finset.Iio j,
            ⟪InnerProductSpace.gramSchmidtNormed ℂ X p, ∑ i ∈ Finset.Iio j, R i j • X i⟫_ℂ •
              InnerProductSpace.gramSchmidtNormed ℂ X p = ∑ i ∈ Finset.Iio j, R i j • X i := by
          calc
            _ = ∑ p ∈ Finset.Iio j,
                (ℂ ∙ InnerProductSpace.gramSchmidt ℂ X p).starProjection
                  (∑ i ∈ Finset.Iio j, R i j • X i) :=
              Finset.sum_congr rfl fun p _ => (starProjection_gramSchmidt_eq_normed X p _).symm
            _ = ∑ i ∈ Finset.Iio j, R i j •
                ∑ p ∈ Finset.Iio j,
                  (ℂ ∙ InnerProductSpace.gramSchmidt ℂ X p).starProjection (X i) := by
              simp_rw [map_sum, map_smul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => (Finset.smul_sum).symm
            _ = ∑ i ∈ Finset.Iio j, R i j • X i :=
              Finset.sum_congr rfl fun i hi => by
                rw [sum_starProjection_gramSchmidt_self X (Finset.mem_Iio.1 hi)]
        rw [hrepr, sub_self]
      have hlin : ∑ p ∈ Finset.Iio j,
          ⟪InnerProductSpace.gramSchmidtNormed ℂ X p,
            R j j • X j + ∑ i ∈ Finset.Iio j, R i j • X i⟫_ℂ •
            InnerProductSpace.gramSchmidtNormed ℂ X p =
          R j j • (∑ p ∈ Finset.Iio j,
            ⟪InnerProductSpace.gramSchmidtNormed ℂ X p, X j⟫_ℂ •
              InnerProductSpace.gramSchmidtNormed ℂ X p) +
          ∑ p ∈ Finset.Iio j,
            ⟪InnerProductSpace.gramSchmidtNormed ℂ X p, ∑ i ∈ Finset.Iio j, R i j • X i⟫_ℂ •
              InnerProductSpace.gramSchmidtNormed ℂ X p := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [inner_add_right, inner_smul_right, add_smul, smul_smul]
      rw [hlin, gramSchmidt_eq_sub_sum_normed, smul_sub]
      calc
        R j j • X j + ∑ i ∈ Finset.Iio j, R i j • X i -
            (R j j • ∑ p ∈ Finset.Iio j,
                ⟪InnerProductSpace.gramSchmidtNormed ℂ X p, X j⟫_ℂ •
                  InnerProductSpace.gramSchmidtNormed ℂ X p +
              ∑ p ∈ Finset.Iio j,
                ⟪InnerProductSpace.gramSchmidtNormed ℂ X p, ∑ i ∈ Finset.Iio j, R i j • X i⟫_ℂ •
                  InnerProductSpace.gramSchmidtNormed ℂ X p)
            = (R j j • X j - R j j • ∑ p ∈ Finset.Iio j,
                ⟪InnerProductSpace.gramSchmidtNormed ℂ X p, X j⟫_ℂ •
                  InnerProductSpace.gramSchmidtNormed ℂ X p) +
              ((∑ i ∈ Finset.Iio j, R i j • X i) -
                ∑ p ∈ Finset.Iio j,
                  ⟪InnerProductSpace.gramSchmidtNormed ℂ X p, ∑ i ∈ Finset.Iio j, R i j • X i⟫_ℂ •
                    InnerProductSpace.gramSchmidtNormed ℂ X p) := by abel
        _ = R j j • X j - R j j • ∑ p ∈ Finset.Iio j,
              ⟪InnerProductSpace.gramSchmidtNormed ℂ X p, X j⟫_ℂ •
                InnerProductSpace.gramSchmidtNormed ℂ X p := by rw [hsub_zero, add_zero]
    unfold InnerProductSpace.gramSchmidtNormed
    rw [hgs, norm_smul]
    push_cast
    rw [mul_inv, smul_smul, smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ac_rfl

/-- **Algorithm 5.1 vs. 5.2 Equivalence (`Saad '11`, §5.1):** If `Q₁ = GS(X)` and `Q₂ = GS(A * Q₁)`
(step-by-step orthogonalization), then whenever `X` and `A * X` have linearly independent columns,
`Q₂` equals `GS(A * X)` columnwise up to unit-modulus diagonal phases. -/
theorem saad_alg_5_1_eq_alg_5_2_phase {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (X : Fin m → EuclideanSpace ℂ (Fin n)) (hIndX : LinearIndependent ℂ X)
    (hIndAX : LinearIndependent ℂ (fun j => WithLp.toLp 2 (A *ᵥ (X j).ofLp))) :
    let Q₁ := InnerProductSpace.gramSchmidtNormed ℂ X
    let AQ₁ : Fin m → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 (A *ᵥ (Q₁ j).ofLp)
    let AX : Fin m → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 (A *ᵥ (X j).ofLp)
    ∀ j : Fin m, ∃ c : ℂ, ‖c‖ = 1 ∧
      InnerProductSpace.gramSchmidtNormed ℂ AX j =
        c • InnerProductSpace.gramSchmidtNormed ℂ AQ₁ j := by
  intro Q₁ AQ₁ AX
  let R : Matrix (Fin m) (Fin m) ℂ := fun i j => ⟪Q₁ i, X j⟫_ℂ
  have hRjj_eq : ∀ j : Fin m, R j j = (‖InnerProductSpace.gramSchmidt ℂ X j‖ : ℂ) := by
    intro j
    have hne : InnerProductSpace.gramSchmidt ℂ X j ≠ 0 :=
      InnerProductSpace.gramSchmidt_ne_zero j hIndX
    change ⟪InnerProductSpace.gramSchmidtNormed ℂ X j, X j⟫_ℂ = _
    rw [InnerProductSpace.gramSchmidt_def' ℂ X j, inner_add_right, inner_sum]
    have hsum0 : ∑ i ∈ Finset.Iio j,
        ⟪InnerProductSpace.gramSchmidtNormed ℂ X j,
          (ℂ ∙ InnerProductSpace.gramSchmidt ℂ X i).starProjection (X j)⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Submodule.starProjection_singleton, inner_smul_right]
      unfold InnerProductSpace.gramSchmidtNormed
      rw [inner_smul_left, InnerProductSpace.gramSchmidt_orthogonal ℂ X
        (Finset.mem_Iio.1 hi).ne', mul_zero, mul_zero]
    rw [hsum0, add_zero]
    unfold InnerProductSpace.gramSchmidtNormed
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp only [map_inv₀, RCLike.conj_ofReal]
    have hnorm : (‖InnerProductSpace.gramSchmidt ℂ X j‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
    field_simp [hnorm]
    norm_cast
  have hXeq : ∀ j : Fin m, X j = ∑ i : Fin m, R i j • Q₁ i := by
    intro j
    have hdef := InnerProductSpace.gramSchmidt_def' ℂ X j
    have hdiag : InnerProductSpace.gramSchmidt ℂ X j = R j j • Q₁ j := by
      have hne : InnerProductSpace.gramSchmidt ℂ X j ≠ 0 :=
        InnerProductSpace.gramSchmidt_ne_zero j hIndX
      rw [hRjj_eq j]
      unfold Q₁ InnerProductSpace.gramSchmidtNormed
      have hnorm : (‖InnerProductSpace.gramSchmidt ℂ X j‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
      rw [smul_smul]
      simp [hnorm]
    have hupper : ∀ i : Fin m, j < i → R i j = 0 := by
      intro i hji
      change ⟪InnerProductSpace.gramSchmidtNormed ℂ X i, X j⟫_ℂ = 0
      unfold InnerProductSpace.gramSchmidtNormed
      rw [inner_smul_left]
      have h1 : ⟪InnerProductSpace.gramSchmidt ℂ X i, X j⟫_ℂ = 0 := by
        have hmem : X j ∈ Submodule.span ℂ (Set.image (InnerProductSpace.gramSchmidt ℂ X)
            (Set.Iic j)) := by
          have h := InnerProductSpace.gramSchmidt_def' ℂ X j
          rw [h]
          refine Submodule.add_mem _ (Submodule.subset_span ⟨j, Set.mem_Iic.2 le_rfl, rfl⟩) ?_
          refine Submodule.sum_mem _ fun p hp => ?_
          rw [Submodule.starProjection_singleton]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, Set.mem_Iic.2 (Finset.mem_Iio.1 hp).le, rfl⟩)
        refine Submodule.span_induction (p := fun y _ => ⟪InnerProductSpace.gramSchmidt ℂ X i, y⟫_ℂ = 0)
          ?_ (inner_zero_right _) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
          (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero]) hmem
        rintro _ ⟨p, hp, rfl⟩
        exact InnerProductSpace.gramSchmidt_orthogonal ℂ X (lt_of_le_of_lt hp hji).ne'
      rw [h1, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, R i j • Q₁ i =
        ∑ i ∈ Finset.Iio j, (ℂ ∙ InnerProductSpace.gramSchmidt ℂ X i).starProjection (X j) := by
      rw [← Finset.sum_subset (fun i hi => Finset.mem_erase.2 ⟨(Finset.mem_Iio.1 hi).ne,
        Finset.mem_univ i⟩)]
      · exact Finset.sum_congr rfl fun i _ => (starProjection_gramSchmidt_eq_normed X i (X j)).symm
      · intro i hi hnot
        have hji : j < i := lt_of_le_of_ne (not_lt.1 (by simpa [Finset.mem_Iio] using hnot))
          (Finset.mem_erase.1 hi).1.symm
        rw [hupper i hji, zero_smul]
    rw [hrest, ← hdiag, ← hdef]
  have hRtri : R.IsUpperTriangular := by
    intro i j hji
    change ⟪InnerProductSpace.gramSchmidtNormed ℂ X i, X j⟫_ℂ = 0
    unfold InnerProductSpace.gramSchmidtNormed
    rw [inner_smul_left]
    have hmem : X j ∈ Submodule.span ℂ (Set.image (InnerProductSpace.gramSchmidt ℂ X) (Set.Iic j)) := by
      rw [InnerProductSpace.gramSchmidt_def' ℂ X j]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨j, Set.mem_Iic.2 le_rfl, rfl⟩) ?_
      refine Submodule.sum_mem _ fun p hp => ?_
      rw [Submodule.starProjection_singleton]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, Set.mem_Iic.2 (Finset.mem_Iio.1 hp).le, rfl⟩)
    have h0 : ⟪InnerProductSpace.gramSchmidt ℂ X i, X j⟫_ℂ = 0 := by
      refine Submodule.span_induction (p := fun y _ => ⟪InnerProductSpace.gramSchmidt ℂ X i, y⟫_ℂ = 0)
        ?_ (inner_zero_right _) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero]) hmem
      rintro _ ⟨p, hp, rfl⟩
      exact InnerProductSpace.gramSchmidt_orthogonal ℂ X (lt_of_le_of_lt hp hji).ne'
    rw [h0, mul_zero]
  have hRdiag : ∀ j : Fin m, R j j ≠ 0 := by
    intro j
    rw [hRjj_eq j]
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (InnerProductSpace.gramSchmidt_ne_zero j hIndX))
  have hAXeq : ∀ j : Fin m, AX j = ∑ i : Fin m, R i j • AQ₁ i := by
    intro j
    ext r
    change (A *ᵥ (X j).ofLp) r = (∑ i : Fin m, R i j • AQ₁ i).ofLp r
    rw [hXeq j]
    have hL : (∑ i : Fin m, R i j • Q₁ i).ofLp = ∑ i : Fin m, R i j • (Q₁ i).ofLp := by
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    have hR' : (∑ i : Fin m, R i j • AQ₁ i).ofLp = ∑ i : Fin m, R i j • (AQ₁ i).ofLp := by
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hL, hR', Matrix.mulVec_sum]
    simp only [AQ₁, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hIndAQ₁ : LinearIndependent ℂ AQ₁ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hRdet : R.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hRtri]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hRdiag i
    have hRunit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).2 (isUnit_iff_ne_zero.2 hRdet)
    obtain ⟨u, hu⟩ := hRunit
    let h := ((u⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ) : Matrix (Fin m) (Fin m) ℂ) *ᵥ g
    have hgh : g = R *ᵥ h := by
      simp only [h, Matrix.mulVec_mulVec, ← hu]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    have hsum0 : ∑ j : Fin m, h j • AX j = 0 := by
      calc
        ∑ j : Fin m, h j • AX j = ∑ j : Fin m, h j • ∑ i : Fin m, R i j • AQ₁ i :=
          Finset.sum_congr rfl fun j _ => by rw [hAXeq j]
        _ = ∑ i : Fin m, (∑ j : Fin m, R i j * h j) • AQ₁ i := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
        _ = ∑ i : Fin m, g i • AQ₁ i :=
          Finset.sum_congr rfl fun i _ => by
            have := congrFun hgh i
            simpa [Matrix.mulVec, dotProduct] using congrArg (· • AQ₁ i) this.symm
        _ = 0 := hg
    have hh0 : ∀ j, h j = 0 := Fintype.linearIndependent_iff.1 hIndAX h hsum0
    intro i
    have := congrFun hgh i
    simp only [Matrix.mulVec, dotProduct, hh0, mul_zero, Finset.sum_const_zero] at this
    exact this
  intro j
  refine ⟨R j j / (‖R j j‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 (hRdiag j))]
  · have hphase := gramSchmidtNormed_right_upperTriangular_phase AQ₁ hIndAQ₁ R hRtri hRdiag j
    simpa only [show (fun k => ∑ i : Fin m, R i k • AQ₁ i) = AX from funext fun k => (hAXeq k).symm]
      using hphase

end GramSchmidtEquivariance

/-! ## Section 3: Upper-Triangular Dominant Eigenvectors & Trailing Power Decay -/

section TriangularSpectral

/-- Explicit backward-recursive entries of the `j`-th dominant eigenvector of an upper-triangular
matrix `T` whose diagonal entries satisfy `T r r ≠ T j j` for all `r < j` (`(v_j)_j = 1`,
`(v_j)_r = 0` for `r > j`). -/
noncomputable def triEigenvectorEntry {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (r : Fin n) : ℂ :=
  if _hgt : j < r then 0
  else if _heq : r = j then 1
  else
    -(∑ s : Fin n, if _hrs : r < s then T r s * triEigenvectorEntry T j s else 0) /
      (T r r - T j j)
termination_by n - r.val
decreasing_by
  exact Nat.sub_lt_sub_left r.2 _hrs

/-- Dominant eigenvector `v_j` of upper-triangular `T`, normalized with `(v_j)_j = 1` and
`(v_j)_r = 0` for `r > j`. -/
noncomputable def triEigenvector {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : Fin n → ℂ :=
  fun r => triEigenvectorEntry T j r

/-- Entries of `triEigenvector T j` vanish strictly below the `j`-th row. -/
theorem triEigenvector_eq_zero_of_gt {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (j r : Fin n)
    (h : j < r) : triEigenvector T j r = 0 := by
  unfold triEigenvector
  rw [triEigenvectorEntry]
  simp [h]

/-- The `j`-th diagonal coordinate of `triEigenvector T j` is `1`. -/
theorem triEigenvector_self {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    triEigenvector T j j = 1 := by
  unfold triEigenvector
  rw [triEigenvectorEntry]
  simp

/-- `triEigenvector T j` is an exact eigenvector of upper-triangular `T` with eigenvalue `T j j`,
provided `T r r ≠ T j j` for all `r < j`. -/
theorem triEigenvector_mulVec {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (j : Fin n) (hdist : ∀ r : Fin n, r < j → T r r ≠ T j j) :
    T *ᵥ triEigenvector T j = T j j • triEigenvector T j := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hbelow : ∀ s : Fin n, s < r → T r s = 0 := fun s hs => hT hs
  by_cases hgt : j < r
  · rw [triEigenvector_eq_zero_of_gt T j r hgt, mul_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hsr : s < r
    · rw [hbelow s hsr, zero_mul]
    · have hrs : r ≤ s := not_lt.1 hsr
      rw [triEigenvector_eq_zero_of_gt T j s (lt_of_lt_of_le hgt hrs), mul_zero]
  · by_cases heq : r = j
    · subst heq
      rw [triEigenvector_self, mul_one]
      rw [Finset.sum_eq_single r]
      · rw [triEigenvector_self, mul_one]
      · intro s _ hsr
        rcases lt_or_gt_of_ne hsr with hlt | hgt'
        · rw [hbelow s hlt, zero_mul]
        · rw [triEigenvector_eq_zero_of_gt T r s hgt', mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    · have hrj : r < j := lt_of_le_of_ne (not_lt.1 hgt) heq
      have hne : T r r - T j j ≠ 0 := sub_ne_zero.2 (hdist r hrj)
      have hrec : triEigenvector T j r =
          -(∑ s : Fin n, if r < s then T r s * triEigenvector T j s else 0) /
            (T r r - T j j) := by
        unfold triEigenvector
        rw [triEigenvectorEntry]
        simp only [hgt, heq, ↓reduceDIte, dite_eq_ite]
      have hsplit : ∑ s : Fin n, T r s * triEigenvector T j s =
          T r r * triEigenvector T j r +
            ∑ s : Fin n, if r < s then T r s * triEigenvector T j s else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        congr 1
        rw [← Finset.sum_erase_add _ (fun s => if r < s then T r s * triEigenvector T j s else 0)
          (Finset.mem_univ r)]
        simp only [lt_irrefl, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsr : s ≠ r := (Finset.mem_erase.1 hs).1
        rcases lt_or_gt_of_ne hsr with hlt | hgt'
        · simp only [not_lt.2 hlt.le, ↓reduceIte, hbelow s hlt, zero_mul]
        · simp only [hgt', ↓reduceIte]
      rw [hsplit, hrec]
      field_simp [hne]
      ring

/-- Any vector in `maxGenEigenspace T (T j j)` is a scalar multiple of `triEigenvector T j` when
`T r r ≠ T j j` for all `r ≠ j`. -/
theorem tri_mem_maxGenEigenspace_eq_smul {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.IsUpperTriangular) (j : Fin n) (hdist : ∀ r : Fin n, r ≠ j → T r r ≠ T j j)
    {v : Fin n → ℂ} (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' T) (T j j)) :
    v = v j • triEigenvector T j := by
  have hTriPow : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ), M.IsUpperTriangular →
      (M ^ k).IsUpperTriangular ∧ ∀ r : Fin n, (M ^ k) r r = (M r r) ^ k := by
    intro M k hM
    induction k with
    | zero =>
      refine ⟨fun r s hrs => Matrix.one_apply_ne hrs.ne', fun r => by simp⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ]
        exact ih.1.mul hM
      · intro r
        rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.sum_eq_single r]
        · rw [ih.2 r]
        · intro s _ hsr
          rcases lt_or_gt_of_ne hsr with hlt | hgt
          · rw [ih.1 hlt, zero_mul]
          · rw [hM hgt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
  have hMtri : (T - T j j • (1 : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular := by
    intro r s hrs
    have hne : r ≠ s := (show s < r from hrs).ne'
    simp [hT hrs, Matrix.one_apply_ne hne]
  have hveig : triEigenvector T j ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' T) (T j j) := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [toLinAlgEquiv'_sub_smul_pow, pow_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, triEigenvector_mulVec T hT j (fun r hr => hdist r hr.ne), sub_self]
  let w := v - v j • triEigenvector T j
  have hw_mem : w ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' T) (T j j) :=
    Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hveig)
  have hwj : w j = 0 := by simp [w, triEigenvector_self]
  rw [Module.End.mem_maxGenEigenspace] at hw_mem
  obtain ⟨k, hk⟩ := hw_mem
  have hpow_w : ((T - T j j • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) *ᵥ w = 0 := by
    rwa [toLinAlgEquiv'_sub_smul_pow] at hk
  obtain ⟨hPtri, hPdiag⟩ := hTriPow (T - T j j • (1 : Matrix (Fin n) (Fin n) ℂ)) k hMtri
  have hw_zero : ∀ r : Fin n, w r = 0 := by
    intro r
    induction hr : n - 1 - r.val using Nat.strong_induction_on generalizing r with
    | h d ih =>
      by_cases hrj : r = j
      · exact hrj ▸ hwj
      · have hrow := congrFun hpow_w r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        have hdiag_ne : ((T - T j j • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) r r ≠ 0 := by
          rw [hPdiag r]
          have hsub_ne : (T - T j j • (1 : Matrix (Fin n) (Fin n) ℂ)) r r ≠ 0 := by
            simpa using sub_ne_zero.2 (hdist r hrj)
          exact pow_ne_zero k hsub_ne
        have hsum_single : ∑ s : Fin n,
            ((T - T j j • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) r s * w s =
            ((T - T j j • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) r r * w r := by
          refine Finset.sum_eq_single r ?_ (fun h => absurd (Finset.mem_univ r) h)
          intro s _ hsr
          rcases lt_or_gt_of_ne hsr with hlt | hgt
          · rw [hPtri hlt, zero_mul]
          · have hws : w s = 0 := ih (n - 1 - s.val) (by omega) s rfl
            rw [hws, mul_zero]
        rw [hsum_single] at hrow
        exact (mul_eq_zero.1 hrow).resolve_left hdiag_ne
  exact sub_eq_zero.1 (funext hw_zero)

/-- For upper-triangular `T`, any eigenvalue `lam` (i.e. `maxGenEigenspace T lam ≠ ⊥`) is a diagonal
entry of `T`. -/
theorem tri_exists_diag_eq_of_mem_maxGenEigenspace {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.IsUpperTriangular) {lam : ℂ} {v : Fin n → ℂ} (hv0 : v ≠ 0)
    (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' T) lam) :
    ∃ r : Fin n, T r r = lam := by
  by_contra hnone
  push Not at hnone
  have hTriPow : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ), M.IsUpperTriangular →
      (M ^ k).IsUpperTriangular ∧ ∀ r : Fin n, (M ^ k) r r = (M r r) ^ k := by
    intro M k hM
    induction k with
    | zero => exact ⟨fun r s hrs => Matrix.one_apply_ne hrs.ne', fun r => by simp⟩
    | succ k ih =>
      refine ⟨by rw [pow_succ]; exact ih.1.mul hM, fun r => ?_⟩
      rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [ih.2 r]
      · intro s _ hsr
        rcases lt_or_gt_of_ne hsr with hlt | hgt
        · rw [ih.1 hlt, zero_mul]
        · rw [hM hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
  have hMtri : (T - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular := by
    intro r s hrs
    have hne : r ≠ s := (show s < r from hrs).ne'
    simp [hT hrs, Matrix.one_apply_ne hne]
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨k, hk⟩ := hv
  have hpow_v : ((T - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) *ᵥ v = 0 := by
    rwa [toLinAlgEquiv'_sub_smul_pow] at hk
  obtain ⟨hPtri, hPdiag⟩ := hTriPow (T - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) k hMtri
  have hv_zero : ∀ r : Fin n, v r = 0 := by
    intro r
    induction hr : n - 1 - r.val using Nat.strong_induction_on generalizing r with
    | h d ih =>
      have hrow := congrFun hpow_v r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      have hdiag_ne : ((T - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) r r ≠ 0 := by
        rw [hPdiag r]
        exact pow_ne_zero k (by simpa using sub_ne_zero.2 (hnone r))
      have hsum_single : ∑ s : Fin n,
          ((T - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) r s * v s =
          ((T - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) r r * v r := by
        refine Finset.sum_eq_single r ?_ (fun h => absurd (Finset.mem_univ r) h)
        intro s _ hsr
        rcases lt_or_gt_of_ne hsr with hlt | hgt
        · rw [hPtri hlt, zero_mul]
        · rw [ih (n - 1 - s.val) (by omega) s rfl, mul_zero]
      rw [hsum_single] at hrow
      exact (mul_eq_zero.1 hrow).resolve_left hdiag_ne
  exact hv0 (funext hv_zero)

/-- Binomial-expansion decay on a generalized eigenspace: if `v ∈ maxGenEigenspace A lam` and
`‖lam‖ < ‖ρ‖`, then `(ρ ^ k)⁻¹ • toLp 2 (A ^ k *ᵥ v) → 0` as `k → ∞` (handling arbitrary Jordan
blocks via `tendsto_pow_const_mul_const_pow_of_lt_one`). -/
theorem genEigenspace_pow_div_tendsto_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {lam ρ : ℂ} (hρ : ‖lam‖ < ‖ρ‖) {v : Fin n → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A) lam) :
    Tendsto (fun k : ℕ => (ρ ^ k)⁻¹ • WithLp.toLp 2 (A ^ k *ᵥ v)) atTop (nhds 0) := by
  have hρ_pos : 0 < ‖ρ‖ := lt_of_le_of_lt (norm_nonneg lam) hρ
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨d, hd⟩ := hv
  let N : Matrix (Fin n) (Fin n) ℂ := A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hNd : (N ^ d) *ᵥ v = 0 := by
    rwa [toLinAlgEquiv'_sub_smul_pow] at hd
  have hNge : ∀ r : ℕ, d ≤ r → (N ^ r) *ᵥ v = 0 := by
    intro r hr
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm, pow_add, ← Matrix.mulVec_mulVec, hNd, Matrix.mulVec_zero]
  have hAeq : A = N + lam • (1 : Matrix (Fin n) (Fin n) ℂ) := by simp [N]
  have hcomm : Commute N (lam • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    simp [Commute, SemiconjBy]
  have hpow_expand : ∀ k : ℕ, d ≤ k →
      (ρ ^ k)⁻¹ • WithLp.toLp 2 (A ^ k *ᵥ v) =
        ∑ r ∈ Finset.range d,
          (((Nat.choose k r : ℂ) * lam ^ (k - r) * (ρ ^ k)⁻¹) •
            WithLp.toLp 2 ((N ^ r) *ᵥ v)) := by
    intro k hk
    rw [hAeq, hcomm.add_pow]
    have hsum : (∑ r ∈ Finset.range (k + 1),
        N ^ r * (lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (k - r) *
          (Nat.choose k r : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v =
        ∑ r ∈ Finset.range d,
          ((Nat.choose k r : ℂ) * lam ^ (k - r)) • ((N ^ r) *ᵥ v) := by
      rw [Matrix.sum_mulVec]
      have hsub : Finset.range d ⊆ Finset.range (k + 1) :=
        Finset.range_mono (Nat.le_succ_of_le hk)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one, ← nsmul_eq_mul',
          ← Nat.cast_smul_eq_nsmul ℂ, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul]
      · intro r _ hnot
        have hdr : d ≤ r := not_lt.1 (by simpa [Finset.mem_range] using hnot)
        rw [smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one, ← nsmul_eq_mul',
          ← Nat.cast_smul_eq_nsmul ℂ, Matrix.smul_mulVec, Matrix.smul_mulVec, hNge r hdr, smul_zero,
          smul_zero]
    rw [hsum]
    ext i
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hterm : ∀ r : ℕ,
      Tendsto (fun k : ℕ => ((Nat.choose k r : ℂ) * lam ^ (k - r) * (ρ ^ k)⁻¹) •
        WithLp.toLp 2 ((N ^ r) *ᵥ v)) atTop (nhds 0) := by
    intro r
    have hscalar : Tendsto (fun k : ℕ => (Nat.choose k r : ℂ) * lam ^ (k - r) * (ρ ^ k)⁻¹)
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      by_cases hlam0 : lam = 0
      · subst hlam0
        refine tendsto_atTop_of_eventually_const (i₀ := r + 1) fun k hk => ?_
        have hksub : k - r ≠ 0 := by omega
        simp [zero_pow hksub]
      · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.2 hlam0
        have hratio_lt : ‖lam‖ / ‖ρ‖ < 1 := (div_lt_one hρ_pos).2 hρ
        have hbase : Tendsto (fun k : ℕ => (k : ℝ) ^ r * (‖lam‖ / ‖ρ‖) ^ k) atTop (nhds 0) :=
          tendsto_pow_const_mul_const_pow_of_lt_one r (div_nonneg hlam_pos.le hρ_pos.le) hratio_lt
        have hscaled : Tendsto (fun k : ℕ => ‖lam‖⁻¹ ^ r * ((k : ℝ) ^ r * (‖lam‖ / ‖ρ‖) ^ k))
            atTop (nhds 0) := by
          simpa using hbase.const_mul (‖lam‖⁻¹ ^ r)
        refine squeeze_zero_norm' ?_ hscaled
        filter_upwards [Filter.eventually_ge_atTop r] with k hk
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        simp only [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
        have hchoose : (Nat.choose k r : ℝ) ≤ (k : ℝ) ^ r := by
          have h1 : (Nat.choose k r : ℝ) ≤ (k : ℝ) ^ r / (r.factorial : ℝ) :=
            Nat.choose_le_pow_div r k
          exact h1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
        have hpow_eq : ‖lam‖ ^ (k - r) * (‖ρ‖ ^ k)⁻¹ = ‖lam‖⁻¹ ^ r * (‖lam‖ / ‖ρ‖) ^ k := by
          rw [div_pow, inv_pow]
          have hkr : ‖lam‖ ^ k = ‖lam‖ ^ (k - r) * ‖lam‖ ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hk]
          field_simp [hlam_pos.ne', hρ_pos.ne']
          linarith
        rw [mul_assoc, hpow_eq]
        have hnonneg : 0 ≤ ‖lam‖⁻¹ ^ r * (‖lam‖ / ‖ρ‖) ^ k :=
          mul_nonneg (pow_nonneg (inv_nonneg.2 hlam_pos.le) r)
            (pow_nonneg (div_nonneg hlam_pos.le hρ_pos.le) k)
        calc
          (Nat.choose k r : ℝ) * (‖lam‖⁻¹ ^ r * (‖lam‖ / ‖ρ‖) ^ k)
              ≤ (k : ℝ) ^ r * (‖lam‖⁻¹ ^ r * (‖lam‖ / ‖ρ‖) ^ k) :=
            mul_le_mul_of_nonneg_right hchoose hnonneg
          _ = ‖lam‖⁻¹ ^ r * ((k : ℝ) ^ r * (‖lam‖ / ‖ρ‖) ^ k) := by ring
    simpa using hscalar.smul_const (WithLp.toLp 2 ((N ^ r) *ᵥ v))
  have hsum_tendsto : Tendsto (fun k : ℕ => ∑ r ∈ Finset.range d,
      ((Nat.choose k r : ℂ) * lam ^ (k - r) * (ρ ^ k)⁻¹) • WithLp.toLp 2 ((N ^ r) *ᵥ v))
      atTop (nhds 0) := by
    simpa [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range d) (fun r _ => hterm r)
  refine hsum_tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop d] with k hk
  exact (hpow_expand k hk).symm

/-- Trailing spectral diagonal entries of `T`: if `T` is upper triangular with `(List.ofFn μ) =
T.charpoly.roots`, `μ` ordered by decreasing modulus with strict gaps through `m`, and `T j j = μ j`
for `j < m`, then every `T r r` for `m ≤ r` satisfies `‖T r r‖ ≤ ‖μ m‖`. -/
theorem tri_trailing_diag_norm_le {n m : ℕ} (hm : m < n)
    (T : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (h_spectrum : (List.ofFn μ : Multiset ℂ) = T.charpoly.roots)
    (h_order : Antitone (fun j => ‖μ j‖))
    (h_triangular : T.IsUpperTriangular)
    (h_diagonal : ∀ j : Fin m,
      T (Fin.castLE hm.le j) (Fin.castLE hm.le j) = μ (Fin.castLE hm.le j))
    (r : Fin n) (hr : m ≤ r.val) :
    ‖T r r‖ ≤ ‖μ ⟨m, hm⟩‖ := by
  have hchar : T.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (T i i)) :=
    Matrix.charpoly_of_isUpperTriangular T h_triangular
  have hroots : T.charpoly.roots = Finset.univ.val.map (fun i : Fin n => T i i) := by
    have hms : T.charpoly =
        ((Finset.univ.val.map (fun i : Fin n => T i i)).map
          (fun a : ℂ => Polynomial.X - Polynomial.C a)).prod := by
      rw [hchar, Multiset.map_map]; rfl
    rw [hms, Polynomial.roots_multiset_prod_X_sub_C]
  have hμ_ms : (List.ofFn μ : Multiset ℂ) = Finset.univ.val.map μ := by
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    congr 1
  have heq_ms : Finset.univ.val.map (fun i : Fin n => T i i) = Finset.univ.val.map μ := by
    rw [← hroots, ← h_spectrum, hμ_ms]
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < m)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ¬ i.val < m)
  have huniv : Finset.univ = S₁ ∪ S₂ := (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.2 (fun _ _ h1 h2 => h2 h1)
  have hval_eq : (Finset.univ : Finset (Fin n)).val = S₁.val + S₂.val := by
    rw [← Finset.disjUnion_eq_union S₁ S₂ hdisj] at huniv
    rw [huniv]
    rfl
  have hS1_eq : S₁.val.map (fun i : Fin n => T i i) = S₁.val.map μ := by
    refine Multiset.map_congr rfl fun i hi => ?_
    have him : i.val < m := (Finset.mem_filter.1 (show i ∈ S₁ from hi)).2
    simpa [Fin.castLE] using h_diagonal ⟨i.val, him⟩
  have hS2_eq : S₂.val.map (fun i : Fin n => T i i) = S₂.val.map μ := by
    rw [hval_eq, Multiset.map_add, Multiset.map_add, hS1_eq] at heq_ms
    exact add_left_cancel heq_ms
  have hrS2 : r ∈ S₂ := Finset.mem_filter.2 ⟨Finset.mem_univ r, not_lt.2 hr⟩
  have hmem : T r r ∈ S₂.val.map μ := by
    rw [← hS2_eq]
    exact Multiset.mem_map.2 ⟨r, hrS2, rfl⟩
  obtain ⟨s, hsS2, hsEq⟩ := Multiset.mem_map.1 hmem
  have hsm : (⟨m, hm⟩ : Fin n) ≤ s := by
    change m ≤ s.val
    exact not_lt.1 (Finset.mem_filter.1 (show s ∈ S₂ from hsS2)).2
  rw [← hsEq]
  exact h_order hsm

/-- Trailing spectral subspace decay: if `P_T m *ᵥ w = 0` where `P_T m` sums the spectral
projectors onto `μ 0, ..., μ (m - 1)`, then `(μ j ^ k)⁻¹ • toLp 2 (T ^ k *ᵥ w) → 0` for every
`j < m`. -/
theorem tri_trailing_pow_div_tendsto_zero {n m : ℕ} (hm : m < n)
    (T : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (h_spectrum : (List.ofFn μ : Multiset ℂ) = T.charpoly.roots)
    (h_order : Antitone (fun j => ‖μ j‖))
    (h_gap : ∀ (j : Fin n) (hj : j.val < m),
      ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hm⟩‖ < ‖μ j‖)
    (h_triangular : T.IsUpperTriangular)
    (h_diagonal : ∀ j : Fin m,
      T (Fin.castLE hm.le j) (Fin.castLE hm.le j) = μ (Fin.castLE hm.le j))
    (w : Fin n → ℂ)
    (hw : ∀ p : Fin m, spectralProjector T (μ (Fin.castLE hm.le p)) *ᵥ w = 0)
    (j : Fin m) :
    Tendsto (fun k : ℕ => ((μ (Fin.castLE hm.le j)) ^ k)⁻¹ • WithLp.toLp 2 (T ^ k *ᵥ w))
      atTop (nhds 0) := by
  obtain ⟨S, hSw⟩ := eq_sum_spectralProjectorLin (Matrix.toLinAlgEquiv' T) w
  have hlt_j : ∀ p : Fin n, j.val < p.val → ‖μ p‖ < ‖μ (Fin.castLE hm.le j)‖ := by
    intro p hp
    have hstep : ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt j.2) hm⟩‖ <
        ‖μ (Fin.castLE hm.le j)‖ := h_gap (Fin.castLE hm.le j) j.2
    have hle : ‖μ p‖ ≤ ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt j.2) hm⟩‖ :=
      h_order (show (⟨j.val + 1, _⟩ : Fin n) ≤ p from hp)
    exact lt_of_le_of_lt hle hstep
  have hterm : ∀ lam ∈ S,
      Tendsto (fun k : ℕ => ((μ (Fin.castLE hm.le j)) ^ k)⁻¹ •
        WithLp.toLp 2 (T ^ k *ᵥ spectralProjectorLin (Matrix.toLinAlgEquiv' T) lam w))
        atTop (nhds 0) := by
    intro lam _
    let u := spectralProjectorLin (Matrix.toLinAlgEquiv' T) lam w
    by_cases hu0 : u = 0
    · simp only [u] at hu0
      simp only [hu0, Matrix.mulVec_zero]
      have hzero : ∀ k : ℕ, ((μ (Fin.castLE hm.le j)) ^ k)⁻¹ •
          (WithLp.toLp 2 (0 : Fin n → ℂ)) = (0 : EuclideanSpace ℂ (Fin n)) := fun k => by
        ext r; simp
      simp only [hzero]
      exact tendsto_const_nhds
    · have humem : u ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' T) lam :=
        spectralProjectorLin_apply_mem _ lam w
      obtain ⟨r, hrEq⟩ := tri_exists_diag_eq_of_mem_maxGenEigenspace T h_triangular hu0 humem
      have hrm : m ≤ r.val := by
        by_contra hlt
        push Not at hlt
        let p : Fin m := ⟨r.val, hlt⟩
        have hlamp : lam = μ (Fin.castLE hm.le p) := by
          rw [← hrEq]
          exact h_diagonal p
        have hzero : u = 0 := by
          change spectralProjectorLin (Matrix.toLinAlgEquiv' T) lam w = 0
          rw [hlamp, ← spectralProjector_mulVec]
          exact hw p
        exact hu0 hzero
      have hnorm_le : ‖lam‖ ≤ ‖μ ⟨m, hm⟩‖ := by
        rw [← hrEq]
        exact tri_trailing_diag_norm_le hm T μ h_spectrum h_order h_triangular h_diagonal r hrm
      have hnorm_lt : ‖lam‖ < ‖μ (Fin.castLE hm.le j)‖ :=
        lt_of_le_of_lt hnorm_le (hlt_j ⟨m, hm⟩ j.2)
      exact genEigenspace_pow_div_tendsto_zero T hnorm_lt humem
  have hsum_eq : ∀ k : ℕ,
      ((μ (Fin.castLE hm.le j)) ^ k)⁻¹ • WithLp.toLp 2 (T ^ k *ᵥ w) =
        ∑ lam ∈ S, ((μ (Fin.castLE hm.le j)) ^ k)⁻¹ •
          WithLp.toLp 2 (T ^ k *ᵥ spectralProjectorLin (Matrix.toLinAlgEquiv' T) lam w) := by
    intro k
    conv_lhs => rw [hSw, Matrix.mulVec_sum]
    ext r
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum]
  simp_rw [hsum_eq]
  simpa [Finset.sum_const_zero] using tendsto_finsetSum S hterm

end TriangularSpectral

/-! ## Section 4: Essential Schur-Vector Convergence & Non-Normal Transients -/

section SubspaceIterationConvergence

/-- Strict modulus separation among the first `m` eigenvalues and between them and the tail. -/
private theorem strict_modulus_gap_of_lt {n m : ℕ} (hm : m < n) (μ : Fin n → ℂ)
    (h_order : Antitone (fun j => ‖μ j‖))
    (h_gap : ∀ (j : Fin n) (hj : j.val < m),
      ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hm⟩‖ < ‖μ j‖)
    {a b : Fin n} (ha : a.val < m) (hab : a < b) :
    ‖μ b‖ < ‖μ a‖ := by
  have hle : (⟨a.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ha) hm⟩ : Fin n) ≤ b := hab
  exact lt_of_le_of_lt (h_order hle) (h_gap a ha)

/-- Each dominant eigenvalue `μ j` (`j < m`) is nonzero. -/
private theorem dominant_eigenvalue_ne_zero {n m : ℕ} (hm : m < n) (μ : Fin n → ℂ)
    (h_gap : ∀ (j : Fin n) (hj : j.val < m),
      ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hm⟩‖ < ‖μ j‖)
    (j : Fin m) :
    μ (Fin.castLE hm.le j) ≠ 0 := by
  have hpos : 0 < ‖μ (Fin.castLE hm.le j)‖ :=
    lt_of_le_of_lt (norm_nonneg _) (h_gap (Fin.castLE hm.le j) j.2)
  exact norm_ne_zero_iff.1 hpos.ne'

/-- **Upper-Triangular Subspace Iteration Convergence (`Stewart '76`, `Saad '11` Thm. 5.1):**
Specializes `subspace_iteration_convergence` to an upper-triangular Schur factor `T`, proving
columnwise phase-adjusted Gram–Schmidt convergence `c k • X_T k j → e_j`. -/
theorem upperTriangular_subspace_iteration_convergence
    {n m : ℕ} (hm : m < n) (T : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (h_spectrum : (List.ofFn μ : Multiset ℂ) = T.charpoly.roots)
    (h_order : Antitone (fun j => ‖μ j‖))
    (h_gap : ∀ (j : Fin n) (hj : j.val < m),
      ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hm⟩‖ < ‖μ j‖)
    (h_triangular : T.IsUpperTriangular)
    (h_diagonal : ∀ j : Fin m,
      T (Fin.castLE hm.le j) (Fin.castLE hm.le j) = μ (Fin.castLE hm.le j))
    (Y₀ : Matrix (Fin n) (Fin m) ℂ)
    (h_rank : ∀ (i : ℕ) (hi : i ≤ m),
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), spectralProjector T (μ j)) *
        Y₀.submatrix id (Fin.castLE hi)).rank = i) :
    let X : ℕ → Fin m → EuclideanSpace ℂ (Fin n) := fun k =>
      InnerProductSpace.gramSchmidtNormed ℂ
        (fun j => WithLp.toLp 2 (fun r => (T ^ k * Y₀) r j))
    ∀ j : Fin m, ∃ c : ℕ → ℂ,
      (∀ k, ‖c k‖ = 1) ∧
      Tendsto (fun k => c k • X k j) atTop
        (nhds (EuclideanSpace.single (Fin.castLE hm.le j) (1 : ℂ))) := by
  intro X
  have hdiag_dist : ∀ (j : Fin m) (r : Fin n), r ≠ Fin.castLE hm.le j →
      T r r ≠ T (Fin.castLE hm.le j) (Fin.castLE hm.le j) := by
    intro j r hrne
    rw [h_diagonal j]
    by_cases hrm : r.val < m
    · rw [show T r r = μ r from by simpa [Fin.castLE] using h_diagonal ⟨r.val, hrm⟩]
      rcases lt_or_gt_of_ne hrne with hlt | hgt
      · exact fun heq => (strict_modulus_gap_of_lt hm μ h_order h_gap hrm hlt).ne (congrArg norm heq).symm
      · exact fun heq => (strict_modulus_gap_of_lt hm μ h_order h_gap j.2 hgt).ne (congrArg norm heq)
    · have hle : ‖T r r‖ ≤ ‖μ ⟨m, hm⟩‖ :=
        tri_trailing_diag_norm_le hm T μ h_spectrum h_order h_triangular h_diagonal r (not_lt.1 hrm)
      have hlt : ‖T r r‖ < ‖μ (Fin.castLE hm.le j)‖ :=
        lt_of_le_of_lt hle (strict_modulus_gap_of_lt hm μ h_order h_gap j.2 j.2)
      exact fun heq => hlt.ne (congrArg norm heq)
  let v : Fin m → (Fin n → ℂ) := fun j => triEigenvector T (Fin.castLE hm.le j)
  have hv_eig : ∀ j : Fin m, T *ᵥ v j = μ (Fin.castLE hm.le j) • v j := by
    intro j
    have h1 := triEigenvector_mulVec T h_triangular (Fin.castLE hm.le j)
      (fun r hr => hdiag_dist j r hr.ne)
    simpa [v, h_diagonal j] using h1
  have hv_pow : ∀ (k : ℕ) (j : Fin m), T ^ k *ᵥ v j = (μ (Fin.castLE hm.le j) ^ k) • v j := by
    intro k j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig j, smul_smul,
        pow_succ', mul_comm]
  let α : Matrix (Fin m) (Fin m) ℂ := fun p c =>
    (spectralProjector T (μ (Fin.castLE hm.le p)) *ᵥ (fun r => Y₀ r c)) (Fin.castLE hm.le p)
  have hproj_eq : ∀ (p c : Fin m),
      spectralProjector T (μ (Fin.castLE hm.le p)) *ᵥ (fun r => Y₀ r c) = α p c • v p := by
    intro p c
    have hmem : spectralProjector T (μ (Fin.castLE hm.le p)) *ᵥ (fun r => Y₀ r c) ∈
        Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' T) (T (Fin.castLE hm.le p) (Fin.castLE hm.le p)) := by
      rw [h_diagonal p, spectralProjector_mulVec]
      exact spectralProjectorLin_apply_mem _ _ _
    exact tri_mem_maxGenEigenspace_eq_smul T h_triangular (Fin.castLE hm.le p) (hdiag_dist p) hmem
  have hlead_inv : ∀ (i : ℕ) (hi : i ≤ m),
      let A_i : Matrix (Fin i) (Fin i) ℂ := fun p c => α (Fin.castLE hi p) (Fin.castLE hi c)
      Function.Bijective A_i.mulVecLin := by
    intro i hi A_i
    let P_i : Matrix (Fin n) (Fin n) ℂ :=
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), spectralProjector T (μ j)
    let V_i : (Fin i → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun y => ∑ p : Fin i, y p • v (Fin.castLE hi p)
        map_add' := fun y₁ y₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun s y => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hfactor : (P_i * Y₀.submatrix id (Fin.castLE hi)).mulVecLin =
        V_i.comp A_i.mulVecLin := by
      apply LinearMap.ext
      intro x
      simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, V_i, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hmul : (P_i * Y₀.submatrix id (Fin.castLE hi)) *ᵥ x =
          ∑ c : Fin i, x c • (P_i *ᵥ (fun r => Y₀ r (Fin.castLE hi c))) := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [hmul]
      have hPcol : ∀ c : Fin i,
          P_i *ᵥ (fun r => Y₀ r (Fin.castLE hi c)) =
            ∑ p : Fin i, A_i p c • v (Fin.castLE hi p) := by
        intro c
        simp only [P_i, Matrix.sum_mulVec]
        refine Finset.sum_bij (fun (p : Fin n) hp => (⟨p.val, (Finset.mem_filter.1 hp).2⟩ : Fin i))
          (fun _ _ => Finset.mem_univ _)
          (fun p₁ _ p₂ _ h => Fin.ext (by injection h))
          (fun p _ => ⟨Fin.castLE (hi.trans hm.le) p,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
          (fun p hp => ?_)
        have hpeq : p = Fin.castLE hm.le (Fin.castLE hi ⟨p.val, (Finset.mem_filter.1 hp).2⟩) := rfl
        conv_lhs => rw [hpeq]
        exact hproj_eq (Fin.castLE hi ⟨p.val, (Finset.mem_filter.1 hp).2⟩) (Fin.castLE hi c)
      simp_rw [hPcol, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    have hrank_le : i ≤ A_i.rank := calc
      i = (P_i * Y₀.submatrix id (Fin.castLE hi)).rank := (h_rank i hi).symm
      _ = Module.finrank ℂ (LinearMap.range (V_i.comp A_i.mulVecLin)) := by
        rw [Matrix.rank, hfactor]
      _ = Module.finrank ℂ (Submodule.map V_i (LinearMap.range A_i.mulVecLin)) := by
        rw [LinearMap.range_comp]
      _ ≤ Module.finrank ℂ (LinearMap.range A_i.mulVecLin) :=
        Submodule.finrank_map_le V_i _
      _ = A_i.rank := rfl
    have hrank_eq : A_i.rank = i := le_antisymm (Matrix.rank_le_width A_i) hrank_le
    have hsurj : Function.Surjective A_i.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      exact hrank_eq
    exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  -- Decompose each column `Y₀.col c` into its dominant part plus trailing part `w c`:
  let w : Fin m → (Fin n → ℂ) := fun c =>
    (fun r => Y₀ r c) - ∑ p : Fin m, α p c • v p
  have hw_proj : ∀ (c p : Fin m),
      spectralProjector T (μ (Fin.castLE hm.le p)) *ᵥ w c = 0 := by
    intro c p
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [hproj_eq p c]
    have hv_mem : ∀ q : Fin m,
        v q ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' T) (μ (Fin.castLE hm.le q)) := by
      intro q
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      rw [toLinAlgEquiv'_sub_smul_pow, pow_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hv_eig q, sub_self]
    have hsum_eq : ∑ q : Fin m,
        α q c • (spectralProjector T (μ (Fin.castLE hm.le p)) *ᵥ v q) = α p c • v p := by
      rw [Finset.sum_eq_single p]
      · rw [spectralProjector_mulVec, spectralProjectorLin_apply_of_mem _ (hv_mem p)]
      · intro q _ hqp
        have hμne : μ (Fin.castLE hm.le q) ≠ μ (Fin.castLE hm.le p) := by
          intro heq
          have hne : Fin.castLE hm.le q ≠ Fin.castLE hm.le p :=
            fun h => hqp (Fin.ext (by injection h))
          exact hdiag_dist p (Fin.castLE hm.le q) hne (by rw [h_diagonal q, h_diagonal p, heq])
        rw [spectralProjector_mulVec, spectralProjectorLin_apply_of_mem_ne _ hμne (hv_mem q),
          smul_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hsum_eq, sub_self]
  have hcol_decomp : ∀ (k : ℕ) (c : Fin m),
      (fun r => (T ^ k * Y₀) r c) =
        (∑ p : Fin m, (α p c * (μ (Fin.castLE hm.le p)) ^ k) • v p) + T ^ k *ᵥ w c := by
    intro k c
    have hcol : (fun r => (T ^ k * Y₀) r c) = T ^ k *ᵥ (fun r => Y₀ r c) := by
      ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hY : (fun r => Y₀ r c) = (∑ p : Fin m, α p c • v p) + w c := by simp [w]
    rw [hcol, hY, Matrix.mulVec_add, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_smul, hv_pow k p, smul_smul]
  -- Strong induction on column index `j : Fin m`:
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let i1 : ℕ := j.val + 1
    have hi1 : i1 ≤ m := j.2
    let A1 : Matrix (Fin i1) (Fin i1) ℂ := fun p c => α (Fin.castLE hi1 p) (Fin.castLE hi1 c)
    have hA1_bij := hlead_inv i1 hi1
    let lastIdx : Fin i1 := ⟨j.val, Nat.lt_succ_self j.val⟩
    obtain ⟨β, hβ_raw⟩ := hA1_bij.2 (Pi.single lastIdx (1 : ℂ))
    have hβ : ∀ p : Fin i1, ∑ c : Fin i1, α (Fin.castLE hi1 p) (Fin.castLE hi1 c) * β c =
        if p = lastIdx then 1 else 0 := by
      intro p
      have hp := congrFun hβ_raw p
      change (∑ c : Fin i1, α (Fin.castLE hi1 p) (Fin.castLE hi1 c) * β c) =
        Pi.single (M := fun _ => ℂ) lastIdx (1 : ℂ) p at hp
      simpa only [Pi.single_apply] using hp
    have hβ_last_ne : β lastIdx ≠ 0 := by
      intro hzero
      let A0 : Matrix (Fin j.val) (Fin j.val) ℂ :=
        fun p c => α (Fin.castLE j.2.le p) (Fin.castLE j.2.le c)
      let β0 : Fin j.val → ℂ := fun c => β ⟨c.val, Nat.lt_succ_of_lt c.2⟩
      have hA0_zero : A0.mulVecLin β0 = 0 := by
        ext p
        have hp := hβ ⟨p.val, Nat.lt_succ_of_lt p.2⟩
        have hne : (⟨p.val, Nat.lt_succ_of_lt p.2⟩ : Fin i1) ≠ lastIdx := by
          intro h; exact p.2.ne (by injection h)
        simp only [hne, ↓reduceIte] at hp
        rw [Fin.sum_univ_castSucc] at hp
        have hcast : (Fin.last j.val : Fin i1) = lastIdx := rfl
        rw [hcast, hzero, mul_zero, add_zero] at hp
        change ∑ c : Fin j.val, A0 p c * β0 c = 0
        exact hp
      have hβ0_zero : β0 = 0 := (hlead_inv j.val j.2.le).1 (by rw [hA0_zero, map_zero])
      have hlast := hβ lastIdx
      simp only [↓reduceIte] at hlast
      rw [Fin.sum_univ_castSucc] at hlast
      have hcast : (Fin.last j.val : Fin i1) = lastIdx := rfl
      rw [hcast, hzero, mul_zero, add_zero] at hlast
      have hsum0 : ∑ c : Fin j.val,
          α (Fin.castLE hi1 lastIdx) (Fin.castLE hi1 c.castSucc) * β c.castSucc = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have hbc : β c.castSucc = 0 := congrFun hβ0_zero c
        rw [hbc, mul_zero]
      rw [hsum0] at hlast
      exact zero_ne_one hlast
    -- Build the shift `γ : Fin m → ℂ` and normalized vector `s k • z k → v j`:
    let γ : Fin m → ℂ := fun c =>
      if hc : c.val < j.val then β ⟨c.val, Nat.lt_succ_of_lt hc⟩ / β lastIdx else 0
    let u : ℕ → Fin m → EuclideanSpace ℂ (Fin n) := fun k c =>
      WithLp.toLp 2 (fun r => (T ^ k * Y₀) r c)
    let z : ℕ → EuclideanSpace ℂ (Fin n) := fun k =>
      u k j + ∑ c ∈ Finset.Iio j, γ c • u k c
    let s : ℕ → ℂ := fun k => (β lastIdx)⁻¹ * (μ (Fin.castLE hm.le j)) ^ k
    have hs_ne : ∀ k : ℕ, s k ≠ 0 := fun k =>
      mul_ne_zero (inv_ne_zero hβ_last_ne) (pow_ne_zero k (dominant_eigenvalue_ne_zero hm μ h_gap j))
    have hz_eq_comb : ∀ k : ℕ,
        z k = (β lastIdx)⁻¹ • ∑ c : Fin i1, β c • u k (Fin.castLE hi1 c) := by
      intro k
      dsimp only [z]
      have hcast : (Fin.last j.val : Fin i1) = lastIdx := rfl
      have hcastm : Fin.castLE hi1 lastIdx = j := Fin.ext rfl
      rw [Fin.sum_univ_castSucc, hcast, hcastm, smul_add, smul_smul,
        inv_mul_cancel₀ hβ_last_ne, one_smul, add_comm]
      congr 1
      rw [Finset.smul_sum]
      refine (Finset.sum_bij (fun (c : Fin j.val) _ => (⟨c.val, c.2.trans j.2⟩ : Fin m))
        (fun c _ => Finset.mem_Iio.2 c.2)
        (fun c₁ _ c₂ _ h => Fin.ext (by injection h))
        (fun c hc => ⟨⟨c.val, (Finset.mem_Iio.1 hc : c < j)⟩, Finset.mem_univ _, rfl⟩)
        (fun c _ => ?_)).symm
      simp only [γ, c.2, ↓reduceDIte, smul_smul, div_eq_inv_mul]
      rfl
    have hz_tendsto : Tendsto (fun k : ℕ => (s k)⁻¹ • z k) atTop
        (nhds (WithLp.toLp 2 (v j))) := by
      have hexpand : ∀ k : ℕ, (s k)⁻¹ • z k =
          WithLp.toLp 2 (v j) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin m => j < p),
            ((∑ c : Fin i1, β c * α p (Fin.castLE hi1 c)) *
              (μ (Fin.castLE hm.le p) / μ (Fin.castLE hm.le j)) ^ k) •
              WithLp.toLp 2 (v p)) +
          ∑ c : Fin i1, β c •
            (((μ (Fin.castLE hm.le j)) ^ k)⁻¹ • WithLp.toLp 2 (T ^ k *ᵥ w (Fin.castLE hi1 c))) := by
        intro k
        have hμj_ne : (μ (Fin.castLE hm.le j)) ^ k ≠ 0 :=
          pow_ne_zero k (dominant_eigenvalue_ne_zero hm μ h_gap j)
        rw [hz_eq_comb k, smul_smul]
        have hcoeff : (s k)⁻¹ * (β lastIdx)⁻¹ = ((μ (Fin.castLE hm.le j)) ^ k)⁻¹ := by
          simp only [s, mul_inv, inv_inv]
          field_simp [hβ_last_ne, hμj_ne]
        rw [hcoeff]
        have hsum_u : ∑ c : Fin i1, β c • u k (Fin.castLE hi1 c) =
            (∑ p : Fin m, ((∑ c : Fin i1, β c * α p (Fin.castLE hi1 c)) *
              (μ (Fin.castLE hm.le p)) ^ k) • WithLp.toLp 2 (v p)) +
            ∑ c : Fin i1, β c • WithLp.toLp 2 (T ^ k *ᵥ w (Fin.castLE hi1 c)) := by
          have hstep : ∀ c : Fin i1, β c • u k (Fin.castLE hi1 c) =
              (∑ p : Fin m, (β c * α p (Fin.castLE hi1 c) * (μ (Fin.castLE hm.le p)) ^ k) •
                WithLp.toLp 2 (v p)) +
              β c • WithLp.toLp 2 (T ^ k *ᵥ w (Fin.castLE hi1 c)) := by
            intro c
            ext r
            have hc := congrFun (hcol_decomp k (Fin.castLE hi1 c)) r
            simp only [u, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sum, Pi.smul_apply,
              Pi.add_apply, Finset.sum_apply, smul_eq_mul] at hc ⊢
            rw [hc, mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p _ => by ring
          simp_rw [hstep, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_smul, Finset.sum_mul]
        rw [hsum_u, smul_add]
        have hmain : ((μ (Fin.castLE hm.le j)) ^ k)⁻¹ •
            (∑ p : Fin m, ((∑ c : Fin i1, β c * α p (Fin.castLE hi1 c)) *
              (μ (Fin.castLE hm.le p)) ^ k) • WithLp.toLp 2 (v p)) =
            WithLp.toLp 2 (v j) +
            ∑ p ∈ Finset.univ.filter (fun p : Fin m => j < p),
              ((∑ c : Fin i1, β c * α p (Fin.castLE hi1 c)) *
                (μ (Fin.castLE hm.le p) / μ (Fin.castLE hm.le j)) ^ k) •
                WithLp.toLp 2 (v p) := by
          rw [Finset.smul_sum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          congr 1
          · rw [smul_smul]
            have hcoef_j : ∑ c : Fin i1, β c * α j (Fin.castLE hi1 c) = 1 := by
              have hlast := hβ lastIdx
              simp only [↓reduceIte] at hlast
              rw [← hlast]
              exact Finset.sum_congr rfl fun c _ => mul_comm _ _
            rw [hcoef_j, one_mul, inv_mul_cancel₀ hμj_ne, one_smul]
          · have hsub_filt : Finset.univ.filter (fun p : Fin m => j < p) ⊆ Finset.univ.erase j := by
              intro p hp
              have hjp : j < p := (Finset.mem_filter.1 hp).2
              exact Finset.mem_erase.2 ⟨hjp.ne', Finset.mem_univ p⟩
            rw [← Finset.sum_subset hsub_filt]
            · refine Finset.sum_congr rfl fun p _ => ?_
              rw [smul_smul]
              congr 1
              rw [div_pow]
              ring
            · intro p hp hnot
              have hpj : p < j := lt_of_le_of_ne (not_lt.1 (by simpa [Finset.mem_filter] using hnot))
                (Finset.mem_erase.1 hp).1
              have hcoef_p : ∑ c : Fin i1, β c * α p (Fin.castLE hi1 c) = 0 := by
                have hp_eq := hβ ⟨p.val, Nat.lt_succ_of_lt hpj⟩
                have hne : (⟨p.val, Nat.lt_succ_of_lt hpj⟩ : Fin i1) ≠ lastIdx := by
                  intro h; exact hpj.ne (Fin.ext (by injection h))
                simp only [hne, ↓reduceIte] at hp_eq
                rw [← hp_eq]
                exact Finset.sum_congr rfl fun c _ => mul_comm _ _
              rw [hcoef_p, zero_mul, zero_smul, smul_zero]
        rw [hmain, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_comm]
      simp_rw [hexpand]
      have htail1 : Tendsto (fun k : ℕ =>
          ∑ p ∈ Finset.univ.filter (fun p : Fin m => j < p),
            ((∑ c : Fin i1, β c * α p (Fin.castLE hi1 c)) *
              (μ (Fin.castLE hm.le p) / μ (Fin.castLE hm.le j)) ^ k) •
              WithLp.toLp 2 (v p)) atTop (nhds 0) := by
        have h := tendsto_finsetSum (Finset.univ.filter (fun p : Fin m => j < p)) fun p hp => by
          have hjp : j < p := (Finset.mem_filter.1 hp).2
          have hratio : ‖μ (Fin.castLE hm.le p) / μ (Fin.castLE hm.le j)‖ < 1 := by
            rw [norm_div, div_lt_one (norm_pos_iff.2 (dominant_eigenvalue_ne_zero hm μ h_gap j))]
            exact strict_modulus_gap_of_lt hm μ h_order h_gap j.2 hjp
          have hpow0 : Tendsto (fun k : ℕ =>
              (μ (Fin.castLE hm.le p) / μ (Fin.castLE hm.le j)) ^ k) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_norm_lt_one hratio
          have hsc : Tendsto (fun k : ℕ =>
              (∑ c : Fin i1, β c * α p (Fin.castLE hi1 c)) *
                (μ (Fin.castLE hm.le p) / μ (Fin.castLE hm.le j)) ^ k) atTop (nhds 0) := by
            simpa using hpow0.const_mul (∑ c : Fin i1, β c * α p (Fin.castLE hi1 c))
          simpa using hsc.smul_const (WithLp.toLp 2 (v p))
        rw [Finset.sum_const_zero] at h
        exact h
      have htail2 : Tendsto (fun k : ℕ =>
          ∑ c : Fin i1, β c •
            (((μ (Fin.castLE hm.le j)) ^ k)⁻¹ • WithLp.toLp 2 (T ^ k *ᵥ w (Fin.castLE hi1 c))))
          atTop (nhds 0) := by
        have h := tendsto_finsetSum Finset.univ fun c _ => by
          have hw0 := tri_trailing_pow_div_tendsto_zero hm T μ h_spectrum h_order h_gap h_triangular
            h_diagonal (w (Fin.castLE hi1 c)) (hw_proj (Fin.castLE hi1 c)) j
          simpa using hw0.const_smul (β c)
        rw [Finset.sum_const_zero] at h
        exact h
      simpa using (tendsto_const_nhds.add htail1).add htail2
    -- Apply strong induction hypothesis to each predecessor `i < j`:
    have hprev : ∀ i : Fin m, i < j →
        ∃ c : ℕ → ℂ, (∀ k, ‖c k‖ = 1) ∧
          Tendsto (fun k => c k • X k i) atTop
            (nhds (EuclideanSpace.single (Fin.castLE hm.le i) (1 : ℂ))) := fun i hij => ih i hij
    choose c_prev hc_prev_norm hc_prev_lim using hprev
    -- Compute the limit of `(s k)⁻¹ • gramSchmidt ℂ (u k) j`:
    have hgs_lim : Tendsto (fun k : ℕ => (s k)⁻¹ • InnerProductSpace.gramSchmidt ℂ (u k) j) atTop
        (nhds (EuclideanSpace.single (Fin.castLE hm.le j) (1 : ℂ))) := by
      have hgs_eq : ∀ k : ℕ,
          (s k)⁻¹ • InnerProductSpace.gramSchmidt ℂ (u k) j =
            (s k)⁻¹ • z k - ∑ i ∈ Finset.Iio j,
              ⟪X k i, (s k)⁻¹ • z k⟫_ℂ • X k i := by
        intro k
        have hshift := gramSchmidt_eq_of_sub_mem_prev_span (u k) j (z k) γ rfl
        rw [hshift, smul_sub, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_right, smul_smul]
      have hproj_lim : ∀ i ∈ Finset.Iio j,
          Tendsto (fun k : ℕ => ⟪X k i, (s k)⁻¹ • z k⟫_ℂ • X k i) atTop
            (nhds (⟪EuclideanSpace.single (Fin.castLE hm.le i) (1 : ℂ),
                WithLp.toLp 2 (v j)⟫_ℂ •
              EuclideanSpace.single (Fin.castLE hm.le i) (1 : ℂ))) := by
        intro i hi
        have hij : i < j := Finset.mem_Iio.1 hi
        have hphase_cancel : ∀ k : ℕ,
            ⟪X k i, (s k)⁻¹ • z k⟫_ℂ • X k i =
              ⟪c_prev i hij k • X k i, (s k)⁻¹ • z k⟫_ℂ • (c_prev i hij k • X k i) := by
          intro k
          rw [inner_smul_left, smul_smul]
          have hunit : starRingEnd ℂ (c_prev i hij k) * c_prev i hij k = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_prev_norm i hij k]
            norm_num
          have hmul : starRingEnd ℂ (c_prev i hij k) * ⟪X k i, (s k)⁻¹ • z k⟫_ℂ *
              c_prev i hij k = ⟪X k i, (s k)⁻¹ • z k⟫_ℂ := by
            calc
              _ = (starRingEnd ℂ (c_prev i hij k) * c_prev i hij k) *
                    ⟪X k i, (s k)⁻¹ • z k⟫_ℂ := by ring
              _ = ⟪X k i, (s k)⁻¹ • z k⟫_ℂ := by rw [hunit, one_mul]
          rw [hmul]
        simp_rw [hphase_cancel]
        exact ((hc_prev_lim i hij).inner hz_tendsto).smul (hc_prev_lim i hij)
      have hsub_lim : Tendsto (fun k : ℕ => (s k)⁻¹ • InnerProductSpace.gramSchmidt ℂ (u k) j)
          atTop (nhds (WithLp.toLp 2 (v j) - ∑ i ∈ Finset.Iio j,
            ⟪EuclideanSpace.single (Fin.castLE hm.le i) (1 : ℂ), WithLp.toLp 2 (v j)⟫_ℂ •
              EuclideanSpace.single (Fin.castLE hm.le i) (1 : ℂ))) := by
        simp_rw [hgs_eq]
        exact hz_tendsto.sub (tendsto_finsetSum (Finset.Iio j) hproj_lim)
      have htarget_eq : WithLp.toLp 2 (v j) - ∑ i ∈ Finset.Iio j,
            ⟪EuclideanSpace.single (Fin.castLE hm.le i) (1 : ℂ), WithLp.toLp 2 (v j)⟫_ℂ •
              EuclideanSpace.single (Fin.castLE hm.le i) (1 : ℂ) =
          EuclideanSpace.single (Fin.castLE hm.le j) (1 : ℂ) := by
        ext r
        simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left,
          EuclideanSpace.single, PiLp.single_apply, map_one, one_mul]
        by_cases hrj : r.val < j.val
        · have hr_mem : (⟨r.val, hrj.trans j.2⟩ : Fin m) ∈ Finset.Iio j := Finset.mem_Iio.2 hrj
          rw [Finset.sum_eq_single (⟨r.val, hrj.trans j.2⟩ : Fin m)]
          · have hne : r ≠ Fin.castLE hm.le j := fun h => hrj.ne (congrArg Fin.val h)
            simp [hne]
          · intro i _ hine
            have hne : r ≠ Fin.castLE hm.le i :=
              fun h => hine (Fin.ext (show i.val = r.val from (congrArg Fin.val h).symm))
            simp [hne]
          · intro h; exact absurd hr_mem h
        · have hsum0 : ∑ i ∈ Finset.Iio j,
              v j (Fin.castLE hm.le i) * (if r = Fin.castLE hm.le i then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hij : i < j := Finset.mem_Iio.1 hi
            have hne : r ≠ Fin.castLE hm.le i := fun h => hrj (h ▸ hij)
            simp [hne]
          rw [hsum0, sub_zero]
          by_cases heq : r = Fin.castLE hm.le j
          · subst heq
            simpa [v] using triEigenvector_self T (Fin.castLE hm.le j)
          · have hgt : Fin.castLE hm.le j < r :=
              lt_of_le_of_ne (not_lt.1 hrj) (Ne.symm heq)
            simp only [heq, ↓reduceIte]
            exact triEigenvector_eq_zero_of_gt T (Fin.castLE hm.le j) r hgt
      rwa [htarget_eq] at hsub_lim
    -- Normalize with explicit unit-modulus phase `c k = (‖s k‖ : ℂ) / s k`:
    refine ⟨fun k => (‖s k‖ : ℂ) / s k, fun k => ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 (hs_ne k))]
    · have hnorm_lim : Tendsto (fun k : ℕ =>
          ((‖(s k)⁻¹ • InnerProductSpace.gramSchmidt ℂ (u k) j‖ : ℂ)⁻¹) •
            ((s k)⁻¹ • InnerProductSpace.gramSchmidt ℂ (u k) j)) atTop
          (nhds (EuclideanSpace.single (Fin.castLE hm.le j) (1 : ℂ))) := by
        have h1 : Tendsto (fun k : ℕ =>
            (‖(s k)⁻¹ • InnerProductSpace.gramSchmidt ℂ (u k) j‖ : ℂ)⁻¹) atTop (nhds (1 : ℂ)) := by
          have hn : Tendsto (fun k : ℕ =>
              (‖(s k)⁻¹ • InnerProductSpace.gramSchmidt ℂ (u k) j‖ : ℂ)) atTop
              (nhds ((‖EuclideanSpace.single (Fin.castLE hm.le j) (1 : ℂ)‖ : ℂ))) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp hgs_lim.norm
          have he : (‖EuclideanSpace.single (Fin.castLE hm.le j) (1 : ℂ)‖ : ℂ) = 1 := by
            simp [EuclideanSpace.single]
          rw [he] at hn
          simpa using hn.inv₀ one_ne_zero
        simpa using h1.smul hgs_lim
      refine hnorm_lim.congr fun k => ?_
      change ((‖(s k)⁻¹ • InnerProductSpace.gramSchmidt ℂ (u k) j‖ : ℂ)⁻¹) •
          ((s k)⁻¹ • InnerProductSpace.gramSchmidt ℂ (u k) j) =
        ((‖s k‖ : ℂ) / s k) • InnerProductSpace.gramSchmidtNormed ℂ (u k) j
      unfold InnerProductSpace.gramSchmidtNormed
      rw [norm_smul, norm_inv]
      push_cast
      rw [mul_inv, inv_inv, smul_smul, smul_smul]
      congr 1
      rw [div_eq_mul_inv]
      ac_rfl

/-- **Essential Convergence of Non-Hermitian Subspace Iteration (`Stewart '76`, `Saad '11` §5.1,
Theorem 5.1, eqs. (5.2)–(5.3)):**
Enumerate the eigenvalues of `A : Matrix (Fin n) (Fin n) ℂ` with algebraic multiplicity in
decreasing modulus, with strict modulus gaps through the first `m` eigenvalues and between the
`m`-th and the next. For any ordered Schur decomposition `A = Q * T * star Q` (`Q` unitary,
`T` upper triangular with `T j j = μ j` for `j < m`), if each prefix `i ≤ m` of `X₀` has full
rank `i` after spectral projection onto the first `i` dominant maximal generalized eigenspaces,
then `gramSchmidtNormed ℂ` applied to the columns of `A ^ k * X₀` converges columnwise to the
first `m` Schur vectors (columns of `Q`) after multiplication by column-dependent unit-modulus
phases.

Directly discharges `facebookresearch/atlas-lean` `WantedExt/Analysis/SubspaceIterationWanted.lean`. -/
theorem subspace_iteration_convergence
    {n m : ℕ} (hm : m < n) (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (h_spectrum : (List.ofFn μ : Multiset ℂ) = A.charpoly.roots)
    (h_order : Antitone (fun j => ‖μ j‖))
    (h_gap : ∀ (j : Fin n) (hj : j.val < m),
      ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hm⟩‖ < ‖μ j‖)
    (Q T : Matrix (Fin n) (Fin n) ℂ)
    (h_unitary : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h_triangular : T.IsUpperTriangular) (h_schur : A = Q * T * star Q)
    (h_diagonal : ∀ j : Fin m,
      T (Fin.castLE hm.le j) (Fin.castLE hm.le j) = μ (Fin.castLE hm.le j))
    (X₀ : Matrix (Fin n) (Fin m) ℂ) :
    let P : ℕ → Matrix (Fin n) (Fin n) ℂ := fun i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), spectralProjector A (μ j)
    (∀ (i : ℕ) (hi : i ≤ m), (P i * X₀.submatrix id (Fin.castLE hi)).rank = i) →
    let X : ℕ → Fin m → EuclideanSpace ℂ (Fin n) := fun k =>
      InnerProductSpace.gramSchmidtNormed ℂ
        (fun j => WithLp.toLp 2 (fun r => (A ^ k * X₀) r j))
    ∀ j : Fin m, ∃ c : ℕ → ℂ,
      (∀ k, ‖c k‖ = 1) ∧
      Tendsto (fun k => c k • X k j) atTop
        (nhds (WithLp.toLp 2 (fun r => Q r (Fin.castLE hm.le j)))) := by
  intro P h_rank X
  have hQ1 : Q * star Q = 1 := (Matrix.mem_unitaryGroup_iff).1 h_unitary
  have hQ2 : star Q * Q = 1 := (Matrix.mem_unitaryGroup_iff').1 h_unitary
  have hchar : T.charpoly = A.charpoly := by
    rw [h_schur, Matrix.charpoly_mul_comm (Q * T) (star Q), ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
  have h_spectrum_T : (List.ofFn μ : Multiset ℂ) = T.charpoly.roots := by
    rw [hchar]; exact h_spectrum
  let Y₀ : Matrix (Fin n) (Fin m) ℂ := star Q * X₀
  have h_rank_T : ∀ (i : ℕ) (hi : i ≤ m),
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), spectralProjector T (μ j)) *
        Y₀.submatrix id (Fin.castLE hi)).rank = i := by
    intro i hi
    let PT_i := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), spectralProjector T (μ j)
    have hPconj : P i = Q * PT_i * star Q := by
      simp only [P, PT_i, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_schur, spectralProjector_unitary_conj h_unitary]
    have hsub : Y₀.submatrix id (Fin.castLE hi) = star Q * X₀.submatrix id (Fin.castLE hi) := by
      ext r c; simp [Y₀, Matrix.mul_apply]
    have hmul_eq : P i * X₀.submatrix id (Fin.castLE hi) =
        Q * (PT_i * Y₀.submatrix id (Fin.castLE hi)) := by
      rw [hPconj, hsub]
      simp only [Matrix.mul_assoc]
    have hle1 : (P i * X₀.submatrix id (Fin.castLE hi)).rank ≤
        (PT_i * Y₀.submatrix id (Fin.castLE hi)).rank := by
      rw [hmul_eq]; exact Matrix.rank_mul_le_right Q _
    have hle2 : (PT_i * Y₀.submatrix id (Fin.castLE hi)).rank ≤
        (P i * X₀.submatrix id (Fin.castLE hi)).rank := by
      have hback : PT_i * Y₀.submatrix id (Fin.castLE hi) =
          star Q * (P i * X₀.submatrix id (Fin.castLE hi)) := by
        rw [hmul_eq, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
      rw [hback]; exact Matrix.rank_mul_le_right (star Q) _
    exact le_antisymm (hle2.trans (h_rank i hi).le) ((h_rank i hi).symm.le.trans hle1)
  have hconv_T := upperTriangular_subspace_iteration_convergence hm T μ h_spectrum_T h_order h_gap
    h_triangular h_diagonal Y₀ h_rank_T
  let U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    unitaryLinearIsometryEquiv h_unitary
  have hApow : ∀ k : ℕ, A ^ k = Q * T ^ k * star Q := by
    intro k
    induction k with
    | zero => simp [hQ1]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, h_schur]
      calc
        Q * T ^ k * star Q * (Q * T * star Q)
            = Q * T ^ k * (star Q * Q) * T * star Q := by simp only [Matrix.mul_assoc]
        _ = Q * (T ^ k * T) * star Q := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hcol_U : ∀ (k : ℕ) (j : Fin m),
      WithLp.toLp 2 (fun r => (A ^ k * X₀) r j) =
        U (WithLp.toLp 2 (fun r => (T ^ k * Y₀) r j)) := by
    intro k j
    ext r
    simp only [U, unitaryLinearIsometryEquiv_apply]
    have hmat : A ^ k * X₀ = Q * (T ^ k * Y₀) := by
      rw [hApow k]
      simp only [Y₀, Matrix.mul_assoc]
    rw [hmat]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hX_U : ∀ (k : ℕ) (j : Fin m),
      X k j = U (InnerProductSpace.gramSchmidtNormed ℂ
        (fun c => WithLp.toLp 2 (fun r => (T ^ k * Y₀) r c)) j) := by
    intro k j
    have hfun : (fun c => WithLp.toLp 2 (fun r => (A ^ k * X₀) r c)) =
        (fun c => U (WithLp.toLp 2 (fun r => (T ^ k * Y₀) r c))) :=
      funext (hcol_U k)
    change InnerProductSpace.gramSchmidtNormed ℂ
        (fun c => WithLp.toLp 2 (fun r => (A ^ k * X₀) r c)) j = _
    rw [hfun]
    exact gramSchmidtNormed_comp_linearIsometry U _ j
  have hUe : ∀ j : Fin m,
      U (EuclideanSpace.single (Fin.castLE hm.le j) (1 : ℂ)) =
        WithLp.toLp 2 (fun r => Q r (Fin.castLE hm.le j)) := by
    intro j
    ext r
    simp [U, unitaryLinearIsometryEquiv_apply, EuclideanSpace.single]
  intro j
  obtain ⟨c, hc_norm, hc_lim⟩ := hconv_T j
  refine ⟨c, hc_norm, ?_⟩
  have hmap := U.continuous.continuousAt.tendsto.comp hc_lim
  rw [hUe j] at hmap
  refine hmap.congr fun k => ?_
  simp only [Function.comp_apply, map_smul, hX_U k j]

/-- **Non-Normal Transient Growth Witness (`Stewart '76`):**
For the non-normal upper-triangular `2 × 2` matrix `T = !![1, 10; 0, 9/10]` with initial vector
`x₀ = ![1, 1]`, the dominant Schur subspace is `span {e₀}` and `T ^ k *ᵥ x₀` converges in direction
to `e₀` as `k → ∞` (since `(9/10) ^ k → 0`). Yet at step `k = 1`, the sine-squared residual against
`e₀` increases strictly over step `0` (`sin² θ₁` vs `sin² θ₀` for the backward-pointing initial
vector `x₀ = ![-9, 1]`), demonstrating why non-Hermitian subspace iteration fails Hermitian
monotone projection-gap decay (`TauCeti` `SubspaceIteration.lean`). -/
theorem stewart76_nonnormal_transient_growth_witness :
    let T : Matrix (Fin 2) (Fin 2) ℚ := !![1, 10; 0, 9 / 10]
    let x₀ : Fin 2 → ℚ := ![-9, 1]
    let x₁ : Fin 2 → ℚ := T *ᵥ x₀
    let sinSq (v : Fin 2 → ℚ) : ℚ := (v 1) ^ 2 / ((v 0) ^ 2 + (v 1) ^ 2)
    -- Step 0 residual `1/82` vs Step 1 transient blowup `81/181 > 1/82` (in fact `> 44/100`):
    sinSq x₀ = 1 / 82 ∧
    sinSq x₁ = 81 / 181 ∧
    sinSq x₀ < sinSq x₁ ∧
    (44 : ℚ) / 100 < sinSq x₁ ∧
    -- Meanwhile `T` is strictly non-normal (`T * Tᵀ ≠ Tᵀ * T`):
    T * Tᵀ ≠ Tᵀ * T := by
  intro T x₀ x₁ sinSq
  have h0 : sinSq x₀ = 1 / 82 := by
    norm_num [sinSq, x₀]
  have h1 : sinSq x₁ = 81 / 181 := by
    norm_num [sinSq, x₁, T, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨h0, h1, by rw [h0, h1]; norm_num, by rw [h1]; norm_num, ?_⟩
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  norm_num [T, Matrix.mul_apply, Fin.sum_univ_two] at h00

end SubspaceIterationConvergence

end PNP.NonHermitianSubspaceIterationCore

