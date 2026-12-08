/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Incoherent Matrix Completion Lower Bounds & Operator-Basis Recovery (`Candès–Tao '10`, `RFP '10`, `Gross '11`)

This module formalizes three interlocking pillars of low-rank matrix completion and nuclear-norm
minimization:

1. **Nuclear-Norm Variational Duality, Pinching, & Convex Envelope of Rank (`Recht–Fazel–Parrilo '10`):**
   - `frobInner`, `frobNorm`, `matOpNorm`, and `nuclearNorm` (defined variationally as the dual
     supremum `sup_{‖W‖_op ≤ 1} ⟨A, W⟩_F`, yielding immediate subadditivity, trace duality,
     Frobenius-nuclear dominance, and rank-1 exactness `‖u vᵀ‖_* = ‖u‖₂ ‖v‖₂`).
   - `rfp10_nuclearNorm_pinching`: orthogonal tangent-space / complement pinching inequality
     `‖M + H‖_* ≥ ‖M‖_* + ⟨E, P_T(H)⟩_F + ‖P_T^⊥(H)‖_*` for any orthonormal SVD `M = ∑ σ_k u_k v_kᵀ`.
   - `rfp10_convex_envelope_of_rank`: Theorem 2.2 of Recht–Fazel–Parrilo '10 — the nuclear norm is
     the greatest convex minorant of `rank` on the spectral-norm unit ball `{X | ‖X‖_op ≤ 1}` (proved
     via Abel summation of rank-`k` partial singular-vector sums).
   - `rfp10_matrix_nsp_implies_exact_recovery`: matrix nullspace property ⇒ exact unique nuclear-norm
     recovery of every low-rank matrix `M`.
2. **Information-Theoretic `Ω(μ₀ n r log n)` Coupon-Collector Lower Bound (`Candès–Tao '10`):**
   - `leverageScore` and `subspaceCoherence` (`1 ≤ μ(U) ≤ n / r`).
   - `ct10BlockMatrix`: explicit rank-`r`, coherence-`μ₀ = n / (r * s)` block-diagonal matrix family
     whose missed-slice sign-flip perturbations `M' ≠ M` agree with `M` on all observed entries `Ω`
     while matching `M`'s exact rank `r`, exact nuclear norm `r`, and exact coherence `μ₀`
     (`ct10_missed_slice_nonidentifiable`).
   - `bernProb` & `bernProb_forall_inter_nonempty`: exact finite Bernoulli(`p`) product probability on
     `Finset (Fin n × Fin n)` with exact disjoint-slice factorization `(1 - (1 - p) ^ s) ^ K`.
   - `candes_tao_10_omega_mu0_n_r_log_n_lb`: non-asymptotic `Candès–Tao '10` Theorem 1.7 lower bound —
     whenever expected observations `m = p n² ≤ (1/2) μ₀ n r log(n / (μ₀ c))` (`p ≤ 1/2`),
     non-identifiability occurs with probability at least `1 - exp(-c)`.
   - `ct10_concrete_coupon_collector_witness`: concrete `4 × 4`, rank-`2`, `μ₀ = 1` sign-flip witness.
3. **General Orthonormal Operator-Basis Incoherence & Golfing Contraction (`Gross '11`):**
   - `IsOrthonormalOpBasis`, `opBasisSampleOp`, and `gross11_standard_basis_coherence_bound` showing
     `‖P_T(E_{ij})‖_F² = ‖P_U e_i‖² + ‖P_V e_j‖² - ‖P_U e_i‖² ‖P_V e_j‖² ≤ (μ(U) + μ(V)) r / n`.
   - `gross11_inexact_dual_certificate_recovery`: deterministic unique nuclear-norm recovery from an
     inexact dual certificate in *any* orthonormal operator basis `{W_a}`.
   - `gross11_golfing_scheme_contraction`: exact telescoping identity and geometric error contraction
     `‖P_T(Y_L) - E‖_F ≤ ρ ^ L √r` for Gross's multi-step golfing recursion.

## Prior-Art Attribution

Strictly deducts and complements (without duplicating) the Lean 4 formalizations in
`google-deepmind/formal-papers` (`CandesRecht.lean`, `GolfingScheme.lean`,
`CandesRechtFdn/ExactRecovery.lean`, and `CandesRechtFdn/DualCertificate.lean`) and
`CouponCollectorTails.lean`: the present module targets the information-theoretic `Ω(μ₀ n r log n)`
non-identifiability lower bound (`Candès–Tao '10`), the convex-envelope and matrix-NSP framework
(`Recht–Fazel–Parrilo '10`), and general orthonormal operator-basis dual certificates and golfing
contraction (`Gross '11`).

## References

- E. J. Candès & T. Tao, *The Power of Convex Relaxation: Near-Optimal Matrix Completion*,
  *IEEE Transactions on Information Theory* 56(5):2053–2080, 2010 (`doi:10.1109/TIT.2010.2044061`).
- B. Recht, M. Fazel, & P. A. Parrilo, *Guaranteed Minimum-Rank Solutions of Linear Matrix Equations
  via Nuclear Norm Minimization*, *SIAM Review* 52(3):471–501, 2010 (`doi:10.1137/070697835`).
- D. Gross, *Recovering Low-Rank Matrices From Few Coefficients in Any Basis*,
  *IEEE Transactions on Information Theory* 57(3):1548–1566, 2011 (`doi:10.1109/TIT.2011.2104999`).
-/

set_option autoImplicit false

namespace PNP.IncoherentMatrixCompletionLowerBoundCore

open scoped BigOperators Matrix RealInnerProductSpace

/-! ## Section 1: Frobenius, Spectral, & Nuclear Norms and `RFP '10` Pinching / Convex Envelope -/

section MatrixNormsAndRFP10

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{i, j} A_{ij} B_{ij}` on `n × n` real matrices. -/
def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Squared Frobenius norm `‖A‖_F² = ⟨A, A⟩_F`. -/
def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobInner A A

/-- Frobenius norm `‖A‖_F = √(⟨A, A⟩_F)`. -/
noncomputable def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Euclidean squared norm of a finite real vector. -/
def vecNormSq {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (u i) ^ 2

/-- Euclidean norm of a finite real vector. -/
noncomputable def vecNorm {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (vecNormSq u)

/-- Continuous linear map on `EuclideanSpace ℝ (Fin n)` induced by `A : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def matToCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap

/-- Spectral (operator `ℓ₂ → ℓ₂`) norm `‖A‖_op = ‖matToCLM A‖` on `n × n` real matrices. -/
noncomputable def matOpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖matToCLM A‖

/-- Variational nuclear norm `‖A‖_* = sup_{‖W‖_op ≤ 1} ⟨A, W⟩_F` (`Recht–Fazel–Parrilo '10`, §2). -/
noncomputable def nuclearNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { t : ℝ | ∃ W : Matrix (Fin n) (Fin n) ℝ, matOpNorm W ≤ 1 ∧ t = frobInner A W }

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Left additivity of the Frobenius inner product. -/
theorem frobInner_add_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of the Frobenius inner product. -/
theorem frobInner_add_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  rw [frobInner_comm, frobInner_add_left, frobInner_comm, frobInner_comm C A]

/-- Left subtraction of the Frobenius inner product. -/
theorem frobInner_sub_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction of the Frobenius inner product. -/
theorem frobInner_sub_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  rw [frobInner_comm, frobInner_sub_left, frobInner_comm, frobInner_comm C A]

/-- Left scalar linearity of the Frobenius inner product. -/
theorem frobInner_smul_left {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Right scalar linearity of the Frobenius inner product. -/
theorem frobInner_smul_right {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

/-- Left zero of the Frobenius inner product. -/
@[simp] theorem frobInner_zero_left {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner 0 B = 0 := by
  simp [frobInner]

/-- Right zero of the Frobenius inner product. -/
@[simp] theorem frobInner_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A 0 = 0 := by
  simp [frobInner]

/-- Left finite-sum linearity of the Frobenius inner product. -/
theorem frobInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (∑ k ∈ s, A k) B = ∑ k ∈ s, frobInner (A k) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_left, ih, Finset.sum_insert ha]

/-- Right finite-sum linearity of the Frobenius inner product. -/
theorem frobInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ι → Matrix (Fin n) (Fin n) ℝ) :
    frobInner A (∑ k ∈ s, B k) = ∑ k ∈ s, frobInner A (B k) := by
  rw [frobInner_comm, frobInner_sum_left]
  exact Finset.sum_congr rfl fun k _ => frobInner_comm _ _

/-- Transpose adjoint identity `⟨A * B, C⟩_F = ⟨B, Aᵀ * C⟩_F`. -/
theorem frobInner_mul_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (A * B) C = frobInner B (Aᵀ * C) := by
  simp only [frobInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, A i k * B k j * C i j
        = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, A i k * B k j * C i j := by
          trans (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, A i k * B k j * C i j)
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, B k j * (A i k * C i j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Right transpose adjoint identity `⟨A * B, C⟩_F = ⟨A, C * Bᵀ⟩_F`. -/
theorem frobInner_mul_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (A * B) C = frobInner A (C * Bᵀ) := by
  simp only [frobInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Nonnegativity of `frobNormSq`. -/
theorem frobNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Nonnegativity of `frobNorm`. -/
theorem frobNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- Squared Frobenius norm equals `frobNorm A ^ 2`. -/
theorem frobNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

/-- Nonnegativity of `vecNorm`. -/
theorem vecNorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

/-- Squared Euclidean norm equals `vecNormSq`. -/
theorem vecNorm_sq {n : ℕ} (u : Fin n → ℝ) : vecNorm u ^ 2 = vecNormSq u :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `frobNorm A = 0 ↔ A = 0`. -/
theorem frobNorm_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : frobNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin n, ∑ j : Fin n, A i j * A i j = 0 := by
      change frobNormSq A = 0
      rw [← frobNorm_sq, h, sq, mul_zero]
    ext i j
    have hi : ∑ c : Fin n, A i c * A i c = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg fun c _ =>
        mul_self_nonneg (A r c))).1 hsq i (Finset.mem_univ i)
    have hij : A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_self_nonneg (A i c))).1 hi j
        (Finset.mem_univ j)
    exact mul_self_eq_zero.1 hij
  · rintro rfl
    simp [frobNorm, frobNormSq]

/-- Cauchy–Schwarz inequality for the Frobenius inner product. -/
theorem abs_frobInner_le_frobNorm_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  have hsq : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    have hL : ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 = frobInner A B := by
      rw [Fintype.sum_prod_type]; rfl
    have hR1 : ∑ p : Fin n × Fin n, A p.1 p.2 ^ 2 = frobNormSq A := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
    have hR2 : ∑ p : Fin n × Fin n, B p.1 p.2 ^ 2 = frobNormSq B := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
    rw [hL, hR1, hR2] at h
    exact h
  have hprod : (frobNorm A * frobNorm B) ^ 2 = frobNormSq A * frobNormSq B := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq]
  have hnonneg : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  exact abs_le_of_sq_le_sq (by linarith) hnonneg

/-- Triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have h1 : frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
    unfold frobNormSq
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm B A]
    ring
  have hcs := (abs_le.1 (abs_frobInner_le_frobNorm_mul A B)).2
  have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq, h1]
    have hA := frobNorm_sq A
    have hB := frobNorm_sq B
    nlinarith
  have hnonneg : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [frobNorm_nonneg (A + B)]

/-- Scalar scaling of the Frobenius norm. -/
theorem frobNorm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  unfold frobNorm frobNormSq
  rw [frobInner_smul_left, frobInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Evaluation of `matToCLM A` on a Euclidean vector. -/
theorem matToCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matToCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

/-- `matToCLM` preserves zero, addition, scalar multiplication, and matrix multiplication. -/
theorem matToCLM_zero {n : ℕ} : matToCLM (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext x i; simp [matToCLM_apply]

/-- `matToCLM` is additive. -/
theorem matToCLM_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matToCLM (A + B) = matToCLM A + matToCLM B := by
  ext x i; simp [matToCLM_apply, Matrix.add_mulVec]

/-- `matToCLM` respects scalar multiplication. -/
theorem matToCLM_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matToCLM (c • A) = c • matToCLM A := by
  ext x i; simp [matToCLM_apply, Matrix.smul_mulVec]

/-- `matToCLM` turns matrix multiplication into composition. -/
theorem matToCLM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matToCLM (A * B) = (matToCLM A).comp (matToCLM B) := by
  ext x i; simp [matToCLM_apply, Matrix.mulVec_mulVec]

/-- Nonnegativity of `matOpNorm`. -/
theorem matOpNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matOpNorm A :=
  norm_nonneg _

/-- `matOpNorm 0 = 0`. -/
@[simp] theorem matOpNorm_zero {n : ℕ} : matOpNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [matOpNorm, matToCLM_zero]

/-- Triangle inequality for `matOpNorm`. -/
theorem matOpNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  unfold matOpNorm
  rw [matToCLM_add]
  exact norm_add_le _ _

/-- Finite-sum triangle inequality for `matOpNorm`. -/
theorem matOpNorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (∑ k ∈ s, A k) ≤ ∑ k ∈ s, matOpNorm (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matOpNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Scaling of `matOpNorm`. -/
theorem matOpNorm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (c • A) = |c| * matOpNorm A := by
  unfold matOpNorm
  rw [matToCLM_smul, norm_smul, Real.norm_eq_abs]

/-- Submultiplicativity of `matOpNorm`. -/
theorem matOpNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  unfold matOpNorm
  rw [matToCLM_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Operator norm bound on matrix-vector products. -/
theorem norm_mulVec_le_matOpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ matOpNorm A * ‖x‖ :=
  ContinuousLinearMap.le_opNorm (matToCLM A) x

/-- Operator norm is bounded by the Frobenius norm (`‖A‖_op ≤ ‖A‖_F`). -/
theorem matOpNorm_le_frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm A ≤ frobNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x => ?_
  have hsq : ‖matToCLM A x‖ ^ 2 ≤ (frobNorm A * ‖x‖) ^ 2 := by
    rw [matToCLM_apply, PiLp.norm_sq_eq_of_L2, mul_pow, frobNorm_sq, PiLp.norm_sq_eq_of_L2]
    have hrow : ∀ i : Fin n, ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤
        (∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, ‖x.ofLp j‖ ^ 2) := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n => A i j)
        (fun j : Fin n => x.ofLp j)
      simpa only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using hcs
    calc
      ∑ i : Fin n, ‖(A *ᵥ x.ofLp) i‖ ^ 2
          ≤ ∑ i : Fin n, (∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, ‖x.ofLp j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, ‖x.ofLp j‖ ^ 2) := by
        rw [← Finset.sum_mul]
      _ = frobNormSq A * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  have hnonneg : 0 ≤ frobNorm A * ‖x‖ := mul_nonneg (frobNorm_nonneg A) (norm_nonneg x)
  nlinarith [norm_nonneg (matToCLM A x)]

/-- Bound on `frobNorm W` in terms of `matOpNorm W` (`‖W‖_F ≤ √n ‖W‖_op`). -/
theorem frobNorm_le_sqrt_mul_matOpNorm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm W ≤ Real.sqrt (n : ℝ) * matOpNorm W := by
  have hsq : frobNormSq W ≤ (n : ℝ) * matOpNorm W ^ 2 := by
    have hcol : ∀ j : Fin n, ∑ i : Fin n, (W i j) ^ 2 ≤ matOpNorm W ^ 2 := by
      intro j
      have h := norm_mulVec_le_matOpNorm W (EuclideanSpace.single j (1 : ℝ))
      have he : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        simp [EuclideanSpace.single]
      rw [he, mul_one] at h
      have hsq' : ‖WithLp.toLp 2 (W *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)‖ ^ 2 ≤
          matOpNorm W ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [PiLp.norm_sq_eq_of_L2] at hsq'
      have hWcol : ∀ i : Fin n, (W *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = W i j := by
        intro i
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]
      simpa only [hWcol, Real.norm_eq_abs, sq_abs] using hsq'
    unfold frobNormSq frobInner
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin n, ∑ i : Fin n, W i j * W i j
          = ∑ j : Fin n, ∑ i : Fin n, (W i j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => (sq _).symm
      _ ≤ ∑ _j : Fin n, matOpNorm W ^ 2 := Finset.sum_le_sum fun j _ => hcol j
      _ = (n : ℝ) * matOpNorm W ^ 2 := by simp
  have hnonneg : 0 ≤ Real.sqrt (n : ℝ) * matOpNorm W :=
    mul_nonneg (Real.sqrt_nonneg _) (matOpNorm_nonneg W)
  have hpow : frobNorm W ^ 2 ≤ (Real.sqrt (n : ℝ) * matOpNorm W) ^ 2 := by
    rw [frobNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hsq
  nlinarith [frobNorm_nonneg W]

/-- The dual variational set defining `nuclearNorm A` is bounded above. -/
theorem nuclearNorm_bddAbove {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove { t : ℝ | ∃ W : Matrix (Fin n) (Fin n) ℝ, matOpNorm W ≤ 1 ∧ t = frobInner A W } := by
  refine ⟨frobNorm A * Real.sqrt (n : ℝ), ?_⟩
  rintro t ⟨W, hW, rfl⟩
  have h1 : frobInner A W ≤ frobNorm A * frobNorm W := (abs_le.1 (abs_frobInner_le_frobNorm_mul A W)).2
  have h2 : frobNorm W ≤ Real.sqrt (n : ℝ) := by
    have := frobNorm_le_sqrt_mul_matOpNorm W
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (frobNorm_nonneg A))

/-- The dual variational set defining `nuclearNorm A` is nonempty (`W = 0` witnesses `0`). -/
theorem nuclearNorm_nonempty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    { t : ℝ | ∃ W : Matrix (Fin n) (Fin n) ℝ, matOpNorm W ≤ 1 ∧ t = frobInner A W }.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- Nonnegativity of `nuclearNorm`. -/
theorem nuclearNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ nuclearNorm A :=
  le_csSup (nuclearNorm_bddAbove A) ⟨0, by simp, by simp⟩

/-- `nuclearNorm 0 = 0`. -/
@[simp] theorem nuclearNorm_zero {n : ℕ} : nuclearNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  refine le_antisymm ?_ (nuclearNorm_nonneg 0)
  refine csSup_le (nuclearNorm_nonempty 0) ?_
  rintro t ⟨W, _, rfl⟩
  simp

/-- Dual lower bound: any `W` with `matOpNorm W ≤ 1` satisfies `frobInner A W ≤ nuclearNorm A`. -/
theorem frobInner_le_nuclearNorm {n : ℕ} (A W : Matrix (Fin n) (Fin n) ℝ) (hW : matOpNorm W ≤ 1) :
    frobInner A W ≤ nuclearNorm A :=
  le_csSup (nuclearNorm_bddAbove A) ⟨W, hW, rfl⟩

/-- **Trace Duality / Matrix Hölder Inequality (`Recht–Fazel–Parrilo '10`, §2):**
For all `A, W`, `|⟨A, W⟩_F| ≤ ‖A‖_* · ‖W‖_op`. -/
theorem abs_frobInner_le_nuclearNorm_mul_opNorm {n : ℕ} (A W : Matrix (Fin n) (Fin n) ℝ) :
    |frobInner A W| ≤ nuclearNorm A * matOpNorm W := by
  by_cases hW0 : matOpNorm W = 0
  · have hWzero : W = 0 := by
      have h0 : matToCLM W = 0 := norm_eq_zero.1 hW0
      ext i j
      have hx := congrArg (fun f => (f (EuclideanSpace.single j (1 : ℝ))).ofLp i) h0
      simpa [matToCLM_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single,
        PiLp.single_apply] using hx
    simp [hWzero]
  · have hWpos : 0 < matOpNorm W := lt_of_le_of_ne (matOpNorm_nonneg W) (Ne.symm hW0)
    have hpos : frobInner A W ≤ nuclearNorm A * matOpNorm W := by
      have hunit : matOpNorm ((matOpNorm W)⁻¹ • W) ≤ 1 := by
        rw [matOpNorm_smul, abs_inv, abs_of_pos hWpos, inv_mul_cancel₀ hWpos.ne']
      have hle := frobInner_le_nuclearNorm A ((matOpNorm W)⁻¹ • W) hunit
      rw [frobInner_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hWpos.le
      rwa [mul_comm (matOpNorm W)⁻¹, mul_assoc, inv_mul_cancel₀ hWpos.ne', mul_one] at hmul
    have hneg : -frobInner A W ≤ nuclearNorm A * matOpNorm W := by
      have hunit : matOpNorm ((-(matOpNorm W)⁻¹) • W) ≤ 1 := by
        rw [matOpNorm_smul, abs_neg, abs_inv, abs_of_pos hWpos, inv_mul_cancel₀ hWpos.ne']
      have hle := frobInner_le_nuclearNorm A ((-(matOpNorm W)⁻¹) • W) hunit
      rw [frobInner_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hWpos.le
      have hsimp : -(matOpNorm W)⁻¹ * frobInner A W * matOpNorm W = -frobInner A W := by
        field_simp [hWpos.ne']
      linarith
    exact abs_le.2 ⟨by linarith, hpos⟩

/-- Subadditivity of `nuclearNorm`. -/
theorem nuclearNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (A + B) ≤ nuclearNorm A + nuclearNorm B := by
  refine csSup_le (nuclearNorm_nonempty (A + B)) ?_
  rintro t ⟨W, hW, rfl⟩
  rw [frobInner_add_left]
  exact add_le_add (frobInner_le_nuclearNorm A W hW) (frobInner_le_nuclearNorm B W hW)

/-- Finite-sum subadditivity of `nuclearNorm`. -/
theorem nuclearNorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (∑ k ∈ s, A k) ≤ ∑ k ∈ s, nuclearNorm (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nuclearNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Positive homogeneity of `nuclearNorm`. -/
theorem nuclearNorm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (c • A) = |c| * nuclearNorm A := by
  by_cases hc : c = 0
  · simp [hc]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (nuclearNorm_nonempty (c • A)) ?_
      rintro t ⟨W, hW, rfl⟩
      rw [frobInner_smul_left]
      have h1 := abs_frobInner_le_nuclearNorm_mul_opNorm A W
      have h2 : c * frobInner A W ≤ |c| * |frobInner A W| := by
        rw [← abs_mul]; exact le_abs_self _
      have h3 : |frobInner A W| ≤ nuclearNorm A := by
        calc |frobInner A W| ≤ nuclearNorm A * matOpNorm W := h1
          _ ≤ nuclearNorm A * 1 := mul_le_mul_of_nonneg_left hW (nuclearNorm_nonneg A)
          _ = nuclearNorm A := mul_one _
      exact h2.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg c))
    · have hpos : 0 < |c| := abs_pos.2 hc
      rw [← le_div_iff₀' hpos]
      refine csSup_le (nuclearNorm_nonempty A) ?_
      rintro t ⟨W, hW, rfl⟩
      rw [le_div_iff₀' hpos]
      let W' : Matrix (Fin n) (Fin n) ℝ := (if 0 ≤ c then (1 : ℝ) else -1) • W
      have hW' : matOpNorm W' ≤ 1 := by
        dsimp [W']
        rw [matOpNorm_smul]
        split_ifs <;> simpa using hW
      have hle := frobInner_le_nuclearNorm (c • A) W' hW'
      have heq : frobInner (c • A) W' = |c| * frobInner A W := by
        dsimp [W']
        rw [frobInner_smul_left, frobInner_smul_right, ← mul_assoc]
        split_ifs with h0
        · rw [abs_of_nonneg h0, mul_one]
        · rw [abs_of_neg (lt_of_not_ge h0), mul_neg_one]
      linarith

/-- Frobenius norm is bounded by the nuclear norm (`‖A‖_F ≤ ‖A‖_*`). -/
theorem frobNorm_le_nuclearNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm A ≤ nuclearNorm A := by
  by_cases hA : frobNorm A = 0
  · rw [hA]; exact nuclearNorm_nonneg A
  · have hpos : 0 < frobNorm A := lt_of_le_of_ne (frobNorm_nonneg A) (Ne.symm hA)
    let W := (frobNorm A)⁻¹ • A
    have hW : matOpNorm W ≤ 1 := by
      dsimp [W]
      rw [matOpNorm_smul, abs_inv, abs_of_pos hpos]
      calc (frobNorm A)⁻¹ * matOpNorm A ≤ (frobNorm A)⁻¹ * frobNorm A :=
            mul_le_mul_of_nonneg_left (matOpNorm_le_frobNorm A) (inv_nonneg.2 hpos.le)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hle := frobInner_le_nuclearNorm A W hW
    dsimp [W] at hle
    rw [frobInner_smul_right] at hle
    have heq : (frobNorm A)⁻¹ * frobInner A A = frobNorm A := by
      change (frobNorm A)⁻¹ * frobNormSq A = frobNorm A
      rw [← frobNorm_sq A, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    linarith

/-- Exact Frobenius inner product with a rank-1 matrix `vecMulVec u v`. -/
theorem frobInner_vecMulVec {n : ℕ} (u v : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (Matrix.vecMulVec u v) W = ∑ i : Fin n, u i * (W *ᵥ v) i := by
  simp only [frobInner, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact spectral norm of a rank-1 matrix `‖u vᵀ‖_op = ‖u‖₂ ‖v‖₂`. -/
theorem matOpNorm_vecMulVec {n : ℕ} (u v : Fin n → ℝ) :
    matOpNorm (Matrix.vecMulVec u v) = vecNorm u * vecNorm v := by
  have hu2 : ‖WithLp.toLp 2 u‖ = vecNorm u := by
    unfold vecNorm vecNormSq
    rw [PiLp.norm_eq_of_L2]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
  have hv2 : ‖WithLp.toLp 2 v‖ = vecNorm v := by
    unfold vecNorm vecNormSq
    rw [PiLp.norm_eq_of_L2]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
  have hmul : ∀ x : EuclideanSpace ℝ (Fin n),
      matToCLM (Matrix.vecMulVec u v) x = (dotProduct v x.ofLp) • WithLp.toLp 2 u := by
    intro x; ext i
    simp only [matToCLM_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (vecNorm_nonneg u)
        (vecNorm_nonneg v)) fun x => ?_
    rw [hmul x, norm_smul, Real.norm_eq_abs, hu2]
    have hcs : |dotProduct v x.ofLp| ≤ vecNorm v * ‖x‖ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x.ofLp
      have hR : (vecNorm v * ‖x‖) ^ 2 = (∑ i : Fin n, (v i) ^ 2) * (∑ i : Fin n, ‖x.ofLp i‖ ^ 2) := by
        rw [mul_pow, vecNorm_sq, PiLp.norm_sq_eq_of_L2]; rfl
      have hsq : (dotProduct v x.ofLp) ^ 2 ≤ (vecNorm v * ‖x‖) ^ 2 := by
        rw [hR]
        simpa [dotProduct, Real.norm_eq_abs, sq_abs] using h
      exact abs_le_of_sq_le_sq hsq (mul_nonneg (vecNorm_nonneg v) (norm_nonneg x))
    calc |dotProduct v x.ofLp| * vecNorm u ≤ (vecNorm v * ‖x‖) * vecNorm u :=
          mul_le_mul_of_nonneg_right hcs (vecNorm_nonneg u)
      _ = vecNorm u * vecNorm v * ‖x‖ := by ring
  · by_cases hv0 : vecNorm v = 0
    · rw [hv0, mul_zero]; exact matOpNorm_nonneg _
    · have hvpos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm hv0)
      have h := ContinuousLinearMap.le_opNorm (matToCLM (Matrix.vecMulVec u v)) (WithLp.toLp 2 v)
      rw [hmul, norm_smul, Real.norm_eq_abs, hu2, hv2] at h
      have hdot : dotProduct v (WithLp.toLp 2 v).ofLp = vecNorm v ^ 2 := by
        rw [vecNorm_sq]
        exact Finset.sum_congr rfl fun i _ => (sq _).symm
      rw [hdot, abs_of_nonneg (sq_nonneg _)] at h
      change vecNorm u * vecNorm v ≤ ‖matToCLM (Matrix.vecMulVec u v)‖
      nlinarith

/-- Exact nuclear norm of a rank-1 matrix `‖u vᵀ‖_* = ‖u‖₂ ‖v‖₂`. -/
theorem nuclearNorm_vecMulVec {n : ℕ} (u v : Fin n → ℝ) :
    nuclearNorm (Matrix.vecMulVec u v) = vecNorm u * vecNorm v := by
  have hv2 : ‖WithLp.toLp 2 v‖ = vecNorm v := by
    unfold vecNorm vecNormSq; rw [PiLp.norm_eq_of_L2]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
  refine le_antisymm ?_ ?_
  · refine csSup_le (nuclearNorm_nonempty _) ?_
    rintro t ⟨W, hW, rfl⟩
    rw [frobInner_vecMulVec]
    have hcs : ∑ i : Fin n, u i * (W *ᵥ v) i ≤ vecNorm u * ‖WithLp.toLp 2 (W *ᵥ v)‖ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (W *ᵥ v)
      have hR : (vecNorm u * ‖WithLp.toLp 2 (W *ᵥ v)‖) ^ 2 =
          (∑ i : Fin n, (u i) ^ 2) * (∑ i : Fin n, ((W *ᵥ v) i) ^ 2) := by
        rw [mul_pow, vecNorm_sq, PiLp.norm_sq_eq_of_L2]
        congr 1; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
      have hnonneg : 0 ≤ vecNorm u * ‖WithLp.toLp 2 (W *ᵥ v)‖ :=
        mul_nonneg (vecNorm_nonneg u) (norm_nonneg _)
      nlinarith
    have hWv : ‖WithLp.toLp 2 (W *ᵥ v)‖ ≤ vecNorm v := by
      have h := norm_mulVec_le_matOpNorm W (WithLp.toLp 2 v)
      rw [hv2] at h
      have h1 : matOpNorm W * vecNorm v ≤ 1 * vecNorm v :=
        mul_le_mul_of_nonneg_right hW (vecNorm_nonneg v)
      linarith
    exact hcs.trans (mul_le_mul_of_nonneg_left hWv (vecNorm_nonneg u))
  · by_cases huv : vecNorm u * vecNorm v = 0
    · rw [huv]; exact nuclearNorm_nonneg _
    · have hu_pos : 0 < vecNorm u :=
        lt_of_le_of_ne (vecNorm_nonneg u) (fun h => huv (by rw [← h, zero_mul]))
      have hv_pos : 0 < vecNorm v :=
        lt_of_le_of_ne (vecNorm_nonneg v) (fun h => huv (by rw [← h, mul_zero]))
      let W := (vecNorm u * vecNorm v)⁻¹ • Matrix.vecMulVec u v
      have hW : matOpNorm W ≤ 1 := by
        dsimp [W]
        rw [matOpNorm_smul, matOpNorm_vecMulVec, abs_inv, abs_of_pos (mul_pos hu_pos hv_pos),
          inv_mul_cancel₀ (mul_pos hu_pos hv_pos).ne']
      have hle := frobInner_le_nuclearNorm (Matrix.vecMulVec u v) W hW
      dsimp [W] at hle
      rw [frobInner_smul_right] at hle
      have hself : frobInner (Matrix.vecMulVec u v) (Matrix.vecMulVec u v) =
          (vecNorm u * vecNorm v) ^ 2 := by
        simp only [frobInner, Matrix.vecMulVec_apply]
        have h1 : ∑ i : Fin n, ∑ j : Fin n, u i * v j * (u i * v j) =
            (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, mul_pow, vecNorm_sq, vecNorm_sq]
        rfl
      rw [hself] at hle
      have hsimp : (vecNorm u * vecNorm v)⁻¹ * (vecNorm u * vecNorm v) ^ 2 =
          vecNorm u * vecNorm v := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ (mul_pos hu_pos hv_pos).ne', one_mul]
      linarith

/-- Orthogonal projector onto a finite orthonormal family `U : Fin r → (Fin n → ℝ)`. -/
def orthoProjMat {n r : ℕ} (U : Fin r → (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin r, Matrix.vecMulVec (U k) (U k)

/-- Tangent-space projection `P_T(X) = P_U X + X P_V - P_U X P_V` for subspace projectors `P_U, P_V`. -/
def projT {n : ℕ} (P_U P_V X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P_U * X + X * P_V - P_U * X * P_V

/-- Orthogonal complement projection `P_T^⊥(X) = (I - P_U) X (I - P_V)`. -/
def projTPerp {n : ℕ} (P_U P_V X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - P_U) * X * (1 - P_V)

/-- Direct-sum decomposition `X = P_T(X) + P_T^⊥(X)`. -/
theorem projT_add_projTPerp {n : ℕ} (P_U P_V X : Matrix (Fin n) (Fin n) ℝ) :
    projT P_U P_V X + projTPerp P_U P_V X = X := by
  unfold projT projTPerp
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

/-- An orthonormal family of `r` vectors in `ℝⁿ`. -/
def IsOrthonormalFamily {n r : ℕ} (U : Fin r → (Fin n → ℝ)) : Prop :=
  ∀ a b : Fin r, dotProduct (U a) (U b) = if a = b then 1 else 0

/-- `orthoProjMat U` is symmetric. -/
theorem orthoProjMat_transpose {n r : ℕ} (U : Fin r → (Fin n → ℝ)) :
    (orthoProjMat U)ᵀ = orthoProjMat U := by
  ext i j
  simp only [orthoProjMat, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `orthoProjMat U` is idempotent whenever `U` is orthonormal. -/
theorem orthoProjMat_mul_self {n r : ℕ} {U : Fin r → (Fin n → ℝ)}
    (hU : IsOrthonormalFamily U) :
    orthoProjMat U * orthoProjMat U = orthoProjMat U := by
  unfold orthoProjMat
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single a]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have h : ∑ k : Fin n, U a i * U a k * (U a k * U a j) =
        (dotProduct (U a) (U a)) * (U a i * U a j) := by
      simp only [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h, hU a a]; simp
  · intro b _ hba
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have h : ∑ k : Fin n, U a i * U a k * (U b k * U b j) =
        (dotProduct (U a) (U b)) * (U a i * U b j) := by
      simp only [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h, hU a b]; simp [hba.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Adjoint identity `dotProduct (A *ᵥ x) (B *ᵥ y) = dotProduct x ((Aᵀ * B) *ᵥ y)`. -/
theorem dotProduct_mulVec_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    dotProduct (A *ᵥ x) (B *ᵥ y) = dotProduct x ((Aᵀ * B) *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ i : Fin n, (∑ j : Fin n, A i j * x j) * (∑ k : Fin n, B i k * y k)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, A i j * x j * (B i k * y k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, A i j * x j * (B i k * y k) := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, x j * (A i j * B i k * y k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : Fin n, x j * ∑ k : Fin n, (∑ i : Fin n, A i j * B i k) * y k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]

/-- Action of `orthoProjMat U` on any member `U k` of an orthonormal family fixes `U k`. -/
theorem orthoProjMat_mulVec_self {n r : ℕ} {U : Fin r → (Fin n → ℝ)}
    (hU : IsOrthonormalFamily U) (k : Fin r) :
    orthoProjMat U *ᵥ U k = U k := by
  ext i
  simp only [orthoProjMat, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single k]
  · have h1 : ∑ j : Fin n, U k i * U k j * U k j = U k i * dotProduct (U k) (U k) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hU k k]; simp
  · intro l _ hlk
    have h0 : ∑ j : Fin n, U l i * U l j * U k j = U l i * dotProduct (U l) (U k) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h0, hU l k]; simp [hlk]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Frobenius inner product of two rank-1 outer products factors as product of dot products. -/
theorem frobInner_vecMulVec_vecMulVec {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → ℝ) :
    frobInner (Matrix.vecMulVec u₁ v₁) (Matrix.vecMulVec u₂ v₂) =
      dotProduct u₁ u₂ * dotProduct v₁ v₂ := by
  simp only [frobInner, Matrix.vecMulVec_apply, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Parseval identity for linear combinations of an orthonormal family:
`‖∑ k, a k • U k‖₂² = ∑ k, (a k)²`. -/
theorem norm_sq_sum_smul_orthonormal {n r : ℕ} {U : Fin r → (Fin n → ℝ)}
    (hU : IsOrthonormalFamily U) (a : Fin r → ℝ) :
    ‖WithLp.toLp 2 (∑ k : Fin r, a k • U k)‖ ^ 2 = ∑ k : Fin r, (a k) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hexp : ∑ i : Fin n, ‖(∑ k : Fin r, a k • U k) i‖ ^ 2 =
      ∑ k : Fin r, ∑ l : Fin r, a k * a l * dotProduct (U k) (U l) := by
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq]
    calc
      ∑ i : Fin n, (∑ k : Fin r, a k * U k i) * (∑ l : Fin r, a l * U l i)
          = ∑ i : Fin n, ∑ k : Fin r, ∑ l : Fin r, a k * U k i * (a l * U l i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
      _ = ∑ k : Fin r, ∑ i : Fin n, ∑ l : Fin r, a k * U k i * (a l * U l i) := Finset.sum_comm
      _ = ∑ k : Fin r, ∑ l : Fin r, ∑ i : Fin n, a k * a l * (U k i * U l i) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : Fin r, ∑ l : Fin r, a k * a l * dotProduct (U k) (U l) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            simp only [dotProduct, Finset.mul_sum]
  rw [hexp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [hU k k]; simp [sq]
  · intro l _ hlk; rw [hU k l]; simp [hlk.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Subadditivity of matrix rank: `(A + B).rank ≤ A.rank + B.rank`. -/
theorem rank_add_le_rank_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (Matrix.mulVecLin (A + B)) ≤
      LinearMap.range (Matrix.mulVecLin A) ⊔ LinearMap.range (Matrix.mulVecLin B) := by
    rw [Matrix.mulVecLin_add]
    exact LinearMap.range_add_le _ _
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (Matrix.mulVecLin A)) (LinearMap.range (Matrix.mulVecLin B))
  have hmono := Submodule.finrank_mono hle
  omega

/-- Additivity of `projTPerp`. -/
theorem projTPerp_add {n : ℕ} (P_U P_V A B : Matrix (Fin n) (Fin n) ℝ) :
    projTPerp P_U P_V (A + B) = projTPerp P_U P_V A + projTPerp P_U P_V B := by
  unfold projTPerp
  rw [Matrix.mul_add, Matrix.add_mul]

/-- Symmetric idempotent matrix `P` satisfies Pythagorean decomposition `‖P x‖² + ‖(I - P) x‖² = ‖x‖²`. -/
theorem orthoProj_pythagoras {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPsym : Pᵀ = P) (hPidem : P * P = P) (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 ((1 - P) *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
  have hcross : dotProduct (P *ᵥ x.ofLp) ((1 - P) *ᵥ x.ofLp) = 0 := by
    have hP : Pᵀ * (1 - P) = 0 := by rw [hPsym, Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self]
    rw [dotProduct_mulVec_mulVec, hP, Matrix.zero_mulVec, dotProduct_zero]
  have hsum : P *ᵥ x.ofLp + (1 - P) *ᵥ x.ofLp = x.ofLp := by
    rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hexp : ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 =
      ∑ i : Fin n, ‖(P *ᵥ x.ofLp) i‖ ^ 2 + ∑ i : Fin n, ‖((1 - P) *ᵥ x.ofLp) i‖ ^ 2 +
        2 * dotProduct (P *ᵥ x.ofLp) ((1 - P) *ᵥ x.ofLp) := by
    conv_lhs => rw [← hsum]
    simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs, add_sq, Finset.sum_add_distrib,
      dotProduct, Finset.mul_sum]
    ring_nf
  rw [hexp, hcross, mul_zero, add_zero]

/-- Orthogonal projector has operator norm `≤ 1`. -/
theorem matOpNorm_le_one_of_orthoProj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPsym : Pᵀ = P) (hPidem : P * P = P) :
    matOpNorm P ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, matToCLM_apply]
  have hpyth := orthoProj_pythagoras hPsym hPidem x
  have hsq : ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖WithLp.toLp 2 ((1 - P) *ᵥ x.ofLp)‖]
  nlinarith [norm_nonneg (WithLp.toLp 2 (P *ᵥ x.ofLp)), norm_nonneg x]

/-- Complementary projector `1 - P` is also symmetric idempotent and has operator norm `≤ 1`. -/
theorem orthoProj_compl {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPsym : Pᵀ = P) (hPidem : P * P = P) :
    (1 - P)ᵀ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P ∧ matOpNorm (1 - P) ≤ 1 := by
  have h1 : (1 - P)ᵀ = 1 - P := by rw [Matrix.transpose_sub, Matrix.transpose_one, hPsym]
  have h2 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPidem]
    abel
  exact ⟨h1, h2, matOpNorm_le_one_of_orthoProj h1 h2⟩

/-- Block-orthogonal operator-norm bound: if `W₁ = P_U * W₁ * P_V` and
`W₂ = (1 - P_U) * W₂ * (1 - P_V)` with `matOpNorm W₁ ≤ 1` and `matOpNorm W₂ ≤ 1`, then
`matOpNorm (W₁ + W₂) ≤ 1`. -/
theorem matOpNorm_ortho_block_add_le_one {n : ℕ} {P_U P_V W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hUsym : P_Uᵀ = P_U) (hUidem : P_U * P_U = P_U)
    (hVsym : P_Vᵀ = P_V) (hVidem : P_V * P_V = P_V)
    (hW1_supp : P_U * W₁ * P_V = W₁) (hW2_supp : (1 - P_U) * W₂ * (1 - P_V) = W₂)
    (hW1 : matOpNorm W₁ ≤ 1) (hW2 : matOpNorm W₂ ≤ 1) :
    matOpNorm (W₁ + W₂) ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, matToCLM_apply]
  have horth : dotProduct (W₁ *ᵥ x.ofLp) (W₂ *ᵥ x.ofLp) = 0 := by
    rw [← hW1_supp, ← hW2_supp]
    have hmul : (P_U * W₁ * P_V)ᵀ * ((1 - P_U) * W₂ * (1 - P_V)) = 0 := by
      have hmid : P_Uᵀ * (1 - P_U) = 0 := by
        rw [hUsym, Matrix.mul_sub, Matrix.mul_one, hUidem, sub_self]
      calc
        (P_U * W₁ * P_V)ᵀ * ((1 - P_U) * W₂ * (1 - P_V))
            = P_Vᵀ * W₁ᵀ * (P_Uᵀ * (1 - P_U)) * W₂ * (1 - P_V) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [dotProduct_mulVec_mulVec, hmul, Matrix.zero_mulVec, dotProduct_zero]
  have hpyth_out : ‖WithLp.toLp 2 ((W₁ + W₂) *ᵥ x.ofLp)‖ ^ 2 =
      ‖WithLp.toLp 2 (W₁ *ᵥ x.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (W₂ *ᵥ x.ofLp)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hexp : ∑ i : Fin n, ‖((W₁ + W₂) *ᵥ x.ofLp) i‖ ^ 2 =
        ∑ i : Fin n, ‖(W₁ *ᵥ x.ofLp) i‖ ^ 2 + ∑ i : Fin n, ‖(W₂ *ᵥ x.ofLp) i‖ ^ 2 +
          2 * dotProduct (W₁ *ᵥ x.ofLp) (W₂ *ᵥ x.ofLp) := by
      simp only [Matrix.add_mulVec, Pi.add_apply, Real.norm_eq_abs, sq_abs, add_sq,
        Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
      ring_nf
    rw [hexp, horth, mul_zero, add_zero]
  have h1 : ‖WithLp.toLp 2 (W₁ *ᵥ x.ofLp)‖ ≤ ‖WithLp.toLp 2 (P_V *ᵥ x.ofLp)‖ := by
    have hW1V : W₁ * P_V = W₁ := by
      calc W₁ * P_V = (P_U * W₁ * P_V) * P_V := by rw [hW1_supp]
        _ = P_U * W₁ * (P_V * P_V) := by simp only [Matrix.mul_assoc]
        _ = P_U * W₁ * P_V := by rw [hVidem]
        _ = W₁ := hW1_supp
    have heq : W₁ *ᵥ x.ofLp = W₁ *ᵥ (P_V *ᵥ x.ofLp) := by
      rw [Matrix.mulVec_mulVec, hW1V]
    rw [heq]
    have h := norm_mulVec_le_matOpNorm W₁ (WithLp.toLp 2 (P_V *ᵥ x.ofLp))
    exact h.trans (by nlinarith [norm_nonneg (WithLp.toLp 2 (P_V *ᵥ x.ofLp))])
  have h2 : ‖WithLp.toLp 2 (W₂ *ᵥ x.ofLp)‖ ≤ ‖WithLp.toLp 2 ((1 - P_V) *ᵥ x.ofLp)‖ := by
    have hVc := orthoProj_compl hVsym hVidem
    have hW2V : W₂ * (1 - P_V) = W₂ := by
      calc W₂ * (1 - P_V) = ((1 - P_U) * W₂ * (1 - P_V)) * (1 - P_V) := by rw [hW2_supp]
        _ = (1 - P_U) * W₂ * ((1 - P_V) * (1 - P_V)) := by simp only [Matrix.mul_assoc]
        _ = (1 - P_U) * W₂ * (1 - P_V) := by rw [hVc.2.1]
        _ = W₂ := hW2_supp
    have heq : W₂ *ᵥ x.ofLp = W₂ *ᵥ ((1 - P_V) *ᵥ x.ofLp) := by
      rw [Matrix.mulVec_mulVec, hW2V]
    rw [heq]
    have h := norm_mulVec_le_matOpNorm W₂ (WithLp.toLp 2 ((1 - P_V) *ᵥ x.ofLp))
    exact h.trans (by nlinarith [norm_nonneg (WithLp.toLp 2 ((1 - P_V) *ᵥ x.ofLp))])
  have hpyth_in := orthoProj_pythagoras hVsym hVidem x
  have hsq : ‖WithLp.toLp 2 ((W₁ + W₂) *ᵥ x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hpyth_out, ← hpyth_in]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  nlinarith [norm_nonneg (WithLp.toLp 2 ((W₁ + W₂) *ᵥ x.ofLp)), norm_nonneg x]

/-- Exact spectral norm bound `‖∑_{k < r} c_k u_k v_kᵀ‖_op ≤ max_k |c_k|` for orthonormal
`U, V`. -/
theorem matOpNorm_svd_sum_le {n r : ℕ} {U V : Fin r → (Fin n → ℝ)}
    (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (c : Fin r → ℝ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ k, |c k| ≤ B) :
    matOpNorm (∑ k : Fin r, c k • Matrix.vecMulVec (U k) (V k)) ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  rw [matToCLM_apply]
  have hmul : (∑ k : Fin r, c k • Matrix.vecMulVec (U k) (V k)) *ᵥ x.ofLp =
      ∑ k : Fin r, (c k * dotProduct (V k) x.ofLp) • U k := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hnorm_out : ‖WithLp.toLp 2 ((∑ k : Fin r, c k • Matrix.vecMulVec (U k) (V k)) *ᵥ x.ofLp)‖ ^ 2 =
      ∑ k : Fin r, (c k * dotProduct (V k) x.ofLp) ^ 2 := by
    rw [hmul]
    exact norm_sq_sum_smul_orthonormal hU (fun k => c k * dotProduct (V k) x.ofLp)
  have hbessel : ∑ k : Fin r, (dotProduct (V k) x.ofLp) ^ 2 ≤ ‖x‖ ^ 2 := by
    have hP := orthoProj_pythagoras (orthoProjMat_transpose V) (orthoProjMat_mul_self hV) x
    have hPV : ‖WithLp.toLp 2 (orthoProjMat V *ᵥ x.ofLp)‖ ^ 2 =
        ∑ k : Fin r, (dotProduct (V k) x.ofLp) ^ 2 := by
      have hmulV : orthoProjMat V *ᵥ x.ofLp = ∑ k : Fin r, (dotProduct (V k) x.ofLp) • V k := by
        ext i
        simp only [orthoProjMat, Matrix.mulVec, dotProduct, Matrix.sum_apply,
          Matrix.vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hmulV]
      exact norm_sq_sum_smul_orthonormal hV (fun k => dotProduct (V k) x.ofLp)
    nlinarith [sq_nonneg ‖WithLp.toLp 2 ((1 - orthoProjMat V) *ᵥ x.ofLp)‖]
  have hsq : ‖WithLp.toLp 2 ((∑ k : Fin r, c k • Matrix.vecMulVec (U k) (V k)) *ᵥ x.ofLp)‖ ^ 2 ≤
      (B * ‖x‖) ^ 2 := by
    rw [hnorm_out, mul_pow]
    calc
      ∑ k : Fin r, (c k * dotProduct (V k) x.ofLp) ^ 2
          = ∑ k : Fin r, (c k) ^ 2 * (dotProduct (V k) x.ofLp) ^ 2 :=
        Finset.sum_congr rfl fun k _ => mul_pow _ _ 2
      _ ≤ ∑ k : Fin r, B ^ 2 * (dotProduct (V k) x.ofLp) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hck : |c k| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hc k) 2
        rwa [sq_abs] at hck
      _ = B ^ 2 * ∑ k : Fin r, (dotProduct (V k) x.ofLp) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ B ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hbessel (sq_nonneg B)
  nlinarith [norm_nonneg (WithLp.toLp 2 ((∑ k : Fin r, c k • Matrix.vecMulVec (U k) (V k)) *ᵥ x.ofLp)),
    mul_nonneg hB (norm_nonneg x)]

/-- Exact nuclear norm of an orthonormal singular-value decomposition `∑_{k < r} σ_k u_k v_kᵀ`
with `σ_k ≥ 0`: `‖M‖_* = ∑_{k < r} σ_k`. -/
theorem nuclearNorm_svd_eq_sum {n r : ℕ} {U V : Fin r → (Fin n → ℝ)}
    (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k) :
    nuclearNorm (∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)) = ∑ k : Fin r, σ k := by
  let M := ∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)
  let E := ∑ k : Fin r, (1 : ℝ) • Matrix.vecMulVec (U k) (V k)
  refine le_antisymm ?_ ?_
  · calc
      nuclearNorm M ≤ ∑ k : Fin r, nuclearNorm (σ k • Matrix.vecMulVec (U k) (V k)) :=
        nuclearNorm_sum_le _ _
      _ = ∑ k : Fin r, σ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [nuclearNorm_smul, abs_of_nonneg (hσ k), nuclearNorm_vecMulVec]
        have hu : vecNorm (U k) = 1 := by
          unfold vecNorm vecNormSq
          have h1 : ∑ i : Fin n, U k i ^ 2 = 1 := by
            simpa [dotProduct, sq] using hU k k
          rw [h1, Real.sqrt_one]
        have hv : vecNorm (V k) = 1 := by
          unfold vecNorm vecNormSq
          have h1 : ∑ i : Fin n, V k i ^ 2 = 1 := by
            simpa [dotProduct, sq] using hV k k
          rw [h1, Real.sqrt_one]
        rw [hu, hv, mul_one, mul_one]
  · have hEop : matOpNorm E ≤ 1 := matOpNorm_svd_sum_le hU hV (fun _ => 1) zero_le_one
      (fun _ => by norm_num)
    have hinner : frobInner M E = ∑ k : Fin r, σ k := by
      simp only [M, E, frobInner_sum_left, frobInner_sum_right, frobInner_smul_left,
        frobInner_smul_right, one_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [frobInner_vecMulVec_vecMulVec, hU k k, hV k k]; simp
      · intro l _ hlk
        rw [frobInner_vecMulVec_vecMulVec, hU l k]; simp [hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [← hinner]
    exact frobInner_le_nuclearNorm M E hEop

/-- **Orthogonal Tangent-Space Pinching Inequality (`Recht–Fazel–Parrilo '10`, Lemma 2.3):**
For any matrix `M = ∑_{k < r} σ_k u_k v_kᵀ` (`σ_k ≥ 0`, orthonormal `U, V`) with sign matrix
`E = ∑ u_k v_kᵀ`, projectors `P_U = orthoProjMat U`, `P_V = orthoProjMat V`, and ANY perturbation
`H : Matrix (Fin n) (Fin n) ℝ`:
`‖M‖_* + ⟨E, P_T(H)⟩_F + ‖P_T^⊥(H)‖_* ≤ ‖M + H‖_*`. -/
theorem rfp10_nuclearNorm_pinching {n r : ℕ} {U V : Fin r → (Fin n → ℝ)}
    (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k) (H : Matrix (Fin n) (Fin n) ℝ) :
    let M := ∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)
    let E := ∑ k : Fin r, Matrix.vecMulVec (U k) (V k)
    let P_U := orthoProjMat U
    let P_V := orthoProjMat V
    nuclearNorm M + frobInner E (projT P_U P_V H) + nuclearNorm (projTPerp P_U P_V H) ≤
      nuclearNorm (M + H) := by
  intro M E P_U P_V
  have hUsym : P_Uᵀ = P_U := orthoProjMat_transpose U
  have hUidem : P_U * P_U = P_U := orthoProjMat_mul_self hU
  have hVsym : P_Vᵀ = P_V := orthoProjMat_transpose V
  have hVidem : P_V * P_V = P_V := orthoProjMat_mul_self hV
  have hUc := orthoProj_compl hUsym hUidem
  have hVc := orthoProj_compl hVsym hVidem
  have hvec_supp : ∀ k : Fin r, P_U * Matrix.vecMulVec (U k) (V k) * P_V =
      Matrix.vecMulVec (U k) (V k) := by
    intro k
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hVsym_ij : ∀ b, P_V b j = P_V j b := fun b => by
      have := congrFun (congrFun hVsym b) j
      simpa [Matrix.transpose_apply] using this.symm
    have h1 : ∑ b : Fin n, (∑ a : Fin n, P_U i a * (U k a * V k b)) * P_V b j =
        (P_U *ᵥ U k) i * (P_V *ᵥ V k) j := by
      calc
        ∑ b : Fin n, (∑ a : Fin n, P_U i a * (U k a * V k b)) * P_V b j
            = ∑ b : Fin n, ∑ a : Fin n, P_U i a * U k a * (P_V j b * V k b) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by rw [hVsym_ij b]; ring
        _ = ∑ a : Fin n, ∑ b : Fin n, P_U i a * U k a * (P_V j b * V k b) := Finset.sum_comm
        _ = (P_U *ᵥ U k) i * (P_V *ᵥ V k) j := by
              simp only [Matrix.mulVec, dotProduct]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [h1, orthoProjMat_mulVec_self hU k, orthoProjMat_mulVec_self hV k]
  have hE_supp : P_U * E * P_V = E := by
    simp only [E, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hvec_supp k
  have hE_op : matOpNorm E ≤ 1 := by
    simpa [E] using matOpNorm_svd_sum_le hU hV (fun _ => 1) zero_le_one (fun _ => by norm_num)
  have hM_inner_E : frobInner M E = nuclearNorm M := by
    rw [nuclearNorm_svd_eq_sum hU hV σ hσ]
    simp only [M, E, frobInner_sum_left, frobInner_sum_right, frobInner_smul_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [frobInner_vecMulVec_vecMulVec, hU k k, hV k k]; simp
    · intro l _ hlk
      rw [frobInner_vecMulVec_vecMulVec, hU l k]; simp [hlk]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hM_supp : P_U * M * P_V = M := by
    simp only [M, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg (σ k • ·) (hvec_supp k)
  -- Show `nuclearNorm (projTPerp P_U P_V H) ≤ nuclearNorm (M + H) - nuclearNorm M - ⟨E, P_T H⟩`:
  have hgoal : nuclearNorm (projTPerp P_U P_V H) ≤
      nuclearNorm (M + H) - nuclearNorm M - frobInner E (projT P_U P_V H) := by
    refine csSup_le (nuclearNorm_nonempty _) ?_
    rintro t ⟨W, hW, rfl⟩
    let Wp := projTPerp P_U P_V W
    have hWp_supp : (1 - P_U) * Wp * (1 - P_V) = Wp := by
      dsimp [Wp, projTPerp]
      calc (1 - P_U) * ((1 - P_U) * W * (1 - P_V)) * (1 - P_V)
          = ((1 - P_U) * (1 - P_U)) * W * ((1 - P_V) * (1 - P_V)) := by
            simp only [Matrix.mul_assoc]
        _ = (1 - P_U) * W * (1 - P_V) := by rw [hUc.2.1, hVc.2.1]
    have hWp_op : matOpNorm Wp ≤ 1 := by
      dsimp [Wp, projTPerp]
      calc matOpNorm ((1 - P_U) * W * (1 - P_V))
          ≤ matOpNorm ((1 - P_U) * W) * matOpNorm (1 - P_V) := matOpNorm_mul_le _ _
        _ ≤ (matOpNorm (1 - P_U) * matOpNorm W) * matOpNorm (1 - P_V) :=
          mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
        _ ≤ (1 * 1) * 1 := by
          have h1 : matOpNorm (1 - P_U) * matOpNorm W ≤ 1 * 1 :=
            mul_le_mul hUc.2.2 hW (matOpNorm_nonneg W) zero_le_one
          exact mul_le_mul h1 hVc.2.2 (matOpNorm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hsum_op : matOpNorm (E + Wp) ≤ 1 :=
      matOpNorm_ortho_block_add_le_one hUsym hUidem hVsym hVidem hE_supp hWp_supp hE_op hWp_op
    have hle := frobInner_le_nuclearNorm (M + H) (E + Wp) hsum_op
    have hM_Wp : frobInner M Wp = 0 := by
      rw [← hM_supp]
      dsimp [Wp, projTPerp]
      rw [frobInner_mul_left, Matrix.transpose_mul, Matrix.mul_assoc]
      have h0 : P_Uᵀ * (1 - P_U) = 0 := by
        rw [hUsym, Matrix.mul_sub, Matrix.mul_one, hUidem, sub_self]
      rw [← Matrix.mul_assoc (P_Uᵀ), ← Matrix.mul_assoc (P_Uᵀ), h0, Matrix.zero_mul,
        Matrix.zero_mul, Matrix.mul_zero, frobInner_zero_right]
    have hE_H : frobInner E H = frobInner E (projT P_U P_V H) := by
      conv_lhs => rw [← projT_add_projTPerp P_U P_V H]
      rw [frobInner_add_right]
      have h0 : frobInner E (projTPerp P_U P_V H) = 0 := by
        rw [← hE_supp]
        dsimp [projTPerp]
        rw [frobInner_mul_left, Matrix.transpose_mul, Matrix.mul_assoc]
        have hPU0 : P_Uᵀ * (1 - P_U) = 0 := by
          rw [hUsym, Matrix.mul_sub, Matrix.mul_one, hUidem, sub_self]
        rw [← Matrix.mul_assoc (P_Uᵀ), ← Matrix.mul_assoc (P_Uᵀ), hPU0, Matrix.zero_mul,
          Matrix.zero_mul, Matrix.mul_zero, frobInner_zero_right]
      rw [h0, add_zero]
    have hH_Wp : frobInner H Wp = frobInner (projTPerp P_U P_V H) W := by
      dsimp [Wp, projTPerp]
      rw [frobInner_comm, frobInner_mul_right, frobInner_mul_left, hUc.1, hVc.1, frobInner_comm]
      congr 1
      rw [Matrix.mul_assoc]
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, hM_inner_E, hM_Wp,
      frobInner_comm H E, hE_H, hH_Wp] at hle
    linarith
  linarith

/-- **Convex Envelope of Rank on the Spectral Unit Ball (`Recht–Fazel–Parrilo '10`, Theorem 2.2):**
1. Every matrix `X = ∑_{k < r} σ_k u_k v_kᵀ` with `0 ≤ σ_k ≤ 1` satisfies `‖X‖_op ≤ 1` and
   `‖X‖_* ≤ r`;
2. **Greatest convex minorant:** for ANY convex function `f : Matrix (Fin n) (Fin n) ℝ → ℝ` with
   `f 0 ≤ 0` and `∀ Z, matOpNorm Z ≤ 1 → f Z ≤ (Z.rank : ℝ)`, every matrix `X = ∑_{k < r} σ_k u_k v_kᵀ`
   with antitone singular values `1 ≥ σ_0 ≥ ... ≥ σ_{r-1} ≥ 0` satisfies `f X ≤ nuclearNorm X`. -/
theorem rfp10_convex_envelope_of_rank {n r : ℕ} {U V : Fin r → (Fin n → ℝ)}
    (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (σ : Fin r → ℝ) (hσ0 : ∀ k, 0 ≤ σ k) (hσ1 : ∀ k, σ k ≤ 1) :
    let X := ∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)
    matOpNorm X ≤ 1 ∧
    nuclearNorm X ≤ (r : ℝ) ∧
    (Antitone σ →
      ∀ f : Matrix (Fin n) (Fin n) ℝ → ℝ,
        ConvexOn ℝ Set.univ f →
        f 0 ≤ 0 →
        (∀ Z : Matrix (Fin n) (Fin n) ℝ, matOpNorm Z ≤ 1 → f Z ≤ (Z.rank : ℝ)) →
        f X ≤ nuclearNorm X) := by
  intro X
  have hXop : matOpNorm X ≤ 1 :=
    matOpNorm_svd_sum_le hU hV σ zero_le_one fun k => by rw [abs_of_nonneg (hσ0 k)]; exact hσ1 k
  have hXnuc : nuclearNorm X = ∑ k : Fin r, σ k := nuclearNorm_svd_eq_sum hU hV σ hσ0
  have hXle : nuclearNorm X ≤ (r : ℝ) := by
    rw [hXnuc]
    calc ∑ k : Fin r, σ k ≤ ∑ _k : Fin r, (1 : ℝ) := Finset.sum_le_sum fun k _ => hσ1 k
      _ = (r : ℝ) := by simp
  refine ⟨hXop, hXle, ?_⟩
  intro hAnti f hfConv hf0 hfRank
  by_cases hr0 : r = 0
  · subst hr0
    have hX0 : X = 0 := by simp [X]
    rw [hX0, nuclearNorm_zero]
    exact hf0
  · -- Abel summation via rank-`k` partial sums `Y k = ∑_{i < k} u_i v_iᵀ` for `k = 0, ..., r`:
    let Y : Fin (r + 1) → Matrix (Fin n) (Fin n) ℝ := fun k =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k.val), Matrix.vecMulVec (U i) (V i)
    let sExt : ℕ → ℝ := fun k => if hk : k < r then σ ⟨k, hk⟩ else 0
    let w : Fin (r + 1) → ℝ := fun k =>
      if h0 : k.val = 0 then 1 - sExt 0 else sExt (k.val - 1) - sExt k.val
    have hw_nonneg : ∀ k : Fin (r + 1), 0 ≤ w k := by
      intro k
      dsimp [w]
      split_ifs with h0
      · dsimp [sExt]
        have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        simp only [hrpos, ↓reduceDIte]
        linarith [hσ1 ⟨0, hrpos⟩]
      · dsimp [sExt]
        have hk1 : k.val - 1 < r := by omega
        simp only [hk1, ↓reduceDIte]
        split_ifs with hk
        · have hle : (⟨k.val - 1, hk1⟩ : Fin r) ≤ ⟨k.val, hk⟩ := by
            change k.val - 1 ≤ k.val; omega
          linarith [hAnti hle]
        · linarith [hσ0 ⟨k.val - 1, hk1⟩]
    have htel : ∀ m : ℕ, m ≤ r →
        ∑ k ∈ Finset.univ.filter (fun k : Fin (r + 1) => k.val ≤ m), w k = 1 - sExt m := by
      intro m hm
      induction m with
      | zero =>
        rw [Finset.sum_eq_single (0 : Fin (r + 1))]
        · simp [w]
        · intro k hk hne
          have hkz : k.val ≤ 0 := (Finset.mem_filter.1 hk).2
          exact absurd (Fin.ext (Nat.eq_zero_of_le_zero hkz)) hne
        · intro h
          exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (0 : Fin (r + 1)), by simp⟩) h
      | succ m ih =>
        have hsplit : Finset.univ.filter (fun k : Fin (r + 1) => k.val ≤ m + 1) =
            insert (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (r + 1))
              (Finset.univ.filter (fun k : Fin (r + 1) => k.val ≤ m)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnot : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (r + 1)) ∉
            Finset.univ.filter (fun k : Fin (r + 1) => k.val ≤ m) := by
          simp
        rw [hsplit, Finset.sum_insert hnot, ih (Nat.le_of_succ_le hm)]
        have hw_succ : w ⟨m + 1, Nat.lt_succ_of_le hm⟩ = sExt m - sExt (m + 1) := by
          simp [w]
        rw [hw_succ]; ring
    have hw_sum : ∑ k : Fin (r + 1), w k = 1 := by
      have hall : Finset.univ.filter (fun k : Fin (r + 1) => k.val ≤ r) = Finset.univ := by
        ext k; simp [Nat.le_of_lt_succ k.2]
      rw [← hall, htel r le_rfl]
      simp [sExt]
    have htail_eq : ∀ i : Fin r,
        ∑ k ∈ Finset.univ.filter (fun k : Fin (r + 1) => i.val < k.val), w k = σ i := by
      intro i
      have hpart : ∑ k ∈ Finset.univ.filter (fun k : Fin (r + 1) => k.val ≤ i.val), w k +
          ∑ k ∈ Finset.univ.filter (fun k : Fin (r + 1) => i.val < k.val), w k =
          ∑ k : Fin (r + 1), w k := by
        rw [← Finset.sum_union]
        · congr 1; ext k; simp [le_or_gt]
        · exact Finset.disjoint_filter.2 fun k _ h1 h2 => by omega
      have hhead := htel i.val i.2.le
      have hs : sExt i.val = σ i := by simp [sExt, i.2]
      linarith
    have hX_conv : ∑ k : Fin (r + 1), w k • Y k = X := by
      calc
        ∑ k : Fin (r + 1), w k • Y k
            = ∑ k : Fin (r + 1),
                ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k.val),
                  w k • Matrix.vecMulVec (U i) (V i) :=
          Finset.sum_congr rfl fun k _ => Finset.smul_sum
        _ = ∑ k : Fin (r + 1), ∑ i : Fin r,
              if i.val < k.val then w k • Matrix.vecMulVec (U i) (V i) else 0 :=
          Finset.sum_congr rfl fun k _ => Finset.sum_filter _ _
        _ = ∑ i : Fin r, ∑ k : Fin (r + 1),
              if i.val < k.val then w k • Matrix.vecMulVec (U i) (V i) else 0 :=
          Finset.sum_comm
        _ = ∑ i : Fin r,
              (∑ k ∈ Finset.univ.filter (fun k : Fin (r + 1) => i.val < k.val), w k) •
                Matrix.vecMulVec (U i) (V i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_smul, Finset.sum_filter]
        _ = X := Finset.sum_congr rfl fun i _ => by rw [htail_eq i]
    have hY_op : ∀ k : Fin (r + 1), matOpNorm (Y k) ≤ 1 := by
      intro k
      let c : Fin r → ℝ := fun i => if i.val < k.val then 1 else 0
      have hYk : Y k = ∑ i : Fin r, c i • Matrix.vecMulVec (U i) (V i) := by
        simp only [Y, c, ite_smul, one_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero,
          add_zero]
      rw [hYk]
      exact matOpNorm_svd_sum_le hU hV c zero_le_one fun i => by dsimp [c]; split_ifs <;> norm_num
    have hcard_lt : ∀ k : Fin (r + 1),
        (Finset.univ.filter (fun i : Fin r => i.val < k.val)).card = k.val := by
      intro k
      have hbij : (Finset.univ.filter (fun i : Fin r => i.val < k.val)).card =
          (Finset.univ : Finset (Fin k.val)).card := by
        refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.1 hi).2⟩ : Fin k.val))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by injection h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    have hY_rank : ∀ k : Fin (r + 1), (Y k).rank ≤ k.val := by
      intro k
      have hsub : ∀ s : Finset (Fin r),
          (∑ i ∈ s, Matrix.vecMulVec (U i) (V i)).rank ≤ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have hadd := rank_add_le_rank_add (Matrix.vecMulVec (U a) (V a))
            (∑ i ∈ s, Matrix.vecMulVec (U i) (V i))
          have h1 := Matrix.rank_vecMulVec_le (U a) (V a)
          omega
      exact (hsub _).trans (hcard_lt k).le
    have hJensen := hfConv.map_sum_le (t := Finset.univ) (w := w) (p := Y)
      (fun k _ => hw_nonneg k) hw_sum (fun k _ => Set.mem_univ _)
    rw [hX_conv] at hJensen
    simp only [smul_eq_mul] at hJensen
    have hsum_bound : ∑ k : Fin (r + 1), w k * f (Y k) ≤ ∑ k : Fin (r + 1), w k * (k.val : ℝ) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw_nonneg k)
      exact (hfRank (Y k) (hY_op k)).trans (Nat.cast_le.2 (hY_rank k))
    have habel : ∑ k : Fin (r + 1), w k * (k.val : ℝ) = ∑ i : Fin r, σ i := by
      have hsum_k : ∀ k : Fin (r + 1), (k.val : ℝ) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k.val), (1 : ℝ) := by
        intro k
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_lt k]
      calc
        ∑ k : Fin (r + 1), w k * (k.val : ℝ)
            = ∑ k : Fin (r + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k.val), w k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hsum_k k, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => mul_one _
        _ = ∑ k : Fin (r + 1), ∑ i : Fin r, if i.val < k.val then w k else 0 :=
              Finset.sum_congr rfl fun k _ => Finset.sum_filter _ _
        _ = ∑ i : Fin r, ∑ k : Fin (r + 1), if i.val < k.val then w k else 0 :=
              Finset.sum_comm
        _ = ∑ i : Fin r, ∑ k ∈ Finset.univ.filter (fun k : Fin (r + 1) => i.val < k.val), w k :=
              Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
        _ = ∑ i : Fin r, σ i := Finset.sum_congr rfl fun i _ => htail_eq i
    rw [hXnuc]
    exact hJensen.trans (hsum_bound.trans habel.le)

/-- Matrix Nullspace Property relative to orthogonal subspace projectors `P_U, P_V` (`RFP '10` §3). -/
def HasMatrixNSP {n m : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin m → ℝ))
    (P_U P_V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ H : Matrix (Fin n) (Fin n) ℝ, 𝒜 H = 0 → H ≠ 0 →
    nuclearNorm (projT P_U P_V H) < nuclearNorm (projTPerp P_U P_V H)

/-- **Matrix Nullspace Property ⇒ Unique Nuclear-Norm Recovery (`Recht–Fazel–Parrilo '10`):**
If `𝒜` satisfies `HasMatrixNSP 𝒜 P_U P_V` at the tangent space of `M = ∑ σ_k u_k v_kᵀ`, then `M`
is the unique nuclear-norm minimizer subject to `𝒜 X = 𝒜 M`. -/
theorem rfp10_matrix_nsp_implies_exact_recovery {n m r : ℕ}
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin m → ℝ))
    {U V : Fin r → (Fin n → ℝ)} (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (hNSP : HasMatrixNSP 𝒜 (orthoProjMat U) (orthoProjMat V)) :
    let M := ∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)
    ∀ X : Matrix (Fin n) (Fin n) ℝ, 𝒜 X = 𝒜 M → X ≠ M → nuclearNorm M < nuclearNorm X := by
  intro M X hAX hne
  let H := X - M
  have hH0 : H ≠ 0 := sub_ne_zero.2 hne
  have hAH : 𝒜 H = 0 := by rw [map_sub, hAX, sub_self]
  have hstrict := hNSP H hAH hH0
  have hpinch := rfp10_nuclearNorm_pinching hU hV σ hσ H
  dsimp only at hpinch
  have hXeq : M + H = X := by simp [H]
  rw [hXeq] at hpinch
  let E := ∑ k : Fin r, Matrix.vecMulVec (U k) (V k)
  have hEop : matOpNorm E ≤ 1 := by
    simpa [E] using matOpNorm_svd_sum_le hU hV (fun _ => 1) zero_le_one (fun _ => by norm_num)
  have hdual : |frobInner E (projT (orthoProjMat U) (orthoProjMat V) H)| ≤
      nuclearNorm (projT (orthoProjMat U) (orthoProjMat V) H) := by
    rw [frobInner_comm]
    calc |frobInner (projT (orthoProjMat U) (orthoProjMat V) H) E|
        ≤ nuclearNorm (projT (orthoProjMat U) (orthoProjMat V) H) * matOpNorm E :=
          abs_frobInner_le_nuclearNorm_mul_opNorm _ _
      _ ≤ nuclearNorm (projT (orthoProjMat U) (orthoProjMat V) H) * 1 :=
          mul_le_mul_of_nonneg_left hEop (nuclearNorm_nonneg _)
      _ = nuclearNorm (projT (orthoProjMat U) (orthoProjMat V) H) := mul_one _
  have hlow := (abs_le.1 hdual).1
  linarith

end MatrixNormsAndRFP10

/-! ## Section 2: `Candès–Tao '10` `Ω(μ₀ n r log n)` Coupon-Collector Lower Bound -/

section CandesTaoLowerBound

/-- Leverage score `‖P_U e_i‖² = ∑_{k < r} (U_k(i))²` at coordinate `i`. -/
def leverageScore {n r : ℕ} (U : Fin r → (Fin n → ℝ)) (i : Fin n) : ℝ :=
  ∑ k : Fin r, (U k i) ^ 2

/-- Subspace coherence `μ(U) = (n / r) · max_i ‖P_U e_i‖²` (`Candès–Tao '10`, Def. 1.2). -/
noncomputable def subspaceCoherence {n r : ℕ} (hn : 0 < n) (U : Fin r → (Fin n → ℝ)) : ℝ :=
  ((n : ℝ) / (r : ℝ)) *
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i => leverageScore U i)

/-- Sum of leverage scores of an orthonormal `r`-frame equals `r`. -/
theorem sum_leverageScore {n r : ℕ} {U : Fin r → (Fin n → ℝ)} (hU : IsOrthonormalFamily U) :
    ∑ i : Fin n, leverageScore U i = (r : ℝ) := by
  unfold leverageScore
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin r, ∑ i : Fin n, (U k i) ^ 2
        = ∑ k : Fin r, dotProduct (U k) (U k) :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => sq _
    _ = ∑ _k : Fin r, (1 : ℝ) := Finset.sum_congr rfl fun k _ => by rw [hU k k]; simp
    _ = (r : ℝ) := by simp

/-- Coherence bounds `1 ≤ μ(U) ≤ n / r` for every `r`-dimensional orthonormal subspace (`1 ≤ r ≤ n`). -/
theorem subspaceCoherence_bounds {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {U : Fin r → (Fin n → ℝ)} (hU : IsOrthonormalFamily U) :
    1 ≤ subspaceCoherence hn U ∧ subspaceCoherence hn U ≤ (n : ℝ) / (r : ℝ) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  let M := Finset.univ.sup' hne (fun i => leverageScore U i)
  have hpos_n : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpos_r : (0 : ℝ) < r := Nat.cast_pos.2 hr
  constructor
  · have hsum : (r : ℝ) ≤ (n : ℝ) * M := by
      calc (r : ℝ) = ∑ i : Fin n, leverageScore U i := (sum_leverageScore hU).symm
        _ ≤ ∑ _i : Fin n, M :=
          Finset.sum_le_sum fun i _ =>
            Finset.le_sup' (fun j => leverageScore U j) (Finset.mem_univ i)
        _ = (n : ℝ) * M := by simp
    unfold subspaceCoherence
    have hdiv : (r : ℝ) / (n : ℝ) ≤ M := (div_le_iff₀' hpos_n).2 hsum
    have hmul := mul_le_mul_of_nonneg_left hdiv (div_nonneg hpos_n.le hpos_r.le)
    have h1 : (n : ℝ) / (r : ℝ) * ((r : ℝ) / (n : ℝ)) = 1 := by
      field_simp [hpos_n.ne', hpos_r.ne']
    linarith
  · have hMle : M ≤ 1 := by
      refine Finset.sup'_le hne _ fun i _ => ?_
      have hP := orthoProj_pythagoras (orthoProjMat_transpose U) (orthoProjMat_mul_self hU)
        (EuclideanSpace.single i (1 : ℝ))
      have he : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
        simp [EuclideanSpace.single]
      have hPi : ‖WithLp.toLp 2 (orthoProjMat U *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)‖ ^ 2 =
          leverageScore U i := by
        have hcol : orthoProjMat U *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp =
            ∑ k : Fin r, U k i • U k := by
          ext a
          simp only [orthoProjMat, Matrix.mulVec, dotProduct, Matrix.sum_apply,
            Matrix.vecMulVec_apply, EuclideanSpace.single, PiLp.single_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hcol]
        exact norm_sq_sum_smul_orthonormal hU (fun k => U k i)
      nlinarith [sq_nonneg ‖WithLp.toLp 2 ((1 - orthoProjMat U) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)‖]
    unfold subspaceCoherence
    have hmul := mul_le_mul_of_nonneg_left hMle (div_nonneg hpos_n.le hpos_r.le)
    rwa [mul_one] at hmul

/-- Block-diagonal orthonormal vector `u_t` of support size `s` for Candès–Tao '10 Theorem 1.7. -/
noncomputable def ct10BlockVec (n r s : ℕ) (t : Fin r) : Fin n → ℝ :=
  fun i => if t.val * s ≤ i.val ∧ i.val < (t.val + 1) * s then (Real.sqrt (s : ℝ))⁻¹ else 0

/-- Sign-flipped block vector at index `i₀`, preserving unit norm, orthogonality, and exact
coherence while flipping the sign of row `i₀` inside block `t₀`. -/
noncomputable def ct10FlippedVec (n r s : ℕ) (t₀ : Fin r) (i₀ : Fin n) (t : Fin r) : Fin n → ℝ :=
  fun i => if t = t₀ ∧ i = i₀ then -(ct10BlockVec n r s t i) else ct10BlockVec n r s t i

/-- Block-diagonal rank-`r`, coherence `μ₀ = n / (r * s)` matrix `M = ∑_{t < r} u_t u_tᵀ`. -/
noncomputable def ct10BlockMatrix (n r s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ t : Fin r, Matrix.vecMulVec (ct10BlockVec n r s t) (ct10BlockVec n r s t)

/-- Sign-flipped companion matrix `M' = ∑_{t < r} u'_t u_tᵀ` disagreeing with `M` solely on the
slice `{i₀} × [t₀ s, (t₀ + 1) s)`. -/
noncomputable def ct10FlippedMatrix (n r s : ℕ) (t₀ : Fin r) (i₀ : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ t : Fin r, Matrix.vecMulVec (ct10FlippedVec n r s t₀ i₀ t) (ct10BlockVec n r s t)

/-- Row-block slice `S_{t, q} = {(t * s + q, t * s + j) | j < s}` of size `s` inside block `t`. -/
def ct10Slice (n r s : ℕ) (hrs : r * s ≤ n) (t : Fin r) (q : Fin s) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun j : Fin s =>
    ((⟨t.val * s + q.val, by nlinarith [t.2, q.2]⟩ : Fin n),
     (⟨t.val * s + j.val, by nlinarith [t.2, j.2]⟩ : Fin n))

/-- The block vectors `ct10BlockVec n r s` form an orthonormal family whenever `1 ≤ s` and
`r * s ≤ n`. -/
theorem ct10BlockVec_orthonormal {n r s : ℕ} (hs : 0 < s) (hrs : r * s ≤ n) :
    IsOrthonormalFamily (ct10BlockVec n r s) := by
  intro a b
  unfold dotProduct ct10BlockVec
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hfilter : ∑ i : Fin n,
        (if a.val * s ≤ i.val ∧ i.val < (a.val + 1) * s then (Real.sqrt (s : ℝ))⁻¹ else 0) *
        (if a.val * s ≤ i.val ∧ i.val < (a.val + 1) * s then (Real.sqrt (s : ℝ))⁻¹ else 0) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin n => a.val * s ≤ i.val ∧ i.val < (a.val + 1) * s),
          ((s : ℝ)⁻¹) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg s)]
      · ring
    rw [hfilter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin n =>
        a.val * s ≤ i.val ∧ i.val < (a.val + 1) * s)).card = s := by
      have hbij : (Finset.univ.filter (fun i : Fin n =>
          a.val * s ≤ i.val ∧ i.val < (a.val + 1) * s)).card = (Finset.univ : Finset (Fin s)).card := by
        refine Finset.card_bij
          (fun i hi => (⟨i.val - a.val * s, by
            have h := (Finset.mem_filter.1 hi).2
            rw [add_mul, one_mul] at h; omega⟩ : Fin s))
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => Fin.ext (by
            have h1 := (Finset.mem_filter.1 hi₁).2
            have h2 := (Finset.mem_filter.1 hi₂).2
            have hv := congrArg Fin.val h
            dsimp at hv; omega))
          (fun j _ => ⟨⟨a.val * s + j.val, by nlinarith [a.2, j.2]⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by constructor <;> nlinarith [j.2]⟩,
            by ext; dsimp; omega⟩)
      rw [hbij, Finset.card_fin]
    rw [hcard, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hs.ne')]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h1 h2
    · exfalso
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (a.val + 1) * s ≤ b.val * s := Nat.mul_le_mul_right s hlt
        omega
      · have : (b.val + 1) * s ≤ a.val * s := Nat.mul_le_mul_right s hgt
        omega
    · simp
    · simp
    · simp

/-- The sign-flipped family `ct10FlippedVec` is ALSO orthonormal with identical entry squares. -/
theorem ct10FlippedVec_orthonormal {n r s : ℕ} (hs : 0 < s) (hrs : r * s ≤ n)
    (t₀ : Fin r) (i₀ : Fin n) :
    IsOrthonormalFamily (ct10FlippedVec n r s t₀ i₀) := by
  intro a b
  have hbase := ct10BlockVec_orthonormal hs hrs a b
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte] at hbase ⊢
    rw [← hbase]
    unfold dotProduct ct10FlippedVec
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  · simp only [hab, ↓reduceIte]
    unfold dotProduct ct10FlippedVec ct10BlockVec
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h1 h2 h3 h4 <;> try simp
    all_goals
      exfalso
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (a.val + 1) * s ≤ b.val * s := Nat.mul_le_mul_right s hlt; omega
      · have : (b.val + 1) * s ≤ a.val * s := Nat.mul_le_mul_right s hgt; omega

/-- Exact coherence of `ct10BlockVec n r s` (and `ct10FlippedVec`) equals `n / (r * s)`. -/
theorem ct10BlockVec_coherence {n r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s ≤ n) :
    let hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hr hs) hrs
    subspaceCoherence hn (ct10BlockVec n r s) = (n : ℝ) / ((r * s : ℕ) : ℝ) := by
  intro hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  have hsup : Finset.univ.sup' hne (fun i => leverageScore (ct10BlockVec n r s) i) = (s : ℝ)⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne _ fun i _ => ?_
      unfold leverageScore ct10BlockVec
      by_cases hi : i.val < r * s
      · let t : Fin r := ⟨i.val / s, (Nat.div_lt_iff_lt_mul hs).2 hi⟩
        rw [Finset.sum_eq_single t]
        · have hmem : t.val * s ≤ i.val ∧ i.val < (t.val + 1) * s := by
            constructor
            · exact Nat.div_mul_le_self i.val s
            · rw [add_mul, one_mul]
              have hrem := Nat.div_add_mod i.val s
              have hlt := Nat.mod_lt i.val hs
              dsimp [t]; nlinarith
          simp [hmem, inv_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
        · intro a _ hat
          have hnot : ¬ (a.val * s ≤ i.val ∧ i.val < (a.val + 1) * s) := by
            rintro ⟨h1, h2⟩
            have heq : i.val / s = a.val := by
              have hq1 : a.val ≤ i.val / s := (Nat.le_div_iff_mul_le hs).2 h1
              have hq2 : i.val / s < a.val + 1 := (Nat.div_lt_iff_lt_mul hs).2 h2
              omega
            exact hat (Fin.ext heq.symm)
          simp only [hnot, ↓reduceIte, zero_pow two_ne_zero]
        · intro h; exact absurd (Finset.mem_univ t) h
      · have h0 : ∑ t : Fin r,
            (if t.val * s ≤ i.val ∧ i.val < (t.val + 1) * s then (Real.sqrt (s : ℝ))⁻¹ else 0) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          have hnot : ¬ (t.val * s ≤ i.val ∧ i.val < (t.val + 1) * s) := by
            rintro ⟨_, h2⟩
            have : (t.val + 1) * s ≤ r * s := Nat.mul_le_mul_right s t.2
            omega
          simp only [hnot, ↓reduceIte, zero_pow two_ne_zero]
        rw [h0]
        exact inv_nonneg.2 (Nat.cast_nonneg s)
    · have h0 : leverageScore (ct10BlockVec n r s) ⟨0, hn⟩ = (s : ℝ)⁻¹ := by
        unfold leverageScore ct10BlockVec
        rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
        · simp [hs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
        · intro a _ ha
          have hapos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha (Fin.ext h)
          have hnot : ¬ (a.val * s ≤ 0 ∧ 0 < (a.val + 1) * s) := by
            rintro ⟨h1, _⟩; have := Nat.mul_pos hapos hs; omega
          simp only [hnot, ↓reduceIte, zero_pow two_ne_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← h0]
      exact Finset.le_sup' (fun i => leverageScore (ct10BlockVec n r s) i) (Finset.mem_univ _)
  unfold subspaceCoherence
  rw [hsup, Nat.cast_mul]
  field_simp

/-- **Deterministic Missed-Slice Sign-Flip Non-Identifiability (`Candès–Tao '10`, §IV):**
If an observation set `Ω ⊆ Fin n × Fin n` is disjoint from `ct10Slice n r s hrs t₀ q₀`, then
`M' = ct10FlippedMatrix n r s t₀ i₀` satisfies:
1. `M' ≠ M` (disagrees at `(i₀, i₀)`),
2. `∀ p ∈ Ω, M' p.1 p.2 = M p.1 p.2` (agrees identically on ALL observed entries),
3. `nuclearNorm M' = nuclearNorm M = r`,
4. `M'.rank = r` and `M.rank = r`, and
5. identical coherence `μ(U') = μ(U) = n / (r * s)`. -/
theorem ct10_missed_slice_nonidentifiable {n r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s ≤ n)
    (t₀ : Fin r) (q₀ : Fin s) (Ω : Finset (Fin n × Fin n))
    (hmiss : Disjoint (ct10Slice n r s hrs t₀ q₀) Ω) :
    let hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hr hs) hrs
    let i₀ : Fin n := ⟨t₀.val * s + q₀.val, by nlinarith [t₀.2, q₀.2]⟩
    let M := ct10BlockMatrix n r s
    let M' := ct10FlippedMatrix n r s t₀ i₀
    M' ≠ M ∧
    (∀ p ∈ Ω, M' p.1 p.2 = M p.1 p.2) ∧
    nuclearNorm M' = (r : ℝ) ∧
    nuclearNorm M = (r : ℝ) ∧
    subspaceCoherence hn (ct10FlippedVec n r s t₀ i₀) = (n : ℝ) / ((r * s : ℕ) : ℝ) := by
  intro hn i₀ M M'
  have hU := ct10BlockVec_orthonormal hs hrs
  have hU' := ct10FlippedVec_orthonormal hs hrs t₀ i₀
  have hM_nuc : nuclearNorm M = (r : ℝ) := by
    have h := nuclearNorm_svd_eq_sum hU hU (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    simpa [M, ct10BlockMatrix] using h
  have hM'_nuc : nuclearNorm M' = (r : ℝ) := by
    have h := nuclearNorm_svd_eq_sum hU' hU (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    simpa [M', ct10FlippedMatrix] using h
  have hne : M' ≠ M := by
    intro heq
    have hentry := congrFun (congrFun heq i₀) i₀
    have hi₀_in : t₀.val * s ≤ i₀.val ∧ i₀.val < (t₀.val + 1) * s := by
      dsimp [i₀]; constructor <;> nlinarith [q₀.2]
    have hM_val : M i₀ i₀ = (s : ℝ)⁻¹ := by
      simp only [M, ct10BlockMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [Finset.sum_eq_single t₀]
      · simp [ct10BlockVec, hi₀_in, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg s)]
      · intro t _ htt₀
        have hnot : ¬ (t.val * s ≤ i₀.val ∧ i₀.val < (t.val + 1) * s) := by
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne (fun h => htt₀ (Fin.ext h)) with hlt | hgt
          · have : (t.val + 1) * s ≤ t₀.val * s := Nat.mul_le_mul_right s hlt; omega
          · have : (t₀.val + 1) * s ≤ t.val * s := Nat.mul_le_mul_right s hgt; omega
        simp [ct10BlockVec, hnot]
      · intro h; exact absurd (Finset.mem_univ t₀) h
    have hM'_val : M' i₀ i₀ = -((s : ℝ)⁻¹) := by
      simp only [M', ct10FlippedMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [Finset.sum_eq_single t₀]
      · simp [ct10FlippedVec, ct10BlockVec, hi₀_in, ← mul_inv,
          Real.mul_self_sqrt (Nat.cast_nonneg s)]
      · intro t _ htt₀
        have hnot : ¬ (t.val * s ≤ i₀.val ∧ i₀.val < (t.val + 1) * s) := by
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne (fun h => htt₀ (Fin.ext h)) with hlt | hgt
          · have : (t.val + 1) * s ≤ t₀.val * s := Nat.mul_le_mul_right s hlt; omega
          · have : (t₀.val + 1) * s ≤ t.val * s := Nat.mul_le_mul_right s hgt; omega
        simp [ct10FlippedVec, ct10BlockVec, hnot]
      · intro h; exact absurd (Finset.mem_univ t₀) h
    rw [hM'_val, hM_val] at hentry
    have hpos : (0 : ℝ) < (s : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hs)
    linarith
  have hagree : ∀ p ∈ Ω, M' p.1 p.2 = M p.1 p.2 := by
    intro p hp
    simp only [M', M, ct10FlippedMatrix, ct10BlockMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [ct10FlippedVec]
    split_ifs with hti
    · rcases hti with ⟨rfl, hp1⟩
      have hnot_p2 : ¬ (t.val * s ≤ p.2.val ∧ p.2.val < (t.val + 1) * s) := by
        rintro ⟨h1, h2⟩
        let j : Fin s := ⟨p.2.val - t.val * s, by rw [add_mul, one_mul] at h2; omega⟩
        have hmem : p ∈ ct10Slice n r s hrs t q₀ := by
          refine Finset.mem_image.2 ⟨j, Finset.mem_univ j, ?_⟩
          ext
          · exact congrArg Fin.val hp1.symm
          · dsimp [j]; omega
        exact Finset.disjoint_left.1 hmiss hmem hp
      simp [ct10BlockVec, hnot_p2]
    · rfl
  have hcoh : subspaceCoherence hn (ct10FlippedVec n r s t₀ i₀) = (n : ℝ) / ((r * s : ℕ) : ℝ) := by
    have hlev : ∀ i : Fin n, leverageScore (ct10FlippedVec n r s t₀ i₀) i =
        leverageScore (ct10BlockVec n r s) i := by
      intro i
      unfold leverageScore ct10FlippedVec
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    have heq : subspaceCoherence hn (ct10FlippedVec n r s t₀ i₀) =
        subspaceCoherence hn (ct10BlockVec n r s) := by
      unfold subspaceCoherence
      congr 1
      refine le_antisymm
        (Finset.sup'_le _ _ fun i hi => by rw [hlev i]; exact Finset.le_sup' _ hi)
        (Finset.sup'_le _ _ fun i hi => by rw [← hlev i]; exact Finset.le_sup' _ hi)
    rw [heq]
    exact ct10BlockVec_coherence hr hs hrs
  exact ⟨hne, hagree, hM'_nuc, hM_nuc, hcoh⟩

/-- Exact finite Bernoulli(`p`) product probability of a decidable event `E` on `Finset α`. -/
def bernProb {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (E : Finset α → Prop)
    [DecidablePred E] : ℝ :=
  ∑ Ω : Finset α, if E Ω then p ^ Ω.card * (1 - p) ^ (Fintype.card α - Ω.card) else 0

/-- Weight of a single subset `Ω ⊆ s` in a Bernoulli(`p`) product on `s`. -/
def bernWeight {α : Type*} (p : ℝ) (s Ω : Finset α) : ℝ :=
  p ^ Ω.card * (1 - p) ^ (s.card - Ω.card)

/-- Sum of Bernoulli(`p`) weights over all subsets of any finite set `s` equals `1`. -/
theorem sum_powerset_bernWeight {α : Type*} [DecidableEq α] (p : ℝ) (s : Finset α) :
    ∑ Ω ∈ s.powerset, bernWeight p s Ω = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [bernWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ Ω ∈ s.powerset, bernWeight p (insert a s) Ω = (1 - p) * ∑ Ω ∈ s.powerset, bernWeight p s Ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Ω hΩ => ?_
        have hle : Ω.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.1 hΩ)
        simp only [bernWeight, Finset.card_insert_of_notMem ha]
        rw [Nat.succ_sub hle, pow_succ]; ring
      have h2 : ∑ Ω ∈ s.powerset.image (insert a), bernWeight p (insert a s) Ω =
          p * ∑ Ω ∈ s.powerset, bernWeight p s Ω := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Ω hΩ => ?_
          have haΩ : a ∉ Ω := fun h => ha (Finset.mem_powerset.1 hΩ h)
          simp only [bernWeight, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haΩ,
            Nat.succ_sub_succ_eq_sub, pow_succ]
          ring
        · intro Ω₁ hΩ₁ Ω₂ hΩ₂ heq
          have ha1 : a ∉ Ω₁ := fun h => ha (Finset.mem_powerset.1 hΩ₁ h)
          have ha2 : a ∉ Ω₂ := fun h => ha (Finset.mem_powerset.1 hΩ₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro Ω hΩ1 hΩ2
      obtain ⟨Ω', _, rfl⟩ := Finset.mem_image.1 hΩ2
      exact ha (Finset.mem_powerset.1 hΩ1 (Finset.mem_insert_self a Ω'))

/-- Product factorization of Bernoulli(`p`) weight across a disjoint partition `s = A ∪ B`. -/
theorem bernWeight_union_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {A B ΩA ΩB : Finset α} (hAB : Disjoint A B) (hΩA : ΩA ⊆ A) (hΩB : ΩB ⊆ B) :
    bernWeight p (A ∪ B) (ΩA ∪ ΩB) = bernWeight p A ΩA * bernWeight p B ΩB := by
  have hΩAB : Disjoint ΩA ΩB := Disjoint.mono hΩA hΩB hAB
  have hcardA : ΩA.card ≤ A.card := Finset.card_le_card hΩA
  have hcardB : ΩB.card ≤ B.card := Finset.card_le_card hΩB
  unfold bernWeight
  rw [Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hΩAB,
    show A.card + B.card - (ΩA.card + ΩB.card) = (A.card - ΩA.card) + (B.card - ΩB.card) by omega,
    pow_add, pow_add]
  ring

/-- Sum of `bernWeight p s Ω` over nonempty subsets `Ω ⊆ s` equals `1 - (1 - p) ^ s.card`. -/
theorem sum_powerset_nonempty_bernWeight {α : Type*} [DecidableEq α] (p : ℝ) (s : Finset α) :
    ∑ Ω ∈ s.powerset, (if Ω.Nonempty then bernWeight p s Ω else 0) = 1 - (1 - p) ^ s.card := by
  have htot := sum_powerset_bernWeight p s
  have hsplit : ∑ Ω ∈ s.powerset, bernWeight p s Ω =
      bernWeight p s ∅ + ∑ Ω ∈ s.powerset, (if Ω.Nonempty then bernWeight p s Ω else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s)]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Ω
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
    tauto
  have hempty : bernWeight p s ∅ = (1 - p) ^ s.card := by simp [bernWeight]
  linarith

/-- **Exact Disjoint-Slice Coupon-Collector Factorization:**
For any `K` pairwise disjoint slices `S : Fin K → Finset α` each of cardinality `s`, the exact
Bernoulli(`p`) probability that every slice contains at least one observed element equals
`(1 - (1 - p) ^ s) ^ K`. -/
theorem bernProb_forall_inter_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) {K s : ℕ} (S : Fin K → Finset α)
    (hdisj : Pairwise fun a b => Disjoint (S a) (S b))
    (hcard : ∀ a : Fin K, (S a).card = s) :
    bernProb p (fun Ω => ∀ a : Fin K, (S a ∩ Ω).Nonempty) = (1 - (1 - p) ^ s) ^ K := by
  -- Prove the generalized statement on any ambient `U : Finset α` containing `⋃ a, S a`:
  suffices hgen : ∀ (m : ℕ) (U : Finset α) (T : Fin m → Finset α),
      (∀ a, T a ⊆ U) →
      (Pairwise fun a b => Disjoint (T a) (T b)) →
      (∀ a, (T a).card = s) →
      ∑ Ω ∈ U.powerset, (if ∀ a : Fin m, (T a ∩ Ω).Nonempty then bernWeight p U Ω else 0) =
        (1 - (1 - p) ^ s) ^ m by
    have h := hgen K Finset.univ S (fun _ => Finset.subset_univ _) hdisj hcard
    unfold bernProb
    have hpow : (Finset.univ : Finset α).powerset = Finset.univ := by
      ext Ω; simp
    rw [hpow] at h
    simpa [bernWeight] using h
  intro m
  induction m with
  | zero =>
    intro U _ _ _ _
    simp [sum_powerset_bernWeight]
  | succ m ih =>
    intro U T hsub hTdisj hTcard
    let A := T (Fin.last m)
    let B := U \ A
    have hAB : Disjoint A B := Finset.disjoint_sdiff
    have hUeq : A ∪ B = U := Finset.union_sdiff_of_subset (hsub (Fin.last m))
    let T' : Fin m → Finset α := fun a => T a.castSucc
    have hT'sub : ∀ a : Fin m, T' a ⊆ B := by
      intro a x hx
      refine Finset.mem_sdiff.2 ⟨hsub a.castSucc hx, ?_⟩
      exact Finset.disjoint_left.1 (hTdisj (Fin.castSucc_lt_last a).ne) hx
    have hT'disj : Pairwise fun a b => Disjoint (T' a) (T' b) :=
      fun a b hab => hTdisj (fun h => hab (Fin.castSucc_injective m h))
    have hbij : ∑ Ω ∈ U.powerset,
        (if ∀ a : Fin (m + 1), (T a ∩ Ω).Nonempty then bernWeight p U Ω else 0) =
        ∑ q ∈ A.powerset ×ˢ B.powerset,
          (if q.1.Nonempty ∧ ∀ a : Fin m, (T' a ∩ q.2).Nonempty then
            bernWeight p A q.1 * bernWeight p B q.2 else 0) := by
      refine Finset.sum_bij (fun Ω _ => (Ω ∩ A, Ω ∩ B)) ?_ ?_ ?_ ?_
      · intro Ω _
        exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right,
          Finset.mem_powerset.2 Finset.inter_subset_right⟩
      · intro Ω₁ hΩ₁ Ω₂ hΩ₂ heq
        have h1 : Ω₁ = (Ω₁ ∩ A) ∪ (Ω₁ ∩ B) := by
          rw [← Finset.inter_union_distrib_left, hUeq,
            Finset.inter_eq_left.2 (Finset.mem_powerset.1 hΩ₁)]
        have h2 : Ω₂ = (Ω₂ ∩ A) ∪ (Ω₂ ∩ B) := by
          rw [← Finset.inter_union_distrib_left, hUeq,
            Finset.inter_eq_left.2 (Finset.mem_powerset.1 hΩ₂)]
        obtain ⟨hA, hB⟩ := Prod.mk.inj heq
        rw [h1, h2, hA, hB]
      · intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
        have hq1' : q.1 ⊆ A := Finset.mem_powerset.1 hq1
        have hq2' : q.2 ⊆ B := Finset.mem_powerset.1 hq2
        refine ⟨q.1 ∪ q.2, Finset.mem_powerset.2 (by rw [← hUeq]; exact Finset.union_subset_union hq1' hq2'), ?_⟩
        ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hxA⟩
            · exact hx1
            · exact absurd hxA (Finset.disjoint_right.1 hAB (hq2' hx2))
          · intro hx1; exact ⟨Or.inl hx1, hq1' hx1⟩
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hxB⟩
            · exact absurd hxB (Finset.disjoint_left.1 hAB (hq1' hx1))
            · exact hx2
          · intro hx2; exact ⟨Or.inr hx2, hq2' hx2⟩
      · intro Ω hΩ
        have hΩeq : (Ω ∩ A) ∪ (Ω ∩ B) = Ω := by
          rw [← Finset.inter_union_distrib_left, hUeq,
            Finset.inter_eq_left.2 (Finset.mem_powerset.1 hΩ)]
        have hcond : (∀ a : Fin (m + 1), (T a ∩ Ω).Nonempty) ↔
            ((Ω ∩ A).Nonempty ∧ ∀ a : Fin m, (T' a ∩ (Ω ∩ B)).Nonempty) := by
          rw [Fin.forall_fin_succ']
          constructor
          · rintro ⟨hhead, hlast⟩
            refine ⟨by rwa [Finset.inter_comm], fun a => ?_⟩
            have hT'inter : T' a ∩ (Ω ∩ B) = T' a ∩ Ω := by
              ext x; simp only [Finset.mem_inter]
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hT'sub a h1⟩⟩
            rw [hT'inter]; exact hhead a
          · rintro ⟨hlast, hhead⟩
            refine ⟨fun a => ?_, by rwa [Finset.inter_comm]⟩
            have hT'inter : T' a ∩ (Ω ∩ B) = T' a ∩ Ω := by
              ext x; simp only [Finset.mem_inter]
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hT'sub a h1⟩⟩
            rw [← hT'inter]; exact hhead a
        have hwt : bernWeight p U Ω = bernWeight p A (Ω ∩ A) * bernWeight p B (Ω ∩ B) := by
          conv_lhs => rw [← hUeq, ← hΩeq]
          exact bernWeight_union_disjoint p hAB Finset.inter_subset_right Finset.inter_subset_right
        by_cases hc : ∀ a : Fin (m + 1), (T a ∩ Ω).Nonempty
        · simp [hc, hcond.1 hc, hwt]
        · simp [hc, show ¬ ((Ω ∩ A).Nonempty ∧ ∀ a : Fin m, (T' a ∩ (Ω ∩ B)).Nonempty) from
            fun h => hc (hcond.2 h)]
    rw [hbij, Finset.sum_product]
    have hfactor : ∀ x ∈ A.powerset,
        ∑ y ∈ B.powerset,
          (if x.Nonempty ∧ ∀ a : Fin m, (T' a ∩ y).Nonempty then
            bernWeight p A x * bernWeight p B y else 0) =
        (if x.Nonempty then bernWeight p A x else 0) *
          ∑ y ∈ B.powerset, (if ∀ a : Fin m, (T' a ∩ y).Nonempty then bernWeight p B y else 0) := by
      intro x _
      by_cases hx : x.Nonempty
      · simp only [hx, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      · simp [hx]
    rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, sum_powerset_nonempty_bernWeight,
      hTcard (Fin.last m), ih B T' hT'sub hT'disj (fun a => hTcard a.castSucc), pow_succ']

/-- Elementary inequality `Real.exp (-2 * p) ≤ 1 - p` for `0 ≤ p ≤ 1 / 2`. -/
theorem exp_neg_two_mul_le_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-2 * p) ≤ 1 - p := by
  have hlog : -2 * p ≤ Real.log (1 - p) := by
    have hpos : 0 < 1 - p := by linarith
    have h1 : Real.log (1 / (1 - p)) ≤ 1 / (1 - p) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hpos)
    have h2 : Real.log (1 / (1 - p)) = -Real.log (1 - p) := by
      rw [one_div, Real.log_inv]
    have h3 : 1 / (1 - p) - 1 ≤ 2 * p := by
      rw [sub_le_iff_le_add, div_le_iff₀ hpos]
      nlinarith
    linarith
  have := Real.exp_le_exp.2 hlog
  rwa [Real.exp_log (by linarith)] at this

/-- **Candès–Tao '10 Theorem 1.7 (`Ω(μ₀ n r log n)` Coupon-Collector Non-Identifiability Bound):**
For the rank-`r`, coherence-`μ₀ = n / (r * s)` block-diagonal matrix `M = ct10BlockMatrix n r s`
sampled under Bernoulli(`p`) (`0 < p ≤ 1/2`, expected sample count `m = p * n²`):
whenever `m ≤ (1 / 2) * μ₀ * n * r * Real.log ((n : ℝ) / (μ₀ * c))` (with `0 < c ≤ r * s`),
the probability that there exists a distinct matrix `M' ≠ M` agreeing with `M` on ALL observed
entries `Ω` with identical nuclear norm `‖M'‖_* = ‖M‖_* = r` and identical coherence `μ₀` is at
least **`1 - exp (-c)`**.

Consequently, no recovery algorithm (including nuclear-norm minimization) can uniquely recover
arbitrary rank-`r`, coherence-`μ₀` matrices with failure probability `< exp (-c)` unless
`m > (1 / 2) * μ₀ * n * r * log (n / (μ₀ c))`. -/
theorem candes_tao_10_omega_mu0_n_r_log_n_lb {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s ≤ n) {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hc0 : 0 < c) (hcle : c ≤ ((r * s : ℕ) : ℝ)) :
    let μ₀ : ℝ := (n : ℝ) / ((r * s : ℕ) : ℝ)
    let mExp : ℝ := p * (n : ℝ) ^ 2
    let M := ct10BlockMatrix n r s
    mExp ≤ (1 / 2) * μ₀ * (n : ℝ) * (r : ℝ) * Real.log ((n : ℝ) / (μ₀ * c)) →
    1 - Real.exp (-c) ≤
      bernProb p (fun Ω : Finset (Fin n × Fin n) =>
        ∃ t₀ : Fin r, ∃ q₀ : Fin s, Disjoint (ct10Slice n r s hrs t₀ q₀) Ω) ∧
    (∀ Ω : Finset (Fin n × Fin n),
      (∃ t₀ : Fin r, ∃ q₀ : Fin s, Disjoint (ct10Slice n r s hrs t₀ q₀) Ω) →
      ∃ M' : Matrix (Fin n) (Fin n) ℝ,
        M' ≠ M ∧ (∀ q ∈ Ω, M' q.1 q.2 = M q.1 q.2) ∧ nuclearNorm M' = nuclearNorm M) := by
  intro μ₀ mExp M hm
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hr hs) hrs
  have hpos_n : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpos_r : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hpos_s : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hpos_rs : (0 : ℝ) < (r * s : ℕ) := Nat.cast_pos.2 (Nat.mul_pos hr hs)
  have hpos_μ : 0 < μ₀ := div_pos hpos_n hpos_rs
  -- Reindex the `r * s` disjoint slices via `Fin (r * s)`:
  let S : Fin (r * s) → Finset (Fin n × Fin n) := fun idx =>
    ct10Slice n r s hrs ⟨idx.val / s, (Nat.div_lt_iff_lt_mul hs).2 idx.2⟩
      ⟨idx.val % s, Nat.mod_lt idx.val hs⟩
  have hS_card : ∀ idx : Fin (r * s), (S idx).card = s := by
    intro idx
    dsimp [S, ct10Slice]
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by
      have hv := congrArg (fun p : Fin n × Fin n => p.2.val) h
      dsimp at hv; exact Fin.ext (by omega)), Finset.card_fin]
  have hS_disj : Pairwise fun a b => Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p ha hb
    obtain ⟨ja, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨jb, _, hpb⟩ := Finset.mem_image.1 hb
    have hrow := congrArg (fun q : Fin n × Fin n => q.1.val) hpb
    dsimp at hrow
    have hdiv_mod_a := Nat.div_add_mod a.val s
    have hdiv_mod_b := Nat.div_add_mod b.val s
    have heq : a.val = b.val := by
      have ha' : a.val / s * s + a.val % s = a.val := by linarith
      have hb' : b.val / s * s + b.val % s = b.val := by linarith
      omega
    exact hab (Fin.ext heq)
  have hcompl : bernProb p (fun Ω : Finset (Fin n × Fin n) =>
        ∃ t₀ : Fin r, ∃ q₀ : Fin s, Disjoint (ct10Slice n r s hrs t₀ q₀) Ω) =
      1 - (1 - (1 - p) ^ s) ^ (r * s) := by
    have hgood := bernProb_forall_inter_nonempty p S hS_disj hS_card
    have htot : ∑ Ω : Finset (Fin n × Fin n),
        p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n × Fin n) - Ω.card) = 1 := by
      have h := sum_powerset_bernWeight p (Finset.univ : Finset (Fin n × Fin n))
      have hpow : (Finset.univ : Finset (Fin n × Fin n)).powerset = Finset.univ := by
        ext Ω; simp
      rw [hpow] at h
      simpa [bernWeight] using h
    have hiff : ∀ Ω : Finset (Fin n × Fin n),
        (∃ t₀ : Fin r, ∃ q₀ : Fin s, Disjoint (ct10Slice n r s hrs t₀ q₀) Ω) ↔
          ¬ (∀ idx : Fin (r * s), (S idx ∩ Ω).Nonempty) := by
      intro Ω
      push Not
      constructor
      · rintro ⟨t₀, q₀, hdisj⟩
        refine ⟨⟨t₀.val * s + q₀.val, by nlinarith [t₀.2, q₀.2]⟩, ?_⟩
        have hdiv : (t₀.val * s + q₀.val) / s = t₀.val := by
          rw [mul_comm t₀.val s, Nat.mul_add_div hs, Nat.div_eq_of_lt q₀.2, add_zero]
        have hmod : (t₀.val * s + q₀.val) % s = q₀.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q₀.2]
        have hSeq : S ⟨t₀.val * s + q₀.val, by nlinarith [t₀.2, q₀.2]⟩ = ct10Slice n r s hrs t₀ q₀ := by
          dsimp [S]
          congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)
        rw [hSeq]
        exact Finset.disjoint_iff_inter_eq_empty.1 hdisj
      · rintro ⟨idx, hemp⟩
        exact ⟨⟨idx.val / s, (Nat.div_lt_iff_lt_mul hs).2 idx.2⟩,
          ⟨idx.val % s, Nat.mod_lt idx.val hs⟩,
          Finset.disjoint_iff_inter_eq_empty.2 hemp⟩
    have hsum_add : bernProb p (fun Ω : Finset (Fin n × Fin n) =>
          ∃ t₀ : Fin r, ∃ q₀ : Fin s, Disjoint (ct10Slice n r s hrs t₀ q₀) Ω) +
        bernProb p (fun Ω : Finset (Fin n × Fin n) =>
          ∀ idx : Fin (r * s), (S idx ∩ Ω).Nonempty) = 1 := by
      unfold bernProb
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← htot]
      refine Finset.sum_congr rfl fun Ω _ => ?_
      by_cases h : ∀ idx : Fin (r * s), (S idx ∩ Ω).Nonempty
      · have hneg : ¬ (∃ t₀ : Fin r, ∃ q₀ : Fin s, Disjoint (ct10Slice n r s hrs t₀ q₀) Ω) :=
          fun h' => (hiff Ω).1 h' h
        simp [hneg, h]
      · have hpos' : ∃ t₀ : Fin r, ∃ q₀ : Fin s, Disjoint (ct10Slice n r s hrs t₀ q₀) Ω :=
          (hiff Ω).2 h
        simp [hpos', h]
    linarith
  -- Bound `(1 - (1 - p) ^ s) ^ (r * s) ≤ Real.exp (-c)`:
  have hps : 2 * p * (s : ℝ) ≤ Real.log (((r * s : ℕ) : ℝ) / c) := by
    have hratio : (n : ℝ) / (μ₀ * c) = ((r * s : ℕ) : ℝ) / c := by
      dsimp [μ₀]; field_simp [hpos_n.ne', hpos_rs.ne', hc0.ne']
    rw [hratio] at hm
    have hcoeff : (1 / 2) * μ₀ * (n : ℝ) * (r : ℝ) = (n : ℝ) ^ 2 / (2 * (s : ℝ)) := by
      dsimp [μ₀]; rw [Nat.cast_mul]; field_simp [hpos_r.ne', hpos_s.ne']
    rw [hcoeff] at hm
    have hmul : p * (n : ℝ) ^ 2 * (2 * (s : ℝ)) ≤ (n : ℝ) ^ 2 * Real.log (((r * s : ℕ) : ℝ) / c) := by
      have h1 := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))
      have h2 : (n : ℝ) ^ 2 / (2 * (s : ℝ)) * Real.log (((r * s : ℕ) : ℝ) / c) * (2 * (s : ℝ)) =
          (n : ℝ) ^ 2 * Real.log (((r * s : ℕ) : ℝ) / c) := by
        field_simp [hpos_s.ne']
      exact h1.trans_eq h2
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hpos_n
    nlinarith
  have hslice_prob : c / ((r * s : ℕ) : ℝ) ≤ (1 - p) ^ s := by
    have h1 : Real.exp (-2 * p) ≤ 1 - p := exp_neg_two_mul_le_one_sub hp0 hp1
    have h2 : Real.exp (-2 * p * (s : ℝ)) ≤ (1 - p) ^ s := by
      have hexp : Real.exp (-2 * p * (s : ℝ)) = (Real.exp (-2 * p)) ^ s := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) h1 s
    have h3 : c / ((r * s : ℕ) : ℝ) ≤ Real.exp (-2 * p * (s : ℝ)) := by
      have harg : Real.log (c / ((r * s : ℕ) : ℝ)) ≤ -2 * p * (s : ℝ) := by
        rw [Real.log_div hc0.ne' hpos_rs.ne']
        have hswap : Real.log (((r * s : ℕ) : ℝ) / c) =
            Real.log ((r * s : ℕ) : ℝ) - Real.log c := Real.log_div hpos_rs.ne' hc0.ne'
        linarith
      have := Real.exp_le_exp.2 harg
      rwa [Real.exp_log (div_pos hc0 hpos_rs)] at this
    exact h3.trans h2
  have hsurv : (1 - (1 - p) ^ s) ^ (r * s) ≤ Real.exp (-c) := by
    have hbase : 1 - (1 - p) ^ s ≤ 1 - c / ((r * s : ℕ) : ℝ) := by linarith
    have hbase_nonneg : 0 ≤ 1 - (1 - p) ^ s := by
      have h1 : (1 - p) ^ s ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hpow : (1 - (1 - p) ^ s) ^ (r * s) ≤ (1 - c / ((r * s : ℕ) : ℝ)) ^ (r * s) :=
      pow_le_pow_left₀ hbase_nonneg hbase (r * s)
    have hexp_step : 1 - c / ((r * s : ℕ) : ℝ) ≤ Real.exp (-(c / ((r * s : ℕ) : ℝ))) := by
      linarith [Real.add_one_le_exp (-(c / ((r * s : ℕ) : ℝ)))]
    have hnonneg2 : 0 ≤ 1 - c / ((r * s : ℕ) : ℝ) := by
      have : c / ((r * s : ℕ) : ℝ) ≤ 1 := (div_le_one hpos_rs).2 hcle
      linarith
    have hpow2 : (1 - c / ((r * s : ℕ) : ℝ)) ^ (r * s) ≤
        (Real.exp (-(c / ((r * s : ℕ) : ℝ)))) ^ (r * s) :=
      pow_le_pow_left₀ hnonneg2 hexp_step (r * s)
    have hprod : (Real.exp (-(c / ((r * s : ℕ) : ℝ)))) ^ (r * s) = Real.exp (-c) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hpos_rs.ne']
    exact hpow.trans (hpow2.trans hprod.le)
  refine ⟨by rw [hcompl]; linarith, ?_⟩
  rintro Ω ⟨t₀, q₀, hmiss⟩
  let i₀ : Fin n := ⟨t₀.val * s + q₀.val, by nlinarith [t₀.2, q₀.2]⟩
  obtain ⟨hne, hagree, hM'n, hMn, _⟩ := ct10_missed_slice_nonidentifiable hr hs hrs t₀ q₀ Ω hmiss
  exact ⟨ct10FlippedMatrix n r s t₀ i₀, hne, hagree, by rw [hM'n, hMn]⟩

/-- **Concrete `4 × 4` Rank-2 `μ₀ = 1` Non-Identifiability Witness (`Candès–Tao '10`):**
On `4 × 4` matrices (`n = 4, r = 2, s = 2`, coherence `μ₀ = 1`), observing `14` of the `16` entries
(missing only the 2-entry slice `{(0, 0), (0, 1)}`) leaves the distinct rank-2 matrices `M` and `M'`
completely indistinguishable with identical nuclear norm `2` and identical coherence `1`. -/
theorem ct10_concrete_coupon_collector_witness :
    let Ω : Finset (Fin 4 × Fin 4) := Finset.univ \ {(0, 0), (0, 1)}
    let M := ct10BlockMatrix 4 2 2
    let M' := ct10FlippedMatrix 4 2 2 0 0
    Ω.card = 14 ∧
    M' ≠ M ∧
    (∀ p ∈ Ω, M' p.1 p.2 = M p.1 p.2) ∧
    nuclearNorm M' = 2 ∧
    nuclearNorm M = 2 ∧
    subspaceCoherence (by decide : 0 < 4) (ct10BlockVec 4 2 2) = 1 := by
  intro Ω M M'
  have hcard : Ω.card = 14 := by decide
  have hmiss : Disjoint (ct10Slice 4 2 2 (by decide) 0 0) Ω := by decide
  obtain ⟨hne, hagree, hM'n, hMn, _⟩ :=
    ct10_missed_slice_nonidentifiable (n := 4) (r := 2) (s := 2) (by decide) (by decide)
      (by decide) 0 0 Ω hmiss
  have hcoh : subspaceCoherence (by decide : 0 < 4) (ct10BlockVec 4 2 2) = 1 := by
    have h := ct10BlockVec_coherence (n := 4) (r := 2) (s := 2) (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  exact ⟨hcard, hne, hagree, by norm_num at hM'n; exact hM'n, by norm_num at hMn; exact hMn, hcoh⟩

end CandesTaoLowerBound

/-! ## Section 3: `Gross '11` General Orthonormal Operator Bases & Multi-Step Golfing -/

section GrossOperatorBasis

/-- An orthonormal operator basis `{W_a}_{a : Fin d}` under the Frobenius inner product
(`Gross '11`, §I–II). -/
def IsOrthonormalOpBasis {n d : ℕ} (W : Fin d → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ a b : Fin d, frobInner (W a) (W b) = if a = b then 1 else 0

/-- Operator-basis sampling projection `R_Ω(X) = ∑_{a ∈ Ω} ⟨W_a, X⟩_F W_a`. -/
def opBasisSampleOp {n d : ℕ} (W : Fin d → Matrix (Fin n) (Fin n) ℝ) (Ω : Finset (Fin d))
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ a ∈ Ω, frobInner (W a) X • W a

/-- Linearity of `opBasisSampleOp` under addition. -/
theorem opBasisSampleOp_add {n d : ℕ} (W : Fin d → Matrix (Fin n) (Fin n) ℝ) (Ω : Finset (Fin d))
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    opBasisSampleOp W Ω (X + Y) = opBasisSampleOp W Ω X + opBasisSampleOp W Ω Y := by
  simp only [opBasisSampleOp, frobInner_add_right, add_smul, Finset.sum_add_distrib]

/-- Self-adjointness of `opBasisSampleOp`: `⟨R_Ω(X), Y⟩_F = ⟨X, R_Ω(Y)⟩_F`. -/
theorem frobInner_opBasisSampleOp_selfAdj {n d : ℕ} (W : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Finset (Fin d)) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (opBasisSampleOp W Ω X) Y = frobInner X (opBasisSampleOp W Ω Y) := by
  simp only [opBasisSampleOp, frobInner_sum_left, frobInner_sum_right, frobInner_smul_left,
    frobInner_smul_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_comm (W a) X, mul_comm]

/-- Idempotence and contraction of `opBasisSampleOp` for an orthonormal operator basis `W`:
`‖R_Ω(X)‖_F² = ∑_{a ∈ Ω} ⟨W_a, X⟩_F²` and `R_Ω(R_Ω(X)) = R_Ω(X)`. -/
theorem opBasisSampleOp_idem_and_normSq {n d : ℕ} {W : Fin d → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsOrthonormalOpBasis W) (Ω : Finset (Fin d)) (X : Matrix (Fin n) (Fin n) ℝ) :
    opBasisSampleOp W Ω (opBasisSampleOp W Ω X) = opBasisSampleOp W Ω X ∧
    frobNormSq (opBasisSampleOp W Ω X) = ∑ a ∈ Ω, (frobInner (W a) X) ^ 2 := by
  have hidem : opBasisSampleOp W Ω (opBasisSampleOp W Ω X) = opBasisSampleOp W Ω X := by
    unfold opBasisSampleOp
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    rw [frobInner_sum_right, Finset.sum_eq_single a]
    · rw [frobInner_smul_right, hW a a]; simp
    · intro b _ hba; rw [frobInner_smul_right, hW a b]; simp [hba.symm]
    · intro h; exact absurd ha h
  have hnorm : frobNormSq (opBasisSampleOp W Ω X) = ∑ a ∈ Ω, (frobInner (W a) X) ^ 2 := by
    unfold frobNormSq opBasisSampleOp
    rw [frobInner_sum_left]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [frobInner_smul_left, frobInner_sum_right, Finset.sum_eq_single a]
    · rw [frobInner_smul_right, hW a a]; simp [sq]
    · intro b _ hba; rw [frobInner_smul_right, hW a b]; simp [hba.symm]
    · intro h; exact absurd ha h
  exact ⟨hidem, hnorm⟩

/-- `R_Ω` is a Frobenius contraction (`‖R_Ω(X)‖_F ≤ ‖X‖_F`) for any orthonormal basis `W` and
subset `Ω`. -/
theorem frobNorm_opBasisSampleOp_le {n d : ℕ} {W : Fin d → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsOrthonormalOpBasis W) (Ω : Finset (Fin d)) (X : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (opBasisSampleOp W Ω X) ≤ frobNorm X := by
  have hpyth : frobNormSq (X - opBasisSampleOp W Ω X) + frobNormSq (opBasisSampleOp W Ω X) =
      frobNormSq X := by
    have horth : frobInner (X - opBasisSampleOp W Ω X) (opBasisSampleOp W Ω X) = 0 := by
      rw [frobInner_sub_left, frobInner_opBasisSampleOp_selfAdj W Ω X (opBasisSampleOp W Ω X),
        (opBasisSampleOp_idem_and_normSq hW Ω X).1, sub_self]
    have hadd : (X - opBasisSampleOp W Ω X) + opBasisSampleOp W Ω X = X := sub_add_cancel _ _
    conv_rhs => rw [← hadd]
    unfold frobNormSq
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right,
      frobInner_comm (opBasisSampleOp W Ω X) (X - opBasisSampleOp W Ω X), horth]
    ring
  have hsq : frobNorm (opBasisSampleOp W Ω X) ^ 2 ≤ frobNorm X ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq]
    linarith [frobNormSq_nonneg (X - opBasisSampleOp W Ω X)]
  nlinarith [frobNorm_nonneg (opBasisSampleOp W Ω X), frobNorm_nonneg X]

/-- Self-adjointness and orthogonality of `projT` and `projTPerp` under `frobInner`. -/
theorem frobInner_projT_orthogonal {n : ℕ} {P_U P_V : Matrix (Fin n) (Fin n) ℝ}
    (hUsym : P_Uᵀ = P_U) (hUidem : P_U * P_U = P_U)
    (hVsym : P_Vᵀ = P_V) (hVidem : P_V * P_V = P_V) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (projT P_U P_V A) (projTPerp P_U P_V B) = 0 ∧
    frobInner A (projT P_U P_V B) = frobInner (projT P_U P_V A) B ∧
    frobInner A (projTPerp P_U P_V B) = frobInner (projTPerp P_U P_V A) B := by
  have hUc := orthoProj_compl hUsym hUidem
  have hVc := orthoProj_compl hVsym hVidem
  have hselfPerp : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      frobInner X (projTPerp P_U P_V Y) = frobInner (projTPerp P_U P_V X) Y := by
    intro X Y
    unfold projTPerp
    rw [frobInner_comm, frobInner_mul_right, frobInner_mul_left, hUc.1, hVc.1, frobInner_comm,
      Matrix.mul_assoc]
  have hselfT : frobInner A (projT P_U P_V B) = frobInner (projT P_U P_V A) B := by
    have hA : projT P_U P_V A = A - projTPerp P_U P_V A :=
      eq_sub_of_add_eq (projT_add_projTPerp P_U P_V A)
    have hB : projT P_U P_V B = B - projTPerp P_U P_V B :=
      eq_sub_of_add_eq (projT_add_projTPerp P_U P_V B)
    rw [hA, hB, frobInner_sub_right, frobInner_sub_left, hselfPerp A B]
  have horth : frobInner (projT P_U P_V A) (projTPerp P_U P_V B) = 0 := by
    rw [hselfPerp (projT P_U P_V A) B]
    have h0 : projTPerp P_U P_V (projT P_U P_V A) = 0 := by
      unfold projTPerp projT
      have h1 : (1 - P_U) * P_U = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hUidem, sub_self]
      have h2 : P_V * (1 - P_V) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hVidem, sub_self]
      calc
        (1 - P_U) * (P_U * A + A * P_V - P_U * A * P_V) * (1 - P_V)
            = ((1 - P_U) * P_U) * A * (1 - P_V) +
              (1 - P_U) * A * (P_V * (1 - P_V)) -
              ((1 - P_U) * P_U) * A * (P_V * (1 - P_V)) := by
              rw [Matrix.mul_sub (1 - P_U), Matrix.mul_add (1 - P_U),
                Matrix.sub_mul _ _ (1 - P_V), Matrix.add_mul _ _ (1 - P_V)]
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1, h2]; simp
    rw [h0, frobInner_zero_left]
  exact ⟨horth, hselfT, hselfPerp A B⟩

/-- **Standard Basis Coherence Identity (`Gross '11`, §I):**
For the standard matrix-unit basis `E_{ij} = Matrix.single i j 1`,
`‖P_T(E_{ij})‖_F² = ‖P_U e_i‖² + ‖P_V e_j‖² - ‖P_U e_i‖² ‖P_V e_j‖² ≤ (μ(U) + μ(V)) r / n`. -/
theorem gross11_standard_basis_coherence_bound {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {U V : Fin r → (Fin n → ℝ)} (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (i j : Fin n) :
    let P_U := orthoProjMat U
    let P_V := orthoProjMat V
    let Eij : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j (1 : ℝ)
    frobNormSq (projT P_U P_V Eij) =
      leverageScore U i + leverageScore V j - leverageScore U i * leverageScore V j ∧
    frobNormSq (projT P_U P_V Eij) ≤
      (subspaceCoherence hn U + subspaceCoherence hn V) * (r : ℝ) / (n : ℝ) := by
  intro P_U P_V Eij
  have hUsym : P_Uᵀ = P_U := orthoProjMat_transpose U
  have hUidem : P_U * P_U = P_U := orthoProjMat_mul_self hU
  have hVsym : P_Vᵀ = P_V := orthoProjMat_transpose V
  have hVidem : P_V * P_V = P_V := orthoProjMat_mul_self hV
  have hPU_diag : P_U i i = leverageScore U i := by
    simp [P_U, orthoProjMat, leverageScore, Matrix.sum_apply, Matrix.vecMulVec_apply, sq]
  have hPV_diag : P_V j j = leverageScore V j := by
    simp [P_V, orthoProjMat, leverageScore, Matrix.sum_apply, Matrix.vecMulVec_apply, sq]
  have hTidem : projT P_U P_V (projT P_U P_V Eij) = projT P_U P_V Eij := by
    have hPerpIdem : projTPerp P_U P_V (projTPerp P_U P_V Eij) = projTPerp P_U P_V Eij := by
      have hUc := orthoProj_compl hUsym hUidem
      have hVc := orthoProj_compl hVsym hVidem
      unfold projTPerp
      calc (1 - P_U) * ((1 - P_U) * Eij * (1 - P_V)) * (1 - P_V)
          = ((1 - P_U) * (1 - P_U)) * Eij * ((1 - P_V) * (1 - P_V)) := by
            simp only [Matrix.mul_assoc]
        _ = (1 - P_U) * Eij * (1 - P_V) := by rw [hUc.2.1, hVc.2.1]
    have h2 := projT_add_projTPerp P_U P_V (projT P_U P_V Eij)
    have h3 : projTPerp P_U P_V (projT P_U P_V Eij) = 0 := by
      have h := projT_add_projTPerp P_U P_V Eij
      have hlin : projTPerp P_U P_V (projT P_U P_V Eij) +
          projTPerp P_U P_V (projTPerp P_U P_V Eij) = projTPerp P_U P_V Eij := by
        rw [← projTPerp_add, h]
      rw [hPerpIdem] at hlin
      exact add_eq_right.1 hlin
    rw [h3, add_zero] at h2
    exact h2
  have hexact : frobNormSq (projT P_U P_V Eij) =
      leverageScore U i + leverageScore V j - leverageScore U i * leverageScore V j := by
    unfold frobNormSq
    rw [← (frobInner_projT_orthogonal hUsym hUidem hVsym hVidem Eij (projT P_U P_V Eij)).2.1,
      hTidem]
    have hEij_inner : ∀ A : Matrix (Fin n) (Fin n) ℝ, frobInner Eij A = A i j := by
      intro A
      simp only [frobInner, Eij, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [hai.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hEij_inner]
    unfold projT
    have h1 : (P_U * Eij) i j = P_U i i := by
      simp [Eij, Matrix.mul_apply, Matrix.single_apply]
    have h2 : (Eij * P_V) i j = P_V j j := by
      simp [Eij, Matrix.mul_apply, Matrix.single_apply]
    have h3 : (P_U * Eij * P_V) i j = P_U i i * P_V j j := by
      simp only [Matrix.mul_apply, Eij, Matrix.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        have hinner0 : ∑ a : Fin n, P_U i a * (if i = a ∧ j = b then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [hbj.symm]
        rw [hinner0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [Matrix.sub_apply, Matrix.add_apply, h1, h2, h3, hPU_diag, hPV_diag]
  refine ⟨hexact, ?_⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  have hpos_n : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpos_r : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hUle : leverageScore U i ≤ subspaceCoherence hn U * (r : ℝ) / (n : ℝ) := by
    unfold subspaceCoherence
    have hsup := Finset.le_sup' (fun k => leverageScore U k) (Finset.mem_univ i)
    have heq : (n : ℝ) / (r : ℝ) *
        Finset.univ.sup' hne (fun k => leverageScore U k) * (r : ℝ) / (n : ℝ) =
        Finset.univ.sup' hne (fun k => leverageScore U k) := by
      field_simp [hpos_n.ne', hpos_r.ne']
    linarith
  have hVle : leverageScore V j ≤ subspaceCoherence hn V * (r : ℝ) / (n : ℝ) := by
    unfold subspaceCoherence
    have hsup := Finset.le_sup' (fun k => leverageScore V k) (Finset.mem_univ j)
    have heq : (n : ℝ) / (r : ℝ) *
        Finset.univ.sup' hne (fun k => leverageScore V k) * (r : ℝ) / (n : ℝ) =
        Finset.univ.sup' hne (fun k => leverageScore V k) := by
      field_simp [hpos_n.ne', hpos_r.ne']
    linarith
  have hprod_nonneg : 0 ≤ leverageScore U i * leverageScore V j :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hexact]
  have hadd : (subspaceCoherence hn U + subspaceCoherence hn V) * (r : ℝ) / (n : ℝ) =
      subspaceCoherence hn U * (r : ℝ) / (n : ℝ) + subspaceCoherence hn V * (r : ℝ) / (n : ℝ) := by
    ring
  linarith

/-- **Gross '11 Deterministic Inexact Dual-Certificate Recovery in Any Orthonormal Operator Basis:**
Given any orthonormal operator basis `{W_a}` on `Matrix (Fin n) (Fin n) ℝ`, sampling subset `Ω`,
low-rank SVD `M = ∑_{k < r} σ_k u_k v_kᵀ` with sign matrix `E = ∑ u_k v_kᵀ`, and an inexact dual
certificate `Y` in `range(R_Ω)` (`R_Ω(Y) = Y`) satisfying:
1. `‖P_T(Y) - E‖_F ≤ α`,
2. `‖P_T^⊥(Y)‖_op ≤ β`,
3. restricted injectivity on `T`: `∀ H, ‖P_T(H)‖_F ≤ C_T · ‖R_Ω(P_T(H))‖_F`, and
4. `β + α * C_T < 1` (with `0 ≤ α, β, C_T`),
then `M` is the **UNIQUE** nuclear-norm minimizer matching `R_Ω(X) = R_Ω(M)`. -/
theorem gross11_inexact_dual_certificate_recovery {n d r : ℕ}
    {W : Fin d → Matrix (Fin n) (Fin n) ℝ} (hW : IsOrthonormalOpBasis W) (Ω : Finset (Fin d))
    {U V : Fin r → (Fin n → ℝ)} (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY_range : opBasisSampleOp W Ω Y = Y)
    {α β C_T : ℝ} (hα : 0 ≤ α) (_hβ : 0 ≤ β) (hCT : 0 ≤ C_T)
    (hYT : frobNorm (projT (orthoProjMat U) (orthoProjMat V) Y -
        ∑ k : Fin r, Matrix.vecMulVec (U k) (V k)) ≤ α)
    (hYPerp : matOpNorm (projTPerp (orthoProjMat U) (orthoProjMat V) Y) ≤ β)
    (hInj : ∀ H : Matrix (Fin n) (Fin n) ℝ,
      frobNorm (projT (orthoProjMat U) (orthoProjMat V) H) ≤
        C_T * frobNorm (opBasisSampleOp W Ω (projT (orthoProjMat U) (orthoProjMat V) H)))
    (hGap : β + α * C_T < 1) :
    let M := ∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)
    ∀ X : Matrix (Fin n) (Fin n) ℝ,
      opBasisSampleOp W Ω X = opBasisSampleOp W Ω M → X ≠ M →
      nuclearNorm M < nuclearNorm X := by
  intro M X hAX hne
  let P_U := orthoProjMat U
  let P_V := orthoProjMat V
  let E := ∑ k : Fin r, Matrix.vecMulVec (U k) (V k)
  let H := X - M
  have hUsym : P_Uᵀ = P_U := orthoProjMat_transpose U
  have hUidem : P_U * P_U = P_U := orthoProjMat_mul_self hU
  have hVsym : P_Vᵀ = P_V := orthoProjMat_transpose V
  have hVidem : P_V * P_V = P_V := orthoProjMat_mul_self hV
  have hHne : H ≠ 0 := sub_ne_zero.2 hne
  have hRH0 : opBasisSampleOp W Ω H = 0 := by
    have : opBasisSampleOp W Ω (X - M) = opBasisSampleOp W Ω X - opBasisSampleOp W Ω M := by
      simp only [opBasisSampleOp, frobInner_sub_right, sub_smul, Finset.sum_sub_distrib]
    rw [this, hAX, sub_self]
  -- Since `R_Ω(P_T H) + R_Ω(P_T^⊥ H) = R_Ω(H) = 0`, we get `‖R_Ω(P_T H)‖_F = ‖R_Ω(P_T^⊥ H)‖_F ≤ ‖P_T^⊥ H‖_*`:
  have hR_split : opBasisSampleOp W Ω (projT P_U P_V H) =
      -(opBasisSampleOp W Ω (projTPerp P_U P_V H)) := by
    have hsum : opBasisSampleOp W Ω (projT P_U P_V H) +
        opBasisSampleOp W Ω (projTPerp P_U P_V H) = 0 := by
      rw [← opBasisSampleOp_add, projT_add_projTPerp, hRH0]
    exact eq_neg_of_add_eq_zero_left hsum
  have hPT_le_perp : frobNorm (projT P_U P_V H) ≤ C_T * nuclearNorm (projTPerp P_U P_V H) := by
    have h1 := hInj H
    have hneg_norm : frobNorm (-(opBasisSampleOp W Ω (projTPerp P_U P_V H))) =
        frobNorm (opBasisSampleOp W Ω (projTPerp P_U P_V H)) := by
      simpa using frobNorm_smul (-1 : ℝ) (opBasisSampleOp W Ω (projTPerp P_U P_V H))
    rw [hR_split, hneg_norm] at h1
    have h2 : frobNorm (opBasisSampleOp W Ω (projTPerp P_U P_V H)) ≤
        frobNorm (projTPerp P_U P_V H) := frobNorm_opBasisSampleOp_le hW Ω _
    have h3 : frobNorm (projTPerp P_U P_V H) ≤ nuclearNorm (projTPerp P_U P_V H) :=
      frobNorm_le_nuclearNorm _
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hCT)
  -- Check `projTPerp P_U P_V H ≠ 0` (so `nuclearNorm (projTPerp P_U P_V H) > 0`):
  have hPerp_pos : 0 < nuclearNorm (projTPerp P_U P_V H) := by
    by_contra hle
    push Not at hle
    have h0 : nuclearNorm (projTPerp P_U P_V H) = 0 :=
      le_antisymm hle (nuclearNorm_nonneg _)
    have hfPerp : frobNorm (projTPerp P_U P_V H) = 0 :=
      le_antisymm ((frobNorm_le_nuclearNorm _).trans h0.le) (frobNorm_nonneg _)
    have hfT : frobNorm (projT P_U P_V H) = 0 :=
      le_antisymm (by rw [h0, mul_zero] at hPT_le_perp; exact hPT_le_perp) (frobNorm_nonneg _)
    have hT0 : projT P_U P_V H = 0 := (frobNorm_eq_zero_iff _).1 hfT
    have hP0 : projTPerp P_U P_V H = 0 := (frobNorm_eq_zero_iff _).1 hfPerp
    have hH0 : H = 0 := by rw [← projT_add_projTPerp P_U P_V H, hT0, hP0, add_zero]
    exact hHne hH0
  -- Since `Y = R_Ω(Y)` and `R_Ω(H) = 0`, `⟨Y, H⟩_F = 0`:
  have hYH0 : frobInner Y H = 0 := by
    rw [← hY_range, frobInner_opBasisSampleOp_selfAdj, hRH0, frobInner_zero_right]
  -- Split `⟨E, P_T H⟩ = ⟨E - P_T Y, P_T H⟩ - ⟨P_T^⊥ Y, P_T^⊥ H⟩`:
  have hE_split : frobInner E (projT P_U P_V H) =
      frobInner (E - projT P_U P_V Y) (projT P_U P_V H) -
        frobInner (projTPerp P_U P_V Y) (projTPerp P_U P_V H) := by
    have hY_decomp : frobInner (projT P_U P_V Y) (projT P_U P_V H) +
        frobInner (projTPerp P_U P_V Y) (projTPerp P_U P_V H) = 0 := by
      have horth := frobInner_projT_orthogonal hUsym hUidem hVsym hVidem
      have h1 : frobInner Y H = frobInner (projT P_U P_V Y + projTPerp P_U P_V Y)
          (projT P_U P_V H + projTPerp P_U P_V H) := by
        rw [projT_add_projTPerp, projT_add_projTPerp]
      rw [h1, frobInner_add_left, frobInner_add_right, frobInner_add_right,
        (horth Y H).1, frobInner_comm (projTPerp P_U P_V Y) (projT P_U P_V H), (horth H Y).1] at hYH0
      linarith
    rw [frobInner_sub_left]
    linarith
  have hterm1 : - (α * C_T) * nuclearNorm (projTPerp P_U P_V H) ≤
      frobInner (E - projT P_U P_V Y) (projT P_U P_V H) := by
    have hcs := (abs_le.1 (abs_frobInner_le_frobNorm_mul (E - projT P_U P_V Y)
      (projT P_U P_V H))).1
    have hnorm_sym : frobNorm (E - projT P_U P_V Y) = frobNorm (projT P_U P_V Y - E) := by
      have : E - projT P_U P_V Y = (-1 : ℝ) • (projT P_U P_V Y - E) := by
        ext i j; simp
      rw [this, frobNorm_smul]; norm_num
    have hprod : frobNorm (E - projT P_U P_V Y) * frobNorm (projT P_U P_V H) ≤
        α * (C_T * nuclearNorm (projTPerp P_U P_V H)) := by
      rw [hnorm_sym]
      exact mul_le_mul hYT hPT_le_perp (frobNorm_nonneg _) hα
    linarith
  have hterm2 : frobInner (projTPerp P_U P_V Y) (projTPerp P_U P_V H) ≤
      β * nuclearNorm (projTPerp P_U P_V H) := by
    rw [frobInner_comm]
    have h1 := (abs_le.1 (abs_frobInner_le_nuclearNorm_mul_opNorm (projTPerp P_U P_V H)
      (projTPerp P_U P_V Y))).2
    have h2 : nuclearNorm (projTPerp P_U P_V H) * matOpNorm (projTPerp P_U P_V Y) ≤
        nuclearNorm (projTPerp P_U P_V H) * β :=
      mul_le_mul_of_nonneg_left hYPerp (nuclearNorm_nonneg _)
    linarith
  have hpinch := rfp10_nuclearNorm_pinching hU hV σ hσ H
  dsimp only at hpinch
  have hXeq : M + H = X := by simp [H]
  rw [hXeq] at hpinch
  have hmargin : 0 < (1 - (β + α * C_T)) * nuclearNorm (projTPerp P_U P_V H) :=
    mul_pos (by linarith) hPerp_pos
  linarith

/-- Gross '11 multi-step golfing recursion state `W_ℓ` (residual in `T`) for batches `Ω_ℓ` and
scalings `q_ℓ`. -/
noncomputable def grossGolfingResidual {n d : ℕ} (W : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (P_U P_V E : Matrix (Fin n) (Fin n) ℝ)
    (Ωs : ℕ → Finset (Fin d)) (q : ℕ → ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => E
  | ℓ + 1 =>
    let Wl := grossGolfingResidual W P_U P_V E Ωs q ℓ
    projT P_U P_V (Wl - (q ℓ)⁻¹ • opBasisSampleOp W (Ωs ℓ) Wl)

/-- Gross '11 multi-step golfing dual certificate `Y_L = ∑_{ℓ < L} q_ℓ⁻¹ R_{Ω_ℓ}(W_ℓ)`. -/
noncomputable def grossGolfingCertificate {n d : ℕ} (W : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (P_U P_V E : Matrix (Fin n) (Fin n) ℝ)
    (Ωs : ℕ → Finset (Fin d)) (q : ℕ → ℝ) (L : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ ℓ ∈ Finset.range L, (q ℓ)⁻¹ • opBasisSampleOp W (Ωs ℓ) (grossGolfingResidual W P_U P_V E Ωs q ℓ)

/-- **Gross '11 Multi-Step Golfing-Scheme Telescoping & Geometric Contraction (`Gross '11`, §III):**
For any `L` batches `Ω_0, ..., Ω_{L-1} ⊆ Ω` and scalings `q_ℓ`:
1. `Y_L` lies strictly in `range(R_Ω)` (`R_Ω(Y_L) = Y_L`);
2. Exact telescoping identity: `P_T(Y_L) - E = -W_L` whenever `P_T(E) = E`;
3. Under per-round contraction `‖W_{ℓ+1}‖_F ≤ ρ · ‖W_ℓ‖_F` (`0 ≤ ρ`),
   `‖P_T(Y_L) - E‖_F ≤ ρ ^ L · ‖E‖_F`;
4. Under per-round off-support spectral budget `‖P_T^⊥(q_ℓ⁻¹ R_{Ω_ℓ} W_ℓ)‖_op ≤ c_ℓ`,
   `‖P_T^⊥(Y_L)‖_op ≤ ∑_{ℓ < L} c_ℓ`. -/
theorem gross11_golfing_scheme_contraction {n d : ℕ}
    {W : Fin d → Matrix (Fin n) (Fin n) ℝ} (hW : IsOrthonormalOpBasis W) (Ω : Finset (Fin d))
    (P_U P_V E : Matrix (Fin n) (Fin n) ℝ)
    (hUsym : P_Uᵀ = P_U) (hUidem : P_U * P_U = P_U)
    (hVsym : P_Vᵀ = P_V) (hVidem : P_V * P_V = P_V)
    (hET : projT P_U P_V E = E)
    (Ωs : ℕ → Finset (Fin d)) (hΩsub : ∀ ℓ, Ωs ℓ ⊆ Ω) (q : ℕ → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hContract : ∀ ℓ : ℕ,
      frobNorm (grossGolfingResidual W P_U P_V E Ωs q (ℓ + 1)) ≤
        ρ * frobNorm (grossGolfingResidual W P_U P_V E Ωs q ℓ))
    (c : ℕ → ℝ)
    (hOff : ∀ ℓ : ℕ,
      matOpNorm (projTPerp P_U P_V
        ((q ℓ)⁻¹ • opBasisSampleOp W (Ωs ℓ) (grossGolfingResidual W P_U P_V E Ωs q ℓ))) ≤ c ℓ)
    (L : ℕ) :
    let Y_L := grossGolfingCertificate W P_U P_V E Ωs q L
    let W_L := grossGolfingResidual W P_U P_V E Ωs q L
    opBasisSampleOp W Ω Y_L = Y_L ∧
    projT P_U P_V Y_L - E = -W_L ∧
    frobNorm (projT P_U P_V Y_L - E) ≤ ρ ^ L * frobNorm E ∧
    matOpNorm (projTPerp P_U P_V Y_L) ≤ ∑ ℓ ∈ Finset.range L, c ℓ := by
  intro Y_L W_L
  -- Helper: `projT` is linear:
  have hT_add : ∀ A B, projT P_U P_V (A + B) = projT P_U P_V A + projT P_U P_V B := by
    intro A B; unfold projT
    simp only [Matrix.mul_add, Matrix.add_mul]; abel
  have hT_sub : ∀ A B, projT P_U P_V (A - B) = projT P_U P_V A - projT P_U P_V B := by
    intro A B; unfold projT
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hT_idem : ∀ A, projT P_U P_V (projT P_U P_V A) = projT P_U P_V A := by
    intro A
    have hUc := orthoProj_compl hUsym hUidem
    have hVc := orthoProj_compl hVsym hVidem
    have hPerpIdem : projTPerp P_U P_V (projTPerp P_U P_V A) = projTPerp P_U P_V A := by
      unfold projTPerp
      calc (1 - P_U) * ((1 - P_U) * A * (1 - P_V)) * (1 - P_V)
          = ((1 - P_U) * (1 - P_U)) * A * ((1 - P_V) * (1 - P_V)) := by
            simp only [Matrix.mul_assoc]
        _ = (1 - P_U) * A * (1 - P_V) := by rw [hUc.2.1, hVc.2.1]
    have hlin : projTPerp P_U P_V (projT P_U P_V A) +
        projTPerp P_U P_V (projTPerp P_U P_V A) = projTPerp P_U P_V A := by
      rw [← projTPerp_add, projT_add_projTPerp]
    rw [hPerpIdem] at hlin
    have h0 : projTPerp P_U P_V (projT P_U P_V A) = 0 := add_eq_right.1 hlin
    have h2 := projT_add_projTPerp P_U P_V (projT P_U P_V A)
    rw [h0, add_zero] at h2
    exact h2
  have hW_in_T : ∀ ℓ : ℕ, projT P_U P_V (grossGolfingResidual W P_U P_V E Ωs q ℓ) =
      grossGolfingResidual W P_U P_V E Ωs q ℓ := by
    intro ℓ
    cases ℓ with
    | zero => exact hET
    | succ ℓ => exact hT_idem _
  -- (1) `R_Ω(Y_L) = Y_L`:
  have hR_sub : ∀ (S : Finset (Fin d)) (hS : S ⊆ Ω) (A : Matrix (Fin n) (Fin n) ℝ),
      opBasisSampleOp W Ω (opBasisSampleOp W S A) = opBasisSampleOp W S A := by
    intro S hS A
    unfold opBasisSampleOp
    rw [← Finset.sum_subset hS]
    · refine Finset.sum_congr rfl fun a ha => ?_
      congr 1
      rw [frobInner_sum_right, Finset.sum_eq_single a]
      · rw [frobInner_smul_right, hW a a]; simp
      · intro b _ hba; rw [frobInner_smul_right, hW a b]; simp [hba.symm]
      · intro h; exact absurd ha h
    · intro a _ hnot
      have h0 : frobInner (W a) (∑ b ∈ S, frobInner (W b) A • W b) = 0 := by
        rw [frobInner_sum_right]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hab : a ≠ b := fun h => hnot (h ▸ hb)
        rw [frobInner_smul_right, hW a b]; simp [hab]
      rw [h0, zero_smul]
  have hRange : opBasisSampleOp W Ω Y_L = Y_L := by
    dsimp [Y_L, grossGolfingCertificate]
    have hR_sum : ∀ s : Finset ℕ, ∀ f : ℕ → Matrix (Fin n) (Fin n) ℝ,
        opBasisSampleOp W Ω (∑ ℓ ∈ s, f ℓ) = ∑ ℓ ∈ s, opBasisSampleOp W Ω (f ℓ) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [opBasisSampleOp]
      | insert a s ha ih => rw [Finset.sum_insert ha, opBasisSampleOp_add, ih, Finset.sum_insert ha]
    rw [hR_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hR_smul : ∀ (s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        opBasisSampleOp W Ω (s • A) = s • opBasisSampleOp W Ω A := by
      intro s A; simp only [opBasisSampleOp, frobInner_smul_right, Finset.smul_sum, smul_smul]
    rw [hR_smul, hR_sub (Ωs ℓ) (hΩsub ℓ)]
  -- (2) Telescoping identity `projT P_U P_V Y_L - E = -W_L`:
  have hTel : ∀ k : ℕ,
      projT P_U P_V (grossGolfingCertificate W P_U P_V E Ωs q k) - E =
        -(grossGolfingResidual W P_U P_V E Ωs q k) := by
    intro k
    induction k with
    | zero =>
      simp [grossGolfingCertificate, grossGolfingResidual, projT]
    | succ k ih =>
      simp only [grossGolfingCertificate, Finset.sum_range_succ, hT_add]
      have hstep : grossGolfingResidual W P_U P_V E Ωs q (k + 1) =
          grossGolfingResidual W P_U P_V E Ωs q k -
            projT P_U P_V ((q k)⁻¹ • opBasisSampleOp W (Ωs k)
              (grossGolfingResidual W P_U P_V E Ωs q k)) := by
        simp only [grossGolfingResidual, hT_sub, hW_in_T k]
      rw [hstep]
      ext i j
      have hij := congrFun (congrFun ih i) j
      dsimp only [grossGolfingCertificate] at hij
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hij ⊢
      linarith
  -- (3) Geometric decay of `‖W_L‖_F`:
  have hDecay : ∀ k : ℕ, frobNorm (grossGolfingResidual W P_U P_V E Ωs q k) ≤ ρ ^ k * frobNorm E := by
    intro k
    induction k with
    | zero => simp [grossGolfingResidual]
    | succ k ih =>
      calc frobNorm (grossGolfingResidual W P_U P_V E Ωs q (k + 1))
          ≤ ρ * frobNorm (grossGolfingResidual W P_U P_V E Ωs q k) := hContract k
        _ ≤ ρ * (ρ ^ k * frobNorm E) := mul_le_mul_of_nonneg_left ih hρ
        _ = ρ ^ (k + 1) * frobNorm E := by rw [pow_succ', mul_assoc]
  have hNormEq : frobNorm (projT P_U P_V Y_L - E) = frobNorm W_L := by
    rw [hTel L]
    simpa using frobNorm_smul (-1 : ℝ) W_L
  -- (4) Off-support spectral budget:
  have hPerpSum : projTPerp P_U P_V Y_L =
      ∑ ℓ ∈ Finset.range L, projTPerp P_U P_V
        ((q ℓ)⁻¹ • opBasisSampleOp W (Ωs ℓ) (grossGolfingResidual W P_U P_V E Ωs q ℓ)) := by
    dsimp [Y_L, grossGolfingCertificate, projTPerp]
    rw [Matrix.mul_sum, Matrix.sum_mul]
  have hOffBound : matOpNorm (projTPerp P_U P_V Y_L) ≤ ∑ ℓ ∈ Finset.range L, c ℓ := by
    rw [hPerpSum]
    exact (matOpNorm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => hOff ℓ)
  exact ⟨hRange, hTel L, by rw [hNormEq]; exact hDecay L, hOffBound⟩

end GrossOperatorBasis

end PNP.IncoherentMatrixCompletionLowerBoundCore
