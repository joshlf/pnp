/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Data.Matrix.Block

/-!
# Paige (1976/1980) Finite-Precision Lanczos Orthogonality Loss and Greenbaum (1989) Cluster Equivalence

This module formalizes finite-precision Lanczos rounding behavior and backward-stability equivalence
for real symmetric matrices:

1. **Symmetric Tridiagonal Matrices and Exact Three-Term Lanczos (`Section 1`):**
   - Defines canonical `k × k` symmetric tridiagonal matrices `symTridiagonal α β` and proves
     symmetry (`symTridiagonal_transpose`).
   - Defines the exact-arithmetic Lanczos iteration (`lanczosVec`, `lanczosDiag`, `lanczosSubdiag`,
     `lanczosQ`, `lanczosT`) on `EuclideanSpace ℝ (Fin n)` and proves the exact three-term
     decomposition (`exact_lanczos_three_term_relation`) and non-breakdown Krylov identity.

2. **Paige (1976, 1980) Orthogonality-Loss Commutator and Ritz Bound (`Section 2`):**
   - Formalizes `FinitePrecisionLanczos n k` modeling perturbed three-term Lanczos recurrences
     `A q_j = β_{j-1} q_{j-1} + α_j q_j + β_j q_{j+1} + f_j` (`A Q_k = Q_k T_k + R_k + F_k`).
   - Proves **Paige's exact Gram commutator identity (`paige_gram_commutator_identity`)**:
     `(Q_kᵀ Q_k) T_k - T_k (Q_kᵀ Q_k) = (R_kᵀ Q_k - Q_kᵀ R_k) + (F_kᵀ Q_k - Q_kᵀ F_k)`,
     and **Simon–Paige five-term orthogonality recurrence (`paige_simon_orthogonality_recurrence`)**.
   - Proves **Paige's (1976/1980) Ritz-pair orthogonality-loss theorem
     (`paige_1976_ritz_orthogonality_loss_theorem`, `doi:10.1093/imamat/18.3.341`,
     `doi:10.1016/0024-3795(80)90167-6`)**: for every unit eigenvector `y` of `T_k`,
     `|β_{k-1} y_{k-1}| · |⟪Q_k y, q_k⟫|` is bounded solely by local rounding, two-step
     orthogonality, and normalization defects (`O(k ε ‖A‖)`), together with the single-step
     normalization-division bound `‖Q_kᵀ q_{k+1}‖ ≤ O(ε ‖A‖) / β_k`
     (`paige_single_step_orthogonality_bound`).

3. **Greenbaum (1989) Backward-Stability Cluster Equivalence (`Section 3`):**
   - Proves **Ritz eigenvalue spectral proximity (`paige_greenbaum_ritz_eigenvalue_proximity`)**:
     every Ritz pair `(μ, y)` of `T_k` with `Q_k y ≠ 0` lies within
     `(|β_{k-1} y_{k-1}| + ‖F_k y‖) / ‖Q_k y‖` of `spectrum ℝ A`.
   - Constructs **Greenbaum's exact-arithmetic cluster matrix (`greenbaumClusterMat A T_k`,
     `doi:10.1016/0024-3795(89)90285-1`; Saad 2003, `doi:10.1137/1.9780898718003`)** on
     `Fin (k + n)` and proves (`greenbaum_exact_arithmetic_cluster_equivalence`) that:
     (a) `Ã` is symmetric (and SPD when `λ_min(A) > δ`),
     (b) every eigenvalue of `Ã` lies within `δ` of an eigenvalue of `A`, and
     (c) exact-arithmetic Lanczos on `(Ã, e₀)` reproduces the exact tridiagonal `T_k` and exact
         polynomial residuals `‖p(Ã) e₀‖ = ‖p(T_k) e₀‖`.
   - Proves the **Greenbaum clustered Chebyshev convergence rate (`greenbaum_cluster_chebyshev_bound`)**
     and a concrete `Fin 3` finite-precision Lanczos orthogonality-loss and cluster witness
     (`paige_greenbaum_concrete_witness`).
-/

set_option autoImplicit false

namespace PNP.PaigeGreenbaumFinitePrecisionLanczosCore

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Polynomial
open Polynomial

/-! ## Section 1: Symmetric Tridiagonal Matrices and Exact Three-Term Lanczos -/

section ExactLanczos

/-- Canonical `k × k` real symmetric tridiagonal matrix with diagonal `α` and sub/superdiagonal `β`. -/
def symTridiagonal {k : ℕ} (α β : ℕ → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then α i.1
    else if i.1 = j.1 + 1 then β j.1
    else if i.1 + 1 = j.1 then β i.1
    else 0

/-- Symmetry of `symTridiagonal`. -/
theorem symTridiagonal_transpose {k : ℕ} (α β : ℕ → ℝ) :
    (symTridiagonal (k := k) α β)ᵀ = symTridiagonal α β := by
  ext i j
  simp only [Matrix.transpose_apply, symTridiagonal, Matrix.of_apply]
  by_cases h1 : j.1 = i.1
  · rw [h1]
  · by_cases h2 : j.1 = i.1 + 1
    · rw [h2]
      split_ifs <;> first | rfl | omega
    · by_cases h3 : j.1 + 1 = i.1
      · rw [← h3]
        split_ifs <;> first | rfl | omega
      · split_ifs <;> first | rfl | omega

/-- Entrywise evaluation of `symTridiagonal`. -/
theorem symTridiagonal_apply {k : ℕ} (α β : ℕ → ℝ) (i j : Fin k) :
    symTridiagonal α β i j =
      if i.1 = j.1 then α i.1
      else if i.1 = j.1 + 1 then β j.1
      else if i.1 + 1 = j.1 then β i.1
      else 0 := rfl

private noncomputable def lanczosStepRec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ
  | 0 =>
    let q₀ := (‖v‖)⁻¹ • v
    let Aq₀ := A.toEuclideanLin q₀
    let α₀ := ⟪q₀, Aq₀⟫_ℝ
    let r₀ := Aq₀ - α₀ • q₀
    let β₀ := ‖r₀‖
    (0, q₀, α₀, β₀)
  | j + 1 =>
    let prev := lanczosStepRec A v j
    let qprev := prev.2.1
    let αprev := prev.2.2.1
    let βprev := prev.2.2.2
    let rprev := A.toEuclideanLin qprev - αprev • qprev - prev.1
    let qcur := if βprev = 0 then 0 else βprev⁻¹ • rprev
    let Aq := A.toEuclideanLin qcur
    let αcur := ⟪qcur, Aq⟫_ℝ
    let rcur := Aq - αcur • qcur - βprev • qprev
    (βprev • qprev, qcur, αcur, ‖rcur‖)

/-- Exact `r`-th Lanczos basis vector `q_r` (with `q_r = 0` after breakdown). -/
noncomputable def lanczosVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (r : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (lanczosStepRec A v r).2.1

/-- Exact `r`-th Lanczos Rayleigh diagonal scalar `α_r = ⟪q_r, A q_r⟫`. -/
noncomputable def lanczosDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ℝ :=
  (lanczosStepRec A v r).2.2.1

/-- Exact `r`-th Lanczos subdiagonal scalar `β_r = ‖r_r‖`. -/
noncomputable def lanczosSubdiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ℝ :=
  (lanczosStepRec A v r).2.2.2

/-- Exact `n × k` Lanczos basis matrix `Q_k` whose columns are `lanczosVec A v 0, …, k - 1`. -/
noncomputable def lanczosQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => (lanczosVec A v j.1).ofLp i

/-- Exact `k × k` symmetric tridiagonal Lanczos compression `T_k`. -/
noncomputable def lanczosT {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  symTridiagonal (lanczosDiag A v) (lanczosSubdiag A v)

/-- Exact three-term vector recurrence of `lanczosVec`, `lanczosDiag`, and `lanczosSubdiag`
whenever `lanczosSubdiag A v j ≠ 0`. -/
theorem exact_lanczos_three_term_relation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (hpos : lanczosSubdiag A v j ≠ 0) :
    A.toEuclideanLin (lanczosVec A v j) =
      (if j = 0 then 0 else lanczosSubdiag A v (j - 1) • lanczosVec A v (j - 1)) +
        lanczosDiag A v j • lanczosVec A v j +
        lanczosSubdiag A v j • lanczosVec A v (j + 1) := by
  have hq : lanczosVec A v (j + 1) =
      (lanczosSubdiag A v j)⁻¹ •
        (A.toEuclideanLin (lanczosVec A v j) - lanczosDiag A v j • lanczosVec A v j -
          (lanczosStepRec A v j).1) := by
    dsimp only [lanczosVec, lanczosDiag, lanczosSubdiag]
    rw [lanczosStepRec]
    dsimp only
    split_ifs with h0
    · exact absurd h0 hpos
    · rfl
  have hprev : (lanczosStepRec A v j).1 =
      if j = 0 then 0 else lanczosSubdiag A v (j - 1) • lanczosVec A v (j - 1) := by
    cases j with
    | zero => simp [lanczosStepRec]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rfl
  rw [hq, smul_inv_smul₀ hpos, hprev]
  abel

end ExactLanczos

/-! ## Section 2: Paige (1976, 1980) Finite-Precision Lanczos Orthogonality Loss -/

section PaigeOrthogonalityLoss

/-- Finite-precision `k`-step Lanczos execution record for a symmetric `n × n` matrix `A`:
stores computed vectors `q₀, …, q_k`, computed tridiagonal scalars `α, β`, and local
rounding perturbations `f₀, …, f_{k-1}` satisfying the perturbed three-term relation. -/
structure FinitePrecisionLanczos (n k : ℕ) where
  -- Input symmetric matrix `A`.
  A : Matrix (Fin n) (Fin n) ℝ
  -- Symmetry certificate `Aᵀ = A`.
  symm : Aᵀ = A
  -- Computed Lanczos vectors `q₀, …, q_k`.
  q : Fin (k + 1) → EuclideanSpace ℝ (Fin n)
  -- Computed diagonal coefficients `α₀, …, α_{k-1}`.
  α : ℕ → ℝ
  -- Computed subdiagonal coefficients `β₀, …, β_{k-1}`.
  β : ℕ → ℝ
  -- Local floating-point residual perturbation vectors `f₀, …, f_{k-1}`.
  f : Fin k → EuclideanSpace ℝ (Fin n)
  -- Perturbed three-term recurrence at every step `j < k`.
  recurrence : ∀ j : Fin k,
    A.toEuclideanLin (q j.castSucc) =
      (if hj : 0 < j.1 then β (j.1 - 1) • q ⟨j.1 - 1, by omega⟩ else 0) +
        α j.1 • q j.castSucc + β j.1 • q j.succ + f j

/-- `n × k` matrix `Q_k` of the first `k` computed Lanczos vectors `q₀, …, q_{k-1}`. -/
def FinitePrecisionLanczos.Qmat {n k : ℕ} (L : FinitePrecisionLanczos n k) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => (L.q j.castSucc).ofLp i

/-- `k × k` symmetric tridiagonal matrix `T_k = symTridiagonal α β`. -/
def FinitePrecisionLanczos.Tmat {n k : ℕ} (L : FinitePrecisionLanczos n k) :
    Matrix (Fin k) (Fin k) ℝ :=
  symTridiagonal L.α L.β

/-- `n × k` matrix `F_k` of local rounding residual vectors `f₀, …, f_{k-1}`. -/
def FinitePrecisionLanczos.Fmat {n k : ℕ} (L : FinitePrecisionLanczos n k) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => (L.f j).ofLp i

/-- `n × k` rank-`≤ 1` remainder matrix `R_k = β_{k-1} q_k e_{k-1}ᵀ` (zero when `k = 0`). -/
def FinitePrecisionLanczos.Rmat {n k : ℕ} (L : FinitePrecisionLanczos n k) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if j.1 + 1 = k then L.β (k - 1) * (L.q ⟨k, Nat.lt_succ_self k⟩).ofLp i else 0

private lemma Qmat_transpose_mul_Qmat_apply {n k : ℕ} (L : FinitePrecisionLanczos n k)
    (i j : Fin k) :
    (L.Qmatᵀ * L.Qmat) i j = ⟪L.q i.castSucc, L.q j.castSucc⟫_ℝ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, FinitePrecisionLanczos.Qmat,
    Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma Qmat_transpose_mul_Fmat_apply {n k : ℕ} (L : FinitePrecisionLanczos n k)
    (i j : Fin k) :
    (L.Qmatᵀ * L.Fmat) i j = ⟪L.q i.castSucc, L.f j⟫_ℝ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, FinitePrecisionLanczos.Qmat,
    FinitePrecisionLanczos.Fmat, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma Qmat_transpose_mul_Rmat_apply {n k : ℕ} (L : FinitePrecisionLanczos n k)
    (i j : Fin k) :
    (L.Qmatᵀ * L.Rmat) i j =
      if j.1 + 1 = k then L.β (k - 1) * ⟪L.q i.castSucc, L.q ⟨k, Nat.lt_succ_self k⟩⟫_ℝ else 0 := by
  by_cases hj : j.1 + 1 = k
  · simp only [hj, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply,
      FinitePrecisionLanczos.Qmat, FinitePrecisionLanczos.Rmat, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  · simp [hj, Matrix.mul_apply, Matrix.transpose_apply, FinitePrecisionLanczos.Qmat,
      FinitePrecisionLanczos.Rmat, Matrix.of_apply]

/-- Perturbed matrix three-term factorization `A * Q_k = Q_k * T_k + R_k + F_k`. -/
theorem finitePrecisionLanczos_matrix_equation {n k : ℕ} (L : FinitePrecisionLanczos n k) :
    L.A * L.Qmat = L.Qmat * L.Tmat + L.Rmat + L.Fmat := by
  ext i j
  have hrec := congrFun (congrArg WithLp.ofLp (L.recurrence j)) i
  have hlhs : (L.A * L.Qmat) i j = (L.A.toEuclideanLin (L.q j.castSucc)).ofLp i := by
    simp [Matrix.mul_apply, FinitePrecisionLanczos.Qmat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
  have hrhs1 : (L.Qmat * L.Tmat) i j =
      (if hj : 0 < j.1 then L.β (j.1 - 1) * (L.q ⟨j.1 - 1, by omega⟩).ofLp i else 0) +
        L.α j.1 * (L.q j.castSucc).ofLp i +
        (if hj1 : j.1 + 1 < k then L.β j.1 * (L.q j.succ).ofLp i else 0) := by
    rw [Matrix.mul_apply]
    have hsum : ∑ r : Fin k, L.Qmat i r * L.Tmat r j =
        (∑ r : Fin k, if r.1 = j.1 then L.Qmat i r * L.α r.1 else 0) +
        (∑ r : Fin k, if r.1 + 1 = j.1 then L.Qmat i r * L.β r.1 else 0) +
        (∑ r : Fin k, if r.1 = j.1 + 1 then L.Qmat i r * L.β j.1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [FinitePrecisionLanczos.Tmat, symTridiagonal_apply]
      split_ifs <;> try omega
      all_goals ring
    rw [hsum]
    have s1 : (∑ r : Fin k, if r.1 = j.1 then L.Qmat i r * L.α r.1 else 0) =
        L.α j.1 * (L.q j.castSucc).ofLp i := by
      rw [Finset.sum_eq_single j]
      · simp [FinitePrecisionLanczos.Qmat, mul_comm]
      · intro r _ hr
        have hne : r.1 ≠ j.1 := Fin.val_ne_of_ne hr
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    have s2 : (∑ r : Fin k, if r.1 + 1 = j.1 then L.Qmat i r * L.β r.1 else 0) =
        if hj : 0 < j.1 then L.β (j.1 - 1) * (L.q ⟨j.1 - 1, by omega⟩).ofLp i else 0 := by
      by_cases hj : 0 < j.1
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
        · simp [FinitePrecisionLanczos.Qmat, show j.1 - 1 + 1 = j.1 by omega, mul_comm]
        · intro r _ hr
          have hv : r.1 ≠ j.1 - 1 := fun h => hr (Fin.ext h)
          have hne : r.1 + 1 ≠ j.1 := by omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : r.1 + 1 ≠ j.1 := by omega
        simp [hne]
    have s3 : (∑ r : Fin k, if r.1 = j.1 + 1 then L.Qmat i r * L.β j.1 else 0) =
        if hj1 : j.1 + 1 < k then L.β j.1 * (L.q j.succ).ofLp i else 0 := by
      by_cases hj1 : j.1 + 1 < k
      · simp only [hj1, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.1 + 1, hj1⟩]
        · simp only [↓reduceIte, FinitePrecisionLanczos.Qmat, Matrix.of_apply]
          have hq : (⟨j.1 + 1, hj1⟩ : Fin k).castSucc = j.succ := Fin.ext rfl
          rw [hq, mul_comm]
        · intro r _ hr
          have hne : r.1 ≠ j.1 + 1 := fun h => hr (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj1, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : r.1 ≠ j.1 + 1 := by omega
        simp [hne]
    rw [s1, s2, s3]
    ring
  rw [hlhs, hrec, Matrix.add_apply, Matrix.add_apply, hrhs1]
  have hterm0 : (if hj : 0 < j.1 then L.β (j.1 - 1) • L.q ⟨j.1 - 1, by omega⟩ else 0).ofLp i =
      if hj : 0 < j.1 then L.β (j.1 - 1) * (L.q ⟨j.1 - 1, by omega⟩).ofLp i else 0 := by
    by_cases hj : 0 < j.1 <;> simp [hj]
  simp only [FinitePrecisionLanczos.Rmat, FinitePrecisionLanczos.Fmat, Matrix.of_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hterm0]
  by_cases hj : 0 < j.1
  · simp only [hj, ↓reduceDIte]
    by_cases hj1 : j.1 + 1 < k
    · simp only [hj1, ↓reduceDIte]
      have hnotk : j.1 + 1 ≠ k := hj1.ne
      simp only [hnotk, ↓reduceIte]
      ring
    · simp only [hj1, ↓reduceDIte]
      have hk_eq : j.1 + 1 = k := by omega
      have hk_sub : k - 1 = j.1 := by omega
      have hq_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.succ := Fin.ext hk_eq.symm
      simp only [hk_eq, ↓reduceIte, hk_sub, hq_eq]
      ring
  · simp only [hj, ↓reduceDIte]
    by_cases hj1 : j.1 + 1 < k
    · simp only [hj1, ↓reduceDIte]
      have hnotk : j.1 + 1 ≠ k := hj1.ne
      simp only [hnotk, ↓reduceIte]
      ring
    · simp only [hj1, ↓reduceDIte]
      have hk_eq : j.1 + 1 = k := by omega
      have hk_sub : k - 1 = j.1 := by omega
      have hq_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.succ := Fin.ext hk_eq.symm
      simp only [hk_eq, ↓reduceIte, hk_sub, hq_eq]
      ring

/-- **Paige's Exact Gram Commutator Identity (`paige_gram_commutator_identity`):**
From symmetry `Aᵀ = A` and `T_kᵀ = T_k`,
`(Q_kᵀ Q_k) T_k - T_k (Q_kᵀ Q_k) = (R_kᵀ Q_k - Q_kᵀ R_k) + (F_kᵀ Q_k - Q_kᵀ F_k)`. -/
theorem paige_gram_commutator_identity {n k : ℕ} (L : FinitePrecisionLanczos n k) :
    (L.Qmatᵀ * L.Qmat) * L.Tmat - L.Tmat * (L.Qmatᵀ * L.Qmat) =
      (L.Rmatᵀ * L.Qmat - L.Qmatᵀ * L.Rmat) + (L.Fmatᵀ * L.Qmat - L.Qmatᵀ * L.Fmat) := by
  have hEq := finitePrecisionLanczos_matrix_equation L
  have h1 : L.Qmatᵀ * (L.A * L.Qmat) =
      (L.Qmatᵀ * L.Qmat) * L.Tmat + L.Qmatᵀ * L.Rmat + L.Qmatᵀ * L.Fmat := by
    rw [hEq, Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc]
  have hT : L.Tmatᵀ = L.Tmat := symTridiagonal_transpose L.α L.β
  have h2 : (L.Qmatᵀ * (L.A * L.Qmat))ᵀ =
      L.Tmat * (L.Qmatᵀ * L.Qmat) + L.Rmatᵀ * L.Qmat + L.Fmatᵀ * L.Qmat := by
    simp only [h1, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      hT, Matrix.mul_assoc]
  have hsym : (L.Qmatᵀ * (L.A * L.Qmat))ᵀ = L.Qmatᵀ * (L.A * L.Qmat) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, L.symm,
      Matrix.mul_assoc]
  rw [hsym, h1] at h2
  have hdiff : ((L.Qmatᵀ * L.Qmat) * L.Tmat + L.Qmatᵀ * L.Rmat + L.Qmatᵀ * L.Fmat) -
      (L.Tmat * (L.Qmatᵀ * L.Qmat) + L.Rmatᵀ * L.Qmat + L.Fmatᵀ * L.Qmat) = 0 := by
    rw [h2, sub_self]
  rw [← sub_eq_zero]
  calc (L.Qmatᵀ * L.Qmat) * L.Tmat - L.Tmat * (L.Qmatᵀ * L.Qmat) -
        ((L.Rmatᵀ * L.Qmat - L.Qmatᵀ * L.Rmat) + (L.Fmatᵀ * L.Qmat - L.Qmatᵀ * L.Fmat))
      = ((L.Qmatᵀ * L.Qmat) * L.Tmat + L.Qmatᵀ * L.Rmat + L.Qmatᵀ * L.Fmat) -
        (L.Tmat * (L.Qmatᵀ * L.Qmat) + L.Rmatᵀ * L.Qmat + L.Fmatᵀ * L.Qmat) := by abel
    _ = 0 := hdiff

/-- **Simon–Paige Five-Term Orthogonality Recurrence (`paige_simon_orthogonality_recurrence`):**
For every `i j : Fin k`, the inner product `⟪q_i, q_{j+1}⟫` satisfies the exact five-term
recurrence in `⟪q_r, q_s⟫` and local perturbations `f_i, f_j`. -/
theorem paige_simon_orthogonality_recurrence {n k : ℕ} (L : FinitePrecisionLanczos n k)
    (i j : Fin k) :
    (if _hj1 : j.1 + 1 < k then L.β j.1 * ⟪L.q i.castSucc, L.q j.succ⟫_ℝ
     else L.β (k - 1) * ⟪L.q i.castSucc, L.q ⟨k, Nat.lt_succ_self k⟩⟫_ℝ) =
      (if hi : 0 < i.1 then L.β (i.1 - 1) * ⟪L.q ⟨i.1 - 1, by omega⟩, L.q j.castSucc⟫_ℝ else 0) +
      (L.α i.1 - L.α j.1) * ⟪L.q i.castSucc, L.q j.castSucc⟫_ℝ +
      L.β i.1 * ⟪L.q i.succ, L.q j.castSucc⟫_ℝ -
      (if hj : 0 < j.1 then L.β (j.1 - 1) * ⟪L.q i.castSucc, L.q ⟨j.1 - 1, by omega⟩⟫_ℝ else 0) +
      (⟪L.f i, L.q j.castSucc⟫_ℝ - ⟪L.q i.castSucc, L.f j⟫_ℝ) := by
  have hadj : ⟪L.A.toEuclideanLin (L.q i.castSucc), L.q j.castSucc⟫_ℝ =
      ⟪L.q i.castSucc, L.A.toEuclideanLin (L.q j.castSucc)⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, L.symm, dotProduct_comm]
  rw [L.recurrence i, L.recurrence j] at hadj
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial] at hadj
  have h1 : ⟪if hi : 0 < i.1 then L.β (i.1 - 1) • L.q ⟨i.1 - 1, by omega⟩ else 0,
      L.q j.castSucc⟫_ℝ =
      if hi : 0 < i.1 then L.β (i.1 - 1) * ⟪L.q ⟨i.1 - 1, by omega⟩, L.q j.castSucc⟫_ℝ else 0 := by
    split_ifs <;> simp [inner_smul_left]
  have h2 : ⟪L.q i.castSucc,
      if hj : 0 < j.1 then L.β (j.1 - 1) • L.q ⟨j.1 - 1, by omega⟩ else 0⟫_ℝ =
      if hj : 0 < j.1 then L.β (j.1 - 1) * ⟪L.q i.castSucc, L.q ⟨j.1 - 1, by omega⟩⟫_ℝ else 0 := by
    split_ifs <;> simp [inner_smul_right]
  rw [h1, h2] at hadj
  by_cases hj1 : j.1 + 1 < k
  · simp only [hj1, ↓reduceDIte]
    linarith
  · simp only [hj1, ↓reduceDIte]
    have hk1 : k - 1 = j.1 := by omega
    have hq_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.succ := Fin.ext (by dsimp [Fin.succ]; omega)
    rw [hk1, hq_eq]
    linarith

/-- Strictly-upper plus half-diagonal defect matrix `C_k` with `Q_kᵀ Q_k - 1 = C_k + C_kᵀ`. -/
noncomputable def FinitePrecisionLanczos.Cmat {n k : ℕ} (L : FinitePrecisionLanczos n k) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i.1 < j.1 then ⟪L.q i.castSucc, L.q j.castSucc⟫_ℝ
    else if i = j then (‖L.q i.castSucc‖ ^ 2 - 1) / 2
    else 0

private lemma Cmat_add_transpose {n k : ℕ} (L : FinitePrecisionLanczos n k) :
    L.Cmat + L.Cmatᵀ = L.Qmatᵀ * L.Qmat - 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    FinitePrecisionLanczos.Cmat, Matrix.of_apply, Qmat_transpose_mul_Qmat_apply]
  by_cases hij : i = j
  · subst hij
    rw [real_inner_self_eq_norm_sq]
    simp
  · have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij)
    rcases hlt_or with hlt | hgt
    · have hnot : ¬ j.1 < i.1 := by omega
      simp [hlt, hnot, hij, Ne.symm hij]
    · have hnot : ¬ i.1 < j.1 := by omega
      simp [hgt, hnot, hij, real_inner_comm]

private lemma Cmat_commutator_lower_zero {n k : ℕ} (L : FinitePrecisionLanczos n k)
    {i j : Fin k} (hij : j.1 + 1 < i.1) :
    (L.Tmat * L.Cmat - L.Cmat * L.Tmat) i j = 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ r : Fin k, L.Tmat i r * L.Cmat r j = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r.1 ≤ j.1
    · have hT0 : L.Tmat i r = 0 := by
        simp only [FinitePrecisionLanczos.Tmat, symTridiagonal_apply]
        have h1 : i.1 ≠ r.1 := by omega
        have h2 : i.1 ≠ r.1 + 1 := by omega
        have h3 : i.1 + 1 ≠ r.1 := by omega
        simp [h1, h2, h3]
      rw [hT0, zero_mul]
    · have hC : L.Cmat r j = 0 := by
        simp only [FinitePrecisionLanczos.Cmat, Matrix.of_apply]
        have hnot1 : ¬ r.1 < j.1 := by omega
        have hnot2 : r ≠ j := fun h => hr (le_of_eq (congrArg Fin.val h))
        simp [hnot1, hnot2]
      rw [hC, mul_zero]
  have h2 : ∑ r : Fin k, L.Cmat i r * L.Tmat r j = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : i.1 ≤ r.1
    · have hT0 : L.Tmat r j = 0 := by
        simp only [FinitePrecisionLanczos.Tmat, symTridiagonal_apply]
        have h1 : r.1 ≠ j.1 := by omega
        have h2 : r.1 ≠ j.1 + 1 := by omega
        have h3 : r.1 + 1 ≠ j.1 := by omega
        simp [h1, h2, h3]
      rw [hT0, mul_zero]
    · have hC : L.Cmat i r = 0 := by
        simp only [FinitePrecisionLanczos.Cmat, Matrix.of_apply]
        have hnot1 : ¬ i.1 < r.1 := by omega
        have hnot2 : i ≠ r := fun h => hr (le_of_eq (congrArg Fin.val h))
        simp [hnot1, hnot2]
      rw [hC, zero_mul]
  rw [h1, h2, sub_zero]

private lemma Cmat_commutator_diag {n k : ℕ} (L : FinitePrecisionLanczos n k) (j : Fin k) :
    (L.Tmat * L.Cmat - L.Cmat * L.Tmat) j j =
      (if hj : 0 < j.1 then L.β (j.1 - 1) * ⟪L.q ⟨j.1 - 1, by omega⟩, L.q j.castSucc⟫_ℝ else 0) -
      (if _hj1 : j.1 + 1 < k then L.β j.1 * ⟪L.q j.castSucc, L.q j.succ⟫_ℝ else 0) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ r : Fin k, L.Tmat j r * L.Cmat r j =
      L.α j.1 * ((‖L.q j.castSucc‖ ^ 2 - 1) / 2) +
      (if hj : 0 < j.1 then L.β (j.1 - 1) * ⟪L.q ⟨j.1 - 1, by omega⟩, L.q j.castSucc⟫_ℝ else 0) := by
    have hsplit : ∑ r : Fin k, L.Tmat j r * L.Cmat r j =
        (∑ r : Fin k, if r = j then L.Tmat j r * L.Cmat r j else 0) +
        (∑ r : Fin k, if r.1 + 1 = j.1 then L.Tmat j r * L.Cmat r j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hrj : r = j
      · subst hrj
        simp
      · by_cases hsub : r.1 + 1 = j.1
        · simp [hrj, hsub]
        · have hzero : L.Tmat j r * L.Cmat r j = 0 := by
            by_cases hlt : r.1 < j.1
            · have hT0 : L.Tmat j r = 0 := by
                simp only [FinitePrecisionLanczos.Tmat, symTridiagonal_apply]
                have h1 : j.1 ≠ r.1 := fun h => hrj (Fin.ext h.symm)
                have h2 : j.1 ≠ r.1 + 1 := fun h => hsub h.symm
                have h3 : j.1 + 1 ≠ r.1 := by omega
                simp [h1, h2, h3]
              rw [hT0, zero_mul]
            · have hC0 : L.Cmat r j = 0 := by
                simp only [FinitePrecisionLanczos.Cmat, Matrix.of_apply, hlt, hrj, ↓reduceIte]
              rw [hC0, mul_zero]
          simp [hrj, hsub, hzero]
    rw [hsplit]
    have s1 : (∑ r : Fin k, if r = j then L.Tmat j r * L.Cmat r j else 0) =
        L.α j.1 * ((‖L.q j.castSucc‖ ^ 2 - 1) / 2) := by
      rw [Finset.sum_eq_single j]
      · simp [FinitePrecisionLanczos.Tmat, symTridiagonal_apply, FinitePrecisionLanczos.Cmat]
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ j) h
    have s2 : (∑ r : Fin k, if r.1 + 1 = j.1 then L.Tmat j r * L.Cmat r j else 0) =
        if hj : 0 < j.1 then L.β (j.1 - 1) * ⟪L.q ⟨j.1 - 1, by omega⟩, L.q j.castSucc⟫_ℝ else 0 := by
      by_cases hj : 0 < j.1
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
        · have heq : j.1 = j.1 - 1 + 1 := by omega
          have hlt : j.1 - 1 < j.1 := by omega
          simp only [↓reduceIte, FinitePrecisionLanczos.Tmat, symTridiagonal_apply,
            FinitePrecisionLanczos.Cmat, Matrix.of_apply, hlt]
          have hne : j.1 ≠ j.1 - 1 := by omega
          simp [hne, ← heq]
        · intro r _ hr
          have hv : r.1 ≠ j.1 - 1 := fun h => hr (Fin.ext h)
          have hne : r.1 + 1 ≠ j.1 := by omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : r.1 + 1 ≠ j.1 := by omega
        simp [hne]
    rw [s1, s2]
  have h2 : ∑ r : Fin k, L.Cmat j r * L.Tmat r j =
      ((‖L.q j.castSucc‖ ^ 2 - 1) / 2) * L.α j.1 +
      (if hj1 : j.1 + 1 < k then L.β j.1 * ⟪L.q j.castSucc, L.q j.succ⟫_ℝ else 0) := by
    have hsplit : ∑ r : Fin k, L.Cmat j r * L.Tmat r j =
        (∑ r : Fin k, if r = j then L.Cmat j r * L.Tmat r j else 0) +
        (∑ r : Fin k, if r.1 = j.1 + 1 then L.Cmat j r * L.Tmat r j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hrj : r = j
      · subst hrj
        simp
      · by_cases hsucc : r.1 = j.1 + 1
        · simp [hrj, hsucc]
        · have hzero : L.Cmat j r * L.Tmat r j = 0 := by
            by_cases hlt : j.1 < r.1
            · have hT0 : L.Tmat r j = 0 := by
                simp only [FinitePrecisionLanczos.Tmat, symTridiagonal_apply]
                have h1 : r.1 ≠ j.1 := fun h => hrj (Fin.ext h)
                have h2 : r.1 ≠ j.1 + 1 := hsucc
                have h3 : r.1 + 1 ≠ j.1 := by omega
                simp [h1, h2, h3]
              rw [hT0, mul_zero]
            · have hC0 : L.Cmat j r = 0 := by
                simp only [FinitePrecisionLanczos.Cmat, Matrix.of_apply, hlt, Ne.symm hrj, ↓reduceIte]
              rw [hC0, zero_mul]
          simp [hrj, hsucc, hzero]
    rw [hsplit]
    have s1 : (∑ r : Fin k, if r = j then L.Cmat j r * L.Tmat r j else 0) =
        ((‖L.q j.castSucc‖ ^ 2 - 1) / 2) * L.α j.1 := by
      rw [Finset.sum_eq_single j]
      · simp [FinitePrecisionLanczos.Tmat, symTridiagonal_apply, FinitePrecisionLanczos.Cmat]
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ j) h
    have s2 : (∑ r : Fin k, if r.1 = j.1 + 1 then L.Cmat j r * L.Tmat r j else 0) =
        if hj1 : j.1 + 1 < k then L.β j.1 * ⟪L.q j.castSucc, L.q j.succ⟫_ℝ else 0 := by
      by_cases hj1 : j.1 + 1 < k
      · simp only [hj1, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.1 + 1, hj1⟩]
        · have hlt : j.1 < j.1 + 1 := Nat.lt_succ_self j.1
          simp only [↓reduceIte, FinitePrecisionLanczos.Tmat, symTridiagonal_apply,
            FinitePrecisionLanczos.Cmat, Matrix.of_apply, hlt]
          have hne : j.1 + 1 ≠ j.1 := by omega
          have hq : (⟨j.1 + 1, hj1⟩ : Fin k).castSucc = j.succ := Fin.ext rfl
          simp only [hne, ↓reduceIte, hq]
          ring
        · intro r _ hr
          have hne : r.1 ≠ j.1 + 1 := fun h => hr (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj1, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : r.1 ≠ j.1 + 1 := by omega
        simp [hne]
    rw [s1, s2]
  rw [h1, h2]
  ring

private lemma Cmat_commutator_subdiag {n k : ℕ} (L : FinitePrecisionLanczos n k)
    {j : Fin k} (hj1 : j.1 + 1 < k) :
    (L.Tmat * L.Cmat - L.Cmat * L.Tmat) ⟨j.1 + 1, hj1⟩ j =
      L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2) / 2 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  let jp : Fin k := ⟨j.1 + 1, hj1⟩
  have h1 : ∑ r : Fin k, L.Tmat jp r * L.Cmat r j = L.β j.1 * ((‖L.q j.castSucc‖ ^ 2 - 1) / 2) := by
    rw [Finset.sum_eq_single j]
    · simp only [FinitePrecisionLanczos.Tmat, symTridiagonal_apply, jp,
        FinitePrecisionLanczos.Cmat, Matrix.of_apply]
      have hne : j.1 + 1 ≠ j.1 := by omega
      simp only [hne, ↓reduceIte, lt_irrefl]
    · intro r _ hr
      by_cases hlt : r.1 < j.1
      · have hT0 : L.Tmat jp r = 0 := by
          simp only [FinitePrecisionLanczos.Tmat, symTridiagonal_apply, jp]
          have h1 : j.1 + 1 ≠ r.1 := by omega
          have h2 : j.1 + 1 ≠ r.1 + 1 := by omega
          have h3 : j.1 + 1 + 1 ≠ r.1 := by omega
          simp only [h1, h2, h3, ↓reduceIte]
        rw [hT0, zero_mul]
      · have hC0 : L.Cmat r j = 0 := by
          simp only [FinitePrecisionLanczos.Cmat, Matrix.of_apply, hlt, hr, ↓reduceIte]
        rw [hC0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h2 : ∑ r : Fin k, L.Cmat jp r * L.Tmat r j = L.β j.1 * ((‖L.q j.succ‖ ^ 2 - 1) / 2) := by
    rw [Finset.sum_eq_single jp]
    · simp only [FinitePrecisionLanczos.Tmat, symTridiagonal_apply, jp,
        FinitePrecisionLanczos.Cmat, Matrix.of_apply]
      have hne : j.1 + 1 ≠ j.1 := by omega
      have hlt : ¬ j.1 + 1 < j.1 + 1 := lt_irrefl _
      have hq : (⟨j.1 + 1, hj1⟩ : Fin k).castSucc = j.succ := Fin.ext rfl
      simp only [hlt, hne, ↓reduceIte, hq]
      ring
    · intro r _ hr
      by_cases hlt : jp.1 < r.1
      · have hT0 : L.Tmat r j = 0 := by
          simp only [FinitePrecisionLanczos.Tmat, symTridiagonal_apply, jp] at hlt ⊢
          have h1 : r.1 ≠ j.1 := by omega
          have h2 : r.1 ≠ j.1 + 1 := by omega
          have h3 : r.1 + 1 ≠ j.1 := by omega
          simp only [h1, h2, h3, ↓reduceIte]
        rw [hT0, mul_zero]
      · have hC0 : L.Cmat jp r = 0 := by
          simp only [FinitePrecisionLanczos.Cmat, Matrix.of_apply, hlt, Ne.symm hr, ↓reduceIte]
        rw [hC0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ jp) h
  rw [h1, h2]
  ring

/-- **Paige (1976, 1980) Ritz-Pair Orthogonality Loss Theorem (`paige_1976_ritz_orthogonality_loss_theorem`):**
Given a finite-precision symmetric Lanczos run `L : FinitePrecisionLanczos n k` (`0 < k`), let
`y : Fin k → ℝ` be any unit eigenvector of `T_k *ᵥ y = μ • y` (`∑ j, y j ^ 2 = 1`).
Assume local rounding bounds `‖f_j‖ ≤ ε_F`, `‖q_j‖ ≤ M_q`, normalization defect `|‖q_j‖^2 - 1| ≤ δ_n`,
and two-step orthogonality defect `|⟪q_j, q_{j+1}⟫| ≤ δ_o` for all `j : Fin k`. Then:
`|β_{k-1} · y_{k-1}| · |⟪Q_k *ᵥ y, q_k⟫| ≤ k · M_q · ε_F + |β_{k-1}| · δ_o + ∑_{j + 1 < k} |β_j| · (δ_n + δ_o)`. -/
theorem paige_1976_ritz_orthogonality_loss_theorem {n k : ℕ} (hk : 0 < k)
    (L : FinitePrecisionLanczos n k) {y : Fin k → ℝ} {μ : ℝ}
    (hy_eig : L.Tmat *ᵥ y = μ • y) (hy_norm : ∑ j : Fin k, y j ^ 2 = 1)
    {ε_F M_q δ_n δ_o : ℝ} (hεF : 0 ≤ ε_F) (hMq0 : 0 ≤ M_q)
    (hMq : ∀ j : Fin (k + 1), ‖L.q j‖ ≤ M_q)
    (hf : ∀ j : Fin k, ‖L.f j‖ ≤ ε_F)
    (hnorm : ∀ j : Fin k, |‖L.q j.castSucc‖ ^ 2 - 1| ≤ δ_n)
    (horth : ∀ j : Fin k, |⟪L.q j.castSucc, L.q j.succ⟫_ℝ| ≤ δ_o) :
    let q_last := L.q ⟨k, Nat.lt_succ_self k⟩
    let Qy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (L.Qmat *ᵥ y)
    |L.β (k - 1) * y ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩| * |⟪Qy, q_last⟫_ℝ| ≤
      (k : ℝ) * M_q * ε_F + |L.β (k - 1)| * δ_o +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 + 1 < k), |L.β j.1|) *
          (δ_n + δ_o) := by
  intro q_last Qy
  let K : Matrix (Fin k) (Fin k) ℝ := L.Tmat * L.Cmat - L.Cmat * L.Tmat
  have hquad_zero : dotProduct y (K *ᵥ y) = 0 := by
    have hT_sym : L.Tmatᵀ = L.Tmat := symTridiagonal_transpose L.α L.β
    have hTy : y ᵥ* L.Tmat = μ • y := by
      rw [← hT_sym, Matrix.vecMul_transpose, hy_eig]
    have h1 : dotProduct y ((L.Tmat * L.Cmat) *ᵥ y) = μ * dotProduct y (L.Cmat *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hTy, smul_dotProduct, smul_eq_mul]
    have h2 : dotProduct y ((L.Cmat * L.Tmat) *ᵥ y) = μ * dotProduct y (L.Cmat *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, hy_eig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    calc dotProduct y (K *ᵥ y)
        = dotProduct y ((L.Tmat * L.Cmat) *ᵥ y) - dotProduct y ((L.Cmat * L.Tmat) *ᵥ y) := by
          simp [K, Matrix.sub_mulVec, dotProduct_sub]
      _ = 0 := by rw [h1, h2, sub_self]
  have hK_skew : K - Kᵀ = (L.Qmatᵀ * L.Rmat - L.Rmatᵀ * L.Qmat) +
      (L.Qmatᵀ * L.Fmat - L.Fmatᵀ * L.Qmat) := by
    have hcomm := paige_gram_commutator_identity L
    have hC := Cmat_add_transpose L
    have hKT : Kᵀ = L.Cmatᵀ * L.Tmat - L.Tmat * L.Cmatᵀ := by
      simp only [K, Matrix.transpose_sub, Matrix.transpose_mul, FinitePrecisionLanczos.Tmat,
        symTridiagonal_transpose]
    have hLHS : K - Kᵀ = L.Tmat * (L.Cmat + L.Cmatᵀ) - (L.Cmat + L.Cmatᵀ) * L.Tmat := by
      dsimp only [K]
      rw [hKT, Matrix.mul_add, Matrix.add_mul]
      abel
    rw [hLHS, hC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      sub_sub_sub_cancel_right]
    have hcomm' : L.Tmat * (L.Qmatᵀ * L.Qmat) - (L.Qmatᵀ * L.Qmat) * L.Tmat =
        -(L.Rmatᵀ * L.Qmat - L.Qmatᵀ * L.Rmat + (L.Fmatᵀ * L.Qmat - L.Qmatᵀ * L.Fmat)) := by
      rw [← hcomm]
      abel
    rw [hcomm']
    abel
  let kLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hQy_inner : ⟪Qy, q_last⟫_ℝ = ∑ i : Fin k, y i * ⟪L.q i.castSucc, q_last⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp only [Qy, Matrix.mulVec, dotProduct, FinitePrecisionLanczos.Qmat, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hK_split : dotProduct y (K *ᵥ y) =
      (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then y i * y j * K i j else 0) +
      (∑ j : Fin k, y j * y j * K j j) +
      (∑ i : Fin k, ∑ j : Fin k, if j.1 < i.1 then y i * y j * K i j else 0) := by
    rw [dotProduct]
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hsplit_inner : ∀ i : Fin k, ∑ j : Fin k, y i * (K i j * y j) =
        (∑ j : Fin k, if i.1 < j.1 then y i * y j * K i j else 0) +
        (y i * y i * K i i) +
        (∑ j : Fin k, if j.1 < i.1 then y i * y j * K i j else 0) := by
      intro i
      have hdiag : y i * y i * K i i = ∑ j : Fin k, if i = j then y i * y j * K i j else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp; ring
      · rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hnot : ¬ j.1 < i.1 := by omega
          simp [hij, hlt, hnot]; ring
        · have hnot : ¬ i.1 < j.1 := by omega
          simp [hij, hgt, hnot]; ring
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
  have hupper_eq : (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then y i * y j * K i j else 0) =
      (∑ i : Fin k, ∑ j : Fin k, if j.1 < i.1 then y i * y j * K i j else 0) +
      (∑ i : Fin k, if i.1 < kLast.1 then
        y i * y kLast * (L.β (k - 1) * ⟪L.q i.castSucc, q_last⟫_ℝ) else 0) +
      (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
        y i * y j * (⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ) else 0) := by
    have hK_lt : ∀ i j : Fin k, i.1 < j.1 →
        K i j = K j i +
          (if j = kLast then L.β (k - 1) * ⟪L.q i.castSucc, q_last⟫_ℝ else 0) +
          (⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ) := by
      intro i j hij
      have hskew_ij := congrFun (congrFun hK_skew i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
        Qmat_transpose_mul_Rmat_apply, Qmat_transpose_mul_Fmat_apply] at hskew_ij
      have hRi : (L.Qmatᵀ * L.Rmat) j i = 0 := by
        rw [Qmat_transpose_mul_Rmat_apply]
        have hne : i.1 + 1 ≠ k := by omega
        simp [hne]
      have hj_eq : (j.1 + 1 = k) ↔ (j = kLast) := by
        simp [kLast, Fin.ext_iff]
        omega
      have hFT_ij : (L.Fmatᵀ * L.Qmat) i j = ⟪L.f i, L.q j.castSucc⟫_ℝ := by
        rw [← Matrix.transpose_transpose (L.Fmatᵀ * L.Qmat), Matrix.transpose_mul,
          Matrix.transpose_transpose]
        simp only [Matrix.transpose_apply, Qmat_transpose_mul_Fmat_apply]
        exact real_inner_comm _ _
      have hR_j' : (if j.1 + 1 = k then L.β (k - 1) * ⟪L.q i.castSucc, L.q ⟨k, Nat.lt_succ_self k⟩⟫_ℝ
          else 0) = if j = kLast then L.β (k - 1) * ⟪L.q i.castSucc, q_last⟫_ℝ else 0 := by
        by_cases hj : j = kLast
        · have hj1 : j.1 + 1 = k := hj_eq.mpr hj
          subst hj
          dsimp only [q_last]
          simp only [hj1, ↓reduceIte]
        · have hj1 : j.1 + 1 ≠ k := fun h => hj (hj_eq.mp h)
          rw [ite_eq_right_iff.mpr fun h => absurd h hj1,
            ite_eq_right_iff.mpr fun h => absurd h hj]
      have hRT_ji : (L.Rmatᵀ * L.Qmat) i j = (L.Qmatᵀ * L.Rmat) j i := by
        rw [← Matrix.transpose_transpose (L.Rmatᵀ * L.Qmat), Matrix.transpose_mul,
          Matrix.transpose_transpose]
        rfl
      rw [hRT_ji, hRi, hR_j', hFT_ij, sub_zero] at hskew_ij
      linarith
    have hsplit : (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then y i * y j * K i j else 0) =
        (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then y i * y j * K j i else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
          y i * y j * (if j = kLast then L.β (k - 1) * ⟪L.q i.castSucc, q_last⟫_ℝ else 0) else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
          y i * y j * (⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i.1 < j.1
      · simp only [hij, ↓reduceIte, hK_lt i j hij]
        ring
      · simp [hij]
    have hswap1 : (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then y i * y j * K j i else 0) =
        (∑ i : Fin k, ∑ j : Fin k, if j.1 < i.1 then y i * y j * K i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    have hlast_sum : (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
          y i * y j * (if j = kLast then L.β (k - 1) * ⟪L.q i.castSucc, q_last⟫_ℝ else 0) else 0) =
        (∑ i : Fin k, if i.1 < kLast.1 then
          y i * y kLast * (L.β (k - 1) * ⟪L.q i.castSucc, q_last⟫_ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single kLast]
      · by_cases hi : i.1 < kLast.1 <;> simp [hi]
      · intro j _ hj
        by_cases hij : i.1 < j.1 <;> simp [hij, hj]
      · intro h; exact absurd (Finset.mem_univ kLast) h
    rw [hsplit, hswap1, hlast_sum]
  have hlower_eq : 2 * (∑ i : Fin k, ∑ j : Fin k, if j.1 < i.1 then y i * y j * K i j else 0) =
      ∑ j : Fin k, if hj : j.1 + 1 < k then
        y ⟨j.1 + 1, hj⟩ * y j * (L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2)) else 0 := by
    have honly : ∀ i : Fin k, (∑ j : Fin k, if j.1 < i.1 then y i * y j * K i j else 0) =
        if hi : 0 < i.1 then y i * y ⟨i.1 - 1, by omega⟩ * K i ⟨i.1 - 1, by omega⟩ else 0 := by
      intro i
      by_cases hi : 0 < i.1
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · have hlt : i.1 - 1 < i.1 := by omega
          simp [hlt]
        · intro j _ hj
          by_cases hlt : j.1 < i.1
          · have hj1 : j.1 + 1 < i.1 := by
              have hne : j.1 ≠ i.1 - 1 := fun h => hj (Fin.ext h)
              omega
            simp only [hlt, ↓reduceIte]
            dsimp only [K]
            rw [Cmat_commutator_lower_zero L hj1]
            ring
          · simp [hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ j.1 < i.1 := by omega
        simp [hnot]
    simp_rw [honly]
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => 0 < i.1)]
    have h0_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ 0 < i.1),
        2 * (if hi : 0 < i.1 then y i * y ⟨i.1 - 1, by omega⟩ * K i ⟨i.1 - 1, by omega⟩ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot := (Finset.mem_filter.mp hi).2
      simp [hnot]
    rw [h0_sum, add_zero]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 + 1 < k)]
    have h1_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 + 1 < k),
        if hj : j.1 + 1 < k then
          y ⟨j.1 + 1, hj⟩ * y j * (L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnot := (Finset.mem_filter.mp hj).2
      simp [hnot]
    rw [h1_sum, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.1 + 1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro j hj
      have hj1 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro i hi
      have hi_pos : 0 < i.1 := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro j hj
      have hj1 : j.1 + 1 < k := (Finset.mem_filter.mp hj).2
      simp only [hj1, ↓reduceDIte]
      have hi_pos : 0 < (⟨j.1 + 1, hj1⟩ : Fin k).1 := by dsimp; omega
      simp only [hi_pos, ↓reduceDIte]
      have hpred : (⟨(⟨j.1 + 1, hj1⟩ : Fin k).1 - 1, by omega⟩ : Fin k) = j :=
        Fin.ext (by simp)
      rw [hpred]
      have hK_sub := Cmat_commutator_subdiag L (j := j) hj1
      have hK_eq : K ⟨j.1 + 1, hj1⟩ j =
          L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2) / 2 := hK_sub
      rw [hK_eq]
      ring
  have hmain_eq : L.β (k - 1) * y kLast * ⟪Qy, q_last⟫_ℝ =
      y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ -
      (∑ j : Fin k, if hj : j.1 + 1 < k then
        y ⟨j.1 + 1, hj⟩ * y j * (L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2)) else 0) -
      (∑ j : Fin k, y j * y j * K j j) -
      (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
        y i * y j * (⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ) else 0) := by
    have hlast_full : L.β (k - 1) * y kLast * ⟪Qy, q_last⟫_ℝ -
        y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ =
        ∑ i : Fin k, if i.1 < kLast.1 then
          y i * y kLast * (L.β (k - 1) * ⟪L.q i.castSucc, q_last⟫_ℝ) else 0 := by
      rw [hQy_inner, Finset.mul_sum]
      have hsplit_k : (∑ i : Fin k, L.β (k - 1) * y kLast * (y i * ⟪L.q i.castSucc, q_last⟫_ℝ)) =
          (∑ i : Fin k, if i.1 < kLast.1 then
            y i * y kLast * (L.β (k - 1) * ⟪L.q i.castSucc, q_last⟫_ℝ) else 0) +
          y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ := by
        have hkterm : y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ =
            ∑ i : Fin k, if i = kLast then
              L.β (k - 1) * y kLast * (y i * ⟪L.q i.castSucc, q_last⟫_ℝ) else 0 := by
          rw [Finset.sum_eq_single kLast]
          · simp; ring
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ kLast) h
        rw [hkterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hik : i = kLast
        · subst hik; simp
        · have hlt : i.1 < kLast.1 := by
            have := i.2
            have hne := Fin.val_ne_of_ne hik
            dsimp [kLast] at hne ⊢
            omega
          simp [hik, hlt]; ring
      linarith
    have hsum0 := hquad_zero
    rw [hK_split, hupper_eq] at hsum0
    linarith [hlast_full, hlower_eq]
  have hy_sq_le : ∀ j : Fin k, y j ^ 2 ≤ 1 := fun j => by
    have := Finset.single_le_sum (fun r _ => sq_nonneg (y r)) (Finset.mem_univ j)
    linarith
  have hterm1 : |y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ| ≤
      |L.β (k - 1)| * δ_o := by
    have h1 : |y kLast * y kLast| = y kLast ^ 2 := by
      rw [← sq, abs_sq]
    have h2 : y kLast ^ 2 ≤ 1 := hy_sq_le kLast
    have hq_eq : kLast.succ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp [kLast]; omega)
    have ho : |⟪L.q kLast.castSucc, q_last⟫_ℝ| ≤ δ_o := by
      dsimp only [q_last]
      rw [← hq_eq]
      exact horth kLast
    calc |y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ|
        = y kLast ^ 2 * |L.β (k - 1)| * |⟪L.q kLast.castSucc, q_last⟫_ℝ| := by
          simp only [abs_mul, h1]
      _ ≤ 1 * |L.β (k - 1)| * δ_o := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) ho (abs_nonneg _)
            (by positivity)
      _ = |L.β (k - 1)| * δ_o := by ring
  have hterm2 : |∑ j : Fin k, if hj : j.1 + 1 < k then
        y ⟨j.1 + 1, hj⟩ * y j * (L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2)) else 0| ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 + 1 < k), |L.β j.1|) * δ_n := by
    rw [Finset.sum_filter, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hj1 : j.1 + 1 < k
    · simp only [hj1, ↓reduceDIte, ↓reduceIte]
      let jNext : Fin k := ⟨j.1 + 1, hj1⟩
      have hdiff : |‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2| ≤ 2 * δ_n := by
        have h1 := hnorm j
        have h2 := hnorm jNext
        have hq : jNext.castSucc = j.succ := Fin.ext rfl
        rw [hq] at h2
        calc |‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2|
            = |(‖L.q j.castSucc‖ ^ 2 - 1) - (‖L.q j.succ‖ ^ 2 - 1)| := by ring_nf
          _ ≤ |‖L.q j.castSucc‖ ^ 2 - 1| + |‖L.q j.succ‖ ^ 2 - 1| := abs_sub _ _
          _ ≤ δ_n + δ_n := add_le_add h1 h2
          _ = 2 * δ_n := by ring
      have hyy : 2 * |y jNext * y j| ≤ 1 := by
        have hsq : 2 * |y jNext * y j| ≤ y jNext ^ 2 + y j ^ 2 := by
          rw [abs_mul, two_mul, ← sq_abs (y jNext), ← sq_abs (y j)]
          nlinarith [sq_nonneg (|y jNext| - |y j|)]
        have hne : jNext ≠ j := fun h => by
          have := congrArg Fin.val h
          dsimp [jNext] at this
          omega
        have hsub : y jNext ^ 2 + y j ^ 2 ≤ ∑ r : Fin k, y r ^ 2 :=
          Finset.add_le_sum (s := Finset.univ) (f := fun r : Fin k => y r ^ 2)
            (fun r _ => sq_nonneg (y r)) (Finset.mem_univ jNext) (Finset.mem_univ j) hne
        linarith
      have hδn : 0 ≤ δ_n := (abs_nonneg _).trans (hnorm j)
      calc |y jNext * y j * (L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2))|
          = |y jNext * y j| * |L.β j.1| * |‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2| := by
            simp only [abs_mul]; ring
        _ ≤ |y jNext * y j| * |L.β j.1| * (2 * δ_n) := by
            gcongr
        _ = (2 * |y jNext * y j|) * (|L.β j.1| * δ_n) := by ring
        _ ≤ 1 * (|L.β j.1| * δ_n) := by
            exact mul_le_mul_of_nonneg_right hyy (mul_nonneg (abs_nonneg _) hδn)
        _ = |L.β j.1| * δ_n := one_mul _
    · simp [hj1]
  have hterm3 : |∑ j : Fin k, y j * y j * K j j| ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 + 1 < k), |L.β j.1|) * δ_o := by
    have hKjj : (∑ j : Fin k, y j * y j * K j j) =
        ∑ j : Fin k, if hj : j.1 + 1 < k then
          (y ⟨j.1 + 1, hj⟩ ^ 2 - y j ^ 2) * (L.β j.1 * ⟪L.q j.castSucc, L.q j.succ⟫_ℝ) else 0 := by
      have h1 : ∀ j : Fin k, y j * y j * K j j =
          (if hj : 0 < j.1 then y j ^ 2 * (L.β (j.1 - 1) * ⟪L.q ⟨j.1 - 1, by omega⟩, L.q j.castSucc⟫_ℝ) else 0) -
          (if hj1 : j.1 + 1 < k then y j ^ 2 * (L.β j.1 * ⟪L.q j.castSucc, L.q j.succ⟫_ℝ) else 0) := by
        intro j
        dsimp only [K]
        rw [Cmat_commutator_diag L j]
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib]
      have hpos_sum : (∑ j : Fin k, if hj : 0 < j.1 then
            y j ^ 2 * (L.β (j.1 - 1) * ⟪L.q ⟨j.1 - 1, by omega⟩, L.q j.castSucc⟫_ℝ) else 0) =
          ∑ j : Fin k, if hj1 : j.1 + 1 < k then
            y ⟨j.1 + 1, hj1⟩ ^ 2 * (L.β j.1 * ⟪L.q j.castSucc, L.q j.succ⟫_ℝ) else 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => 0 < j.1)]
        have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ 0 < j.1), if hj : 0 < j.1 then
            y j ^ 2 * (L.β (j.1 - 1) * ⟪L.q ⟨j.1 - 1, by omega⟩, L.q j.castSucc⟫_ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp [(Finset.mem_filter.mp hj).2]
        rw [hz, add_zero]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 + 1 < k)]
        have hz2 : (∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 + 1 < k), if hj1 : j.1 + 1 < k then
            y ⟨j.1 + 1, hj1⟩ ^ 2 * (L.β j.1 * ⟪L.q j.castSucc, L.q j.succ⟫_ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp [(Finset.mem_filter.mp hj).2]
        rw [hz2, add_zero]
        refine Finset.sum_bij (fun j hj => ⟨j.1 + 1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro j hj
          have hj1 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · intro j hj
          have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro j hj
          have hj1 := (Finset.mem_filter.mp hj).2
          have hpos : 0 < (⟨j.1 + 1, hj1⟩ : Fin k).1 := by dsimp; omega
          simp only [hj1, hpos, ↓reduceDIte]
          congr 1
      rw [hpos_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj1 : j.1 + 1 < k
      · simp [hj1]; ring
      · simp [hj1]
    rw [hKjj, Finset.sum_filter, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hj1 : j.1 + 1 < k
    · simp only [hj1, ↓reduceDIte, ↓reduceIte]
      have hdiff : |y ⟨j.1 + 1, hj1⟩ ^ 2 - y j ^ 2| ≤ 1 := by
        have h1 := hy_sq_le ⟨j.1 + 1, hj1⟩
        have h2 := hy_sq_le j
        rw [abs_le]
        constructor <;> linarith [sq_nonneg (y ⟨j.1 + 1, hj1⟩), sq_nonneg (y j)]
      have ho := horth j
      calc |(y ⟨j.1 + 1, hj1⟩ ^ 2 - y j ^ 2) * (L.β j.1 * ⟪L.q j.castSucc, L.q j.succ⟫_ℝ)|
          = |y ⟨j.1 + 1, hj1⟩ ^ 2 - y j ^ 2| * |L.β j.1| * |⟪L.q j.castSucc, L.q j.succ⟫_ℝ| := by
            simp only [abs_mul]; ring
        _ ≤ 1 * |L.β j.1| * δ_o := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)) ho (abs_nonneg _)
              (mul_nonneg zero_le_one (abs_nonneg _))
        _ = |L.β j.1| * δ_o := by ring
    · simp [hj1]
  have hterm4 : |∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
        y i * y j * (⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ) else 0| ≤
      (k : ℝ) * M_q * ε_F := by
    have hpt : ∀ i j : Fin k,
        |⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ| ≤ 2 * M_q * ε_F := by
      intro i j
      have h1 : |⟪L.q i.castSucc, L.f j⟫_ℝ| ≤ M_q * ε_F := by
        calc |⟪L.q i.castSucc, L.f j⟫_ℝ|
            ≤ ‖L.q i.castSucc‖ * ‖L.f j‖ := abs_real_inner_le_norm _ _
          _ ≤ M_q * ε_F := mul_le_mul (hMq _) (hf _) (norm_nonneg _) hMq0
      have h2 : |⟪L.f i, L.q j.castSucc⟫_ℝ| ≤ M_q * ε_F := by
        calc |⟪L.f i, L.q j.castSucc⟫_ℝ|
            ≤ ‖L.f i‖ * ‖L.q j.castSucc‖ := abs_real_inner_le_norm _ _
          _ ≤ ε_F * M_q := mul_le_mul (hf _) (hMq _) (norm_nonneg _) hεF
          _ = M_q * ε_F := mul_comm _ _
      calc |⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ|
          ≤ |⟪L.q i.castSucc, L.f j⟫_ℝ| + |⟪L.f i, L.q j.castSucc⟫_ℝ| := abs_sub _ _
        _ ≤ M_q * ε_F + M_q * ε_F := add_le_add h1 h2
        _ = 2 * M_q * ε_F := by ring
    have hsum_abs : |∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
          y i * y j * (⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ) else 0| ≤
        (2 * M_q * ε_F) * (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then |y i| * |y j| else 0) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hij : i.1 < j.1
      · simp only [hij, ↓reduceIte, abs_mul]
        calc |y i| * |y j| * |⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ|
            ≤ |y i| * |y j| * (2 * M_q * ε_F) :=
              mul_le_mul_of_nonneg_left (hpt i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = 2 * M_q * ε_F * (|y i| * |y j|) := by ring
      · simp [hij]
    have hlt_sq : 2 * (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then |y i| * |y j| else 0) ≤
        (∑ i : Fin k, |y i|) ^ 2 := by
      have hswap : (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then |y i| * |y j| else 0) =
          (∑ i : Fin k, ∑ j : Fin k, if j.1 < i.1 then |y i| * |y j| else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        simp [mul_comm]
      have hsq : (∑ i : Fin k, |y i|) ^ 2 =
          (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then |y i| * |y j| else 0) +
          (∑ i : Fin k, |y i| * |y i|) +
          (∑ i : Fin k, ∑ j : Fin k, if j.1 < i.1 then |y i| * |y j| else 0) := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdiag : |y i| * |y i| = ∑ j : Fin k, if i = j then |y i| * |y j| else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij) with hlt | hgt
          · have hnot : ¬ j.1 < i.1 := by omega
            simp [hij, hlt, hnot]
          · have hnot : ¬ i.1 < j.1 := by omega
            simp [hij, hgt, hnot]
      have hdiag_nn : 0 ≤ ∑ i : Fin k, |y i| * |y i| :=
        Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    have hcs : (∑ i : Fin k, |y i|) ^ 2 ≤ (k : ℝ) := by
      let ones : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ => (1 : ℝ))
      let absy : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => |y i|)
      have hinner : ⟪ones, absy⟫_ℝ = ∑ i : Fin k, |y i| := by
        simp [ones, absy, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have h1n : ‖ones‖ ^ 2 = (k : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [ones]
      have h2n : ‖absy‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [absy, Real.norm_eq_abs, abs_abs, sq_abs]
        exact hy_norm
      have hle := abs_real_inner_le_norm ones absy
      rw [hinner, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (y i))] at hle
      have hsum_nn : 0 ≤ ∑ i : Fin k, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg (y i)
      have hsq : (∑ i : Fin k, |y i|) ^ 2 ≤ (‖ones‖ * ‖absy‖) ^ 2 := by
        nlinarith [norm_nonneg ones, norm_nonneg absy]
      rw [mul_pow, h1n, h2n, mul_one] at hsq
      exact hsq
    calc |∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
          y i * y j * (⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ) else 0|
        ≤ (2 * M_q * ε_F) * (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then |y i| * |y j| else 0) :=
          hsum_abs
      _ = M_q * ε_F * (2 * (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then |y i| * |y j| else 0)) := by
          ring
      _ ≤ M_q * ε_F * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (hlt_sq.trans hcs) (mul_nonneg hMq0 hεF)
      _ = (k : ℝ) * M_q * ε_F := by ring
  have hcomb : |L.β (k - 1) * y kLast * ⟪Qy, q_last⟫_ℝ| ≤
      |y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ| +
      |∑ j : Fin k, if hj : j.1 + 1 < k then
        y ⟨j.1 + 1, hj⟩ * y j * (L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2)) else 0| +
      |∑ j : Fin k, y j * y j * K j j| +
      |∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
        y i * y j * (⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ) else 0| := by
    rw [hmain_eq]
    have h1 := abs_sub
      (y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ -
        (∑ j : Fin k, if hj : j.1 + 1 < k then
          y ⟨j.1 + 1, hj⟩ * y j * (L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2)) else 0) -
        (∑ j : Fin k, y j * y j * K j j))
      (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then
        y i * y j * (⟪L.q i.castSucc, L.f j⟫_ℝ - ⟪L.f i, L.q j.castSucc⟫_ℝ) else 0)
    have h2 := abs_sub
      (y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ -
        (∑ j : Fin k, if hj : j.1 + 1 < k then
          y ⟨j.1 + 1, hj⟩ * y j * (L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2)) else 0))
      (∑ j : Fin k, y j * y j * K j j)
    have h3 := abs_sub
      (y kLast * y kLast * L.β (k - 1) * ⟪L.q kLast.castSucc, q_last⟫_ℝ)
      (∑ j : Fin k, if hj : j.1 + 1 < k then
        y ⟨j.1 + 1, hj⟩ * y j * (L.β j.1 * (‖L.q j.castSucc‖ ^ 2 - ‖L.q j.succ‖ ^ 2)) else 0)
    linarith
  rw [← abs_mul]
  have hsum_add : (k : ℝ) * M_q * ε_F + |L.β (k - 1)| * δ_o +
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 + 1 < k), |L.β j.1|) * (δ_n + δ_o) =
      |L.β (k - 1)| * δ_o +
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 + 1 < k), |L.β j.1|) * δ_n +
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 + 1 < k), |L.β j.1|) * δ_o +
      (k : ℝ) * M_q * ε_F := by ring
  rw [hsum_add]
  exact hcomb.trans (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4)

/-- **Paige Single-Step Normalization Orthogonality Bound (`paige_single_step_orthogonality_bound`):**
At step `j : Fin k` with `0 < L.β j.1`, dividing the perturbed three-term residual by `L.β j.1`
yields `|⟪q_i, q_{j+1}⟫| ≤ (|⟪q_i, A q_j - α_j q_j - β_{j-1} q_{j-1}⟫| + ‖q_i‖ ‖f_j‖) / L.β j.1`,
hence `‖Q_kᵀ *ᵥ q_{j+1}‖ ≤ (√k * (η_orth + M_q * ε_F)) / L.β j.1` when the pre-normalized residual
inner product is bounded by `η_orth` (the `v_{k+1}^T Q_k = O(ε ‖A‖ / β_k)` scaling). -/
theorem paige_single_step_orthogonality_bound {n k : ℕ} (L : FinitePrecisionLanczos n k)
    (j : Fin k) (hβ : 0 < L.β j.1) {η_orth M_q ε_F : ℝ}
    (hMq : ∀ i : Fin k, ‖L.q i.castSucc‖ ≤ M_q)
    (hf : ‖L.f j‖ ≤ ε_F)
    (hpre : ∀ i : Fin k,
      |⟪L.q i.castSucc, L.A.toEuclideanLin (L.q j.castSucc) -
        (if hj : 0 < j.1 then L.β (j.1 - 1) • L.q ⟨j.1 - 1, by omega⟩ else 0) -
        L.α j.1 • L.q j.castSucc⟫_ℝ| ≤ η_orth) :
    (∀ i : Fin k,
      |⟪L.q i.castSucc, L.q j.succ⟫_ℝ| ≤ (η_orth + M_q * ε_F) / L.β j.1) ∧
    ‖WithLp.toLp 2 (fun i : Fin k => ⟪L.q i.castSucc, L.q j.succ⟫_ℝ)‖ ≤
      Real.sqrt k * ((η_orth + M_q * ε_F) / L.β j.1) := by
  have hres_eq : L.β j.1 • L.q j.succ =
      (L.A.toEuclideanLin (L.q j.castSucc) -
        (if hj : 0 < j.1 then L.β (j.1 - 1) • L.q ⟨j.1 - 1, by omega⟩ else 0) -
        L.α j.1 • L.q j.castSucc) - L.f j := by
    have hr := L.recurrence j
    rw [hr]
    abel
  have hpt : ∀ i : Fin k, |⟪L.q i.castSucc, L.q j.succ⟫_ℝ| ≤ (η_orth + M_q * ε_F) / L.β j.1 := by
    intro i
    have hinner := congrArg (fun z => ⟪L.q i.castSucc, z⟫_ℝ) hres_eq
    rw [inner_smul_right, inner_sub_right] at hinner
    have hmul : L.β j.1 * |⟪L.q i.castSucc, L.q j.succ⟫_ℝ| ≤ η_orth + M_q * ε_F := by
      have h1 : |L.β j.1 * ⟪L.q i.castSucc, L.q j.succ⟫_ℝ| =
          L.β j.1 * |⟪L.q i.castSucc, L.q j.succ⟫_ℝ| := by
        rw [abs_mul, abs_of_pos hβ]
      rw [← h1, hinner]
      have h2 := abs_sub
        ⟪L.q i.castSucc, L.A.toEuclideanLin (L.q j.castSucc) -
          (if hj : 0 < j.1 then L.β (j.1 - 1) • L.q ⟨j.1 - 1, by omega⟩ else 0) -
          L.α j.1 • L.q j.castSucc⟫_ℝ
        ⟪L.q i.castSucc, L.f j⟫_ℝ
      have h3 : |⟪L.q i.castSucc, L.f j⟫_ℝ| ≤ M_q * ε_F := by
        calc |⟪L.q i.castSucc, L.f j⟫_ℝ|
            ≤ ‖L.q i.castSucc‖ * ‖L.f j‖ := abs_real_inner_le_norm _ _
          _ ≤ M_q * ε_F := mul_le_mul (hMq i) hf (norm_nonneg _) (le_trans (norm_nonneg _) (hMq i))
      exact h2.trans (add_le_add (hpre i) h3)
    exact (le_div_iff₀' hβ).mpr hmul
  refine ⟨hpt, ?_⟩
  let B := (η_orth + M_q * ε_F) / L.β j.1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hpt ⟨0, Nat.zero_lt_of_lt j.2⟩)
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsum_le : (∑ i : Fin k, ‖⟪L.q i.castSucc, L.q j.succ⟫_ℝ‖ ^ 2) ≤ (k : ℝ) * B ^ 2 := by
    calc (∑ i : Fin k, ‖⟪L.q i.castSucc, L.q j.succ⟫_ℝ‖ ^ 2)
        ≤ ∑ _i : Fin k, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg ⟪L.q i.castSucc, L.q j.succ⟫_ℝ, hpt i]) (hpt i)
      _ = (k : ℝ) * B ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin k, ‖⟪L.q i.castSucc, L.q j.succ⟫_ℝ‖ ^ 2)
      ≤ Real.sqrt ((k : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt k * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg k) _
    _ = Real.sqrt k * B := by rw [Real.sqrt_sq hB0]

end PaigeOrthogonalityLoss

/-! ## Section 3: Greenbaum (1989) Backward-Stability & Cluster Equivalence -/

section GreenbaumCluster

/-- **Ritz Eigenvalue Spectral Proximity (`paige_greenbaum_ritz_eigenvalue_proximity`):**
For any symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ` (`hA : A.IsHermitian`) and any
finite-precision Lanczos run `L` with `L.A = A`, every eigenpair `T_k *ᵥ y = μ • y` with
`Qy = Q_k *ᵥ y ≠ 0` has an eigenvalue `λ = hA.eigenvalues i` of `A` within distance
`(|β_{k-1} y_{k-1}| · ‖q_k‖ + ‖F_k y‖) / ‖Qy‖` of `μ`. -/
theorem paige_greenbaum_ritz_eigenvalue_proximity {n k : ℕ} (hk : 0 < k)
    (L : FinitePrecisionLanczos n k) (hA : L.A.IsHermitian) {y : Fin k → ℝ} {μ : ℝ}
    (hy_eig : L.Tmat *ᵥ y = μ • y)
    (hQy_ne : WithLp.toLp 2 (L.Qmat *ᵥ y) ≠ 0) :
    let q_last := L.q ⟨k, Nat.lt_succ_self k⟩
    let Qy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (L.Qmat *ᵥ y)
    let Fy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (L.Fmat *ᵥ y)
    ∃ i : Fin n, |μ - hA.eigenvalues i| ≤
      (|L.β (k - 1) * y ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩| * ‖q_last‖ + ‖Fy‖) / ‖Qy‖ := by
  intro q_last Qy Fy
  have hres_vec : L.A.toEuclideanLin Qy - μ • Qy =
      (L.β (k - 1) * y ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) • q_last + Fy := by
    apply WithLp.ofLp_injective 2
    ext r
    have hMat := congrFun (congrArg (fun M => M *ᵥ y) (finitePrecisionLanczos_matrix_equation L)) r
    simp only [Matrix.add_mulVec] at hMat
    have hTy : (L.Qmat * L.Tmat) *ᵥ y = μ • (L.Qmat *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, hy_eig, Matrix.mulVec_smul]
    have hRy : (L.Rmat *ᵥ y) r =
        (L.β (k - 1) * y ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) * q_last.ofLp r := by
      rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩]
      · have hk1 : k - 1 + 1 = k := by omega
        simp [FinitePrecisionLanczos.Rmat, q_last, hk1]
        ring
      · intro j _ hj
        have hne : j.1 + 1 ≠ k := fun h => hj (Fin.ext (by dsimp; omega))
        simp [FinitePrecisionLanczos.Rmat, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hTy] at hMat
    rw [← Matrix.mulVec_mulVec] at hMat
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add]
    dsimp only [Qy, Fy]
    rw [hMat, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hRy]
    change μ * (L.Qmat *ᵥ y) r +
        (L.β (k - 1) * y ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) * q_last.ofLp r +
        (L.Fmat *ᵥ y) r - μ * (L.Qmat *ᵥ y) r =
      L.β (k - 1) * y ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ * q_last.ofLp r + (L.Fmat *ᵥ y) r
    ring
  have hres_norm : ‖L.A.toEuclideanLin Qy - μ • Qy‖ ≤
      |L.β (k - 1) * y ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩| * ‖q_last‖ + ‖Fy‖ := by
    rw [hres_vec]
    exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
  have hspec_decomp : ‖L.A.toEuclideanLin Qy - μ • Qy‖ ^ 2 =
      ∑ i : Fin n, (hA.eigenvalues i - μ) ^ 2 * ‖⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ (Fin n)), Qy⟫_ℝ‖ ^ 2 := by
    let b := hA.eigenvectorBasis
    rw [← b.repr.norm_map (L.A.toEuclideanLin Qy - μ • Qy), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrep : (b.repr (L.A.toEuclideanLin Qy - μ • Qy)).ofLp i =
        (hA.eigenvalues i - μ) * (b.repr Qy).ofLp i := by
      have hAi : (b.repr (L.A.toEuclideanLin Qy)).ofLp i = hA.eigenvalues i * (b.repr Qy).ofLp i := by
        have hrepr_sym : Qy = ∑ j : Fin n, (b.repr Qy).ofLp j • b j := by
          simp_rw [b.repr_apply_apply]
          exact (b.sum_repr' Qy).symm
        conv_lhs => rw [hrepr_sym, map_sum]
        simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        have hAeig : ∀ j : Fin n, L.A.toEuclideanLin (b j) = hA.eigenvalues j • b j := by
          intro j
          apply WithLp.ofLp_injective 2
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hA.mulVec_eigenvectorBasis j
        have hterm : ∀ j : Fin n, (b.repr Qy).ofLp j * (b.repr (L.A.toEuclideanLin (b j))).ofLp i =
            if j = i then hA.eigenvalues i * (b.repr Qy).ofLp i else 0 := by
          intro j
          rw [hAeig j, map_smul, PiLp.smul_apply, smul_eq_mul]
          simp only [b.repr_apply_apply]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one]
            ring
          · simp only [hji, ↓reduceIte]
            rw [b.orthonormal.2 (Ne.symm hji), mul_zero, mul_zero]
        simp_rw [hterm]
        simp
      rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hAi]
      ring
    rw [hrep, Real.norm_eq_abs, sq_abs, mul_pow, b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hQy_sq : ‖Qy‖ ^ 2 =
      ∑ i : Fin n, ‖⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ (Fin n)), Qy⟫_ℝ‖ ^ 2 := by
    let b := hA.eigenvectorBasis
    rw [← b.repr.norm_map Qy, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b.repr_apply_apply, b]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exfalso
    apply hQy_ne
    apply WithLp.ofLp_injective 2
    ext i; exact Fin.elim0 i
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => |μ - hA.eigenvalues i|)
    Finset.univ_nonempty
  have hmin_le : |μ - hA.eigenvalues i₀| ^ 2 * ‖Qy‖ ^ 2 ≤ ‖L.A.toEuclideanLin Qy - μ • Qy‖ ^ 2 := by
    rw [hQy_sq, hspec_decomp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle := hi₀.2 i (Finset.mem_univ i)
    have hab : |μ - hA.eigenvalues i₀| ^ 2 ≤ |hA.eigenvalues i - μ| ^ 2 := by
      rw [abs_sub_comm (hA.eigenvalues i) μ]
      exact sq_le_sq' (by linarith [abs_nonneg (μ - hA.eigenvalues i₀), hle]) hle
    simpa [sq_abs] using hab
  have hQy_pos : 0 < ‖Qy‖ := norm_pos_iff.mpr hQy_ne
  have hlin : |μ - hA.eigenvalues i₀| * ‖Qy‖ ≤ ‖L.A.toEuclideanLin Qy - μ • Qy‖ := by
    refine (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hQy_pos.le) (norm_nonneg _)).mp ?_
    rw [mul_pow]
    exact hmin_le
  refine ⟨i₀, (le_div_iff₀ hQy_pos).mpr (hlin.trans hres_norm)⟩

/-- **Greenbaum (1989) Constructive Cluster Matrix (`greenbaumClusterMat`):**
Given `A : Matrix (Fin n) (Fin n) ℝ` and `T_k : Matrix (Fin k) (Fin k) ℝ`, forms the block-diagonal
matrix `blockdiag(T_k, A)` on `Fin (k + n)`. -/
def greenbaumClusterMat {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (T_k : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  Matrix.of fun i j =>
    if hi : i.1 < k then
      if hj : j.1 < k then T_k ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if hj : j.1 < k then 0 else A ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩

private lemma greenbaumClusterMat_transpose {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A)
    {T_k : Matrix (Fin k) (Fin k) ℝ} (hT : T_kᵀ = T_k) :
    (greenbaumClusterMat A T_k)ᵀ = greenbaumClusterMat A T_k := by
  ext i j
  simp only [Matrix.transpose_apply, greenbaumClusterMat, Matrix.of_apply]
  by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
  · simp [hi, hj]
    exact (congrFun (congrFun hT ⟨j.1, hj⟩) ⟨i.1, hi⟩).symm
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
    exact (congrFun (congrFun hA ⟨j.1 - k, by omega⟩) ⟨i.1 - k, by omega⟩).symm

private lemma greenbaumClusterMat_pow_top {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (T_k : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) :
    ∀ i j : Fin (k + n), (hi : i.1 < k) → (hj : j.1 < k) →
      (greenbaumClusterMat A T_k ^ m) i j = (T_k ^ m) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  induction m with
  | zero =>
    intro i j hi hj
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ m ih =>
    intro i j hi hj
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (k + n) => r.1 < k)]
    have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + n) => ¬ r.1 < k),
        greenbaumClusterMat A T_k i r * (greenbaumClusterMat A T_k ^ m) r j = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hnot := (Finset.mem_filter.mp hr).2
      simp [greenbaumClusterMat, hi, hnot]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
    · intro r _
      exact ⟨⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right k n)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩
    · intro r hr
      have hrk : r.1 < k := (Finset.mem_filter.mp hr).2
      rw [ih r j hrk hj]
      simp only [greenbaumClusterMat, Matrix.of_apply, hi, hrk, ↓reduceDIte]

private lemma greenbaumClusterMat_pow_off_left {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (T_k : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) :
    ∀ i j : Fin (k + n), ¬ i.1 < k → j.1 < k →
      (greenbaumClusterMat A T_k ^ m) i j = 0 := by
  induction m with
  | zero =>
    intro i j hi hj
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [hne]
  | succ m ih =>
    intro i j hi hj
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r.1 < k
    · simp [greenbaumClusterMat, hi, hr]
    · rw [ih r j hr hj, mul_zero]

/-- **Greenbaum (1989) Exact-Arithmetic Cluster Equivalence (`greenbaum_exact_arithmetic_cluster_equivalence`):**
Given any symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ` and any symmetric tridiagonal matrix
`T_k = symTridiagonal α β : Matrix (Fin k) (Fin k) ℝ` (`0 < k`, `∀ j + 1 < k, 0 < β j`) whose
eigenvalues lie within `δ` of `spectrum ℝ A`:
1. The larger block matrix `Ã = greenbaumClusterMat A T_k` is symmetric (and SPD when `λ_min(A) > δ`),
2. Every eigenvalue of `Ã` lies within `δ` of an eigenvalue of `A` (`∃ μ ∈ spectrum ℝ A, |θ - μ| ≤ δ`),
3. Exact-arithmetic Lanczos on `(Ã, e₀)` reproduces the exact `Q_k = [e₀, …, e_{k-1}]`, exact
   diagonal `α_j`, exact subdiagonal `β_j`, and identical Krylov polynomial residuals
   `‖(aeval Ã p) e₀‖ = ‖(aeval T_k p) e₀‖` for **every** polynomial `p : ℝ[X]`. -/
theorem greenbaum_exact_arithmetic_cluster_equivalence {n k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (α β : ℕ → ℝ) (hβ_pos : ∀ j : ℕ, j + 1 < k → 0 < β j)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcluster : ∀ θ ∈ spectrum ℝ (symTridiagonal (k := k) α β),
      ∃ μ ∈ spectrum ℝ A, |θ - μ| ≤ δ) :
    let T_k : Matrix (Fin k) (Fin k) ℝ := symTridiagonal α β
    let Ã : Matrix (Fin (k + n)) (Fin (k + n)) ℝ := greenbaumClusterMat A T_k
    let vTilde0 : EuclideanSpace ℝ (Fin (k + n)) :=
      EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le hk (Nat.le_add_right k n)⟩ 1
    let e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ 1
    Ã.IsHermitian ∧
      (∀ θ ∈ spectrum ℝ Ã, ∃ μ ∈ spectrum ℝ A, |θ - μ| ≤ δ) ∧
      ((∀ (r : ℕ) (hr : r < k), lanczosVec Ã vTilde0 r =
          EuclideanSpace.single ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right k n)⟩ 1) ∧
        (∀ r : ℕ, r < k → lanczosDiag Ã vTilde0 r = α r) ∧
        (∀ r : ℕ, r + 1 < k → lanczosSubdiag Ã vTilde0 r = β r) ∧
        lanczosT Ã vTilde0 k = symTridiagonal α (fun r => if r + 1 < k then β r else 0)) ∧
      (∀ p : ℝ[X],
        ‖(Polynomial.aeval Ã p).toEuclideanLin vTilde0‖ =
          ‖(Polynomial.aeval T_k p).toEuclideanLin e₀‖) := by
  intro T_k Ã vTilde0 e₀
  have hÃ_sym : Ã.IsHermitian := by
    change Ãᴴ = Ã
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      greenbaumClusterMat_transpose hA (symTridiagonal_transpose α β)
  have hÃ_spec : ∀ θ ∈ spectrum ℝ Ã, ∃ μ ∈ spectrum ℝ A, |θ - μ| ≤ δ := by
    intro θ hθ
    rw [← Matrix.spectrum_toLpLin 2] at hθ
    obtain ⟨v, hv_mem, hv_ne⟩ :=
      ((Module.End.hasEigenvalue_iff_mem_spectrum).mpr hθ).exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    by_cases htop : ∃ i : Fin k,
        v.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k n)⟩ ≠ 0
    · let v₁ : EuclideanSpace ℝ (Fin k) :=
        WithLp.toLp 2 fun i : Fin k =>
          v.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k n)⟩
      have hv₁_ne : v₁ ≠ 0 := by
        rcases htop with ⟨i, hi⟩
        intro h0
        apply hi
        have := congrFun (congrArg WithLp.ofLp h0) i
        simpa [v₁] using this
      have hv₁_eig : T_k.toEuclideanLin v₁ = θ • v₁ := by
        apply WithLp.ofLp_injective 2
        ext i
        have hrow := congrFun (congrArg WithLp.ofLp hv_mem)
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k n)⟩
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrow ⊢
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (k + n) => r.1 < k)]
          at hrow
        have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + n) => ¬ r.1 < k),
            Ã ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k n)⟩ r * v.ofLp r = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hnot := (Finset.mem_filter.mp hr).2
          simp [Ã, greenbaumClusterMat, i.2, hnot]
        rw [hz, add_zero] at hrow
        have hsum_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + n) => r.1 < k),
              Ã ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k n)⟩ r * v.ofLp r =
            ∑ r : Fin k, T_k i r * v₁.ofLp r := by
          refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro r₁ _ r₂ _ heq
            exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
          · intro r _
            exact ⟨⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right k n)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩
          · intro r hr
            have hrk : r.1 < k := (Finset.mem_filter.mp hr).2
            simp [Ã, greenbaumClusterMat, i.2, hrk, v₁]
        rw [hsum_eq] at hrow
        exact hrow
      have hθ_T : θ ∈ spectrum ℝ T_k := by
        rw [← Matrix.spectrum_toLpLin 2, ← Module.End.hasEigenvalue_iff_mem_spectrum]
        exact Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr hv₁_eig, hv₁_ne⟩
      exact hcluster θ hθ_T
    · push Not at htop
      let v₂ : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i : Fin n => v.ofLp ⟨k + i.1, Nat.add_lt_add_left i.2 k⟩
      have hv₂_ne : v₂ ≠ 0 := by
        intro h0
        apply hv_ne
        apply WithLp.ofLp_injective 2
        ext i
        by_cases hik : i.1 < k
        · exact htop ⟨i.1, hik⟩
        · have h2 := congrFun (congrArg WithLp.ofLp h0) ⟨i.1 - k, by have := i.2; omega⟩
          have heq : (⟨k + (i.1 - k), Nat.add_lt_add_left (by have := i.2; omega) k⟩ :
              Fin (k + n)) = i := Fin.ext (by dsimp; omega)
          simpa [v₂, heq] using h2
      have hv₂_eig : A.toEuclideanLin v₂ = θ • v₂ := by
        apply WithLp.ofLp_injective 2
        ext i
        have hrow := congrFun (congrArg WithLp.ofLp hv_mem) ⟨k + i.1, Nat.add_lt_add_left i.2 k⟩
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrow ⊢
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (k + n) => r.1 < k)]
          at hrow
        have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + n) => r.1 < k),
            Ã ⟨k + i.1, Nat.add_lt_add_left i.2 k⟩ r * v.ofLp r = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrk := (Finset.mem_filter.mp hr).2
          have hnot : ¬ k + i.1 < k := by omega
          simp [Ã, greenbaumClusterMat, hnot, hrk]
        rw [hz, zero_add] at hrow
        have hsum_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + n) => ¬ r.1 < k),
              Ã ⟨k + i.1, Nat.add_lt_add_left i.2 k⟩ r * v.ofLp r =
            ∑ r : Fin n, A i r * v₂.ofLp r := by
          refine Finset.sum_bij
            (fun r hr => ⟨r.1 - k, by have hr2 := r.2; have := (Finset.mem_filter.mp hr).2; omega⟩)
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro r₁ hr₁ r₂ hr₂ heq
            have h1 := (Finset.mem_filter.mp hr₁).2
            have h2 := (Finset.mem_filter.mp hr₂).2
            exact Fin.ext (by
              have hv := congrArg (Fin.val : Fin n → ℕ) heq
              dsimp at hv
              omega)
          · intro r _
            exact ⟨⟨k + r.1, Nat.add_lt_add_left r.2 k⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩
          · intro r hr
            have hrk := (Finset.mem_filter.mp hr).2
            have hnot : ¬ k + i.1 < k := by omega
            dsimp only [Ã, greenbaumClusterMat, Matrix.of_apply, v₂, WithLp.ofLp_toLp]
            simp only [hnot, hrk, ↓reduceDIte]
            have hi_sub : (⟨k + i.1 - k, by omega⟩ : Fin n) = i :=
              Fin.ext (Nat.add_sub_cancel_left k i.1)
            have hr_eq : r = ⟨k + (r.1 - k), Nat.add_lt_add_left (by have := r.2; omega) k⟩ :=
              Fin.ext (by simp only; omega)
            rw [hi_sub, ← hr_eq]
        rw [hsum_eq] at hrow
        exact hrow
      have hθ_A : θ ∈ spectrum ℝ A := by
        rw [← Matrix.spectrum_toLpLin 2, ← Module.End.hasEigenvalue_iff_mem_spectrum]
        exact Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr hv₂_eig, hv₂_ne⟩
      exact ⟨θ, hθ_A, by simp [hδ]⟩
  have hÃ_single : ∀ (r : ℕ) (hr : r < k),
      Ã.toEuclideanLin (EuclideanSpace.single ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right k n)⟩ 1) =
        (if hr0 : 0 < r then
          β (r - 1) • EuclideanSpace.single ⟨r - 1, by omega⟩ 1 else 0) +
        α r • EuclideanSpace.single ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right k n)⟩ 1 +
        (if hr1 : r + 1 < k then
          β r • EuclideanSpace.single ⟨r + 1, by omega⟩ 1 else 0) := by
    intro r hr
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right k n)⟩]
    · have hite_eq : ∀ (m : ℕ) (hm : m < k + n),
          (if i = (⟨m, hm⟩ : Fin (k + n)) then (1 : ℝ) else 0) =
            if i.1 = m then (1 : ℝ) else 0 := by
        intro m hm
        by_cases h : i.1 = m
        · have hi' : i = (⟨m, hm⟩ : Fin (k + n)) := Fin.ext h
          simp [hi']
        · have hi' : i ≠ (⟨m, hm⟩ : Fin (k + n)) := fun h' => h (congrArg Fin.val h')
          simp [hi', h]
      have hrhs_term : ∀ (P : Prop) [Decidable P] (c : ℝ) (m : ℕ) (hm : P → m < k + n),
          (if h : P then c • EuclideanSpace.single ⟨m, hm h⟩ (1 : ℝ) else 0).ofLp i =
            if P then c * (if i.1 = m then 1 else 0) else 0 := by
        intro P _ c m hm
        by_cases hP : P
        · simp [hP, EuclideanSpace.single, hite_eq]
        · simp [hP]
      rw [WithLp.ofLp_add, WithLp.ofLp_add, Pi.add_apply, Pi.add_apply,
        hrhs_term (0 < r), hrhs_term (r + 1 < k)]
      simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, ite_true, mul_one,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hite_eq]
      dsimp only [Ã, greenbaumClusterMat, T_k]
      rw [Matrix.of_apply]
      simp only [hr, ↓reduceDIte]
      have hterm1 : (if 0 < r then β (r - 1) * (if i.1 = r - 1 then 1 else 0) else 0) =
          if i.1 + 1 = r then β i.1 else 0 := by
        by_cases h : i.1 + 1 = r
        · have hr0 : 0 < r := by omega
          have hsub : r - 1 = i.1 := by omega
          simp [hr0, h, hsub]
        · by_cases hr0 : 0 < r
          · have hne : i.1 ≠ r - 1 := by omega
            simp [hr0, hne, h]
          · simp [hr0, h]
      have hterm3 : (if r + 1 < k then β r * (if i.1 = r + 1 then 1 else 0) else 0) =
          if i.1 < k ∧ i.1 = r + 1 then β r else 0 := by
        by_cases hr1 : r + 1 < k
        · by_cases h2 : i.1 = r + 1
          · simp [hr1, h2]
          · simp [hr1, h2]
        · by_cases h1 : i.1 < k
          · have h2 : i.1 ≠ r + 1 := by omega
            simp [hr1, h2]
          · simp [hr1, h1]
      rw [hterm1, hterm3]
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceDIte, true_and]
        rw [symTridiagonal_apply]
        dsimp only []
        by_cases h1 : i.1 = r
        · simp [h1]
        · by_cases h2 : i.1 = r + 1
          · simp [h2, show ¬ r + 1 + 1 = r by omega]
          · by_cases h3 : i.1 + 1 = r
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
      · have h1 : i.1 ≠ r := by omega
        have h2 : ¬ i.1 + 1 = r := by omega
        simp [hi, h1, h2]
    · intro j _ hj; simp [EuclideanSpace.single, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlanczos_rec : ∀ (r : ℕ) (hr : r < k),
      lanczosStepRec Ã vTilde0 r =
        ((if hr0 : 0 < r then β (r - 1) • EuclideanSpace.single ⟨r - 1, by omega⟩ 1 else 0),
         EuclideanSpace.single ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right k n)⟩ 1,
         α r,
         if hr1 : r + 1 < k then β r else 0) := by
    intro r
    induction r with
    | zero =>
      intro hr
      dsimp [lanczosStepRec]
      have hv0 : ‖vTilde0‖ = 1 := by simp [vTilde0]
      rw [hv0, inv_one, one_smul]
      have hA0 := hÃ_single 0 hr
      simp only [lt_irrefl, ↓reduceDIte, zero_add] at hA0
      have hα0 : ⟪vTilde0, Ã.toEuclideanLin vTilde0⟫_ℝ = α 0 := by
        rw [hA0, inner_add_right, inner_smul_right,
          show ⟪vTilde0, vTilde0⟫_ℝ = 1 by simp [vTilde0], mul_one]
        by_cases hk1 : 1 < k
        · simp only [hk1, ↓reduceDIte, inner_smul_right]
          simp [vTilde0, EuclideanSpace.inner_single_left]
        · simp only [hk1, ↓reduceDIte, inner_zero_right, add_zero]
      rw [hα0, hA0, add_sub_cancel_left]
      by_cases hk1 : 1 < k
      · simp only [hk1, ↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_of_pos (hβ_pos 0 hk1)]
        have hnorm1 : ‖(EuclideanSpace.single ⟨1, Nat.lt_of_lt_of_le hk1 (Nat.le_add_right k n)⟩ 1 :
            EuclideanSpace ℝ (Fin (k + n)))‖ = 1 := by simp
        rw [hnorm1, mul_one]
        rfl
      · simp only [hk1, ↓reduceDIte, norm_zero]
        rfl
    | succ m ih =>
      intro hm
      have ih_m := ih (Nat.lt_of_succ_lt hm)
      have hm1 : m + 1 < k := hm
      dsimp [lanczosStepRec]
      rw [ih_m]
      simp only [hm1, ↓reduceDIte]
      have hβ_ne : β m ≠ 0 := (hβ_pos m hm1).ne'
      simp only [hβ_ne, ↓reduceIte]
      have hAm := hÃ_single m (Nat.lt_of_succ_lt hm)
      simp only [hm1, ↓reduceDIte] at hAm
      have hrprev_eq : (Ã.toEuclideanLin
            (EuclideanSpace.single ⟨m, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hm)
              (Nat.le_add_right k n)⟩ 1) -
          α m • EuclideanSpace.single ⟨m, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hm)
            (Nat.le_add_right k n)⟩ 1 -
          (if hr0 : 0 < m then β (m - 1) • EuclideanSpace.single ⟨m - 1, by omega⟩ 1 else 0)) =
          β m • EuclideanSpace.single ⟨m + 1, by omega⟩ 1 := by
        rw [hAm]
        abel
      have hqcur : (β m)⁻¹ • (Ã.toEuclideanLin
            (EuclideanSpace.single ⟨m, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hm)
              (Nat.le_add_right k n)⟩ 1) -
          α m • EuclideanSpace.single ⟨m, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hm)
            (Nat.le_add_right k n)⟩ 1 -
          (if hr0 : 0 < m then β (m - 1) • EuclideanSpace.single ⟨m - 1, by omega⟩ 1 else 0)) =
          EuclideanSpace.single ⟨m + 1, by omega⟩ 1 := by
        rw [hrprev_eq, inv_smul_smul₀ hβ_ne]
      rw [hqcur]
      have hAsucc := hÃ_single (m + 1) hm
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hAsucc
      let qcur := (EuclideanSpace.single ⟨m + 1, Nat.lt_of_lt_of_le hm (Nat.le_add_right k n)⟩ 1 :
        EuclideanSpace ℝ (Fin (k + n)))
      have hαsucc : ⟪qcur, Ã.toEuclideanLin qcur⟫_ℝ = α (m + 1) := by
        rw [hAsucc, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
        have h1 : ⟪qcur, EuclideanSpace.single ⟨m, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hm)
            (Nat.le_add_right k n)⟩ 1⟫_ℝ = 0 := by
          simp [qcur, EuclideanSpace.inner_single_left]
        have h2 : ⟪qcur, qcur⟫_ℝ = 1 := by simp [qcur]
        rw [h1, h2, mul_zero, zero_add, mul_one]
        by_cases hk2 : m + 1 + 1 < k
        · simp only [hk2, ↓reduceDIte, inner_smul_right]
          simp [qcur, EuclideanSpace.inner_single_left]
        · simp only [hk2, ↓reduceDIte, inner_zero_right, add_zero]
      rw [hαsucc]
      have hrcur_eq : (Ã.toEuclideanLin qcur - α (m + 1) • qcur -
          β m • EuclideanSpace.single ⟨m, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hm)
            (Nat.le_add_right k n)⟩ 1) =
          if hr1 : m + 1 + 1 < k then β (m + 1) • EuclideanSpace.single ⟨m + 1 + 1, by omega⟩ 1
            else 0 := by
        rw [hAsucc]
        abel
      rw [hrcur_eq]
      refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
      · simp
      · by_cases hk2 : m + 1 + 1 < k
        · simp only [hk2, ↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_of_pos (hβ_pos (m + 1) hk2)]
          have hnorm1 : ‖(EuclideanSpace.single
              ⟨m + 1 + 1, Nat.lt_of_lt_of_le hk2 (Nat.le_add_right k n)⟩ 1 :
              EuclideanSpace ℝ (Fin (k + n)))‖ = 1 := by simp
          rw [hnorm1, mul_one]
          simp
        · simp [hk2]
  have hvec : ∀ (r : ℕ) (hr : r < k), lanczosVec Ã vTilde0 r =
      EuclideanSpace.single ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right k n)⟩ 1 := by
    intro r hr; simp [lanczosVec, hlanczos_rec r hr]
  have hdiag : ∀ r : ℕ, r < k → lanczosDiag Ã vTilde0 r = α r := by
    intro r hr; simp [lanczosDiag, hlanczos_rec r hr]
  have hsub : ∀ r : ℕ, r + 1 < k → lanczosSubdiag Ã vTilde0 r = β r := by
    intro r hr
    simp [lanczosSubdiag, hlanczos_rec r (Nat.lt_of_succ_lt hr), hr]
  have hT_eq : lanczosT Ã vTilde0 k = symTridiagonal α (fun r => if r + 1 < k then β r else 0) := by
    ext i j
    simp only [lanczosT, symTridiagonal_apply]
    by_cases h1 : i.1 = j.1
    · simp only [h1, ↓reduceIte]
      exact hdiag j.1 j.2
    · by_cases h2 : i.1 = j.1 + 1
      · have hj1 : j.1 + 1 < k := h2 ▸ i.2
        have hne1 : j.1 + 1 ≠ j.1 := by omega
        rw [h2]
        simp only [hne1, ↓reduceIte, hj1]
        exact hsub j.1 hj1
      · by_cases h3 : i.1 + 1 = j.1
        · have hi1 : i.1 + 1 < k := h3 ▸ j.2
          simp only [h1, h2, h3, ↓reduceIte, j.2]
          exact hsub i.1 hi1
        · simp [h1, h2, h3]
  have hpoly : ∀ p : ℝ[X],
      ‖(Polynomial.aeval Ã p).toEuclideanLin vTilde0‖ =
        ‖(Polynomial.aeval T_k p).toEuclideanLin e₀‖ := by
    intro p
    have hpow_vec : ∀ (m : ℕ) (r : Fin (k + n)),
        ((Ã ^ m).toEuclideanLin vTilde0).ofLp r =
          if hr : r.1 < k then ((T_k ^ m).toEuclideanLin e₀).ofLp ⟨r.1, hr⟩ else 0 := by
      intro m r
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      by_cases hr : r.1 < k
      · simp only [hr, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨0, Nat.lt_of_lt_of_le hk (Nat.le_add_right k n)⟩,
          Finset.sum_eq_single ⟨0, hk⟩]
        · simp only [vTilde0, e₀, PiLp.ofLp_single, Pi.single_eq_same, mul_one]
          exact greenbaumClusterMat_pow_top A T_k m r
            ⟨0, Nat.lt_of_lt_of_le hk (Nat.le_add_right k n)⟩ hr hk
        · intro j _ hj; simp [e₀, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj; simp [vTilde0, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hr, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨0, Nat.lt_of_lt_of_le hk (Nat.le_add_right k n)⟩]
        · simp only [vTilde0, PiLp.ofLp_single, Pi.single_eq_same, mul_one]
          exact greenbaumClusterMat_pow_off_left A T_k m r
            ⟨0, Nat.lt_of_lt_of_le hk (Nat.le_add_right k n)⟩ hr hk
        · intro j _ hj; simp [vTilde0, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hvec_eq : ∀ (r : Fin (k + n)),
        ((Polynomial.aeval Ã p).toEuclideanLin vTilde0).ofLp r =
          if hr : r.1 < k then ((Polynomial.aeval T_k p).toEuclideanLin e₀).ofLp ⟨r.1, hr⟩ else 0 := by
      intro r
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [map_add, LinearMap.add_apply, PiLp.add_apply, ih₁, ih₂]
        split_ifs <;> simp
      | monomial m a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, map_smul, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
          hpow_vec m r]
        split_ifs <;> simp
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (k + n) => r.1 < k)]
    have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + n) => ¬ r.1 < k),
        ‖((Polynomial.aeval Ã p).toEuclideanLin vTilde0).ofLp r‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun r hr' => ?_
      have hnot := (Finset.mem_filter.mp hr').2
      simp only [hvec_eq r, hnot, ↓reduceDIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun r hr' => ⟨r.1, (Finset.mem_filter.mp hr').2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
    · intro r _
      exact ⟨⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right k n)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩
    · intro r hr'
      have hrk := (Finset.mem_filter.mp hr').2
      simp only [hvec_eq r, hrk, ↓reduceDIte]
  exact ⟨hÃ_sym, hÃ_spec, ⟨hvec, hdiag, hsub, hT_eq⟩, hpoly⟩

private lemma chebyshev_T_eval_cos :
    ∀ (n : ℕ) (θ : ℝ), (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ) = Real.cos (n * θ)
  | 0, θ => by simp
  | 1, θ => by simp
  | n + 2, θ => by
    have hrec : Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ n := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ n
    rw [hrec]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [chebyshev_T_eval_cos (n + 1) θ, chebyshev_T_eval_cos n θ]
    have hadd1 : Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [show (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring]
      exact Real.cos_add _ _
    have hadd2 : Real.cos ((n : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [show ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring]
      exact Real.cos_sub _ _
    linarith

private lemma abs_chebyshev_T_eval_le_one {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    |(Polynomial.Chebyshev.T ℝ k).eval x| ≤ 1 := by
  have hx' := abs_le.mp hx
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx'.1 hx'.2
  rw [← hcos, chebyshev_T_eval_cos k (Real.arccos x)]
  exact Real.abs_cos_le_one _

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have h1 : z ^ (k + 2) = z * z ^ (k + 1) := by ring
    have h2 : (z⁻¹) ^ (k + 2) = z⁻¹ * (z⁻¹) ^ (k + 1) := by ring
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination -h1 / 2 - h2 / 2 + h3 / 2 + h4 / 2

/-- **Greenbaum (1989) Cluster Chebyshev Convergence Rate (`greenbaum_cluster_chebyshev_bound`):**
If every eigenvalue of `Ã : Matrix (Fin m) (Fin m) ℝ` (`Ã.IsHermitian`) lies within `[μ_min - δ, μ_max + δ]`
with `0 < μ_min - δ` and `μ_min - δ < μ_max + δ` (so `κ_cluster = (μ_max + δ) / (μ_min - δ) > 1`),
then for every `k : ℕ`, there exists a normalized residual polynomial `p : ℝ[X]` (`p.natDegree ≤ k`,
`p.eval 0 = 1`) achieving operator-norm bound
`‖Polynomial.aeval Ã p‖ ≤ 2 * ((Real.sqrt κ_cluster - 1) / (Real.sqrt κ_cluster + 1)) ^ k`. -/
theorem greenbaum_cluster_chebyshev_bound {m : ℕ} [Nonempty (Fin m)]
    (Ã : Matrix (Fin m) (Fin m) ℝ) (hÃ : Ã.IsHermitian)
    {μ_min μ_max δ : ℝ} (hlow : 0 < μ_min - δ) (hlt : μ_min - δ < μ_max + δ)
    (heigs : ∀ i : Fin m, hÃ.eigenvalues i ∈ Set.Icc (μ_min - δ) (μ_max + δ))
    (k : ℕ) :
    let κ_cluster := (μ_max + δ) / (μ_min - δ)
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      ‖Polynomial.aeval Ã p‖ ≤
        2 * ((Real.sqrt κ_cluster - 1) / (Real.sqrt κ_cluster + 1)) ^ k := by
  intro κ_cluster
  let μ := μ_min - δ
  let L := μ_max + δ
  have hκ_gt : 1 < κ_cluster := (one_lt_div hlow).mpr hlt
  have hsqrt_gt : 1 < Real.sqrt κ_cluster := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  let γ : ℝ := (Real.sqrt κ_cluster - 1) / (Real.sqrt κ_cluster + 1)
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hsub_pos : 0 < L - μ := sub_pos.mpr hlt
  let ψ : ℝ[X] := Polynomial.C ((L + μ) / (L - μ)) - Polynomial.C (2 / (L - μ)) * Polynomial.X
  have hψ_natDeg : ψ.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hψ0 : ψ.eval 0 = (γ⁻¹ + (γ⁻¹)⁻¹) / 2 := by
    simp only [ψ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, sub_zero, inv_inv, γ]
    have hsq : Real.sqrt κ_cluster ^ 2 = κ_cluster := Real.sq_sqrt (by positivity)
    have hκ_sub : κ_cluster - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
    have hs_add : Real.sqrt κ_cluster + 1 ≠ 0 := by positivity
    have hs_sub : Real.sqrt κ_cluster - 1 ≠ 0 := sub_ne_zero.mpr hsqrt_gt.ne'
    have hdiff_sq : (Real.sqrt κ_cluster + 1) * (Real.sqrt κ_cluster - 1) = κ_cluster - 1 := by
      linear_combination hsq
    have hL : L = κ_cluster * μ := (div_mul_cancel₀ L hlow.ne').symm
    have hratio : (L + μ) / (L - μ) = (κ_cluster + 1) / (κ_cluster - 1) := by
      rw [hL]
      rw [show κ_cluster * μ + μ = (κ_cluster + 1) * μ by ring,
        show κ_cluster * μ - μ = (κ_cluster - 1) * μ by ring,
        mul_div_mul_right _ _ hlow.ne']
    rw [hratio, inv_div]
    field_simp [hs_add, hs_sub, hκ_sub]
    linear_combination 2 * (κ_cluster + 1) * hdiff_sq - 2 * (κ_cluster - 1) * hsq
  let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp ψ
  have hQ0_ge : (γ⁻¹) ^ k / 2 ≤ Q.eval 0 := by
    rw [show Q.eval 0 = ((γ⁻¹) ^ k + γ ^ k) / 2 by
      rw [Polynomial.eval_comp, hψ0, chebyshev_T_eval_half_add_inv (inv_ne_zero hγ_pos.ne') k,
        inv_inv]]
    linarith [pow_nonneg hγ_pos.le k]
  have hQ0_pos : 0 < Q.eval 0 := lt_of_lt_of_le (by positivity) hQ0_ge
  let p : ℝ[X] := Polynomial.C (Q.eval 0)⁻¹ * Q
  have hp_deg : p.natDegree ≤ k := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_comp_le).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T ℝ (k : ℤ), Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left k hψ_natDeg).trans (Nat.mul_one k).le
  have hp0 : p.eval 0 = 1 := by simp [p, inv_mul_cancel₀ hQ0_pos.ne']
  have hp_interval : ∀ t ∈ Set.Icc μ L, |p.eval t| ≤ 2 * γ ^ k := by
    intro t ht
    rw [show p.eval t = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t) by
        simp [p, Q], abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
    have hψt : |ψ.eval t| ≤ 1 := by
      rw [show ψ.eval t = (L + μ - 2 * t) / (L - μ) by
          simp only [ψ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]; ring,
        abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hT_le : |(Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t)| ≤ 1 :=
      abs_chebyshev_T_eval_le_one hψt k
    calc (Q.eval 0)⁻¹ * |(Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t)|
        ≤ (Q.eval 0)⁻¹ * 1 := mul_le_mul_of_nonneg_left hT_le (inv_pos.mpr hQ0_pos).le
      _ ≤ ((γ⁻¹) ^ k / 2)⁻¹ * 1 := by
          rw [mul_one, mul_one]
          exact inv_anti₀ (div_pos (pow_pos (inv_pos.mpr hγ_pos) k) two_pos) hQ0_ge
      _ = 2 * γ ^ k := by
          rw [inv_div, inv_pow, div_inv_eq_mul, mul_one]
  refine ⟨p, hp_deg, hp0, ?_⟩
  let U : Matrix (Fin m) (Fin m) ℝ := hÃ.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin m) ℝ := hÃ.eigenvectorUnitary.2
  have hU_norm : ‖U‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hU_star : Uᵀ * U = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Unitary.coe_star_mul_self hÃ.eigenvectorUnitary
    have hnorm_sq : ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) U) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial, Matrix.ofLp_toEuclideanCLM, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hU_star, Matrix.vecMul_one]
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq.le
  have hUstar_norm : ‖Uᵀ‖ ≤ 1 := by
    have hUt : ‖Uᵀ‖ = ‖U‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose U
    rwa [hUt]
  have hspec_eq : Ã = U * Matrix.diagonal (hÃ.eigenvalues) * Uᵀ := by
    have hst := hÃ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hst
    exact hst
  have hconj : Polynomial.aeval Ã p =
      U * Matrix.diagonal (fun i : Fin m => p.eval (hÃ.eigenvalues i)) * Uᵀ := by
    conv_lhs => rw [hspec_eq]
    have hAlg : ∀ q : ℝ[X], Polynomial.aeval (U * Matrix.diagonal hÃ.eigenvalues * Uᵀ) q =
        U * Polynomial.aeval (Matrix.diagonal hÃ.eigenvalues) q * Uᵀ := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂, Matrix.mul_add, Matrix.add_mul]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
        have hUU : Uᵀ * U = 1 := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact Unitary.coe_star_mul_self hÃ.eigenvectorUnitary
        have hUU2 : U * Uᵀ = 1 := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact Unitary.coe_mul_star_self hÃ.eigenvectorUnitary
        have hpow : ∀ r : ℕ, (U * Matrix.diagonal hÃ.eigenvalues * Uᵀ) ^ r =
            U * (Matrix.diagonal hÃ.eigenvalues) ^ r * Uᵀ := by
          intro r
          induction r with
          | zero => simp [hUU2]
          | succ r ihr =>
            rw [pow_succ', ihr]
            calc U * Matrix.diagonal hÃ.eigenvalues * Uᵀ *
                  (U * Matrix.diagonal hÃ.eigenvalues ^ r * Uᵀ)
                = U * Matrix.diagonal hÃ.eigenvalues * (Uᵀ * U) *
                    Matrix.diagonal hÃ.eigenvalues ^ r * Uᵀ := by
                  simp only [Matrix.mul_assoc]
              _ = U * (Matrix.diagonal hÃ.eigenvalues * Matrix.diagonal hÃ.eigenvalues ^ r) * Uᵀ := by
                  rw [hUU, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal hÃ.eigenvalues ^ (r + 1) * Uᵀ := by
                  rw [← pow_succ']
        simp only [Matrix.one_mul, hpow k, Matrix.smul_mul, Matrix.mul_smul]
    have hDiag : ∀ q : ℝ[X], Polynomial.aeval (Matrix.diagonal hÃ.eigenvalues) q =
        Matrix.diagonal (fun i : Fin m => q.eval (hÃ.eigenvalues i)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂, Polynomial.eval_add]
        ext i j; by_cases hij : i = j <;> simp [hij]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Polynomial.eval_monomial]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.diagonal_pow]
        · simp [hij, Matrix.diagonal_pow]
    rw [hAlg p, hDiag p]
  rw [hconj]
  have hdiag_le : ‖(Matrix.diagonal fun i : Fin m => p.eval (hÃ.eigenvalues i) :
      Matrix (Fin m) (Fin m) ℝ)‖ ≤ 2 * γ ^ k := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      simpa [Real.norm_eq_abs] using hp_interval (hÃ.eigenvalues i) (heigs i)
  calc ‖U * Matrix.diagonal (fun i : Fin m => p.eval (hÃ.eigenvalues i)) * Uᵀ‖
      ≤ ‖U * Matrix.diagonal (fun i : Fin m => p.eval (hÃ.eigenvalues i))‖ * ‖Uᵀ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i : Fin m => p.eval (hÃ.eigenvalues i))‖) * ‖Uᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * (2 * γ ^ k)) * 1 := by gcongr
    _ = 2 * γ ^ k := by ring

/-- **Concrete `Fin 3` Paige–Greenbaum Witness (`paige_greenbaum_concrete_witness`):**
For every `β₁ > 0` and perturbation `ε > 0`, constructs an explicit `3 × 3` symmetric tridiagonal
matrix `A = [[1, 0, 0], [0, 2, β₁], [0, β₁, 1]]` and finite-precision Lanczos vectors `q₀, q₁, q₂, q₃`
with `‖f_j‖ ≤ ε` for all `j : Fin 3` (`‖f₁‖ = ε`) where loss of orthogonality `|⟪q₀, q₂⟫| = ε / β₁`
scales inversely with `β₁`. -/
theorem paige_greenbaum_concrete_witness (ε β₁ : ℝ) (hε : 0 < ε) (hβ₁ : 0 < β₁) :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, 0], ![0, 2, β₁], ![0, β₁, 1]]
    let q : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun j =>
      match j with
      | 0 => EuclideanSpace.single 0 1
      | 1 => EuclideanSpace.single 1 1
      | 2 => WithLp.toLp 2 ![ε / β₁, 0, 1]
      | 3 => EuclideanSpace.single 2 1
    let f : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j =>
      match j with
      | 0 => 0
      | 1 => (-ε) • EuclideanSpace.single 0 1
      | 2 => 0
    let α : ℕ → ℝ := fun j => match j with | 0 => 1 | 1 => 2 | _ => 1
    let β : ℕ → ℝ := fun j => match j with | 0 => 0 | 1 => β₁ | _ => 0
    ∃ L : FinitePrecisionLanczos 3 3,
      L.A = A ∧ L.q = q ∧ L.α = α ∧ L.β = β ∧ L.f = f ∧
      (∀ j : Fin 3, ‖L.f j‖ ≤ ε) ∧
      ‖L.f 1‖ = ε ∧ |⟪L.q 0, L.q 2⟫_ℝ| = ε / β₁ := by
  intro A q f α β
  have hsym : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hrec : ∀ j : Fin 3,
      A.toEuclideanLin (q j.castSucc) =
        (if hj : 0 < j.1 then β (j.1 - 1) • q ⟨j.1 - 1, by omega⟩ else 0) +
          α j.1 • q j.castSucc + β j.1 • q j.succ + f j := by
    intro j
    fin_cases j <;> apply WithLp.ofLp_injective 2 <;> ext i <;> fin_cases i <;>
      simp only [A, q, f, α, β, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.zero_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
        Matrix.of_apply] <;>
      (norm_num; try (field_simp [hβ₁.ne']; ring))
  have hf_bound : ∀ j : Fin 3, ‖f j‖ ≤ ε := by
    intro j
    fin_cases j
    · simp [f, hε.le]
    · simp [f, norm_smul, Real.norm_of_nonneg hε.le]
    · simp [f, hε.le]
  refine ⟨⟨A, hsym, q, α, β, f, hrec⟩, rfl, rfl, rfl, rfl, rfl, hf_bound, ?_, ?_⟩
  · simp [f, norm_smul, Real.norm_of_nonneg hε.le]
  · simp [q, EuclideanSpace.inner_single_left, abs_of_pos (div_pos hε hβ₁)]

end GreenbaumCluster

end PNP.PaigeGreenbaumFinitePrecisionLanczosCore
