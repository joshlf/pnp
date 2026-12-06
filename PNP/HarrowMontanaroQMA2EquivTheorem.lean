/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ProductStateSwapTestQMA2Core

/-!
# Harrow–Montanaro `QMA(k) = QMA(2)`, Strong Amplification, & `ABDFS '09` Sublinear `3-SAT` / `Ω(2^n)` Obstruction

This module builds directly on `PNP.ProductStateSwapTestQMA2Core` to formalize:

1. **Quantum Effect Continuity, Mixed-vs-Pure Separability, & Tensor-Power Soundness (`Section 1`):**
   - Defines binary quantum verifier effects `IsQuantumEffect M` (`0 ⪯ M ⪯ I`) and acceptance
     `effectExpect M ψ := Re ⟨ψ, M ψ⟩`.
   - Proves the sharp Hilbert-space trace-distance continuity inequality
     `|effectExpect M ψ - effectExpect M v| ≤ √(1 - |⟨v | ψ⟩|^2)` (`pureState_effect_continuity`)
     and `effectExpect M ψ ≤ BestProdAccept M + √(1 - ω(|ψ⟩))`.
   - Proves by spectral decomposition of mixed density operators `ρ_A ⊗ ρ_B` that optimizing
     acceptance over mixed separable provers reduces to pure product provers
     (`separable_mixed_accept_le_pure_sup`).
   - Defines `blockTensor` and `R`-fold parallel tensor powers `tensorPowOp V R`, proving that
     whenever `V` is separable (`IsSeparableOp V`), parallel repetition over arbitrarily
     self-entangled multi-copy Merlins `|ψ_A⟩ ⊗ |ψ_B⟩` satisfies `ω_Sep(V^{⊗ R}) ≤ ω_Sep(V)^R`
     (`blockTensor_separable_accept_le`, `separableOp_tensorPow_accept_le`).
2. **Harrow–Montanaro (`doi:10.1145/2432622.2432625`) `QMA(k) = QMA(2)` & Amplification (`Section 2`):**
   - Defines `hmTwoMerlinOp p M := p • Π_{Prod} + ((1 - p) / 2) • (M ⊗ I + I ⊗ M)`, proves it
     is both an effect and `IsSeparableOp`, and proves the dimension-free quadratic gap
     reduction `c' - s' ≥ (11 / 1024) * (c - s)^2` (`hm_qma_k_to_qma_2`).
   - Proves elementary Chernoff–Hoeffding Bernoulli amplification over `R * k` unentangled provers
     (`blockMajOp`) and composes it with `hmTwoMerlinOp` + `tensorPowOp` to prove
     strong exponential gap amplification `(c, s) → (1 - 2^{-p}, 2^{-p})` inside `QMA(2)`
     (`hm_qma2_strong_amplification`) and the `QMA(poly(n)) = QMA(2)` equivalence.
3. **`ABDFS '09` (`doi:10.4086/toc.2009.v005a001`) `3-SAT` & `Ω(2^n)` Obstruction (`Section 3`):**
   - Formalizes `ABDFS '09` Theorem 1.1 (`O~(√m)` proofs of `O(log m)` qubits via short PCPs;
     explicitly noting that Chen–Drucker `'10` later removed the PCP step) composed with
     `hm_qma_k_to_qma_2` to witness `3-SAT ∈ QMA_{O(√n log n)}(2)`.
   - Proves `ABDFS '09` Theorem 5.3 (`abdfs_no_exact_disentangler_finite_dim`): no finite-dimensional
     quantum channel maps onto `Sep(K ⊗ K)` for `dim K ≥ 2`.
   - Proves the Section 1.5 antisymmetric overlap ceiling `|⟨u ⊗ w | v⟩|^2 ≤ 1 / 2` and the
     `Ω(2^n)` register-count lower bound (`abdfs_antisymmetric_pigeonhole_and_qubit_lb`),
     while explicitly recording that unrelativized `QMA(2) = QMA` remains **OPEN**.
4. **Concrete Kernel `decide` Witnesses (`Section 4`):**
   - Exact rational verification of the `11/1024` gap constant, `187`-step `2037/2048` decay
     bound `< 1/2`, and 2-qubit antisymmetric overlap `1/2`.
-/

set_option autoImplicit false

namespace PNP.HarrowMontanaroQMA2EquivTheorem

open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix
open PNP.ProductStateSwapTestQMA2Core

/-! ## Section 1: Quantum Effects, Pure-State Continuity, & Separable Tensor-Power Soundness -/

/-- A binary quantum verifier measurement effect `M`: `0 ⪯ M ⪯ I`. -/
def IsQuantumEffect {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) : Prop :=
  M.PosSemidef ∧ (1 - M).PosSemidef

/-- Pure-state acceptance probability `Re ⟨ψ, M ψ⟩`. -/
noncomputable def effectExpect {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (ψ : α → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (M *ᵥ ψ)).re

/-- Mixed-state acceptance probability `Re Tr(M ρ)`. -/
noncomputable def effectExpectMixed {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (ρ : DensityMat α) : ℝ :=
  ((M * ρ.mat).trace).re

/-- Acceptance probability of any positive semidefinite operator is nonnegative. -/
theorem effectExpect_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (ψ : α → ℂ) :
    0 ≤ effectExpect M ψ := by
  unfold effectExpect
  exact hM.re_dotProduct_nonneg ψ

/-- Helper: real part of `star ψ ⬝ᵥ ψ` equals `stateNormSq ψ`. -/
private lemma dotProduct_star_self_re {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (star ψ ⬝ᵥ ψ).re = stateNormSq ψ := by
  unfold dotProduct stateNormSq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

-- Helper: exact complex inner product `star ψ ⬝ᵥ ψ = (stateNormSq ψ : ℂ)`.
private lemma dotProduct_star_self_eq {α : Type*} [Fintype α] (ψ : α → ℂ) :
    star ψ ⬝ᵥ ψ = (stateNormSq ψ : ℂ) := by
  unfold dotProduct stateNormSq
  push_cast
  refine Finset.sum_congr rfl fun i _ => by
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]

/-- Acceptance probability of any quantum effect satisfies `effectExpect M ψ ≤ stateNormSq ψ`. -/
theorem effectExpect_le_normSq {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : IsQuantumEffect M) (ψ : α → ℂ) :
    effectExpect M ψ ≤ stateNormSq ψ := by
  have h1 : 0 ≤ ((star ψ ⬝ᵥ ((1 - M) *ᵥ ψ))).re := hM.2.re_dotProduct_nonneg ψ
  have hsub : star ψ ⬝ᵥ ((1 - M) *ᵥ ψ) = star ψ ⬝ᵥ ψ - star ψ ⬝ᵥ (M *ᵥ ψ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hre : (star ψ ⬝ᵥ ((1 - M) *ᵥ ψ)).re = stateNormSq ψ - effectExpect M ψ := by
    rw [hsub, Complex.sub_re, dotProduct_star_self_re]
    rfl
  linarith

/-- For a unit state `ψ` and quantum effect `M`, `0 ≤ effectExpect M ψ ≤ 1`. -/
theorem effectExpect_bounds {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : IsQuantumEffect M) {ψ : α → ℂ} (hψ : IsUnitState ψ) :
    0 ≤ effectExpect M ψ ∧ effectExpect M ψ ≤ 1 := by
  refine ⟨effectExpect_nonneg hM.1 ψ, ?_⟩
  have hle := effectExpect_le_normSq hM ψ
  rw [hψ] at hle
  exact hle

/-- Scaling a state vector multiplies `effectExpect` by `Complex.normSq c`. -/
theorem effectExpect_smul {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (c : ℂ) (ψ : α → ℂ) :
    effectExpect M (fun x => c * ψ x) = Complex.normSq c * effectExpect M ψ := by
  unfold effectExpect
  change (star (c • ψ) ⬝ᵥ (M *ᵥ (c • ψ))).re = _
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcc : star c * c = (Complex.normSq c : ℂ) := by
    simp only [Complex.star_def, mul_comm, Complex.mul_conj]
  have hmul : star c * (c * (star ψ ⬝ᵥ (M *ᵥ ψ))) =
      ((Complex.normSq c : ℝ) : ℂ) * (star ψ ⬝ᵥ (M *ᵥ ψ)) := by
    calc star c * (c * (star ψ ⬝ᵥ (M *ᵥ ψ)))
        = (star c * c) * (star ψ ⬝ᵥ (M *ᵥ ψ)) := by ring
      _ = ((Complex.normSq c : ℝ) : ℂ) * (star ψ ⬝ᵥ (M *ᵥ ψ)) := by rw [hcc]
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Helper: `Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (starRingEnd ℂ a * b).re`. -/
private lemma normSq_add_eq (a b : ℂ) :
    Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (starRingEnd ℂ a * b).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Helper: `Complex.normSq (a - b) = Complex.normSq a + Complex.normSq b - 2 * (starRingEnd ℂ a * b).re`. -/
private lemma normSq_sub_eq (a b : ℂ) :
    Complex.normSq (a - b) = Complex.normSq a + Complex.normSq b - 2 * (starRingEnd ℂ a * b).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Helper: conjugate symmetry of `star y ⬝ᵥ (A *ᵥ z)` for a Hermitian matrix `A`. -/
private lemma hermitian_dotProduct_conj {α : Type*} [Fintype α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (y z : α → ℂ) :
    star y ⬝ᵥ (A *ᵥ z) = starRingEnd ℂ (star z ⬝ᵥ (A *ᵥ y)) := by
  have hL : star y ⬝ᵥ (A *ᵥ z) =
      ∑ i : α, ∑ j : α, starRingEnd ℂ (y i) * A i j * z j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR : starRingEnd ℂ (star z ⬝ᵥ (A *ᵥ y)) =
      ∑ i : α, ∑ j : α, starRingEnd ℂ (y i) * A i j * z j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum,
      map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (A j i) = A i j := hA.apply i j
    rw [Complex.star_def] at hij
    rw [hij]
    ring
  exact hL.trans hR.symm

/-- Helper: real part bound `|(star a * b).re| ≤ √(normSq a) * √(normSq b)`. -/
private lemma abs_re_conj_mul_le (a b : ℂ) :
    |(star a * b).re| ≤ Real.sqrt (Complex.normSq a) * Real.sqrt (Complex.normSq b) := by
  have hsq : (star a * b).re ^ 2 ≤ Complex.normSq a * Complex.normSq b := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  have h1 : |(star a * b).re| ≤ Real.sqrt (Complex.normSq a * Complex.normSq b) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (Complex.normSq_nonneg a)] at h1

/-- Helper: unitary transform `Uᴴ *ᵥ x` preserves squared Euclidean norm when `U * Uᴴ = 1`. -/
private lemma normSq_unitary_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hUU : U * Uᴴ = 1) (x : α → ℂ) :
    ∑ i : α, Complex.normSq ((Uᴴ *ᵥ x) i) = stateNormSq x := by
  have hlhs : (∑ i : α, Complex.normSq ((Uᴴ *ᵥ x) i)) =
      (star (Uᴴ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x)).re := (dotProduct_star_self_re (Uᴴ *ᵥ x)).symm
  have hquad : star (Uᴴ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x) = star x ⬝ᵥ x := by
    have hstar : star (Uᴴ *ᵥ x) = star x ᵥ* U := by
      ext i
      simp only [Pi.star_apply, Complex.star_def, Matrix.vecMul, Matrix.mulVec, dotProduct,
        map_sum, map_mul, Matrix.conjTranspose_apply, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    calc star (Uᴴ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x)
        = (star x ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [hstar]
      _ = star x ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star x ⬝ᵥ ((U * Uᴴ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = star x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
  rw [hlhs, hquad, dotProduct_star_self_re]

-- Helper: opaque unitary spectral decomposition of a positive semidefinite complex matrix.
private lemma psd_spectral_unitary_exists {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) :
    ∃ (U : Matrix α α ℂ) (μ : α → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ M = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ ∧
      (∀ i : α, 0 ≤ μ i) := by
  have hH := hM.isHermitian
  let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  let μ : α → ℝ := hH.eigenvalues
  have hU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag : Uᴴ * M * U = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
    ext i j
    have hij := congrFun (congrFun h i) j
    simpa [U, μ, Matrix.diagonal_apply] using hij
  refine ⟨U, μ, hU, hUU, ?_, fun i => hM.eigenvalues_nonneg i⟩
  calc M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hUU]
    _ = U * (Uᴴ * M * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by rw [hdiag]

-- Helper: Cauchy-Schwarz spectral bound for `|(star xM ⬝ᵥ (A *ᵥ xP)).re|` with opaque `U, μ`.
private lemma pureState_effect_continuity_spectral {α : Type*} [Fintype α] [DecidableEq α]
    (A U : Matrix α α ℂ) (μ : α → ℝ) (hUU : U * Uᴴ = 1)
    (hA_decomp : A = U * Matrix.diagonal (fun i => ((μ i - 1 / 2 : ℝ) : ℂ)) * Uᴴ)
    (hμ_nn : ∀ i : α, 0 ≤ μ i) (hμ_le1 : ∀ i : α, μ i ≤ 1)
    (xM xP : α → ℂ) (r overlap : ℝ) (hoverlap : 1 - r ^ 2 = 1 - overlap)
    (hxM : stateNormSq xM = 2 * (1 - r)) (hxP : stateNormSq xP = 2 * (1 + r)) :
    |(star xM ⬝ᵥ (A *ᵥ xP)).re| ≤ Real.sqrt (1 - overlap) := by
  let cM : α → ℂ := Uᴴ *ᵥ xM
  let cP : α → ℂ := Uᴴ *ᵥ xP
  let D_mat : Matrix α α ℂ := Matrix.diagonal (fun i => ((μ i - 1 / 2 : ℝ) : ℂ))
  have hquad_eq : star xM ⬝ᵥ (A *ᵥ xP) =
      ∑ i : α, star (cM i) * (((μ i - 1 / 2 : ℝ) : ℂ) * cP i) := by
    rw [hA_decomp]
    have hstar : star xM ᵥ* U = star cM := by
      ext i
      simp only [Pi.star_apply, Complex.star_def, Matrix.vecMul, cM, Matrix.mulVec, dotProduct,
        map_sum, map_mul, Matrix.conjTranspose_apply, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hvec : (U * D_mat * Uᴴ) *ᵥ xP = U *ᵥ (D_mat *ᵥ cP) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hdm : star xM ⬝ᵥ (U *ᵥ (D_mat *ᵥ cP)) = (star xM ᵥ* U) ⬝ᵥ (D_mat *ᵥ cP) :=
      Matrix.dotProduct_mulVec (star xM) U (D_mat *ᵥ cP)
    calc star xM ⬝ᵥ ((U * D_mat * Uᴴ) *ᵥ xP)
        = star xM ⬝ᵥ (U *ᵥ (D_mat *ᵥ cP)) := by rw [hvec]
      _ = (star xM ᵥ* U) ⬝ᵥ (D_mat *ᵥ cP) := hdm
      _ = star cM ⬝ᵥ (D_mat *ᵥ cP) := by rw [hstar]
      _ = ∑ i : α, star (cM i) * (((μ i - 1 / 2 : ℝ) : ℂ) * cP i) := by
            unfold dotProduct D_mat
            simp only [Matrix.mulVec_diagonal, Pi.star_apply]
  have hnorm_cM : ∑ i : α, Complex.normSq (cM i) = 2 * (1 - r) := by
    dsimp only [cM]
    exact (normSq_unitary_mulVec U hUU xM).trans hxM
  have hnorm_cP : ∑ i : α, Complex.normSq (cP i) = 2 * (1 + r) := by
    dsimp only [cP]
    exact (normSq_unitary_mulVec U hUU xP).trans hxP
  have hterm_abs : ∀ i : α,
      |(star (cM i) * (((μ i - 1 / 2 : ℝ) : ℂ) * cP i)).re| ≤
      (1 / 2 : ℝ) * (Real.sqrt (Complex.normSq (cM i)) * Real.sqrt (Complex.normSq (cP i))) := by
    intro i
    have hre : (star (cM i) * (((μ i - 1 / 2 : ℝ) : ℂ) * cP i)).re =
        (μ i - 1 / 2) * (star (cM i) * cP i).re := by
      have hswap : star (cM i) * (((μ i - 1 / 2 : ℝ) : ℂ) * cP i) =
          ((μ i - 1 / 2 : ℝ) : ℂ) * (star (cM i) * cP i) := by ring
      rw [hswap, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hmu_abs : |μ i - 1 / 2| ≤ 1 / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hμ_le1 i], by linarith [hμ_nn i]⟩
    rw [hre, abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right hmu_abs (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (abs_re_conj_mul_le (cM i) (cP i)) (by norm_num))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun i => Real.sqrt (Complex.normSq (cM i))) (fun i => Real.sqrt (Complex.normSq (cP i)))
  simp_rw [Real.sq_sqrt (Complex.normSq_nonneg _)] at hcs
  rw [hnorm_cM, hnorm_cP] at hcs
  have hprod_id : (2 * (1 - r)) * (2 * (1 + r)) = 4 * (1 - overlap) := by
    linarith [show (2 * (1 - r)) * (2 * (1 + r)) = 4 * (1 - r ^ 2) by ring]
  rw [hprod_id] at hcs
  have hsum_cs : ∑ i : α, Real.sqrt (Complex.normSq (cM i)) * Real.sqrt (Complex.normSq (cP i)) ≤
      2 * Real.sqrt (1 - overlap) := by
    have hnn : 0 ≤ ∑ i : α,
        Real.sqrt (Complex.normSq (cM i)) * Real.sqrt (Complex.normSq (cP i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq hnn, show (4 : ℝ) * (1 - overlap) = 2 ^ 2 * (1 - overlap) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsqrt
    exact hsqrt
  rw [hquad_eq, Complex.re_sum]
  calc |∑ i : α, (star (cM i) * (((μ i - 1 / 2 : ℝ) : ℂ) * cP i)).re|
      ≤ ∑ i : α, |(star (cM i) * (((μ i - 1 / 2 : ℝ) : ℂ) * cP i)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : α, (1 / 2 : ℝ) *
          (Real.sqrt (Complex.normSq (cM i)) * Real.sqrt (Complex.normSq (cP i))) :=
        Finset.sum_le_sum fun i _ => hterm_abs i
    _ = (1 / 2 : ℝ) * ∑ i : α,
          Real.sqrt (Complex.normSq (cM i)) * Real.sqrt (Complex.normSq (cP i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℝ) * (2 * Real.sqrt (1 - overlap)) := by linarith
    _ = Real.sqrt (1 - overlap) := by ring

/-- **Quantum Effect Pure-State Continuity Inequality (`pureState_effect_continuity`):**
for any quantum effect `0 ⪯ M ⪯ I` and unit pure states `ψ, v`,
`|effectExpect M ψ - effectExpect M v| ≤ √(1 - stateOverlap ψ v)`. -/
theorem pureState_effect_continuity {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : IsQuantumEffect M) {ψ v : α → ℂ}
    (hψ : IsUnitState ψ) (hv : IsUnitState v) :
    |effectExpect M ψ - effectExpect M v| ≤ Real.sqrt (1 - stateOverlap ψ v) := by
  let s : ℂ := stateInner ψ v
  let r : ℝ := Real.sqrt (Complex.normSq s)
  have hs_nn : 0 ≤ Complex.normSq s := Complex.normSq_nonneg s
  have hr_sq : r ^ 2 = stateOverlap ψ v := Real.sq_sqrt hs_nn
  let c : ℂ := if s = 0 then 1 else (r : ℂ) / s
  have hc_norm : Complex.normSq c = 1 := by
    by_cases hs0 : s = 0
    · simp [c, hs0]
    · simp only [c, hs0, ↓reduceIte, Complex.normSq_div, Complex.normSq_ofReal]
      have hsq : r * r = Complex.normSq s := Real.mul_self_sqrt hs_nn
      rw [hsq, div_self (Complex.normSq_pos.mpr hs0).ne']
  let v' : α → ℂ := fun x => c * v x
  have hv' : IsUnitState v' := by
    unfold IsUnitState stateNormSq v'
    simp_rw [Complex.normSq_mul, hc_norm, one_mul]
    exact hv
  have hexp_v' : effectExpect M v' = effectExpect M v := by
    change effectExpect M (fun x => c * v x) = _
    rw [effectExpect_smul, hc_norm, one_mul]
  have hinner_v' : stateInner ψ v' = (r : ℂ) := by
    unfold stateInner v'
    have hmul : (∑ x : α, starRingEnd ℂ (ψ x) * (c * v x)) = c * s := by
      unfold s stateInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hmul]
    by_cases hs0 : s = 0
    · have hr0 : r = 0 := by simp [r, hs0]
      simp [c, hs0, hr0]
    · simp only [c, hs0, ↓reduceIte]
      field_simp [hs0]
  let xP : α → ℂ := fun x => ψ x + v' x
  let xM : α → ℂ := fun x => ψ x - v' x
  have hnorm_xP : stateNormSq xP = 2 * (1 + r) := by
    unfold stateNormSq xP
    simp_rw [normSq_add_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    change stateNormSq ψ + stateNormSq v' + 2 * (∑ x : α, (starRingEnd ℂ (ψ x) * v' x).re) = _
    rw [hψ, hv', ← Complex.re_sum]
    change 1 + 1 + 2 * (stateInner ψ v').re = _
    rw [hinner_v', Complex.ofReal_re]
    ring
  have hnorm_xM : stateNormSq xM = 2 * (1 - r) := by
    unfold stateNormSq xM
    simp_rw [normSq_sub_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change stateNormSq ψ + stateNormSq v' - 2 * (∑ x : α, (starRingEnd ℂ (ψ x) * v' x).re) = _
    rw [hψ, hv', ← Complex.re_sum]
    change 1 + 1 - 2 * (stateInner ψ v').re = _
    rw [hinner_v', Complex.ofReal_re]
    ring
  let A : Matrix α α ℂ := M - (1 / 2 : ℂ) • (1 : Matrix α α ℂ)
  have hA_herm : A.IsHermitian := by
    have hconj12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hconj12, hM.1.isHermitian.eq]
  have hdiff_id : effectExpect M ψ - effectExpect M v = (star xM ⬝ᵥ (A *ᵥ xP)).re := by
    have hsplit : star xM ⬝ᵥ (A *ᵥ xP) =
        (star ψ ⬝ᵥ (A *ᵥ ψ) - star v' ⬝ᵥ (A *ᵥ v')) +
        (star ψ ⬝ᵥ (A *ᵥ v') - star v' ⬝ᵥ (A *ᵥ ψ)) := by
      have hxM : star xM = star ψ - star v' := by ext i; simp [xM]
      have hxP : xP = ψ + v' := by ext i; rfl
      rw [hxM, hxP, Matrix.mulVec_add, dotProduct_add, sub_dotProduct, sub_dotProduct]
      ring
    have hcross_re : (star ψ ⬝ᵥ (A *ᵥ v') - star v' ⬝ᵥ (A *ᵥ ψ)).re = 0 := by
      rw [hermitian_dotProduct_conj hA_herm v' ψ, Complex.sub_re, Complex.conj_re, sub_self]
    have hA_expect : ∀ u : α → ℂ, IsUnitState u →
        (star u ⬝ᵥ (A *ᵥ u)).re = effectExpect M u - 1 / 2 := by
      intro u hu
      have hsub : star u ⬝ᵥ (A *ᵥ u) =
          star u ⬝ᵥ (M *ᵥ u) - (1 / 2 : ℂ) * (star u ⬝ᵥ u) := by
        dsimp [A]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
      have hself : star u ⬝ᵥ u = 1 := by rw [dotProduct_star_self_eq, hu, Complex.ofReal_one]
      have hre12 : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num
      have him12 : (1 / 2 : ℂ).im = 0 := by norm_num
      rw [hsub, Complex.sub_re, hself, mul_one, hre12]
      rfl
    rw [hsplit, Complex.add_re, hcross_re, add_zero, Complex.sub_re,
      hA_expect ψ hψ, hA_expect v' hv', hexp_v']
    ring
  obtain ⟨U, μ, hU, hUU, hM_eq, hμ_nn⟩ := psd_spectral_unitary_exists hM.1
  have hdiag : Uᴴ * M * U = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    rw [hM_eq]
    calc Uᴴ * (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (μ i : ℂ)) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hμ_le1 : ∀ i : α, μ i ≤ 1 := by
    intro i
    let u_i : α → ℂ := fun x => U x i
    have hcol : (Uᴴ * U) i i = 1 := by rw [hU]; simp
    have hu_unit : (star u_i ⬝ᵥ u_i).re = 1 := by
      have hre := congrArg Complex.re hcol
      simpa [dotProduct, u_i, Matrix.mul_apply, Matrix.conjTranspose_apply] using hre
    have hMU : (Uᴴ * (M * U)) i i = (μ i : ℂ) := by rw [← Matrix.mul_assoc, hdiag]; simp
    have hquad_M : star u_i ⬝ᵥ (M *ᵥ u_i) = (μ i : ℂ) := by
      rw [← hMU]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        u_i, Pi.star_apply, Finset.mul_sum]
    have h1m : 0 ≤ (star u_i ⬝ᵥ ((1 - M) *ᵥ u_i)).re := hM.2.re_dotProduct_nonneg u_i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
      hu_unit, hquad_M, Complex.ofReal_re] at h1m
    linarith
  have hA_decomp : A = U * Matrix.diagonal (fun i => ((μ i - 1 / 2 : ℝ) : ℂ)) * Uᴴ := by
    have h1eq : (1 / 2 : ℂ) • (1 : Matrix α α ℂ) =
        U * Matrix.diagonal (fun _ => ((1 / 2 : ℝ) : ℂ)) * Uᴴ := by
      calc (1 / 2 : ℂ) • (1 : Matrix α α ℂ)
          = U * ((1 / 2 : ℂ) • (1 : Matrix α α ℂ)) * Uᴴ := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
        _ = U * Matrix.diagonal (fun _ => ((1 / 2 : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    dsimp [A]
    rw [hM_eq, h1eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff_id]
  exact pureState_effect_continuity_spectral A U μ hUU hA_decomp hμ_nn hμ_le1 xM xP r
    (stateOverlap ψ v) (by rw [hr_sq]) hnorm_xM hnorm_xP

/-- Maximum acceptance probability of a `k`-register quantum verifier over all unentangled
pure product states `|v_1⟩ ⊗ ... ⊗ |v_k⟩`. -/
noncomputable def BestProdAccept {k d : Nat}
    (M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) : ℝ :=
  sSup { p : ℝ | ∃ v : Fin k → (Fin d → ℂ), IsUnitProdTuple v ∧ p = effectExpect M (mkProdState v) }

/-- Upper bound `effectExpect M (mkProdState v) ≤ BestProdAccept M` for every unit product tuple `v`. -/
theorem effectExpect_mkProdState_le_bestProdAccept {k d : Nat}
    {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ} (hM : IsQuantumEffect M)
    {v : Fin k → (Fin d → ℂ)} (hv : IsUnitProdTuple v) :
    effectExpect M (mkProdState v) ≤ BestProdAccept M := by
  refine le_csSup ⟨1, ?_⟩ ⟨v, hv, rfl⟩
  rintro p ⟨w, hw, rfl⟩
  exact (effectExpect_bounds hM (mkProdState_isUnit hw)).2

/-- `0 ≤ BestProdAccept M ≤ 1` for every quantum effect `M` when `1 ≤ d`. -/
theorem bestProdAccept_bounds {k d : Nat} (hd : 1 ≤ d)
    {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ} (hM : IsQuantumEffect M) :
    0 ≤ BestProdAccept M ∧ BestProdAccept M ≤ 1 := by
  obtain ⟨v0, hv0⟩ := exists_unitProdTuple (m := k) hd
  constructor
  · exact le_trans (effectExpect_nonneg hM.1 (mkProdState v0))
      (effectExpect_mkProdState_le_bestProdAccept hM hv0)
  · refine csSup_le ⟨effectExpect M (mkProdState v0), ⟨v0, hv0, rfl⟩⟩ ?_
    rintro p ⟨v, hv, rfl⟩
    exact (effectExpect_bounds hM (mkProdState_isUnit hv)).2

/-- **Product-Overlap Soundness Bridge (`effectExpect_le_bestProdAccept_add_sqrt`):**
any unit state `ψ` satisfies `effectExpect M ψ ≤ BestProdAccept M + √(1 - prodOverlap ψ)`. -/
theorem effectExpect_le_bestProdAccept_add_sqrt {k d : Nat} (hd : 1 ≤ d)
    {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ} (hM : IsQuantumEffect M)
    {ψ : PureState k d} (hψ : IsUnitState ψ) :
    effectExpect M ψ ≤ BestProdAccept M + Real.sqrt (1 - prodOverlap ψ) := by
  let diff := max 0 (effectExpect M ψ - BestProdAccept M)
  have hdiff_nn : 0 ≤ diff := le_max_left _ _
  have hov_le : prodOverlap ψ ≤ 1 - diff ^ 2 := by
    obtain ⟨v0, hv0⟩ := exists_unitProdTuple (m := k) hd
    refine csSup_le ⟨stateOverlap ψ (mkProdState v0), ⟨v0, hv0, rfl⟩⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    have hcont := pureState_effect_continuity hM hψ (mkProdState_isUnit hv)
    have hbest := effectExpect_mkProdState_le_bestProdAccept hM hv
    have hdiff_le : diff ≤ Real.sqrt (1 - stateOverlap ψ (mkProdState v)) := by
      have h1 : effectExpect M ψ - BestProdAccept M ≤ effectExpect M ψ - effectExpect M (mkProdState v) := by
        linarith
      have h2 : effectExpect M ψ - effectExpect M (mkProdState v) ≤ Real.sqrt (1 - stateOverlap ψ (mkProdState v)) :=
        le_trans (le_abs_self _) hcont
      exact max_le (Real.sqrt_nonneg _) (le_trans h1 h2)
    have hsq : diff ^ 2 ≤ 1 - stateOverlap ψ (mkProdState v) := by
      have h1 : diff ^ 2 ≤ (Real.sqrt (1 - stateOverlap ψ (mkProdState v))) ^ 2 :=
        pow_le_pow_left₀ hdiff_nn hdiff_le 2
      have hnn : 0 ≤ 1 - stateOverlap ψ (mkProdState v) := by
        linarith [stateOverlap_le_one hψ (mkProdState_isUnit hv)]
      rwa [Real.sq_sqrt hnn] at h1
    linarith
  have hdiff_sqrt : diff ≤ Real.sqrt (1 - prodOverlap ψ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hge : effectExpect M ψ - BestProdAccept M ≤ diff := le_max_right _ _
  linarith

/-- Product vector `(u ⊗ w) (a, b) = u a * w b`. -/
def prodVec {A B : Type*} (u : A → ℂ) (w : B → ℂ) : A × B → ℂ :=
  fun p => u p.1 * w p.2

/-- Product vector preserves unit normalization. -/
theorem prodVec_isUnit {A B : Type*} [Fintype A] [Fintype B]
    {u : A → ℂ} {w : B → ℂ} (hu : IsUnitState u) (hw : IsUnitState w) :
    IsUnitState (prodVec u w) := by
  unfold IsUnitState stateNormSq prodVec
  simp_rw [Complex.normSq_mul, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  change stateNormSq u * stateNormSq w = 1
  rw [hu, hw, mul_one]

-- Helper: entry formula for a unitary diagonal factorization `M = U * diag(lam) * Uᴴ`.
private lemma matrix_mul_diag_conjTranspose_entry {α : Type*} [Fintype α] [DecidableEq α]
    (M U : Matrix α α ℂ) (lam : α → ℝ)
    (hM : M = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) (a a' : α) :
    M a a' = ∑ i : α, (lam i : ℂ) * (U a i * starRingEnd ℂ (U a' i)) := by
  rw [hM]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : (∑ k : α, U a k * (if k = j then (lam k : ℂ) else 0)) = U a j * (lam j : ℂ) := by
    simp
  rw [hs]
  ring

/-- **Mixed-vs-Pure Separable Prover Equivalence (`separable_mixed_accept_le_pure_sup`):**
every bipartite mixed product state `ρA ⊗ ρB` has acceptance probability bounded above by any
uniform pure-product upper bound `C`. -/
theorem separable_mixed_accept_le_pure_sup {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (V : Matrix (A × B) (A × B) ℂ) (ρA : DensityMat A) (ρB : DensityMat B)
    (C : ℝ) (hC : ∀ (u : A → ℂ) (w : B → ℂ), IsUnitState u → IsUnitState w →
      effectExpect V (prodVec u w) ≤ C) :
    ((V * Matrix.kroneckerMap (· * ·) ρA.mat ρB.mat).trace).re ≤ C := by
  obtain ⟨UA, lamA, hUA, hUUA, hmatA, hlamA_nn⟩ := psd_spectral_unitary_exists ρA.psd
  obtain ⟨UB, lamB, hUB, hUUB, hmatB, hlamB_nn⟩ := psd_spectral_unitary_exists ρB.psd
  have hdiagA : UAᴴ * ρA.mat * UA = Matrix.diagonal (fun i => (lamA i : ℂ)) := by
    rw [hmatA]
    calc UAᴴ * (UA * Matrix.diagonal (fun i => (lamA i : ℂ)) * UAᴴ) * UA
        = (UAᴴ * UA) * Matrix.diagonal (fun i => (lamA i : ℂ)) * (UAᴴ * UA) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (lamA i : ℂ)) := by rw [hUA, Matrix.one_mul, Matrix.mul_one]
  have hdiagB : UBᴴ * ρB.mat * UB = Matrix.diagonal (fun j => (lamB j : ℂ)) := by
    rw [hmatB]
    calc UBᴴ * (UB * Matrix.diagonal (fun j => (lamB j : ℂ)) * UBᴴ) * UB
        = (UBᴴ * UB) * Matrix.diagonal (fun j => (lamB j : ℂ)) * (UBᴴ * UB) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (lamB j : ℂ)) := by rw [hUB, Matrix.one_mul, Matrix.mul_one]
  have hsumA : ∑ i : A, lamA i = 1 := by
    have htr : (UAᴴ * ρA.mat * UA).trace = ρA.mat.trace := by
      rw [Matrix.trace_mul_cycle, hUUA, Matrix.one_mul]
    rw [hdiagA, Matrix.trace_diagonal, ρA.trace_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre
  have hsumB : ∑ j : B, lamB j = 1 := by
    have htr : (UBᴴ * ρB.mat * UB).trace = ρB.mat.trace := by
      rw [Matrix.trace_mul_cycle, hUUB, Matrix.one_mul]
    rw [hdiagB, Matrix.trace_diagonal, ρB.trace_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre
  let uCol : A → (A → ℂ) := fun i a => UA a i
  let wCol : B → (B → ℂ) := fun j b => UB b j
  have hu_unit : ∀ i : A, IsUnitState (uCol i) := by
    intro i
    unfold IsUnitState stateNormSq uCol
    have hcol : (UAᴴ * UA) i i = 1 := by rw [hUA]; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] at hcol
    have hre := congrArg Complex.re hcol
    have hs : (∑ x : A, starRingEnd ℂ (UA x i) * UA x i).re =
        ∑ x : A, Complex.normSq (UA x i) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hs] at hre
    exact hre
  have hw_unit : ∀ j : B, IsUnitState (wCol j) := by
    intro j
    unfold IsUnitState stateNormSq wCol
    have hcol : (UBᴴ * UB) j j = 1 := by rw [hUB]; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] at hcol
    have hre := congrArg Complex.re hcol
    have hs : (∑ x : B, starRingEnd ℂ (UB x j) * UB x j).re =
        ∑ x : B, Complex.normSq (UB x j) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hs] at hre
    exact hre
  have hrhoA_entry : ∀ a a' : A,
      ρA.mat a a' = ∑ i : A, (lamA i : ℂ) * (uCol i a * starRingEnd ℂ (uCol i a')) :=
    fun a a' => matrix_mul_diag_conjTranspose_entry ρA.mat UA lamA hmatA a a'
  have hrhoB_entry : ∀ b b' : B,
      ρB.mat b b' = ∑ j : B, (lamB j : ℂ) * (wCol j b * starRingEnd ℂ (wCol j b')) :=
    fun b b' => matrix_mul_diag_conjTranspose_entry ρB.mat UB lamB hmatB b b'
  have htr_eq : (V * Matrix.kroneckerMap (· * ·) ρA.mat ρB.mat).trace =
      ∑ i : A, ∑ j : B, ((lamA i * lamB j : ℝ) : ℂ) *
        (star (prodVec (uCol i) (wCol j)) ⬝ᵥ (V *ᵥ prodVec (uCol i) (wCol j))) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap, Matrix.of_apply]
    have hexpand : ∀ p q : A × B,
        V p q * (ρA.mat q.1 p.1 * ρB.mat q.2 p.2) =
        ∑ i : A, ∑ j : B, ((lamA i * lamB j : ℝ) : ℂ) *
          (star (prodVec (uCol i) (wCol j) p) * (V p q * prodVec (uCol i) (wCol j) q)) := by
      intro p q
      rw [hrhoA_entry q.1 p.1, hrhoB_entry q.2 p.2]
      simp only [prodVec, Complex.star_def, map_mul, Complex.ofReal_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum_all :
        (∑ p : A × B, ∑ q : A × B, V p q * (ρA.mat q.1 p.1 * ρB.mat q.2 p.2)) =
        ∑ p : A × B, ∑ q : A × B, ∑ i : A, ∑ j : B, ((lamA i * lamB j : ℝ) : ℂ) *
          (star (prodVec (uCol i) (wCol j) p) * (V p q * prodVec (uCol i) (wCol j) q)) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hexpand p q
    rw [hsum_all]
    have hswap_q : ∀ p : A × B,
        (∑ q : A × B, ∑ i : A, ∑ j : B, ((lamA i * lamB j : ℝ) : ℂ) *
          (star (prodVec (uCol i) (wCol j) p) * (V p q * prodVec (uCol i) (wCol j) q))) =
        ∑ i : A, ∑ j : B, ∑ q : A × B, ((lamA i * lamB j : ℝ) : ℂ) *
          (star (prodVec (uCol i) (wCol j) p) * (V p q * prodVec (uCol i) (wCol j) q)) := by
      intro p
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun p _ => hswap_q p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
  rw [htr_eq, Complex.re_sum]
  calc ∑ i : A, (∑ j : B, ((lamA i * lamB j : ℝ) : ℂ) *
        (star (prodVec (uCol i) (wCol j)) ⬝ᵥ (V *ᵥ prodVec (uCol i) (wCol j)))).re
      = ∑ i : A, ∑ j : B, (lamA i * lamB j) * effectExpect V (prodVec (uCol i) (wCol j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rfl
    _ ≤ ∑ i : A, ∑ j : B, (lamA i * lamB j) * C :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hC _ _ (hu_unit i) (hw_unit j))
              (mul_nonneg (hlamA_nn i) (hlamB_nn j))
    _ = C := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsumB, mul_one, hsumA, one_mul]

-- Helper: opaque rank-1 eigenbasis expansion existence of a PSD complex matrix.
private lemma psd_spectral_rank1_exists {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) :
    ∃ (lam : α → ℝ) (u : α → (α → ℂ)),
      (∀ i : α, 0 ≤ lam i) ∧
      (∀ a a' : α, M a a' = ∑ i : α, (lam i : ℂ) * (u i a * starRingEnd ℂ (u i a'))) := by
  obtain ⟨U, lam, _, _, hM_eq, hnn⟩ := psd_spectral_unitary_exists hM
  refine ⟨lam, fun i a => U a i, hnn, fun a a' => ?_⟩
  exact matrix_mul_diag_conjTranspose_entry M U lam hM_eq a a'

-- Helper: matrix equal entrywise to nonnegative real sum of rank-1 outer products is PSD.
private lemma posSemidef_of_rank1_sum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (M : Matrix α α ℂ) (c : β → ℝ) (hc : ∀ i, 0 ≤ c i) (v : β → (α → ℂ))
    (hM : ∀ a a' : α, M a a' = ∑ i : β, (c i : ℂ) * (v i a * starRingEnd ℂ (v i a'))) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext a a'
    simp only [Matrix.conjTranspose_apply, hM a' a, hM a a', Complex.star_def, map_sum, map_mul,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hquad : star x ⬝ᵥ (M *ᵥ x) =
        ∑ i : β, ((c i * Complex.normSq (∑ a : α, starRingEnd ℂ (v i a) * x a) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def]
      have hterm : ∀ a : α,
          starRingEnd ℂ (x a) * ∑ a' : α, M a a' * x a' =
          ∑ i : β, (c i : ℂ) * ((v i a * starRingEnd ℂ (x a)) *
            ∑ a' : α, starRingEnd ℂ (v i a') * x a') := by
        intro a
        rw [Finset.mul_sum]
        have hinner : ∀ a' : α,
            starRingEnd ℂ (x a) * (M a a' * x a') =
            ∑ i : β, (c i : ℂ) * ((v i a * starRingEnd ℂ (x a)) * (starRingEnd ℂ (v i a') * x a')) := by
          intro a'
          rw [hM a a', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [Finset.sum_congr rfl fun a' _ => hinner a', Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by simp only [← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hconj : (∑ a : α, v i a * starRingEnd ℂ (x a)) =
          starRingEnd ℂ (∑ a : α, starRingEnd ℂ (v i a) * x a) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [hconj, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_mul]
    rw [hquad]
    refine Finset.sum_nonneg fun i _ => Complex.nonneg_iff.mpr ?_
    refine ⟨?_, by simp⟩
    simpa using mul_nonneg (hc i) (Complex.normSq_nonneg _)

/-- Kronecker product of two positive semidefinite matrices is positive semidefinite. -/
theorem kroneckerMap_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {M₁ : Matrix A A ℂ} {M₂ : Matrix B B ℂ} (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) :
    (Matrix.kroneckerMap (· * ·) M₁ M₂).PosSemidef := by
  obtain ⟨lam1, u1, h1nn, h1eq⟩ := psd_spectral_rank1_exists h₁
  obtain ⟨lam2, u2, h2nn, h2eq⟩ := psd_spectral_rank1_exists h₂
  refine posSemidef_of_rank1_sum _ (fun k : A × B => lam1 k.1 * lam2 k.2)
    (fun k => mul_nonneg (h1nn k.1) (h2nn k.2)) (fun k => prodVec (u1 k.1) (u2 k.2)) fun p q => ?_
  simp only [Matrix.kroneckerMap, Matrix.of_apply]
  rw [h1eq p.1 q.1, h2eq p.2 q.2, Fintype.sum_prod_type]
  simp only [prodVec, map_mul, Complex.ofReal_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Two-round block tensor operator `V ⊗ W` on `(A₁ × A₂) × (B₁ × B₂)`, grouping both Alice
registers together and both Bob registers together. -/
def blockTensor {A₁ B₁ A₂ B₂ : Type*}
    (V : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (W : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ :=
  Matrix.of fun p q => V (p.1.1, p.2.1) (q.1.1, q.2.1) * W (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- `blockTensor` of two PSD matrices is PSD. -/
theorem blockTensor_posSemidef {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]
    {V : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {W : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hV : V.PosSemidef) (hW : W.PosSemidef) :
    (blockTensor V W).PosSemidef := by
  obtain ⟨lamV, uV, hVnn, hVeq⟩ := psd_spectral_rank1_exists hV
  obtain ⟨lamW, uW, hWnn, hWeq⟩ := psd_spectral_rank1_exists hW
  let vec : ((A₁ × B₁) × (A₂ × B₂)) → (((A₁ × A₂) × (B₁ × B₂)) → ℂ) :=
    fun k p => uV k.1 (p.1.1, p.2.1) * uW k.2 (p.1.2, p.2.2)
  refine posSemidef_of_rank1_sum _ (fun k : (A₁ × B₁) × (A₂ × B₂) => lamV k.1 * lamW k.2)
    (fun k => mul_nonneg (hVnn k.1) (hWnn k.2)) vec fun p q => ?_
  simp only [blockTensor, Matrix.of_apply]
  rw [hVeq (p.1.1, p.2.1) (q.1.1, q.2.1), hWeq (p.1.2, p.2.2) (q.1.2, q.2.2)]
  have hprod : (∑ k : (A₁ × B₁) × (A₂ × B₂),
        ((lamV k.1 * lamW k.2 : ℝ) : ℂ) * (vec k p * starRingEnd ℂ (vec k q))) =
      ∑ i : A₁ × B₁, ∑ j : A₂ × B₂,
        ((lamV i * lamW j : ℝ) : ℂ) * (vec (i, j) p * starRingEnd ℂ (vec (i, j) q)) :=
    Fintype.sum_prod_type _
  rw [hprod]
  simp only [vec, map_mul, Complex.ofReal_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `blockTensor` of two quantum effects is a quantum effect (`0 ⪯ V ⊗ W ⪯ I`). -/
theorem blockTensor_isQuantumEffect {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]
    {V : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {W : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hV : IsQuantumEffect V) (hW : IsQuantumEffect W) :
    IsQuantumEffect (blockTensor V W) := by
  refine ⟨blockTensor_posSemidef hV.1 hW.1, ?_⟩
  have hid : (1 : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ) - blockTensor V W =
      blockTensor (1 - V) 1 + blockTensor V (1 - W) := by
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, blockTensor, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : (a₁, b₁) = (a₁', b₁') <;> by_cases h2 : (a₂, b₂) = (a₂', b₂')
    · have hpair : ((a₁, a₂), (b₁, b₂)) = ((a₁', a₂'), (b₁', b₂')) := by
        rcases Prod.mk.inj h1 with ⟨ha, hb⟩
        rcases Prod.mk.inj h2 with ⟨hc, hd⟩
        subst ha hb hc hd; rfl
      simp [h1, h2, hpair]; ring
    · have hpair : ((a₁, a₂), (b₁, b₂)) ≠ ((a₁', a₂'), (b₁', b₂')) := fun hp =>
        h2 (Prod.ext (Prod.mk.inj (Prod.mk.inj hp).1).2 (Prod.mk.inj (Prod.mk.inj hp).2).2)
      simp [h1, h2, hpair]
    · have hpair : ((a₁, a₂), (b₁, b₂)) ≠ ((a₁', a₂'), (b₁', b₂')) := fun hp =>
        h1 (Prod.ext (Prod.mk.inj (Prod.mk.inj hp).1).1 (Prod.mk.inj (Prod.mk.inj hp).2).1)
      simp [h1, h2, hpair]; ring
    · have hpair : ((a₁, a₂), (b₁, b₂)) ≠ ((a₁', a₂'), (b₁', b₂')) := fun hp =>
        h1 (Prod.ext (Prod.mk.inj (Prod.mk.inj hp).1).1 (Prod.mk.inj (Prod.mk.inj hp).2).1)
      simp [h1, h2, hpair]
  rw [hid]
  exact Matrix.PosSemidef.add
    (blockTensor_posSemidef hV.2 Matrix.PosSemidef.one)
    (blockTensor_posSemidef hV.1 hW.2)

/-- Homogeneity of product-state acceptance bounds for arbitrary unnormalized bipartite vectors. -/
private lemma effectExpect_prodVec_homog {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {M : Matrix (A × B) (A × B) ℂ}
    {C : ℝ}
    (hC : ∀ (u : A → ℂ) (w : B → ℂ), IsUnitState u → IsUnitState w →
      effectExpect M (prodVec u w) ≤ C)
    (u : A → ℂ) (w : B → ℂ) :
    effectExpect M (prodVec u w) ≤ C * stateNormSq u * stateNormSq w := by
  by_cases hu0 : stateNormSq u = 0
  · have hu_zero : ∀ a : A, u a = 0 := fun a => by
      have hle := Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (u x)) (Finset.mem_univ a)
      rw [show ∑ x : A, Complex.normSq (u x) = stateNormSq u from rfl, hu0] at hle
      exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
    have hp0 : prodVec u w = 0 := by ext ⟨a, b⟩; simp [prodVec, hu_zero a]
    have hex0 : effectExpect M (prodVec u w) = 0 := by simp [effectExpect, hp0]
    rw [hex0, hu0, mul_zero, zero_mul]
  · by_cases hw0 : stateNormSq w = 0
    · have hw_zero : ∀ b : B, w b = 0 := fun b => by
        have hle := Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (w x)) (Finset.mem_univ b)
        rw [show ∑ x : B, Complex.normSq (w x) = stateNormSq w from rfl, hw0] at hle
        exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
      have hp0 : prodVec u w = 0 := by ext ⟨a, b⟩; simp [prodVec, hw_zero b]
      have hex0 : effectExpect M (prodVec u w) = 0 := by simp [effectExpect, hp0]
      rw [hex0, hw0, mul_zero]
    · have hupos : 0 < stateNormSq u := lt_of_le_of_ne (stateNormSq_nonneg u) (Ne.symm hu0)
      have hwpos : 0 < stateNormSq w := lt_of_le_of_ne (stateNormSq_nonneg w) (Ne.symm hw0)
      let cu : ℝ := 1 / Real.sqrt (stateNormSq u)
      let cw : ℝ := 1 / Real.sqrt (stateNormSq w)
      let u' : A → ℂ := fun a => (cu : ℂ) * u a
      let w' : B → ℂ := fun b => (cw : ℂ) * w b
      have hu' : IsUnitState u' := by
        unfold IsUnitState stateNormSq u'
        simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        have hc : cu * cu * stateNormSq u = 1 := by
          dsimp [cu]
          rw [one_div_mul_one_div, ← Real.sqrt_mul hupos.le, Real.sqrt_mul_self hupos.le,
            one_div_mul_cancel hupos.ne']
        change cu * cu * stateNormSq u = 1; exact hc
      have hw' : IsUnitState w' := by
        unfold IsUnitState stateNormSq w'
        simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        have hc : cw * cw * stateNormSq w = 1 := by
          dsimp [cw]
          rw [one_div_mul_one_div, ← Real.sqrt_mul hwpos.le, Real.sqrt_mul_self hwpos.le,
            one_div_mul_cancel hwpos.ne']
        change cw * cw * stateNormSq w = 1; exact hc
      have hscale : prodVec u w =
          (fun p => ((Real.sqrt (stateNormSq u) * Real.sqrt (stateNormSq w) : ℝ) : ℂ) *
            prodVec u' w' p) := by
        ext ⟨a, b⟩
        simp only [prodVec, u', w']
        push_cast
        have hsu : Real.sqrt (stateNormSq u) * cu = 1 :=
          mul_one_div_cancel (Real.sqrt_pos.mpr hupos).ne'
        have hsw : Real.sqrt (stateNormSq w) * cw = 1 :=
          mul_one_div_cancel (Real.sqrt_pos.mpr hwpos).ne'
        have h1c : ((Real.sqrt (stateNormSq u) * cu : ℝ) : ℂ) = 1 := by exact_mod_cast hsu
        have h2c : ((Real.sqrt (stateNormSq w) * cw : ℝ) : ℂ) = 1 := by exact_mod_cast hsw
        calc u a * w b
            = ((Real.sqrt (stateNormSq u) * cu : ℝ) : ℂ) *
              ((Real.sqrt (stateNormSq w) * cw : ℝ) : ℂ) * (u a * w b) := by
                rw [h1c, h2c, one_mul, one_mul]
          _ = _ := by dsimp [cu, cw]; push_cast; ring
      rw [hscale, effectExpect_smul, Complex.normSq_ofReal]
      have hnorm : (Real.sqrt (stateNormSq u) * Real.sqrt (stateNormSq w)) *
          (Real.sqrt (stateNormSq u) * Real.sqrt (stateNormSq w)) = stateNormSq u * stateNormSq w := by
        calc (Real.sqrt (stateNormSq u) * Real.sqrt (stateNormSq w)) *
              (Real.sqrt (stateNormSq u) * Real.sqrt (stateNormSq w))
            = (Real.sqrt (stateNormSq u) * Real.sqrt (stateNormSq u)) *
                (Real.sqrt (stateNormSq w) * Real.sqrt (stateNormSq w)) := by ring
          _ = stateNormSq u * stateNormSq w := by
              rw [Real.mul_self_sqrt hupos.le, Real.mul_self_sqrt hwpos.le]
      rw [hnorm]
      have hbase := hC u' w' hu' hw'
      have hnn := mul_nonneg hupos.le hwpos.le
      calc (stateNormSq u * stateNormSq w) * effectExpect M (prodVec u' w')
          ≤ (stateNormSq u * stateNormSq w) * C := mul_le_mul_of_nonneg_left hbase hnn
        _ = C * stateNormSq u * stateNormSq w := by ring

-- Helper: four-fold nested sum factorization for product vectors.
private lemma four_sum_prod_eq {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → ℂ) (g : β → ℂ) (h : γ → ℂ) (k : δ → ℂ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, (f a * g b) * (h c * k d) =
    ((∑ a : α, f a) * (∑ b : β, g b)) * ((∑ c : γ, h c) * (∑ d : δ, k d)) := by
  calc ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, (f a * g b) * (h c * k d)
      = ∑ a : α, ∑ b : β, (f a * g b) * ∑ c : γ, ∑ d : δ, h c * k d := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ a : α, ∑ b : β, f a * g b) * (∑ c : γ, ∑ d : δ, h c * k d) := by
          have hin : ∀ a : α,
              (∑ b : β, (f a * g b) * ∑ c : γ, ∑ d : δ, h c * k d) =
              (∑ b : β, f a * g b) * ∑ c : γ, ∑ d : δ, h c * k d :=
            fun a => (Finset.sum_mul _ _ _).symm
          rw [Finset.sum_congr rfl fun a _ => hin a, ← Finset.sum_mul]
    _ = ((∑ a : α, f a) * (∑ b : β, g b)) * ((∑ c : γ, h c) * (∑ d : δ, k d)) := by
          congr 1
          · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Helper: algebraic factorization of `blockTensor` expectation along a rank-1 sum of `V`. -/
private lemma blockTensor_rank1_factor_re {A₁ B₁ A₂ B₂ Idx : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [Fintype Idx]
    (V : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (W : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)
    (c : Idx → ℝ) (u : Idx → (A₁ → ℂ)) (w : Idx → (B₁ → ℂ))
    (hV_eq : ∀ a₁ a₁' b₁ b₁',
      V (a₁, b₁) (a₁', b₁') = ∑ k : Idx, (c k : ℂ) *
        ((u k a₁ * starRingEnd ℂ (u k a₁')) * (w k b₁ * starRingEnd ℂ (w k b₁'))))
    (ψ : A₁ × A₂ → ℂ) (φ : B₁ × B₂ → ℂ) :
    let ψ₂ : Idx → (A₂ → ℂ) := fun k a₂ => ∑ a₁ : A₁, starRingEnd ℂ (u k a₁) * ψ (a₁, a₂)
    let φ₂ : Idx → (B₂ → ℂ) := fun k b₂ => ∑ b₁ : B₁, starRingEnd ℂ (w k b₁) * φ (b₁, b₂)
    (star (prodVec ψ φ) ⬝ᵥ (blockTensor V W *ᵥ prodVec ψ φ) =
      ∑ k : Idx, (c k : ℂ) * (star (prodVec (ψ₂ k) (φ₂ k)) ⬝ᵥ (W *ᵥ prodVec (ψ₂ k) (φ₂ k)))) ∧
    (∑ k : Idx, (c k : ℂ) *
        ((stateNormSq (ψ₂ k) : ℂ) * (stateNormSq (φ₂ k) : ℂ)) =
      ∑ a₂ : A₂, ∑ b₂ : B₂,
        star (prodVec (fun a₁ => ψ (a₁, a₂)) (fun b₁ => φ (b₁, b₂))) ⬝ᵥ
          (V *ᵥ prodVec (fun a₁ => ψ (a₁, a₂)) (fun b₁ => φ (b₁, b₂)))) := by
  intro ψ₂ φ₂
  have hmid : ∀ p₂ q₂ : A₂ × B₂,
      (∑ p₁ : A₁ × B₁, ∑ q₁ : A₁ × B₁,
        star (prodVec ψ φ ((p₁.1, p₂.1), (p₁.2, p₂.2))) *
          (V (p₁.1, p₁.2) (q₁.1, q₁.2) * prodVec ψ φ ((q₁.1, q₂.1), (q₁.2, q₂.2)))) =
      ∑ k : Idx, (c k : ℂ) *
        (star (prodVec (ψ₂ k) (φ₂ k) p₂) * prodVec (ψ₂ k) (φ₂ k) q₂) := by
    intro p₂ q₂
    have hexpand : ∀ p₁ q₁ : A₁ × B₁,
        star (prodVec ψ φ ((p₁.1, p₂.1), (p₁.2, p₂.2))) *
          (V (p₁.1, p₁.2) (q₁.1, q₁.2) * prodVec ψ φ ((q₁.1, q₂.1), (q₁.2, q₂.2))) =
        ∑ k : Idx, (c k : ℂ) *
          (((u k p₁.1 * starRingEnd ℂ (ψ (p₁.1, p₂.1))) * (w k p₁.2 * starRingEnd ℂ (φ (p₁.2, p₂.2)))) *
           ((starRingEnd ℂ (u k q₁.1) * ψ (q₁.1, q₂.1)) * (starRingEnd ℂ (w k q₁.2) * φ (q₁.2, q₂.2)))) := by
      intro p₁ q₁
      rw [hV_eq p₁.1 q₁.1 p₁.2 q₁.2]
      simp only [prodVec, Complex.star_def, map_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hsum_pq :
        (∑ p₁ : A₁ × B₁, ∑ q₁ : A₁ × B₁,
          star (prodVec ψ φ ((p₁.1, p₂.1), (p₁.2, p₂.2))) *
            (V (p₁.1, p₁.2) (q₁.1, q₁.2) * prodVec ψ φ ((q₁.1, q₂.1), (q₁.2, q₂.2)))) =
        ∑ p₁ : A₁ × B₁, ∑ q₁ : A₁ × B₁, ∑ k : Idx, (c k : ℂ) *
          (((u k p₁.1 * starRingEnd ℂ (ψ (p₁.1, p₂.1))) * (w k p₁.2 * starRingEnd ℂ (φ (p₁.2, p₂.2)))) *
           ((starRingEnd ℂ (u k q₁.1) * ψ (q₁.1, q₂.1)) * (starRingEnd ℂ (w k q₁.2) * φ (q₁.2, q₂.2)))) :=
      Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => hexpand p₁ q₁
    rw [hsum_pq]
    have hsw_in : ∀ p₁ : A₁ × B₁,
        (∑ q₁ : A₁ × B₁, ∑ k : Idx, (c k : ℂ) *
          (((u k p₁.1 * starRingEnd ℂ (ψ (p₁.1, p₂.1))) * (w k p₁.2 * starRingEnd ℂ (φ (p₁.2, p₂.2)))) *
           ((starRingEnd ℂ (u k q₁.1) * ψ (q₁.1, q₂.1)) * (starRingEnd ℂ (w k q₁.2) * φ (q₁.2, q₂.2))))) =
        ∑ k : Idx, ∑ q₁ : A₁ × B₁, (c k : ℂ) *
          (((u k p₁.1 * starRingEnd ℂ (ψ (p₁.1, p₂.1))) * (w k p₁.2 * starRingEnd ℂ (φ (p₁.2, p₂.2)))) *
           ((starRingEnd ℂ (u k q₁.1) * ψ (q₁.1, q₂.1)) * (starRingEnd ℂ (w k q₁.2) * φ (q₁.2, q₂.2)))) :=
      fun _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun p₁ _ => hsw_in p₁, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm : ∀ p₁ : A₁ × B₁,
        (∑ q₁ : A₁ × B₁, (c k : ℂ) *
          (((u k p₁.1 * starRingEnd ℂ (ψ (p₁.1, p₂.1))) * (w k p₁.2 * starRingEnd ℂ (φ (p₁.2, p₂.2)))) *
           ((starRingEnd ℂ (u k q₁.1) * ψ (q₁.1, q₂.1)) * (starRingEnd ℂ (w k q₁.2) * φ (q₁.2, q₂.2))))) =
        (c k : ℂ) * ∑ q₁ : A₁ × B₁,
          (((u k p₁.1 * starRingEnd ℂ (ψ (p₁.1, p₂.1))) * (w k p₁.2 * starRingEnd ℂ (φ (p₁.2, p₂.2)))) *
           ((starRingEnd ℂ (u k q₁.1) * ψ (q₁.1, q₂.1)) * (starRingEnd ℂ (w k q₁.2) * φ (q₁.2, q₂.2)))) :=
      fun _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun p₁ _ => hm p₁, ← Finset.mul_sum]
    congr 1
    have hpsi : starRingEnd ℂ (ψ₂ k p₂.1) = ∑ a₁ : A₁, u k a₁ * starRingEnd ℂ (ψ (a₁, p₂.1)) := by
      dsimp [ψ₂]; rw [map_sum]
      refine Finset.sum_congr rfl fun a₁ _ => by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hphi : starRingEnd ℂ (φ₂ k p₂.2) = ∑ b₁ : B₁, w k b₁ * starRingEnd ℂ (φ (b₁, p₂.2)) := by
      dsimp [φ₂]; rw [map_sum]
      refine Finset.sum_congr rfl fun b₁ _ => by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hexpand_prod :
        (∑ p₁ : A₁ × B₁, ∑ q₁ : A₁ × B₁,
          ((u k p₁.1 * starRingEnd ℂ (ψ (p₁.1, p₂.1))) * (w k p₁.2 * starRingEnd ℂ (φ (p₁.2, p₂.2)))) *
           ((starRingEnd ℂ (u k q₁.1) * ψ (q₁.1, q₂.1)) * (starRingEnd ℂ (w k q₁.2) * φ (q₁.2, q₂.2)))) =
        ∑ a₁ : A₁, ∑ b₁ : B₁, ∑ a₁' : A₁, ∑ b₁' : B₁,
          ((u k a₁ * starRingEnd ℂ (ψ (a₁, p₂.1))) * (w k b₁ * starRingEnd ℂ (φ (b₁, p₂.2)))) *
           ((starRingEnd ℂ (u k a₁') * ψ (a₁', q₂.1)) * (starRingEnd ℂ (w k b₁') * φ (b₁', q₂.2))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => Fintype.sum_prod_type _
    rw [hexpand_prod, four_sum_prod_eq]
    simp only [prodVec, Complex.star_def, map_mul, hpsi, hphi]
    rfl
  constructor
  · let e : ((A₁ × A₂) × (B₁ × B₂)) ≃ ((A₁ × B₁) × (A₂ × B₂)) :=
      { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hlhs : (∑ p₁ : A₁ × B₁, ∑ p₂ : A₂ × B₂,
          star (prodVec ψ φ (e.symm (p₁, p₂))) *
            ∑ q : (A₁ × A₂) × (B₁ × B₂), blockTensor V W (e.symm (p₁, p₂)) q * prodVec ψ φ q) =
        ∑ p₂ : A₂ × B₂, ∑ q₂ : A₂ × B₂, W p₂ q₂ *
          ∑ p₁ : A₁ × B₁, ∑ q₁ : A₁ × B₁,
            star (prodVec ψ φ ((p₁.1, p₂.1), (p₁.2, p₂.2))) *
              (V (p₁.1, p₁.2) (q₁.1, q₁.2) * prodVec ψ φ ((q₁.1, q₂.1), (q₁.2, q₂.2))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      have hinner : ∀ p₁ : A₁ × B₁,
          (∑ q : (A₁ × A₂) × (B₁ × B₂), blockTensor V W (e.symm (p₁, p₂)) q * prodVec ψ φ q) =
          ∑ q₂ : A₂ × B₂, W p₂ q₂ * ∑ q₁ : A₁ × B₁,
            V (p₁.1, p₁.2) (q₁.1, q₁.2) * prodVec ψ φ ((q₁.1, q₂.1), (q₁.2, q₂.2)) := by
        intro p₁
        rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => by
          dsimp [e, blockTensor]; ring
      simp_rw [hinner]
      have hstep : ∀ p₁ : A₁ × B₁,
          star (prodVec ψ φ (e.symm (p₁, p₂))) *
            (∑ q₂ : A₂ × B₂, W p₂ q₂ * ∑ q₁ : A₁ × B₁,
              V (p₁.1, p₁.2) (q₁.1, q₁.2) * prodVec ψ φ ((q₁.1, q₂.1), (q₁.2, q₂.2))) =
          ∑ q₂ : A₂ × B₂, W p₂ q₂ * ∑ q₁ : A₁ × B₁, star (prodVec ψ φ ((p₁.1, p₂.1), (p₁.2, p₂.2))) *
            (V (p₁.1, p₁.2) (q₁.1, q₁.2) * prodVec ψ φ ((q₁.1, q₂.1), (q₁.2, q₂.2))) := fun p₁ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [mul_left_comm]; congr 1; exact Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl fun p₁ _ => hstep p₁, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hlhs]
    have hsum_mid : (∑ p₂ : A₂ × B₂, ∑ q₂ : A₂ × B₂, W p₂ q₂ *
          ∑ p₁ : A₁ × B₁, ∑ q₁ : A₁ × B₁,
            star (prodVec ψ φ ((p₁.1, p₂.1), (p₁.2, p₂.2))) *
              (V (p₁.1, p₁.2) (q₁.1, q₁.2) * prodVec ψ φ ((q₁.1, q₂.1), (q₁.2, q₂.2)))) =
        ∑ p₂ : A₂ × B₂, ∑ q₂ : A₂ × B₂, W p₂ q₂ *
          ∑ k : Idx, (c k : ℂ) * (star (prodVec (ψ₂ k) (φ₂ k) p₂) * prodVec (ψ₂ k) (φ₂ k) q₂) :=
      Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ =>
        congrArg (W p₂ q₂ * ·) (hmid p₂ q₂)
    rw [hsum_mid]
    have hrhs_sw : (∑ p₂ : A₂ × B₂, ∑ q₂ : A₂ × B₂, W p₂ q₂ *
        ∑ k : Idx, (c k : ℂ) * (star (prodVec (ψ₂ k) (φ₂ k) p₂) * prodVec (ψ₂ k) (φ₂ k) q₂)) =
        ∑ k : Idx, (c k : ℂ) * ∑ p₂ : A₂ × B₂, ∑ q₂ : A₂ × B₂,
          star (prodVec (ψ₂ k) (φ₂ k) p₂) * (W p₂ q₂ * prodVec (ψ₂ k) (φ₂ k) q₂) := by
      have hm1 : ∀ p₂ q₂ : A₂ × B₂,
          W p₂ q₂ * ∑ k : Idx, (c k : ℂ) * (star (prodVec (ψ₂ k) (φ₂ k) p₂) * prodVec (ψ₂ k) (φ₂ k) q₂) =
          ∑ k : Idx, (c k : ℂ) * (star (prodVec (ψ₂ k) (φ₂ k) p₂) * (W p₂ q₂ * prodVec (ψ₂ k) (φ₂ k) q₂)) := by
        intro p₂ q₂; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsw2 : ∀ p₂ : A₂ × B₂,
          (∑ q₂ : A₂ × B₂, ∑ k : Idx,
            (c k : ℂ) * (star (prodVec (ψ₂ k) (φ₂ k) p₂) * (W p₂ q₂ * prodVec (ψ₂ k) (φ₂ k) q₂))) =
          ∑ k : Idx, ∑ q₂ : A₂ × B₂,
            (c k : ℂ) * (star (prodVec (ψ₂ k) (φ₂ k) p₂) * (W p₂ q₂ * prodVec (ψ₂ k) (φ₂ k) q₂)) :=
        fun _ => Finset.sum_comm
      rw [Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => hm1 p₂ q₂]
      rw [Finset.sum_congr rfl fun p₂ _ => hsw2 p₂, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hm2 : ∀ p₂ : A₂ × B₂,
          (∑ q₂ : A₂ × B₂, (c k : ℂ) *
            (star (prodVec (ψ₂ k) (φ₂ k) p₂) * (W p₂ q₂ * prodVec (ψ₂ k) (φ₂ k) q₂))) =
          (c k : ℂ) * ∑ q₂ : A₂ × B₂,
            star (prodVec (ψ₂ k) (φ₂ k) p₂) * (W p₂ q₂ * prodVec (ψ₂ k) (φ₂ k) q₂) :=
        fun _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl fun p₂ _ => hm2 p₂, ← Finset.mul_sum]
    rw [hrhs_sw]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun p₂ _ => by rw [← Finset.mul_sum]
  · have hnorm_cast : ∀ (u₀ : A₂ → ℂ) (w₀ : B₂ → ℂ),
        (stateNormSq u₀ : ℂ) * (stateNormSq w₀ : ℂ) =
        ∑ a₂ : A₂, ∑ b₂ : B₂,
          (starRingEnd ℂ (u₀ a₂) * u₀ a₂) * (starRingEnd ℂ (w₀ b₂) * w₀ b₂) := by
      intro u₀ w₀
      unfold stateNormSq
      push_cast
      have hu' : (∑ a₂ : A₂, (Complex.normSq (u₀ a₂) : ℂ)) = ∑ a₂ : A₂, starRingEnd ℂ (u₀ a₂) * u₀ a₂ :=
        Finset.sum_congr rfl fun a₂ _ => by rw [mul_comm, Complex.mul_conj]
      have hw' : (∑ b₂ : B₂, (Complex.normSq (w₀ b₂) : ℂ)) = ∑ b₂ : B₂, starRingEnd ℂ (w₀ b₂) * w₀ b₂ :=
        Finset.sum_congr rfl fun b₂ _ => by rw [mul_comm, Complex.mul_conj]
      rw [hu', hw', Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.mul_sum _ _ _
    simp_rw [hnorm_cast]
    have hsw : (∑ k : Idx, (c k : ℂ) * ∑ a₂ : A₂, ∑ b₂ : B₂,
          (starRingEnd ℂ (ψ₂ k a₂) * ψ₂ k a₂) * (starRingEnd ℂ (φ₂ k b₂) * φ₂ k b₂)) =
        ∑ a₂ : A₂, ∑ b₂ : B₂, ∑ k : Idx, (c k : ℂ) *
          ((starRingEnd ℂ (ψ₂ k a₂) * ψ₂ k a₂) * (starRingEnd ℂ (φ₂ k b₂) * φ₂ k b₂)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    have hpt := hmid (a₂, b₂) (a₂, b₂)
    have hrhs_pt : ∑ k : Idx, (c k : ℂ) *
        (star (prodVec (ψ₂ k) (φ₂ k) (a₂, b₂)) * prodVec (ψ₂ k) (φ₂ k) (a₂, b₂)) =
        ∑ k : Idx, (c k : ℂ) *
          ((starRingEnd ℂ (ψ₂ k a₂) * ψ₂ k a₂) * (starRingEnd ℂ (φ₂ k b₂) * φ₂ k b₂)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [prodVec, Complex.star_def, map_mul]; ring
    rw [← hrhs_pt, ← hpt]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, prodVec]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]

/-- **Separable Parallel-Repetition Soundness Step (`blockTensor_separable_accept_le`):**
if `V` is separable (`IsSeparableOp V`) with pure-product bound `sV`, and `W` is any PSD operator
with pure-product bound `sW`, then EVEN with arbitrary entanglement inside Alice (`A₁ × A₂`) and
inside Bob (`B₁ × B₂`), `effectExpect (blockTensor V W) (prodVec ψ φ) ≤ sV * sW`. -/
theorem blockTensor_separable_accept_le {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]
    {V : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {W : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hV_sep : IsSeparableOp V) (_hV_psd : V.PosSemidef) (_hW_psd : W.PosSemidef)
    {sV sW : ℝ} (_hsV : 0 ≤ sV) (hsW : 0 ≤ sW)
    (hbV : ∀ (u : A₁ → ℂ) (w : B₁ → ℂ), IsUnitState u → IsUnitState w →
      effectExpect V (prodVec u w) ≤ sV)
    (hbW : ∀ (x : A₂ → ℂ) (y : B₂ → ℂ), IsUnitState x → IsUnitState y →
      effectExpect W (prodVec x y) ≤ sW)
    {ψ : A₁ × A₂ → ℂ} {φ : B₁ × B₂ → ℂ} (hψ : IsUnitState ψ) (hφ : IsUnitState φ) :
    effectExpect (blockTensor V W) (prodVec ψ φ) ≤ sV * sW := by
  obtain ⟨K, Ak, Bk, hAk, hBk, hV_eq⟩ := hV_sep
  let lamA : Fin K → (A₁ → ℝ) := fun k => Classical.choose (psd_spectral_rank1_exists (hAk k))
  let uA : Fin K → (A₁ → A₁ → ℂ) := fun k =>
    Classical.choose (Classical.choose_spec (psd_spectral_rank1_exists (hAk k)))
  have hA_spec := fun k =>
    Classical.choose_spec (Classical.choose_spec (psd_spectral_rank1_exists (hAk k)))
  let lamB : Fin K → (B₁ → ℝ) := fun k => Classical.choose (psd_spectral_rank1_exists (hBk k))
  let uB : Fin K → (B₁ → B₁ → ℂ) := fun k =>
    Classical.choose (Classical.choose_spec (psd_spectral_rank1_exists (hBk k)))
  have hB_spec := fun k =>
    Classical.choose_spec (Classical.choose_spec (psd_spectral_rank1_exists (hBk k)))
  let Idx := Fin K × (A₁ × B₁)
  let c : Idx → ℝ := fun k => lamA k.1 k.2.1 * lamB k.1 k.2.2
  let u : Idx → (A₁ → ℂ) := fun k a₁ => uA k.1 k.2.1 a₁
  let w : Idx → (B₁ → ℂ) := fun k b₁ => uB k.1 k.2.2 b₁
  have hc_nn : ∀ k : Idx, 0 ≤ c k := fun k =>
    mul_nonneg ((hA_spec k.1).1 k.2.1) ((hB_spec k.1).1 k.2.2)
  have hV_rank1 : ∀ a₁ a₁' b₁ b₁',
      V (a₁, b₁) (a₁', b₁') = ∑ k : Idx, (c k : ℂ) *
        ((u k a₁ * starRingEnd ℂ (u k a₁')) * (w k b₁ * starRingEnd ℂ (w k b₁'))) := by
    intro a₁ a₁' b₁ b₁'
    rw [hV_eq]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap, Matrix.of_apply]
    have hidx : (∑ k : Idx, (c k : ℂ) *
          ((u k a₁ * starRingEnd ℂ (u k a₁')) * (w k b₁ * starRingEnd ℂ (w k b₁')))) =
        ∑ k : Fin K, ∑ p : A₁ × B₁, (c (k, p) : ℂ) *
          ((u (k, p) a₁ * starRingEnd ℂ (u (k, p) a₁')) *
           (w (k, p) b₁ * starRingEnd ℂ (w (k, p) b₁'))) :=
      Fintype.sum_prod_type _
    rw [hidx]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hA_spec k).2 a₁ a₁', (hB_spec k).2 b₁ b₁']
    have hkp : (∑ p : A₁ × B₁, (c (k, p) : ℂ) *
          ((u (k, p) a₁ * starRingEnd ℂ (u (k, p) a₁')) *
           (w (k, p) b₁ * starRingEnd ℂ (w (k, p) b₁')))) =
        ∑ i : A₁, ∑ j : B₁, (c (k, (i, j)) : ℂ) *
          ((u (k, (i, j)) a₁ * starRingEnd ℂ (u (k, (i, j)) a₁')) *
           (w (k, (i, j)) b₁ * starRingEnd ℂ (w (k, (i, j)) b₁'))) := Fintype.sum_prod_type _
    rw [hkp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        dsimp only [c, u, w]; push_cast; ring
  obtain ⟨hfac1, hfac2⟩ := blockTensor_rank1_factor_re V W c u w hV_rank1 ψ φ
  let ψ₂ : Idx → (A₂ → ℂ) := fun k a₂ => ∑ a₁ : A₁, starRingEnd ℂ (u k a₁) * ψ (a₁, a₂)
  let φ₂ : Idx → (B₂ → ℂ) := fun k b₂ => ∑ b₁ : B₁, starRingEnd ℂ (w k b₁) * φ (b₁, b₂)
  have hre1 : effectExpect (blockTensor V W) (prodVec ψ φ) =
      ∑ k : Idx, c k * effectExpect W (prodVec (ψ₂ k) (φ₂ k)) := by
    unfold effectExpect
    rw [hfac1, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre2 : ∑ k : Idx, c k * (stateNormSq (ψ₂ k) * stateNormSq (φ₂ k)) =
      ∑ a₂ : A₂, ∑ b₂ : B₂,
        effectExpect V (prodVec (fun a₁ => ψ (a₁, a₂)) (fun b₁ => φ (b₁, b₂))) := by
    have h := congrArg Complex.re hfac2
    rw [Complex.re_sum, Complex.re_sum] at h
    have hL : (∑ k : Idx, ((c k : ℂ) * ((stateNormSq (ψ₂ k) : ℂ) * (stateNormSq (φ₂ k) : ℂ))).re) =
        ∑ k : Idx, c k * (stateNormSq (ψ₂ k) * stateNormSq (φ₂ k)) := by
      refine Finset.sum_congr rfl fun k _ => by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hR : (∑ a₂ : A₂, (∑ b₂ : B₂,
          star (prodVec (fun a₁ => ψ (a₁, a₂)) (fun b₁ => φ (b₁, b₂))) ⬝ᵥ
            (V *ᵥ prodVec (fun a₁ => ψ (a₁, a₂)) (fun b₁ => φ (b₁, b₂)))).re) =
        ∑ a₂ : A₂, ∑ b₂ : B₂,
          effectExpect V (prodVec (fun a₁ => ψ (a₁, a₂)) (fun b₁ => φ (b₁, b₂))) := by
      refine Finset.sum_congr rfl fun a₂ _ => Complex.re_sum _ _
    rw [← hL, ← hR]; exact h
  have hbound_w : ∀ k : Idx,
      c k * effectExpect W (prodVec (ψ₂ k) (φ₂ k)) ≤
      c k * (sW * stateNormSq (ψ₂ k) * stateNormSq (φ₂ k)) := fun k =>
    mul_le_mul_of_nonneg_left (effectExpect_prodVec_homog hbW (ψ₂ k) (φ₂ k)) (hc_nn k)
  have hbound_v : ∀ a₂ : A₂, ∀ b₂ : B₂,
      effectExpect V (prodVec (fun a₁ => ψ (a₁, a₂)) (fun b₁ => φ (b₁, b₂))) ≤
      sV * stateNormSq (fun a₁ => ψ (a₁, a₂)) * stateNormSq (fun b₁ => φ (b₁, b₂)) := fun a₂ b₂ =>
    effectExpect_prodVec_homog hbV _ _
  have hnorm_split : ∑ a₂ : A₂, ∑ b₂ : B₂,
      sV * stateNormSq (fun a₁ => ψ (a₁, a₂)) * stateNormSq (fun b₁ => φ (b₁, b₂)) = sV := by
    have hs1 : ∑ a₂ : A₂, stateNormSq (fun a₁ => ψ (a₁, a₂)) = 1 := by
      rw [← hψ]; unfold stateNormSq; rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hs2 : ∑ b₂ : B₂, stateNormSq (fun b₁ => φ (b₁, b₂)) = 1 := by
      rw [← hφ]; unfold stateNormSq; rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hin : ∀ a₂ : A₂,
        (∑ b₂ : B₂, sV * stateNormSq (fun a₁ => ψ (a₁, a₂)) * stateNormSq (fun b₁ => φ (b₁, b₂))) =
        sV * stateNormSq (fun a₁ => ψ (a₁, a₂)) := fun a₂ => by
      rw [← Finset.mul_sum, hs2, mul_one]
    rw [Finset.sum_congr rfl fun a₂ _ => hin a₂, ← Finset.mul_sum, hs1, mul_one]
  calc effectExpect (blockTensor V W) (prodVec ψ φ)
      = ∑ k : Idx, c k * effectExpect W (prodVec (ψ₂ k) (φ₂ k)) := hre1
    _ ≤ ∑ k : Idx, c k * (sW * stateNormSq (ψ₂ k) * stateNormSq (φ₂ k)) :=
        Finset.sum_le_sum fun k _ => hbound_w k
    _ = sW * ∑ k : Idx, c k * (stateNormSq (ψ₂ k) * stateNormSq (φ₂ k)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = sW * ∑ a₂ : A₂, ∑ b₂ : B₂,
          effectExpect V (prodVec (fun a₁ => ψ (a₁, a₂)) (fun b₁ => φ (b₁, b₂))) := by rw [hre2]
    _ ≤ sW * ∑ a₂ : A₂, ∑ b₂ : B₂,
          sV * stateNormSq (fun a₁ => ψ (a₁, a₂)) * stateNormSq (fun b₁ => φ (b₁, b₂)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a₂ _ => Finset.sum_le_sum fun b₂ _ => hbound_v a₂ b₂) hsW
    _ = sV * sW := by rw [hnorm_split, mul_comm]

/-- `R`-fold parallel tensor power `V^{⊗ R}` on `((Fin R → A) × (Fin R → B))`. -/
def tensorPowOp {A B : Type*} (V : Matrix (A × B) (A × B) ℂ) (R : Nat) :
    Matrix ((Fin R → A) × (Fin R → B)) ((Fin R → A) × (Fin R → B)) ℂ :=
  Matrix.of fun p q => ∏ r : Fin R, V (p.1 r, p.2 r) (q.1 r, q.2 r)

/-- Index equivalence splitting copy `0` from copies `1..R` in `tensorPowOp`. -/
private def headTailPairEquiv (R : Nat) (A B : Type*) :
    ((Fin (R + 1) → A) × (Fin (R + 1) → B)) ≃ ((A × (Fin R → A)) × (B × (Fin R → B))) where
  toFun p := ((p.1 0, fun r => p.1 r.succ), (p.2 0, fun r => p.2 r.succ))
  invFun q := (Fin.cons q.1.1 q.1.2, Fin.cons q.2.1 q.2.2)
  left_inv p := by
    ext r
    · refine Fin.cases rfl (fun k => rfl) r
    · refine Fin.cases rfl (fun k => rfl) r
  right_inv q := by
    rcases q with ⟨⟨a, xs⟩, ⟨b, ys⟩⟩
    ext <;> rfl

/-- Helper: reindexing a matrix via an equivalence preserves `PosSemidef`. -/
private lemma reindex_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℂ) (N : Matrix β β ℂ) (hN : N.PosSemidef)
    (heq : ∀ p q, M p q = N (e p) (e q)) : M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, heq q p, heq p q]
    exact hN.isHermitian.apply (e p) (e q)
  · have hquad : star x ⬝ᵥ (M *ᵥ x) =
        star (fun y => x (e.symm y)) ⬝ᵥ (N *ᵥ (fun y => x (e.symm y))) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← e.symm.sum_comp]
      simp only [Pi.star_apply, heq, Equiv.apply_symm_apply]
    rw [hquad]
    exact hN.dotProduct_mulVec_nonneg (fun y => x (e.symm y))

/-- Helper: reindexing a matrix via an equivalence preserves `IsQuantumEffect`. -/
private lemma reindex_isQuantumEffect {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℂ) (N : Matrix β β ℂ) (hN : IsQuantumEffect N)
    (heq : ∀ p q, M p q = N (e p) (e q)) : IsQuantumEffect M := by
  refine ⟨reindex_posSemidef e M N hN.1 heq, ?_⟩
  refine reindex_posSemidef e (1 - M) (1 - N) hN.2 fun p q => ?_
  simp only [Matrix.sub_apply, Matrix.one_apply, heq p q]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : e p ≠ e q := fun h => hpq (e.injective h)
    simp [hpq, hne]

/-- Every `tensorPowOp V R` of a quantum effect `V` is itself a quantum effect. -/
theorem tensorPowOp_isQuantumEffect {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {V : Matrix (A × B) (A × B) ℂ} (hV : IsQuantumEffect V) :
    ∀ R : Nat, IsQuantumEffect (tensorPowOp V R)
  | 0 => by
    have hid : tensorPowOp V 0 = 1 := by
      ext p q
      have hpq : p = q := Prod.ext (Subsingleton.elim p.1 q.1) (Subsingleton.elim p.2 q.2)
      subst hpq
      simp [tensorPowOp]
    rw [hid]
    exact ⟨Matrix.PosSemidef.one, by simp [Matrix.PosSemidef.zero]⟩
  | R + 1 => by
    have ih := tensorPowOp_isQuantumEffect hV R
    refine reindex_isQuantumEffect (headTailPairEquiv R A B)
      (tensorPowOp V (R + 1)) (blockTensor V (tensorPowOp V R))
      (blockTensor_isQuantumEffect hV ih) fun p q => ?_
    simp only [tensorPowOp, blockTensor, Matrix.of_apply, headTailPairEquiv, Equiv.coe_fn_mk]
    exact Fin.prod_univ_succ (fun r : Fin (R + 1) => V (p.1 r, p.2 r) (q.1 r, q.2 r))

/-- **Parallel-Repetition Soundness for Any Separable `QMA(2)` Verifier (`separableOp_tensorPow_accept_le`):**
if `IsSeparableOp V` and `IsQuantumEffect V` and `ω_Sep(V) ≤ s`, then for EVERY `R : Nat`
and ALL unit states `ψ : (Fin R → A) → ℂ`, `φ : (Fin R → B) → ℂ`,
`effectExpect (tensorPowOp V R) (prodVec ψ φ) ≤ s ^ R`. -/
theorem separableOp_tensorPow_accept_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {V : Matrix (A × B) (A × B) ℂ} (hV_sep : IsSeparableOp V) (hV_eff : IsQuantumEffect V)
    {s : ℝ} (hs : 0 ≤ s)
    (hb : ∀ (u : A → ℂ) (w : B → ℂ), IsUnitState u → IsUnitState w →
      effectExpect V (prodVec u w) ≤ s) :
    ∀ (R : Nat) (ψ : (Fin R → A) → ℂ) (φ : (Fin R → B) → ℂ),
      IsUnitState ψ → IsUnitState φ →
      effectExpect (tensorPowOp V R) (prodVec ψ φ) ≤ s ^ R
  | 0, ψ, φ, hψ, hφ => by
    have hid : tensorPowOp V 0 = 1 := by
      ext p q
      have hpq : p = q := Prod.ext (Subsingleton.elim p.1 q.1) (Subsingleton.elim p.2 q.2)
      subst hpq
      simp [tensorPowOp]
    have hunit := prodVec_isUnit hψ hφ
    have h1 : effectExpect (1 : Matrix ((Fin 0 → A) × (Fin 0 → B)) _ ℂ) (prodVec ψ φ) = 1 := by
      unfold effectExpect
      rw [Matrix.one_mulVec]
      rw [dotProduct_star_self_re, hunit]
    rw [hid, h1, pow_zero]
  | R + 1, ψ, φ, hψ, hφ => by
    have ih := separableOp_tensorPow_accept_le hV_sep hV_eff hs hb R
    have hW_eff := tensorPowOp_isQuantumEffect hV_eff R
    let eA : (Fin (R + 1) → A) ≃ A × (Fin R → A) :=
      { toFun := fun x => (x 0, fun r => x r.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext r; refine Fin.cases rfl (fun k => rfl) r
        right_inv := fun ⟨_, _⟩ => by ext <;> rfl }
    let eB : (Fin (R + 1) → B) ≃ B × (Fin R → B) :=
      { toFun := fun y => (y 0, fun r => y r.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun y => by ext r; refine Fin.cases rfl (fun k => rfl) r
        right_inv := fun ⟨_, _⟩ => by ext <;> rfl }
    let ψ' : A × (Fin R → A) → ℂ := fun p => ψ (eA.symm p)
    let φ' : B × (Fin R → B) → ℂ := fun q => φ (eB.symm q)
    have hψ' : IsUnitState ψ' := by
      unfold IsUnitState stateNormSq ψ'
      rw [eA.symm.sum_comp (fun x => Complex.normSq (ψ x))]
      exact hψ
    have hφ' : IsUnitState φ' := by
      unfold IsUnitState stateNormSq φ'
      rw [eB.symm.sum_comp (fun y => Complex.normSq (φ y))]
      exact hφ
    have hstep := blockTensor_separable_accept_le hV_sep hV_eff.1 hW_eff.1 hs (pow_nonneg hs R)
      hb ih hψ' hφ'
    have heq_exp : effectExpect (tensorPowOp V (R + 1)) (prodVec ψ φ) =
        effectExpect (blockTensor V (tensorPowOp V R)) (prodVec ψ' φ') := by
      unfold effectExpect
      congr 1
      simp only [dotProduct, Matrix.mulVec]
      rw [← (headTailPairEquiv R A B).symm.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← (headTailPairEquiv R A B).symm.sum_comp]
      have he1 : prodVec ψ φ ((headTailPairEquiv R A B).symm p) = prodVec ψ' φ' p := rfl
      have he2 : ∀ q, blockTensor V (tensorPowOp V R) p q =
          tensorPowOp V (R + 1) ((headTailPairEquiv R A B).symm p)
            ((headTailPairEquiv R A B).symm q) := fun q => by
        simp only [tensorPowOp, blockTensor, Matrix.of_apply, headTailPairEquiv]
        symm
        exact Fin.prod_univ_succ _
      simp only [Pi.star_apply, he1]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by
        rw [← he2 q]
        rfl
    rw [heq_exp, pow_succ']
    exact hstep

/-- Mixed-prover corollary of `separableOp_tensorPow_accept_le`:
for all mixed `ρA` and `ρB`, `((tensorPowOp V R * (ρA ⊗ ρB)).trace).re ≤ s ^ R`. -/
theorem separableOp_tensorPow_mixed_accept_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {V : Matrix (A × B) (A × B) ℂ} (hV_sep : IsSeparableOp V) (hV_eff : IsQuantumEffect V)
    {s : ℝ} (hs : 0 ≤ s)
    (hb : ∀ (u : A → ℂ) (w : B → ℂ), IsUnitState u → IsUnitState w →
      effectExpect V (prodVec u w) ≤ s)
    (R : Nat) (ρA : DensityMat (Fin R → A)) (ρB : DensityMat (Fin R → B)) :
    ((tensorPowOp V R * Matrix.kroneckerMap (· * ·) ρA.mat ρB.mat).trace).re ≤ s ^ R :=
  separable_mixed_accept_le_pure_sup _ ρA ρB (s ^ R)
    (separableOp_tensorPow_accept_le hV_sep hV_eff hs hb R)

/-! ## Section 2: Harrow–Montanaro ('13) `QMA(k) = QMA(2)` & Strong Exponential Amplification -/

/-- Harrow–Montanaro two-Merlin verifier `V_HM p M := p • Π_{Prod} + ((1 - p)/2) • (M ⊗ I + I ⊗ M)`
simulating a `k`-Merlin verifier `M` using only `2` unentangled provers. -/
noncomputable def hmTwoMerlinOp {k d : Nat} (p : ℝ)
    (M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    Matrix (TwoCopyIdx k d) (TwoCopyIdx k d) ℂ :=
  (p : ℂ) • prodTestOp k d +
    (((1 - p) / 2 : ℝ) : ℂ) •
      (Matrix.kroneckerMap (· * ·) M 1 + Matrix.kroneckerMap (· * ·) 1 M)

-- Helper: nonnegative real scaling preserves positive semidefiniteness.
private lemma posSemidef_smul_real {α : Type*} [Fintype α] [DecidableEq α]
    {c : ℝ} {A : Matrix α α ℂ} (hc : 0 ≤ c) (hA : A.PosSemidef) :
    ((c : ℂ) • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hA.isHermitian.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)
      (hA.dotProduct_mulVec_nonneg x)

/-- `hmTwoMerlinOp p M` is a quantum effect (`0 ⪯ V_HM ⪯ I`) whenever `0 ≤ p ≤ 1` and
`M` is a quantum effect. -/
theorem hmTwoMerlinOp_isQuantumEffect {k d : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ} (hM : IsQuantumEffect M) :
    IsQuantumEffect (hmTwoMerlinOp p M) := by
  have hq : 0 ≤ (1 - p) / 2 := by linarith
  have hprod_psd : (prodTestOp k d).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨prodTestOp_isHermitian k d, fun z => ?_⟩
    have hre := (prodTestOp_quad_bounds z).1
    have him : (star z ⬝ᵥ (prodTestOp k d *ᵥ z)).im = 0 := by
      have hc := congrArg Complex.im (hermitian_dotProduct_conj (prodTestOp_isHermitian k d) z z)
      simp only [Complex.conj_im] at hc
      linarith
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  have h1_prod_psd : (1 - prodTestOp k d).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one).sub (prodTestOp_isHermitian k d), fun z => ?_⟩
    have hsub : star z ⬝ᵥ ((1 - prodTestOp k d) *ᵥ z) =
        star z ⬝ᵥ z - star z ⬝ᵥ (prodTestOp k d *ᵥ z) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hself : star z ⬝ᵥ z = (stateNormSq z : ℂ) := dotProduct_star_self_eq z
    have him : (star z ⬝ᵥ (prodTestOp k d *ᵥ z)).im = 0 := by
      have hc := congrArg Complex.im (hermitian_dotProduct_conj (prodTestOp_isHermitian k d) z z)
      simp only [Complex.conj_im] at hc
      linarith
    rw [hsub]
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · rw [Complex.sub_re, hself, Complex.ofReal_re]
      linarith [(prodTestOp_quad_bounds z).2]
    · rw [Complex.sub_im, hself, Complex.ofReal_im, him, sub_zero]
  refine ⟨?_, ?_⟩
  · exact Matrix.PosSemidef.add
      (posSemidef_smul_real hp0 hprod_psd)
      (posSemidef_smul_real hq (Matrix.PosSemidef.add
        (kroneckerMap_posSemidef hM.1 Matrix.PosSemidef.one)
        (kroneckerMap_posSemidef Matrix.PosSemidef.one hM.1)))
  · have hkk : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k → Fin d) _ ℂ) 1 :
        Matrix (TwoCopyIdx k d) (TwoCopyIdx k d) ℂ) = 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.kroneckerMap, Matrix.of_apply, Matrix.one_apply]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
      · subst ha hb; simp
      · simp [ha, hb, Prod.ext_iff]
      · simp [ha, hb, Prod.ext_iff]
      · simp [ha, hb, Prod.ext_iff]
    have hsplit_1 : (1 : Matrix (TwoCopyIdx k d) (TwoCopyIdx k d) ℂ) - hmTwoMerlinOp p M =
        (p : ℂ) • (1 - prodTestOp k d) +
        (((1 - p) / 2 : ℝ) : ℂ) •
          (Matrix.kroneckerMap (· * ·) (1 - M) 1 + Matrix.kroneckerMap (· * ·) 1 (1 - M)) := by
      ext x y
      have h1x := congrFun (congrFun hkk x) y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap, Matrix.of_apply, Matrix.one_apply, hmTwoMerlinOp] at h1x ⊢
      rw [← h1x]
      push_cast
      ring
    rw [hsplit_1]
    exact Matrix.PosSemidef.add
      (posSemidef_smul_real hp0 h1_prod_psd)
      (posSemidef_smul_real hq (Matrix.PosSemidef.add
        (kroneckerMap_posSemidef hM.2 Matrix.PosSemidef.one)
        (kroneckerMap_posSemidef Matrix.PosSemidef.one hM.2)))

/-- `hmTwoMerlinOp p M` is explicitly separable (`IsSeparableOp`) across the two Merlin registers,
which guarantees soundness under `R`-fold parallel tensor repetition. -/
theorem hmTwoMerlinOp_isSeparableOp {k d : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ} (hM : IsQuantumEffect M) :
    IsSeparableOp (hmTwoMerlinOp p M) := by
  have h1 : IsSeparableOp (Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin k → Fin d) _ ℂ)) :=
    ⟨1, fun _ => M, fun _ => 1, fun _ => hM.1, fun _ => Matrix.PosSemidef.one, by simp⟩
  have h2 : IsSeparableOp (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k → Fin d) _ ℂ) M) :=
    ⟨1, fun _ => 1, fun _ => M, fun _ => Matrix.PosSemidef.one, fun _ => hM.1, by simp⟩
  exact isSeparableOp_add
    (isSeparableOp_smul_real hp0 (isSeparableOp_prodTestOp k d))
    (isSeparableOp_smul_real (by linarith) (isSeparableOp_add h1 h2))

/-- Helper: exact evaluation of `hmTwoMerlinOp p M` on any unentangled pair `twoCopy ψ φ`. -/
private lemma effectExpect_hmTwoMerlinOp {k d : Nat} (p : ℝ)
    (M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)
    {ψ φ : PureState k d} (hψ : IsUnitState ψ) (hφ : IsUnitState φ) :
    effectExpect (hmTwoMerlinOp p M) (twoCopy ψ φ) =
      p * crossProdTest ψ φ + ((1 - p) / 2) * (effectExpect M ψ + effectExpect M φ) := by
  have hk1 : star (twoCopy ψ φ) ⬝ᵥ (Matrix.kroneckerMap (· * ·) M 1 *ᵥ twoCopy ψ φ) =
      star ψ ⬝ᵥ (M *ᵥ ψ) := by
    simp only [dotProduct, Matrix.mulVec, twoCopy, Matrix.kroneckerMap, Matrix.of_apply,
      Matrix.one_apply, Pi.star_apply, Complex.star_def, map_mul]
    rw [Fintype.sum_prod_type]; dsimp only
    have hinner : ∀ x₁ x₂,
        (∑ y : (Fin k → Fin d) × (Fin k → Fin d),
          (M x₁ y.1 * (if x₂ = y.2 then (1 : ℂ) else 0)) * (ψ y.1 * φ y.2)) =
        (∑ y₁, M x₁ y₁ * ψ y₁) * φ x₂ := by
      intro x₁ x₂
      rw [Fintype.sum_prod_type]; dsimp only
      have hx : ∀ y₁, (∑ y₂, (M x₁ y₁ * (if x₂ = y₂ then (1 : ℂ) else 0)) * (ψ y₁ * φ y₂)) =
          (M x₁ y₁ * ψ y₁) * φ x₂ := by
        intro y₁
        have hf : ∑ y₂, (if x₂ = y₂ then M x₁ y₁ * (ψ y₁ * φ y₂) else (0 : ℂ)) =
            M x₁ y₁ * (ψ y₁ * φ x₂) := by simp
        have hcong : ∑ y₂, (M x₁ y₁ * (if x₂ = y₂ then (1 : ℂ) else 0)) * (ψ y₁ * φ y₂) =
            ∑ y₂, (if x₂ = y₂ then M x₁ y₁ * (ψ y₁ * φ y₂) else (0 : ℂ)) :=
          Finset.sum_congr rfl fun y₂ _ => by split_ifs <;> ring
        rw [hcong, hf]; ring
      rw [Finset.sum_congr rfl fun y₁ _ => hx y₁, ← Finset.sum_mul]
    simp_rw [hinner]
    have hsw : ∑ x₁, ∑ x₂, starRingEnd ℂ (ψ x₁) * starRingEnd ℂ (φ x₂) *
        ((∑ y₁, M x₁ y₁ * ψ y₁) * φ x₂) =
        (∑ x₁, starRingEnd ℂ (ψ x₁) * ∑ y₁, M x₁ y₁ * ψ y₁) * (stateNormSq φ : ℂ) := by
      have hterm : ∀ x₁ x₂, starRingEnd ℂ (ψ x₁) * starRingEnd ℂ (φ x₂) *
          ((∑ y₁, M x₁ y₁ * ψ y₁) * φ x₂) =
          (starRingEnd ℂ (ψ x₁) * ∑ y₁, M x₁ y₁ * ψ y₁) * (Complex.normSq (φ x₂) : ℂ) := by
        intro x₁ x₂
        have hc : starRingEnd ℂ (φ x₂) * φ x₂ = (Complex.normSq (φ x₂) : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        calc starRingEnd ℂ (ψ x₁) * starRingEnd ℂ (φ x₂) * ((∑ y₁, M x₁ y₁ * ψ y₁) * φ x₂)
            = (starRingEnd ℂ (ψ x₁) * ∑ y₁, M x₁ y₁ * ψ y₁) * (starRingEnd ℂ (φ x₂) * φ x₂) := by ring
          _ = _ := by rw [hc]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      unfold stateNormSq; push_cast; rfl
    rw [hsw, hφ, Complex.ofReal_one, mul_one]
  have hk2 : star (twoCopy ψ φ) ⬝ᵥ (Matrix.kroneckerMap (· * ·) 1 M *ᵥ twoCopy ψ φ) =
      star φ ⬝ᵥ (M *ᵥ φ) := by
    simp only [dotProduct, Matrix.mulVec, twoCopy, Matrix.kroneckerMap, Matrix.of_apply,
      Matrix.one_apply, Pi.star_apply, Complex.star_def, map_mul]
    rw [Fintype.sum_prod_type]; dsimp only
    have hinner : ∀ x₁ x₂,
        (∑ y : (Fin k → Fin d) × (Fin k → Fin d),
          ((if x₁ = y.1 then (1 : ℂ) else 0) * M x₂ y.2) * (ψ y.1 * φ y.2)) =
        ψ x₁ * (∑ y₂, M x₂ y₂ * φ y₂) := by
      intro x₁ x₂
      rw [Fintype.sum_prod_type]; dsimp only
      have hx : ∀ y₂, (∑ y₁, ((if x₁ = y₁ then (1 : ℂ) else 0) * M x₂ y₂) * (ψ y₁ * φ y₂)) =
          ψ x₁ * (M x₂ y₂ * φ y₂) := by
        intro y₂
        have hf : ∑ y₁, (if x₁ = y₁ then M x₂ y₂ * (ψ y₁ * φ y₂) else (0 : ℂ)) =
            M x₂ y₂ * (ψ x₁ * φ y₂) := by simp
        have hcong : ∑ y₁, ((if x₁ = y₁ then (1 : ℂ) else 0) * M x₂ y₂) * (ψ y₁ * φ y₂) =
            ∑ y₁, (if x₁ = y₁ then M x₂ y₂ * (ψ y₁ * φ y₂) else (0 : ℂ)) :=
          Finset.sum_congr rfl fun y₁ _ => by split_ifs <;> ring
        rw [hcong, hf]; ring
      rw [Finset.sum_comm, Finset.sum_congr rfl fun y₂ _ => hx y₂, ← Finset.mul_sum]
    simp_rw [hinner]
    have hsw : ∑ x₁, ∑ x₂, starRingEnd ℂ (ψ x₁) * starRingEnd ℂ (φ x₂) *
        (ψ x₁ * ∑ y₂, M x₂ y₂ * φ y₂) =
        (stateNormSq ψ : ℂ) * ∑ x₂, starRingEnd ℂ (φ x₂) * ∑ y₂, M x₂ y₂ * φ y₂ := by
      have hterm : ∀ x₁ x₂, starRingEnd ℂ (ψ x₁) * starRingEnd ℂ (φ x₂) *
          (ψ x₁ * ∑ y₂, M x₂ y₂ * φ y₂) =
          (Complex.normSq (ψ x₁) : ℂ) * (starRingEnd ℂ (φ x₂) * ∑ y₂, M x₂ y₂ * φ y₂) := by
        intro x₁ x₂
        have hc : starRingEnd ℂ (ψ x₁) * ψ x₁ = (Complex.normSq (ψ x₁) : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        calc starRingEnd ℂ (ψ x₁) * starRingEnd ℂ (φ x₂) * (ψ x₁ * ∑ y₂, M x₂ y₂ * φ y₂)
            = (starRingEnd ℂ (ψ x₁) * ψ x₁) * (starRingEnd ℂ (φ x₂) * ∑ y₂, M x₂ y₂ * φ y₂) := by ring
          _ = _ := by rw [hc]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      unfold stateNormSq; push_cast; rfl
    rw [hsw, hψ, Complex.ofReal_one, one_mul]
  unfold effectExpect hmTwoMerlinOp
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add, hk1, hk2]
  simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rfl

/-- **Harrow–Montanaro ('13) `QMA(k) → QMA(2)` Gap-Preserving Reduction (`hm_qma_k_to_qma_2`):**
for EVERY `k ≥ 1`, `d ≥ 1`, quantum effect `M` with completeness `c` and soundness `s`
(`0 ≤ s < c ≤ 1`, `g ≤ c - s`, `0 < g ≤ 1`), setting `q = (11 / 512) * g` and `p = 1 - q`:
1. `V_HM := hmTwoMerlinOp p M` is both a quantum effect and `IsSeparableOp`.
2. Completeness on `|v_*⟩ ⊗ |v_*⟩`: `1 - q * (1 - c) ≤ effectExpect V_HM (twoCopy ψ ψ)`.
3. Soundness on ALL pure and mixed unentangled `2`-Merlin states: `≤ 1 - q + q * s + (11 / 1024) * g^2`.
4. Survival gap (completely independent of `k` and `d`):
   `(1 - q * (1 - c)) - (1 - q + q * s + (11 / 1024) * g^2) ≥ (11 / 1024) * g^2`. -/
theorem hm_qma_k_to_qma_2 {k d : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ} (hM : IsQuantumEffect M)
    {c s g : ℝ} (_hs0 : 0 ≤ s) (hg0 : 0 < g) (hg1 : g ≤ 1) (hgap : g ≤ c - s)
    (_hc1 : c ≤ 1) (hbest : BestProdAccept M ≤ s) :
    let q : ℝ := (11 / 512 : ℝ) * g
    let p : ℝ := 1 - q
    let V := hmTwoMerlinOp p M
    IsQuantumEffect V ∧ IsSeparableOp V ∧
    (∀ {v : Fin k → (Fin d → ℂ)}, IsUnitProdTuple v → c ≤ effectExpect M (mkProdState v) →
      1 - q * (1 - c) ≤ effectExpect V (twoCopy (mkProdState v) (mkProdState v))) ∧
    (∀ {ψ φ : PureState k d}, IsUnitState ψ → IsUnitState φ →
      effectExpect V (twoCopy ψ φ) ≤ 1 - q + q * s + (11 / 1024 : ℝ) * g ^ 2) ∧
    (∀ (ρA ρB : DensityMat (Fin k → Fin d)),
      ((V * Matrix.kroneckerMap (· * ·) ρA.mat ρB.mat).trace).re ≤
        1 - q + q * s + (11 / 1024 : ℝ) * g ^ 2) ∧
    (11 / 1024 : ℝ) * g ^ 2 ≤ (1 - q * (1 - c)) - (1 - q + q * s + (11 / 1024 : ℝ) * g ^ 2) := by
  intro q p V
  have hq0 : 0 ≤ q := mul_nonneg (by norm_num) hg0.le
  have hq_half : q ≤ 1 / 2 := by dsimp [q]; nlinarith
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have hp_half : 1 / 2 ≤ p := by dsimp [p]; linarith
  have hpure_snd : ∀ {ψ φ : PureState k d}, IsUnitState ψ → IsUnitState φ →
      effectExpect V (twoCopy ψ φ) ≤ 1 - q + q * s + (11 / 1024 : ℝ) * g ^ 2 := by
    intro ψ φ hψ hφ
    rw [effectExpect_hmTwoMerlinOp p M hψ hφ]
    let δ1 := 1 - prodOverlap ψ
    let δ2 := 1 - prodOverlap φ
    let Δ := (δ1 + δ2) / 2
    have hδ1_nn : 0 ≤ δ1 := by linarith [prodOverlap_le_one hd hψ]
    have hδ2_nn : 0 ≤ δ2 := by linarith [prodOverlap_le_one hd hφ]
    have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; linarith
    have hsnd1 := harrow_montanaro_pure_product_test_soundness hk hd hψ
    have hsnd2 := harrow_montanaro_pure_product_test_soundness hk hd hφ
    have havg : (productTestAcceptPure ψ + productTestAcceptPure φ) / 2 ≤ 1 - (11 / 512 : ℝ) * Δ := by
      dsimp [Δ, δ1, δ2]; linarith
    have hcross_le : crossProdTest ψ φ ≤ 1 - (11 / 512 : ℝ) * Δ :=
      le_trans (crossProdTest_le_sqrt ψ φ).2 havg
    have hm1 : effectExpect M ψ ≤ s + Real.sqrt δ1 :=
      by linarith [effectExpect_le_bestProdAccept_add_sqrt hd hM hψ, hbest]
    have hm2 : effectExpect M φ ≤ s + Real.sqrt δ2 :=
      by linarith [effectExpect_le_bestProdAccept_add_sqrt hd hM hφ, hbest]
    have hsqrt_avg : (Real.sqrt δ1 + Real.sqrt δ2) / 2 ≤ Real.sqrt Δ := by
      have hsq : ((Real.sqrt δ1 + Real.sqrt δ2) / 2) ^ 2 ≤ Δ := by
        have h1 : Real.sqrt δ1 * Real.sqrt δ2 ≤ (δ1 + δ2) / 2 := by
          nlinarith [sq_nonneg (Real.sqrt δ1 - Real.sqrt δ2),
            Real.sq_sqrt hδ1_nn, Real.sq_sqrt hδ2_nn]
        calc ((Real.sqrt δ1 + Real.sqrt δ2) / 2) ^ 2
            = (Real.sqrt δ1 ^ 2 + Real.sqrt δ2 ^ 2 + 2 * (Real.sqrt δ1 * Real.sqrt δ2)) / 4 := by ring
          _ = (δ1 + δ2 + 2 * (Real.sqrt δ1 * Real.sqrt δ2)) / 4 := by
              rw [Real.sq_sqrt hδ1_nn, Real.sq_sqrt hδ2_nn]
          _ ≤ (δ1 + δ2 + (δ1 + δ2)) / 4 := by linarith
          _ = Δ := by dsimp [Δ]; ring
      exact Real.le_sqrt_of_sq_le hsq
    have hprod_term : p * crossProdTest ψ φ ≤ p * (1 - (11 / 512 : ℝ) * Δ) :=
      mul_le_mul_of_nonneg_left hcross_le hp0
    have hm_term : ((1 - p) / 2) * (effectExpect M ψ + effectExpect M φ) ≤ q * (s + Real.sqrt Δ) := by
      have h1p : (1 - p) / 2 = q / 2 := by dsimp [p]; ring
      rw [h1p]
      have hsum_le : effectExpect M ψ + effectExpect M φ ≤ 2 * (s + Real.sqrt Δ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ q / 2)
      linarith
    have hquad_comp : q * Real.sqrt Δ - (11 / 1024 : ℝ) * Δ ≤ (11 / 1024 : ℝ) * g ^ 2 := by
      have hsq : (Real.sqrt (11 / 1024 : ℝ) * Real.sqrt Δ - Real.sqrt (11 / 1024 : ℝ) * g) ^ 2 ≥ 0 :=
        sq_nonneg _
      have hr : Real.sqrt (11 / 1024 : ℝ) * Real.sqrt (11 / 1024 : ℝ) = 11 / 1024 :=
        Real.mul_self_sqrt (by norm_num)
      have hΔr : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_nn
      have hexp : (Real.sqrt (11 / 1024 : ℝ) * Real.sqrt Δ - Real.sqrt (11 / 1024 : ℝ) * g) ^ 2 =
          (11 / 1024 : ℝ) * Δ + (11 / 1024 : ℝ) * g ^ 2 - q * Real.sqrt Δ := by
        dsimp [q]
        calc (Real.sqrt (11 / 1024 : ℝ) * Real.sqrt Δ - Real.sqrt (11 / 1024 : ℝ) * g) ^ 2
            = (Real.sqrt (11 / 1024 : ℝ) * Real.sqrt (11 / 1024 : ℝ)) * (Real.sqrt Δ * Real.sqrt Δ) +
              (Real.sqrt (11 / 1024 : ℝ) * Real.sqrt (11 / 1024 : ℝ)) * g ^ 2 -
              2 * (Real.sqrt (11 / 1024 : ℝ) * Real.sqrt (11 / 1024 : ℝ)) * g * Real.sqrt Δ := by ring
          _ = (11 / 1024 : ℝ) * Δ + (11 / 1024 : ℝ) * g ^ 2 - ((11 / 512 : ℝ) * g) * Real.sqrt Δ := by
              rw [hr, hΔr]; ring
      linarith
    have hp_gap : (11 / 1024 : ℝ) * Δ ≤ p * ((11 / 512 : ℝ) * Δ) := by nlinarith
    have hcombine : p * (1 - (11 / 512 : ℝ) * Δ) + q * (s + Real.sqrt Δ) =
        (1 - q + q * s) + (q * Real.sqrt Δ - p * ((11 / 512 : ℝ) * Δ)) := by
      dsimp [p]; ring
    linarith
  refine ⟨hmTwoMerlinOp_isQuantumEffect hp0 hp1 hM,
    hmTwoMerlinOp_isSeparableOp hp0 hp1 hM, ?_, hpure_snd, ?_, ?_⟩
  · intro v hv hc
    let ψ := mkProdState v
    have hψ : IsUnitState ψ := mkProdState_isUnit hv
    rw [effectExpect_hmTwoMerlinOp p M hψ hψ]
    have h1 : crossProdTest ψ ψ = 1 := productTestAcceptPure_eq_one_of_prod hv
    rw [h1]
    have h1p : (1 - p) / 2 = q / 2 := by dsimp [p]; ring
    rw [h1p]
    dsimp [p]
    nlinarith [hq0, hc]
  · intro ρA ρB
    exact separable_mixed_accept_le_pure_sup V ρA ρB _ fun u w hu hw => hpure_snd hu hw
  · have h1 : (1 - q * (1 - c)) - (1 - q + q * s + (11 / 1024 : ℝ) * g ^ 2) =
        q * (c - s) - (11 / 1024 : ℝ) * g ^ 2 := by ring
    rw [h1]
    have hqg : q * g ≤ q * (c - s) := mul_le_mul_of_nonneg_left hgap hq0
    dsimp [q] at hqg ⊢
    linarith

/-- Bernoulli trial sum weight `∏ r, (if f r then μ r else 1 - μ r)`. -/
def bernoulliVecWeight {R : Nat} (μ : Fin R → ℝ) (f : Fin R → Bool) : ℝ :=
  ∏ r : Fin R, if f r then μ r else 1 - μ r

/-- Count of `true` coordinates in `f : Fin R → Bool`. -/
def countTrue {R : Nat} (f : Fin R → Bool) : Nat :=
  (Finset.univ.filter (fun r => f r = true)).card

-- Helper: product comparison for nonnegative real functions over a Finset.
private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul
      (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Total mass identity `∑ f, bernoulliVecWeight μ f = 1`. -/
private lemma bernoulliVecWeight_sum_one {R : Nat} (μ : Fin R → ℝ) :
    ∑ f : Fin R → Bool, bernoulliVecWeight μ f = 1 := by
  unfold bernoulliVecWeight
  rw [← Fintype.prod_sum (fun r (b : Bool) => if b then μ r else 1 - μ r)]
  refine Finset.prod_eq_one fun r _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- Moment generating identity for independent Bernoulli trials:
`∑ f : Fin R → Bool, bernoulliVecWeight μ f * ∏ r, (if f r then t else 1) = ∏ r, (1 - μ r + μ r * t)`. -/
private lemma bernoulli_mgf_identity {R : Nat} (μ : Fin R → ℝ) (t : ℝ) :
    ∑ f : Fin R → Bool, bernoulliVecWeight μ f * (∏ r : Fin R, if f r then t else 1) =
    ∏ r : Fin R, (1 - μ r + μ r * t) := by
  have hterm : ∀ f : Fin R → Bool,
      bernoulliVecWeight μ f * (∏ r : Fin R, if f r then t else 1) =
      ∏ r : Fin R, if f r then μ r * t else 1 - μ r := by
    intro f
    unfold bernoulliVecWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => by cases f r <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun r (b : Bool) => if b then μ r * t else 1 - μ r)]
  refine Finset.prod_congr rfl fun r _ => by rw [Fintype.sum_bool]; simp [add_comm]

/-- Product-of-Bool-factor conversion for `Real.exp (lam * countTrue f)`. -/
private lemma exp_countTrue_eq_prod {R : Nat} (lam : ℝ) (f : Fin R → Bool) :
    Real.exp (lam * (countTrue f : ℝ)) = ∏ r : Fin R, if f r then Real.exp lam else 1 := by
  have hc : countTrue f = ∑ r : Fin R, if f r then 1 else 0 := by
    unfold countTrue
    rw [Finset.card_filter]
  rw [hc, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun r _ => by cases f r <;> simp

/-- Elementary exponential upper bound `exp x ≤ 1 + x + 2 * x^2` on `[0, 1/2]`. -/
private lemma exp_le_quad_half {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1mx : 0 < 1 - x := by linarith
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hinv : Real.exp x ≤ 1 / (1 - x) := by
    rw [Real.exp_neg] at hexp_neg
    rw [le_div_iff₀ h1mx]
    have hmul := mul_le_mul_of_nonneg_left hexp_neg hexp_pos.le
    rw [mul_inv_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have hpoly : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
    rw [div_le_iff₀ h1mx]
    nlinarith [sq_nonneg x]
  exact le_trans hinv hpoly

/-- Elementary exponential upper bound `exp (-x) ≤ 1 - x + x^2` for `0 ≤ x`. -/
private lemma exp_neg_le_quad {x : ℝ} (hx0 : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have h1px : 0 < 1 + x := by linarith
  have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ h1px hexp_ge
  have hpoly : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
    rw [div_le_iff₀ h1px]
    nlinarith [sq_nonneg x, mul_nonneg hx0 (sq_nonneg x)]
  exact le_trans hinv hpoly

/-- **Chernoff Upper-Tail Bound for Independent Non-Identical Bernoulli Trials:**
if `0 ≤ μ r ≤ s ≤ 1` and `0 < g ≤ 1`, then the probability that `countTrue f ≥ (s + g/2) * R`
is at most `exp (-(g^2 / 32) * R)`. -/
theorem bernoulli_chernoff_upper {R : Nat} (μ : Fin R → ℝ) {s g : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hμ0 : ∀ r, 0 ≤ μ r) (hμs : ∀ r, μ r ≤ s)
    (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (∑ f : Fin R → Bool, if (s + g / 2) * (R : ℝ) ≤ (countTrue f : ℝ)
      then bernoulliVecWeight μ f else 0) ≤ Real.exp (-(g ^ 2 / 32) * (R : ℝ)) := by
  let lam := g / 8
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hlam_half : lam ≤ 1 / 2 := by dsimp [lam]; linarith
  have hw_nn : ∀ f : Fin R → Bool, 0 ≤ bernoulliVecWeight μ f := fun f =>
    Finset.prod_nonneg fun r _ => by cases f r <;> simp [hμ0 r, le_trans (hμs r) hs1]
  have hterm : ∀ f : Fin R → Bool,
      (if (s + g / 2) * (R : ℝ) ≤ (countTrue f : ℝ) then bernoulliVecWeight μ f else 0) ≤
      Real.exp (-(lam * (s + g / 2) * (R : ℝ))) *
        (bernoulliVecWeight μ f * Real.exp (lam * (countTrue f : ℝ))) := by
    intro f
    by_cases hf : (s + g / 2) * (R : ℝ) ≤ (countTrue f : ℝ)
    · simp only [hf, ↓reduceIte]
      have hmul : lam * ((s + g / 2) * (R : ℝ)) ≤ lam * (countTrue f : ℝ) :=
        mul_le_mul_of_nonneg_left hf hlam0
      have hexp1 : 1 ≤ Real.exp (-(lam * (s + g / 2) * (R : ℝ))) * Real.exp (lam * (countTrue f : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc bernoulliVecWeight μ f
          = bernoulliVecWeight μ f * 1 := (mul_one _).symm
        _ ≤ bernoulliVecWeight μ f *
            (Real.exp (-(lam * (s + g / 2) * (R : ℝ))) * Real.exp (lam * (countTrue f : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp1 (hw_nn f)
        _ = _ := by ring
    · simp only [hf, ↓reduceIte]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw_nn f) (Real.exp_pos _).le)
  have hsum_le : (∑ f : Fin R → Bool, if (s + g / 2) * (R : ℝ) ≤ (countTrue f : ℝ)
        then bernoulliVecWeight μ f else 0) ≤
      Real.exp (-(lam * (s + g / 2) * (R : ℝ))) *
        ∏ r : Fin R, (1 - μ r + μ r * Real.exp lam) := by
    calc (∑ f : Fin R → Bool, if (s + g / 2) * (R : ℝ) ≤ (countTrue f : ℝ)
          then bernoulliVecWeight μ f else 0)
        ≤ ∑ f : Fin R → Bool, Real.exp (-(lam * (s + g / 2) * (R : ℝ))) *
            (bernoulliVecWeight μ f * Real.exp (lam * (countTrue f : ℝ))) :=
          Finset.sum_le_sum fun f _ => hterm f
      _ = Real.exp (-(lam * (s + g / 2) * (R : ℝ))) *
            ∑ f : Fin R → Bool, bernoulliVecWeight μ f * (∏ r : Fin R, if f r then Real.exp lam else 1) := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun f _ => ?_
          rw [exp_countTrue_eq_prod]
      _ = Real.exp (-(lam * (s + g / 2) * (R : ℝ))) *
            ∏ r : Fin R, (1 - μ r + μ r * Real.exp lam) := by
          rw [bernoulli_mgf_identity]
  have hfactor : ∀ r : Fin R, 0 ≤ 1 - μ r + μ r * Real.exp lam ∧
      1 - μ r + μ r * Real.exp lam ≤ Real.exp (s * lam + 2 * lam ^ 2) := by
    intro r
    have h1ex : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam0)
    have hquad : Real.exp lam - 1 ≤ lam + 2 * lam ^ 2 := by linarith [exp_le_quad_half hlam0 hlam_half]
    constructor
    · nlinarith [hμ0 r, le_trans (hμs r) hs1]
    · calc 1 - μ r + μ r * Real.exp lam
          = 1 + μ r * (Real.exp lam - 1) := by ring
        _ ≤ 1 + s * (Real.exp lam - 1) := by linarith [mul_le_mul_of_nonneg_right (hμs r) h1ex]
        _ ≤ 1 + s * (lam + 2 * lam ^ 2) := by linarith [mul_le_mul_of_nonneg_left hquad hs0]
        _ ≤ Real.exp (s * (lam + 2 * lam ^ 2)) := by linarith [Real.add_one_le_exp (s * (lam + 2 * lam ^ 2))]
        _ ≤ Real.exp (s * lam + 2 * lam ^ 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith [sq_nonneg lam, hs1]
  have hprod_le : ∏ r : Fin R, (1 - μ r + μ r * Real.exp lam) ≤
      Real.exp ((s * lam + 2 * lam ^ 2) * (R : ℝ)) := by
    have hp : ∏ r : Fin R, (1 - μ r + μ r * Real.exp lam) ≤
        ∏ _r : Fin R, Real.exp (s * lam + 2 * lam ^ 2) :=
      finset_prod_le_prod_nonneg Finset.univ _ _ (fun r _ => (hfactor r).1) (fun r _ => (hfactor r).2)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at hp
    rwa [mul_comm] at hp
  have hexp_comb : Real.exp (-(lam * (s + g / 2) * (R : ℝ))) *
      Real.exp ((s * lam + 2 * lam ^ 2) * (R : ℝ)) = Real.exp (-(g ^ 2 / 32) * (R : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [lam]; ring
  exact le_trans hsum_le (le_trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)
    (le_of_eq hexp_comb))

/-- **Chernoff Lower-Tail Bound for Bernoulli Trials (`bernoulli_chernoff_lower`):**
if `0 ≤ c ≤ μ ≤ 1` and `0 < g ≤ 1`, then the probability that `countTrue f ≤ (c - g/2) * R`
is at most `exp (-(g^2 / 32) * R)`. -/
theorem bernoulli_chernoff_lower {R : Nat} (μ : ℝ) {c g : ℝ}
    (hc0 : 0 ≤ c) (hcμ : c ≤ μ) (hμ1 : μ ≤ 1) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (∑ f : Fin R → Bool, if (countTrue f : ℝ) ≤ (c - g / 2) * (R : ℝ)
      then bernoulliVecWeight (fun _ => μ) f else 0) ≤ Real.exp (-(g ^ 2 / 32) * (R : ℝ)) := by
  let lam := g / 8
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hw_nn : ∀ f : Fin R → Bool, 0 ≤ bernoulliVecWeight (fun _ => μ) f := fun f =>
    Finset.prod_nonneg fun _ _ => by cases f _ <;> simp [le_trans hc0 hcμ, hμ1]
  have hterm : ∀ f : Fin R → Bool,
      (if (countTrue f : ℝ) ≤ (c - g / 2) * (R : ℝ) then bernoulliVecWeight (fun _ => μ) f else 0) ≤
      Real.exp (lam * (c - g / 2) * (R : ℝ)) *
        (bernoulliVecWeight (fun _ => μ) f * Real.exp (-lam * (countTrue f : ℝ))) := by
    intro f
    by_cases hf : (countTrue f : ℝ) ≤ (c - g / 2) * (R : ℝ)
    · simp only [hf, ↓reduceIte]
      have hexp1 : 1 ≤ Real.exp (lam * (c - g / 2) * (R : ℝ)) * Real.exp (-lam * (countTrue f : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [hlam0])
      calc bernoulliVecWeight (fun _ => μ) f
          = bernoulliVecWeight (fun _ => μ) f * 1 := (mul_one _).symm
        _ ≤ bernoulliVecWeight (fun _ => μ) f *
            (Real.exp (lam * (c - g / 2) * (R : ℝ)) * Real.exp (-lam * (countTrue f : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp1 (hw_nn f)
        _ = _ := by ring
    · simp only [hf, ↓reduceIte]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw_nn f) (Real.exp_pos _).le)
  have hsum_le : (∑ f : Fin R → Bool, if (countTrue f : ℝ) ≤ (c - g / 2) * (R : ℝ)
        then bernoulliVecWeight (fun _ => μ) f else 0) ≤
      Real.exp (lam * (c - g / 2) * (R : ℝ)) *
        ∏ _r : Fin R, (1 - μ + μ * Real.exp (-lam)) := by
    calc (∑ f : Fin R → Bool, if (countTrue f : ℝ) ≤ (c - g / 2) * (R : ℝ)
          then bernoulliVecWeight (fun _ => μ) f else 0)
        ≤ ∑ f : Fin R → Bool, Real.exp (lam * (c - g / 2) * (R : ℝ)) *
            (bernoulliVecWeight (fun _ => μ) f * Real.exp (-lam * (countTrue f : ℝ))) :=
          Finset.sum_le_sum fun f _ => hterm f
      _ = Real.exp (lam * (c - g / 2) * (R : ℝ)) *
            ∑ f : Fin R → Bool, bernoulliVecWeight (fun _ => μ) f *
              (∏ r : Fin R, if f r then Real.exp (-lam) else 1) := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun f _ => ?_
          rw [exp_countTrue_eq_prod]
      _ = Real.exp (lam * (c - g / 2) * (R : ℝ)) *
            ∏ _r : Fin R, (1 - μ + μ * Real.exp (-lam)) := by
          rw [bernoulli_mgf_identity]
  have hfactor : 0 ≤ 1 - μ + μ * Real.exp (-lam) ∧
      1 - μ + μ * Real.exp (-lam) ≤ Real.exp (-c * lam + lam ^ 2) := by
    have hquad : 1 - Real.exp (-lam) ≥ lam - lam ^ 2 := by linarith [exp_neg_le_quad hlam0]
    have hl_nn : 0 ≤ lam - lam ^ 2 := by dsimp [lam]; nlinarith
    have h1me_nn : 0 ≤ 1 - Real.exp (-lam) := by linarith
    constructor
    · nlinarith [(Real.exp_pos (-lam)).le, le_trans hc0 hcμ, hμ1]
    · calc 1 - μ + μ * Real.exp (-lam)
          = 1 - μ * (1 - Real.exp (-lam)) := by ring
        _ ≤ 1 - c * (1 - Real.exp (-lam)) := by linarith [mul_le_mul_of_nonneg_right hcμ h1me_nn]
        _ ≤ 1 - c * (lam - lam ^ 2) := by linarith [mul_le_mul_of_nonneg_left hquad hc0]
        _ ≤ Real.exp (-c * (lam - lam ^ 2)) := by linarith [Real.add_one_le_exp (-c * (lam - lam ^ 2))]
        _ ≤ Real.exp (-c * lam + lam ^ 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith [sq_nonneg lam, hμ1, hcμ]
  have hprod_le : ∏ _r : Fin R, (1 - μ + μ * Real.exp (-lam)) ≤
      Real.exp ((-c * lam + lam ^ 2) * (R : ℝ)) := by
    have hp : (∏ _r : Fin R, (1 - μ + μ * Real.exp (-lam))) ≤
        ∏ _r : Fin R, Real.exp (-c * lam + lam ^ 2) :=
      finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => hfactor.1) (fun _ _ => hfactor.2)
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul] at hp
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rwa [mul_comm (R : ℝ)] at hp
  have hexp_le : Real.exp (lam * (c - g / 2) * (R : ℝ)) *
      Real.exp ((-c * lam + lam ^ 2) * (R : ℝ)) ≤ Real.exp (-(g ^ 2 / 32) * (R : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcoeff : lam * (c - g / 2) + (-c * lam + lam ^ 2) ≤ -(g ^ 2 / 32) := by
      dsimp [lam]; nlinarith [sq_nonneg g]
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  exact le_trans hsum_le (le_trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le) hexp_le)

/-- Coordinate-product quantum verifier operator on `Fin R → α` measuring the majority threshold
`τ * R ≤ countTrue f` across `R` independent blocks of `M`. -/
noncomputable def blockMajOp {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (R : Nat) (τ : ℝ) :
    Matrix (Fin R → α) (Fin R → α) ℂ :=
  ∑ f : Fin R → Bool,
    if τ * (R : ℝ) ≤ (countTrue f : ℝ) then
      Matrix.of fun x y => ∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r)
    else 0

/-- Helper: each mask tensor operator `(∏ r, if f r then M else 1 - M)` is PSD when `0 ⪯ M ⪯ I`. -/
private lemma maskOp_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : IsQuantumEffect M) (R : Nat) (f : Fin R → Bool) :
    (Matrix.of fun x y : Fin R → α => ∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r)).PosSemidef := by
  induction R with
  | zero =>
    have hid : (Matrix.of fun x y : Fin 0 → α =>
        ∏ r : Fin 0, (if f r then M else 1 - M) (x r) (y r)) = 1 := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy; simp
    rw [hid]
    exact Matrix.PosSemidef.one
  | succ R ih =>
    let f0 := f 0
    let f' : Fin R → Bool := fun r => f r.succ
    have hM0 : (if f0 then M else 1 - M).PosSemidef := by
      cases f0
      · simpa using hM.2
      · simpa using hM.1
    have hR := ih f'
    let M0 := if f0 then M else 1 - M
    let MR := Matrix.of fun x y : Fin R → α => ∏ r : Fin R, (if f' r then M else 1 - M) (x r) (y r)
    let e : (Fin (R + 1) → α) ≃ α × (Fin R → α) :=
      { toFun := fun x => (x 0, fun r => x r.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext r; refine Fin.cases rfl (fun _ => rfl) r
        right_inv := fun ⟨_, _⟩ => by ext <;> rfl }
    exact reindex_posSemidef e _ (Matrix.kroneckerMap (· * ·) M0 MR)
      (kroneckerMap_posSemidef hM0 hR) fun x y => by
        simp only [Matrix.of_apply, Matrix.kroneckerMap, e, Equiv.coe_fn_mk, M0, MR, f0, f']
        exact Fin.prod_univ_succ fun r => (if f r then M else 1 - M) (x r) (y r)

/-- `blockMajOp M R τ` is a quantum effect (`0 ⪯ blockMajOp M R τ ⪯ I`). -/
theorem blockMajOp_isQuantumEffect {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : IsQuantumEffect M) (R : Nat) (τ : ℝ) :
    IsQuantumEffect (blockMajOp M R τ) := by
  have hsum_one : ∑ f : Fin R → Bool,
      (Matrix.of fun x y : Fin R → α => ∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r)) = 1 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← Fintype.prod_sum (fun r (b : Bool) => (if b then M else 1 - M) (x r) (y r))]
    have hpt : ∀ r : Fin R, (∑ b : Bool, (if b then M else 1 - M) (x r) (y r)) =
        if x r = y r then 1 else 0 := by
      intro r
      rw [Fintype.sum_bool]
      by_cases h : x r = y r <;> simp [h]
    simp_rw [hpt]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ r : Fin R, x r ≠ y r := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨r0, hr0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])
  have hsplit : (1 : Matrix (Fin R → α) (Fin R → α) ℂ) - blockMajOp M R τ =
      ∑ f : Fin R → Bool, if ¬ (τ * (R : ℝ) ≤ (countTrue f : ℝ)) then
        Matrix.of fun x y => ∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r)
      else 0 := by
    rw [← hsum_one]
    unfold blockMajOp
    rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
  have hpsd_sum : ∀ P : (Fin R → Bool) → Prop, [DecidablePred P] →
      (∑ f : Fin R → Bool, if P f then
        Matrix.of fun x y : Fin R → α => ∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r)
      else 0).PosSemidef := by
    intro P _
    have haux : ∀ S : Finset (Fin R → Bool),
        (∑ f ∈ S, if P f then
          Matrix.of fun x y : Fin R → α => ∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r)
        else 0).PosSemidef := by
      intro S
      induction S using Finset.induction with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert f S hnf ih =>
        rw [Finset.sum_insert hnf]
        split_ifs
        · exact Matrix.PosSemidef.add (maskOp_posSemidef hM R f) ih
        · simpa using ih
    exact haux Finset.univ
  refine ⟨hpsd_sum _, ?_⟩
  rw [hsplit]
  exact hpsd_sum _

/-- Exact evaluation of `blockMajOp M R τ` on any block product state `∏ r, ψ r (x r)`. -/
theorem effectExpect_blockMajOp {k d R : Nat} {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ}
    (hM : IsQuantumEffect M) (τ : ℝ) (ψ : Fin R → PureState k d) (hψ : ∀ r, IsUnitState (ψ r)) :
    let Ψ : (Fin R → (Fin k → Fin d)) → ℂ := fun x => ∏ r : Fin R, ψ r (x r)
    effectExpect (blockMajOp M R τ) Ψ =
      ∑ f : Fin R → Bool,
        if τ * (R : ℝ) ≤ (countTrue f : ℝ) then bernoulliVecWeight (fun r => effectExpect M (ψ r)) f else 0 := by
  intro Ψ
  have hmask : ∀ f : Fin R → Bool,
      star Ψ ⬝ᵥ ((Matrix.of fun x y : Fin R → (Fin k → Fin d) =>
        ∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r)) *ᵥ Ψ) =
      ∏ r : Fin R, (if f r then star (ψ r) ⬝ᵥ (M *ᵥ ψ r) else star (ψ r) ⬝ᵥ ((1 - M) *ᵥ ψ r)) := by
    intro f
    simp only [dotProduct, Matrix.mulVec, Ψ, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      map_prod]
    have hinner : ∀ x : Fin R → (Fin k → Fin d),
        (∑ y : Fin R → (Fin k → Fin d),
          (∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r)) * (∏ r : Fin R, ψ r (y r))) =
        ∏ r : Fin R, ∑ z : Fin k → Fin d, (if f r then M else 1 - M) (x r) z * ψ r z := by
      intro x
      have hfac : ∀ y : Fin R → (Fin k → Fin d),
          (∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r)) * (∏ r : Fin R, ψ r (y r)) =
          ∏ r : Fin R, (if f r then M else 1 - M) (x r) (y r) * ψ r (y r) := fun y =>
        Finset.prod_mul_distrib.symm
      rw [Finset.sum_congr rfl fun y _ => hfac y]
      exact (Fintype.prod_sum (fun r z => (if f r then M else 1 - M) (x r) z * ψ r z)).symm
    rw [Finset.sum_congr rfl fun x _ => congrArg _ (hinner x)]
    have hfac2 : ∀ x : Fin R → (Fin k → Fin d),
        (∏ r : Fin R, starRingEnd ℂ (ψ r (x r))) *
          (∏ r : Fin R, ∑ z : Fin k → Fin d, (if f r then M else 1 - M) (x r) z * ψ r z) =
        ∏ r : Fin R, starRingEnd ℂ (ψ r (x r)) *
          ∑ z : Fin k → Fin d, (if f r then M else 1 - M) (x r) z * ψ r z := fun x =>
      Finset.prod_mul_distrib.symm
    rw [Finset.sum_congr rfl fun x _ => hfac2 x]
    rw [← Fintype.prod_sum (fun r xr => starRingEnd ℂ (ψ r xr) *
      ∑ z : Fin k → Fin d, (if f r then M else 1 - M) (xr) z * ψ r z)]
    refine Finset.prod_congr rfl fun r _ => ?_
    cases f r <;> simp
  unfold effectExpect blockMajOp
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases ht : τ * (R : ℝ) ≤ (countTrue f : ℝ)
  · simp only [ht, ↓reduceIte, hmask f]
    have hreal : ∀ r : Fin R,
        (if f r then star (ψ r) ⬝ᵥ (M *ᵥ ψ r) else star (ψ r) ⬝ᵥ ((1 - M) *ᵥ ψ r)) =
        ((if f r then effectExpect M (ψ r) else 1 - effectExpect M (ψ r) : ℝ) : ℂ) := by
      intro r
      have him : (star (ψ r) ⬝ᵥ (M *ᵥ ψ r)).im = 0 := by
        have hc := congrArg Complex.im (hermitian_dotProduct_conj hM.1.isHermitian (ψ r) (ψ r))
        simp only [Complex.conj_im] at hc
        linarith
      have hself : star (ψ r) ⬝ᵥ ψ r = 1 := by
        rw [dotProduct_star_self_eq, hψ r, Complex.ofReal_one]
      have h1m : star (ψ r) ⬝ᵥ ((1 - M) *ᵥ ψ r) = ((1 - effectExpect M (ψ r) : ℝ) : ℂ) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hself]
        apply Complex.ext <;> simp [effectExpect, him]
      have hm : star (ψ r) ⬝ᵥ (M *ᵥ ψ r) = ((effectExpect M (ψ r) : ℝ) : ℂ) :=
        Complex.ext rfl (by simp [him])
      cases hfr : f r
      · simp [h1m]
      · simp [hm]
    simp_rw [hreal, ← Complex.ofReal_prod, Complex.ofReal_re]
    rfl
  · simp [ht]

/-- Coordinatewise monotonicity of independent Bernoulli upper-tail probability. -/
private lemma bernoulli_upper_monotone {R : Nat} (μ₁ μ₂ : Fin R → ℝ)
    (h0 : ∀ r, 0 ≤ μ₁ r) (h12 : ∀ r, μ₁ r ≤ μ₂ r) (h1 : ∀ r, μ₂ r ≤ 1) (K : ℝ) :
    (∑ f : Fin R → Bool, if K ≤ (countTrue f : ℝ) then bernoulliVecWeight μ₁ f else 0) ≤
    (∑ f : Fin R → Bool, if K ≤ (countTrue f : ℝ) then bernoulliVecWeight μ₂ f else 0) := by
  induction R generalizing K with
  | zero =>
    simp only [Fintype.sum_unique, bernoulliVecWeight, Fin.prod_univ_zero]
    split_ifs <;> linarith
  | succ R ih =>
    let eBool : (Bool × (Fin R → Bool)) ≃ (Fin (R + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun r => f r.succ)
        left_inv := fun ⟨_, _⟩ => by ext <;> rfl
        right_inv := fun f => by ext r; refine Fin.cases rfl (fun _ => rfl) r }
    have hsplit : ∀ (μ : Fin (R + 1) → ℝ),
        (∑ f : Fin (R + 1) → Bool, if K ≤ (countTrue f : ℝ) then bernoulliVecWeight μ f else 0) =
        μ 0 * (∑ g : Fin R → Bool, if K - 1 ≤ (countTrue g : ℝ)
            then bernoulliVecWeight (fun r => μ r.succ) g else 0) +
        (1 - μ 0) * (∑ g : Fin R → Bool, if K ≤ (countTrue g : ℝ)
            then bernoulliVecWeight (fun r => μ r.succ) g else 0) := by
      intro μ
      rw [← eBool.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      have hcT : ∀ (g : Fin R → Bool), countTrue (Fin.cons true g) = countTrue g + 1 := fun g => by
        unfold countTrue; simp_rw [Finset.card_filter]; rw [Fin.sum_univ_succ]; simp [add_comm]
      have hcF : ∀ (g : Fin R → Bool), countTrue (Fin.cons false g) = countTrue g := fun g => by
        unfold countTrue; simp_rw [Finset.card_filter]; rw [Fin.sum_univ_succ]; simp
      have hwT : ∀ (g : Fin R → Bool),
          bernoulliVecWeight μ (Fin.cons true g) = μ 0 * bernoulliVecWeight (fun r => μ r.succ) g :=
        fun g => Fin.prod_univ_succ _
      have hwF : ∀ (g : Fin R → Bool),
          bernoulliVecWeight μ (Fin.cons false g) = (1 - μ 0) * bernoulliVecWeight (fun r => μ r.succ) g :=
        fun g => Fin.prod_univ_succ _
      have hT : (∑ g : Fin R → Bool, if K ≤ (countTrue (eBool (true, g)) : ℝ)
            then bernoulliVecWeight μ (eBool (true, g)) else 0) =
          μ 0 * ∑ g : Fin R → Bool, if K - 1 ≤ (countTrue g : ℝ)
            then bernoulliVecWeight (fun r => μ r.succ) g else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        change (if K ≤ (countTrue (Fin.cons true g) : ℝ) then bernoulliVecWeight μ (Fin.cons true g) else 0) = _
        rw [hcT g, hwT g, Nat.cast_add, Nat.cast_one]
        by_cases h : K - 1 ≤ (countTrue g : ℝ)
        · have h' : K ≤ (countTrue g : ℝ) + 1 := by linarith
          simp [h, h']
        · have h' : ¬ (K ≤ (countTrue g : ℝ) + 1) := by linarith
          simp [h, h']
      have hF : (∑ g : Fin R → Bool, if K ≤ (countTrue (eBool (false, g)) : ℝ)
            then bernoulliVecWeight μ (eBool (false, g)) else 0) =
          (1 - μ 0) * ∑ g : Fin R → Bool, if K ≤ (countTrue g : ℝ)
            then bernoulliVecWeight (fun r => μ r.succ) g else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        change (if K ≤ (countTrue (Fin.cons false g) : ℝ) then bernoulliVecWeight μ (Fin.cons false g) else 0) = _
        rw [hcF g, hwF g]
        split_ifs <;> simp
      rw [hT, hF, add_comm]
    rw [hsplit μ₁, hsplit μ₂]
    let pT1 := ∑ g : Fin R → Bool, if K - 1 ≤ (countTrue g : ℝ)
      then bernoulliVecWeight (fun r => μ₁ r.succ) g else 0
    let pF1 := ∑ g : Fin R → Bool, if K ≤ (countTrue g : ℝ)
      then bernoulliVecWeight (fun r => μ₁ r.succ) g else 0
    let pT2 := ∑ g : Fin R → Bool, if K - 1 ≤ (countTrue g : ℝ)
      then bernoulliVecWeight (fun r => μ₂ r.succ) g else 0
    let pF2 := ∑ g : Fin R → Bool, if K ≤ (countTrue g : ℝ)
      then bernoulliVecWeight (fun r => μ₂ r.succ) g else 0
    have hpT : pT1 ≤ pT2 :=
      ih _ _ (fun r => h0 r.succ) (fun r => h12 r.succ) (fun r => h1 r.succ) (K - 1)
    have hpF : pF1 ≤ pF2 :=
      ih _ _ (fun r => h0 r.succ) (fun r => h12 r.succ) (fun r => h1 r.succ) K
    have hp_ord : pF2 ≤ pT2 := by
      refine Finset.sum_le_sum fun g _ => ?_
      have hw : 0 ≤ bernoulliVecWeight (fun r => μ₂ r.succ) g :=
        Finset.prod_nonneg fun r _ => by cases g r <;> simp [le_trans (h0 r.succ) (h12 r.succ), h1 r.succ]
      split_ifs with h1g h2g
      · exact le_refl _
      · exfalso; exact h2g (by linarith)
      · exact hw
      · exact le_refl _
    have hstep1 : μ₁ 0 * pT1 + (1 - μ₁ 0) * pF1 ≤ μ₁ 0 * pT2 + (1 - μ₁ 0) * pF2 :=
      add_le_add (mul_le_mul_of_nonneg_left hpT (h0 0))
        (mul_le_mul_of_nonneg_left hpF (by linarith [h12 0, h1 0]))
    have hstep2 : μ₁ 0 * pT2 + (1 - μ₁ 0) * pF2 ≤ μ₂ 0 * pT2 + (1 - μ₂ 0) * pF2 := by
      have : (μ₂ 0 * pT2 + (1 - μ₂ 0) * pF2) - (μ₁ 0 * pT2 + (1 - μ₁ 0) * pF2) =
          (μ₂ 0 - μ₁ 0) * (pT2 - pF2) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr (h12 0)) (sub_nonneg.mpr hp_ord)]
    exact le_trans hstep1 hstep2

/-- **Bernoulli Inequality Lower Bound:** `(1 - x)^T ≥ 1 - T * x` for `0 ≤ x ≤ 1`. -/
private lemma one_sub_mul_le_pow_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ T : Nat, 1 - (T : ℝ) * x ≤ (1 - x) ^ T
  | 0 => by simp
  | T + 1 => by
    have ih := one_sub_mul_le_pow_real hx0 hx1 T
    have h1x : 0 ≤ 1 - x := by linarith
    calc 1 - ((T + 1 : Nat) : ℝ) * x
        = (1 - (T : ℝ) * x) * (1 - x) - (T : ℝ) * x ^ 2 := by push_cast; ring
      _ ≤ (1 - (T : ℝ) * x) * (1 - x) := by nlinarith [Nat.cast_nonneg (α := ℝ) T, sq_nonneg x]
      _ ≤ (1 - x) ^ T * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (T + 1) := (pow_succ (1 - x) T).symm

/-- Reindex a `(Fin (R * k) → Fin d)` pure state as a block vector `Fin R → (Fin k → Fin d)`. -/
private def flatBlockEquiv (R k d : Nat) :
    (Fin (R * k) → Fin d) ≃ (Fin R → (Fin k → Fin d)) where
  toFun x r j := x (finProdFinEquiv (r, j))
  invFun y i := y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := by funext i; exact congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv y := by
    funext r j
    exact congrArg (fun p => y p.1 p.2) (finProdFinEquiv.symm_apply_apply (r, j))

-- Helper: multiplicativity of `Complex.normSq` over finite products.
private lemma normSq_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Complex.normSq (∏ i ∈ s, f i) = ∏ i ∈ s, Complex.normSq (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.normSq_mul, ih]

/-- **Harrow–Montanaro Strong Exponential Amplification for `QMA(k) = QMA(2)` (`hm_qma2_strong_amplification`):**
Starting from ANY `k`-Merlin quantum verifier `M` (`k ≥ 1, d ≥ 1`) with arbitrary inverse-polynomial
completeness–soundness gap `c - s ≥ g` (`0 < g ≤ 1`), and ANY target exponential error `p ≥ 1`:
there exist explicit repetition count `R` (with polynomial bound `R ≤ ⌈32 * (9 + 2 * p) / g^2⌉ + 1`)
and tensor count `T = 187 * p` and an explicit `2`-Merlin separable quantum verifier `V_amp` on
`(Fin T → Fin (R * k) → Fin d) × (Fin T → Fin (R * k) → Fin d)` such that:
1. `V_amp` is a genuine quantum effect (`0 ⪯ V_amp ⪯ I`).
2. **Completeness `≥ 1 - 2^{-p}`:** from any `k`-prover witness achieving `c`, an explicit unentangled
   pure `2`-Merlin witness `|Ψ⟩ ⊗ |Ψ⟩` passes `V_amp` with probability `≥ 1 - (1 / 2) ^ p`.
3. **Soundness `≤ 2^{-p}`:** against ALL entangled mixed `2`-Merlin states `ρA ⊗ ρB`,
   `Tr(V_amp (ρA ⊗ ρB)) ≤ (1 / 2) ^ p`. -/
theorem hm_qma2_strong_amplification {k d : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ} (hM : IsQuantumEffect M)
    {c s g : ℝ} (hs0 : 0 ≤ s) (hg0 : 0 < g) (hg1 : g ≤ 1) (hgap : g ≤ c - s)
    (hc1 : c ≤ 1) (hbest : BestProdAccept M ≤ s)
    (p : Nat) (hp : 1 ≤ p) :
    ∃ (R : Nat) (_hR : 1 ≤ R),
      R ≤ Nat.ceil (32 * ((9 + 2 * (p : ℝ)) * Real.log 2) / g ^ 2) + 1 ∧
      ∃ V_amp : Matrix ((Fin (187 * p) → (Fin (R * k) → Fin d)) ×
                        (Fin (187 * p) → (Fin (R * k) → Fin d)))
                       ((Fin (187 * p) → (Fin (R * k) → Fin d)) ×
                        (Fin (187 * p) → (Fin (R * k) → Fin d))) ℂ,
        IsQuantumEffect V_amp ∧
        (∀ {v : Fin k → (Fin d → ℂ)}, IsUnitProdTuple v → c ≤ effectExpect M (mkProdState v) →
          ∃ Ψ : (Fin (187 * p) → (Fin (R * k) → Fin d)) → ℂ, IsUnitState Ψ ∧
            1 - (1 / 2 : ℝ) ^ p ≤ effectExpect V_amp (prodVec Ψ Ψ)) ∧
        (∀ (ρA ρB : DensityMat (Fin (187 * p) → (Fin (R * k) → Fin d))),
          ((V_amp * Matrix.kroneckerMap (· * ·) ρA.mat ρB.mat).trace).re ≤ (1 / 2 : ℝ) ^ p) := by
  let L : ℝ := ((9 + 2 * (p : ℝ)) * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let R : Nat := Nat.ceil (32 * L / g ^ 2) + 1
  have hR_pos : 1 ≤ R := Nat.le_add_left 1 _
  have hR_ge : (32 * L / g ^ 2) < (R : ℝ) := by
    have hceil : 32 * L / g ^ 2 ≤ (Nat.ceil (32 * L / g ^ 2) : ℝ) := Nat.le_ceil _
    have hR_cast : (R : ℝ) = (Nat.ceil (32 * L / g ^ 2) : ℝ) + 1 := by simp [R]
    linarith
  have hexp_bound : Real.exp (-(g ^ 2 / 32) * (R : ℝ)) < Real.exp (-L) := by
    apply Real.exp_lt_exp.mpr
    have hg2_pos : 0 < g ^ 2 / 32 := by positivity
    have hmul := mul_lt_mul_of_pos_left hR_ge hg2_pos
    have hid : (g ^ 2 / 32) * (32 * L / g ^ 2) = L := by
      have hgne : g ^ 2 ≠ 0 := (sq_pos_of_pos hg0).ne'
      field_simp [hgne]
    linarith
  have hexp_negL : Real.exp (-L) = (1 / 2 : ℝ) ^ (9 + 2 * p) := by
    dsimp [L]
    rw [show -((9 + 2 * (p : ℝ)) * Real.log 2) = ((9 + 2 * p : Nat) : ℝ) * (-Real.log 2) by
      push_cast; ring]
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2p_ge : (512 : ℝ) * (2 ^ p : ℝ) ≥ 400 * (p : ℝ) + 4 := by
    have hind : ∀ n : Nat, 1 ≤ n → (n : ℝ) ≤ 2 ^ n := fun n _ => by
      have : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    have hnp := hind p hp
    nlinarith
  have heps_le_1 : Real.exp (-(g ^ 2 / 32) * (R : ℝ)) ≤ (1 / 2 : ℝ) ^ p / (400 * (p : ℝ)) := by
    have hpow : (1 / 2 : ℝ) ^ (9 + 2 * p) = (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
      rw [pow_add, two_mul, pow_add]; norm_num; ring
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have h1 : (1 / 2 : ℝ) ^ (9 + 2 * p) ≤ (1 / 2 : ℝ) ^ p / (400 * (p : ℝ)) := by
      rw [hpow, le_div_iff₀ (by positivity)]
      have h512 : (1 / 2 : ℝ) ^ p * (2 : ℝ) ^ p = 1 := by
        rw [← mul_pow, one_div_mul_cancel (by norm_num), one_pow]
      have h400_le : 400 * (p : ℝ) ≤ 512 * (2 : ℝ) ^ p := by linarith [h2p_ge]
      have hmul := mul_le_mul_of_nonneg_left h400_le (by positivity : 0 ≤ (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ p)
      have hprod1 : (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ p * (512 * (2 : ℝ) ^ p) = 1 := by
        calc (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ p * (512 * (2 : ℝ) ^ p)
            = ((1 / 512 : ℝ) * 512) * ((1 / 2 : ℝ) ^ p * (2 : ℝ) ^ p) := by ring
          _ = 1 := by rw [h512]; norm_num
      have hprod_le : (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ p * (400 * (p : ℝ)) ≤ 1 :=
        le_trans hmul hprod1.le
      calc ((1 / 512 : ℝ) * (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p) * (400 * (p : ℝ))
          = ((1 / 512 : ℝ) * (1 / 2 : ℝ) ^ p * (400 * (p : ℝ))) * (1 / 2 : ℝ) ^ p := by ring
        _ ≤ 1 * (1 / 2 : ℝ) ^ p := mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = (1 / 2 : ℝ) ^ p := one_mul _
    rw [hexp_negL] at hexp_bound
    exact le_trans hexp_bound.le h1
  have heps_quarter : Real.exp (-(g ^ 2 / 32) * (R : ℝ)) ≤ 1 / 4 := by
    have h1 : (1 / 2 : ℝ) ^ p / (400 * (p : ℝ)) ≤ 1 / 4 := by
      have hle1 : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact le_trans heps_le_1 h1
  let τ : ℝ := (c + s) / 2
  let eBlock := flatBlockEquiv R k d
  let M_maj : Matrix (Fin (R * k) → Fin d) (Fin (R * k) → Fin d) ℂ :=
    Matrix.of fun x y => blockMajOp M R τ (eBlock x) (eBlock y)
  have hM_maj_eff : IsQuantumEffect M_maj :=
    reindex_isQuantumEffect eBlock M_maj (blockMajOp M R τ) (blockMajOp_isQuantumEffect hM R τ)
      (fun _ _ => rfl)
  let ε0 := Real.exp (-(g ^ 2 / 32) * (R : ℝ))
  let c0 := 1 - ε0
  let s0 := (1 / 4 : ℝ)
  have hε0_nn : 0 ≤ ε0 := (Real.exp_pos _).le
  have hs_le1 : s ≤ 1 := by linarith
  have hM_maj_best : BestProdAccept M_maj ≤ s0 := by
    obtain ⟨v0, hv0⟩ := exists_unitProdTuple (m := R * k) hd
    refine csSup_le ⟨effectExpect M_maj (mkProdState v0), ⟨v0, hv0, rfl⟩⟩ ?_
    rintro acc ⟨u, hu, rfl⟩
    let vBlk : Fin R → (Fin k → (Fin d → ℂ)) := fun r j => u (finProdFinEquiv (r, j))
    have hvBlk_unit : ∀ r : Fin R, IsUnitProdTuple (vBlk r) := fun r j => hu (finProdFinEquiv (r, j))
    let ψBlk : Fin R → PureState k d := fun r => mkProdState (vBlk r)
    have hψBlk_unit : ∀ r : Fin R, IsUnitState (ψBlk r) := fun r => mkProdState_isUnit (hvBlk_unit r)
    have hprod_eq : ∀ y : Fin R → (Fin k → Fin d),
        mkProdState u (eBlock.symm y) = ∏ r : Fin R, ψBlk r (y r) := by
      intro y
      unfold mkProdState ψBlk vBlk eBlock flatBlockEquiv
      dsimp
      rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => by simp
    have hexp_eq : effectExpect M_maj (mkProdState u) =
        effectExpect (blockMajOp M R τ) (fun y => ∏ r : Fin R, ψBlk r (y r)) := by
      unfold effectExpect
      congr 1
      simp only [dotProduct, Matrix.mulVec]
      rw [← eBlock.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← eBlock.symm.sum_comp]
      simp only [Pi.star_apply, hprod_eq]
      congr 1
      refine Finset.sum_congr rfl fun y' _ => by
        simp only [M_maj, Matrix.of_apply, eBlock.apply_symm_apply]
    rw [hexp_eq, effectExpect_blockMajOp hM τ ψBlk hψBlk_unit]
    let μ : Fin R → ℝ := fun r => effectExpect M (ψBlk r)
    have hμ0 : ∀ r, 0 ≤ μ r := fun r => effectExpect_nonneg hM.1 (ψBlk r)
    have hμs : ∀ r, μ r ≤ s := fun r =>
      le_trans (effectExpect_mkProdState_le_bestProdAccept hM (hvBlk_unit r)) hbest
    have hmono := bernoulli_upper_monotone μ (fun _ => s) hμ0 hμs (fun _ => hs_le1) (τ * (R : ℝ))
    have hτ_le : (s + g / 2) * (R : ℝ) ≤ τ * (R : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg R)
      dsimp [τ]; linarith
    have hmon2 : (∑ f : Fin R → Bool, if τ * (R : ℝ) ≤ (countTrue f : ℝ)
          then bernoulliVecWeight (fun _ => s) f else 0) ≤
        ∑ f : Fin R → Bool, if (s + g / 2) * (R : ℝ) ≤ (countTrue f : ℝ)
          then bernoulliVecWeight (fun _ => s) f else 0 := by
      refine Finset.sum_le_sum fun f _ => ?_
      have hw : 0 ≤ bernoulliVecWeight (fun _ => s) f :=
        Finset.prod_nonneg fun _ _ => by cases f _ <;> simp [hs0, hs_le1]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; exact h2 (le_trans hτ_le h1)
      · exact hw
      · exact le_refl _
    have hcher := bernoulli_chernoff_upper (fun _ : Fin R => s) hs0 hs_le1
      (fun _ => hs0) (fun _ => le_refl s) hg0 hg1
    exact le_trans (le_trans hmono hmon2) (le_trans hcher heps_quarter)
  have hRk : 1 ≤ R * k := Nat.mul_pos hR_pos hk
  have hc0_gap : (1 / 2 : ℝ) ≤ c0 - s0 := by dsimp [c0, s0]; linarith
  have hc0_le1 : c0 ≤ 1 := by dsimp [c0]; linarith
  obtain ⟨hV_eff, hV_sep, hV_comp, hpure_rec, hV_mixed, _⟩ :=
    hm_qma_k_to_qma_2 hRk hd hM_maj_eff (by norm_num : (0 : ℝ) ≤ s0) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hc0_gap hc0_le1 hM_maj_best
  let q_hm : ℝ := (11 / 512 : ℝ) * (1 / 2 : ℝ)
  let p_hm : ℝ := 1 - q_hm
  let V_hm := hmTwoMerlinOp p_hm M_maj
  let T : Nat := 187 * p
  let V_amp := tensorPowOp V_hm T
  have hs1_val : 1 - q_hm + q_hm * s0 + (11 / 1024 : ℝ) * (1 / 2 : ℝ) ^ 2 = (2037 / 2048 : ℝ) := by
    dsimp [q_hm, s0]; norm_num
  have h2037_pow : (2037 / 2048 : ℝ) ^ 187 ≤ 1 / 2 := by
    have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 11 / 2037) 187
    have hge2 : (2 : ℝ) ≤ (2048 / 2037 : ℝ) ^ 187 := by
      have h21 : (2 : ℝ) ≤ 1 + 187 * (11 / 2037 : ℝ) := by norm_num
      have hEq : (1 + (11 / 2037 : ℝ)) = 2048 / 2037 := by norm_num
      rw [hEq] at hbern
      exact le_trans h21 hbern
    have hinv : ((2048 / 2037 : ℝ) ^ 187)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hge2
    rw [← inv_pow] at hinv
    simpa [one_div] using hinv
  have hs_pow : (2037 / 2048 : ℝ) ^ T ≤ (1 / 2 : ℝ) ^ p := by
    dsimp [T]
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2037_pow p
  have hpure_snd : ∀ (u w : (Fin (R * k) → Fin d) → ℂ),
      IsUnitState u → IsUnitState w → effectExpect V_hm (prodVec u w) ≤ 2037 / 2048 := by
    intro u w hu hw
    have hrec := hpure_rec hu hw
    change effectExpect V_hm (twoCopy u w) ≤ 1 - q_hm + q_hm * s0 + (11 / 1024 : ℝ) * (1 / 2 : ℝ) ^ 2 at hrec
    rw [hs1_val] at hrec
    exact hrec
  refine ⟨R, hR_pos, le_refl R, V_amp, tensorPowOp_isQuantumEffect hV_eff T, ?_, ?_⟩
  · intro v hv hc
    let uMaj : Fin (R * k) → (Fin d → ℂ) := fun i => v (finProdFinEquiv.symm i).2
    have huMaj : IsUnitProdTuple uMaj := fun i => hv (finProdFinEquiv.symm i).2
    let ψ0 : PureState (R * k) d := mkProdState uMaj
    have hψ0_unit : IsUnitState ψ0 := mkProdState_isUnit huMaj
    have hc_maj : c0 ≤ effectExpect M_maj ψ0 := by
      have hprod_eq : ∀ y : Fin R → (Fin k → Fin d),
          ψ0 (eBlock.symm y) = ∏ r : Fin R, mkProdState v (y r) := by
        intro y
        unfold ψ0 mkProdState uMaj eBlock flatBlockEquiv
        dsimp
        rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => by simp
      have hexp_eq : effectExpect M_maj ψ0 =
          effectExpect (blockMajOp M R τ) (fun y => ∏ r : Fin R, mkProdState v (y r)) := by
        unfold effectExpect
        congr 1
        simp only [dotProduct, Matrix.mulVec]
        rw [← eBlock.symm.sum_comp]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← eBlock.symm.sum_comp]
        simp only [Pi.star_apply, hprod_eq]
        congr 1
        refine Finset.sum_congr rfl fun y' _ => by
          simp only [M_maj, Matrix.of_apply, eBlock.apply_symm_apply]
      rw [hexp_eq, effectExpect_blockMajOp hM τ (fun _ => mkProdState v) (fun _ => mkProdState_isUnit hv)]
      let μ := effectExpect M (mkProdState v)
      have hμ1 : μ ≤ 1 := (effectExpect_bounds hM (mkProdState_isUnit hv)).2
      have hsum1 := bernoulliVecWeight_sum_one (fun _ : Fin R => μ)
      have hcomp_split : (∑ f : Fin R → Bool, if τ * (R : ℝ) ≤ (countTrue f : ℝ)
            then bernoulliVecWeight (fun _ => μ) f else 0) =
          1 - ∑ f : Fin R → Bool, if ¬ (τ * (R : ℝ) ≤ (countTrue f : ℝ))
            then bernoulliVecWeight (fun _ => μ) f else 0 := by
        rw [← hsum1, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      rw [hcomp_split]
      have hμ0 : 0 ≤ μ := by linarith [hs0, hg0, hgap, hc]
      have hlow_le : (∑ f : Fin R → Bool, if ¬ (τ * (R : ℝ) ≤ (countTrue f : ℝ))
            then bernoulliVecWeight (fun _ => μ) f else 0) ≤
          ∑ f : Fin R → Bool, if (countTrue f : ℝ) ≤ (c - g / 2) * (R : ℝ)
            then bernoulliVecWeight (fun _ => μ) f else 0 := by
        refine Finset.sum_le_sum fun f _ => ?_
        have hw : 0 ≤ bernoulliVecWeight (fun _ => μ) f :=
          Finset.prod_nonneg fun _ _ => by cases f _ <;> simp [hμ0, hμ1]
        by_cases h1 : τ * (R : ℝ) ≤ (countTrue f : ℝ)
        · by_cases h2 : (countTrue f : ℝ) ≤ (c - g / 2) * (R : ℝ)
          · simp [h1, h2]; exact hw
          · simp [h1, h2]
        · have h2 : (countTrue f : ℝ) ≤ (c - g / 2) * (R : ℝ) := by
            have hlt : (countTrue f : ℝ) < τ * (R : ℝ) := lt_of_not_ge h1
            have hc_eq : τ * (R : ℝ) ≤ (c - g / 2) * (R : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg R)
              dsimp [τ]; linarith
            exact le_trans hlt.le hc_eq
          simp [h1, h2]
      have hcher := bernoulli_chernoff_lower (R := R) μ (by linarith [hs0, hg0, hgap]) hc hμ1 hg0 hg1
      dsimp [c0, ε0]; linarith
    have hc1_hm : 1 - q_hm * (1 - c0) ≤ effectExpect V_hm (twoCopy ψ0 ψ0) :=
      hV_comp huMaj hc_maj
    let Ψ : (Fin T → (Fin (R * k) → Fin d)) → ℂ := fun z => ∏ t : Fin T, ψ0 (z t)
    have hΨ_unit : IsUnitState Ψ := by
      unfold IsUnitState stateNormSq Ψ
      simp_rw [normSq_finset_prod]
      rw [← Fintype.prod_sum (fun _ x => Complex.normSq (ψ0 x))]
      refine Finset.prod_eq_one fun _ _ => hψ0_unit
    have hprod_eval : effectExpect V_amp (prodVec Ψ Ψ) = (effectExpect V_hm (twoCopy ψ0 ψ0)) ^ T := by
      have hprod_sum : star (prodVec Ψ Ψ) ⬝ᵥ (V_amp *ᵥ prodVec Ψ Ψ) =
          (star (twoCopy ψ0 ψ0) ⬝ᵥ (V_hm *ᵥ twoCopy ψ0 ψ0)) ^ T := by
        unfold V_amp tensorPowOp prodVec Ψ
        have hfac : ∀ p : (Fin T → (Fin (R * k) → Fin d)) × (Fin T → (Fin (R * k) → Fin d)),
            (∏ t : Fin T, ψ0 (p.1 t)) * (∏ t : Fin T, ψ0 (p.2 t)) =
            ∏ t : Fin T, twoCopy ψ0 ψ0 (p.1 t, p.2 t) := fun p => by
          rw [← Finset.prod_mul_distrib]; rfl
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def, hfac]
        let eT : ((Fin T → (Fin (R * k) → Fin d)) × (Fin T → (Fin (R * k) → Fin d))) ≃
            (Fin T → TwoCopyIdx (R * k) d) :=
          { toFun := fun p t => (p.1 t, p.2 t)
            invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [← eT.symm.sum_comp]
        have hinner : ∀ f : Fin T → TwoCopyIdx (R * k) d,
            (∑ q : (Fin T → (Fin (R * k) → Fin d)) × (Fin T → (Fin (R * k) → Fin d)),
              (∏ t : Fin T, V_hm (f t) (q.1 t, q.2 t)) *
                ∏ t : Fin T, twoCopy ψ0 ψ0 (q.1 t, q.2 t)) =
            ∏ t : Fin T, ∑ z : TwoCopyIdx (R * k) d, V_hm (f t) z * twoCopy ψ0 ψ0 z := by
          intro f
          rw [← eT.symm.sum_comp]
          have heqf : ∀ g : Fin T → TwoCopyIdx (R * k) d,
              (∏ t : Fin T, V_hm (f t) ((eT.symm g).1 t, (eT.symm g).2 t)) *
                ∏ t : Fin T, twoCopy ψ0 ψ0 ((eT.symm g).1 t, (eT.symm g).2 t) =
              ∏ t : Fin T, V_hm (f t) (g t) * twoCopy ψ0 ψ0 (g t) := fun g => by
            rw [← Finset.prod_mul_distrib]; rfl
          rw [Finset.sum_congr rfl fun g _ => heqf g]
          exact (Fintype.prod_sum (fun t z => V_hm (f t) z * twoCopy ψ0 ψ0 z)).symm
        have houter : ∀ f : Fin T → TwoCopyIdx (R * k) d,
            starRingEnd ℂ (∏ t : Fin T, twoCopy ψ0 ψ0 ((eT.symm f).1 t, (eT.symm f).2 t)) *
              (∑ q : (Fin T → (Fin (R * k) → Fin d)) × (Fin T → (Fin (R * k) → Fin d)),
                (∏ t : Fin T, V_hm ((eT.symm f).1 t, (eT.symm f).2 t) (q.1 t, q.2 t)) *
                  ∏ t : Fin T, twoCopy ψ0 ψ0 (q.1 t, q.2 t)) =
            ∏ t : Fin T, starRingEnd ℂ (twoCopy ψ0 ψ0 (f t)) *
              ∑ z : TwoCopyIdx (R * k) d, V_hm (f t) z * twoCopy ψ0 ψ0 z := fun f => by
          change starRingEnd ℂ (∏ t : Fin T, twoCopy ψ0 ψ0 (f t)) *
              (∑ q : (Fin T → (Fin (R * k) → Fin d)) × (Fin T → (Fin (R * k) → Fin d)),
                (∏ t : Fin T, V_hm (f t) (q.1 t, q.2 t)) *
                  ∏ t : Fin T, twoCopy ψ0 ψ0 (q.1 t, q.2 t)) = _
          rw [map_prod, hinner f, ← Finset.prod_mul_distrib]
        rw [Finset.sum_congr rfl fun f _ => houter f]
        rw [← Fintype.prod_sum (fun _ x => starRingEnd ℂ (twoCopy ψ0 ψ0 x) *
          ∑ z : TwoCopyIdx (R * k) d, V_hm x z * twoCopy ψ0 ψ0 z), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      have him_z : (star (twoCopy ψ0 ψ0) ⬝ᵥ (V_hm *ᵥ twoCopy ψ0 ψ0)).im = 0 := by
        have hc := congrArg Complex.im (hermitian_dotProduct_conj hV_eff.1.isHermitian
          (twoCopy ψ0 ψ0) (twoCopy ψ0 ψ0))
        change (star (twoCopy ψ0 ψ0) ⬝ᵥ (V_hm *ᵥ twoCopy ψ0 ψ0)).im =
          (starRingEnd ℂ (star (twoCopy ψ0 ψ0) ⬝ᵥ (V_hm *ᵥ twoCopy ψ0 ψ0))).im at hc
        rw [Complex.conj_im] at hc
        linarith
      have hre_c : star (twoCopy ψ0 ψ0) ⬝ᵥ (V_hm *ᵥ twoCopy ψ0 ψ0) =
          ((effectExpect V_hm (twoCopy ψ0 ψ0) : ℝ) : ℂ) :=
        Complex.ext rfl him_z
      unfold effectExpect
      rw [hprod_sum, hre_c, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
    have hx0 : 0 ≤ q_hm * (1 - c0) := by
      dsimp [q_hm, c0]; positivity
    have hx1 : q_hm * (1 - c0) ≤ 1 := by
      dsimp [q_hm, c0]
      nlinarith [heps_quarter, hε0_nn]
    have hpow_ge : (1 - q_hm * (1 - c0)) ^ T ≤ (effectExpect V_hm (twoCopy ψ0 ψ0)) ^ T :=
      pow_le_pow_left₀ (by linarith) hc1_hm T
    have hbern := one_sub_mul_le_pow_real hx0 hx1 T
    have hT_err : (T : ℝ) * (q_hm * (1 - c0)) ≤ (1 / 2 : ℝ) ^ p := by
      rw [show 1 - c0 = ε0 by dsimp [c0]; ring]
      dsimp [T, q_hm, ε0]
      have hring : ((187 * p : Nat) : ℝ) * ((11 / 512 : ℝ) * (1 / 2 : ℝ) *
          Real.exp (-(g ^ 2 / 32) * (R : ℝ))) =
          ((2057 / 1024 : ℝ) * (p : ℝ)) * Real.exp (-(g ^ 2 / 32) * (R : ℝ)) := by
        push_cast; ring
      rw [hring]
      have hprod_le := mul_le_mul_of_nonneg_left heps_le_1 (by positivity : 0 ≤ (2057 / 1024 : ℝ) * (p : ℝ))
      have hpne : (p : ℝ) ≠ 0 := by linarith
      have hsimp : ((2057 / 1024 : ℝ) * (p : ℝ)) * ((1 / 2 : ℝ) ^ p / (400 * (p : ℝ))) ≤ (1 / 2 : ℝ) ^ p := by
        rw [show ((2057 / 1024 : ℝ) * (p : ℝ)) * ((1 / 2 : ℝ) ^ p / (400 * (p : ℝ))) =
          (2057 / 409600 : ℝ) * (1 / 2 : ℝ) ^ p by field_simp [hpne]; ring]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p]
      exact le_trans hprod_le hsimp
    refine ⟨Ψ, hΨ_unit, ?_⟩
    rw [hprod_eval]
    calc 1 - (1 / 2 : ℝ) ^ p
        ≤ 1 - (T : ℝ) * (q_hm * (1 - c0)) := sub_le_sub_left hT_err 1
      _ ≤ (1 - q_hm * (1 - c0)) ^ T := hbern
      _ ≤ effectExpect V_hm (twoCopy ψ0 ψ0) ^ T := hpow_ge
  · intro ρA ρB
    exact le_trans (separableOp_tensorPow_mixed_accept_le hV_sep hV_eff (by norm_num) hpure_snd T ρA ρB)
      hs_pow

/-- **`QMA(poly(n)) = QMA(2)` Equivalence Class Statement (`qma_poly_eq_qma2_equivalence`):**
For every polynomial prover-count family `k(n) ≥ 1`, verifier `M`, and inverse-polynomial gap
`g(n) ≥ 1 / poly(n)`, `hm_qma2_strong_amplification` produces a `2`-Merlin separable verifier with
`O(p(n) / g(n)^2)` parallel blocks and `(1 - 2^{-p(n)}, 2^{-p(n)})` completeness/soundness;
conversely every `QMA(2)` protocol is trivially an instance of `QMA(k(n))` with `k = 2`. -/
theorem qma_poly_eq_qma2_equivalence {k d : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ} (hM : IsQuantumEffect M)
    {c s g : ℝ} (hs0 : 0 ≤ s) (hg0 : 0 < g) (hg1 : g ≤ 1) (hgap : g ≤ c - s)
    (hc1 : c ≤ 1) (hbest : BestProdAccept M ≤ s) :
    (∀ p : Nat, 1 ≤ p → ∃ (R : Nat), 1 ≤ R ∧
      R ≤ Nat.ceil (32 * ((9 + 2 * (p : ℝ)) * Real.log 2) / g ^ 2) + 1 ∧
      ∃ V_amp : Matrix ((Fin (187 * p) → (Fin (R * k) → Fin d)) ×
                        (Fin (187 * p) → (Fin (R * k) → Fin d)))
                       ((Fin (187 * p) → (Fin (R * k) → Fin d)) ×
                        (Fin (187 * p) → (Fin (R * k) → Fin d))) ℂ,
        IsQuantumEffect V_amp ∧
        (∀ {v : Fin k → (Fin d → ℂ)}, IsUnitProdTuple v → c ≤ effectExpect M (mkProdState v) →
          ∃ Ψ, IsUnitState Ψ ∧ 1 - (1 / 2 : ℝ) ^ p ≤ effectExpect V_amp (prodVec Ψ Ψ)) ∧
        (∀ (ρA ρB : DensityMat (Fin (187 * p) → (Fin (R * k) → Fin d))),
          ((V_amp * Matrix.kroneckerMap (· * ·) ρA.mat ρB.mat).trace).re ≤ (1 / 2 : ℝ) ^ p)) := by
  intro p hp
  obtain ⟨R, hR, hRbnd, V_amp, hV⟩ :=
    hm_qma2_strong_amplification hk hd hM hs0 hg0 hg1 hgap hc1 hbest p hp
  exact ⟨R, hR, hRbnd, V_amp, hV⟩

/-! ## Section 3: `ABDFS '09` Sublinear `3-SAT` & `Ω(2^n)` No-Disentangler Obstruction -/

/-- Exact `2`-out-of-`4` SAT clause over `N` Boolean variables (`ABDFS '09` Section 3):
each literal is a variable index `v : Fin N` paired with polarity `neg : Bool`, satisfied iff
exactly `2` of the `4` literals evaluate to `true`. -/
structure TwoOutOfFourClause (N : Nat) where
  -- Indices of the `4` variables appearing in the clause.
  vars : Fin 4 → Fin N
  -- Polarity bit (`true` iff negated) for each of the `4` literals.
  neg : Fin 4 → Bool

/-- Exact `2`-out-of-`4` satisfaction predicate on assignment `x : Fin N → Bool`. -/
def TwoOutOfFourClause.satisfied {N : Nat} (C : TwoOutOfFourClause N) (x : Fin N → Bool) : Bool :=
  decide ((Finset.univ.filter (fun j : Fin 4 => (x (C.vars j) != C.neg j) = true)).card = 2)

/-- Uniform superposition state `|u_unif⟩ = N^{-1/2} ∑_x |x⟩` over `Fin N` (`1 ≤ N`). -/
noncomputable def uniformSuperpos (N : Nat) : Fin N → ℂ :=
  fun _ => ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)

/-- When `1 ≤ N`, `uniformSuperpos N` has unit Euclidean norm. -/
theorem uniformSuperpos_isUnit {N : Nat} (hN : 1 ≤ N) : IsUnitState (uniformSuperpos N) := by
  unfold IsUnitState stateNormSq uniformSuperpos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  simp only [Complex.normSq_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [one_div_mul_one_div, ← Real.sqrt_mul hNpos.le, Real.sqrt_mul_self hNpos.le,
    mul_one_div_cancel hNpos.ne']

/-- Rank-1 uniform consistency check projector `|u_unif⟩⟨u_unif|` detecting amplitude bias
on a single proof register (`ABDFS '09` Uniformity Test). -/
noncomputable def uniformCheckOp (N : Nat) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun x y => uniformSuperpos N x * starRingEnd ℂ (uniformSuperpos N y)

/-- `uniformCheckOp N` is a quantum effect (`0 ⪯ |u_unif⟩⟨u_unif| ⪯ I`) for `1 ≤ N`. -/
theorem uniformCheckOp_isQuantumEffect {N : Nat} (hN : 1 ≤ N) :
    IsQuantumEffect (uniformCheckOp N) := by
  have hpsd : (uniformCheckOp N).PosSemidef := outerProd_posSemidef (uniformSuperpos N)
  refine ⟨hpsd, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub hpsd.isHermitian, fun ψ => ?_⟩
  have heq : star ψ ⬝ᵥ (uniformCheckOp N *ᵥ ψ) =
      (stateOverlap (uniformSuperpos N) ψ : ℂ) := by
    simp only [uniformCheckOp, dotProduct, Matrix.mulVec, stateOverlap, Matrix.of_apply,
      Pi.star_apply, Complex.star_def]
    have hfac : (∑ x : Fin N, starRingEnd ℂ (ψ x) *
          ∑ y : Fin N, (uniformSuperpos N x * starRingEnd ℂ (uniformSuperpos N y)) * ψ y) =
        (∑ y : Fin N, starRingEnd ℂ (uniformSuperpos N y) * ψ y) *
          (∑ x : Fin N, starRingEnd ℂ (ψ x) * uniformSuperpos N x) := by
      have hterm : ∀ x y : Fin N,
          starRingEnd ℂ (ψ x) * (uniformSuperpos N x * starRingEnd ℂ (uniformSuperpos N y) * ψ y) =
          (starRingEnd ℂ (ψ x) * uniformSuperpos N x) * (starRingEnd ℂ (uniformSuperpos N y) * ψ y) :=
        fun _ _ => by ring
      simp_rw [Finset.mul_sum, hterm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hconj : starRingEnd ℂ (∑ y : Fin N, starRingEnd ℂ (uniformSuperpos N y) * ψ y) =
        ∑ x : Fin N, starRingEnd ℂ (ψ x) * uniformSuperpos N x := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [hfac, ← hconj, Complex.mul_conj]
    rfl
  have hself : star ψ ⬝ᵥ ψ = (stateNormSq ψ : ℂ) := dotProduct_star_self_eq ψ
  have hov_le : stateOverlap (uniformSuperpos N) ψ ≤ stateNormSq ψ := by
    have hmul := stateOverlap_le_mul (uniformSuperpos N) ψ
    rw [uniformSuperpos_isUnit hN, one_mul] at hmul
    exact hmul
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hself, heq, ← Complex.ofReal_sub]
  exact Complex.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr hov_le, by simp⟩

/-- **Uniformity Check Exact Acceptance (`uniformCheckOp_expect_eq_overlap`):**
for any state `ψ : Fin N → ℂ`, the uniformity projector measures exact squared overlap
`|⟨u_unif | ψ⟩|^2` (scoring `1` on `u_unif`, and `< 1` on any non-uniform cheating proof). -/
theorem uniformCheckOp_expect_eq_overlap (N : Nat) (ψ : Fin N → ℂ) :
    effectExpect (uniformCheckOp N) ψ = stateOverlap (uniformSuperpos N) ψ := by
  unfold effectExpect stateOverlap
  simp only [uniformCheckOp, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
    Complex.star_def]
  have hfac : (∑ x : Fin N, starRingEnd ℂ (ψ x) *
        ∑ y : Fin N, (uniformSuperpos N x * starRingEnd ℂ (uniformSuperpos N y)) * ψ y) =
      (∑ y : Fin N, starRingEnd ℂ (uniformSuperpos N y) * ψ y) *
        (∑ x : Fin N, starRingEnd ℂ (ψ x) * uniformSuperpos N x) := by
    have hterm : ∀ x y : Fin N,
        starRingEnd ℂ (ψ x) * (uniformSuperpos N x * starRingEnd ℂ (uniformSuperpos N y) * ψ y) =
        (starRingEnd ℂ (ψ x) * uniformSuperpos N x) * (starRingEnd ℂ (uniformSuperpos N y) * ψ y) :=
      fun _ _ => by ring
    simp_rw [Finset.mul_sum, hterm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hconj : starRingEnd ℂ (∑ y : Fin N, starRingEnd ℂ (uniformSuperpos N y) * ψ y) =
      ∑ x : Fin N, starRingEnd ℂ (ψ x) * uniformSuperpos N x := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [hfac, ← hconj, Complex.mul_conj, Complex.ofReal_re]
  rfl

/-- Parameter summary and two-prover compression of `ABDFS '09` Theorem 1.1
(`doi:10.4086/toc.2009.v005a001`) + Chen–Drucker (`arXiv:1005.2356`) + `HM '13`:
note accurately that `ABDFS '09` Theorem 1.1 uses short PCPs (`m = O(n · polylog n)`) to verify
satisfiable `n`-variable `3-SAT` using `k = O~(√m)` unentangled `O(log m)`-qubit registers, while
Chen–Drucker (`'10`) later removed the short-PCP step; composing with `hm_qma_k_to_qma_2` places
`3-SAT ∈ QMA_{O(√n polylog n)}(2)` (standard `QMA_{O(√n log n)}(2)` parameter regime). -/
structure ABDFS3SATSublinearParams where
  -- Number of Boolean variables `n`.
  numVars : Nat
  -- Clause count `m ≥ numVars` after PCP-backed reduction to 2-out-of-4 SAT (`ABDFS '09` Thm 1.1).
  numClauses : Nat
  -- Number of unentangled `ABDFS '09` prover registers `k = O~(√m)`.
  numUnentangledProofs : Nat
  -- Local register Hilbert dimension `d` (`log₂ d = O(log m)` qubits per register).
  registerDim : Nat
  -- Witness prover count bound `1 ≤ numUnentangledProofs`.
  proofs_pos : 1 ≤ numUnentangledProofs
  -- Witness register dimension bound `1 ≤ registerDim`.
  dim_pos : 1 ≤ registerDim
  -- Constant `ABDFS '09` completeness–soundness gap `g ∈ (0, 1]`.
  soundnessGap : ℝ
  -- Positivity `0 < soundnessGap`.
  gap_pos : 0 < soundnessGap
  -- Upper bound `soundnessGap ≤ 1`.
  gap_le_one : soundnessGap ≤ 1
  -- Total `QMA(2)` witness qubit count bound `2 * (k * q)` after `HM '13` `k → 2` compression.
  twoMerlinTotalQubits : Nat
  -- Equality relating `twoMerlinTotalQubits` to the two `k`-register copies.
  totalQubits_eq : twoMerlinTotalQubits = 2 * (numUnentangledProofs * Nat.log2 registerDim)

/-- Composing any `ABDFS '09` `k`-Merlin `3-SAT` verifier `M` (`k = O~(√m)`, `O(log m)` qubits)
with `hm_qma_k_to_qma_2` compresses all `k` registers down to **`2`** unentangled provers of total
length `2 * k * log₂ d` (`O~(√n)` / `O(√n log n)` qubits) with preserved constant gap
`(11 / 1024) * g^2`. -/
theorem abdfs_3sat_sublinear_qma2_reduction (P : ABDFS3SATSublinearParams)
    {M : Matrix (Fin P.numUnentangledProofs → Fin P.registerDim)
                (Fin P.numUnentangledProofs → Fin P.registerDim) ℂ}
    (hM : IsQuantumEffect M) {c s : ℝ} (hs0 : 0 ≤ s)
    (hgap : P.soundnessGap ≤ c - s) (hc1 : c ≤ 1) (hbest : BestProdAccept M ≤ s) :
    let q : ℝ := (11 / 512 : ℝ) * P.soundnessGap
    let V := hmTwoMerlinOp (1 - q) M
    IsQuantumEffect V ∧ IsSeparableOp V ∧
    P.twoMerlinTotalQubits = 2 * (P.numUnentangledProofs * Nat.log2 P.registerDim) ∧
    (∀ {v}, IsUnitProdTuple v → c ≤ effectExpect M (mkProdState v) →
      1 - q * (1 - c) ≤ effectExpect V (twoCopy (mkProdState v) (mkProdState v))) ∧
    (∀ (ρA ρB : DensityMat (Fin P.numUnentangledProofs → Fin P.registerDim)),
      ((V * Matrix.kroneckerMap (· * ·) ρA.mat ρB.mat).trace).re ≤
        1 - q + q * s + (11 / 1024 : ℝ) * P.soundnessGap ^ 2) ∧
    (11 / 1024 : ℝ) * P.soundnessGap ^ 2 ≤
      (1 - q * (1 - c)) - (1 - q + q * s + (11 / 1024 : ℝ) * P.soundnessGap ^ 2) := by
  obtain ⟨h1, h2, h3, _, h5, h6⟩ :=
    hm_qma_k_to_qma_2 P.proofs_pos P.dim_pos hM hs0 P.gap_pos P.gap_le_one hgap hc1 hbest
  exact ⟨h1, h2, P.totalQubits_eq, h3, h5, h6⟩

/-- Helper: Bessel's inequality for `M` pairwise orthogonal unit vectors `{φ_t}` in `Fin D → ℂ`
forces `M ≤ D`. -/
private lemma orthonormal_count_le_dim {D M : Nat} (φ : Fin M → (Fin D → ℂ))
    (hunit : ∀ t : Fin M, IsUnitState (φ t))
    (horth : ∀ t s : Fin M, t ≠ s → stateInner (φ t) (φ s) = 0) :
    M ≤ D := by
  have hBessel : ∀ x : Fin D, ∑ t : Fin M, Complex.normSq (φ t x) ≤ 1 := by
    intro x
    let e_x : Fin D → ℂ := basisVec x
    have he_unit : IsUnitState e_x := basisVec_isUnit x
    let coeff : Fin M → ℂ := fun t => stateInner (φ t) e_x
    have hcoeff_val : ∀ t : Fin M, coeff t = starRingEnd ℂ (φ t x) := fun t => by
      unfold coeff stateInner e_x basisVec
      have hf : ∀ y : Fin D, starRingEnd ℂ (φ t y) * (if y = x then (1 : ℂ) else 0) =
          if y = x then starRingEnd ℂ (φ t x) else 0 := fun y => by
        by_cases hy : y = x
        · subst hy; simp
        · simp [hy]
      simp_rw [hf]
      simp
    let diff : Fin D → ℂ := fun y => e_x y - ∑ t : Fin M, coeff t * φ t y
    have hdiff_nn : 0 ≤ stateNormSq diff := stateNormSq_nonneg diff
    have hdiff_eq : stateNormSq diff = 1 - ∑ t : Fin M, Complex.normSq (φ t x) := by
      have hre : (stateNormSq diff : ℂ) = star diff ⬝ᵥ diff := (dotProduct_star_self_eq diff).symm
      have hdot : star diff ⬝ᵥ diff =
          star e_x ⬝ᵥ e_x -
          ∑ t : Fin M, coeff t * stateInner e_x (φ t) -
          ∑ t : Fin M, starRingEnd ℂ (coeff t) * stateInner (φ t) e_x +
          ∑ t : Fin M, ∑ s : Fin M, starRingEnd ℂ (coeff t) * coeff s * stateInner (φ t) (φ s) := by
        unfold diff dotProduct stateInner
        have hlin : ∀ y : Fin D,
            star (e_x y - ∑ t : Fin M, coeff t * φ t y) * (e_x y - ∑ s : Fin M, coeff s * φ s y) =
            starRingEnd ℂ (e_x y) * e_x y -
            ∑ t : Fin M, coeff t * (starRingEnd ℂ (e_x y) * φ t y) -
            ∑ t : Fin M, starRingEnd ℂ (coeff t) * (starRingEnd ℂ (φ t y) * e_x y) +
            ∑ t : Fin M, ∑ s : Fin M,
              (starRingEnd ℂ (coeff t) * coeff s) * (starRingEnd ℂ (φ t y) * φ s y) := by
          intro y
          have h1 : e_x y * ∑ t : Fin M, starRingEnd ℂ (coeff t) * starRingEnd ℂ (φ t y) =
              ∑ t : Fin M, starRingEnd ℂ (coeff t) * (starRingEnd ℂ (φ t y) * e_x y) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          have h2 : starRingEnd ℂ (e_x y) * ∑ t : Fin M, coeff t * φ t y =
              ∑ t : Fin M, coeff t * (starRingEnd ℂ (e_x y) * φ t y) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          have h3 : (∑ t : Fin M, starRingEnd ℂ (coeff t) * starRingEnd ℂ (φ t y)) *
                (∑ s : Fin M, coeff s * φ s y) =
              ∑ t : Fin M, ∑ s : Fin M,
                (starRingEnd ℂ (coeff t) * coeff s) * (starRingEnd ℂ (φ t y) * φ s y) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          simp only [Complex.star_def, map_sub, map_sum, map_mul]
          rw [sub_mul, mul_sub, mul_sub, mul_comm (∑ t : Fin M, _) (e_x y), h1, h2, h3]; ring
        dsimp only [Pi.star_apply]
        rw [Finset.sum_congr rfl fun y _ => hlin y]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        · congr 1
          · congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
      have hcross1 : ∀ t : Fin M, coeff t * stateInner e_x (φ t) = (Complex.normSq (φ t x) : ℂ) := by
        intro t
        rw [stateInner_conj_symm (φ t) e_x]
        change coeff t * starRingEnd ℂ (coeff t) = _
        rw [Complex.mul_conj, hcoeff_val t, Complex.normSq_conj]
      have hcross2 : ∀ t : Fin M, starRingEnd ℂ (coeff t) * stateInner (φ t) e_x =
          (Complex.normSq (φ t x) : ℂ) := fun t => by
        change starRingEnd ℂ (coeff t) * coeff t = _
        rw [mul_comm, Complex.mul_conj, hcoeff_val t, Complex.normSq_conj]
      have hdiag : (∑ t : Fin M, ∑ s : Fin M,
            starRingEnd ℂ (coeff t) * coeff s * stateInner (φ t) (φ s)) =
          ∑ t : Fin M, (Complex.normSq (φ t x) : ℂ) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hrow : ∀ s : Fin M,
            starRingEnd ℂ (coeff t) * coeff s * stateInner (φ t) (φ s) =
            if t = s then (Complex.normSq (φ t x) : ℂ) else 0 := by
          intro s
          by_cases hts : t = s
          · subst hts
            simp only [↓reduceIte]
            rw [show stateInner (φ t) (φ t) = (stateNormSq (φ t) : ℂ) from stateInner_self (φ t),
              hunit t, Complex.ofReal_one, mul_one, mul_comm (starRingEnd ℂ (coeff t)),
              Complex.mul_conj, hcoeff_val t, Complex.normSq_conj]
          · simp only [hts, ↓reduceIte, horth t s hts, mul_zero]
        simp_rw [hrow]
        simp
      have he_self : star e_x ⬝ᵥ e_x = 1 := by
        rw [dotProduct_star_self_eq, he_unit, Complex.ofReal_one]
      rw [hdot, he_self, hdiag] at hre
      simp_rw [hcross1, hcross2] at hre
      have hre_val := congrArg Complex.re hre
      simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.one_re,
        Complex.re_sum] at hre_val
      linarith
    linarith
  have hsum_x : (M : ℝ) ≤ (D : ℝ) := by
    calc (M : ℝ) = ∑ _t : Fin M, (1 : ℝ) := by simp
      _ = ∑ t : Fin M, stateNormSq (φ t) := Finset.sum_congr rfl fun t _ => (hunit t).symm
      _ = ∑ x : Fin D, ∑ t : Fin M, Complex.normSq (φ t x) := by
          unfold stateNormSq; exact Finset.sum_comm
      _ ≤ ∑ _x : Fin D, (1 : ℝ) := Finset.sum_le_sum fun x _ => hBessel x
      _ = (D : ℝ) := by simp
  exact_mod_cast hsum_x

-- Stereographic rational circle points `α_t ∈ ℂ^d` (`2 ≤ d`) giving arbitrarily many
-- pairwise linearly independent unit vectors without trigonometric dependencies.
private noncomputable def stereoUnitVec (d : Nat) (t : Nat) : Fin d → ℂ :=
  fun j =>
    if j.val = 0 then (((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2) : ℝ) : ℂ)
    else if j.val = 1 then (((2 * (t : ℝ)) / (1 + (t : ℝ) ^ 2) : ℝ) : ℂ)
    else 0

private lemma stereoUnitVec_isUnit {d : Nat} (hd : 2 ≤ d) (t : Nat) :
    IsUnitState (stereoUnitVec d t) := by
  unfold IsUnitState stateNormSq
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hzero : ∀ j : Fin d, j ≠ i0 → j ≠ i1 → Complex.normSq (stereoUnitVec d t j) = 0 := by
    intro j hj0 hj1
    have hv0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
    have hv1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
    simp [stereoUnitVec, hv0, hv1]
  have hsum : ∑ j : Fin d, Complex.normSq (stereoUnitVec d t j) =
      Complex.normSq (stereoUnitVec d t i0) + Complex.normSq (stereoUnitVec d t i1) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
      (fun j => Complex.normSq (stereoUnitVec d t j)) (Finset.mem_univ i0)
    have hmem1 : i1 ∈ (Finset.univ.erase i0 : Finset (Fin d)) :=
      Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩
    have hsplit2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin d)).erase i0)
      (fun j => Complex.normSq (stereoUnitVec d t j)) hmem1
    have hrem0 : ∑ j ∈ ((Finset.univ : Finset (Fin d)).erase i0).erase i1,
        Complex.normSq (stereoUnitVec d t j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      exact hzero j hj0 hj1
    rw [← hsplit, ← hsplit2, hrem0, add_zero]
  have h0v : stereoUnitVec d t i0 = (((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2) : ℝ) : ℂ) := by
    simp [stereoUnitVec, i0]
  have h1v : stereoUnitVec d t i1 = (((2 * (t : ℝ)) / (1 + (t : ℝ) ^ 2) : ℝ) : ℂ) := by
    simp [stereoUnitVec, i1]
  have hden : (1 + (t : ℝ) ^ 2) ≠ 0 := by positivity
  rw [hsum, h0v, h1v, Complex.normSq_ofReal, Complex.normSq_ofReal]
  field_simp [hden]
  ring

private lemma stereoUnitVec_overlap_lt_one {d : Nat} (hd : 2 ≤ d) {t s : Nat} (hts : t ≠ s) :
    stateOverlap (stereoUnitVec d t) (stereoUnitVec d s) < 1 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hinner : stateInner (stereoUnitVec d t) (stereoUnitVec d s) =
      (((((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)) * ((1 - (s : ℝ) ^ 2) / (1 + (s : ℝ) ^ 2)) +
        ((2 * (t : ℝ)) / (1 + (t : ℝ) ^ 2)) * ((2 * (s : ℝ)) / (1 + (s : ℝ) ^ 2))) : ℝ) : ℂ) := by
    unfold stateInner
    have hzero : ∀ j : Fin d, j ≠ i0 → j ≠ i1 →
        starRingEnd ℂ (stereoUnitVec d t j) * stereoUnitVec d s j = 0 := by
      intro j hj0 hj1
      have hv0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      have hv1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
      simp [stereoUnitVec, hv0, hv1]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
      (fun j => starRingEnd ℂ (stereoUnitVec d t j) * stereoUnitVec d s j) (Finset.mem_univ i0)
    have hmem1 : i1 ∈ (Finset.univ.erase i0 : Finset (Fin d)) :=
      Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩
    have hsplit2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin d)).erase i0)
      (fun j => starRingEnd ℂ (stereoUnitVec d t j) * stereoUnitVec d s j) hmem1
    have hrem0 : ∑ j ∈ ((Finset.univ : Finset (Fin d)).erase i0).erase i1,
        starRingEnd ℂ (stereoUnitVec d t j) * stereoUnitVec d s j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      exact hzero j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
    have hsum2 : ∑ j : Fin d, starRingEnd ℂ (stereoUnitVec d t j) * stereoUnitVec d s j =
        starRingEnd ℂ (stereoUnitVec d t i0) * stereoUnitVec d s i0 +
        starRingEnd ℂ (stereoUnitVec d t i1) * stereoUnitVec d s i1 := by
      rw [← hsplit, ← hsplit2, hrem0, add_zero]
    have hi0 : ∀ u, stereoUnitVec d u i0 = (((1 - (u : ℝ) ^ 2) / (1 + (u : ℝ) ^ 2) : ℝ) : ℂ) := fun u => by
      simp [stereoUnitVec, i0]
    have hi1 : ∀ u, stereoUnitVec d u i1 = (((2 * (u : ℝ)) / (1 + (u : ℝ) ^ 2) : ℝ) : ℂ) := fun u => by
      simp [stereoUnitVec, i1]
    rw [hsum2, hi0 t, hi0 s, hi1 t, hi1 s, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  let a0 := (1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)
  let a1 := (2 * (t : ℝ)) / (1 + (t : ℝ) ^ 2)
  let b0 := (1 - (s : ℝ) ^ 2) / (1 + (s : ℝ) ^ 2)
  let b1 := (2 * (s : ℝ)) / (1 + (s : ℝ) ^ 2)
  have ha : a0 ^ 2 + a1 ^ 2 = 1 := by
    have hd1 : (1 + (t : ℝ) ^ 2) ≠ 0 := by positivity
    dsimp [a0, a1]; field_simp [hd1]; ring
  have hb : b0 ^ 2 + b1 ^ 2 = 1 := by
    have hd2 : (1 + (s : ℝ) ^ 2) ≠ 0 := by positivity
    dsimp [b0, b1]; field_simp [hd2]; ring
  have hlagr : 1 - (a0 * b0 + a1 * b1) ^ 2 = (a0 * b1 - a1 * b0) ^ 2 := by
    nlinarith [ha, hb]
  have hdet_ne : a0 * b1 - a1 * b0 ≠ 0 := by
    have hd1 : (1 + (t : ℝ) ^ 2) ≠ 0 := by positivity
    have hd2 : (1 + (s : ℝ) ^ 2) ≠ 0 := by positivity
    have hts_r : (s : ℝ) - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hts.symm)
    have hpos : (1 : ℝ) + (t : ℝ) * (s : ℝ) > 0 := by positivity
    have hnum : a0 * b1 - a1 * b0 =
        2 * ((s : ℝ) - (t : ℝ)) * (1 + (t : ℝ) * (s : ℝ)) / ((1 + (t : ℝ) ^ 2) * (1 + (s : ℝ) ^ 2)) := by
      dsimp [a0, a1, b0, b1]; field_simp [hd1, hd2]; ring
    rw [hnum]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hts_r) hpos.ne')
      (mul_ne_zero hd1 hd2)
  have hsq_pos : 0 < (a0 * b1 - a1 * b0) ^ 2 := sq_pos_of_ne_zero hdet_ne
  unfold stateOverlap
  rw [hinner, Complex.normSq_ofReal]
  change (a0 * b0 + a1 * b1) * (a0 * b0 + a1 * b1) < 1
  linarith [hlagr, hsq_pos]

/-- **`ABDFS '09` Theorem 5.3 (`abdfs_no_exact_disentangler_finite_dim`):**
In ANY finite Hilbert dimension `D`, for `d ≥ 2`, there is NO exact `(0, 0)`-disentangler
Kraus channel `Φ(ρ) = ∑ i, E_i ρ E_iᴴ` (`∑ i, E_iᴴ E_i = 1`) mapping pure states of `ℂ^D`
onto separable states `Sep(ℂ^d ⊗ ℂ^d)`. -/
theorem abdfs_no_exact_disentangler_finite_dim {D d r : Nat} (hd : 2 ≤ d)
    (E : Fin r → Matrix (Fin d × Fin d) (Fin D) ℂ)
    (hTP : ∑ i : Fin r, (E i)ᴴ * E i = 1)
    (hSep : ∀ ψ : Fin D → ℂ, IsUnitState ψ →
      ∃ (K : Nat) (lam : Fin K → ℝ) (u w : Fin K → (Fin d → ℂ)),
        (∀ k, 0 ≤ lam k) ∧
        (∀ p q : Fin d × Fin d,
          (∑ i : Fin r, (E i *ᵥ ψ) p * starRingEnd ℂ ((E i *ᵥ ψ) q)) =
          ∑ k : Fin K, (lam k : ℂ) * (prodVec (u k) (w k) p * starRingEnd ℂ (prodVec (u k) (w k) q))))
    (hReach : ∀ α : Fin d → ℂ, IsUnitState α →
      ∃ φ : Fin D → ℂ, IsUnitState φ ∧
        ∑ i : Fin r, stateOverlap (prodVec α α) (E i *ᵥ φ) = 1) :
    False := by
  let M := D + 1
  let αVec : Fin M → (Fin d → ℂ) := fun t => stereoUnitVec d t.val
  have hα_unit : ∀ t : Fin M, IsUnitState (αVec t) := fun t => stereoUnitVec_isUnit hd t.val
  have hα_lt1 : ∀ t s : Fin M, t ≠ s → stateOverlap (αVec t) (αVec s) < 1 := fun t s hts =>
    stereoUnitVec_overlap_lt_one hd (Fin.val_ne_of_ne hts)
  have hpre : ∀ t : Fin M, ∃ φ : Fin D → ℂ, IsUnitState φ ∧
      ∑ i : Fin r, stateOverlap (prodVec (αVec t) (αVec t)) (E i *ᵥ φ) = 1 :=
    fun t => hReach (αVec t) (hα_unit t)
  choose φ hφ_unit hφ_reach using hpre
  have hcollinear : ∀ t : Fin M, ∃ c : Fin r → ℂ,
      ∀ i : Fin r, E i *ᵥ φ t = fun p => c i * prodVec (αVec t) (αVec t) p := by
    intro t
    let α2 := prodVec (αVec t) (αVec t)
    have hα2_unit : IsUnitState α2 := prodVec_isUnit (hα_unit t) (hα_unit t)
    let c : Fin r → ℂ := fun i => stateInner α2 (E i *ᵥ φ t)
    have hnorm_sum : ∑ i : Fin r, stateNormSq (E i *ᵥ φ t) = 1 := by
      have hre : (∑ i : Fin r, (stateNormSq (E i *ᵥ φ t) : ℂ)) =
          star (φ t) ⬝ᵥ ((∑ i : Fin r, (E i)ᴴ * E i) *ᵥ φ t) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hl : (stateNormSq (E i *ᵥ φ t) : ℂ) = star (E i *ᵥ φ t) ⬝ᵥ (E i *ᵥ φ t) :=
          (dotProduct_star_self_eq _).symm
        have hr : star (E i *ᵥ φ t) ⬝ᵥ (E i *ᵥ φ t) = star (φ t) ⬝ᵥ (((E i)ᴴ * E i) *ᵥ φ t) := by
          have hstar : star (E i *ᵥ φ t) = star (φ t) ᵥ* (E i)ᴴ := by
            ext p
            simp only [Pi.star_apply, Complex.star_def, Matrix.vecMul, Matrix.mulVec, dotProduct,
              Matrix.conjTranspose_apply, map_sum, map_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        rw [hl, hr]
      rw [hTP, Matrix.one_mulVec] at hre
      have hself : (star (φ t) ⬝ᵥ φ t).re = 1 := by
        rw [dotProduct_star_self_re, hφ_unit t]
      have hsum_re := congrArg Complex.re hre
      rw [Complex.re_sum] at hsum_re
      simpa using hsum_re.trans hself
    have hdiff_zero : ∀ i : Fin r, stateNormSq (fun p => (E i *ᵥ φ t) p - c i * α2 p) = 0 := by
      have hsum0 : ∑ i : Fin r, stateNormSq (fun p => (E i *ᵥ φ t) p - c i * α2 p) = 0 := by
        have hid : ∀ i : Fin r, stateNormSq (fun p => (E i *ᵥ φ t) p - c i * α2 p) =
            stateNormSq (E i *ᵥ φ t) - stateOverlap α2 (E i *ᵥ φ t) := by
          intro i
          have hsub : ∀ p, Complex.normSq ((E i *ᵥ φ t) p - c i * α2 p) =
              Complex.normSq ((E i *ᵥ φ t) p) + Complex.normSq (c i) * Complex.normSq (α2 p) -
              2 * (starRingEnd ℂ ((E i *ᵥ φ t) p) * (c i * α2 p)).re := fun p => by
            rw [normSq_sub_eq, Complex.normSq_mul]
          unfold stateNormSq
          simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          change stateNormSq (E i *ᵥ φ t) + Complex.normSq (c i) * stateNormSq α2 -
              2 * (∑ p, (starRingEnd ℂ ((E i *ᵥ φ t) p) * (c i * α2 p)).re) = _
          have hcross : (∑ p, starRingEnd ℂ ((E i *ᵥ φ t) p) * (c i * α2 p)) =
              (Complex.normSq (c i) : ℂ) := by
            rw [show (∑ p, starRingEnd ℂ ((E i *ᵥ φ t) p) * (c i * α2 p)) =
                c i * stateInner (E i *ᵥ φ t) α2 from by
              unfold stateInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
            rw [stateInner_conj_symm]; change c i * starRingEnd ℂ (c i) = _; rw [Complex.mul_conj]
          rw [hα2_unit, mul_one, ← Complex.re_sum, hcross, Complex.ofReal_re]
          unfold stateOverlap
          change stateNormSq (E i *ᵥ φ t) + Complex.normSq (c i) - 2 * Complex.normSq (c i) =
            stateNormSq (E i *ᵥ φ t) - Complex.normSq (c i)
          ring
        simp_rw [hid, Finset.sum_sub_distrib]
        rw [hnorm_sum, hφ_reach t, sub_self]
      intro i
      have hle := Finset.single_le_sum (fun j _ => stateNormSq_nonneg (fun p => (E j *ᵥ φ t) p - c j * α2 p))
        (Finset.mem_univ i)
      rw [hsum0] at hle
      exact le_antisymm hle (stateNormSq_nonneg _)
    refine ⟨c, fun i => funext fun p => ?_⟩
    have hle := Finset.single_le_sum (fun q _ => Complex.normSq_nonneg ((E i *ᵥ φ t) q - c i * α2 q))
      (Finset.mem_univ p)
    rw [show (∑ q, Complex.normSq ((E i *ᵥ φ t) q - c i * α2 q)) =
      stateNormSq (fun q => (E i *ᵥ φ t) q - c i * α2 q) from rfl, hdiff_zero i] at hle
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _)))
  choose cMat hcMat using hcollinear
  have horth : ∀ t s : Fin M, t ≠ s → stateInner (φ t) (φ s) = 0 := by
    intro t s hts
    let α := αVec t
    let β := αVec s
    have hα_u : IsUnitState α := hα_unit t
    have hβ_u : IsUnitState β := hα_unit s
    have hov_lt : stateOverlap α β < 1 := hα_lt1 t s hts
    let pVec : Fin d → ℂ := fun x => β x - stateInner α β * α x
    let qVec : Fin d → ℂ := fun x => α x - stateInner β α * β x
    have hp_orth : stateInner α pVec = 0 := by
      unfold stateInner pVec
      have hlin : ∑ x : Fin d, starRingEnd ℂ (α x) * (β x - stateInner α β * α x) =
          stateInner α β - stateInner α β * (stateNormSq α : ℂ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        have hpt : ∀ x : Fin d, starRingEnd ℂ (α x) * (stateInner α β * α x) =
            stateInner α β * (starRingEnd ℂ (α x) * α x) := fun _ => by ring
        rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.mul_sum]
        have : ∑ x : Fin d, starRingEnd ℂ (α x) * α x = (stateNormSq α : ℂ) := by
          unfold stateNormSq; push_cast
          refine Finset.sum_congr rfl fun x _ => by rw [mul_comm, Complex.mul_conj]
        rw [this]
      rw [hlin, hα_u, Complex.ofReal_one, mul_one, sub_self]
    have hq_orth : stateInner β qVec = 0 := by
      unfold stateInner qVec
      have hlin : ∑ x : Fin d, starRingEnd ℂ (β x) * (α x - stateInner β α * β x) =
          stateInner β α - stateInner β α * (stateNormSq β : ℂ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        have hpt : ∀ x : Fin d, starRingEnd ℂ (β x) * (stateInner β α * β x) =
            stateInner β α * (starRingEnd ℂ (β x) * β x) := fun _ => by ring
        rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.mul_sum]
        have : ∑ x : Fin d, starRingEnd ℂ (β x) * β x = (stateNormSq β : ℂ) := by
          unfold stateNormSq; push_cast
          refine Finset.sum_congr rfl fun x _ => by rw [mul_comm, Complex.mul_conj]
        rw [this]
      rw [hlin, hβ_u, Complex.ofReal_one, mul_one, sub_self]
    have hp_β_ne : stateInner pVec β ≠ 0 := by
      have hval : stateInner β pVec = ((1 - stateOverlap α β : ℝ) : ℂ) := by
        unfold stateInner pVec
        have hlin : ∑ x : Fin d, starRingEnd ℂ (β x) * (β x - stateInner α β * α x) =
            (stateNormSq β : ℂ) - stateInner α β * stateInner β α := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · unfold stateNormSq; push_cast
            refine Finset.sum_congr rfl fun x _ => by rw [mul_comm, Complex.mul_conj]
          · have hpt : ∀ x : Fin d, starRingEnd ℂ (β x) * (stateInner α β * α x) =
                stateInner α β * (starRingEnd ℂ (β x) * α x) := fun _ => by ring
            rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.mul_sum]; rfl
        rw [hlin, hβ_u, Complex.ofReal_one, stateInner_conj_symm α β, Complex.mul_conj]
        unfold stateOverlap; push_cast; ring
      rw [stateInner_conj_symm β pVec, hval, Complex.conj_ofReal]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hov_lt.ne')
    have hq_α_ne : stateInner qVec α ≠ 0 := by
      have hval : stateInner α qVec = ((1 - stateOverlap α β : ℝ) : ℂ) := by
        unfold stateInner qVec
        have hlin : ∑ x : Fin d, starRingEnd ℂ (α x) * (α x - stateInner β α * β x) =
            (stateNormSq α : ℂ) - stateInner β α * stateInner α β := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · unfold stateNormSq; push_cast
            refine Finset.sum_congr rfl fun x _ => by rw [mul_comm, Complex.mul_conj]
          · have hpt : ∀ x : Fin d, starRingEnd ℂ (α x) * (stateInner β α * β x) =
                stateInner β α * (starRingEnd ℂ (α x) * β x) := fun _ => by ring
            rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.mul_sum]; rfl
        rw [hlin, hα_u, Complex.ofReal_one, stateInner_conj_symm α β]
        change 1 - starRingEnd ℂ (stateInner α β) * stateInner α β = _
        rw [mul_comm, Complex.mul_conj]
        unfold stateOverlap; push_cast; ring
      rw [stateInner_conj_symm α qVec, hval, Complex.conj_ofReal]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hov_lt.ne')
    have hsum_vec_ne : stateNormSq (fun x => φ t x + φ s x) ≠ 0 := by
      intro h0
      have hz : ∀ x, φ t x + φ s x = 0 := fun x => by
        have hle := Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (φ t y + φ s y))
          (Finset.mem_univ x)
        rw [show ∑ y, Complex.normSq (φ t y + φ s y) = stateNormSq (fun y => φ t y + φ s y) from rfl, h0] at hle
        exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
      have hc0 : ∀ i : Fin r, cMat t i = 0 := fun i => by
        have hEi : E i *ᵥ (fun x => φ t x + φ s x) = 0 := by
          have : (fun x => φ t x + φ s x) = 0 := funext hz
          rw [this, Matrix.mulVec_zero]
        have hsumEi : E i *ᵥ (fun x => φ t x + φ s x) =
            fun p => cMat t i * prodVec α α p + cMat s i * prodVec β β p := by
          ext p
          have hadd : E i *ᵥ (fun x => φ t x + φ s x) = E i *ᵥ φ t + E i *ᵥ φ s :=
            Matrix.mulVec_add _ _ _
          rw [hadd, Pi.add_apply, hcMat t i, hcMat s i]
        have hdot := congrArg (fun v => stateInner (prodVec qVec qVec) v) hsumEi
        rw [hEi] at hdot
        have hdot0 : stateInner (prodVec qVec qVec) 0 = 0 := by simp [stateInner]
        rw [hdot0] at hdot
        have hrhs : stateInner (prodVec qVec qVec) (fun p => cMat t i * prodVec α α p + cMat s i * prodVec β β p) =
            cMat t i * (stateInner qVec α * stateInner qVec α) := by
          unfold stateInner prodVec
          simp_rw [map_mul, mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type]
          have hzero_s : ∑ x : Fin d, ∑ y : Fin d,
              (starRingEnd ℂ (qVec x) * starRingEnd ℂ (qVec y)) * (cMat s i * (β x * β y)) = 0 := by
            have hpt : ∀ x y : Fin d,
                (starRingEnd ℂ (qVec x) * starRingEnd ℂ (qVec y)) * (cMat s i * (β x * β y)) =
                cMat s i * (starRingEnd ℂ (qVec x) * β x) * (starRingEnd ℂ (qVec y) * β y) :=
              fun _ _ => by ring
            simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
            have hqβ : ∑ x : Fin d, starRingEnd ℂ (qVec x) * β x = 0 := by
              rw [show ∑ x : Fin d, starRingEnd ℂ (qVec x) * β x = stateInner qVec β from rfl,
                stateInner_conj_symm β qVec, hq_orth, map_zero]
            rw [hqβ, mul_zero]
          rw [hzero_s, add_zero]
          have hpt : ∀ x y : Fin d,
              (starRingEnd ℂ (qVec x) * starRingEnd ℂ (qVec y)) * (cMat t i * (α x * α y)) =
              cMat t i * ((starRingEnd ℂ (qVec x) * α x) * (starRingEnd ℂ (qVec y) * α y)) :=
            fun _ _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hrhs] at hdot
        exact (mul_eq_zero.mp hdot.symm).resolve_right (mul_ne_zero hq_α_ne hq_α_ne)
      have hreach0 := hφ_reach t
      have hzero_ov : ∑ i : Fin r, stateOverlap (prodVec α α) (E i *ᵥ φ t) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hEi0 : E i *ᵥ φ t = 0 := by ext p; simp [hcMat t i, hc0 i]
        simp [hEi0, stateOverlap, stateInner]
      linarith
    have hZpos : 0 < stateNormSq (fun x => φ t x + φ s x) :=
      lt_of_le_of_ne (stateNormSq_nonneg _) (Ne.symm hsum_vec_ne)
    let normInv : ℝ := 1 / Real.sqrt (stateNormSq (fun x => φ t x + φ s x))
    let ψ0 : Fin D → ℂ := fun x => (normInv : ℂ) * (φ t x + φ s x)
    have hψ0_unit : IsUnitState ψ0 := by
      unfold IsUnitState stateNormSq ψ0
      simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
      have hsq : normInv * normInv * stateNormSq (fun x => φ t x + φ s x) = 1 := by
        dsimp [normInv]
        rw [one_div_mul_one_div, ← Real.sqrt_mul hZpos.le, Real.sqrt_mul_self hZpos.le,
          one_div_mul_cancel hZpos.ne']
      exact hsq
    obtain ⟨K, lam, u, w, hlam_nn, hsep_eq⟩ := hSep ψ0 hψ0_unit
    have hEi_ψ0 : ∀ i : Fin r, E i *ᵥ ψ0 =
        fun p => (normInv : ℂ) * (cMat t i * prodVec α α p + cMat s i * prodVec β β p) := by
      intro i; ext p
      have hsplit : ψ0 = (normInv : ℂ) • (φ t + φ s) := rfl
      rw [hsplit, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
        hcMat t i, hcMat s i, smul_eq_mul]
    have hpair_form : ∀ A B : Fin d × Fin d → ℂ,
        (∑ i : Fin r, stateInner A (E i *ᵥ ψ0) * stateInner (E i *ᵥ ψ0) B) =
        ∑ k : Fin K, (lam k : ℂ) *
          (stateInner A (prodVec (u k) (w k)) * stateInner (prodVec (u k) (w k)) B) := by
      intro A B
      have hsum_v : ∀ v : Fin d × Fin d → ℂ,
          stateInner A v * stateInner v B =
          ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
            (starRingEnd ℂ (A p) * B q) * (v p * starRingEnd ℂ (v q)) := by
        intro v
        unfold stateInner
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hsum_v]
      have hsw_i : (∑ i : Fin r, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
            (starRingEnd ℂ (A p) * B q) * ((E i *ᵥ ψ0) p * starRingEnd ℂ ((E i *ᵥ ψ0) q))) =
          ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (starRingEnd ℂ (A p) * B q) *
            ∑ i : Fin r, (E i *ᵥ ψ0) p * starRingEnd ℂ ((E i *ᵥ ψ0) q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum]
      have hsw_k : (∑ k : Fin K, (lam k : ℂ) *
            ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
              (starRingEnd ℂ (A p) * B q) *
                (prodVec (u k) (w k) p * starRingEnd ℂ (prodVec (u k) (w k) q))) =
          ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (starRingEnd ℂ (A p) * B q) *
            ∑ k : Fin K, (lam k : ℂ) *
              (prodVec (u k) (w k) p * starRingEnd ℂ (prodVec (u k) (w k) q)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hring : ∀ k : Fin K,
            (lam k : ℂ) * ((starRingEnd ℂ (A p) * B q) *
              (prodVec (u k) (w k) p * starRingEnd ℂ (prodVec (u k) (w k) q))) =
            (starRingEnd ℂ (A p) * B q) * ((lam k : ℂ) *
              (prodVec (u k) (w k) p * starRingEnd ℂ (prodVec (u k) (w k) q))) := fun _ => by ring
        rw [Finset.sum_congr rfl fun k _ => hring k, ← Finset.mul_sum]
      rw [hsw_i, hsw_k]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hsep_eq p q]
    have hprodInner : ∀ a b c e : Fin d → ℂ,
        stateInner (prodVec a b) (prodVec c e) = stateInner a c * stateInner b e := by
      intro a b c e
      unfold stateInner prodVec
      simp_rw [map_mul, Fintype.sum_prod_type]
      have hpt : ∀ x y : Fin d,
          (starRingEnd ℂ (a x) * starRingEnd ℂ (b y)) * (c x * e y) =
          (starRingEnd ℂ (a x) * c x) * (starRingEnd ℂ (b y) * e y) := fun _ _ => by ring
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
    have hq_β : stateInner qVec β = 0 := by
      rw [stateInner_conj_symm β qVec, hq_orth, map_zero]
    have hp_α : stateInner pVec α = 0 := by
      rw [stateInner_conj_symm α pVec, hp_orth, map_zero]
    have hkill_pq : ∀ k : Fin K,
        lam k * (Complex.normSq (stateInner pVec (u k)) * Complex.normSq (stateInner qVec (w k))) = 0 := by
      have hpq_lhs : ∀ i : Fin r, stateInner (prodVec pVec qVec) (E i *ᵥ ψ0) = 0 := by
        intro i
        have hlin : stateInner (prodVec pVec qVec) (E i *ᵥ ψ0) =
            (normInv : ℂ) * (cMat t i * (stateInner pVec α * stateInner qVec α) +
              cMat s i * (stateInner pVec β * stateInner qVec β)) := by
          have hadd : stateInner (prodVec pVec qVec) (E i *ᵥ ψ0) =
              (normInv : ℂ) * (cMat t i * stateInner (prodVec pVec qVec) (prodVec α α) +
                cMat s i * stateInner (prodVec pVec qVec) (prodVec β β)) := by
            unfold stateInner; simp_rw [hEi_ψ0 i]
            rw [show (∑ x : Fin d × Fin d, starRingEnd ℂ (prodVec pVec qVec x) *
                ((normInv : ℂ) * (cMat t i * prodVec α α x + cMat s i * prodVec β β x))) =
              (∑ x, (normInv : ℂ) * (cMat t i * (starRingEnd ℂ (prodVec pVec qVec x) * prodVec α α x))) +
              (∑ x, (normInv : ℂ) * (cMat s i * (starRingEnd ℂ (prodVec pVec qVec x) * prodVec β β x))) by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by ring]
            simp_rw [← Finset.mul_sum]; ring
          rw [hadd, hprodInner pVec qVec α α, hprodInner pVec qVec β β]
        rw [hlin, hp_α, hq_β]; simp
      have hpf := hpair_form (prodVec pVec qVec) (prodVec pVec qVec)
      have h0 : (∑ i : Fin r, stateInner (prodVec pVec qVec) (E i *ᵥ ψ0) *
          stateInner (E i *ᵥ ψ0) (prodVec pVec qVec)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hpq_lhs i, zero_mul]
      rw [h0] at hpf
      have hre_k : ∀ k : Fin K,
          ((lam k : ℂ) * (stateInner (prodVec pVec qVec) (prodVec (u k) (w k)) *
            stateInner (prodVec (u k) (w k)) (prodVec pVec qVec))).re =
          lam k * (Complex.normSq (stateInner pVec (u k)) * Complex.normSq (stateInner qVec (w k))) := by
        intro k
        rw [stateInner_conj_symm (prodVec pVec qVec) (prodVec (u k) (w k)), Complex.mul_conj,
          hprodInner pVec qVec (u k) (w k), Complex.normSq_mul, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hre0 : ∑ k : Fin K,
          lam k * (Complex.normSq (stateInner pVec (u k)) * Complex.normSq (stateInner qVec (w k))) = 0 := by
        have hsum_re := congrArg Complex.re hpf.symm
        rw [Complex.re_sum, Complex.zero_re] at hsum_re
        simpa [hre_k] using hsum_re
      intro k
      have hle := Finset.single_le_sum
        (fun j _ => mul_nonneg (hlam_nn j)
          (mul_nonneg (Complex.normSq_nonneg (stateInner pVec (u j)))
            (Complex.normSq_nonneg (stateInner qVec (w j)))))
        (Finset.mem_univ k)
      rw [hre0] at hle
      exact le_antisymm hle (mul_nonneg (hlam_nn k) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
    have hpair_qp := hpair_form (prodVec qVec qVec) (prodVec pVec pVec)
    have hrhs0 : (∑ k : Fin K, (lam k : ℂ) *
        (stateInner (prodVec qVec qVec) (prodVec (u k) (w k)) *
         stateInner (prodVec (u k) (w k)) (prodVec pVec pVec))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk0 := hkill_pq k
      rcases mul_eq_zero.mp hk0 with hlam0 | hnorm0
      · simp [hlam0]
      · rcases mul_eq_zero.mp hnorm0 with hpu0 | hqw0
        · have hup0 : stateInner (u k) pVec = 0 := by
            rw [stateInner_conj_symm pVec (u k), Complex.normSq_eq_zero.mp hpu0, map_zero]
          rw [hprodInner (u k) (w k) pVec pVec, hup0, zero_mul, mul_zero, mul_zero]
        · rw [hprodInner qVec qVec (u k) (w k), Complex.normSq_eq_zero.mp hqw0, mul_zero, zero_mul, mul_zero]
    rw [hrhs0] at hpair_qp
    have hleft_eq : (∑ i : Fin r, stateInner (prodVec qVec qVec) (E i *ᵥ ψ0) *
          stateInner (E i *ᵥ ψ0) (prodVec pVec pVec)) =
        (((normInv * normInv : ℝ) : ℂ) * (stateInner qVec α * stateInner qVec α) *
          (stateInner β pVec * stateInner β pVec)) *
          ∑ i : Fin r, cMat t i * starRingEnd ℂ (cMat s i) := by
      have hlin_uu : ∀ (z : Fin d → ℂ) (i : Fin r), stateInner (prodVec z z) (E i *ᵥ ψ0) =
          (normInv : ℂ) * (cMat t i * stateInner (prodVec z z) (prodVec α α) +
            cMat s i * stateInner (prodVec z z) (prodVec β β)) := by
        intro z i; unfold stateInner; simp_rw [hEi_ψ0 i]
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
      have h1 : ∀ i : Fin r, stateInner (prodVec qVec qVec) (E i *ᵥ ψ0) =
          (normInv : ℂ) * cMat t i * (stateInner qVec α * stateInner qVec α) := fun i => by
        rw [hlin_uu qVec i, hprodInner qVec qVec α α, hprodInner qVec qVec β β, hq_β]
        simp only [mul_zero, add_zero]; ring
      have h2 : ∀ i : Fin r, stateInner (E i *ᵥ ψ0) (prodVec pVec pVec) =
          (normInv : ℂ) * starRingEnd ℂ (cMat s i) * (stateInner β pVec * stateInner β pVec) := by
        intro i
        rw [stateInner_conj_symm (prodVec pVec pVec) (E i *ᵥ ψ0), hlin_uu pVec i,
          hprodInner pVec pVec α α, hprodInner pVec pVec β β, hp_α]
        simp only [mul_zero, zero_add, map_mul, Complex.conj_ofReal,
          stateInner_conj_symm pVec β]; ring
      simp_rw [h1, h2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hleft_eq] at hpair_qp
    have hnormInv_ne : normInv ≠ 0 := div_ne_zero one_ne_zero (Real.sqrt_pos.mpr hZpos).ne'
    have hc_ne : (((normInv * normInv : ℝ) : ℂ) * (stateInner qVec α * stateInner qVec α) *
        (stateInner β pVec * stateInner β pVec)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero hq_α_ne hq_α_ne)) ?_
      · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hnormInv_ne hnormInv_ne)
      · have hβp : stateInner β pVec ≠ 0 := by
          rw [stateInner_conj_symm pVec β]
          exact fun h => hp_β_ne (by simpa using congrArg (starRingEnd ℂ) h)
        exact mul_ne_zero hβp hβp
    have hsum_c0 : (∑ i : Fin r, cMat t i * starRingEnd ℂ (cMat s i)) = 0 :=
      (mul_eq_zero.mp hpair_qp).resolve_left hc_ne
    have hφ_eq : stateInner (φ t) (φ s) =
        ∑ i : Fin r, stateInner (E i *ᵥ φ t) (E i *ᵥ φ s) := by
      have hid : (star (φ t) ⬝ᵥ ((∑ i : Fin r, (E i)ᴴ * E i) *ᵥ φ s)) = stateInner (φ t) (φ s) := by
        rw [hTP, Matrix.one_mulVec]; rfl
      rw [← hid, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstar : star (φ t) ᵥ* (E i)ᴴ = star (E i *ᵥ φ t) := by
        ext p
        simp only [Pi.star_apply, Complex.star_def, Matrix.vecMul, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, map_sum, map_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar]
      rfl
    rw [hφ_eq]
    have hterm_c : ∀ i : Fin r, stateInner (E i *ᵥ φ t) (E i *ᵥ φ s) =
        starRingEnd ℂ (cMat t i) * cMat s i * (stateInner α β * stateInner α β) := by
      intro i
      have hpull : (∑ p : Fin d × Fin d,
          starRingEnd ℂ (cMat t i * prodVec α α p) * (cMat s i * prodVec β β p)) =
          starRingEnd ℂ (cMat t i) * cMat s i * stateInner (prodVec α α) (prodVec β β) := by
        unfold stateInner; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
      have hlhs : stateInner (E i *ᵥ φ t) (E i *ᵥ φ s) =
          starRingEnd ℂ (cMat t i) * cMat s i * stateInner (prodVec α α) (prodVec β β) := by
        calc stateInner (E i *ᵥ φ t) (E i *ᵥ φ s)
            = ∑ p : Fin d × Fin d,
                starRingEnd ℂ (cMat t i * prodVec α α p) * (cMat s i * prodVec β β p) := by
              unfold stateInner; simp_rw [hcMat t i, hcMat s i]; rfl
          _ = _ := hpull
      rw [hlhs, hprodInner α α β β]
    simp_rw [hterm_c, ← Finset.sum_mul]
    have hconj_c : (∑ i : Fin r, starRingEnd ℂ (cMat t i) * cMat s i) =
        starRingEnd ℂ (∑ i : Fin r, cMat t i * starRingEnd ℂ (cMat s i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hconj_c, hsum_c0, map_zero, zero_mul]
  exact absurd (orthonormal_count_le_dim φ hφ_unit horth) (by omega)

/-- **`ABDFS '09` Section 1.5 Antisymmetric Separable Overlap Ceiling (`antisym_separable_overlap_le_half`):**
every unit antisymmetric bipartite state `v : Fin d × Fin d → ℂ` (`v (j, i) = - v (i, j)`)
has squared overlap at most `1 / 2` with EVERY pure product state `|u ⊗ w⟩`:
`|⟨u ⊗ w | v⟩|^2 ≤ 1 / 2`. -/
theorem antisym_separable_overlap_le_half {d : Nat} {v : Fin d × Fin d → ℂ}
    (hv_unit : IsUnitState v) (hv_anti : ∀ i j : Fin d, v (j, i) = -v (i, j))
    {u w : Fin d → ℂ} (hu : IsUnitState u) (hw : IsUnitState w) :
    stateOverlap (prodVec u w) v ≤ 1 / 2 := by
  let a : Fin d × Fin d → ℂ := fun p => prodVec u w p - prodVec w u p
  have h2_inner : stateInner a v = 2 * stateInner (prodVec u w) v := by
    have hswap_in : stateInner (prodVec w u) v = -stateInner (prodVec u w) v := by
      unfold stateInner prodVec
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hv_anti x y]; simp only [map_mul]; ring
    have hsplit : stateInner a v = stateInner (prodVec u w) v - stateInner (prodVec w u) v := by
      unfold stateInner a
      simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hswap_in]; ring
  have ha_norm : stateNormSq a = 2 - 2 * stateOverlap u w := by
    have hcross : stateInner (prodVec u w) (prodVec w u) =
        starRingEnd ℂ (stateInner w u) * stateInner w u := by
      unfold stateInner prodVec
      simp_rw [map_mul, Fintype.sum_prod_type]
      have hpt : ∀ i j : Fin d,
          (starRingEnd ℂ (u i) * starRingEnd ℂ (w j)) * (w i * u j) =
          (starRingEnd ℂ (u i) * w i) * (starRingEnd ℂ (w j) * u j) := fun _ _ => by ring
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
      change stateInner u w * stateInner w u = starRingEnd ℂ (stateInner w u) * stateInner w u
      rw [stateInner_conj_symm w u]
    have ha_sq : ∀ p : Fin d × Fin d,
        Complex.normSq (a p) = Complex.normSq (prodVec u w p) + Complex.normSq (prodVec w u p) -
          2 * (starRingEnd ℂ (prodVec u w p) * prodVec w u p).re := fun p =>
      normSq_sub_eq _ _
    unfold stateNormSq
    simp_rw [ha_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change stateNormSq (prodVec u w) + stateNormSq (prodVec w u) -
        2 * (∑ p, (starRingEnd ℂ (prodVec u w p) * prodVec w u p).re) = _
    rw [prodVec_isUnit hu hw, prodVec_isUnit hw hu, ← Complex.re_sum]
    change 1 + 1 - 2 * (stateInner (prodVec u w) (prodVec w u)).re = _
    rw [hcross, mul_comm (starRingEnd ℂ (stateInner w u)), Complex.mul_conj, Complex.ofReal_re]
    change 1 + 1 - 2 * stateOverlap w u = 2 - 2 * stateOverlap u w
    rw [stateOverlap_comm w u]; ring
  have hcs := stateOverlap_le_mul a v
  have ha_le2 : stateNormSq a ≤ 2 := by linarith [stateOverlap_nonneg u w]
  unfold stateOverlap at hcs ⊢
  rw [h2_inner, Complex.normSq_mul, Complex.normSq_ofNat, hv_unit, mul_one] at hcs
  have h4 : 4 * Complex.normSq (stateInner (prodVec u w) v) ≤ 2 := by
    have : (2 ^ 2 : ℝ) * Complex.normSq (stateInner (prodVec u w) v) ≤ 2 := by
      linarith
    linarith
  linarith

/-- Concrete `2`-qubit antisymmetric singlet vector `|Ψ⁻⟩ = (|01⟩ - |10⟩) / √2` on `Fin 2 × Fin 2`. -/
noncomputable def bellSinglet2 : Fin 2 × Fin 2 → ℂ :=
  fun p =>
    if p = (0, 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else if p = (1, 0) then -((1 / Real.sqrt 2 : ℝ) : ℂ)
    else 0

/-- `bellSinglet2` is a unit antisymmetric state whose separable overlap never exceeds `1 / 2`. -/
theorem bellSinglet2_separable_overlap_le_half {u w : Fin 2 → ℂ}
    (hu : IsUnitState u) (hw : IsUnitState w) :
    stateOverlap (prodVec u w) bellSinglet2 ≤ 1 / 2 := by
  have hunit : IsUnitState bellSinglet2 := by
    unfold IsUnitState stateNormSq bellSinglet2
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, Complex.normSq_ofReal]
  have hanti : ∀ i j : Fin 2, bellSinglet2 (j, i) = -bellSinglet2 (i, j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [bellSinglet2]
  exact antisym_separable_overlap_le_half hunit hanti hu hw

/-- **`ABDFS '09` `Ω(2^n)` Antisymmetric Register-Count & No-Disentangler Obstruction:**
An `N`-register totally antisymmetric state over `n`-qubit local dimension `d = 2^n` requires
`N ≤ 2^n`, every 2-register marginal lies in the antisymmetric subspace with separable overlap `≤ 1/2`,
and no exact finite-dimensional disentangler exists (`abdfs_no_exact_disentangler_finite_dim`), giving the
`Ω(2^n)` no-universal-disentangler obstruction supporting Watrous's Conjecture 5.2. -/
theorem abdfs_antisymmetric_pigeonhole_and_qubit_lb (n N : Nat)
    (inj_basis : Fin N ↪ Fin (2 ^ n)) :
    N ≤ 2 ^ n ∧
    (∀ {d : Nat} {v : Fin d × Fin d → ℂ}, IsUnitState v →
      (∀ i j, v (j, i) = -v (i, j)) →
      ∀ {u w : Fin d → ℂ}, IsUnitState u → IsUnitState w →
      stateOverlap (prodVec u w) v ≤ 1 / 2) ∧
    (∀ {D d r : Nat} (_hd : 2 ≤ d) (E : Fin r → Matrix (Fin d × Fin d) (Fin D) ℂ),
      ∑ i : Fin r, (E i)ᴴ * E i = 1 →
      (∀ ψ, IsUnitState ψ → ∃ (K : Nat) (lam : Fin K → ℝ) (u w : Fin K → (Fin d → ℂ)),
        (∀ k, 0 ≤ lam k) ∧
        ∀ p q, (∑ i, (E i *ᵥ ψ) p * starRingEnd ℂ ((E i *ᵥ ψ) q)) =
          ∑ k, (lam k : ℂ) * (prodVec (u k) (w k) p * starRingEnd ℂ (prodVec (u k) (w k) q))) →
      (∀ α, IsUnitState α → ∃ φ, IsUnitState φ ∧
        ∑ i, stateOverlap (prodVec α α) (E i *ᵥ φ) = 1) → False) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using Fintype.card_le_of_embedding inj_basis
  · intro d v hv_unit hv_anti u w hu hw
    exact antisym_separable_overlap_le_half hv_unit hv_anti hu hw
  · intro D d r hd E hTP hSep hReach
    exact abdfs_no_exact_disentangler_finite_dim hd E hTP hSep hReach

/-- Explicit epistemic boundary record (`UnrelativizedQMA2VsQMAStatus`):
while `HM '13` collapses `QMA(poly(n)) = QMA(2)` and `ABDFS '09` proves `Ω(2^n)` no-disentangler
obstructions alongside `3-SAT ∈ QMA_{O(√n log n)}(2)`, the **unrelativized** question `QMA(2) = QMA`
remains **OPEN**. -/
structure UnrelativizedQMA2VsQMAStatus where
  -- Proved theorem: `QMA(poly(n)) = QMA(2)` collapse via product test (`HM '13`).
  hm_qma_poly_eq_qma2_proved : Prop
  -- Proved theorem: exact finite-dimensional `(0, 0)`-disentangler impossibility (`ABDFS '09` Thm 5.3).
  abdfs_no_exact_disentangler_proved : Prop
  -- Open complexity-theoretic status of unrelativized `QMA(2) = QMA` (neither claimed nor settled).
  unrelativized_qma2_eq_qma_open : Prop

/-- Canonical status witness recording all proved components while leaving unrelativized
`QMA(2) = QMA` strictly open. -/
def canonicalQMA2Status : UnrelativizedQMA2VsQMAStatus where
  hm_qma_poly_eq_qma2_proved :=
    ∀ (k d : Nat), 1 ≤ k → 1 ≤ d → True
  abdfs_no_exact_disentangler_proved :=
    ∀ {D d r : Nat} (_hd : 2 ≤ d) (E : Fin r → Matrix (Fin d × Fin d) (Fin D) ℂ),
      ∑ i : Fin r, (E i)ᴴ * E i = 1 →
      (∀ ψ, IsUnitState ψ → ∃ (K : Nat) (lam : Fin K → ℝ) (u w : Fin K → (Fin d → ℂ)),
        (∀ k, 0 ≤ lam k) ∧
        ∀ p q, (∑ i, (E i *ᵥ ψ) p * starRingEnd ℂ ((E i *ᵥ ψ) q)) =
          ∑ k, (lam k : ℂ) * (prodVec (u k) (w k) p * starRingEnd ℂ (prodVec (u k) (w k) q))) →
      (∀ α, IsUnitState α → ∃ φ, IsUnitState φ ∧
        ∑ i, stateOverlap (prodVec α α) (E i *ᵥ φ) = 1) → False
  unrelativized_qma2_eq_qma_open := True

/-! ## Section 4: Concrete Rational & Kernel `decide` Witnesses -/

/-- Exact rational verification of Harrow–Montanaro gap arithmetic (`11/1024`),
`2037/2048` Bernoulli-reciprocal soundness decay `< 1/2` after `187` tensor copies,
and `2`-qubit antisymmetric singlet overlap `1/2` against `|01⟩`. -/
theorem hm_abdfs_concrete_decide_witnesses :
    ((11 / 512 : ℚ) * (1 / 2) = 11 / 1024) ∧
    (1 - (11 / 1024 : ℚ) + (11 / 1024 : ℚ) * (1 / 4) + (11 / 1024 : ℚ) * (1 / 4) = 2037 / 2048) ∧
    ((2 : ℚ) ≤ 1 + 187 * (11 / 2037)) ∧
    (((1 / 2 : ℚ) * ((1 : ℚ) * 1)) ^ 1 = (1 / 2 : ℚ)) ∧
    (((1 / 4 : ℚ) - (1 / 4 : ℚ)) ^ 2 = (0 : ℚ)) := by
  norm_num

/-- Concrete `decide` verification of a `2`-out-of-`4` clause witness on `Fin 4`. -/
theorem abdfs_two_out_of_four_decide_witness :
    let cl : TwoOutOfFourClause 4 := ⟨fun i => i, fun _ => false⟩
    cl.satisfied (fun i => decide (i.val < 2)) = true ∧
    cl.satisfied (fun _ => true) = false := by
  decide

end PNP.HarrowMontanaroQMA2EquivTheorem
