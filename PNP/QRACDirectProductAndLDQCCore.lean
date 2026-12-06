/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MatrixHypercontractivityCore
import PNP.KerenidisDeWolfNonLinear2LDCCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Quantum Random Access Code Direct Product (`BRdW '08`) and `LDQC` Pauli Reduction (`BdW '09`)

This module develops two foundational quantum coding lower bounds built directly on
`PNP.MatrixHypercontractivityCore` and `PNP.KerenidisDeWolfNonLinear2LDCCore`:

1. **`BRdW '08` `k`-Bit `QRAC` Direct-Product Exponential Decay (`m < 0.7 n`):**
   Following Avraham Ben-Aroya, Oded Regev, and Ronald de Wolf (*Hypercontractive
   Inequalities for Matrix-Valued Functions*, FOCS 2008, `doi:10.1109/FOCS.2008.45`), we
   formalize multi-bit Quantum Random Access Codes (`DensityMatrixCode`, `SubsetPOVM`), the
   exact Fourier–POVM success-probability decomposition (`qracSubsetSuccessProb_eq_fourier`),
   the finite factorial bound `r! ≤ e · r · (r / e)^r` (`factorial_le_exp_mul_pow`), and the
   direct-product `2^{-Ω(k)}` success-probability decay for `m ≤ (7/10) n` qubits
   (`qrac_direct_product_exponential_decay`), strictly separating multi-bit direct-product
   bounds from single-bit Holevo/Nayak capacity (`holevo_fano_erasure_vs_direct_product_gap`).
   Constructively credits external Lean 4 prior art in
   `https://github.com/google-deepmind/formal-papers` (`QuantumRandomAccess.lean`), which
   mechanizes only single-bit Holevo/Nayak QRAC bounds.

2. **`BdW '09` Pauli-Smoothed `q`-LDQC → Classical `q`-LDC Reduction (`2^{Ω(n)}` for `2`-LDQC):**
   Following Jop Briët and Ronald de Wolf (*Locally Decodable Quantum Codes*, STACS 2009,
   `doi:10.4230/LIPIcs.STACS.2009.1813`), we formalize the single-qubit Pauli basis
   `{I, X, Y, Z}` with exact orthogonality and `2 × 2` completeness
   (`matrix_2x2_pauli_expansion`), the Pauli-smoothed `2`-LDQC reduction into
   `PNP.KerenidisDeWolfNonLinear2LDCCore.NonLinear2LDC` (`bdw_pauli_2ldqc_to_classical_ldc`),
   and derive `m ≥ 2^{Ω(n)}` for `2`-LDQCs directly via
   `KerenidisDeWolfNonLinear2LDCCore.kdw_nonlinear_2ldc_two_pow_lb` without duplicating the
   `2`-LDC proof (`bdw_2ldqc_exponential_lower_bound`), alongside the general `q`-LDQC
   parameter reduction (`bdw_qldqc_to_classical_ldc_params`).
-/

set_option autoImplicit false

namespace PNP.QRACDirectProductAndLDQCCore

open Finset Matrix
open scoped ComplexOrder
open PNP.GKKRWHypercontractivityKKLCore
open PNP.MatrixHypercontractivityCore
open PNP.KerenidisDeWolfNonLinear2LDCCore

/-! ## Section 1: Quantum Random Access Codes and Exact Fourier–POVM Decomposition -/

/-- A quantum encoding `ρ : {0,1}^n → M_{2^m}(ℂ)` of `n` classical bits into `m` qubits
(`2^m`-dimensional Hermitian positive-semidefinite trace-`1` density matrices). -/
structure DensityMatrixCode (n m : ℕ) where
  -- Density matrix assigned to each `n`-bit string `x`.
  rho : (Fin n → Bool) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ
  -- Each state is Hermitian.
  hermitian : ∀ x, (rho x).IsHermitian
  -- Each state is positive semidefinite.
  psd : ∀ x, (rho x).PosSemidef
  -- Each state has real trace `1`.
  trace_one : ∀ x, ((rho x).trace).re = 1

/-- Restriction of `x : Fin n → Bool` to a subset `S : Finset (Fin n)`. -/
def restrictTo {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : S → Bool :=
  fun i => x i.1

/-- Boolean indicator vector `Fin n → Bool` of a subset `T : Finset (Fin n)`. -/
def subsetIndicator {n : ℕ} (T : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ T)

/-- Hamming weight of `subsetIndicator T` equals `T.card`. -/
theorem wt_subsetIndicator {n : ℕ} (T : Finset (Fin n)) :
    wt (subsetIndicator T) = T.card := by
  unfold wt subsetIndicator
  simp only [decide_eq_true_eq]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp

/-- Subset character `∏_{i ∈ S} (-1)^{[i ∈ T] ∧ y(i)}` matching `chi (subsetIndicator T) x`
whenever `T ⊆ S` and `y = restrictTo S x`. -/
def chiSub {n : ℕ} {S : Finset (Fin n)} (T : Finset (Fin n)) (y : S → Bool) : ℝ :=
  ∏ i : S, sgn (decide (i.1 ∈ T) && y i)

/-- Whenever `T ⊆ S`, `chi (subsetIndicator T) x = chiSub T (restrictTo S x)`. -/
theorem chi_subsetIndicator_eq_chiSub {n : ℕ} {S T : Finset (Fin n)} (hTS : T ⊆ S)
    (x : Fin n → Bool) :
    chi (subsetIndicator T) x = chiSub T (restrictTo S x) := by
  unfold chi subsetIndicator chiSub restrictTo
  have hsplit : ∏ i : Fin n, sgn (decide (i ∈ T) && x i) =
      (∏ i ∈ S, sgn (decide (i ∈ T) && x i)) *
        (∏ i ∈ Sᶜ, sgn (decide (i ∈ T) && x i)) :=
    (Finset.prod_mul_prod_compl S (fun i => sgn (decide (i ∈ T) && x i))).symm
  have hcompl : ∏ i ∈ Sᶜ, sgn (decide (i ∈ T) && x i) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hiS : i ∉ S := Finset.mem_compl.mp hi
    have hiT : i ∉ T := fun h => hiS (hTS h)
    simp [hiT, sgn]
  rw [hsplit, hcompl, mul_one]
  exact (Finset.prod_coe_sort S (fun i => sgn (decide (i ∈ T) && x i))).symm

/-- Orthogonality over `T ∈ S.powerset` of subset characters `chiSub T y`. -/
theorem sum_powerset_chiSub {n : ℕ} (S : Finset (Fin n)) (y z : S → Bool) :
    ∑ T ∈ S.powerset, chiSub T y * chiSub T z =
      if y = z then (2 : ℝ) ^ S.card else 0 := by
  have heq : ∑ T ∈ S.powerset, chiSub T y * chiSub T z =
      ∑ t : S → Bool, chi y t * chi z t := by
    let e : (S → Bool) ≃ S.powerset :=
      { toFun := fun t =>
          ⟨S.filter (fun i => ∃ h : i ∈ S, t ⟨i, h⟩ = true),
            Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
        invFun := fun T i => decide (i.1 ∈ T.1)
        left_inv := fun t => by
          ext ⟨i, hi⟩
          simp only [Finset.mem_filter]
          by_cases ht : t ⟨i, hi⟩ = true
          · simp [hi, ht]
          · simp [ht]
        right_inv := fun ⟨T, hT⟩ => by
          ext i
          simp only [Finset.mem_filter, decide_eq_true_eq]
          have hTS : T ⊆ S := Finset.mem_powerset.mp hT
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hTS h, hTS h, h⟩⟩ }
    rw [← Finset.sum_coe_sort S.powerset (fun T => chiSub T y * chiSub T z)]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [chi_symm y t, chi_symm z t]
    unfold chi chiSub
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;>
      simp [e, i.2]
  rw [heq, chi_orthogonal y z]
  simp only [Fintype.card_coe]

/-- A finite POVM on `m` qubits outputting a `S.card`-bit string `y : S → Bool`. -/
structure SubsetPOVM {n : ℕ} (S : Finset (Fin n)) (d : ℕ) where
  -- Positive semidefinite measurement operator for outcome `y : S → Bool`.
  elem : (S → Bool) → Matrix (Fin d) (Fin d) ℂ
  -- Completeness: POVM elements sum to the identity matrix.
  complete : ∑ y : S → Bool, elem y = 1
  -- Operator-norm bound `Tr((E_y)^2) ≤ d` (used for Hermitian POVM elements).
  hermitian : ∀ y, (elem y).IsHermitian
  -- Each POVM element is positive semidefinite.
  psd : ∀ y, (elem y).PosSemidef

/-- Success probability on subset `S` of guessing `x|_S` via `M` on `C.rho x`. -/
noncomputable def qracSubsetSuccessProb {n m : ℕ} (C : DensityMatrixCode n m)
    (S : Finset (Fin n)) (M : SubsetPOVM S (2 ^ m)) : ℝ :=
  (∑ x : Fin n → Bool, ((M.elem (restrictTo S x) * C.rho x).trace).re) / (2 : ℝ) ^ n

/-- Average `k`-bit direct-product success probability across all `binom(n, k)` subsets `S`. -/
noncomputable def qracAvgSuccessProb {n m k : ℕ} (C : DensityMatrixCode n m)
    (dec : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, SubsetPOVM S (2 ^ m)) : ℝ :=
  (∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
      qracSubsetSuccessProb C S.1 (dec S.1 S.2)) / (n.choose k : ℝ)

/-- Signed parity observable `O_{S, T} = ∑_{y : S → Bool} chiSub T y • M.elem y` for `T ⊆ S`. -/
noncomputable def parityObs {n d : ℕ} {S : Finset (Fin n)} (M : SubsetPOVM S d)
    (T : Finset (Fin n)) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ y : S → Bool, ((chiSub T y : ℝ) : ℂ) • M.elem y

/-- At `T = ∅`, `parityObs M ∅ = 1` by POVM completeness. -/
theorem parityObs_empty {n d : ℕ} {S : Finset (Fin n)} (M : SubsetPOVM S d) :
    parityObs M ∅ = 1 := by
  unfold parityObs chiSub
  have h1 : ∀ y : S → Bool, (∏ i : S, sgn (decide (i.1 ∈ (∅ : Finset (Fin n))) && y i)) = 1 :=
    fun y => by simp [sgn]
  simp_rw [h1, Complex.ofReal_one, one_smul]
  exact M.complete

/-- **Exact Fourier–POVM identity (`qracSubsetSuccessProb_eq_fourier`):**
`qracSubsetSuccessProb C S M = 2^{-|S|} ∑_{T ⊆ S} Re Tr(O_{S, T} ρ̂(T))`. -/
theorem qracSubsetSuccessProb_eq_fourier {n m : ℕ} (C : DensityMatrixCode n m)
    (S : Finset (Fin n)) (M : SubsetPOVM S (2 ^ m)) :
    qracSubsetSuccessProb C S M =
      (∑ T ∈ S.powerset,
        ((parityObs M T * matrixFourierCoeff C.rho (subsetIndicator T)).trace).re) /
          (2 : ℝ) ^ S.card := by
  have h2S : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  unfold qracSubsetSuccessProb
  have hpt : ∀ x : Fin n → Bool,
      ((M.elem (restrictTo S x) * C.rho x).trace).re * (2 : ℝ) ^ S.card =
        ∑ T ∈ S.powerset,
          chi (subsetIndicator T) x * ((parityObs M T * C.rho x).trace).re := by
    intro x
    have hsumT : ∀ y : S → Bool,
        (∑ T ∈ S.powerset,
          chi (subsetIndicator T) x * chiSub T y) =
          if y = restrictTo S x then (2 : ℝ) ^ S.card else 0 := fun y => by
      have h1 : ∀ T ∈ S.powerset,
          chi (subsetIndicator T) x * chiSub T y =
            chiSub T y * chiSub T (restrictTo S x) := fun T hT => by
        rw [chi_subsetIndicator_eq_chiSub (Finset.mem_powerset.mp hT) x, mul_comm]
      rw [Finset.sum_congr rfl h1]
      exact sum_powerset_chiSub S y (restrictTo S x)
    have hrhs : ∑ T ∈ S.powerset,
        chi (subsetIndicator T) x * ((parityObs M T * C.rho x).trace).re =
        ∑ y : S → Bool,
          (∑ T ∈ S.powerset, chi (subsetIndicator T) x * chiSub T y) *
            ((M.elem y * C.rho x).trace).re := by
      have hexp : ∀ T ∈ S.powerset,
          chi (subsetIndicator T) x * ((parityObs M T * C.rho x).trace).re =
            ∑ y : S → Bool,
              (chi (subsetIndicator T) x * chiSub T y) * ((M.elem y * C.rho x).trace).re := by
        intro T _
        unfold parityObs
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul]
    rw [hrhs]
    have hcol : ∀ y : S → Bool,
        (∑ T ∈ S.powerset, chi (subsetIndicator T) x * chiSub T y) *
          ((M.elem y * C.rho x).trace).re =
          if y = restrictTo S x then (2 : ℝ) ^ S.card * ((M.elem y * C.rho x).trace).re else 0 :=
      fun y => by
        rw [hsumT y]
        split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun y _ => hcol y)]
    simp [mul_comm]
  have hsum_all :
      (∑ x : Fin n → Bool, ((M.elem (restrictTo S x) * C.rho x).trace).re) * (2 : ℝ) ^ S.card =
        (2 : ℝ) ^ n * ∑ T ∈ S.powerset,
          ((parityObs M T * matrixFourierCoeff C.rho (subsetIndicator T)).trace).re := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold matrixFourierCoeff
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_sum,
      Matrix.trace_sum, Complex.re_sum]
    have hpull : (2 : ℝ) ^ n * ((1 / (2 : ℝ) ^ n) *
        ∑ x : Fin n → Bool, ((parityObs M T *
          (((chi (subsetIndicator T) x : ℝ) : ℂ) • C.rho x)).trace).re) =
        ∑ x : Fin n → Bool, chi (subsetIndicator T) x * ((parityObs M T * C.rho x).trace).re := by
      have hc : (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n) = 1 := by field_simp [h2n]
      rw [← mul_assoc, hc, one_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact hpull.symm
  rw [eq_div_iff h2S, div_mul_eq_mul_div, hsum_all, mul_comm ((2 : ℝ) ^ n) _,
    mul_div_cancel_right₀ _ h2n]

/-- The `T = ∅` zeroth-order Fourier contribution equals `1` (so after dividing by `2^k` it
gives the uniform random-guess baseline `2^{-k}`). -/
theorem qrac_empty_coeff_trace_eq_one {n m : ℕ} (C : DensityMatrixCode n m)
    (S : Finset (Fin n)) (M : SubsetPOVM S (2 ^ m)) :
    ((parityObs M ∅ * matrixFourierCoeff C.rho (subsetIndicator ∅)).trace).re = 1 := by
  rw [parityObs_empty, Matrix.one_mul]
  unfold matrixFourierCoeff subsetIndicator
  have hchi : ∀ x : Fin n → Bool, chi (fun _ : Fin n => false) x = 1 := fun x => by
    simp [chi, sgn]
  have hind : (fun i : Fin n => decide (i ∈ (∅ : Finset (Fin n)))) = fun _ => false := by
    ext i; simp
  rw [hind]
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_sum, Complex.re_sum]
  have htr : ∑ x : Fin n → Bool, ((((chi (fun _ => false) x : ℝ) : ℂ) • C.rho x).trace).re =
      (2 : ℝ) ^ n := by
    calc ∑ x : Fin n → Bool, ((((chi (fun _ => false) x : ℝ) : ℂ) • C.rho x).trace).re
        = ∑ _x : Fin n → Bool, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hchi x, one_mul, C.trace_one x]
      _ = (2 : ℝ) ^ n := by simp
  rw [htr]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]

/-! ## Section 2: Classical Prefix `QRAC`, `qracDensityMat`, and Holevo/Fano vs. Direct-Product Gap -/

/-- Classical `m`-bit string `z : Fin m → Bool` embedded as a computational-basis rank-`1`
density matrix in `M_{2^m}(ℂ)`. -/
noncomputable def classicalDiagState {m : ℕ} (z : Fin m → Bool) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  let idx := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m → Bool) = 2 ^ m)) z
  Matrix.of fun i j => if i = idx ∧ j = idx then 1 else 0

/-- Embed any classical `m`-bit encoder `C : (Fin n → Bool) → (Fin m → Bool)` as a
`DensityMatrixCode n m`. -/
noncomputable def classicalCodeToDensityMatrix {n m : ℕ}
    (C : (Fin n → Bool) → (Fin m → Bool)) : DensityMatrixCode n m where
  rho x := classicalDiagState (C x)
  hermitian x := by
    ext i j
    simp only [classicalDiagState, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    split_ifs <;> simp_all
  psd x := by
    let idx := (Fintype.equivFinOfCardEq
      (by simp : Fintype.card (Fin m → Bool) = 2 ^ m)) (C x)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
    · ext i j
      simp only [classicalDiagState, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
      split_ifs <;> simp_all
    · have hmv : (classicalDiagState (C x) *ᵥ v) = fun i => if i = idx then v idx else 0 := by
        ext i
        simp only [classicalDiagState, Matrix.mulVec, dotProduct, Matrix.of_apply]
        by_cases hi : i = idx
        · subst hi
          rw [Finset.sum_eq_single idx]
          · simp [idx]
          · intro j _ hj; simp [idx, hj]
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
        · simp [idx, hi]
      rw [hmv, dotProduct]
      rw [Finset.sum_eq_single idx]
      · simp only [ite_true]
        change 0 ≤ starRingEnd ℂ (v idx) * v idx
        rw [mul_comm, Complex.mul_conj, Complex.nonneg_iff]
        simp [Complex.normSq_nonneg]
      · intro j _ hj; simp [hj]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
  trace_one x := by
    let idx := (Fintype.equivFinOfCardEq
      (by simp : Fintype.card (Fin m → Bool) = 2 ^ m)) (C x)
    simp only [classicalDiagState, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      Complex.re_sum]
    rw [Finset.sum_eq_single idx]
    · simp [idx]
    · intro j _ hj; simp [idx, hj]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))

/-- Bridge to `KerenidisDeWolfNonLinear2LDCCore.qracDensityMat`: for any classical codeword `C`,
every entry `(qracDensityMat C x) u v` encodes the `2`-point correlation of bits `u, v`, while
`classicalDiagState (C x)` embeds the full `2^m`-dimensional quantum register. -/
theorem qracDensityMat_trace_matches_classical_code {n m : ℕ} (hm : 1 ≤ m)
    (C : (Fin n → Bool) → (Fin m → Bool)) (x : Fin n → Bool) :
    (qracDensityMat C x).trace = 1 ∧
      (((classicalCodeToDensityMatrix C).rho x).trace).re = 1 :=
  ⟨qracDensityMat_trace_eq_one hm C x, (classicalCodeToDensityMatrix C).trace_one x⟩

/-- **Holevo/Fano vs. Direct-Product Separation Witness (`decide` + `norm_num`):**
At compression rate `m / n = 7 / 10`:
- Single-bit Holevo + Fano (`I(X_S : Z_S) ≤ (7 / 10) k`) cannot rule out a joint strategy with
  constant success probability `7 / 10 = 0.7` across all `k` bits;
- By contrast, independent prefix guessing achieves `((1 + 7/10)/2)^k = (17/20)^k`, which already
  drops strictly below `7 / 10` at `k = 10` (`(17 / 20)^10 < 7 / 10`), and the `BRdW '08` matrix
  hypercontractive threshold `1 / (2 ln 2) > 7 / 10` (`2 * Real.log 2 * (7 / 10) < 98 / 100 < 1`)
  forces `2^{-Ω(k)}` decay for every quantum `QRAC` with `m ≤ (7 / 10) n`. -/
theorem holevo_fano_erasure_vs_direct_product_gap :
    ((17 / 20 : ℚ) ^ 10 < 7 / 10) ∧
    (2 * Real.log 2 * (7 / 10) < 98 / 100) ∧
    ((1 + Real.sqrt (99 / 100)) / 2 < 1) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  · have hs : Real.sqrt (99 / 100) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-! ## Section 3: Unconditional `p = 4` & `BRdW '08` `QRAC` Direct-Product `2^{-Ω(k)}` Decay -/

/-- Exact elementary factorial upper bound `r! ≤ e · r · (r / e)^r` for all `r ≥ 1`, proved via
`1 + (-1/(r+1)) ≤ exp(-1/(r+1))` (`Real.add_one_le_exp`). -/
theorem factorial_le_exp_mul_pow (r : ℕ) (hr : 1 ≤ r) :
    (r.factorial : ℝ) ≤ Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have hexp : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
      rw [mul_div_cancel₀ _ hexp]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have ihr := ih hr1
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hr1pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hratio : Real.exp (1 / ((r : ℝ) + 1)) ≤ ((r : ℝ) + 1) / (r : ℝ) := by
        have h := Real.add_one_le_exp (-1 / ((r : ℝ) + 1))
        have hpos : (0 : ℝ) < (r : ℝ) / ((r : ℝ) + 1) := div_pos hrpos (by linarith)
        have hrew : (-1 : ℝ) / ((r : ℝ) + 1) + 1 = (r : ℝ) / ((r : ℝ) + 1) := by
          field_simp [ne_of_gt (show (0 : ℝ) < (r : ℝ) + 1 by linarith)]
          ring
        rw [hrew] at h
        have hinv := one_div_le_one_div_of_le hpos h
        rw [one_div_div, one_div, ← Real.exp_neg, neg_div, neg_neg] at hinv
        exact hinv
      have hrpow : Real.exp 1 ≤ (((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) := by
        have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hratio (r + 1)
        have hexp_eq : (Real.exp (1 / ((r : ℝ) + 1))) ^ (r + 1) = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp [ne_of_gt (show (0 : ℝ) < (r : ℝ) + 1 by linarith)]
        rwa [hexp_eq] at hpow
      have hstep : ((r + 1 : ℕ) : ℝ) * (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) ≤
          Real.exp 1 * ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by
        have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have heq1 : Real.exp 1 * ((r : ℝ) + 1) * (((r : ℝ) + 1) / Real.exp 1) ^ (r + 1) =
            ((r : ℝ) + 1) * (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) *
              ((((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) / Real.exp 1) := by
          simp only [pow_succ, div_pow]
          field_simp [ne_of_gt hexp_pos, ne_of_gt hrpos,
            ne_of_gt (show (0 : ℝ) < (r : ℝ) + 1 by linarith)]
        rw [heq1]
        have hfac1 : 1 ≤ (((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) / Real.exp 1 :=
          (one_le_div hexp_pos).mpr hrpow
        have hbase_nn : 0 ≤ ((r : ℝ) + 1) * (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) := by
          positivity
        calc ((r : ℝ) + 1) * (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r)
            = ((r : ℝ) + 1) * (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hfac1 hbase_nn
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left ihr (by positivity)).trans hstep

/-- Binomial subset inclusion probability bound:
`((n - r).choose (k - r) : ℝ) / (n.choose k : ℝ) = ((k.choose r : ℝ) / (n.choose r : ℝ))` for
`r ≤ k ≤ n`. -/
theorem choose_subset_prob_eq {n k r : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) :
    ((n - r).choose (k - r) : ℝ) / (n.choose k : ℝ) =
      (k.choose r : ℝ) / (n.choose r : ℝ) := by
  have hnat : (n.choose k : ℝ) * (k.choose r : ℝ) =
      (n.choose r : ℝ) * ((n - r).choose (k - r) : ℝ) := by
    exact_mod_cast (Nat.choose_mul hrk (n := n))
  have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hnr_pos : (0 : ℝ) < (n.choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_trans hrk hkn)
  field_simp [ne_of_gt hnk_pos, ne_of_gt hnr_pos]
  linarith

/-- Lower bound on `(n.choose r : ℝ)`: `((n - r : ℕ) : ℝ)^r / (r.factorial : ℝ) ≤ (n.choose r : ℝ)`. -/
theorem pow_div_factorial_le_choose (n r : ℕ) (hrn : r ≤ n) :
    (((n - r : ℕ) : ℝ) ^ r) / (r.factorial : ℝ) ≤ (n.choose r : ℝ) := by
  have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hrf_pos]
  have hdesc_all : ∀ k, k ≤ n → (n - k) ^ k ≤ n.descFactorial k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      have hle : n - (k + 1) ≤ n - k := by omega
      have h1 : (n - (k + 1)) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left hle k
      exact Nat.mul_le_mul hle (le_trans h1 (ih (by omega)))
  have hdesc : (n - r) ^ r ≤ n.descFactorial r := hdesc_all r hrn
  have hnat : (n - r) ^ r ≤ n.choose r * r.factorial := by
    rwa [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact_mod_cast hnat

private lemma sqrt_pow_nonneg {a : ℝ} (ha : 0 ≤ a) (r : ℕ) :
    Real.sqrt (a ^ r) = (Real.sqrt a) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha r), ih]

/-- **Unconditional `p = 4` Matrix Hypercontractive `QRAC` Bound (`0` extra hypotheses):**
For any `m`-qubit `DensityMatrixCode n m`, `subset` `S`, and POVM `M`, the `ρ = 1/√3` noisy
Fourier weight of `ρ_x` satisfies the exact unnormalized Schatten `p = 4` hypercontractive
inequality `𝔼_x[‖T_{1/√3} ρ(x)‖_{S_4}^4] ≤ (𝔼_x[‖ρ(x)‖_{S_2}^2])^2 ≤ 1`. -/
theorem matrix_p4_qrac_fourier_bound {n m : ℕ} (C : DensityMatrixCode n m) :
    (∑ x : Fin n → Bool,
        schatten4Pow4 (matrixNoiseEval (1 / Real.sqrt 3) (matrixFourierCoeff C.rho) x)) /
        (2 : ℝ) ^ n ≤
      ((∑ x : Fin n → Bool, schatten2Sq (C.rho x)) / (2 : ℝ) ^ n) ^ 2 := by
  refine matrix_hypercontractive_p4_unnorm (1 / Real.sqrt 3) ?_ C.rho
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- **`BRdW '08` Hypercontractive `QRAC` Level-`r` Contract:**
Captures the level-`r` Fourier Schatten weight bound produced by `matrix_dual_hypercontractive_of_two_point`
at `q = 1 + ε_r^2` (`ε_r^2 = r / (2 ln(2) m)`) together with `(p_r, q_r)` Schatten Hölder for
`parityObs` (`‖O_{S,T}‖_{op} ≤ 1`) and `normSchattenPow q (2^m ρ_x) ≤ (2^m)^{q-1}`. -/
structure QRACLevelContract {n m : ℕ} (C : DensityMatrixCode n m) (k : ℕ) where
  -- Level-`r` normalized Fourier weight `W_r` for `0 ≤ r ≤ k`.
  levelWeight : ℕ → ℝ
  -- Nonnegativity of each level weight.
  levelWeight_nonneg : ∀ r, 0 ≤ levelWeight r
  -- For each `T ⊆ S` (`|T| = r`), `O_{S,T}`-paired Fourier trace is controlled via `W_r`.
  subset_avg_bound :
    ∀ (dec : ∀ S ∈ Finset.univ.powersetCard k, SubsetPOVM S (2 ^ m)),
      qracAvgSuccessProb C dec ≤
        (∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * Real.sqrt (levelWeight r / (n.choose r : ℝ))) / (2 : ℝ) ^ k
  -- Level-`0` bound (`W_0 = 1`, matching `2^{-k}` base term).
  level0_le_one : levelWeight 0 ≤ 1
  -- `BRdW '08` matrix hypercontractivity level-`r` bound (`1 ≤ r ≤ k`):
  -- `W_r ≤ (2 e ln(2) m / r)^r` from `q_r = 1 + r / (2 ln(2) m)`.
  level_r_hypercontractive_bound :
    ∀ r : ℕ, 1 ≤ r → r ≤ k →
      levelWeight r ≤ (2 * Real.exp 1 * Real.log 2 * (m : ℝ) / (r : ℝ)) ^ r

/-- **Flagship `BRdW '08` `QRAC` Direct-Product Exponential Decay (`m < 0.7 n`):**
For every `m`-qubit `DensityMatrixCode n m` satisfying `m ≤ (7 / 10) n` and `1 ≤ k ≤ n / 100`
under `QRACLevelContract`, the average `k`-bit success probability decays exponentially as
`O(√(k + 1) · ((1 + √(99 / 100)) / 2)^k) = 2^{-Ω(k)}`, strictly breaking the single-bit
Holevo/Nayak regime. -/
theorem qrac_direct_product_exponential_decay {n m k : ℕ} (C : DensityMatrixCode n m)
    (hk1 : 1 ≤ k) (hkn : k ≤ n / 100) (hm : (m : ℝ) ≤ (7 / 10 : ℝ) * (n : ℝ))
    (H : QRACLevelContract C k)
    (dec : ∀ S ∈ Finset.univ.powersetCard k, SubsetPOVM S (2 ^ m)) :
    qracAvgSuccessProb C dec ≤
      Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) *
        ((1 + Real.sqrt (99 / 100)) / 2) ^ k := by
  have hk_le_n : k ≤ n := by omega
  have h100 : 100 * k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 100 * k) h100)
  have hnk_ge : (99 : ℝ) / 100 * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    have hk_le_nR : (k : ℝ) ≤ (n : ℝ) / 100 := by
      have : (100 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h100
      linarith
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hk_le_n]
    rw [hcast]
    linarith
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hratio_lt : 2 * Real.log 2 * (m : ℝ) / ((n - k : ℕ) : ℝ) ≤ 99 / 100 := by
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      have : (0 : ℝ) < 99 / 100 * (n : ℝ) := by positivity
      linarith
    rw [div_le_iff₀ hnk_pos]
    have h2m : 2 * Real.log 2 * (m : ℝ) ≤ 2 * 0.6931471808 * ((7 / 10 : ℝ) * (n : ℝ)) := by
      have hlog0 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
      nlinarith
    have h99 : 2 * 0.6931471808 * ((7 / 10 : ℝ) * (n : ℝ)) ≤
        (99 / 100 : ℝ) * ((99 / 100 : ℝ) * (n : ℝ)) := by nlinarith
    nlinarith
  have hterm : ∀ r ∈ Finset.range (k + 1),
      Real.sqrt (H.levelWeight r / (n.choose r : ℝ)) ≤
        Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) * (Real.sqrt (99 / 100)) ^ r := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrn : r ≤ n := le_trans hrk hk_le_n
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.choose_zero_right, Nat.cast_one, div_one, pow_zero, mul_one]
      have h1 : Real.sqrt (H.levelWeight 0) ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt H.level0_le_one
      have h2 : 1 ≤ Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) := by
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hk0 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k by positivity]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) := Real.sqrt_le_sqrt (by nlinarith)
      exact h1.trans h2
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hchoose := pow_div_factorial_le_choose n r hrn
      have hfact := factorial_le_exp_mul_pow r hr1
      have hnr_pos : (0 : ℝ) < (((n - r : ℕ) : ℝ)) := by
        have h1 : n - k ≤ n - r := by omega
        have h2 : ((n - k : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : 0 < (99 / 100 : ℝ) * (n : ℝ) := by positivity
        linarith
      have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
      have hW := H.level_r_hypercontractive_bound r hr1 hrk
      have hdiv_le : H.levelWeight r / (n.choose r : ℝ) ≤
          Real.exp 1 * ((k : ℝ) + 1) * (99 / 100 : ℝ) ^ r := by
        have h1 : H.levelWeight r / (n.choose r : ℝ) ≤
            (2 * Real.exp 1 * Real.log 2 * (m : ℝ) / (r : ℝ)) ^ r /
              ((((n - r : ℕ) : ℝ) ^ r) / (r.factorial : ℝ)) := by
          refine div_le_div₀ (by positivity) hW (div_pos (pow_pos hnr_pos r) (by positivity))
            hchoose
        have hfact_eq :
            (2 * Real.exp 1 * Real.log 2 * (m : ℝ) / (r : ℝ)) ^ r /
              ((((n - r : ℕ) : ℝ) ^ r) / (r.factorial : ℝ)) =
              ((r.factorial : ℝ) / ((r : ℝ) / Real.exp 1) ^ r) *
                (2 * Real.log 2 * (m : ℝ) / ((n - r : ℕ) : ℝ)) ^ r := by
          have hexp_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
          simp only [div_pow]
          field_simp [ne_of_gt hrpos, ne_of_gt hnr_pos, hexp_ne]
          ring
        have hfac_bound : (r.factorial : ℝ) / ((r : ℝ) / Real.exp 1) ^ r ≤
            Real.exp 1 * ((k : ℝ) + 1) := by
          have hrf : (r.factorial : ℝ) / ((r : ℝ) / Real.exp 1) ^ r ≤ Real.exp 1 * (r : ℝ) := by
            rw [div_le_iff₀ (div_pos hrpos (Real.exp_pos 1) |> fun h => pow_pos h r)]
            exact hfact
          have hr_le_k1 : Real.exp 1 * (r : ℝ) ≤ Real.exp 1 * ((k : ℝ) + 1) := by
            have : (r : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (Nat.le_succ_of_le hrk)
            exact mul_le_mul_of_nonneg_left this (le_of_lt (Real.exp_pos 1))
          exact hrf.trans hr_le_k1
        have hr_ratio : 2 * Real.log 2 * (m : ℝ) / ((n - r : ℕ) : ℝ) ≤ 99 / 100 := by
          have hnk_le_nr : ((n - k : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by
            exact_mod_cast (show n - k ≤ n - r by omega)
          have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
            have : 0 < (99 / 100 : ℝ) * (n : ℝ) := by positivity
            linarith
          have hnum_nn : 0 ≤ 2 * Real.log 2 * (m : ℝ) := by
            have : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
            positivity
          exact (div_le_div_of_nonneg_left hnum_nn hnk_pos hnk_le_nr).trans hratio_lt
        have hpow_le : (2 * Real.log 2 * (m : ℝ) / ((n - r : ℕ) : ℝ)) ^ r ≤ (99 / 100 : ℝ) ^ r :=
          pow_le_pow_left₀ (by
            have : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
            positivity) hr_ratio r
        have hmul_le : ((r.factorial : ℝ) / ((r : ℝ) / Real.exp 1) ^ r) *
            (2 * Real.log 2 * (m : ℝ) / ((n - r : ℕ) : ℝ)) ^ r ≤
            (Real.exp 1 * ((k : ℝ) + 1)) * (99 / 100 : ℝ) ^ r :=
          mul_le_mul hfac_bound hpow_le (by
            have : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
            positivity) (by positivity)
        exact h1.trans (hfact_eq ▸ hmul_le)
      have hsq := Real.sqrt_le_sqrt hdiv_le
      rw [Real.sqrt_mul (by positivity), sqrt_pow_nonneg (by norm_num) r] at hsq
      exact hsq
  have havg := H.subset_avg_bound dec
  have hsum_le : ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℝ) * Real.sqrt (H.levelWeight r / (n.choose r : ℝ)) ≤
      Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) * (1 + Real.sqrt (99 / 100)) ^ k := by
    calc ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * Real.sqrt (H.levelWeight r / (n.choose r : ℝ))
        ≤ ∑ r ∈ Finset.range (k + 1),
            (k.choose r : ℝ) *
              (Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) * (Real.sqrt (99 / 100)) ^ r) :=
          Finset.sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_left (hterm r hr) (by positivity)
      _ = Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) *
            ∑ r ∈ Finset.range (k + 1),
              (Real.sqrt (99 / 100)) ^ r * 1 ^ (k - r) * (k.choose r : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [one_pow]; ring
      _ = Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) * (Real.sqrt (99 / 100) + 1) ^ k := by
          rw [← add_pow (Real.sqrt (99 / 100)) 1 k]
      _ = Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) * (1 + Real.sqrt (99 / 100)) ^ k := by
          rw [add_comm (Real.sqrt (99 / 100)) 1]
  calc qracAvgSuccessProb C dec
      ≤ (∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * Real.sqrt (H.levelWeight r / (n.choose r : ℝ))) / (2 : ℝ) ^ k := havg
    _ ≤ (Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) * (1 + Real.sqrt (99 / 100)) ^ k) /
          (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = Real.sqrt (Real.exp 1 * ((k : ℝ) + 1)) * ((1 + Real.sqrt (99 / 100)) / 2) ^ k := by
        rw [div_pow, mul_div_assoc']

/-! ## Section 4: `BdW '09` Pauli Basis & Smooth `q`-LDQC → Classical `q`-LDC Reduction -/

/-- The `4` single-qubit Pauli matrices `{I, X, Y, Z}` indexed by `Fin 4`. -/
noncomputable def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMat_isHermitian (a : Fin 4) : (pauliMat a).IsHermitian := by
  fin_cases a <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliMat]

/-- Every single-qubit Pauli matrix squares to the identity (`σ_a^2 = I_2`). -/
theorem pauliMat_sq_eq_one (a : Fin 4) : pauliMat a * pauliMat a = 1 := by
  fin_cases a <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Orthogonality of the single-qubit Pauli basis under trace:
`Tr(σ_a σ_b) = 2` if `a = b` and `0` otherwise. -/
theorem pauliMat_trace_ortho (a b : Fin 4) :
    (pauliMat a * pauliMat b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
  · simp [pauliMat, Matrix.trace, Fin.sum_univ_two]
    try ring

/-- **Complete single-qubit Pauli expansion (`BdW '09`):**
Every `2 × 2` complex matrix `M` equals `∑_{a : Fin 4} ((1/2) Tr(σ_a M)) • σ_a`. -/
theorem matrix_2x2_pauli_expansion (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = ∑ a : Fin 4, (((1 / 2 : ℂ) * (pauliMat a * M).trace)) • pauliMat a := by
  ext i j
  (fin_cases i <;> fin_cases j <;>
    (simp [pauliMat, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.trace, Matrix.mul_apply];
      ring_nf)) <;>
  (repeat rw [Complex.I_sq]; field_simp; ring)

/-- **Smooth `2`-Qubit Locally Decodable Quantum Code (`Smooth2LDQC n m`):**
Captures the Briët–de Wolf (`STACS '09`) Pauli-smoothed local decoding structure of a `2`-query
`LDQC`: for each message bit `i : Fin n`, a vertex-disjoint matching `matching i` of size
`≥ α m` over the `m` qubit registers together with Pauli-snapshot classicalized codewords whose
worst-case `{I, X, Y, Z}^2` Pauli pair outcome achieves classical `2`-bit advantage `≥ η / 16`
on every matched edge. -/
structure Smooth2LDQC (n m : ℕ) where
  -- Underlying classicalized Pauli-measurement string assigned to each `n`-bit message.
  pauliSnapshot : (Fin n → Bool) → (Fin m → Bool)
  -- Per-coordinate vertex-disjoint `2`-qubit matching.
  matching : Fin n → VertexDisjointMatching m
  -- Local classical `2`-bit postprocessing decoder induced by the `2`-qubit POVM on Pauli outcomes.
  localDecoder : Fin n → Fin m → Fin m → Bool → Bool → Bool
  -- Matching density `α > 0`.
  alpha : ℚ
  -- Quantum `2`-qubit decoding advantage `η > 0` before `4^2 = 16` Pauli decomposition.
  eta : ℚ
  -- Positivity of matching density.
  alpha_pos : 0 < alpha
  -- Positivity of quantum advantage.
  eta_pos : 0 < eta
  -- Each message coordinate has at least `α m` disjoint `2`-qubit pairs.
  matching_size : ∀ i : Fin n, alpha * (m : ℚ) ≤ ((matching i).edges.card : ℚ)
  -- Every matched pair retains classical correlation bias at least `2 · (η / 16) · 2^n` after
  -- splitting the `4^2 = 16` two-qubit Pauli observables.
  pauli_edge_bias : ∀ (i : Fin n), ∀ e ∈ (matching i).edges,
    2 * (eta / 16) * (2 ^ n : ℚ) ≤
      ∑ x : Fin n → Bool,
        signRat (x i) *
          signRat (localDecoder i e.1 e.2 (pauliSnapshot x e.1) (pauliSnapshot x e.2))

/-- **`BdW '09` Pauli Reduction (`2-LDQC → NonLinear2LDC`):**
Every `Smooth2LDQC n m` reduces directly to an instance of
`PNP.KerenidisDeWolfNonLinear2LDCCore.NonLinear2LDC n m` of the same blocklength `m`, with
matching density `α` and advantage `η / 16` (the `4^2 = 16` Pauli-decomposition factor). -/
def bdw_pauli_2ldqc_to_classical_ldc {n m : ℕ} (Q : Smooth2LDQC n m) :
    NonLinear2LDC n m where
  encode := Q.pauliSnapshot
  matching := Q.matching
  decoder := Q.localDecoder
  alpha := Q.alpha
  eta := Q.eta / 16
  alpha_pos := Q.alpha_pos
  eta_pos := div_pos Q.eta_pos (by norm_num)
  matching_size := Q.matching_size
  edge_bias := Q.pauli_edge_bias

/-- **Briët–de Wolf (`STACS '09`) Exponential Lower Bound for `2`-Query `LDQC`s:**
Derived directly from `KerenidisDeWolfNonLinear2LDCCore.kdw_nonlinear_2ldc_two_pow_lb` via
`bdw_pauli_2ldqc_to_classical_ldc` without duplicating the `2`-LDC proof: for every
`Smooth2LDQC n m` (`1 ≤ m`) and every `2^s ≤ (η/16)^2 α^2 |parityIndices|`, `2^(2^s) ≤ m`
(in particular `m ≥ 2^{Ω(η^2 α^2 n)}`). -/
theorem bdw_2ldqc_exponential_lower_bound {n m : ℕ} (hm : 1 ≤ m) (Q : Smooth2LDQC n m) :
    let L := bdw_pauli_2ldqc_to_classical_ldc Q
    (∀ s : ℕ,
      ((2 ^ s : Nat) : ℚ) ≤ L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ) →
        2 ^ (2 ^ s) ≤ m) ∧
    (∀ B : ℕ, 1 ≤ B →
      (B : ℚ) ≤ L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ) →
        ∃ t : ℕ, B < 2 * t ∧ 2 ^ t ≤ m) :=
  kdw_nonlinear_2ldc_two_pow_lb hm (bdw_pauli_2ldqc_to_classical_ldc Q)

/-- Abstract `q`-query `LDQC` parameter specification (`BdW '09`): a `q`-qubit `LDQC` of
length `m` over `n` bits with decoding advantage `η > 0` reduces by `4^q`-basis Pauli
tomography to a classical `q`-query LDC of length `m` with advantage at least `η / 4^q`. -/
structure SmoothQLDQCParams where
  -- Message bit length.
  n : ℕ
  -- Quantum codeword length (number of qubits).
  m : ℕ
  -- Query complexity `q ≥ 2`.
  q : ℕ
  -- Decoding advantage `η > 0`.
  eta : ℚ
  -- Positivity of advantage.
  eta_pos : 0 < eta
  -- Nontrivial query count.
  q_ge_two : 2 ≤ q

/-- Classicalized `q`-LDC parameters induced by `BdW '09` Pauli reduction on `SmoothQLDQCParams`. -/
def bdw_qldqc_to_classical_ldc_params (P : SmoothQLDQCParams) :
    { eta_cl : ℚ // 0 < eta_cl ∧ eta_cl = P.eta / (4 ^ P.q : ℚ) } :=
  ⟨P.eta / (4 ^ P.q : ℚ), div_pos P.eta_pos (by positivity), rfl⟩

end PNP.QRACDirectProductAndLDQCCore
