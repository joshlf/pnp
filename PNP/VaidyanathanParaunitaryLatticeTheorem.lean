/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DFKO07BoundedFourierTailCore
import PNP.BoundedFourierTailsDFKO07Atlas
import PNP.AR05FourierLatticeSmoothingCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Vaidyanathan–Doğanata–Nguyen Paraunitary Householder Lattice Factorization & Bridges

This module formalizes the complete theory of `M`-channel causal FIR paraunitary filter-bank
polyphase matrices and their degree-1 Householder lattice factorization due to P. P. Vaidyanathan
(*IEEE Trans. ASSP* 35(4):476–492, 1987, `doi:10.1109/TASSP.1987.1165155`; *Proc. IEEE*
78(1):56–93, 1990, `doi:10.1109/5.52200`) and Z. Doğanata, P. P. Vaidyanathan, and T. Q. Nguyen
(*IEEE Trans. ASSP* 36(10):1561–1574, 1988, `doi:10.1109/29.7544`), together with concrete
filter-bank witnesses and cross-domain bridges into Boolean Fourier-tail decay (`DFKO '07`),
lattice Fourier smoothing (`AR '05`), and complexity-theoretic unprovability barriers.

## Main Results

1. **Polyphase Algebra, Para-Hermitian Conjugation, & Unit-Circle Equivalence (`Section 1`):**
   - Represents `M`-channel causal FIR polyphase matrices `E(z) = ∑ n, E_n z^{-n}` as
     `CausalFIR M := Polynomial (Matrix (Fin M) (Fin M) ℂ)` (where `X` stands for the causal
     delay `z^{-1}`), embedded injectively into `Matrix (Fin M) (Fin M) ℂ[T;T⁻¹]` via
     `toLaurentMat`.
   - Defines the para-Hermitian involution `paraConj A := (A.map paraStar).transpose` sending
     `∑ n, E_n z^{-n}` to `Ẽ(z) = ∑ n, E_nᴴ z^n` and proves three-way equivalence between:
     (i) algebraic Laurent paraunitarity `IsParaunitary E` (`Ẽ(z) * E(z) = I_M`),
     (ii) finite-tap coefficient orthogonality `∑_k E_{k+m}ᴴ E_k = δ_{m,0} I_M`, and
     (iii) pointwise unitarity `E(e^{iω})ᴴ E(e^{iω}) = I_M` on the entire unit circle `ω : ℝ`.
2. **Degree-1 Householder Building Blocks & Determinant (`Section 2`):**
   - For any unit vector `v : Fin M → ℂ` (`∑_i |v_i|² = 1`), defines
     `V(v)(z) = (I_M - v vᴴ) + z^{-1} v vᴴ` (`householderBlock v`), proves `IsParaunitary`,
     establishes its bilateral inverse `Ṽ(v)(z) = (I_M - v vᴴ) + z v vᴴ`, and computes
     `det(V(v)(z)) = z^{-1}` algebraically via the Weinstein–Aronszajn identity.
3. **Soundness, Concrete Witnesses, Daubechies `D4`, & `M = 2` Givens Specialization (`Section 3`):**
   - Proves soundness of arbitrary Householder cascades `E(z) = (∏ v ∈ vs, V(v)(z)) E₀`:
     `IsParaunitary`, `natDegree ≤ vs.length`, `det E(z) = det(E₀) z^{-vs.length}`, and
     unit-circle unitarity.
   - Exhibits an explicit `2`-channel `3`-stage causal FIR paraunitary witness with exact degree `3`
     and `det E(z) = z^{-3}`, proves the exact `1`-stage Householder lattice factorization of the
     Daubechies `D4` polyphase matrix `E_{D4}(z) = V(v_{D4})(z) H₂` (where `H₂` is the `2 × 2`
     Haar/Hadamard unitary matrix), and specializes `M = 2` real-vector cascades to alternating
     Givens planar rotations and `diag(z^{-1}, 1)` delay stages.
4. **DVN '88 Completeness Theorem (`Section 4`):**
   - Proves `dvn88_householder_factorization_completeness`: for EVERY `M ≥ 1` and EVERY causal FIR
     paraunitary matrix `E` of degree `≤ N`, there exist unit vectors `v₁, ..., v_K` with
     `K ≤ M * N` and a unitary matrix `E₀` such that `E = (∏_{i=1}^K V(v_i)) E₀`, proved by
     strong induction on the weighted degree-rank measure `(deg E - 1) * M + rank(E_{deg E})`.
5. **Causal Synthesis Perfect Reconstruction & Lossless Energy Conservation (`Section 5`):**
   - Defines causal synthesis `R(z) = z^{-N} Ẽ(z)` (`causalSynthesis N E`) for `deg E ≤ N`,
     proves exact delayed perfect reconstruction `R(z) E(z) x(z) = z^{-N} x(z)`, time-domain
     `ℓ²` energy preservation across finitely supported `M`-channel signals, and frequency-domain
     Parseval norm preservation `‖E(e^{iω}) ξ‖₂² = ‖ξ‖₂²`.
6. **Cross-Domain Bridges & Isolated Peano Capstone (`Section 6`):**
   - Bridges paraunitary energy conservation to Boolean Fourier Parseval/tail decay (`DFKO07` and
     `BoundedFourierTailsDFKO07Atlas`) and real-tap `ω ∈ {0, π}` orthogonal isometry invariance on
     `AR05FourierLatticeSmoothingCore` covariance bounds and Gaussian damping, packaged with the
     four Peano-free complexity barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`) and one isolated `[FFL.Entailment.Consistent Peano]`
     capstone pairing with `PNP.GrandBarrierSynthesis`.

## Prior-Art Credit & Scope Boundaries

- **Deducted prior art:**
  - `https://github.com/google-deepmind/formal-papers` (commit
    `c28811be418dce558b225fd513bc3756df808472`,
    `PaperLib/Statistics/TimeSeries/PolyphaseFilter.lean#L655`,
    `matrixDtftResponse_polyphaseFilterMatrix`), which establishes an unfactored alias-component
    DTFT identity for scalar `ℓ¹` filters without paraunitarity, Laurent determinants, or
    degree-1 Householder/Givens lattice factorization.
  - `https://github.com/facebookresearch/atlas-lean` (commit
    `42536a26a6760a69ccd3c33ca720c444557c434a`,
    `MathlibExt/Analysis/Wavelet/TwoChannelFilterBank.lean#L102-L228`,
    `perfect_reconstruction` and `orthonormal_filterBankAtoms_mirrorFilter`), which is restricted
    to finite periodic `ZMod (2 * N)` 2-channel vectors rather than arbitrary `M`-channel causal
    FIR polyphase matrix factorization over Laurent polynomials.
- **Explicit exclusions (domain false friends):**
  - `https://github.com/cslib-community/cslib-frontier` (commit
    `5d400dabc2ec1f26bb5a8ba04f989480ef9bc6de`,
    `CslibFrontier/Languages/Electrical/Scattering.lean#L577` and
    `CslibFrontier/Languages/Electrical/LosslessBank.lean#L289`), modeling single-frequency RF
    two-port scattering / Möbius termination and Foster LC one-port susceptance bracket
    anti-resonance rather than causal multi-channel discrete-time polyphase filter banks or
    Householder cascades.
- **Complexity fence:** All filter-bank, Fourier-tail, and lattice-smoothing results are unconditional
  and Peano-free; they do not resolve `P vs NP`, and the four classical complexity barriers are
  explicitly preserved alongside them.
-/

set_option autoImplicit false

namespace PNP.VaidyanathanParaunitaryLatticeTheorem

open scoped BigOperators Matrix
open LaurentPolynomial

/-! ## Section 1: Causal FIR Polyphase Matrices, Para-Hermitian Conjugation, & Unit-Circle Equivalence -/

/-- `M × M` complex matrix type for `M`-channel polyphase tap coefficients. -/
abbrev Mat (M : ℕ) := Matrix (Fin M) (Fin M) ℂ

/-- Causal FIR `M`-channel polyphase filter bank `E(z) = ∑ n, E_n z^{-n}`, represented as a
polynomial in the unit delay indeterminate `X = z^{-1}` with `Mat M` coefficients. -/
abbrev CausalFIR (M : ℕ) := Polynomial (Mat M)

/-- Two-sided Laurent polynomial matrices `Matrix (Fin M) (Fin M) ℂ[T;T⁻¹]` in `T = z`. -/
abbrev LMat (M : ℕ) := Matrix (Fin M) (Fin M) (LaurentPolynomial ℂ)

/-- Unitary `M × M` complex matrix predicate `Uᴴ * U = 1`. -/
def IsUnitaryMat {M : ℕ} (U : Mat M) : Prop :=
  Uᴴ * U = 1

/-- For square complex matrices, left unitarity `Uᴴ * U = 1` is equivalent to `U * Uᴴ = 1`. -/
theorem isUnitaryMat_iff_mul_conjTranspose {M : ℕ} (U : Mat M) :
    IsUnitaryMat U ↔ U * Uᴴ = 1 :=
  mul_eq_one_comm

/-- The identity matrix is unitary. -/
theorem isUnitaryMat_one {M : ℕ} : IsUnitaryMat (1 : Mat M) := by
  simp [IsUnitaryMat]

/-- Product of two unitary matrices is unitary. -/
theorem isUnitaryMat_mul {M : ℕ} {U V : Mat M} (hU : IsUnitaryMat U) (hV : IsUnitaryMat V) :
    IsUnitaryMat (U * V) := by
  unfold IsUnitaryMat at *
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U V, hU, Matrix.one_mul,
    hV]

-- Unit `T (-1)` with inverse `T 1` in `ℂ[T;T⁻¹]ˣ`.
private noncomputable def tInvUnit : (LaurentPolynomial ℂ)ˣ :=
  ⟨T (-1), T 1, by rw [← T_add]; simp, by rw [← T_add]; simp⟩

/-- Para-Hermitian involution on scalar Laurent polynomials `p(z) ↦ p*(z^{-1})`, sending
`C c * T n` to `C (star c) * T (-n)`. -/
noncomputable def paraStar : LaurentPolynomial ℂ →+* LaurentPolynomial ℂ :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (starRingEnd ℂ)) tInvUnit

/-- `paraStar` acts on constant Laurent polynomials by complex conjugation. -/
@[simp]
theorem paraStar_C (c : ℂ) : paraStar (C c) = C (star c) := by
  simp [paraStar]

/-- `paraStar` inverts the Laurent indeterminate `T n ↦ T (-n)`. -/
@[simp]
theorem paraStar_T (n : ℤ) : paraStar (T n) = T (-n) := by
  unfold paraStar
  rw [LaurentPolynomial.eval₂_T]
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    simp [tInvUnit]
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge hn)
    simp [tInvUnit]

/-- `paraStar` is an involution on `ℂ[T;T⁻¹]`. -/
@[simp]
theorem paraStar_paraStar (p : LaurentPolynomial ℂ) : paraStar (paraStar p) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a => simp only [map_mul, paraStar_C, paraStar_T, star_star, neg_neg]

/-- Para-Hermitian conjugate `Ã(z)` of a Laurent polynomial matrix `A`, defined entrywise by
applying `paraStar` and transposing: `Ã_{ij}(z) = paraStar (A_{ji}(z))`. -/
noncomputable def paraConj {M : ℕ} (A : LMat M) : LMat M :=
  (paraStar.mapMatrix A).transpose

/-- Entrywise expansion of `paraConj`. -/
@[simp]
theorem paraConj_apply {M : ℕ} (A : LMat M) (i j : Fin M) :
    paraConj A i j = paraStar (A j i) :=
  rfl

/-- Para-Hermitian conjugate of zero is zero. -/
@[simp]
theorem paraConj_zero {M : ℕ} : paraConj (0 : LMat M) = 0 := by
  apply Matrix.ext; intro i j
  simp [paraConj_apply]

/-- Para-Hermitian conjugate of the identity matrix is the identity matrix. -/
@[simp]
theorem paraConj_one {M : ℕ} : paraConj (1 : LMat M) = 1 := by
  apply Matrix.ext; intro i j
  by_cases h : i = j
  · subst h; simp [paraConj_apply]
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [paraConj_apply, h, h']

/-- Para-Hermitian conjugation distributes over matrix addition. -/
@[simp]
theorem paraConj_add {M : ℕ} (A B : LMat M) :
    paraConj (A + B) = paraConj A + paraConj B := by
  apply Matrix.ext; intro i j
  simp [paraConj_apply]

/-- Para-Hermitian conjugation reverses matrix multiplication order. -/
@[simp]
theorem paraConj_mul {M : ℕ} (A B : LMat M) :
    paraConj (A * B) = paraConj B * paraConj A := by
  apply Matrix.ext; intro i j
  simp only [paraConj_apply, Matrix.mul_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl (fun k _ => mul_comm (paraStar (A j k)) (paraStar (B k i)))

/-- Para-Hermitian conjugation is an involution on `LMat M`. -/
@[simp]
theorem paraConj_paraConj {M : ℕ} (A : LMat M) :
    paraConj (paraConj A) = A := by
  apply Matrix.ext; intro i j
  simp [paraConj_apply]

/-- Determinant under para-Hermitian conjugation: `det(Ã) = paraStar (det A)`. -/
theorem det_paraConj {M : ℕ} (A : LMat M) :
    (paraConj A).det = paraStar A.det := by
  unfold paraConj
  rw [Matrix.det_transpose]
  simp only [Matrix.det_apply', map_sum, map_mul, map_intCast, map_prod,
    RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Constant-entry lifting of complex matrices into Laurent polynomial matrices. -/
noncomputable def matToLMat (M : ℕ) : Mat M →+* LMat M :=
  RingHom.mapMatrix LaurentPolynomial.C

/-- Entrywise formula for `matToLMat`. -/
@[simp]
theorem matToLMat_apply {M : ℕ} (A : Mat M) (i j : Fin M) :
    matToLMat M A i j = C (A i j) :=
  rfl

/-- Para-Hermitian conjugate of a lifted constant matrix equals its ordinary conjugate transpose. -/
@[simp]
theorem paraConj_matToLMat {M : ℕ} (A : Mat M) :
    paraConj (matToLMat M A) = matToLMat M Aᴴ := by
  apply Matrix.ext; intro i j
  simp [paraConj_apply, Matrix.conjTranspose_apply]

/-- Delay indeterminate `z^{-1} I_M` in `LMat M`. -/
noncomputable def zInvMat (M : ℕ) : LMat M :=
  Matrix.scalar (Fin M) (T (-1))

/-- Every lifted constant matrix commutes with `zInvMat M`. -/
theorem commute_matToLMat_zInvMat {M : ℕ} (A : Mat M) :
    Commute (matToLMat M A) (zInvMat M) := by
  unfold zInvMat
  exact (Matrix.scalar_commute (T (-1)) (fun r => Commute.all _ r) (matToLMat M A)).symm

/-- Injective ring homomorphism embedding causal FIR polyphase matrices `E(z) = ∑ E_n z^{-n}`
into two-sided Laurent polynomial matrices `LMat M`. -/
noncomputable def toLaurentMat {M : ℕ} : CausalFIR M →+* LMat M :=
  Polynomial.eval₂RingHom' (matToLMat M) (zInvMat M) commute_matToLMat_zInvMat

/-- Image of a constant causal matrix under `toLaurentMat`. -/
@[simp]
theorem toLaurentMat_C {M : ℕ} (A : Mat M) :
    toLaurentMat (Polynomial.C A) = matToLMat M A := by
  simp [toLaurentMat]

/-- Image of `Polynomial.X` under `toLaurentMat` is `z^{-1} I_M`. -/
@[simp]
theorem toLaurentMat_X {M : ℕ} :
    toLaurentMat (Polynomial.X : CausalFIR M) = zInvMat M := by
  simp [toLaurentMat]

/-- Image of `Polynomial.X ^ n` under `toLaurentMat` is `z^{-n} I_M`. -/
theorem toLaurentMat_X_pow {M : ℕ} (n : ℕ) :
    toLaurentMat ((Polynomial.X : CausalFIR M) ^ n) = Matrix.scalar (Fin M) (T (-(n : ℤ))) := by
  rw [map_pow, toLaurentMat_X]
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, neg_zero, T_zero]
    apply Matrix.ext; intro i j
    simp [Matrix.scalar_apply]
  | succ k ih =>
    rw [pow_succ, ih, zInvMat]
    apply Matrix.ext; intro i j
    simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · rw [← T_add]; congr 2; omega
    · simp

/-- Para-Hermitian conjugate of a scalar matrix `Matrix.scalar M (T n)` is `Matrix.scalar M (T (-n))`. -/
@[simp]
theorem paraConj_scalar_T {M : ℕ} (n : ℤ) :
    paraConj (Matrix.scalar (Fin M) (T n)) = Matrix.scalar (Fin M) (T (-n)) := by
  apply Matrix.ext; intro i j
  by_cases h : i = j
  · subst h; simp [paraConj_apply]
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [paraConj_apply, h, h']

/-- Extract the `k`-th Laurent coefficient matrix (`z^k` coefficient) of `A : LMat M`. -/
noncomputable def lcoeff {M : ℕ} (A : LMat M) (k : ℤ) : Mat M :=
  Matrix.of fun i j => (A i j).coeff k

/-- Entrywise evaluation of `lcoeff`. -/
@[simp]
theorem lcoeff_apply {M : ℕ} (A : LMat M) (k : ℤ) (i j : Fin M) :
    lcoeff A k i j = (A i j).coeff k :=
  rfl

/-- `lcoeff` is additive in the Laurent polynomial matrix. -/
@[simp]
theorem lcoeff_add {M : ℕ} (A B : LMat M) (k : ℤ) :
    lcoeff (A + B) k = lcoeff A k + lcoeff B k := by
  apply Matrix.ext; intro i j
  simp [lcoeff_apply]

/-- `lcoeff` of a finite sum of Laurent polynomial matrices is the sum of `lcoeff`s. -/
theorem lcoeff_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → LMat M) (k : ℤ) :
    lcoeff (∑ x ∈ s, f x) k = ∑ x ∈ s, lcoeff (f x) k := by
  classical
  induction s using Finset.induction_on with
  | empty => apply Matrix.ext; intro i j; simp [lcoeff_apply]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lcoeff_add, ih]

/-- Laurent coefficients of the identity matrix. -/
@[simp]
theorem lcoeff_one {M : ℕ} (k : ℤ) :
    lcoeff (1 : LMat M) k = if k = 0 then 1 else 0 := by
  apply Matrix.ext; intro i j
  by_cases hij : i = j
  · subst hij
    rw [lcoeff_apply, Matrix.one_apply_eq]
    by_cases hk : k = 0
    · subst hk
      have h10 : ((1 : ℂ[T;T⁻¹]).coeff 0) = 1 := by
        rw [← T_zero, T_apply]; simp
      simp [h10]
    · have h1k : ((1 : ℂ[T;T⁻¹]).coeff k) = 0 := by
        rw [← T_zero, T_apply]; simp [Ne.symm hk]
      simp [hk, h1k]
  · by_cases hk : k = 0
    · simp [lcoeff_apply, hk, Matrix.one_apply_ne hij]
    · rw [lcoeff_apply, Matrix.one_apply_ne hij]
      simp [hk]

/-- Laurent coefficients of a lifted constant matrix multiplied by `T d`. -/
theorem lcoeff_matToLMat_mul_scalar_T {M : ℕ} (A : Mat M) (d k : ℤ) :
    lcoeff (matToLMat M A * Matrix.scalar (Fin M) (T (d : ℤ) : ℂ[T;T⁻¹])) k =
      if d = k then A else 0 := by
  apply Matrix.ext; intro i j
  have hmul : (matToLMat M A * Matrix.scalar (Fin M) (T d : ℂ[T;T⁻¹])) i j =
      (C (A i j) * T d : ℂ[T;T⁻¹]) := by
    simp [Matrix.scalar_apply]
  rw [lcoeff_apply, hmul, ← single_eq_C_mul_T]
  change (Finsupp.single d (A i j) : ℤ →₀ ℂ) k = _
  rw [Finsupp.single_apply]
  split_ifs with h <;> simp

/-- Exact formula for all Laurent coefficients of `toLaurentMat E`. -/
theorem lcoeff_toLaurentMat_eq {M : ℕ} (E : CausalFIR M) (k : ℤ) :
    lcoeff (toLaurentMat E) k = if k ≤ 0 then E.coeff (-k).toNat else 0 := by
  induction E using Polynomial.induction_on' with
  | add p q hp hq =>
    apply Matrix.ext; intro i j
    simp only [map_add, lcoeff_apply, Matrix.add_apply, Polynomial.coeff_add]
    have hp' := congrFun (congrFun hp i) j
    have hq' := congrFun (congrFun hq i) j
    simp only [lcoeff_apply] at hp' hq'
    change (toLaurentMat p i j).coeff k + (toLaurentMat q i j).coeff k = _
    rw [hp', hq']
    split_ifs <;> simp
  | monomial n A =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, toLaurentMat_C, toLaurentMat_X_pow,
      lcoeff_matToLMat_mul_scalar_T]
    apply Matrix.ext; intro i j
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k = -(n : ℤ)
    · subst hk; simp
    · have hk' : -(n : ℤ) ≠ k := Ne.symm hk
      by_cases hk0 : k ≤ 0
      · have hne : n ≠ (-k).toNat := by omega
        simp [hk', hk0, hne.symm]
      · simp [hk', hk0]

/-- Negative-degree Laurent coefficient `z^{-n}` of `toLaurentMat E` recovers tap `E.coeff n`. -/
@[simp]
theorem lcoeff_toLaurentMat_neg {M : ℕ} (E : CausalFIR M) (n : ℕ) :
    lcoeff (toLaurentMat E) (-(n : ℤ)) = E.coeff n := by
  rw [lcoeff_toLaurentMat_eq]
  simp

/-- Strictly positive-degree Laurent coefficients of a causal FIR matrix vanish. -/
theorem lcoeff_toLaurentMat_pos {M : ℕ} (E : CausalFIR M) {k : ℤ} (hk : 0 < k) :
    lcoeff (toLaurentMat E) k = 0 := by
  rw [lcoeff_toLaurentMat_eq]
  simp [not_le.mpr hk]

/-- `toLaurentMat` is injective on causal FIR polyphase matrices. -/
theorem toLaurentMat_injective {M : ℕ} : Function.Injective (@toLaurentMat M) := by
  intro E₁ E₂ h
  ext n i j
  have hneg := congrFun (congrFun (congrArg (fun X => lcoeff X (-(n : ℤ))) h) i) j
  rw [lcoeff_toLaurentMat_neg, lcoeff_toLaurentMat_neg] at hneg
  exact hneg

/-- Entrywise coefficient formula for `paraStar`. -/
theorem paraStar_coeff (p : LaurentPolynomial ℂ) (k : ℤ) :
    (paraStar p).coeff k = star (p.coeff (-k)) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (paraStar p).coeff k + (paraStar q).coeff k = star (p.coeff (-k) + q.coeff (-k))
    rw [hp, hq, star_add]
  | C_mul_T n a =>
    rw [map_mul, paraStar_C, paraStar_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    change (Finsupp.single (-n) (star a) : ℤ →₀ ℂ) k = star ((Finsupp.single n a : ℤ →₀ ℂ) (-k))
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h1 h2
    · rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · simp

/-- Coefficient extraction commutes with `paraConj` via conjugate transpose and sign flip. -/
theorem lcoeff_paraConj {M : ℕ} (A : LMat M) (k : ℤ) :
    lcoeff (paraConj A) k = (lcoeff A (-k))ᴴ := by
  apply Matrix.ext; intro i j
  simp [lcoeff_apply, paraConj_apply, Matrix.conjTranspose_apply, paraStar_coeff]

/-- Exact formula for all Laurent coefficients of `paraConj (toLaurentMat E)`. -/
theorem lcoeff_paraConj_toLaurentMat_eq {M : ℕ} (E : CausalFIR M) (k : ℤ) :
    lcoeff (paraConj (toLaurentMat E)) k = if 0 ≤ k then (E.coeff k.toNat)ᴴ else 0 := by
  rw [lcoeff_paraConj, lcoeff_toLaurentMat_eq]
  split_ifs with h1 h2 h3
  · have h : (- -k).toNat = k.toNat := by simp
    rw [h]
  · exfalso; omega
  · exfalso; omega
  · simp

/-- Decomposition of any causal polynomial of `natDegree ≤ N` into a `Finset.range (N + 1)` sum. -/
private theorem causalFIR_eq_sum_range {M : ℕ} (E : CausalFIR M) {N : ℕ} (hE : E.natDegree ≤ N) :
    E = ∑ k ∈ Finset.range (N + 1), Polynomial.C (E.coeff k) * Polynomial.X ^ k := by
  ext n i j
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Matrix.sum_apply]
  by_cases hn : n ≤ N
  · have hn_mem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn.symm]
    · intro habs; exact False.elim (habs hn_mem)
  · have hn_gt : E.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn_gt]
    simp only [Matrix.zero_apply]
    refine (Finset.sum_eq_zero fun k hk => ?_).symm
    have hk_lt : k < N + 1 := Finset.mem_range.mp hk
    have hkn : n ≠ k := by omega
    simp [hkn]

/-- Expansion of `paraConj (toLaurentMat E)` as a `Finset.range (N + 1)` sum when `E.natDegree ≤ N`. -/
private theorem paraConj_toLaurentMat_eq_sum {M : ℕ} (E : CausalFIR M) {N : ℕ}
    (hE : E.natDegree ≤ N) :
    paraConj (toLaurentMat E) = ∑ k ∈ Finset.range (N + 1),
      matToLMat M (E.coeff k)ᴴ * Matrix.scalar (Fin M) (T (k : ℤ)) := by
  conv_lhs => rw [causalFIR_eq_sum_range E hE]
  rw [map_sum]
  induction (Finset.range (N + 1)) using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, paraConj_add, ih]
    congr 1
    rw [map_mul, toLaurentMat_C, toLaurentMat_X_pow, paraConj_mul, paraConj_matToLMat,
      paraConj_scalar_T]
    simp only [neg_neg]
    exact (Matrix.scalar_commute (T (k : ℤ)) (fun r => Commute.all _ r) _).eq

/-- Expansion of `toLaurentMat F` as a `Finset.range (N + 1)` sum when `F.natDegree ≤ N`. -/
private theorem toLaurentMat_eq_sum {M : ℕ} (F : CausalFIR M) {N : ℕ} (hF : F.natDegree ≤ N) :
    toLaurentMat F = ∑ l ∈ Finset.range (N + 1),
      matToLMat M (F.coeff l) * Matrix.scalar (Fin M) (T (-(l : ℤ))) := by
  conv_lhs => rw [causalFIR_eq_sum_range F hF]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_mul, toLaurentMat_C, toLaurentMat_X_pow]

/-- Laurent coefficient of `paraConj (toLaurentMat E) * toLaurentMat F` at degree `m : ℤ`,
for any upper degree bound `N` with `E.natDegree ≤ N` and `F.natDegree ≤ N`. -/
theorem lcoeff_paraConj_mul_toLaurentMat {M : ℕ} (E F : CausalFIR M) {N : ℕ}
    (hE : E.natDegree ≤ N) (hF : F.natDegree ≤ N) (m : ℤ) :
    lcoeff (paraConj (toLaurentMat E) * toLaurentMat F) m =
      ∑ k ∈ Finset.range (N + 1),
        if 0 ≤ (k : ℤ) - m then (E.coeff k)ᴴ * F.coeff ((k : ℤ) - m).toNat else 0 := by
  rw [paraConj_toLaurentMat_eq_sum E hE, toLaurentMat_eq_sum F hF, Finset.sum_mul, lcoeff_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum, lcoeff_sum]
  have hterm : ∀ l : ℕ,
      (matToLMat M (E.coeff k)ᴴ * Matrix.scalar (Fin M) (T (k : ℤ))) *
        (matToLMat M (F.coeff l) * Matrix.scalar (Fin M) (T (-(l : ℤ)))) =
      matToLMat M ((E.coeff k)ᴴ * F.coeff l) * Matrix.scalar (Fin M) (T ((k : ℤ) - l)) := by
    intro l
    have hcomm : Matrix.scalar (Fin M) (T (k : ℤ)) * matToLMat M (F.coeff l) =
        matToLMat M (F.coeff l) * Matrix.scalar (Fin M) (T (k : ℤ)) :=
      Matrix.scalar_comm (T (k : ℤ)) (fun r => Commute.all _ r) (matToLMat M (F.coeff l))
    calc (matToLMat M (E.coeff k)ᴴ * Matrix.scalar (Fin M) (T (k : ℤ))) *
          (matToLMat M (F.coeff l) * Matrix.scalar (Fin M) (T (-(l : ℤ))))
        = matToLMat M (E.coeff k)ᴴ * (Matrix.scalar (Fin M) (T (k : ℤ)) *
            matToLMat M (F.coeff l)) * Matrix.scalar (Fin M) (T (-(l : ℤ))) := by
          simp only [Matrix.mul_assoc]
      _ = matToLMat M (E.coeff k)ᴴ * (matToLMat M (F.coeff l) *
            Matrix.scalar (Fin M) (T (k : ℤ))) * Matrix.scalar (Fin M) (T (-(l : ℤ))) := by
          rw [hcomm]
      _ = (matToLMat M (E.coeff k)ᴴ * matToLMat M (F.coeff l)) *
            (Matrix.scalar (Fin M) (T (k : ℤ)) * Matrix.scalar (Fin M) (T (-(l : ℤ)))) := by
          simp only [Matrix.mul_assoc]
      _ = matToLMat M ((E.coeff k)ᴴ * F.coeff l) *
            Matrix.scalar (Fin M) (T ((k : ℤ) - l)) := by
          rw [← map_mul (matToLMat M)]
          congr 1
          apply Matrix.ext; intro i j
          simp only [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          split_ifs with h
          · rw [← T_add, sub_eq_add_neg]
          · rfl
  simp_rw [hterm, lcoeff_matToLMat_mul_scalar_T]
  by_cases hnonneg : 0 ≤ (k : ℤ) - m
  · simp only [hnonneg, ↓reduceIte]
    set l₀ := ((k : ℤ) - m).toNat
    have hl₀_eq : (l₀ : ℤ) = (k : ℤ) - m := Int.toNat_of_nonneg hnonneg
    by_cases hl₀_mem : l₀ ∈ Finset.range (N + 1)
    · rw [Finset.sum_eq_single l₀]
      · simp [show (k : ℤ) - (l₀ : ℤ) = m by omega]
      · intro l _ hne
        have hneq : (k : ℤ) - (l : ℤ) ≠ m := by intro h; apply hne; omega
        simp [hneq]
      · intro hnot; exact False.elim (hnot hl₀_mem)
    · have hl₀_gt : F.natDegree < l₀ := by
        have := Finset.mem_range.not.mp hl₀_mem
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl₀_gt, Matrix.mul_zero]
      refine Finset.sum_eq_zero (fun l hl => ?_)
      have hl_lt : l < N + 1 := Finset.mem_range.mp hl
      have hneq : (k : ℤ) - (l : ℤ) ≠ m := by
        intro h; apply hl₀_mem; apply Finset.mem_range.mpr; omega
      simp [hneq]
  · simp only [hnonneg, ↓reduceIte]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    have hneq : (k : ℤ) - (l : ℤ) ≠ m := by intro h; apply hnonneg; omega
    simp [hneq]

/-- Evaluation of a causal FIR polyphase matrix `E(z) = ∑ n, E_n z^{-n}` at `z : ℂ`. -/
noncomputable def evalCausal {M : ℕ} (E : CausalFIR M) (z : ℂ) : Mat M :=
  ∑ n ∈ E.support, (z⁻¹ ^ n) • E.coeff n

/-- `evalCausal` summed over any `Finset.range (N + 1)` with `E.natDegree ≤ N`. -/
theorem evalCausal_eq_sum_range {M : ℕ} (E : CausalFIR M) {N : ℕ} (hE : E.natDegree ≤ N) (z : ℂ) :
    evalCausal E z = ∑ n ∈ Finset.range (N + 1), (z⁻¹ ^ n) • E.coeff n := by
  unfold evalCausal
  refine Finset.sum_subset_zero_on_sdiff (fun n hn => ?_) (fun n hn => ?_) (fun _ _ => rfl)
  · rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp n hn).trans hE)
  · simp only [Finset.mem_sdiff, Polynomial.mem_support_iff, not_not] at hn
    simp [hn.2]

/-- Laurent evaluation as a ring homomorphism `ℂ[T;T⁻¹] →+* ℂ`. -/
noncomputable def evalLaurentHom (u : ℂˣ) : LaurentPolynomial ℂ →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) u

/-- `evalLaurentHom` maps constants `C c` to `c`. -/
@[simp]
theorem evalLaurentHom_C (u : ℂˣ) (c : ℂ) : evalLaurentHom u (C c) = c := by
  simp [evalLaurentHom]

/-- `evalLaurentHom` maps `T n` to `u ^ n`. -/
@[simp]
theorem evalLaurentHom_T (u : ℂˣ) (n : ℤ) : evalLaurentHom u (T n) = (u ^ n).val := by
  simp [evalLaurentHom]

/-- Entrywise evaluation of a Laurent polynomial matrix `A : LMat M` at `u : ℂˣ`. -/
noncomputable def evalLMat {M : ℕ} (A : LMat M) (u : ℂˣ) : Mat M :=
  A.map (evalLaurentHom u)

/-- Evaluation `evalLMat · u` is a ring homomorphism `LMat M →+* Mat M`. -/
noncomputable def evalLMatHom (M : ℕ) (u : ℂˣ) : LMat M →+* Mat M :=
  RingHom.mapMatrix (evalLaurentHom u)

/-- Application of `evalLMatHom` equals `evalLMat`. -/
@[simp]
theorem evalLMatHom_apply {M : ℕ} (u : ℂˣ) (A : LMat M) :
    evalLMatHom M u A = evalLMat A u :=
  rfl

/-- `evalLMat` maps the identity matrix to the identity matrix. -/
@[simp]
theorem evalLMat_one {M : ℕ} (u : ℂˣ) : evalLMat (1 : LMat M) u = 1 :=
  (evalLMatHom M u).map_one

/-- `evalLMat` distributes over matrix multiplication. -/
@[simp]
theorem evalLMat_mul {M : ℕ} (A B : LMat M) (u : ℂˣ) :
    evalLMat (A * B) u = evalLMat A u * evalLMat B u :=
  (evalLMatHom M u).map_mul A B

/-- `evalLMat` distributes over matrix addition. -/
@[simp]
theorem evalLMat_add {M : ℕ} (A B : LMat M) (u : ℂˣ) :
    evalLMat (A + B) u = evalLMat A u + evalLMat B u :=
  (evalLMatHom M u).map_add A B

/-- Evaluating `toLaurentMat E` at `u : ℂˣ` agrees with `evalCausal E u.val`. -/
theorem evalLMat_toLaurentMat {M : ℕ} (E : CausalFIR M) (u : ℂˣ) :
    evalLMat (toLaurentMat E) u = evalCausal E u.val := by
  rw [evalCausal_eq_sum_range E (le_refl E.natDegree) u.val]
  rw [toLaurentMat_eq_sum E (le_refl E.natDegree)]
  simp only [← evalLMatHom_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have h1 : evalLMatHom M u (matToLMat M (E.coeff n)) = E.coeff n := by
    apply Matrix.ext; intro a b
    simp [evalLMatHom_apply, evalLMat, matToLMat_apply, evalLaurentHom_C]
  have h2 : evalLMatHom M u (Matrix.scalar (Fin M) (T (-(n : ℤ)))) =
      Matrix.scalar (Fin M) ((u.val ^ n)⁻¹) := by
    apply Matrix.ext; intro a b
    by_cases hab : a = b
    · subst hab
      simp only [evalLMatHom_apply, evalLMat, Matrix.map_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq, evalLaurentHom_T]
      rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    · simp [evalLMatHom_apply, evalLMat, Matrix.scalar_apply, hab]
  rw [h1, h2]
  apply Matrix.ext; intro i j
  simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul, mul_comm]

/-- `evalCausal` is multiplicative for nonzero `z : ℂ`. -/
theorem evalCausal_mul {M : ℕ} (E F : CausalFIR M) {z : ℂ} (hz : z ≠ 0) :
    evalCausal (E * F) z = evalCausal E z * evalCausal F z := by
  let u : ℂˣ := Units.mk0 z hz
  have hu : u.val = z := rfl
  rw [← hu, ← evalLMat_toLaurentMat, map_mul, evalLMat_mul, evalLMat_toLaurentMat,
    evalLMat_toLaurentMat]

/-- `evalCausal` maps `Polynomial.C A` to `A` for nonzero `z : ℂ`. -/
theorem evalCausal_C {M : ℕ} (A : Mat M) {z : ℂ} (hz : z ≠ 0) :
    evalCausal (Polynomial.C A) z = A := by
  let u : ℂˣ := Units.mk0 z hz
  have hu : u.val = z := rfl
  rw [← hu, ← evalLMat_toLaurentMat, toLaurentMat_C]
  apply Matrix.ext; intro i j
  simp [evalLMat, matToLMat_apply, evalLaurentHom_C]

/-- Unit-circle complex exponential unit `e^{iω} : ℂˣ`. -/
noncomputable def cexpUnit (ω : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (Complex.I * ω)) (Complex.exp_ne_zero _)

/-- Value of `cexpUnit ω` is `Complex.exp (Complex.I * ω)`. -/
@[simp]
theorem cexpUnit_val (ω : ℝ) : (cexpUnit ω).val = Complex.exp (Complex.I * ω) :=
  rfl

/-- Conjugating `e^{iω}` equals inverting it: `star (e^{iω}) = (e^{iω})⁻¹`. -/
theorem star_cexpUnit (ω : ℝ) : star (cexpUnit ω).val = (cexpUnit ω)⁻¹.val := by
  rw [cexpUnit_val, Units.val_inv_eq_inv_val, cexpUnit_val, ← Complex.exp_neg]
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (ω : ℂ))) = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; ring

/-- On the unit circle `z = e^{iω}`, `evalLaurentHom` intertwines `paraStar` with complex conjugation. -/
theorem evalLaurentHom_paraStar_cexp (ω : ℝ) (p : LaurentPolynomial ℂ) :
    evalLaurentHom (cexpUnit ω) (paraStar p) = star (evalLaurentHom (cexpUnit ω) p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, star_add]
  | C_mul_T n a =>
    simp only [map_mul, paraStar_C, paraStar_T, evalLaurentHom_C, evalLaurentHom_T, star_mul']
    have hstar : ((cexpUnit ω) ^ (-n)).val = star ((cexpUnit ω) ^ n).val := by
      rw [zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
        star_zpow₀, star_cexpUnit, Units.val_inv_eq_inv_val, inv_zpow]
    rw [hstar, mul_comm]

/-- On the unit circle `z = e^{iω}`, evaluating `paraConj A` yields `(evalLMat A (e^{iω}))ᴴ`. -/
theorem evalLMat_paraConj_cexp {M : ℕ} (A : LMat M) (ω : ℝ) :
    evalLMat (paraConj A) (cexpUnit ω) = (evalLMat A (cexpUnit ω))ᴴ := by
  apply Matrix.ext; intro i j
  simp [evalLMat, paraConj_apply, Matrix.conjTranspose_apply, evalLaurentHom_paraStar_cexp]

/-- **Causal FIR Paraunitary Predicate (`IsParaunitary E`):**
`Ẽ(z) * E(z) = I_M` algebraically in `Matrix (Fin M) (Fin M) ℂ[T;T⁻¹]`. -/
def IsParaunitary {M : ℕ} (E : CausalFIR M) : Prop :=
  paraConj (toLaurentMat E) * toLaurentMat E = 1

/-- Left-paraunitarity `Ẽ(z) E(z) = I_M` is equivalent to right-paraunitarity `E(z) Ẽ(z) = I_M`. -/
theorem isParaunitary_iff_right_inv {M : ℕ} (E : CausalFIR M) :
    IsParaunitary E ↔ toLaurentMat E * paraConj (toLaurentMat E) = 1 :=
  mul_eq_one_comm

/-- Constant causal matrix `Polynomial.C U` is paraunitary iff `U` is unitary. -/
theorem isParaunitary_C_iff {M : ℕ} (U : Mat M) :
    IsParaunitary (Polynomial.C U) ↔ IsUnitaryMat U := by
  unfold IsParaunitary IsUnitaryMat
  rw [toLaurentMat_C, paraConj_matToLMat, ← (matToLMat M).map_mul]
  constructor
  · intro h
    apply Matrix.ext; intro i j
    have hij := congrArg (fun p : ℂ[T;T⁻¹] => p.coeff 0) (congrFun (congrFun h i) j)
    have h10 : ((1 : ℂ[T;T⁻¹]).coeff 0) = 1 := by rw [← T_zero, T_apply]; simp
    by_cases heq : i = j
    · subst heq; simpa [matToLMat_apply, C_apply, h10] using hij
    · simpa [matToLMat_apply, C_apply, Matrix.one_apply_ne heq] using hij
  · intro h
    rw [h, map_one]

/-- The identity filter bank `1` is paraunitary. -/
theorem isParaunitary_one {M : ℕ} : IsParaunitary (1 : CausalFIR M) := by
  simpa using (isParaunitary_C_iff (1 : Mat M)).mpr isUnitaryMat_one

/-- Product of two causal FIR paraunitary filter banks is causal FIR paraunitary. -/
theorem isParaunitary_mul {M : ℕ} {E F : CausalFIR M}
    (hE : IsParaunitary E) (hF : IsParaunitary F) : IsParaunitary (E * F) := by
  unfold IsParaunitary at *
  rw [map_mul, paraConj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (paraConj (toLaurentMat E)),
    hE, Matrix.one_mul, hF]

private theorem lcoeff_paraConj_mul_nonneg {M : ℕ} (E : CausalFIR M) {N : ℕ}
    (hE : E.natDegree ≤ N) (m : ℕ) :
    lcoeff (paraConj (toLaurentMat E) * toLaurentMat E) (m : ℤ) =
      ∑ k ∈ Finset.range (N + 1), (E.coeff (k + m))ᴴ * E.coeff k := by
  rw [lcoeff_paraConj_mul_toLaurentMat E E hE hE (m : ℤ)]
  by_cases hmN : m ≤ N
  · have hsplit1 : N + 1 = m + (N + 1 - m) := by omega
    have hsplit2 : N + 1 = (N + 1 - m) + m := by omega
    have hlhs : (∑ k ∈ Finset.range (N + 1),
        if 0 ≤ (k : ℤ) - (m : ℤ) then (E.coeff k)ᴴ * E.coeff ((k : ℤ) - (m : ℤ)).toNat else 0) =
        ∑ j ∈ Finset.range (N + 1 - m), (E.coeff (m + j))ᴴ * E.coeff j := by
      conv_lhs => rw [hsplit1, Finset.sum_range_add]
      have hz1 : ∑ k ∈ Finset.range m,
          (if 0 ≤ (k : ℤ) - (m : ℤ) then
            (E.coeff k)ᴴ * E.coeff ((k : ℤ) - (m : ℤ)).toNat else (0 : Mat M)) = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hk' := Finset.mem_range.mp hk
        split_ifs
        · omega
        · rfl
      rw [hz1, zero_add]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h2 : (((m + j : ℕ) : ℤ) - (m : ℤ)).toNat = j := by omega
      split_ifs
      · rw [h2]
      · omega
    have hrhs : (∑ k ∈ Finset.range (N + 1), (E.coeff (k + m))ᴴ * E.coeff k) =
        ∑ j ∈ Finset.range (N + 1 - m), (E.coeff (m + j))ᴴ * E.coeff j := by
      conv_lhs => rw [hsplit2, Finset.sum_range_add]
      have hz2 : ∑ j ∈ Finset.range m,
          (E.coeff ((N + 1 - m + j) + m))ᴴ * E.coeff (N + 1 - m + j) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have hgt : E.natDegree < (N + 1 - m + j) + m := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      rw [hz2, add_zero]
      refine Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm j m])
    rw [hlhs, hrhs]
  · have hlhs0 : (∑ k ∈ Finset.range (N + 1),
        if 0 ≤ (k : ℤ) - (m : ℤ) then
          (E.coeff k)ᴴ * E.coeff ((k : ℤ) - (m : ℤ)).toNat else (0 : Mat M)) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hk' := Finset.mem_range.mp hk
      split_ifs
      · omega
      · rfl
    have hrhs0 : (∑ k ∈ Finset.range (N + 1), (E.coeff (k + m))ᴴ * E.coeff k) = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hgt : E.natDegree < k + m := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    rw [hlhs0, hrhs0]

/-- **Coefficient-Orthogonality Equivalence (`isParaunitary_iff_coeff_ortho`):**
a causal FIR filter bank `E` of degree `≤ N` is paraunitary iff its matrix taps satisfy
`∑_{k=0}^N E_{k+m}ᴴ E_k = δ_{m,0} I_M` for all `m : ℕ`. -/
theorem isParaunitary_iff_coeff_ortho {M : ℕ} (E : CausalFIR M) {N : ℕ} (hE : E.natDegree ≤ N) :
    IsParaunitary E ↔
      ∀ m : ℕ, (∑ k ∈ Finset.range (N + 1), (E.coeff (k + m))ᴴ * E.coeff k) =
        if m = 0 then 1 else 0 := by
  constructor
  · intro hPU m
    have hcoeff := congrArg (fun A => lcoeff A (m : ℤ)) hPU
    rw [lcoeff_paraConj_mul_nonneg E hE m, lcoeff_one] at hcoeff
    simpa using hcoeff
  · intro hortho
    apply Matrix.ext; intro i j
    apply LaurentPolynomial.ext
    intro z
    have hmat : lcoeff (paraConj (toLaurentMat E) * toLaurentMat E) z = lcoeff (1 : LMat M) z := by
      by_cases hz : 0 ≤ z
      · lift z to ℕ using hz
        rw [lcoeff_paraConj_mul_nonneg E hE z, lcoeff_one]
        simpa using hortho z
      · have hzneg : z < 0 := lt_of_not_ge hz
        let m : ℕ := (-z).toNat
        have hm_pos : 0 < m := by omega
        have hself : paraConj (paraConj (toLaurentMat E) * toLaurentMat E) =
            paraConj (toLaurentMat E) * toLaurentMat E := by
          rw [paraConj_mul, paraConj_paraConj]
        have hneg_coeff : lcoeff (paraConj (toLaurentMat E) * toLaurentMat E) z =
            (lcoeff (paraConj (toLaurentMat E) * toLaurentMat E) (m : ℤ))ᴴ := by
          conv_lhs => rw [← hself]
          rw [lcoeff_paraConj]
          congr 2
          omega
        rw [hneg_coeff, lcoeff_paraConj_mul_nonneg E hE m, hortho m, lcoeff_one]
        have hm_ne : m ≠ 0 := by omega
        have hz_ne : z ≠ 0 := by omega
        simp [hm_ne, hz_ne]
    exact congrFun (congrFun hmat i) j

private theorem evalLaurentHom_eq_zero_of_unitCircle {p : LaurentPolynomial ℂ}
    (hp : ∀ ω : ℝ, evalLaurentHom (cexpUnit ω) p = 0) : p = 0 := by
  rcases p.exists_T_pow with ⟨K, r, hqr⟩
  have hr_eval : ∀ ω : ℝ, r.eval (Complex.exp (Complex.I * ω)) = 0 := by
    intro ω
    have h1 : r.eval (Complex.exp (Complex.I * ω)) =
        evalLaurentHom (cexpUnit ω) (Polynomial.toLaurent r) := by
      unfold evalLaurentHom
      rw [LaurentPolynomial.eval₂_toLaurent]
      rfl
    rw [h1, hqr, map_mul, hp ω, zero_mul]
  let f : Fin (r.natDegree + 1) → ℂ := fun k =>
    Complex.exp (Complex.I * (((1 / ((k.val + 1 : ℕ) : ℝ) : ℝ) : ℂ)))
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    rcases hab with ⟨m, hm⟩
    have hre := congrArg (fun z : ℂ => (z / Complex.I).re) hm
    have h1 : ((Complex.I * (((1 / ((a.val + 1 : ℕ) : ℝ) : ℝ) : ℂ))) / Complex.I).re =
        1 / ((a.val + 1 : ℕ) : ℝ) := by
      rw [mul_div_cancel_left₀ _ Complex.I_ne_zero, Complex.ofReal_re]
    have h2 : (((Complex.I * (((1 / ((b.val + 1 : ℕ) : ℝ) : ℝ) : ℂ))) +
        (m : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I).re =
        1 / ((b.val + 1 : ℕ) : ℝ) + (m : ℝ) * (2 * Real.pi) := by
      rw [add_div, mul_div_cancel_left₀ _ Complex.I_ne_zero]
      have h3 : ((m : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        rw [← mul_assoc, mul_div_cancel_right₀ _ Complex.I_ne_zero]
        push_cast; ring
      rw [h3, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    rw [h1, h2] at hre
    have ha_pos : (0 : ℝ) < (a.val + 1 : ℕ) := by positivity
    have hb_pos : (0 : ℝ) < (b.val + 1 : ℕ) := by positivity
    have ha_le : (1 : ℝ) / ((a.val + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one ha_pos]; exact_mod_cast Nat.succ_pos a.val
    have hb_le : (1 : ℝ) / ((b.val + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hb_pos]; exact_mod_cast Nat.succ_pos b.val
    have ha_gt : (0 : ℝ) < 1 / ((a.val + 1 : ℕ) : ℝ) := by positivity
    have hb_gt : (0 : ℝ) < 1 / ((b.val + 1 : ℕ) : ℝ) := by positivity
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hdiff : 1 / ((a.val + 1 : ℕ) : ℝ) - 1 / ((b.val + 1 : ℕ) : ℝ) =
          (m : ℝ) * (2 * Real.pi) := by linarith
      rcases Int.lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
        nlinarith
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        nlinarith
    subst hm0
    have heq_inv : (1 : ℝ) / ((a.val + 1 : ℕ) : ℝ) = 1 / ((b.val + 1 : ℕ) : ℝ) := by linarith
    have heq_cast : ((a.val + 1 : ℕ) : ℝ) = ((b.val + 1 : ℕ) : ℝ) := by
      have := congrArg Inv.inv heq_inv
      simpa using this
    exact Fin.ext (Nat.succ.inj (Nat.cast_injective heq_cast))
  have hr_zero : r = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero r hf_inj
      (fun k => hr_eval (1 / ((k.val + 1 : ℕ) : ℝ))) ?_
    simp [Fintype.card_fin]
  have hp_mul : p * T (K : ℤ) = 0 := by
    rw [← hqr, hr_zero, map_zero]
  calc p = p * (T (K : ℤ) * T (-(K : ℤ))) := by rw [← T_add, add_neg_cancel, T_zero, mul_one]
    _ = (p * T (K : ℤ)) * T (-(K : ℤ)) := by rw [mul_assoc]
    _ = 0 := by rw [hp_mul, zero_mul]

/-- **Unit-Circle Unitarity Equivalence (`isParaunitary_iff_unitCircle_unitary`):**
a causal FIR polyphase matrix `E` is paraunitary iff `E(e^{iω})` is unitary for all `ω : ℝ`. -/
theorem isParaunitary_iff_unitCircle_unitary {M : ℕ} (E : CausalFIR M) :
    IsParaunitary E ↔ ∀ ω : ℝ, IsUnitaryMat (evalCausal E (Complex.exp (Complex.I * ω))) := by
  constructor
  · intro hPU ω
    unfold IsUnitaryMat
    rw [← cexpUnit_val ω, ← evalLMat_toLaurentMat, ← evalLMat_paraConj_cexp, ← evalLMat_mul, hPU,
      evalLMat_one]
  · intro hunit
    have heval : ∀ ω : ℝ, evalLMat (paraConj (toLaurentMat E) * toLaurentMat E - 1) (cexpUnit ω) =
        0 := by
      intro ω
      rw [sub_eq_add_neg, evalLMat_add, evalLMat_mul, evalLMat_paraConj_cexp, evalLMat_toLaurentMat,
        cexpUnit_val]
      have hneg : evalLMat (-1 : LMat M) (cexpUnit ω) = -(1 : Mat M) := by
        change (evalLMatHom M (cexpUnit ω)) (-1) = -1
        rw [map_neg, map_one]
      rw [hneg]
      have hu := hunit ω
      unfold IsUnitaryMat at hu
      rw [hu, add_neg_cancel]
    have hdiff : paraConj (toLaurentMat E) * toLaurentMat E - 1 = 0 := by
      apply Matrix.ext; intro i j
      refine evalLaurentHom_eq_zero_of_unitCircle (fun ω => ?_)
      have hij := congrFun (congrFun (heval ω) i) j
      simpa [evalLMat] using hij
    exact sub_eq_zero.mp hdiff

/-! ## Section 2: Degree-1 Householder Building Blocks & Determinants -/

/-- Squared Euclidean norm `‖v‖₂² = ∑_i |v_i|²` of `v : Fin M → ℂ`. -/
noncomputable def vecNormSq {M : ℕ} (v : Fin M → ℂ) : ℝ :=
  ∑ i : Fin M, Complex.normSq (v i)

/-- `vecNormSq` is always nonnegative. -/
theorem vecNormSq_nonneg {M : ℕ} (v : Fin M → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (v i))

/-- Unit vector predicate `‖v‖₂² = 1` in `ℂ^M`. -/
def IsUnitVec {M : ℕ} (v : Fin M → ℂ) : Prop :=
  vecNormSq v = 1

/-- Any unit vector is nonzero. -/
theorem IsUnitVec.ne_zero {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) : v ≠ 0 := by
  intro hzero
  have h0 : vecNormSq v = 0 := by simp [vecNormSq, hzero]
  rw [hv] at h0
  norm_num at h0

/-- Algebraic dot product characterization of unit vectors: `IsUnitVec v ↔ star v ⬝ᵥ v = 1`. -/
theorem isUnitVec_iff_dot {M : ℕ} (v : Fin M → ℂ) :
    IsUnitVec v ↔ (star v) ⬝ᵥ v = 1 := by
  have hdot : (star v) ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
    unfold dotProduct vecNormSq
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change star (v i) * v i = ((Complex.normSq (v i) : ℝ) : ℂ)
    apply Complex.ext
    · simp [Complex.normSq]
    · simp; ring
  rw [hdot, IsUnitVec]
  constructor
  · intro h; simp [h]
  · intro h; exact Complex.ofReal_injective (by simpa using h)

/-- Rank-1 orthogonal projection matrix `v vᴴ` for `v : Fin M → ℂ`. -/
def projMat {M : ℕ} (v : Fin M → ℂ) : Mat M :=
  Matrix.of fun i j => v i * star (v j)

/-- Entrywise expansion of `projMat`. -/
@[simp]
theorem projMat_apply {M : ℕ} (v : Fin M → ℂ) (i j : Fin M) :
    projMat v i j = v i * star (v j) :=
  rfl

/-- `projMat v` is Hermitian (`(v vᴴ)ᴴ = v vᴴ`). -/
@[simp]
theorem projMat_conjTranspose {M : ℕ} (v : Fin M → ℂ) :
    (projMat v)ᴴ = projMat v := by
  apply Matrix.ext; intro i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- `I_M - v vᴴ` is Hermitian. -/
@[simp]
theorem sub_projMat_conjTranspose {M : ℕ} (v : Fin M → ℂ) :
    (1 - projMat v)ᴴ = 1 - projMat v := by
  simp [Matrix.conjTranspose_sub]

/-- For a unit vector `v`, `v vᴴ` is idempotent: `(v vᴴ) * (v vᴴ) = v vᴴ`. -/
theorem projMat_mul_projMat_of_unit {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) :
    projMat v * projMat v = projMat v := by
  have hdot : (star v) ⬝ᵥ v = 1 := (isUnitVec_iff_dot v).mp hv
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, projMat_apply]
  have hfac : (∑ k : Fin M, (v i * star (v k)) * (v k * star (v j))) =
      v i * ((star v) ⬝ᵥ v) * star (v j) := by
    unfold dotProduct
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    change v i * star (v k) * (v k * star (v j)) = v i * (star (v k) * v k) * star (v j)
    ring
  rw [hfac, hdot, mul_one]

/-- Orthogonal complement cancellation: `(I_M - v vᴴ) * (v vᴴ) = 0` for unit `v`. -/
theorem sub_projMat_mul_projMat {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) :
    (1 - projMat v) * projMat v = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, projMat_mul_projMat_of_unit hv, sub_self]

/-- Left orthogonal complement cancellation: `(v vᴴ) * (I_M - v vᴴ) = 0` for unit `v`. -/
theorem projMat_mul_sub_projMat {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) :
    projMat v * (1 - projMat v) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, projMat_mul_projMat_of_unit hv, sub_self]

/-- Idempotence of `I_M - v vᴴ` for unit `v`. -/
theorem sub_projMat_idem {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) :
    (1 - projMat v) * (1 - projMat v) = 1 - projMat v := by
  rw [Matrix.mul_sub, Matrix.mul_one, sub_projMat_mul_projMat hv, sub_zero]

/-- `I_M - v vᴴ` annihilates `v` on the left: `(I_M - v vᴴ) *ᵥ v = 0`. -/
theorem sub_projMat_mulVec_self {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) :
    (1 - projMat v).mulVec v = 0 := by
  have hdot : (star v) ⬝ᵥ v = 1 := (isUnitVec_iff_dot v).mp hv
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, projMat_apply,
    Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum : (∑ j : Fin M, v i * star (v j) * v j) = v i * ((star v) ⬝ᵥ v) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Pi.star_apply]; ring
  rw [hsum, hdot, mul_one, sub_self]

/-- Degree-1 Householder causal FIR paraunitary building block
`V(v)(z) = (I_M - v vᴴ) + z^{-1} v vᴴ`. -/
noncomputable def householderBlock {M : ℕ} (v : Fin M → ℂ) : CausalFIR M :=
  Polynomial.C (1 - projMat v) + Polynomial.X * Polynomial.C (projMat v)

/-- Degree bound `(householderBlock v).natDegree ≤ 1`. -/
theorem householderBlock_natDegree_le {M : ℕ} (v : Fin M → ℂ) :
    (householderBlock v).natDegree ≤ 1 := by
  unfold householderBlock
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  have h1 : (Polynomial.C (1 - projMat v)).natDegree = 0 := Polynomial.natDegree_C _
  have h2 : (Polynomial.X * Polynomial.C (projMat v)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp [Polynomial.natDegree_X_le]
  omega

/-- Explicit tap formula for `householderBlock v`. -/
theorem householderBlock_coeff {M : ℕ} (v : Fin M → ℂ) (n : ℕ) :
    (householderBlock v).coeff n =
      if n = 0 then 1 - projMat v else if n = 1 then projMat v else 0 := by
  unfold householderBlock
  rw [Polynomial.coeff_add, Polynomial.coeff_C, (Polynomial.commute_X (Polynomial.C (projMat v))).eq,
    Polynomial.coeff_C_mul_X]
  rcases n with _ | _ | k <;> simp

/-- Explicit Laurent polynomial matrix formula for `toLaurentMat (householderBlock v)`. -/
theorem toLaurentMat_householderBlock {M : ℕ} (v : Fin M → ℂ) :
    toLaurentMat (householderBlock v) =
      matToLMat M (1 - projMat v) + matToLMat M (projMat v) * zInvMat M := by
  unfold householderBlock
  simp only [map_add, map_mul, toLaurentMat_C, toLaurentMat_X]
  rw [(commute_matToLMat_zInvMat (projMat v)).eq]

/-- Explicit para-Hermitian conjugate `Ṽ(v)(z) = (I_M - v vᴴ) + z v vᴴ`. -/
noncomputable def householderParaConj {M : ℕ} (v : Fin M → ℂ) : LMat M :=
  matToLMat M (1 - projMat v) + matToLMat M (projMat v) * Matrix.scalar (Fin M) (T 1)

/-- Para-Hermitian conjugate of `toLaurentMat (householderBlock v)` is `householderParaConj v`. -/
theorem paraConj_toLaurentMat_householderBlock {M : ℕ} (v : Fin M → ℂ) :
    paraConj (toLaurentMat (householderBlock v)) = householderParaConj v := by
  rw [toLaurentMat_householderBlock, paraConj_add, paraConj_mul, paraConj_matToLMat,
    paraConj_matToLMat, sub_projMat_conjTranspose, projMat_conjTranspose]
  unfold zInvMat householderParaConj
  rw [paraConj_scalar_T]
  simp only [neg_neg]
  congr 1
  exact Matrix.scalar_comm (T (1 : ℤ) : ℂ[T;T⁻¹]) (fun r => Commute.all _ r) _

/-- Involution corollary: `paraConj (householderParaConj v) = toLaurentMat (householderBlock v)`. -/
theorem paraConj_householderParaConj {M : ℕ} (v : Fin M → ℂ) :
    paraConj (householderParaConj v) = toLaurentMat (householderBlock v) := by
  rw [← paraConj_toLaurentMat_householderBlock, paraConj_paraConj]

/-- Left inverse identity `Ṽ(v)(z) * V(v)(z) = I_M` for every unit vector `v`. -/
theorem householderParaConj_mul_householderBlock {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) :
    householderParaConj v * toLaurentMat (householderBlock v) = 1 := by
  rw [toLaurentMat_householderBlock]
  unfold householderParaConj zInvMat
  have hcomm : ∀ A : Mat M, ∀ d : ℤ,
      Matrix.scalar (Fin M) (T d : ℂ[T;T⁻¹]) * matToLMat M A =
        matToLMat M A * Matrix.scalar (Fin M) (T d : ℂ[T;T⁻¹]) :=
    fun A d => Matrix.scalar_comm (T d : ℂ[T;T⁻¹]) (fun r => Commute.all _ r) (matToLMat M A)
  have hTT :
      Matrix.scalar (Fin M) (T (1 : ℤ) : ℂ[T;T⁻¹]) *
        Matrix.scalar (Fin M) (T (-1 : ℤ) : ℂ[T;T⁻¹]) = (1 : LMat M) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs
    · rw [← T_add, add_neg_cancel, T_zero]
    · rfl
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  rw [← (matToLMat M).map_mul, sub_projMat_idem hv]
  have h12 : matToLMat M (1 - projMat v) * (matToLMat M (projMat v) * Matrix.scalar (Fin M) (T (-1))) =
      0 := by
    rw [← Matrix.mul_assoc, ← (matToLMat M).map_mul, sub_projMat_mul_projMat hv, map_zero,
      Matrix.zero_mul]
  have h21 : (matToLMat M (projMat v) * Matrix.scalar (Fin M) (T 1)) * matToLMat M (1 - projMat v) =
      0 := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ← (matToLMat M).map_mul,
      projMat_mul_sub_projMat hv, map_zero, Matrix.zero_mul]
  have h22 : (matToLMat M (projMat v) * Matrix.scalar (Fin M) (T 1)) *
      (matToLMat M (projMat v) * Matrix.scalar (Fin M) (T (-1))) = matToLMat M (projMat v) := by
    calc (matToLMat M (projMat v) * Matrix.scalar (Fin M) (T 1)) *
          (matToLMat M (projMat v) * Matrix.scalar (Fin M) (T (-1)))
        = matToLMat M (projMat v) * (Matrix.scalar (Fin M) (T 1) * matToLMat M (projMat v)) *
            Matrix.scalar (Fin M) (T (-1)) := by simp only [Matrix.mul_assoc]
      _ = (matToLMat M (projMat v) * matToLMat M (projMat v)) *
            (Matrix.scalar (Fin M) (T 1) * Matrix.scalar (Fin M) (T (-1))) := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = matToLMat M (projMat v) := by
          rw [← (matToLMat M).map_mul, projMat_mul_projMat_of_unit hv, hTT, Matrix.mul_one]
  rw [h12, h21, h22, add_zero, zero_add, ← (matToLMat M).map_add, sub_add_cancel, map_one]

/-- Right inverse identity `V(v)(z) * Ṽ(v)(z) = I_M` for every unit vector `v`. -/
theorem householderBlock_mul_householderParaConj {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) :
    toLaurentMat (householderBlock v) * householderParaConj v = 1 :=
  mul_eq_one_comm.mp (householderParaConj_mul_householderBlock hv)

/-- Every degree-1 Householder block `householderBlock v` for a unit vector `v` is paraunitary. -/
theorem householderBlock_isParaunitary {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) :
    IsParaunitary (householderBlock v) := by
  unfold IsParaunitary
  rw [paraConj_toLaurentMat_householderBlock]
  exact householderParaConj_mul_householderBlock hv

/-- **Determinant of a Degree-1 Householder Block (`det_toLaurentMat_householderBlock`):**
algebraically over `ℂ[T;T⁻¹]`, `det(V(v)(z)) = z^{-1}` for every unit vector `v`. -/
theorem det_toLaurentMat_householderBlock {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v) :
    (toLaurentMat (householderBlock v)).det = T (-1) := by
  have hrank1 : toLaurentMat (householderBlock v) =
      1 + Matrix.replicateCol Unit (fun i => (T (-1) - 1) * C (v i)) *
        Matrix.replicateRow Unit (fun j => C (star (v j))) := by
    rw [toLaurentMat_householderBlock]
    apply Matrix.ext; intro i j
    simp only [Matrix.add_apply, Matrix.one_apply, matToLMat_apply, Matrix.sub_apply,
      projMat_apply, zInvMat, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.sum_unique]
    by_cases hij : i = j
    · subst hij; simp [map_sub, map_mul]; ring
    · simp [hij, map_mul]; ring
  rw [hrank1, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : (star v) ⬝ᵥ v = 1 := (isUnitVec_iff_dot v).mp hv
  have hsum : (fun j => C (star (v j))) ⬝ᵥ (fun i => (T (-1) - 1) * C (v i)) = T (-1) - 1 := by
    unfold dotProduct
    have hterm : ∀ i : Fin M, C (star (v i)) * ((T (-1) - 1) * C (v i)) =
        (T (-1) - 1) * C (star (v i) * v i) := fun i => by
      rw [map_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
    change (T (-1) - 1) * C ((star v) ⬝ᵥ v) = T (-1) - 1
    rw [hdot, map_one, mul_one]
  rw [hsum]
  ring

/-- Evaluation determinant of a Householder block at any nonzero `z : ℂ` equals `z⁻¹`. -/
theorem det_evalCausal_householderBlock {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v)
    {z : ℂ} (hz : z ≠ 0) :
    (evalCausal (householderBlock v) z).det = z⁻¹ := by
  let u : ℂˣ := Units.mk0 z hz
  have hu : u.val = z := rfl
  rw [← hu, ← evalLMat_toLaurentMat]
  change ((evalLaurentHom u).mapMatrix (toLaurentMat (householderBlock v))).det = u.val⁻¹
  rw [← RingHom.map_det (evalLaurentHom u), det_toLaurentMat_householderBlock hv, evalLaurentHom_T]
  simp [u]

/-! ## Section 3: Soundness of Householder Cascades, Concrete Witnesses, `D4`, & `M = 2` Givens -/

/-- Householder lattice cascade `E(z) = (∏ v ∈ vs, V(v)(z)) * E₀`. -/
noncomputable def householderCascade {M : ℕ} (vs : List (Fin M → ℂ)) (E₀ : Mat M) : CausalFIR M :=
  (vs.map householderBlock).prod * Polynomial.C E₀

private theorem householderProd_isParaunitary {M : ℕ} (vs : List (Fin M → ℂ))
    (hvs : ∀ v ∈ vs, IsUnitVec v) :
    IsParaunitary (vs.map householderBlock).prod := by
  induction vs with
  | nil => simpa using isParaunitary_one
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact isParaunitary_mul (householderBlock_isParaunitary (hvs v (by simp)))
      (ih (fun w hw => hvs w (by simp [hw])))

private theorem householderProd_natDegree_le {M : ℕ} (vs : List (Fin M → ℂ)) :
    (vs.map householderBlock).prod.natDegree ≤ vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 := householderBlock_natDegree_le v
    omega

private theorem det_toLaurentMat_householderProd {M : ℕ} (vs : List (Fin M → ℂ))
    (hvs : ∀ v ∈ vs, IsUnitVec v) :
    (toLaurentMat (vs.map householderBlock).prod).det = T (-(vs.length : ℤ)) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, Matrix.det_mul]
    rw [det_toLaurentMat_householderBlock (hvs v (by simp)),
      ih (fun w hw => hvs w (by simp [hw])), ← T_add]
    congr 1; omega

/-- **Householder Cascade Soundness Theorem (`householderCascade_sound`):**
every cascade `(∏ v ∈ vs, V(v)(z)) * E₀` with unit vectors `vs` and unitary `E₀` is causal FIR
paraunitary, has degree `≤ vs.length`, has Laurent determinant `det(E₀) z^{-vs.length}`, and is
unitary everywhere on the unit circle. -/
theorem householderCascade_sound {M : ℕ} (vs : List (Fin M → ℂ)) (E₀ : Mat M)
    (hvs : ∀ v ∈ vs, IsUnitVec v) (hE₀ : IsUnitaryMat E₀) :
    IsParaunitary (householderCascade vs E₀) ∧
    (householderCascade vs E₀).natDegree ≤ vs.length ∧
    (toLaurentMat (householderCascade vs E₀)).det = C E₀.det * T (-(vs.length : ℤ)) ∧
    (∀ ω : ℝ, IsUnitaryMat (evalCausal (householderCascade vs E₀) (Complex.exp (Complex.I * ω)))) := by
  have hPU : IsParaunitary (householderCascade vs E₀) := by
    unfold householderCascade
    exact isParaunitary_mul (householderProd_isParaunitary vs hvs)
      ((isParaunitary_C_iff E₀).mpr hE₀)
  have hdeg : (householderCascade vs E₀).natDegree ≤ vs.length := by
    unfold householderCascade
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 := householderProd_natDegree_le vs
    rw [Polynomial.natDegree_C]
    omega
  have hdet : (toLaurentMat (householderCascade vs E₀)).det = C E₀.det * T (-(vs.length : ℤ)) := by
    unfold householderCascade
    rw [map_mul, Matrix.det_mul, toLaurentMat_C, det_toLaurentMat_householderProd vs hvs]
    have hdetE : (matToLMat M E₀).det = C E₀.det := (RingHom.map_det LaurentPolynomial.C E₀).symm
    rw [hdetE, mul_comm]
  refine ⟨hPU, hdeg, hdet, (isParaunitary_iff_unitCircle_unitary _).mp hPU⟩

/-- Evaluation determinant of a Householder cascade at any nonzero `z : ℂ`. -/
theorem householderCascade_eval_det {M : ℕ} (vs : List (Fin M → ℂ)) (E₀ : Mat M)
    (hvs : ∀ v ∈ vs, IsUnitVec v) {z : ℂ} (hz : z ≠ 0) :
    (evalCausal (householderCascade vs E₀) z).det = E₀.det * z⁻¹ ^ vs.length := by
  let u : ℂˣ := Units.mk0 z hz
  have hu : u.val = z := rfl
  rw [← hu, ← evalLMat_toLaurentMat]
  change ((evalLaurentHom u).mapMatrix (toLaurentMat (householderCascade vs E₀))).det =
    E₀.det * u.val⁻¹ ^ vs.length
  rw [← RingHom.map_det (evalLaurentHom u)]
  have hdet : (toLaurentMat (householderCascade vs E₀)).det = C E₀.det * T (-(vs.length : ℤ)) := by
    unfold householderCascade
    rw [map_mul, Matrix.det_mul, toLaurentMat_C, det_toLaurentMat_householderProd vs hvs]
    have hdetE : (matToLMat M E₀).det = C E₀.det := (RingHom.map_det LaurentPolynomial.C E₀).symm
    rw [hdetE, mul_comm]
  rw [hdet, map_mul, evalLaurentHom_C, evalLaurentHom_T]
  simp [u, zpow_neg, zpow_natCast]

private theorem coeff_householderBlock_mul_succ {M : ℕ} (v : Fin M → ℂ) (p : CausalFIR M) (n : ℕ) :
    (householderBlock v * p).coeff (n + 1) =
      (1 - projMat v) * p.coeff (n + 1) + projMat v * p.coeff n := by
  unfold householderBlock
  rw [add_mul, Polynomial.coeff_add, Polynomial.C_mul', Polynomial.coeff_smul,
    smul_eq_mul, mul_assoc,
    (Polynomial.commute_X (Polynomial.C (projMat v) * p)).eq]
  rw [Polynomial.coeff_mul_X, Polynomial.C_mul', Polynomial.coeff_smul, smul_eq_mul]

/-- First concrete rational unit vector `![1, 0]` for the 2-channel 3-stage witness. -/
noncomputable def witnessVec1 : Fin 2 → ℂ := ![(1 : ℂ), 0]

/-- Second concrete rational unit vector `![3/5, 4/5]` for the 2-channel 3-stage witness. -/
noncomputable def witnessVec2 : Fin 2 → ℂ := ![(3 / 5 : ℂ), (4 / 5 : ℂ)]

/-- Concrete 2×2 unitary rotation `[[3/5, -4/5], [4/5, 3/5]]` with determinant `1`. -/
noncomputable def witnessE0 : Mat 2 :=
  !![(3 / 5 : ℂ), -(4 / 5 : ℂ); (4 / 5 : ℂ), (3 / 5 : ℂ)]

/-- Explicit 2-channel 3-stage Householder causal FIR polyphase matrix. -/
noncomputable def witnessThreeStage : CausalFIR 2 :=
  householderCascade [witnessVec1, witnessVec2, witnessVec1] witnessE0

/-- Unit-norm verification for `witnessVec1`. -/
theorem witnessVec1_isUnit : IsUnitVec witnessVec1 := by
  unfold IsUnitVec vecNormSq witnessVec1
  norm_num [Fin.sum_univ_two, Complex.normSq_apply]

/-- Unit-norm verification for `witnessVec2`. -/
theorem witnessVec2_isUnit : IsUnitVec witnessVec2 := by
  unfold IsUnitVec vecNormSq witnessVec2
  norm_num [Fin.sum_univ_two, Complex.normSq_apply]

/-- Unitarity and unit determinant of `witnessE0`. -/
theorem witnessE0_unitary_det : IsUnitaryMat witnessE0 ∧ witnessE0.det = 1 := by
  have hc3 : (starRingEnd ℂ) (3 : ℂ) = 3 := by simpa using Complex.conj_ofReal (3 : ℝ)
  have hc4 : (starRingEnd ℂ) (4 : ℂ) = 4 := by simpa using Complex.conj_ofReal (4 : ℝ)
  have hc5 : (starRingEnd ℂ) (5 : ℂ) = 5 := by simpa using Complex.conj_ofReal (5 : ℝ)
  constructor
  · unfold IsUnitaryMat witnessE0
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        simp_rw [hc3, hc4, hc5]
        norm_num
  · unfold witnessE0
    norm_num [Matrix.det_fin_two]

/-- **Concrete 2-Channel 3-Stage Paraunitary Witness (`concrete_two_channel_three_stage_witness`):**
`witnessThreeStage` is causal FIR paraunitary (`Ẽ(z) E(z) = I₂`), has exact FIR degree `3`, and
satisfies `det E(z) = z^{-3}` algebraically and at all `z ≠ 0`. -/
theorem concrete_two_channel_three_stage_witness :
    IsParaunitary witnessThreeStage ∧
    witnessThreeStage.natDegree = 3 ∧
    (toLaurentMat witnessThreeStage).det = T (-3) ∧
    (∀ z : ℂ, z ≠ 0 → (evalCausal witnessThreeStage z).det = z⁻¹ ^ 3) := by
  have hvs : ∀ v ∈ ([witnessVec1, witnessVec2, witnessVec1] : List (Fin 2 → ℂ)), IsUnitVec v := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact witnessVec1_isUnit
    · exact witnessVec2_isUnit
    · exact witnessVec1_isUnit
  obtain ⟨hPU, hdeg_le, hdet, _⟩ :=
    householderCascade_sound [witnessVec1, witnessVec2, witnessVec1] witnessE0 hvs
      witnessE0_unitary_det.1
  have hdet' : (toLaurentMat witnessThreeStage).det = T (-3) := by
    simpa [witnessThreeStage, witnessE0_unitary_det.2] using hdet
  have hcoeff3 : witnessThreeStage.coeff 3 =
      projMat witnessVec1 * projMat witnessVec2 * projMat witnessVec1 * witnessE0 := by
    unfold witnessThreeStage householderCascade
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hdeg_p2 : (householderBlock witnessVec2 * householderBlock witnessVec1 *
        Polynomial.C witnessE0).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, add_zero]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 := householderBlock_natDegree_le witnessVec2
      have h2 := householderBlock_natDegree_le witnessVec1
      omega
    have hdeg_p1 : (householderBlock witnessVec1 * Polynomial.C witnessE0).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, add_zero]
      exact householderBlock_natDegree_le witnessVec1
    have h0_p1 : (householderBlock witnessVec1 * Polynomial.C witnessE0).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h0_p2 : (householderBlock witnessVec2 * (householderBlock witnessVec1 *
        Polynomial.C witnessE0)).coeff 3 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have := Polynomial.natDegree_mul_le (p := householderBlock witnessVec2)
          (q := householderBlock witnessVec1 * Polynomial.C witnessE0)
        have := householderBlock_natDegree_le witnessVec2
        omega)
    rw [mul_assoc (householderBlock witnessVec1),
      mul_assoc (householderBlock witnessVec2)]
    rw [coeff_householderBlock_mul_succ, h0_p2, Matrix.mul_zero, zero_add]
    rw [coeff_householderBlock_mul_succ, h0_p1, Matrix.mul_zero, zero_add]
    rw [coeff_householderBlock_mul_succ, Polynomial.coeff_C_succ, Matrix.mul_zero, zero_add,
      Polynomial.coeff_C_zero, Matrix.mul_assoc, Matrix.mul_assoc]
  have h3_ne : witnessThreeStage.coeff 3 ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    rw [hcoeff3] at h00
    simp only [Matrix.zero_apply, Matrix.mul_apply, projMat_apply, witnessVec1, witnessVec2,
      witnessE0, Fin.sum_univ_two] at h00
    norm_num at h00
  have hdeg_ge : 3 ≤ witnessThreeStage.natDegree := Polynomial.le_natDegree_of_ne_zero h3_ne
  have hdeg_eq : witnessThreeStage.natDegree = 3 := le_antisymm hdeg_le hdeg_ge
  refine ⟨hPU, hdeg_eq, hdet', fun z hz => ?_⟩
  rw [witnessThreeStage, householderCascade_eval_det _ _ hvs hz, witnessE0_unitary_det.2, one_mul]
  simp

/-- Daubechies `D4` orthonormal scaling filter tap `(h₀, h₁, h₂, h₃)`. -/
noncomputable def d4ScalingTap : Fin 4 → ℝ
  | 0 => (1 + Real.sqrt 3) / (4 * Real.sqrt 2)
  | 1 => (3 + Real.sqrt 3) / (4 * Real.sqrt 2)
  | 2 => (3 - Real.sqrt 3) / (4 * Real.sqrt 2)
  | 3 => (1 - Real.sqrt 3) / (4 * Real.sqrt 2)

/-- Constant tap `E₀` of the Daubechies `D4` `2 × 2` polyphase matrix. -/
noncomputable def d4PolyphaseTap0 : Mat 2 :=
  !![(d4ScalingTap 0 : ℂ), (d4ScalingTap 1 : ℂ);
     (d4ScalingTap 3 : ℂ), -(d4ScalingTap 2 : ℂ)]

/-- Delay-1 tap `E₁` of the Daubechies `D4` `2 × 2` polyphase matrix. -/
noncomputable def d4PolyphaseTap1 : Mat 2 :=
  !![(d4ScalingTap 2 : ℂ), (d4ScalingTap 3 : ℂ);
     (d4ScalingTap 1 : ℂ), -(d4ScalingTap 0 : ℂ)]

/-- Daubechies `D4` `2`-channel causal FIR polyphase matrix `E_{D4}(z) = E₀ + E₁ z^{-1}`. -/
noncomputable def d4Polyphase : CausalFIR 2 :=
  Polynomial.C d4PolyphaseTap0 + Polynomial.X * Polynomial.C d4PolyphaseTap1

/-- Unit vector `v_{D4} = [(√3 - 1)/(2√2), (√3 + 1)/(2√2)]` factoring `D4`. -/
noncomputable def d4UnitVec : Fin 2 → ℂ :=
  ![(((Real.sqrt 3 - 1) / (2 * Real.sqrt 2) : ℝ) : ℂ),
    (((Real.sqrt 3 + 1) / (2 * Real.sqrt 2) : ℝ) : ℂ)]

/-- Unitary `2 × 2` Haar/Hadamard matrix `H₂ = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def d4HaarMat : Mat 2 :=
  !![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ);
     ((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- Unit-norm verification for `d4UnitVec`. -/
theorem d4UnitVec_isUnit : IsUnitVec d4UnitVec := by
  unfold IsUnitVec vecNormSq d4UnitVec
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hs2_ne]
  nlinarith [hs2, hs3]

/-- Unitarity and determinant `-1` of `d4HaarMat`. -/
theorem d4HaarMat_unitary_det : IsUnitaryMat d4HaarMat ∧ d4HaarMat.det = -1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hs2
  have hs2c_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_ne
  constructor
  · unfold IsUnitaryMat d4HaarMat
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        try (field_simp [hs2c_ne]; rw [hs2c]; norm_num)
  · unfold d4HaarMat
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hs2c_ne]
    rw [hs2c]; norm_num

/-- **Daubechies `D4` Householder Lattice Factorization (`d4Polyphase_factorization`):**
the Daubechies `D4` polyphase matrix equals the `1`-stage Householder cascade
`V(v_{D4})(z) * H₂`, is causal FIR paraunitary, and has determinant `-z^{-1}`. -/
theorem d4Polyphase_factorization :
    d4Polyphase = householderCascade [d4UnitVec] d4HaarMat ∧
    IsParaunitary d4Polyphase ∧
    (toLaurentMat d4Polyphase).det = -T (-1) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hstar0 : star (d4UnitVec 0) = d4UnitVec 0 := Complex.conj_ofReal _
  have hstar1 : star (d4UnitVec 1) = d4UnitVec 1 := Complex.conj_ofReal _
  have hP : projMat d4UnitVec * d4HaarMat = d4PolyphaseTap1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, projMat_apply, Fin.sum_univ_two, hstar0, hstar1]
        simp [d4UnitVec, d4HaarMat, d4PolyphaseTap1, d4ScalingTap]
        field_simp [hs2_ne]
        ring_nf
        try rw [hs2]
        try rw [hs3]
        ring
  have hQ : (1 - projMat d4UnitVec) * d4HaarMat = d4PolyphaseTap0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hP]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      · simp [d4HaarMat, d4PolyphaseTap1, d4PolyphaseTap0, d4ScalingTap]
        field_simp [hs2_ne]
        ring
  have hfac : d4Polyphase = householderCascade [d4UnitVec] d4HaarMat := by
    unfold d4Polyphase householderCascade householderBlock
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      add_mul, mul_assoc]
    rw [← Polynomial.C_mul, hQ, ← Polynomial.C_mul, hP]
  have hsound := householderCascade_sound [d4UnitVec] d4HaarMat
    (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact d4UnitVec_isUnit)
    d4HaarMat_unitary_det.1
  rw [← hfac] at hsound
  refine ⟨hfac, hsound.1, ?_⟩
  have hdet := hsound.2.2.1
  rw [List.length_singleton, d4HaarMat_unitary_det.2, map_neg, map_one] at hdet
  simpa using hdet

/-- Planar unit vector `[cos θ, sin θ] : Fin 2 → ℂ` for `M = 2` Givens specialization. -/
noncomputable def planarUnitVec (θ : ℝ) : Fin 2 → ℂ :=
  ![((Real.cos θ : ℝ) : ℂ), ((Real.sin θ : ℝ) : ℂ)]

/-- Every `planarUnitVec θ` is a unit vector by `cos² θ + sin² θ = 1`. -/
theorem planarUnitVec_isUnit (θ : ℝ) : IsUnitVec (planarUnitVec θ) := by
  unfold IsUnitVec vecNormSq planarUnitVec
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

/-- `2 × 2` complex Givens planar rotation matrix `R(θ)`. -/
noncomputable def givensRot (θ : ℝ) : Mat 2 :=
  !![((Real.cos θ : ℝ) : ℂ), -((Real.sin θ : ℝ) : ℂ);
     ((Real.sin θ : ℝ) : ℂ), ((Real.cos θ : ℝ) : ℂ)]

/-- Diagonal delay matrix `diag(z^{-1}, 1)` for `M = 2` planar Givens lattices. -/
noncomputable def diagDelayZ : CausalFIR 2 :=
  Polynomial.C !![(0 : ℂ), 0; 0, 1] + Polynomial.X * Polynomial.C !![(1 : ℂ), 0; 0, 0]

/-- Conjugate transpose of a real-angle Givens rotation equals `givensRot (-θ)`. -/
theorem givensRot_conjTranspose (θ : ℝ) : (givensRot θ)ᴴ = givensRot (-θ) := by
  have hccos : (starRingEnd ℂ) (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal, Complex.ofReal_cos]
  have hcsin : (starRingEnd ℂ) (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal, Complex.ofReal_sin]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    · simp [Matrix.conjTranspose_apply, givensRot]
      try simp only [hccos]
      try simp only [hcsin]

/-- Group composition law `givensRot θ₁ * givensRot θ₂ = givensRot (θ₁ + θ₂)`. -/
theorem givensRot_mul (θ₁ θ₂ : ℝ) : givensRot θ₁ * givensRot θ₂ = givensRot (θ₁ + θ₂) := by
  have hrhs : givensRot (θ₁ + θ₂) =
      !![((Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ : ℝ) : ℂ),
         -((Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂ : ℝ) : ℂ);
         ((Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂ : ℝ) : ℂ),
         ((Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ : ℝ) : ℂ)] := by
    simp only [givensRot, Real.cos_add, Real.sin_add]
  rw [hrhs]
  unfold givensRot
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring

/-- `givensRot θ` is unitary with determinant `1`. -/
theorem givensRot_unitary_det (θ : ℝ) : IsUnitaryMat (givensRot θ) ∧ (givensRot θ).det = 1 := by
  have htrig : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  constructor
  · unfold IsUnitaryMat
    rw [givensRot_conjTranspose, givensRot_mul, neg_add_cancel]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [givensRot]
  · unfold givensRot
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination htrig

/-- **`M = 2` Givens / Planar Rotation Specialization (`householderBlock_planarUnitVec_eq_givens`):**
every degree-1 Householder block on a real planar unit vector `[cos θ, sin θ]` equals the
sandwich `R(θ) * diag(z^{-1}, 1) * R(-θ)`. -/
theorem householderBlock_planarUnitVec_eq_givens (θ : ℝ) :
    householderBlock (planarUnitVec θ) =
      Polynomial.C (givensRot θ) * diagDelayZ * Polynomial.C (givensRot (-θ)) := by
  have hccos : (starRingEnd ℂ) (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal, Complex.ofReal_cos]
  have hcsin : (starRingEnd ℂ) (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal, Complex.ofReal_sin]
  have hctrig : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have h0 : 1 - projMat (planarUnitVec θ) =
      givensRot θ * !![(0 : ℂ), 0; 0, 1] * givensRot (-θ) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j
    · simp [projMat_apply, planarUnitVec, givensRot, Matrix.mul_apply, Fin.sum_univ_two]
      try simp only [hccos]
      rw [sub_eq_iff_eq_add, add_comm]
      simpa [sq] using hctrig.symm
    · simp [projMat_apply, planarUnitVec, givensRot, Matrix.mul_apply, Fin.sum_univ_two]
      try simp only [hcsin]
      ring
    · simp [projMat_apply, planarUnitVec, givensRot, Matrix.mul_apply, Fin.sum_univ_two]
      try simp only [hccos]
      ring
    · simp [projMat_apply, planarUnitVec, givensRot, Matrix.mul_apply, Fin.sum_univ_two]
      try simp only [hcsin]
      rw [sub_eq_iff_eq_add]
      simpa [sq] using hctrig.symm
  have h1 : projMat (planarUnitVec θ) =
      givensRot θ * !![(1 : ℂ), 0; 0, 0] * givensRot (-θ) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      · simp [projMat_apply, planarUnitVec, givensRot, Matrix.mul_apply, Fin.sum_univ_two]
        try simp only [hccos]
        try simp only [hcsin]
        try simp
  unfold householderBlock diagDelayZ
  rw [h0, h1]
  have hcomm1 : Polynomial.X * Polynomial.C (givensRot θ) =
      Polynomial.C (givensRot θ) * Polynomial.X :=
    (Polynomial.commute_X (Polynomial.C (givensRot θ))).eq
  simp only [mul_add, add_mul, mul_assoc, ← Polynomial.C_mul]
  congr 1
  rw [Polynomial.C_mul, ← mul_assoc Polynomial.X, hcomm1, mul_assoc]

/-! ## Section 4: DVN '88 Householder Lattice Completeness Theorem -/

/-- Matrix rank over `ℂ`, defined as `A.rank` (`finrank ℂ (LinearMap.range A.mulVecLin)`). -/
noncomputable def matRank {M : ℕ} (A : Mat M) : ℕ :=
  A.rank

/-- Rank of an `M × M` complex matrix is at most `M`. -/
theorem matRank_le {M : ℕ} (A : Mat M) : matRank A ≤ M :=
  Matrix.rank_le_width A

/-- An `M × M` matrix has rank `0` iff it is the zero matrix. -/
theorem matRank_eq_zero_iff {M : ℕ} (A : Mat M) : matRank A = 0 ↔ A = 0 := by
  constructor
  · intro h
    unfold matRank Matrix.rank at h
    rw [Submodule.finrank_eq_zero] at h
    apply Matrix.ext; intro i j
    have hv : A.mulVec (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [h, Submodule.mem_bot] at hv
    have hvi := congrFun hv i
    simpa [Matrix.mulVec_single, Pi.zero_apply] using hvi
  · intro h; subst h; simp [matRank]

/-- Left multiplication by `I_M - v vᴴ` strictly reduces rank whenever `v` is a unit vector
lying in the column space of `A`. -/
theorem matRank_sub_projMat_mul_lt {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v)
    {A : Mat M} (hv_range : ∃ w : Fin M → ℂ, A.mulVec w = v) :
    matRank ((1 - projMat v) * A) < matRank A := by
  let R : Submodule ℂ (Fin M → ℂ) := LinearMap.range A.mulVecLin
  let φ : R →ₗ[ℂ] (Fin M → ℂ) := (1 - projMat v).mulVecLin.comp R.subtype
  have hrange : LinearMap.range φ = LinearMap.range ((1 - projMat v) * A).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨⟨x, ⟨w, rfl⟩⟩, rfl⟩
      refine ⟨w, ?_⟩
      change ((1 - projMat v) * A).mulVec w = (1 - projMat v).mulVec (A.mulVec w)
      rw [Matrix.mulVec_mulVec]
    · rintro ⟨w, rfl⟩
      refine ⟨⟨A.mulVec w, ⟨w, rfl⟩⟩, ?_⟩
      change (1 - projMat v).mulVec (A.mulVec w) = ((1 - projMat v) * A).mulVec w
      rw [Matrix.mulVec_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange] at hrn
  have hv_mem : v ∈ R := by
    rcases hv_range with ⟨w, hw⟩
    exact ⟨w, hw⟩
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by
    rw [Nat.pos_iff_ne_zero]
    intro hzero
    rw [Submodule.finrank_eq_zero] at hzero
    have hmem : (⟨v, hv_mem⟩ : R) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]
      change (1 - projMat v).mulVec v = 0
      exact sub_projMat_mulVec_self hv
    rw [hzero, Submodule.mem_bot] at hmem
    have hv0 : v = 0 := congrArg Subtype.val hmem
    exact hv.ne_zero hv0
  change Module.finrank ℂ (LinearMap.range ((1 - projMat v) * A).mulVecLin) <
    Module.finrank ℂ R
  omega

/-- From `Ẽ(z) E(z) = I_M` and `deg E = d ≥ 1`, the constant and leading taps satisfy
`E_0ᴴ * E_d = 0`. -/
theorem leading_ortho_of_isParaunitary {M : ℕ} (E : CausalFIR M) (hPU : IsParaunitary E)
    (hd : 1 ≤ E.natDegree) :
    (E.coeff 0)ᴴ * E.coeff E.natDegree = 0 := by
  let d := E.natDegree
  have hcoeff := congrArg (fun A => lcoeff A (-(d : ℤ))) hPU
  have h1 : lcoeff (1 : LMat M) (-(d : ℤ)) = 0 := by
    rw [lcoeff_one]
    have hne : -(d : ℤ) ≠ 0 := by omega
    simp [hne]
  rw [lcoeff_paraConj_mul_toLaurentMat E E (le_refl d) (le_refl d) (-(d : ℤ)), h1] at hcoeff
  have hsum : (∑ k ∈ Finset.range (d + 1),
      if 0 ≤ (k : ℤ) - -(d : ℤ) then (E.coeff k)ᴴ * E.coeff ((k : ℤ) - -(d : ℤ)).toNat else 0) =
      (E.coeff 0)ᴴ * E.coeff d := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hkne
      have hnonneg : 0 ≤ (k : ℤ) - -(d : ℤ) := by omega
      have hgt : d < ((k : ℤ) - -(d : ℤ)).toNat := by omega
      simp only [hnonneg, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Matrix.mul_zero]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
  rw [hsum] at hcoeff
  exact hcoeff

/-- From `E_0ᴴ * E_d = 0` and `E_d ≠ 0`, extract a unit vector `v` in `range(E_d)` satisfying
`projMat v * E_0 = 0`. -/
theorem extract_unitVec_of_isParaunitary {M : ℕ} (E : CausalFIR M) (hPU : IsParaunitary E)
    (hd : 1 ≤ E.natDegree) :
    ∃ v : Fin M → ℂ, IsUnitVec v ∧ projMat v * E.coeff 0 = 0 ∧
      ∃ w : Fin M → ℂ, (E.coeff E.natDegree).mulVec w = v := by
  have hne : E ≠ 0 := by
    intro h0
    rw [h0] at hd
    simp at hd
  have hlead : E.coeff E.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hex_entry : ∃ i₀ j₀ : Fin M, E.coeff E.natDegree i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hlead
    apply Matrix.ext; intro i j
    exact h i j
  rcases hex_entry with ⟨i₀, j₀, hij⟩
  let u : Fin M → ℂ := (E.coeff E.natDegree).mulVec (Pi.single j₀ 1)
  have hu_i0 : u i₀ ≠ 0 := by
    simpa [u, Matrix.mulVec_single] using hij
  have hns_pos : 0 < vecNormSq u := by
    unfold vecNormSq
    have hmem : Complex.normSq (u i₀) ≤ ∑ i : Fin M, Complex.normSq (u i) :=
      Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (u i)) (Finset.mem_univ i₀)
    have hpos : 0 < Complex.normSq (u i₀) := Complex.normSq_pos.mpr hu_i0
    linarith
  let r : ℝ := Real.sqrt (vecNormSq u)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
  let v : Fin M → ℂ := fun i => ((r⁻¹ : ℝ) : ℂ) * u i
  have hv_unit : IsUnitVec v := by
    unfold IsUnitVec vecNormSq
    have hterm : ∀ i : Fin M, Complex.normSq (v i) = (r⁻¹) ^ 2 * Complex.normSq (u i) := by
      intro i
      simp only [v, map_mul, Complex.normSq_ofReal]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change (r⁻¹) ^ 2 * vecNormSq u = 1
    have hr2 : r ^ 2 = vecNormSq u := Real.sq_sqrt (le_of_lt hns_pos)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    field_simp [hr_ne]
    exact hr2.symm
  have hortho : (E.coeff 0)ᴴ * E.coeff E.natDegree = 0 :=
    leading_ortho_of_isParaunitary E hPU hd
  have hu_ortho : ((E.coeff 0)ᴴ).mulVec u = 0 := by
    simp only [u, Matrix.mulVec_mulVec, hortho, Matrix.zero_mulVec]
  have hv_ortho : ((E.coeff 0)ᴴ).mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, v, Pi.zero_apply]
    have hmul : (∑ j : Fin M, (E.coeff 0)ᴴ i j * (((r⁻¹ : ℝ) : ℂ) * u j)) =
        ((r⁻¹ : ℝ) : ℂ) * ((E.coeff 0)ᴴ).mulVec u i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hmul, hu_ortho, Pi.zero_apply, mul_zero]
  have hproj_zero : projMat v * E.coeff 0 = 0 := by
    apply Matrix.ext; intro a b
    simp only [Matrix.mul_apply, projMat_apply, Matrix.zero_apply]
    have hrow := congrFun hv_ortho b
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply] at hrow
    have hconj := congrArg star hrow
    simp only [star_sum, star_mul', star_star, star_zero] at hconj
    have hconj' : (∑ k : Fin M, E.coeff 0 k b * star (v k)) = 0 := hconj
    have hfac : (∑ k : Fin M, v a * star (v k) * E.coeff 0 k b) =
        v a * ∑ k : Fin M, E.coeff 0 k b * star (v k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hfac, hconj', mul_zero]
  refine ⟨v, hv_unit, hproj_zero, ((r⁻¹ : ℝ) : ℂ) • Pi.single j₀ 1, ?_⟩
  rw [Matrix.mulVec_smul]
  ext i
  simp [u, v, smul_eq_mul]

/-- One-step causal Householder extraction `E' = (I - v vᴴ) E + divX ((v vᴴ) E)`. -/
noncomputable def peelHouseholder {M : ℕ} (v : Fin M → ℂ) (E : CausalFIR M) : CausalFIR M :=
  Polynomial.C (1 - projMat v) * E + Polynomial.divX (Polynomial.C (projMat v) * E)

/-- Exact reconstruction identity `V(v)(z) * E'(z) = E(z)` whenever `projMat v * E_0 = 0`. -/
theorem householderBlock_mul_peelHouseholder {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v)
    {E : CausalFIR M} (h0 : projMat v * E.coeff 0 = 0) :
    householderBlock v * peelHouseholder v E = E := by
  unfold householderBlock peelHouseholder
  set P := projMat v
  set Q := 1 - P
  have hQQ : Q * Q = Q := sub_projMat_idem hv
  have hQP : Q * P = 0 := sub_projMat_mul_projMat hv
  have hPQ : P * Q = 0 := projMat_mul_sub_projMat hv
  have hPP : P * P = P := projMat_mul_projMat_of_unit hv
  have hQaddP : Q + P = 1 := sub_add_cancel 1 P
  have hc0 : (Polynomial.C P * E).coeff 0 = 0 := by
    rw [Polynomial.C_mul', Polynomial.coeff_smul, smul_eq_mul, h0]
  have hdiv : Polynomial.X * Polynomial.divX (Polynomial.C P * E) = Polynomial.C P * E := by
    have hx := Polynomial.X_mul_divX_add (Polynomial.C P * E)
    rw [hc0, map_zero, add_zero] at hx
    exact hx
  have h1 : Polynomial.C Q * Polynomial.divX (Polynomial.C P * E) = 0 := by
    rw [← Polynomial.divX_C_mul, ← mul_assoc, ← Polynomial.C_mul, hQP, map_zero,
      zero_mul, Polynomial.divX_zero]
  have h2 : (Polynomial.X * Polynomial.C P) * (Polynomial.C Q * E) = 0 := by
    rw [mul_assoc, ← mul_assoc (Polynomial.C P), ← Polynomial.C_mul, hPQ,
      map_zero, zero_mul, mul_zero]
  have h3 : (Polynomial.X * Polynomial.C P) * Polynomial.divX (Polynomial.C P * E) =
      Polynomial.C P * E := by
    calc (Polynomial.X * Polynomial.C P) * Polynomial.divX (Polynomial.C P * E)
        = (Polynomial.C P * Polynomial.X) * Polynomial.divX (Polynomial.C P * E) := by
          rw [(Polynomial.commute_X (Polynomial.C P)).eq]
      _ = Polynomial.C P * (Polynomial.X * Polynomial.divX (Polynomial.C P * E)) := by
          rw [mul_assoc]
      _ = Polynomial.C P * (Polynomial.C P * E) := by rw [hdiv]
      _ = (Polynomial.C P * Polynomial.C P) * E := by rw [← mul_assoc]
      _ = Polynomial.C P * E := by rw [← Polynomial.C_mul, hPP]
  calc (Polynomial.C Q + Polynomial.X * Polynomial.C P) *
        (Polynomial.C Q * E + Polynomial.divX (Polynomial.C P * E))
      = Polynomial.C Q * (Polynomial.C Q * E) +
          Polynomial.C Q * Polynomial.divX (Polynomial.C P * E) +
          ((Polynomial.X * Polynomial.C P) * (Polynomial.C Q * E) +
          (Polynomial.X * Polynomial.C P) * Polynomial.divX (Polynomial.C P * E)) := by
        rw [add_mul, mul_add, mul_add]
    _ = Polynomial.C Q * E + 0 + (0 + Polynomial.C P * E) := by
        rw [← mul_assoc, ← Polynomial.C_mul, hQQ, h1, h2, h3]
    _ = Polynomial.C (Q + P) * E := by rw [add_zero, zero_add, map_add, add_mul]
    _ = E := by rw [hQaddP, map_one, one_mul]

/-- `peelHouseholder v E` preserves paraunitarity when `IsUnitVec v` and `projMat v * E_0 = 0`. -/
theorem peelHouseholder_isParaunitary {M : ℕ} {v : Fin M → ℂ} (hv : IsUnitVec v)
    {E : CausalFIR M} (hPU : IsParaunitary E) (h0 : projMat v * E.coeff 0 = 0) :
    IsParaunitary (peelHouseholder v E) := by
  have hmul : toLaurentMat (householderBlock v) * toLaurentMat (peelHouseholder v E) =
      toLaurentMat E := by
    rw [← map_mul, householderBlock_mul_peelHouseholder hv h0]
  have hpeel : toLaurentMat (peelHouseholder v E) = householderParaConj v * toLaurentMat E := by
    calc toLaurentMat (peelHouseholder v E)
        = (householderParaConj v * toLaurentMat (householderBlock v)) *
            toLaurentMat (peelHouseholder v E) := by
          rw [householderParaConj_mul_householderBlock hv, Matrix.one_mul]
      _ = householderParaConj v * (toLaurentMat (householderBlock v) *
            toLaurentMat (peelHouseholder v E)) := by rw [Matrix.mul_assoc]
      _ = householderParaConj v * toLaurentMat E := by rw [hmul]
  unfold IsParaunitary
  rw [hpeel, paraConj_mul, paraConj_householderParaConj]
  have hVV : toLaurentMat (householderBlock v) * householderParaConj v = 1 :=
    householderBlock_mul_householderParaConj hv
  calc (paraConj (toLaurentMat E) * toLaurentMat (householderBlock v)) *
        (householderParaConj v * toLaurentMat E)
      = paraConj (toLaurentMat E) *
          (toLaurentMat (householderBlock v) * householderParaConj v) * toLaurentMat E := by
        simp only [Matrix.mul_assoc]
    _ = paraConj (toLaurentMat E) * toLaurentMat E := by rw [hVV, Matrix.mul_one]
    _ = 1 := hPU

/-- Coefficients of `peelHouseholder v E` at index `k`: `Q E_k + P E_{k+1}`. -/
theorem peelHouseholder_coeff {M : ℕ} (v : Fin M → ℂ) (E : CausalFIR M) (k : ℕ) :
    (peelHouseholder v E).coeff k =
      (1 - projMat v) * E.coeff k + projMat v * E.coeff (k + 1) := by
  unfold peelHouseholder
  rw [Polynomial.coeff_add, Polynomial.coeff_divX, Polynomial.C_mul', Polynomial.C_mul',
    Polynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul, smul_eq_mul]

/-- `peelHouseholder` never increases `natDegree`. -/
theorem peelHouseholder_natDegree_le {M : ℕ} (v : Fin M → ℂ) (E : CausalFIR M) :
    (peelHouseholder v E).natDegree ≤ E.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
  rw [peelHouseholder_coeff]
  have hk1 : E.natDegree < k + 1 := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, Polynomial.coeff_eq_zero_of_natDegree_lt hk1,
    Matrix.mul_zero, Matrix.mul_zero, add_zero]

/-- Weighted DVN '88 induction measure `(deg E - 1) * M + rank(E_{deg E})` (0 when `deg E = 0`). -/
noncomputable def dvnMeasure (M : ℕ) (E : CausalFIR M) : ℕ :=
  if E.natDegree = 0 then 0 else (E.natDegree - 1) * M + matRank (E.coeff E.natDegree)

/-- Upper bound `dvnMeasure M E ≤ M * E.natDegree`. -/
theorem dvnMeasure_le_mul_natDegree (M : ℕ) (E : CausalFIR M) :
    dvnMeasure M E ≤ M * E.natDegree := by
  unfold dvnMeasure
  split_ifs with h0
  · simp [h0]
  · have hr := matRank_le (E.coeff E.natDegree)
    have hd : 1 ≤ E.natDegree := Nat.pos_of_ne_zero h0
    calc (E.natDegree - 1) * M + matRank (E.coeff E.natDegree)
        ≤ (E.natDegree - 1) * M + M := by omega
      _ = E.natDegree * M := by
        cases hdeg : E.natDegree with
        | zero => exfalso; omega
        | succ d => simp [Nat.succ_mul, Nat.add_comm]
      _ = M * E.natDegree := Nat.mul_comm _ _

/-- **DVN '88 Completeness Theorem (`dvn88_householder_factorization_completeness`):**
for EVERY `M ≥ 1` and EVERY causal FIR paraunitary matrix `E` of degree `≤ N`, there exist unit
vectors `v₁, ..., v_K` with `K ≤ M * N` and a unitary matrix `E₀` (`E₀ᴴ E₀ = 1`) such that
`E = (∏_{i=1}^K V(v_i)) * E₀`. -/
theorem dvn88_householder_factorization_completeness {M : ℕ} (_hM : 0 < M) (N : ℕ)
    (E : CausalFIR M) (hdeg : E.natDegree ≤ N) (hPU : IsParaunitary E) :
    ∃ (vs : List (Fin M → ℂ)) (E₀ : Mat M),
      vs.length ≤ M * N ∧
      (∀ v ∈ vs, IsUnitVec v) ∧
      IsUnitaryMat E₀ ∧
      E = householderCascade vs E₀ := by
  have hind : ∀ m : ℕ, ∀ F : CausalFIR M,
      dvnMeasure M F ≤ m → IsParaunitary F →
      ∃ (vs : List (Fin M → ℂ)) (E₀ : Mat M),
        vs.length ≤ dvnMeasure M F ∧
        (∀ v ∈ vs, IsUnitVec v) ∧
        IsUnitaryMat E₀ ∧
        F = householderCascade vs E₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro F hmF hPF
      by_cases hd0 : F.natDegree = 0
      · have hFc : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hF0_unit : IsUnitaryMat (F.coeff 0) := by
          rw [hFc, isParaunitary_C_iff] at hPF
          exact hPF
        refine ⟨[], F.coeff 0, Nat.zero_le _, by simp, hF0_unit, ?_⟩
        unfold householderCascade
        simpa using hFc
      · have hd1 : 1 ≤ F.natDegree := Nat.pos_of_ne_zero hd0
        obtain ⟨v, hv_unit, hv0, hw⟩ := extract_unitVec_of_isParaunitary F hPF hd1
        let F' := peelHouseholder v F
        have hPF' : IsParaunitary F' := peelHouseholder_isParaunitary hv_unit hPF hv0
        have hdeg' : F'.natDegree ≤ F.natDegree := peelHouseholder_natDegree_le v F
        have hFd_coeff : F'.coeff F.natDegree = (1 - projMat v) * F.coeff F.natDegree := by
          rw [peelHouseholder_coeff]
          have hgt : F.natDegree < F.natDegree + 1 := Nat.lt_succ_self _
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Matrix.mul_zero, add_zero]
        have hmeas_lt : dvnMeasure M F' < dvnMeasure M F := by
          by_cases hd'_eq : F'.natDegree = F.natDegree
          · have hrank_lt :
                matRank (F'.coeff F.natDegree) < matRank (F.coeff F.natDegree) := by
              rw [hFd_coeff]
              exact matRank_sub_projMat_mul_lt hv_unit hw
            have h1 : dvnMeasure M F' =
                (F.natDegree - 1) * M + matRank (F'.coeff F.natDegree) := by
              unfold dvnMeasure
              split_ifs
              · exfalso; omega
              · rw [hd'_eq]
            have h2 : dvnMeasure M F =
                (F.natDegree - 1) * M + matRank (F.coeff F.natDegree) := by
              unfold dvnMeasure
              split_ifs
              rfl
            omega
          · have hdeg'_lt : F'.natDegree < F.natDegree := lt_of_le_of_ne hdeg' hd'_eq
            have hF_ne : F ≠ 0 := by intro h0; rw [h0] at hd1; simp at hd1
            have hlead_ne : F.coeff F.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_ne
            have hrank_pos : 0 < matRank (F.coeff F.natDegree) := by
              by_contra hr0
              have : matRank (F.coeff F.natDegree) = 0 := by omega
              exact hlead_ne ((matRank_eq_zero_iff _).mp this)
            have hmeas'_le : dvnMeasure M F' ≤ M * F'.natDegree :=
              dvnMeasure_le_mul_natDegree M F'
            have hmul_le : M * F'.natDegree ≤ (F.natDegree - 1) * M := by
              rw [Nat.mul_comm M F'.natDegree]
              exact Nat.mul_le_mul_right M (by omega)
            have hF_meas : dvnMeasure M F =
                (F.natDegree - 1) * M + matRank (F.coeff F.natDegree) := by
              unfold dvnMeasure
              split_ifs
              rfl
            have hle : dvnMeasure M F' ≤ (F.natDegree - 1) * M := hmeas'_le.trans hmul_le
            rw [hF_meas]
            omega
        have hmF' : dvnMeasure M F' ≤ m - 1 := by omega
        obtain ⟨vs', E₀, hlen', hvs', hE₀, hfac'⟩ := ih (m - 1) (by
          have hpos : 0 < dvnMeasure M F := by
            unfold dvnMeasure
            have hF_ne : F ≠ 0 := by intro h0; rw [h0] at hd1; simp at hd1
            have hlead_ne : F.coeff F.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_ne
            have hrank_pos : 0 < matRank (F.coeff F.natDegree) := by
              by_contra hr0
              have : matRank (F.coeff F.natDegree) = 0 := by omega
              exact hlead_ne ((matRank_eq_zero_iff _).mp this)
            simp only [hd0, ↓reduceIte]
            omega
          omega) F' hmF' hPF'
        refine ⟨v :: vs', E₀, ?_, ?_, hE₀, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro w hw_mem
          simp only [List.mem_cons] at hw_mem
          rcases hw_mem with rfl | hw_tail
          · exact hv_unit
          · exact hvs' w hw_tail
        · have hrec := householderBlock_mul_peelHouseholder hv_unit hv0
          calc F = householderBlock v * F' := hrec.symm
            _ = householderBlock v * householderCascade vs' E₀ := by rw [hfac']
            _ = householderCascade (v :: vs') E₀ := by
              unfold householderCascade
              simp [List.map_cons, List.prod_cons, mul_assoc]
  obtain ⟨vs, E₀, hlen, hvs, hE₀, hfac⟩ := hind (dvnMeasure M E) E (le_refl _) hPU
  have hle_MN : vs.length ≤ M * N :=
    hlen.trans ((dvnMeasure_le_mul_natDegree M E).trans (Nat.mul_le_mul_left M hdeg))
  exact ⟨vs, E₀, hle_MN, hvs, hE₀, hfac⟩

/-- **Vaidyanathan–DVN '88 Characterization (`vaidyanathan_householder_lattice_iff`):**
for `M ≥ 1`, a degree-`≤ N` causal FIR matrix `E` is paraunitary iff it factors as a Householder
cascade of length `≤ M * N` followed by a unitary matrix `E₀`. -/
theorem vaidyanathan_householder_lattice_iff {M : ℕ} (hM : 0 < M) (N : ℕ) (E : CausalFIR M)
    (hdeg : E.natDegree ≤ N) :
    IsParaunitary E ↔
      ∃ (vs : List (Fin M → ℂ)) (E₀ : Mat M),
        vs.length ≤ M * N ∧
        (∀ v ∈ vs, IsUnitVec v) ∧
        IsUnitaryMat E₀ ∧
        E = householderCascade vs E₀ := by
  constructor
  · exact fun hPU => dvn88_householder_factorization_completeness hM N E hdeg hPU
  · rintro ⟨vs, E₀, _, hvs, hE₀, rfl⟩
    exact (householderCascade_sound vs E₀ hvs hE₀).1

/-! ## Section 5: Causal Synthesis Perfect Reconstruction & Lossless Energy Conservation -/

/-- Causal synthesis polyphase matrix `R(z) = z^{-N} Ẽ(z) = ∑_{m=0}^N E_{N-m}ᴴ z^{-m}` for `E`
of degree `≤ N`. -/
noncomputable def causalSynthesis {M : ℕ} (N : ℕ) (E : CausalFIR M) : CausalFIR M :=
  ∑ m ∈ Finset.range (N + 1), Polynomial.C (E.coeff (N - m))ᴴ * Polynomial.X ^ m

/-- Laurent representation of `causalSynthesis N E` equals `z^{-N} Ẽ(z)` whenever `deg E ≤ N`. -/
theorem toLaurentMat_causalSynthesis {M : ℕ} (N : ℕ) (E : CausalFIR M) (hE : E.natDegree ≤ N) :
    toLaurentMat (causalSynthesis N E) =
      Matrix.scalar (Fin M) (T (-(N : ℤ))) * paraConj (toLaurentMat E) := by
  unfold causalSynthesis
  rw [map_sum, paraConj_toLaurentMat_eq_sum E hE, Matrix.mul_sum]
  have hterm : ∀ m ∈ Finset.range (N + 1),
      toLaurentMat (Polynomial.C (E.coeff (N - m))ᴴ * Polynomial.X ^ m) =
        Matrix.scalar (Fin M) (T (-(N : ℤ))) *
          (matToLMat M (E.coeff (N - m))ᴴ * Matrix.scalar (Fin M) (T ((N - m : ℕ) : ℤ))) := by
    intro m hm
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [map_mul, toLaurentMat_C, toLaurentMat_X_pow]
    have hcomm : Matrix.scalar (Fin M) (T (-(N : ℤ))) * matToLMat M (E.coeff (N - m))ᴴ =
        matToLMat M (E.coeff (N - m))ᴴ * Matrix.scalar (Fin M) (T (-(N : ℤ))) :=
      Matrix.scalar_comm (T (-(N : ℤ))) (fun r => Commute.all _ r) _
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
    congr 1
    apply Matrix.ext; intro i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · rw [← T_add]; congr 1; omega
    · rfl
  rw [Finset.sum_congr rfl hterm]
  simpa using (Finset.sum_range_reflect
    (fun k => Matrix.scalar (Fin M) (T (-(N : ℤ))) *
      (matToLMat M (E.coeff k)ᴴ * Matrix.scalar (Fin M) (T (k : ℤ)))) (N + 1))

/-- **Causal Perfect Reconstruction (`perfect_reconstruction_causal`):**
if `IsParaunitary E` and `deg E ≤ N`, then `R(z) E(z) = z^{-N} I_M`, i.e., `causalSynthesis N E * E`
is pure `N`-step delay `Polynomial.X ^ N`, and on every `M`-channel Laurent signal `x`,
`R(z) (E(z) x(z)) = z^{-N} x(z)`. -/
theorem perfect_reconstruction_causal {M : ℕ} (N : ℕ) (E : CausalFIR M) (hE : E.natDegree ≤ N)
    (hPU : IsParaunitary E) :
    toLaurentMat (causalSynthesis N E) * toLaurentMat E = Matrix.scalar (Fin M) (T (-(N : ℤ))) ∧
    causalSynthesis N E * E = (Polynomial.X : CausalFIR M) ^ N ∧
    ∀ x : Fin M → LaurentPolynomial ℂ,
      (toLaurentMat (causalSynthesis N E)).mulVec ((toLaurentMat E).mulVec x) =
        ((T (-(N : ℤ)) : ℂ[T;T⁻¹])) • x := by
  have hl : toLaurentMat (causalSynthesis N E) * toLaurentMat E =
      Matrix.scalar (Fin M) (T (-(N : ℤ))) := by
    rw [toLaurentMat_causalSynthesis N E hE, Matrix.mul_assoc, hPU, Matrix.mul_one]
  have hpoly : causalSynthesis N E * E = (Polynomial.X : CausalFIR M) ^ N := by
    apply toLaurentMat_injective
    rw [map_mul, hl, toLaurentMat_X_pow]
  refine ⟨hl, hpoly, fun x => ?_⟩
  rw [Matrix.mulVec_mulVec, hl]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]

/-- Laurent cross-correlation energy polynomial `∑_i x̃_i(z) x_i(z)` of an `M`-channel signal. -/
noncomputable def signalLaurentEnergy {M : ℕ} (x : Fin M → LaurentPolynomial ℂ) :
    LaurentPolynomial ℂ :=
  ∑ i : Fin M, paraStar (x i) * x i

/-- Time-domain `ℓ²` signal energy `∑_i ∑_{n ∈ ℤ} |x_i[n]|²` of a finitely supported
`M`-channel Laurent signal `x : Fin M → ℂ[T;T⁻¹]`. -/
noncomputable def signalL2Energy {M : ℕ} (x : Fin M → LaurentPolynomial ℂ) : ℝ :=
  ∑ i : Fin M, ∑ n ∈ (x i).coeff.support, Complex.normSq ((x i).coeff n)

private theorem laurent_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℂ) (k : ℤ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a + ∑ x ∈ t, f x).coeff k = _
    change (f a).coeff k + (∑ x ∈ t, f x).coeff k = _
    rw [ih]

/-- The `0`-th Laurent coefficient of `signalLaurentEnergy x` equals `(signalL2Energy x : ℂ)`. -/
theorem signalL2Energy_eq_coeff_zero {M : ℕ} (x : Fin M → LaurentPolynomial ℂ) :
    (signalLaurentEnergy x).coeff 0 = (signalL2Energy x : ℂ) := by
  unfold signalLaurentEnergy signalL2Energy
  simp only [laurent_coeff_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  set p := x i
  have hp : p = ∑ n ∈ p.coeff.support, C (p.coeff n) * T n := by
    apply LaurentPolynomial.ext; intro k
    simp only [laurent_coeff_sum, ← single_eq_C_mul_T]
    change _ = ∑ n ∈ p.coeff.support, (Finsupp.single n (p.coeff n) : ℤ →₀ ℂ) k
    simp only [Finsupp.single_apply]
    by_cases hk : k ∈ p.coeff.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [hnk]
      · intro hnot; exact False.elim (hnot hk)
    · rw [Finsupp.notMem_support_iff.mp hk]
      refine (Finset.sum_eq_zero fun n hn => ?_).symm
      have hnk : n ≠ k := fun h => hk (h ▸ hn)
      simp [hnk]
  conv_lhs => rw [hp]
  rw [map_sum, Finset.sum_mul, laurent_coeff_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.mul_sum, laurent_coeff_sum]
  rw [Finset.sum_eq_single n]
  · rw [map_mul, paraStar_C, paraStar_T, mul_assoc, ← mul_assoc (T (-n)),
      T_mul, mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one, ← map_mul, C_apply]
    simp only [↓reduceIte]
    apply Complex.ext
    · simp [Complex.normSq]
    · simp; ring
  · intro m _ hmn
    rw [map_mul, paraStar_C, paraStar_T]
    have hc : T (-n) * C (p.coeff m) = C (p.coeff m) * T (-n) :=
      (commute_T (-n) (C (p.coeff m))).eq
    have hprod : (C (star (p.coeff n)) * T (-n)) * (C (p.coeff m) * T m) =
        C (star (p.coeff n) * p.coeff m) * T (-n + m) := by
      calc (C (star (p.coeff n)) * T (-n)) * (C (p.coeff m) * T m)
          = C (star (p.coeff n)) * ((T (-n) * C (p.coeff m)) * T m) := by simp only [mul_assoc]
        _ = C (star (p.coeff n)) * ((C (p.coeff m) * T (-n)) * T m) := by rw [hc]
        _ = (C (star (p.coeff n)) * C (p.coeff m)) * (T (-n) * T m) := by simp only [mul_assoc]
        _ = C (star (p.coeff n) * p.coeff m) * T (-n + m) := by rw [← map_mul, ← T_add]
    rw [hprod, ← single_eq_C_mul_T]
    change (Finsupp.single (-n + m) (star (p.coeff n) * p.coeff m) : ℤ →₀ ℂ) 0 = 0
    rw [Finsupp.single_apply]
    have hne : -n + m ≠ 0 := by omega
    simp [hne]
  · intro hn_mem
    exact False.elim (hn_mem hn)

/-- **Time-Domain Lossless Energy Conservation (`paraunitary_lossless_signal_energy`):**
filtering any finitely supported `M`-channel signal `x` through a paraunitary causal FIR filter bank
`E` preserves both the full Laurent autocorrelation energy polynomial and the exact `ℓ²` signal energy
`∑_i ∑_n |(E *ᵥ x)_i[n]|² = ∑_i ∑_n |x_i[n]|²`. -/
theorem paraunitary_lossless_signal_energy {M : ℕ} {E : CausalFIR M} (hPU : IsParaunitary E)
    (x : Fin M → LaurentPolynomial ℂ) :
    signalLaurentEnergy ((toLaurentMat E).mulVec x) = signalLaurentEnergy x ∧
    signalL2Energy ((toLaurentMat E).mulVec x) = signalL2Energy x := by
  let A := toLaurentMat E
  have hE : signalLaurentEnergy (A.mulVec x) = signalLaurentEnergy x := by
    unfold signalLaurentEnergy
    simp only [Matrix.mulVec, dotProduct]
    have hterm : ∀ k : Fin M,
        paraStar (∑ i : Fin M, A k i * x i) * (∑ j : Fin M, A k j * x j) =
          ∑ i : Fin M, ∑ j : Fin M,
            paraStar (x i) * (paraStar (A k i) * A k j) * x j := by
      intro k
      rw [map_sum]
      simp_rw [map_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    simp_rw [hterm]
    have hreord : (∑ k : Fin M, ∑ i : Fin M, ∑ j : Fin M,
        paraStar (x i) * (paraStar (A k i) * A k j) * x j) =
        ∑ i : Fin M, ∑ j : Fin M, paraStar (x i) * ((paraConj A * A) i j) * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Matrix.mul_apply, paraConj_apply, Finset.mul_sum, Finset.sum_mul]
    rw [hreord, show paraConj A * A = 1 from hPU]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hl2 : signalL2Energy (A.mulVec x) = signalL2Energy x := by
    have hc := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 0) hE
    rw [signalL2Energy_eq_coeff_zero, signalL2Energy_eq_coeff_zero] at hc
    exact Complex.ofReal_injective hc
  exact ⟨hE, hl2⟩

/-- **Frequency-Domain Unit-Circle Energy Conservation (`paraunitary_unitCircle_normSq`):**
for every `ω : ℝ` and input `ξ : Fin M → ℂ`, `‖E(e^{iω}) ξ‖₂² = ‖ξ‖₂²`. -/
theorem paraunitary_unitCircle_normSq {M : ℕ} {E : CausalFIR M} (hPU : IsParaunitary E)
    (ω : ℝ) (ξ : Fin M → ℂ) :
    vecNormSq ((evalCausal E (Complex.exp (Complex.I * ω))).mulVec ξ) = vecNormSq ξ := by
  have hu : IsUnitaryMat (evalCausal E (Complex.exp (Complex.I * ω))) :=
    (isParaunitary_iff_unitCircle_unitary E).mp hPU ω
  let U := evalCausal E (Complex.exp (Complex.I * ω))
  have hdot : (star (U.mulVec ξ)) ⬝ᵥ (U.mulVec ξ) = (star ξ) ⬝ᵥ ξ := by
    have hstar2 : star (U.mulVec ξ) = (star ξ) ᵥ* Uᴴ := by
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Pi.star_apply, mul_comm]
    rw [hstar2, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  have hleft : (star (U.mulVec ξ)) ⬝ᵥ (U.mulVec ξ) = ((vecNormSq (U.mulVec ξ) : ℝ) : ℂ) := by
    unfold dotProduct vecNormSq
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    apply Complex.ext
    · simp [Complex.normSq]
    · simp; ring
  have hright : (star ξ) ⬝ᵥ ξ = ((vecNormSq ξ : ℝ) : ℂ) := by
    unfold dotProduct vecNormSq
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    apply Complex.ext
    · simp [Complex.normSq]
    · simp; ring
  rw [hleft, hright] at hdot
  exact Complex.ofReal_injective hdot

/-! ## Section 6: Cross-Domain Bridges (`DFKO07`, `AR05`, Four Peano-Free Barriers) & Peano Capstone -/

/-- **Paraunitary Filter-Bank ↔ DFKO07 Boolean Fourier-Tail & AC⁰ Spectral Decay Bridge:**
1. Any paraunitary causal FIR matrix `E` evaluated on the unit circle preserves the exact `L²`
   energy `l2NormSq f` of any Boolean function `f : {0,1}^n → ℝ` whose spectral band energy
   `vecNormSq ξ` equals `l2NormSq f` (in particular, matching the orthogonal degree split
   `l2NormSq (lowDeg k f) + fourierTail k f = l2NormSq f`).
2. Simultaneously packages DFKO07's `totalInf_le_deg_mul_variance`,
   `l2DistSq_condExpect_le_lowDeg_add_tail`, `raztal_ac0_l1_vs_dfko07_l2_bridge`, and
   `bounded_fourier_tails_dfko07_grand_atlas`. -/
theorem paraunitary_dfko07_spectral_energy_bridge :
    (∀ {M n : ℕ} {E : CausalFIR M}, IsParaunitary E →
      ∀ (ω : ℝ) (ξ : Fin M → ℂ) (f : (Fin n → Bool) → ℝ) (k : ℕ),
      vecNormSq ξ = PNP.DFKO07BoundedFourierTailCore.l2NormSq f →
      vecNormSq ((evalCausal E (Complex.exp (Complex.I * ω))).mulVec ξ) =
        PNP.DFKO07BoundedFourierTailCore.l2NormSq (PNP.DFKO07BoundedFourierTailCore.lowDeg k f) +
          PNP.DFKO07BoundedFourierTailCore.fourierTail k f) ∧
    (∀ {n k : ℕ} {f : (Fin n → Bool) → ℝ},
      PNP.DFKO07BoundedFourierTailCore.HasDegreeLe k f →
      PNP.DFKO07BoundedFourierTailCore.totalInf f ≤
        (k : ℝ) * PNP.DFKO07BoundedFourierTailCore.variance f) ∧
    (∀ {n : ℕ} (J : Finset (Fin n)) (k : ℕ) (f : (Fin n → Bool) → ℝ),
      PNP.DFKO07BoundedFourierTailCore.l2DistSq f
          (PNP.DFKO07BoundedFourierTailCore.condExpect J f) ≤
        PNP.DFKO07BoundedFourierTailCore.l2DistSq
          (PNP.DFKO07BoundedFourierTailCore.lowDeg k f)
          (PNP.DFKO07BoundedFourierTailCore.condExpect J
            (PNP.DFKO07BoundedFourierTailCore.lowDeg k f)) +
          PNP.DFKO07BoundedFourierTailCore.fourierTail k f) ∧
    (∀ {m d w S k : ℕ}, 1 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∀ C : PNP.RazTalAC0FourierTailCore.AC0Formula m,
      let f : (Fin m → Bool) → ℝ := fun x => PNP.RazTalAC0FourierTailCore.boolToReal (C.eval x)
      ((C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
          4 * (32 * PNP.RazTalAC0FourierTailCore.switchingDepthParam d w S m) ^ d ≤ m →
          PNP.RazTalAC0FourierTailCore.fourierL1Level f 2 ≤
            PNP.RazTalAC0FourierTailCore.ac0L1Level2Bound d w S m ∧
          (∑ s : Fin m → Bool,
            if PNP.GKKRWHypercontractivityKKLCore.wt s = 2 then
              PNP.DFKO07BoundedFourierTailCore.fourierHat f s ^ 2 else 0) ≤
            PNP.RazTalAC0FourierTailCore.ac0L1Level2Bound d w S m ^ 2)) ∧
      (PNP.DFKO07BoundedFourierTailCore.fourierTail k f <
          PNP.DFKO07FourierTailJuntaTheorem.dfkoMainThreshold k δ →
        ∃ J : Finset (Fin m),
          J.card ≤ PNP.DFKO07FourierTailJuntaTheorem.dfkoMainJuntaSize k δ ∧
          PNP.DFKO07BoundedFourierTailCore.IsJunta J
            (PNP.DFKO07BoundedFourierTailCore.condExpect J f) ∧
          PNP.DFKO07BoundedFourierTailCore.l2DistSq f
            (PNP.DFKO07BoundedFourierTailCore.condExpect J f) < δ)) ∧
    PNP.BoundedFourierTailsDFKO07Atlas.BoundedFourierTailsDFKO07AtlasPackage := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M n E hPU ω ξ f k hξ
    rw [paraunitary_unitCircle_normSq hPU ω ξ, hξ,
      ← PNP.DFKO07BoundedFourierTailCore.l2NormSq_lowDeg_add_fourierTail k f]
  · intro n k f hf
    exact PNP.DFKO07BoundedFourierTailCore.totalInf_le_deg_mul_variance hf
  · intro n J k f
    exact PNP.DFKO07BoundedFourierTailCore.l2DistSq_condExpect_le_lowDeg_add_tail J k f
  · intro m d w S k hk δ hδ C
    exact PNP.BoundedFourierTailsDFKO07Atlas.raztal_ac0_l1_vs_dfko07_l2_bridge hk hδ C
  · exact PNP.BoundedFourierTailsDFKO07Atlas.bounded_fourier_tails_dfko07_grand_atlas

/-- Real-valued matrix obtained by evaluating a real-tap causal FIR filter bank at `z = 1` (`ω = 0`). -/
noncomputable def realMatrixOfEvalOne {M : ℕ} (E : CausalFIR M) : Matrix (Fin M) (Fin M) ℝ :=
  (evalCausal E 1).map Complex.re

/-- Evaluating a real-tap paraunitary causal FIR matrix `E` at `z = 1` produces a real orthogonal
matrix `Uᵀ * U = 1`, which preserves `AR05` Euclidean inner products and squared norms. -/
theorem paraunitary_realTaps_evalOne_orthogonal {M : ℕ} {E : CausalFIR M}
    (hPU : IsParaunitary E) (hreal : ∀ k i j, (E.coeff k i j).im = 0) :
    (realMatrixOfEvalOne E)ᵀ * realMatrixOfEvalOne E = 1 ∧
    (∀ u v : Fin M → ℝ,
      PNP.AR05FourierLatticeSmoothingCore.dot
          ((realMatrixOfEvalOne E).mulVec u) ((realMatrixOfEvalOne E).mulVec v) =
        PNP.AR05FourierLatticeSmoothingCore.dot u v) ∧
    (∀ u : Fin M → ℝ,
      PNP.AR05FourierLatticeSmoothingCore.normSq ((realMatrixOfEvalOne E).mulVec u) =
        PNP.AR05FourierLatticeSmoothingCore.normSq u) := by
  have hu : IsUnitaryMat (evalCausal E 1) := by
    have h0 := (isParaunitary_iff_unitCircle_unitary E).mp hPU 0
    simpa using h0
  have him : ∀ i j : Fin M, (evalCausal E 1 i j).im = 0 := by
    intro i j
    unfold evalCausal
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_sum]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    simp [hreal k i j]
  have horth : (realMatrixOfEvalOne E)ᵀ * realMatrixOfEvalOne E = 1 := by
    apply Matrix.ext; intro i j
    have hij := congrFun (congrFun hu i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hij
    have hre := congrArg Complex.re hij
    have hlhs : Complex.re (∑ k : Fin M, star (evalCausal E 1 k i) * evalCausal E 1 k j) =
        ((realMatrixOfEvalOne E)ᵀ * realMatrixOfEvalOne E) i j := by
      rw [Complex.re_sum]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, realMatrixOfEvalOne, Matrix.map_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hk1 : evalCausal E 1 k i = ((evalCausal E 1 k i).re : ℂ) := by
        apply Complex.ext <;> simp [him k i]
      have hk2 : evalCausal E 1 k j = ((evalCausal E 1 k j).re : ℂ) := by
        apply Complex.ext <;> simp [him k j]
      conv_lhs => rw [hk1, hk2]
      simp [Complex.conj_ofReal]
    rw [hlhs] at hre
    rw [hre]
    split_ifs with h <;> simp [Matrix.one_apply, h]
  have hdot : ∀ u v : Fin M → ℝ,
      PNP.AR05FourierLatticeSmoothingCore.dot
          ((realMatrixOfEvalOne E).mulVec u) ((realMatrixOfEvalOne E).mulVec v) =
        PNP.AR05FourierLatticeSmoothingCore.dot u v := by
    intro u v
    unfold PNP.AR05FourierLatticeSmoothingCore.dot
    change ((realMatrixOfEvalOne E).mulVec u) ⬝ᵥ ((realMatrixOfEvalOne E).mulVec v) = u ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, ← Matrix.dotProduct_mulVec,
      Matrix.one_mulVec]
  refine ⟨horth, hdot, fun u => ?_⟩
  exact hdot u u

/-- **Paraunitary Filter-Bank ↔ AR05 Lattice Fourier-Smoothing Bridge:**
real-tap paraunitary filter banks evaluated at `z = 1` preserve `AR05` covariance bounds `B` and
Gaussian perturbation damping factors `exp(-2π² σ² ‖w‖²)` under orthogonal lattice-vector action,
uniting `ar05_covariance_bounded_witness_sound` and `gaussian_perturbation_cosine_expectation`. -/
theorem paraunitary_ar05_lattice_smoothing_bridge :
    (∀ {n N : Nat}, 0 < N →
      ∀ (L : PNP.AR05FourierLatticeSmoothingCore.LatticePair n)
      (W : Fin N → (Fin n → ℝ)),
      (∀ i : Fin N, ∃ m : Fin n → ℤ, W i = L.dual m) →
      ∀ {B d : ℝ}, 0 ≤ B →
      (∀ u : Fin n → ℝ,
        (∑ i : Fin N, (PNP.AR05FourierLatticeSmoothingCore.dot (W i) u) ^ 2) / (N : ℝ) ≤
          B * PNP.AR05FourierLatticeSmoothingCore.normSq u) →
      ∀ {x : Fin n → ℝ},
      (∃ z₀ : Fin n → ℤ,
        PNP.AR05FourierLatticeSmoothingCore.normSq (L.primal z₀ - x) ≤ d ^ 2) →
      1 - 2 * Real.pi ^ 2 * B * d ^ 2 ≤
        PNP.AR05FourierLatticeSmoothingCore.empiricalSmoothing W x) ∧
    (∀ {n : Nat} (w x₀ : Fin n → ℝ) {σ : ℝ}, 0 < σ →
      ((Real.sqrt (2 * Real.pi) * σ) ^ n)⁻¹ *
          (∫ z : Fin n → ℝ,
            Real.exp (-PNP.AR05FourierLatticeSmoothingCore.normSq z / (2 * σ ^ 2)) *
              Real.cos (2 * Real.pi * PNP.AR05FourierLatticeSmoothingCore.dot w (x₀ + z))) =
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * PNP.AR05FourierLatticeSmoothingCore.normSq w) *
          Real.cos (2 * Real.pi * PNP.AR05FourierLatticeSmoothingCore.dot w x₀)) ∧
    (∀ {n N : Nat} {E : CausalFIR n}, IsParaunitary E →
      (∀ k i j, (E.coeff k i j).im = 0) →
      ∀ (W : Fin N → (Fin n → ℝ)) {B : ℝ},
      (∀ u : Fin n → ℝ,
        (∑ i : Fin N, (PNP.AR05FourierLatticeSmoothingCore.dot (W i) u) ^ 2) / (N : ℝ) ≤
          B * PNP.AR05FourierLatticeSmoothingCore.normSq u) →
      (∀ u : Fin n → ℝ,
        (∑ i : Fin N,
          (PNP.AR05FourierLatticeSmoothingCore.dot
            ((realMatrixOfEvalOne E).mulVec (W i)) u) ^ 2) / (N : ℝ) ≤
          B * PNP.AR05FourierLatticeSmoothingCore.normSq u) ∧
      (∀ (w : Fin n → ℝ) (σ : ℝ),
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 *
          PNP.AR05FourierLatticeSmoothingCore.normSq ((realMatrixOfEvalOne E).mulVec w)) =
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 *
          PNP.AR05FourierLatticeSmoothingCore.normSq w))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n N hN L W hDual B d hB hCov x hClose
    exact PNP.AR05FourierLatticeSmoothingCore.ar05_covariance_bounded_witness_sound
      hN L W hDual hB hCov hClose
  · intro n w x₀ σ hσ
    exact PNP.AR05FourierLatticeSmoothingCore.gaussian_perturbation_cosine_expectation w x₀ hσ
  · intro n N E hPU hreal W B hCov
    obtain ⟨horth, _, hnorm⟩ := paraunitary_realTaps_evalOne_orthogonal hPU hreal
    constructor
    · intro u
      set U := realMatrixOfEvalOne E
      have hdot_adj : ∀ i : Fin N,
          PNP.AR05FourierLatticeSmoothingCore.dot (U.mulVec (W i)) u =
            PNP.AR05FourierLatticeSmoothingCore.dot (W i) (Uᵀ.mulVec u) := by
        intro i
        unfold PNP.AR05FourierLatticeSmoothingCore.dot
        change (U.mulVec (W i)) ⬝ᵥ u = (W i) ⬝ᵥ (Uᵀ.mulVec u)
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp_rw [hdot_adj]
      have hnorm_U : PNP.AR05FourierLatticeSmoothingCore.normSq (Uᵀ.mulVec u) =
          PNP.AR05FourierLatticeSmoothingCore.normSq u := by
        unfold PNP.AR05FourierLatticeSmoothingCore.normSq PNP.AR05FourierLatticeSmoothingCore.dot
        change (Uᵀ.mulVec u) ⬝ᵥ (Uᵀ.mulVec u) = u ⬝ᵥ u
        have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp horth
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.transpose_transpose, hUU,
          ← Matrix.dotProduct_mulVec, Matrix.one_mulVec]
      simpa [hnorm_U] using hCov (Uᵀ.mulVec u)
    · intro w σ
      rw [hnorm w]

/-- **Peano-Free Paraunitary Lattice & Four-Barrier P vs NP Synthesis (`vaidyanathan_peano_free_synthesis`):**
packages unconditionally (over standard Lean axioms only, with zero `Peano` consistency hypothesis):
1. Vaidyanathan–DVN '88 soundness, completeness, causal perfect reconstruction, lossless signal
   energy conservation, concrete `2`-channel `3`-stage witness, Daubechies `D4` factorization, and
   `M = 2` Givens specialization;
2. The `DFKO07` Fourier-tail and `AR05` lattice-smoothing cross-domain bridges;
3. All four Peano-free P vs NP unprovability barriers (`three_barriers_p_vs_np_synthesis`,
   `razborov_rudich_natural_proofs_barrier`,
   `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`, and
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem vaidyanathan_peano_free_synthesis :
    -- (1) Vaidyanathan–DVN '88 Soundness, Completeness, Reconstruction, & Energy Conservation:
    ((∀ {M : ℕ}, 0 < M → ∀ (N : ℕ) (E : CausalFIR M),
        E.natDegree ≤ N →
        (IsParaunitary E ↔
          ∃ (vs : List (Fin M → ℂ)) (E₀ : Mat M),
            vs.length ≤ M * N ∧ (∀ v ∈ vs, IsUnitVec v) ∧ IsUnitaryMat E₀ ∧
            E = householderCascade vs E₀)) ∧
      (∀ {M : ℕ} (N : ℕ) (E : CausalFIR M), E.natDegree ≤ N → IsParaunitary E →
        causalSynthesis N E * E = (Polynomial.X : CausalFIR M) ^ N ∧
        ∀ x : Fin M → LaurentPolynomial ℂ,
          signalL2Energy ((toLaurentMat E).mulVec x) = signalL2Energy x) ∧
      (IsParaunitary witnessThreeStage ∧ witnessThreeStage.natDegree = 3 ∧
        (toLaurentMat witnessThreeStage).det = T (-3)) ∧
      (d4Polyphase = householderCascade [d4UnitVec] d4HaarMat ∧ IsParaunitary d4Polyphase)) ∧
    -- (2) DFKO07 Fourier-Tail & AR05 Lattice-Smoothing Bridges:
    ((∀ {M n : ℕ} {E : CausalFIR M}, IsParaunitary E →
        ∀ (ω : ℝ) (ξ : Fin M → ℂ) (f : (Fin n → Bool) → ℝ) (k : ℕ),
        vecNormSq ξ = PNP.DFKO07BoundedFourierTailCore.l2NormSq f →
        vecNormSq ((evalCausal E (Complex.exp (Complex.I * ω))).mulVec ξ) =
          PNP.DFKO07BoundedFourierTailCore.l2NormSq
            (PNP.DFKO07BoundedFourierTailCore.lowDeg k f) +
          PNP.DFKO07BoundedFourierTailCore.fourierTail k f) ∧
      PNP.BoundedFourierTailsDFKO07Atlas.BoundedFourierTailsDFKO07AtlasPackage ∧
      (∀ {n N : Nat}, 0 < N →
        ∀ (L : PNP.AR05FourierLatticeSmoothingCore.LatticePair n)
        (W : Fin N → (Fin n → ℝ)),
        (∀ i : Fin N, ∃ m : Fin n → ℤ, W i = L.dual m) →
        ∀ {B d : ℝ}, 0 ≤ B →
        (∀ u : Fin n → ℝ,
          (∑ i : Fin N, (PNP.AR05FourierLatticeSmoothingCore.dot (W i) u) ^ 2) / (N : ℝ) ≤
            B * PNP.AR05FourierLatticeSmoothingCore.normSq u) →
        ∀ {x : Fin n → ℝ},
        (∃ z₀ : Fin n → ℤ,
          PNP.AR05FourierLatticeSmoothingCore.normSq (L.primal z₀ - x) ≤ d ^ 2) →
        1 - 2 * Real.pi ^ 2 * B * d ^ 2 ≤
          PNP.AR05FourierLatticeSmoothingCore.empiricalSmoothing W x)) ∧
    -- (3) Four Peano-Free P vs NP Complexity Barriers:
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
        nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : List Bool → Bool) (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
        (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
        (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
        (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
        (∀ n, 1 ≤ s n) →
        (∀ n (x : List Bool),
          PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
            (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit =
            f x) →
        PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
        IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
          [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
          [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
            (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2
            cVar xVar wVar nTerm sTerm fBit])) ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
         (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        (∀ n : Nat,
          let N :=
            n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) := by
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hv0 := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨fun hM N E hdeg => vaidyanathan_householder_lattice_iff hM N E hdeg,
      fun N E hE hPU => ⟨(perfect_reconstruction_causal N E hE hPU).2.1,
        fun x => (paraunitary_lossless_signal_energy hPU x).2⟩,
      ⟨concrete_two_channel_three_stage_witness.1, concrete_two_channel_three_stage_witness.2.1,
        concrete_two_channel_three_stage_witness.2.2.1⟩,
      ⟨d4Polyphase_factorization.1, d4Polyphase_factorization.2.1⟩⟩,
    ⟨paraunitary_dfko07_spectral_energy_bridge.1,
      PNP.BoundedFourierTailsDFKO07Atlas.bounded_fourier_tails_dfko07_grand_atlas,
      paraunitary_ar05_lattice_smoothing_bridge.1⟩,
    ⟨⟨h3b.1.1, h3b.1.2.1⟩,
      fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      ?_,
      hv0.2.1⟩⟩
  intro cVar xVar wVar hcx hcw hxw nTerm sTerm hcn hcs hxn hxs hwn hws
    f fBit hfc hfw ρ s hP hn hs hpos hf hRes
  exact PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
    hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hpos hf hRes

/-- **Isolated Peano-Conditional Grand Capstone (`vaidyanathan_peano_grand_capstone`):**
pairs the unconditional `vaidyanathan_peano_free_synthesis` (Vaidyanathan–DVN '88 factorization,
DFKO07 Fourier tails, AR05 lattice smoothing, and the four Peano-free barriers) with
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and the
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` four-barrier escape-route
synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem vaidyanathan_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {M : ℕ}, 0 < M → ∀ (N : ℕ) (E : CausalFIR M),
      E.natDegree ≤ N →
      (IsParaunitary E ↔
        ∃ (vs : List (Fin M → ℂ)) (E₀ : Mat M),
          vs.length ≤ M * N ∧ (∀ v ∈ vs, IsUnitVec v) ∧ IsUnitaryMat E₀ ∧
          E = householderCascade vs E₀)) ∧
    PNP.BoundedFourierTailsDFKO07Atlas.BoundedFourierTailsDFKO07AtlasPackage ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hfree := vaidyanathan_peano_free_synthesis
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hfree.1.1, hfree.2.1.2.1, hcons.2.1,
    ⟨⟨hfour.1.1.1, hfour.1.1.2.1, hfour.1.1.2.2.1, hfour.1.1.2.2.2.1, hfour.1.1.2.2.2.2.1⟩,
     hfour.1.1.2.2.2.2.2.2⟩⟩

end PNP.VaidyanathanParaunitaryLatticeTheorem
