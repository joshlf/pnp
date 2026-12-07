/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PNP.MorgensternBoundedCoeffLinearLB
import PNP.Raz03BoundedCoeffArithCircuitCore

/-!
# Matrix-Product Rank/Determinant Potential & Orthonormal Hadamard Matrix Basis

This module formalizes the core spectral and determinant potential method of Ran Raz (*SIAM J.
Comput.* 32(5):1356–1369, 2003, *"On the Complexity of Matrix Product"*,
`doi:10.1137/s0097539702402147`):

1. **Cauchy–Binet Determinant Theorem & Gram-Minor Bounds:**
   - Proves the exact rectangular Cauchy–Binet formula `cauchy_binet_det` for `(X * Y).det` over
     any commutative ring `R`, indexed by `KSubset m k := {S : Finset (Fin m) // S.card = k}`.
   - Derives the orthogonal-projection minor bound `det_mul_ortho_le_max_minor`: for any matrix
     `A : Matrix (Fin M) (Fin N) ℝ` whose `k × k` minors are bounded in magnitude by `B` and any
     orthonormal-column matrix `Q : Matrix (Fin N) (Fin k) ℝ` (`Qᵀ * Q = 1`),
     `((A * Q)ᵀ * (A * Q)).det ≤ 2 ^ (M + N) * B ^ 2`.
2. **Explicit Orthonormal Hadamard Matrix Basis (`hadamardBasisMatrix`):**
   - For every power of two `n = 2 ^ q`, lifts `sylvesterHad q` (from
     `PNP.MorgensternBoundedCoeffLinearLB`) to `n²` explicit `±1` matrices
     `B_{a,b} i j = H_q a i * H_q (i ⊕ b) j`.
   - Proves that every `B_{a,b}` is scaled-orthogonal (`B_{a,b} * B_{a,b}ᵀ = n • 1` and
     `B_{a,b}ᵀ * B_{a,b} = n • 1`) and that `{B_{a,b} / n}` is an exact Frobenius orthonormal
     basis of `ℝ^{n×n}` satisfying the exact Parseval identity `hadamardBasisMatrix_parseval`.
3. **Spectral Subspace Pruning & Large-Minor Extraction:**
   - Wraps Mathlib's Hermitian spectral theorem into a clean real symmetric diagonalization helper
     `realSymmSpectral` with antitone eigenvalues `lam`.
   - Given a `c`-bounded bilinear circuit `B : BilinMatMulCirc ℝ (2 ^ q)` (`q ≥ 2`, `n = 2 ^ q`,
     `N = n²`, `k = N / 8`), bounds the `k`-th largest eigenvalue of `Aᵀ * A` (where
     `A = B.leftCirc.toMatrix`) via Cauchy–Binet + Morgenstern's minor bound:
     `Λ ^ (2 * k) ≤ 2 ^ (M + N) * (2 * c) ^ (2 * S_X)` with `Λ = max 1 (√λ_k)`.
   - Projects `{B_{a,b}}` onto the bottom `(N - k)`-dimensional eigenspace `V` of `Aᵀ * A`,
     obtaining by Parseval averaging a matrix `U = B_{a₀, b₀} - W ∈ V` with `‖U‖_F² ≤ n²` and
     `‖W‖_F² ≤ n² / 8`, and extracts an `(n/2) × (n/2)` submatrix `U_{R, C}` with
     `|(U_{R, C}).det|² ≥ (n / 5) ^ (n / 2) / 2 ^ (2 * n)`.
4. **Master Potential Inequality (`raz03_bilinear_master_ineq`):**
   - Substitutes `Ũ = Λ⁻¹ • U` into `morgenstern_fixLeft_minor_bound` and bounds the product-gate
     multipliers via `∏_t max 1 |L_t(Ũ)|² ≤ exp (∑_t L_t(Ũ)²) ≤ exp(n²) ≤ 4 ^ (n²)`, yielding the
     exact unconditional power inequality
     `(n : ℝ) ^ (n * n / 2) ≤ 2 ^ (10 * n * n) * (2 * c) ^ (8 S_X + 4 M + 2 S_Y + 2 S_Z)`.
-/

namespace PNP.Raz03MatrixProductRankPotentialCore

open scoped BigOperators Matrix
open PNP.MorgensternBoundedCoeffLinearLB
open PNP.Raz03BoundedCoeffArithCircuitCore

/-! ## Section 1: Cauchy–Binet Determinant Theorem & Gram-Minor Inequality -/

/-- Type of `k`-element subsets of `Fin m`. -/
abbrev KSubset (m k : Nat) : Type :=
  {S : Finset (Fin m) // S.card = k}

/-- Canonical strictly increasing embedding `Fin k ↪ Fin m` enumerating a `k`-subset `S`. -/
def kSubsetEmb {m k : Nat} (S : KSubset m k) : Fin k ↪ Fin m :=
  (S.val.orderEmbOfFin S.property).toEmbedding

/-- Cardinality of `KSubset m k` equals `Nat.choose m k`. -/
theorem card_kSubset (m k : Nat) : Fintype.card (KSubset m k) = Nat.choose m k := by
  classical
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun S : Finset (Fin m) => S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem image_kSubsetEmb_comp_perm {m k : Nat} (S : KSubset m k)
    (τ : Equiv.Perm (Fin k)) :
    Finset.univ.image (fun i : Fin k => kSubsetEmb S (τ i)) = S.val := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, kSubsetEmb,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem S.val S.property (τ i)
  · intro hx
    have hmem : x ∈ Set.range (S.val.orderEmbOfFin S.property) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨τ.symm j, by simp⟩

/-- Bijection between injective maps `Fin k → Fin m` and pairs `(S, τ)` of a `k`-subset `S`
and a permutation `τ : Equiv.Perm (Fin k)`. -/
noncomputable def injFunEquivKSubsetPerm (m k : Nat) :
    KSubset m k × Equiv.Perm (Fin k) ≃ {f : Fin k → Fin m // Function.Injective f} := by
  classical
  refine Equiv.ofBijective
    (fun p => ⟨fun i => kSubsetEmb p.1 (p.2 i), (kSubsetEmb p.1).injective.comp p.2.injective⟩)
    ⟨?_, ?_⟩
  · rintro ⟨S₁, τ₁⟩ ⟨S₂, τ₂⟩ h
    have hfun : (fun i => kSubsetEmb S₁ (τ₁ i)) = (fun i => kSubsetEmb S₂ (τ₂ i)) :=
      congrArg Subtype.val h
    have hSval : S₁.val = S₂.val := by
      rw [← image_kSubsetEmb_comp_perm S₁ τ₁, ← image_kSubsetEmb_comp_perm S₂ τ₂, hfun]
    have hS : S₁ = S₂ := Subtype.ext hSval
    subst hS
    have hτ : τ₁ = τ₂ := by
      apply Equiv.ext
      intro i
      have hi := congrFun hfun i
      exact (kSubsetEmb S₁).injective hi
    exact Prod.ext rfl hτ
  · rintro ⟨f, hf⟩
    let Sval : Finset (Fin m) := Finset.univ.image f
    have hcard : Sval.card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    let S : KSubset m k := ⟨Sval, hcard⟩
    have hmem : ∀ i : Fin k, f i ∈ Set.range (S.val.orderEmbOfFin S.property) := fun i => by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    let g : Fin k → Fin k := fun i => Classical.choose (hmem i)
    have hg_spec : ∀ i : Fin k, kSubsetEmb S (g i) = f i := fun i =>
      Classical.choose_spec (hmem i)
    have hg_inj : Function.Injective g := fun i₁ i₂ h => by
      apply hf
      rw [← hg_spec i₁, ← hg_spec i₂, h]
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨(S, τ), Subtype.ext ?_⟩
    funext i
    exact hg_spec i

/-- **Cauchy–Binet Determinant Identity (`cauchy_binet_det`):**
For any commutative ring `R` and rectangular matrices `X : Matrix (Fin k) (Fin m) R` and
`Y : Matrix (Fin m) (Fin k) R`,
`det (X * Y) = ∑ S : KSubset m k, det (X_{*, S}) * det (Y_{S, *})`. -/
theorem cauchy_binet_det {R : Type} [CommRing R] {k m : Nat}
    (X : Matrix (Fin k) (Fin m) R) (Y : Matrix (Fin m) (Fin k) R) :
    (X * Y).det =
      ∑ S : KSubset m k,
        (X.submatrix id (kSubsetEmb S)).det * (Y.submatrix (kSubsetEmb S) id).det := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have h2 : ∀ σ : Equiv.Perm (Fin k),
      (∏ i : Fin k, (X * Y)ᵀ (σ i) i) =
        ∑ f : Fin k → Fin m, (∏ i : Fin k, X i (f i)) * (∏ i : Fin k, Y (f i) (σ i)) := by
    intro σ
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [h2, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin k → Fin m,
      (∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ((∏ i : Fin k, X i (f i)) * (∏ i : Fin k, Y (f i) (σ i)))) =
      (∏ i : Fin k, X i (f i)) * (Y.submatrix f id).det := by
    intro f
    rw [← Matrix.det_transpose (Y.submatrix f id), Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    ring
  simp_rw [hinner]
  -- Drop non-injective f since (Y.submatrix f id).det = 0 when f is not injective
  have hzero : ∀ f : Fin k → Fin m, ¬ Function.Injective f →
      (∏ i : Fin k, X i (f i)) * (Y.submatrix f id).det = 0 := by
    intro f hni
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i₁, i₂, hf_eq, hne⟩ := hni
    have hdet0 : (Y.submatrix f id).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      ext j
      simp [Matrix.submatrix_apply, hf_eq]
    rw [hdet0, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → Fin m => Function.Injective f)
    (fun f _ hne => by by_contra hni; exact hne (hzero f hni))]
  rw [Finset.sum_subtype (Finset.univ.filter fun f : Fin k → Fin m => Function.Injective f)
    (p := Function.Injective) (fun _ => by simp)]
  rw [← Fintype.sum_equiv (injFunEquivKSubsetPerm m k) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hstep : ∀ τ : Equiv.Perm (Fin k),
      (∏ i : Fin k, X i (kSubsetEmb S (τ i))) *
        (Y.submatrix (fun i => kSubsetEmb S (τ i)) id).det =
      (Equiv.Perm.sign τ • (∏ i : Fin k, X i (kSubsetEmb S (τ i)))) *
        (Y.submatrix (kSubsetEmb S) id).det := by
    intro τ
    have hsub : Y.submatrix (fun i => kSubsetEmb S (τ i)) id =
        (Y.submatrix (kSubsetEmb S) id).submatrix τ id := rfl
    rw [hsub, Matrix.det_permute τ]
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  simp_rw [injFunEquivKSubsetPerm]
  change (∑ τ : Equiv.Perm (Fin k),
      (∏ i : Fin k, X i (kSubsetEmb S (τ i))) *
        (Y.submatrix (fun i => kSubsetEmb S (τ i)) id).det) = _
  simp_rw [hstep, ← Finset.sum_mul]
  congr 1
  rw [← Matrix.det_transpose (X.submatrix id (kSubsetEmb S)), Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]

/-- Gram determinant identity `det (Pᵀ * P) = ∑ S, det (P_{S, *}) ^ 2` via Cauchy–Binet. -/
theorem det_transpose_mul_self_eq_sum_sq {R : Type} [CommRing R] {m k : Nat}
    (P : Matrix (Fin m) (Fin k) R) :
    (Pᵀ * P).det = ∑ S : KSubset m k, (P.submatrix (kSubsetEmb S) id).det ^ 2 := by
  rw [cauchy_binet_det Pᵀ P]
  refine Finset.sum_congr rfl fun S _ => ?_
  have htr : Pᵀ.submatrix id (kSubsetEmb S) = (P.submatrix (kSubsetEmb S) id)ᵀ := rfl
  rw [htr, Matrix.det_transpose, sq]

/-- Orthogonal-projection Gram determinant bound via Cauchy–Binet and Cauchy–Schwarz:
if `Qᵀ * Q = 1`, then `det ((A * Q)ᵀ * (A * Q)) ≤ ∑ I, ∑ J, det (A_{I, J}) ^ 2`. -/
theorem det_mul_ortho_le_sum_sq_minors {M N k : Nat}
    (A : Matrix (Fin M) (Fin N) ℝ) (Q : Matrix (Fin N) (Fin k) ℝ)
    (hQ : Qᵀ * Q = 1) :
    ((A * Q)ᵀ * (A * Q)).det ≤
      ∑ I : KSubset M k, ∑ J : KSubset N k,
        (A.submatrix (kSubsetEmb I) (kSubsetEmb J)).det ^ 2 := by
  rw [det_transpose_mul_self_eq_sum_sq (A * Q)]
  have hQsum : (∑ J : KSubset N k, (Q.submatrix (kSubsetEmb J) id).det ^ 2) = 1 := by
    rw [← det_transpose_mul_self_eq_sum_sq Q, hQ, Matrix.det_one]
  refine Finset.sum_le_sum fun I _ => ?_
  have hsub : (A * Q).submatrix (kSubsetEmb I) id = (A.submatrix (kSubsetEmb I) id) * Q := by
    ext a b; simp [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [hsub, cauchy_binet_det (A.submatrix (kSubsetEmb I) id) Q]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (KSubset N k))
    (fun J => (A.submatrix (kSubsetEmb I) (kSubsetEmb J)).det)
    (fun J => (Q.submatrix (kSubsetEmb J) id).det)
  have hsub2 : ∀ J : KSubset N k,
      ((A.submatrix (kSubsetEmb I) id).submatrix id (kSubsetEmb J)).det =
        (A.submatrix (kSubsetEmb I) (kSubsetEmb J)).det := fun _ => rfl
  simp_rw [hsub2]
  rw [hQsum, mul_one] at hcs
  exact hcs

/-- Uniform minor-max bound for orthogonal Gram determinants: if every `k × k` minor of `A` has
`|det A_{I, J}| ≤ B` (`0 ≤ B`), then `det ((A * Q)ᵀ * (A * Q)) ≤ 2 ^ (M + N) * B ^ 2`. -/
theorem det_mul_ortho_le_max_minor {M N k : Nat}
    (A : Matrix (Fin M) (Fin N) ℝ) (Q : Matrix (Fin N) (Fin k) ℝ)
    (hQ : Qᵀ * Q = 1) (B : ℝ) (_hB : 0 ≤ B)
    (hmin : ∀ (I : KSubset M k) (J : KSubset N k),
      |(A.submatrix (kSubsetEmb I) (kSubsetEmb J)).det| ≤ B) :
    ((A * Q)ᵀ * (A * Q)).det ≤ (2 : ℝ) ^ (M + N) * B ^ 2 := by
  have h1 := det_mul_ortho_le_sum_sq_minors A Q hQ
  have hsq : ∀ (I : KSubset M k) (J : KSubset N k),
      (A.submatrix (kSubsetEmb I) (kSubsetEmb J)).det ^ 2 ≤ B ^ 2 := fun I J => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmin I J) 2
  have hsum : (∑ I : KSubset M k, ∑ J : KSubset N k,
      (A.submatrix (kSubsetEmb I) (kSubsetEmb J)).det ^ 2) ≤
      (Nat.choose M k : ℝ) * (Nat.choose N k : ℝ) * B ^ 2 := by
    calc (∑ I : KSubset M k, ∑ J : KSubset N k,
            (A.submatrix (kSubsetEmb I) (kSubsetEmb J)).det ^ 2)
        ≤ ∑ _I : KSubset M k, ∑ _J : KSubset N k, B ^ 2 :=
            Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hsq I J
      _ = (Fintype.card (KSubset M k) : ℝ) * ((Fintype.card (KSubset N k) : ℝ) * B ^ 2) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Nat.choose M k : ℝ) * (Nat.choose N k : ℝ) * B ^ 2 := by
            rw [card_kSubset, card_kSubset]; ring
  have hchM : (Nat.choose M k : ℝ) ≤ (2 : ℝ) ^ M := by
    exact_mod_cast Nat.choose_le_two_pow M k
  have hchN : (Nat.choose N k : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast Nat.choose_le_two_pow N k
  calc ((A * Q)ᵀ * (A * Q)).det
      ≤ (Nat.choose M k : ℝ) * (Nat.choose N k : ℝ) * B ^ 2 := h1.trans hsum
    _ ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ N * B ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
        exact mul_le_mul hchM hchN (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (M + N) * B ^ 2 := by rw [pow_add]

/-! ## Section 2: Explicit Orthonormal Hadamard Matrix Basis `{B_{a,b}}` -/

/-- Every entry of the Sylvester Walsh–Hadamard matrix `sylvesterHad q` squares to `1`. -/
theorem sylvesterHad_sq_entry {R : Type} [CommRing R] :
    ∀ (q : Nat) (i j : Fin (2 ^ q)), (sylvesterHad (R := R) q i j) ^ 2 = 1
  | 0, _, _ => by simp [sylvesterHad]
  | q + 1, i, j => by
      simp only [sylvesterHad, Matrix.of_apply, mul_pow]
      rw [sylvesterHad_sq_entry q]
      split_ifs <;> ring

/-- Symmetry of the Sylvester Walsh–Hadamard matrix: `(sylvesterHad q)ᵀ = sylvesterHad q`. -/
theorem sylvesterHad_symm {R : Type} [CommRing R] :
    ∀ q : Nat, (sylvesterHad (R := R) q)ᵀ = sylvesterHad q
  | 0 => by ext i j; simp [sylvesterHad]
  | q + 1 => by
      ext i j
      simp only [Matrix.transpose_apply, sylvesterHad, Matrix.of_apply]
      have hih := congrArg (fun M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) R =>
        M ⟨i.val % 2 ^ q, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          ⟨j.val % 2 ^ q, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) (sylvesterHad_symm (R := R) q)
      simp only [Matrix.transpose_apply] at hih
      rw [← hih]
      have hand : (2 ^ q ≤ j.val ∧ 2 ^ q ≤ i.val) ↔ (2 ^ q ≤ i.val ∧ 2 ^ q ≤ j.val) := and_comm
      simp only [hand]

/-- Bitwise XOR operation on `Fin (2 ^ q)`. -/
def xorFin {q : Nat} (a b : Fin (2 ^ q)) : Fin (2 ^ q) :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

/-- Left cancellation of `xorFin`. -/
theorem xorFin_eq_iff_right {q : Nat} (i b b' : Fin (2 ^ q)) :
    xorFin i b = xorFin i b' ↔ b = b' := by
  constructor
  · intro h
    have hval : i.val ^^^ b.val = i.val ^^^ b'.val := congrArg Fin.val h
    have h2 : i.val ^^^ (i.val ^^^ b.val) = i.val ^^^ (i.val ^^^ b'.val) :=
      congrArg (i.val ^^^ ·) hval
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
    exact Fin.ext h2
  · rintro rfl; rfl

/-- Right cancellation of `xorFin`. -/
theorem xorFin_eq_iff_left {q : Nat} (i i' b : Fin (2 ^ q)) :
    xorFin i b = xorFin i' b ↔ i = i' := by
  constructor
  · intro h
    have hval : i.val ^^^ b.val = i'.val ^^^ b.val := congrArg Fin.val h
    have h2 : (i.val ^^^ b.val) ^^^ b.val = (i'.val ^^^ b.val) ^^^ b.val :=
      congrArg (· ^^^ b.val) hval
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
    exact Fin.ext h2
  · rintro rfl; rfl

/-- Explicit `±1` Hadamard basis matrix `B_{a,b}` of order `2^q × 2^q`:
`(B_{a,b})_{i, j} = H_q(a, i) * H_q(i ⊕ b, j)`. -/
def hadamardBasisMatrix {R : Type} [Ring R] (q : Nat) (a b : Fin (2 ^ q)) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) R :=
  Matrix.of fun i j => sylvesterHad q a i * sylvesterHad q (xorFin i b) j

private theorem mulVec_dot_self {M N : Nat} (X : Matrix (Fin M) (Fin N) ℝ) (v : Fin N → ℝ) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

/-- Every `hadamardBasisMatrix q a b` is scaled-orthogonal: `B_{a,b} * B_{a,b}ᵀ = (2^q) • 1`. -/
theorem hadamardBasisMatrix_mul_transpose {R : Type} [CommRing R] (q : Nat)
    (a b : Fin (2 ^ q)) :
    hadamardBasisMatrix (R := R) q a b * (hadamardBasisMatrix (R := R) q a b)ᵀ =
      ((2 ^ q : Nat) : R) • (1 : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) R) := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hadamardBasisMatrix, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : (∑ j : Fin (2 ^ q),
      sylvesterHad (R := R) q a i * sylvesterHad (R := R) q (xorFin i b) j *
        (sylvesterHad (R := R) q a i' * sylvesterHad (R := R) q (xorFin i' b) j)) =
      (sylvesterHad (R := R) q a i * sylvesterHad (R := R) q a i') *
        ∑ j : Fin (2 ^ q),
          sylvesterHad (R := R) q (xorFin i b) j * sylvesterHad (R := R) q (xorFin i' b) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have horth := congrArg (fun M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) R =>
    M (xorFin i b) (xorFin i' b)) (sylvesterHad_mul_transpose (R := R) q)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at horth
  rw [horth]
  simp only [xorFin_eq_iff_left]
  by_cases hii : i = i'
  · subst hii
    simp only [↓reduceIte, mul_one]
    have hsq := sylvesterHad_sq_entry (R := R) q a i
    rw [sq] at hsq
    rw [hsq, one_mul]
  · simp [hii]

/-- Column orthogonality of `hadamardBasisMatrix q a b`: `B_{a,b}ᵀ * B_{a,b} = (2^q) • 1` over `ℝ`. -/
theorem hadamardBasisMatrix_transpose_mul (q : Nat) (a b : Fin (2 ^ q)) :
    (hadamardBasisMatrix (R := ℝ) q a b)ᵀ * hadamardBasisMatrix (R := ℝ) q a b =
      ((2 ^ q : Nat) : ℝ) • (1 : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ) := by
  let nR : ℝ := ((2 ^ q : Nat) : ℝ)
  have hn_pos : (0 : ℝ) < nR := by positivity
  let M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ := hadamardBasisMatrix q a b
  have h1 : M * (nR⁻¹ • Mᵀ) = 1 := by
    rw [Matrix.mul_smul, hadamardBasisMatrix_mul_transpose, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hn_pos), one_smul]
  have h2 : (nR⁻¹ • Mᵀ) * M = 1 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  have h3 := congrArg (nR • ·) h2
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hn_pos), one_smul] at h3
  exact h3

/-- Pairwise Frobenius inner product of `{B_{a,b}}`:
`∑ i j, B_{a,b} i j * B_{a',b'} i j = if a = a' ∧ b = b' then (2^q)² else 0`. -/
theorem hadamardBasisMatrix_frob_inner {R : Type} [CommRing R] (q : Nat)
    (a b a' b' : Fin (2 ^ q)) :
    (∑ i : Fin (2 ^ q), ∑ j : Fin (2 ^ q),
      hadamardBasisMatrix (R := R) q a b i j * hadamardBasisMatrix (R := R) q a' b' i j) =
      if a = a' ∧ b = b' then ((2 ^ q : Nat) : R) ^ 2 else 0 := by
  have hstep : ∀ i : Fin (2 ^ q),
      (∑ j : Fin (2 ^ q),
        hadamardBasisMatrix (R := R) q a b i j * hadamardBasisMatrix (R := R) q a' b' i j) =
      (sylvesterHad (R := R) q a i * sylvesterHad (R := R) q a' i) *
        (if b = b' then ((2 ^ q : Nat) : R) else 0) := by
    intro i
    simp only [hadamardBasisMatrix, Matrix.of_apply]
    have hfac : (∑ j : Fin (2 ^ q),
        sylvesterHad (R := R) q a i * sylvesterHad (R := R) q (xorFin i b) j *
          (sylvesterHad (R := R) q a' i * sylvesterHad (R := R) q (xorFin i b') j)) =
        (sylvesterHad (R := R) q a i * sylvesterHad (R := R) q a' i) *
          ∑ j : Fin (2 ^ q),
            sylvesterHad (R := R) q (xorFin i b) j * sylvesterHad (R := R) q (xorFin i b') j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac]
    have horth := congrArg (fun M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) R =>
      M (xorFin i b) (xorFin i b')) (sylvesterHad_mul_transpose (R := R) q)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at horth
    rw [horth]
    simp only [xorFin_eq_iff_right]
    by_cases hbb : b = b' <;> simp [hbb]
  simp_rw [hstep, ← Finset.sum_mul]
  have horth_a := congrArg (fun M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) R => M a a')
    (sylvesterHad_mul_transpose (R := R) q)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at horth_a
  rw [horth_a]
  by_cases haa : a = a' <;> by_cases hbb : b = b' <;> simp [haa, hbb, sq]

/-- Exact Parseval identity for `{B_{a,b}}` in flattened vector coordinates `Fin (n * n) → ℝ`:
`∑ a b, (w ⬝ᵥ matToVec (B_{a,b})) ^ 2 = n² * (w ⬝ᵥ w)`. -/
theorem hadamardBasisMatrix_parseval (q : Nat) (w : Fin (2 ^ q * 2 ^ q) → ℝ) :
    (∑ a : Fin (2 ^ q), ∑ b : Fin (2 ^ q),
      (w ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2) =
      ((2 ^ q : Nat) : ℝ) ^ 2 * (w ⬝ᵥ w) := by
  let n := 2 ^ q
  let nR : ℝ := (n : ℝ)
  have hn_pos : (0 : ℝ) < nR := by positivity
  let Hmat : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
    Matrix.of fun p r =>
      let ab := finProdFinEquiv.symm p
      matToVec (hadamardBasisMatrix (R := ℝ) q ab.1 ab.2) r
  have hH_mul : Hmat * Hmatᵀ = (nR ^ 2) • (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) := by
    ext p p'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Hmat, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hinner := hadamardBasisMatrix_frob_inner (R := ℝ) q
      (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      (finProdFinEquiv.symm p').1 (finProdFinEquiv.symm p').2
    have hsimp : (∑ x : Fin n, ∑ y : Fin n,
        matToVec (hadamardBasisMatrix (R := ℝ) q (finProdFinEquiv.symm p).1
          (finProdFinEquiv.symm p).2) (finProdFinEquiv (x, y)) *
        matToVec (hadamardBasisMatrix (R := ℝ) q (finProdFinEquiv.symm p').1
          (finProdFinEquiv.symm p').2) (finProdFinEquiv (x, y))) =
        ∑ i : Fin n, ∑ j : Fin n,
          hadamardBasisMatrix (R := ℝ) q (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 i j *
          hadamardBasisMatrix (R := ℝ) q (finProdFinEquiv.symm p').1 (finProdFinEquiv.symm p').2 i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [matToVec]
    rw [hsimp, hinner]
    have hiff : ((finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p').1 ∧
        (finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm p').2) ↔ p = p' := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    have hnR : ((2 ^ q : Nat) : ℝ) = nR := rfl
    rw [hnR]
    by_cases hpp : p = p'
    · simp [hpp]
    · simp only [hpp, hiff, ↓reduceIte, mul_zero]
  have hH_tr : Hmatᵀ * Hmat = (nR ^ 2) • (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) := by
    have hsq_pos : (0 : ℝ) < nR ^ 2 := by positivity
    have h1 : Hmat * ((nR ^ 2)⁻¹ • Hmatᵀ) = 1 := by
      rw [Matrix.mul_smul, hH_mul, smul_smul, inv_mul_cancel₀ (ne_of_gt hsq_pos), one_smul]
    have h2 : ((nR ^ 2)⁻¹ • Hmatᵀ) * Hmat = 1 := mul_eq_one_comm.mp h1
    rw [Matrix.smul_mul] at h2
    have h3 := congrArg ((nR ^ 2) • ·) h2
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hsq_pos), one_smul] at h3
    exact h3
  have hdot : (Hmat *ᵥ w) ⬝ᵥ (Hmat *ᵥ w) = nR ^ 2 * (w ⬝ᵥ w) := by
    rw [mulVec_dot_self, hH_tr, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← hdot]
  have hprod_sum : (∑ a : Fin n, ∑ b : Fin n,
      (w ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2) =
      ∑ p : Fin (n * n),
        (w ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q (finProdFinEquiv.symm p).1
          (finProdFinEquiv.symm p).2)) ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun a b => (w ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2)]
    exact (Equiv.sum_comp finProdFinEquiv.symm
      (fun ab : Fin n × Fin n => (w ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q ab.1 ab.2)) ^ 2)).symm
  rw [hprod_sum]
  simp only [dotProduct, Matrix.mulVec, Hmat, Matrix.of_apply, sq]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcomm : (∑ r : Fin (n * n), w r *
      matToVec (hadamardBasisMatrix (R := ℝ) q (finProdFinEquiv.symm p).1
        (finProdFinEquiv.symm p).2) r) =
      ∑ r : Fin (n * n),
        matToVec (hadamardBasisMatrix (R := ℝ) q (finProdFinEquiv.symm p).1
          (finProdFinEquiv.symm p).2) r * w r :=
    Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [hcomm]

/-- Frobenius norm squared of every `hadamardBasisMatrix q a b` equals `(2 ^ q) ^ 2`. -/
theorem hadamardBasisMatrix_frob_sq (q : Nat) (a b : Fin (2 ^ q)) :
    matToVec (hadamardBasisMatrix (R := ℝ) q a b) ⬝ᵥ
      matToVec (hadamardBasisMatrix (R := ℝ) q a b) = ((2 ^ q : Nat) : ℝ) ^ 2 := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have h := hadamardBasisMatrix_frob_inner (R := ℝ) q a b a b
  simpa [matToVec] using h

/-! ## Section 3: Real Symmetric Spectral Diagonalization & Subspace Pruning -/

/-- **Real Symmetric Spectral Diagonalization (`realSymmSpectral`):**
Every real symmetric matrix `G : Matrix (Fin N) (Fin N) ℝ` (`Gᵀ = G`) admits an orthogonal matrix
`U : Matrix (Fin N) (Fin N) ℝ` (`Uᵀ * U = 1 ∧ U * Uᵀ = 1`) and a decreasing eigenvalue vector
`lam : Fin N → ℝ` (`Antitone lam`) satisfying `Uᵀ * G * U = Matrix.diagonal lam`. -/
theorem realSymmSpectral {N : Nat} (G : Matrix (Fin N) (Fin N) ℝ) (hG : Gᵀ = G) :
    ∃ (U : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Antitone lam ∧ Uᵀ * G * U = Matrix.diagonal lam := by
  have hH : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hG
  let U₀ : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hU₀_mul : U₀ᵀ * U₀ = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag₀ : U₀ᵀ * G * U₀ = Matrix.diagonal hH.eigenvalues := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U₀, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp] using h
  let e0 : Fin N ≃ Fin (Fintype.card (Fin N)) := finCongr (Fintype.card_fin N).symm
  let e1 : Fin (Fintype.card (Fin N)) ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
  let σ : Fin N ≃ Fin N := e0.trans e1
  let U : Matrix (Fin N) (Fin N) ℝ := U₀.submatrix id σ
  let lam : Fin N → ℝ := fun i => hH.eigenvalues (σ i)
  have hlam_eq : ∀ i : Fin N, lam i = hH.eigenvalues₀ (e0 i) := fun i => by
    simp [lam, Matrix.IsHermitian.eigenvalues, σ, e1]
  have hanti : Antitone lam := by
    intro i j hij
    rw [hlam_eq i, hlam_eq j]
    exact hH.eigenvalues₀_antitone hij
  have hU_tr : Uᵀ * U = 1 := by
    ext i j
    have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M (σ i) (σ j)) hU₀_mul
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at h1 ⊢
    rw [h1]
    simp only [Equiv.apply_eq_iff_eq]
  have hU_tr' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_tr
  have hdiag : Uᵀ * G * U = Matrix.diagonal lam := by
    ext i j
    have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M (σ i) (σ j)) hdiag₀
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_apply] at h1 ⊢
    rw [h1]
    simp only [Equiv.apply_eq_iff_eq, lam]
  exact ⟨U, lam, hU_tr, hU_tr', hanti, hdiag⟩

/-- Every Gram matrix `Aᵀ * A` is symmetric. -/
theorem gram_symm {M N : Nat} (A : Matrix (Fin M) (Fin N) ℝ) : (Aᵀ * A)ᵀ = Aᵀ * A := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Eigenvalues of a real Gram matrix `Aᵀ * A` are nonnegative. -/
theorem gram_eigenvalues_nonneg {M N : Nat} (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ)
    (hdiag : Uᵀ * (Aᵀ * A) * U = Matrix.diagonal lam) (i : Fin N) :
    0 ≤ lam i := by
  have h := congrArg (fun X : Matrix (Fin N) (Fin N) ℝ => X i i) hdiag
  simp only [Matrix.diagonal_apply_eq] at h
  rw [← h]
  have hre : (Uᵀ * (Aᵀ * A) * U) i i = ∑ r : Fin M, (A * U) r i ^ 2 := by
    have hassoc : Uᵀ * (Aᵀ * A) * U = (A * U)ᵀ * (A * U) := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Matrix.transpose_apply, sq]
  rw [hre]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

/-- Trace of a real Gram matrix `Wᵀ * W` equals the sum of squared entries `‖W‖_F²`. -/
theorem trace_gram_eq_frob_sq {n : Nat} (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (Wᵀ * W) = matToVec W ⬝ᵥ matToVec W := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [matToVec]

/-- **Spectral Subspace Pruning & Large-Minor Extraction (`exists_pruned_large_minor`):**
Let `n = 2 ^ q` with `q ≥ 2`, `N = n * n`, `k = N / 8`, `m = n / 2`, and let
`A : Matrix (Fin M) (Fin N) ℝ` have every `k × k` minor bounded in magnitude by `B` (`1 ≤ B`).
Then there exist a threshold `Λ ≥ 1`, a matrix `U : Matrix (Fin n) (Fin n) ℝ`, and `m`-subsets
`R, C : Fin m ↪ Fin n` such that:
1. `Λ ^ (2 * k) ≤ 2 ^ (M + N) * B ^ 2`,
2. `‖A *ᵥ matToVec U‖₂² ≤ Λ² * (N : ℝ)`,
3. `(U.submatrix R C).det ^ 2 ≥ ((n : ℝ) / 5) ^ m / (2 : ℝ) ^ (2 * n)`. -/
theorem exists_pruned_large_minor {q M : Nat} (hq : 2 ≤ q)
    (A : Matrix (Fin M) (Fin (2 ^ q * 2 ^ q)) ℝ) (B : ℝ) (hB1 : 1 ≤ B)
    (hmin : ∀ (I : KSubset M (2 ^ q * 2 ^ q / 8)) (J : KSubset (2 ^ q * 2 ^ q) (2 ^ q * 2 ^ q / 8)),
      |(A.submatrix (kSubsetEmb I) (kSubsetEmb J)).det| ≤ B) :
    let n := 2 ^ q
    let N := n * n
    let k := N / 8
    let m := n / 2
    ∃ (Λ : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (R C : Fin m ↪ Fin n),
      1 ≤ Λ ∧
      Λ ^ (2 * k) ≤ (2 : ℝ) ^ (M + N) * B ^ 2 ∧
      (A *ᵥ matToVec U) ⬝ᵥ (A *ᵥ matToVec U) ≤ Λ ^ 2 * (N : ℝ) ∧
      ((n : ℝ) / 5) ^ m / (2 : ℝ) ^ (2 * n) ≤ (U.submatrix R C).det ^ 2 := by
  let n := 2 ^ q
  let N := n * n
  let k := N / 8
  let m := n / 2
  have hn_ge4 : 4 ≤ n := by
    have : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    simpa [n] using this
  have hN_ge16 : 16 ≤ N := by dsimp only [N]; nlinarith
  have h8_dvd_N : 8 ∣ N := by
    have h4_dvd : 4 ∣ n := by
      have hq' : q = (q - 2) + 2 := by omega
      rw [show n = 2 ^ q from rfl, hq', pow_add]
      exact dvd_mul_left (2 ^ 2) _
    rcases h4_dvd with ⟨t, ht⟩
    refine ⟨2 * t * t, ?_⟩
    dsimp only [N]; rw [ht]; ring
  have hk_mul8 : 8 * k = N := Nat.mul_div_cancel' h8_dvd_N
  have hk_pos : 0 < k := by omega
  have hk_lt_N : k < N := by omega
  have h2_dvd_n : 2 ∣ n := by
    have hq' : q = (q - 1) + 1 := by omega
    rw [show n = 2 ^ q from rfl, hq', pow_add]
    exact dvd_mul_left 2 _
  have hm_mul2 : 2 * m = n := Nat.mul_div_cancel' h2_dvd_n
  have hm_pos : 0 < m := by omega
  -- Step 1: Spectral decomposition of G = Aᵀ * A
  obtain ⟨UA, lamA, hUA_tr, hUA_tr', hlamA_anti, hUA_diag⟩ :=
    realSymmSpectral (Aᵀ * A) (gram_symm A)
  have hlamA_nn : ∀ i : Fin N, 0 ≤ lamA i := gram_eigenvalues_nonneg A UA lamA hUA_diag
  let topIdx : Fin k ↪ Fin N := ⟨fun j => ⟨j.val, lt_trans j.isLt hk_lt_N⟩, fun a b h =>
    Fin.ext (Fin.mk.inj h)⟩
  let Qk : Matrix (Fin N) (Fin k) ℝ := UA.submatrix id topIdx
  have hQk_ortho : Qkᵀ * Qk = 1 := by
    ext i j
    have h := congrArg (fun X : Matrix (Fin N) (Fin N) ℝ => X (topIdx i) (topIdx j)) hUA_tr
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Qk, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at h ⊢
    rw [h]
    simp only [topIdx.injective.eq_iff]
  have hQk_gram : (A * Qk)ᵀ * (A * Qk) = Matrix.diagonal (fun j : Fin k => lamA (topIdx j)) := by
    ext i j
    have h := congrArg (fun X : Matrix (Fin N) (Fin N) ℝ => X (topIdx i) (topIdx j)) hUA_diag
    have hlhs : ((A * Qk)ᵀ * (A * Qk)) i j = (UAᵀ * (Aᵀ * A) * UA) (topIdx i) (topIdx j) := by
      have hre : (A * Qk)ᵀ * (A * Qk) = Qkᵀ * (Aᵀ * A) * Qk := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A Qk, ← Matrix.mul_assoc]
      rw [hre]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Qk, Matrix.submatrix_apply, id_eq]
      rfl
    rw [hlhs, h]
    simp only [Matrix.diagonal_apply, topIdx.injective.eq_iff]
  let idxK : Fin N := ⟨k - 1, by omega⟩
  have hlamK_pow : lamA idxK ^ k ≤ ((A * Qk)ᵀ * (A * Qk)).det := by
    rw [hQk_gram, Matrix.det_diagonal]
    calc lamA idxK ^ k = ∏ _j : Fin k, lamA idxK := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin k, lamA (topIdx j) := by
            apply Finset.prod_le_prod₀ (fun _ _ => hlamA_nn idxK)
            intro j _
            apply hlamA_anti
            change j.val ≤ k - 1
            have hj := j.isLt; omega
  have hdet_bound : ((A * Qk)ᵀ * (A * Qk)).det ≤ (2 : ℝ) ^ (M + N) * B ^ 2 :=
    det_mul_ortho_le_max_minor A Qk hQk_ortho B (le_trans zero_le_one hB1) hmin
  let Λ : ℝ := max 1 (Real.sqrt (lamA idxK))
  have hΛ_ge1 : 1 ≤ Λ := le_max_left 1 _
  have hΛ_sq_ge : lamA idxK ≤ Λ ^ 2 := by
    have h1 : Real.sqrt (lamA idxK) ≤ Λ := le_max_right 1 _
    have h2 : Real.sqrt (lamA idxK) ^ 2 ≤ Λ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (hlamA_nn idxK)] at h2
  have hΛ_pow : Λ ^ (2 * k) ≤ (2 : ℝ) ^ (M + N) * B ^ 2 := by
    have hrhs_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (M + N) * B ^ 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (M + N) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ B ^ 2 := by nlinarith
      nlinarith
    rcases le_total 1 (Real.sqrt (lamA idxK)) with hle | hge
    · have hΛeq : Λ = Real.sqrt (lamA idxK) := max_eq_right hle
      rw [hΛeq, pow_mul, Real.sq_sqrt (hlamA_nn idxK)]
      exact hlamK_pow.trans hdet_bound
    · have hΛeq : Λ = 1 := max_eq_left hge
      rw [hΛeq, one_pow]
      exact hrhs_ge1
  -- Step 2: Project Hadamard basis {B_{a,b}} onto V⊥ = col(Qk) and average via Parseval
  have hsum_proj : (∑ a : Fin n, ∑ b : Fin n,
      (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ⬝ᵥ
        (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b))) = (k : ℝ) * (N : ℝ) := by
    have hexpand : ∀ a b : Fin n,
        (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ⬝ᵥ
          (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) =
        ∑ r : Fin k, ((fun p => Qk p r) ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2 := by
      intro a b
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, sq]
    simp_rw [hexpand]
    have hswap : (∑ a : Fin n, ∑ r : Fin k, ∑ b : Fin n,
        ((fun p => Qk p r) ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2) =
        ∑ r : Fin k, ∑ a : Fin n, ∑ b : Fin n,
          ((fun p => Qk p r) ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2 := by
      rw [Finset.sum_comm]
    have hinner_comm : ∀ a : Fin n,
        (∑ b : Fin n, ∑ r : Fin k,
          ((fun p => Qk p r) ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2) =
        ∑ r : Fin k, ∑ b : Fin n,
          ((fun p => Qk p r) ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2 :=
      fun _ => Finset.sum_comm
    calc (∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin k,
            ((fun p => Qk p r) ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2)
        = ∑ a : Fin n, ∑ r : Fin k, ∑ b : Fin n,
            ((fun p => Qk p r) ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2 :=
            Finset.sum_congr rfl fun a _ => hinner_comm a
      _ = ∑ r : Fin k, ∑ a : Fin n, ∑ b : Fin n,
            ((fun p => Qk p r) ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2 := hswap
      _ = ∑ r : Fin k, ((n : ℝ) ^ 2 * ((fun p => Qk p r) ⬝ᵥ (fun p => Qk p r))) := by
            refine Finset.sum_congr rfl fun r _ => hadamardBasisMatrix_parseval q (fun p => Qk p r)
      _ = ∑ _r : Fin k, (N : ℝ) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hcol := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X r r) hQk_ortho
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hcol
            have hdot1 : (fun p => Qk p r) ⬝ᵥ (fun p => Qk p r) = 1 := hcol
            rw [hdot1, mul_one]
            simp [N, sq]
      _ = (k : ℝ) * (N : ℝ) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  -- Pigeonhole: exists (a₀, b₀) with ‖Qkᵀ B_{a₀, b₀}‖₂² ≤ k
  have hex_ab : ∃ a₀ b₀ : Fin n,
      (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a₀ b₀)) ⬝ᵥ
        (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a₀ b₀)) ≤ (k : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hgt : (k : ℝ) * (N : ℝ) < ∑ a : Fin n, ∑ b : Fin n,
        (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ⬝ᵥ
          (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) := by
      have hcardN : (0 : Nat) < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      have h1 : (∑ _a : Fin n, ∑ _b : Fin n, (k : ℝ)) <
          ∑ a : Fin n, ∑ b : Fin n,
            (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ⬝ᵥ
              (Qkᵀ *ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcardN)
        intro a _
        apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcardN)
        intro b _
        exact hnone a b
      have hconst : (∑ _a : Fin n, ∑ _b : Fin n, (k : ℝ)) = (k : ℝ) * (N : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, N]; ring
      rwa [hconst] at h1
    linarith
  obtain ⟨a₀, b₀, hab₀⟩ := hex_ab
  let Bmat : Matrix (Fin n) (Fin n) ℝ := hadamardBasisMatrix (R := ℝ) q a₀ b₀
  let bVec : Fin N → ℝ := matToVec Bmat
  let wVec : Fin N → ℝ := Qk *ᵥ (Qkᵀ *ᵥ bVec)
  let uVec : Fin N → ℝ := bVec - wVec
  let W : Matrix (Fin n) (Fin n) ℝ := vecToMat wVec
  let U : Matrix (Fin n) (Fin n) ℝ := vecToMat uVec
  have hw_norm : wVec ⬝ᵥ wVec ≤ (k : ℝ) := by
    have heq : wVec ⬝ᵥ wVec = (Qkᵀ *ᵥ bVec) ⬝ᵥ (Qkᵀ *ᵥ bVec) := by
      rw [show wVec = Qk *ᵥ (Qkᵀ *ᵥ bVec) from rfl, mulVec_dot_self, hQk_ortho, Matrix.one_mulVec]
    rw [heq]; exact hab₀
  have hu_orth_Qk : Qkᵀ *ᵥ uVec = 0 := by
    rw [show uVec = bVec - Qk *ᵥ (Qkᵀ *ᵥ bVec) from rfl, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      hQk_ortho, Matrix.one_mulVec, sub_self]
  have hu_norm : uVec ⬝ᵥ uVec ≤ (N : ℝ) := by
    have hpyth : uVec ⬝ᵥ uVec + wVec ⬝ᵥ wVec = bVec ⬝ᵥ bVec := by
      have huw : uVec ⬝ᵥ wVec = 0 := by
        rw [show wVec = Qk *ᵥ (Qkᵀ *ᵥ bVec) from rfl, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hu_orth_Qk, zero_dotProduct]
      have hbw : bVec = uVec + wVec := by simp [uVec]
      conv_rhs => rw [hbw]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, huw, dotProduct_comm wVec uVec, huw]
      ring
    have hb_sq : bVec ⬝ᵥ bVec = (N : ℝ) := by
      have h := hadamardBasisMatrix_frob_sq q a₀ b₀
      simpa [bVec, Bmat, N, n, sq] using h
    have hw_nn : 0 ≤ wVec ⬝ᵥ wVec := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  -- Step 3: Rayleigh bound ‖A u‖₂² ≤ Λ² * N
  have hAu_bound : (A *ᵥ matToVec U) ⬝ᵥ (A *ᵥ matToVec U) ≤ Λ ^ 2 * (N : ℝ) := by
    rw [show matToVec U = uVec from matToVec_vecToMat uVec]
    let y : Fin N → ℝ := UAᵀ *ᵥ uVec
    have hy_zero : ∀ i : Fin N, i.val < k → y i = 0 := fun i hi => by
      have h := congrFun hu_orth_Qk ⟨i.val, hi⟩
      have htop : topIdx ⟨i.val, hi⟩ = i := Fin.ext rfl
      simpa [y, Qk, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        htop] using h
    have hy_norm : y ⬝ᵥ y = uVec ⬝ᵥ uVec := by
      rw [show y = UAᵀ *ᵥ uVec from rfl, mulVec_dot_self, Matrix.transpose_transpose,
        hUA_tr', Matrix.one_mulVec]
    have hAu_eq : (A *ᵥ uVec) ⬝ᵥ (A *ᵥ uVec) = ∑ i : Fin N, lamA i * y i ^ 2 := by
      have hu_eq : uVec = UA *ᵥ y := by
        simp only [y, Matrix.mulVec_mulVec, hUA_tr', Matrix.one_mulVec]
      rw [hu_eq, Matrix.mulVec_mulVec, mulVec_dot_self, Matrix.transpose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A UA, ← Matrix.mul_assoc, hUA_diag]
      simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hAu_eq]
    calc (∑ i : Fin N, lamA i * y i ^ 2)
        ≤ ∑ i : Fin N, lamA idxK * y i ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi : i.val < k
            · rw [hy_zero i hi]; simp
            · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              apply hlamA_anti
              change idxK.val ≤ i.val
              dsimp only [idxK]; omega
      _ = lamA idxK * (y ⬝ᵥ y) := by
            rw [← Finset.mul_sum]; simp [dotProduct, sq]
      _ = lamA idxK * (uVec ⬝ᵥ uVec) := by rw [hy_norm]
      _ ≤ Λ ^ 2 * (N : ℝ) := by
            exact mul_le_mul hΛ_sq_ge hu_norm (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
              (sq_nonneg Λ)
  -- Step 4: Spectral decomposition of Wᵀ * W to extract an (n/2) × (n/2) large minor of U = B - W
  obtain ⟨UW, lamW, hUW_tr, hUW_tr', hlamW_anti, hUW_diag⟩ :=
    realSymmSpectral (Wᵀ * W) (gram_symm W)
  have hlamW_nn : ∀ i : Fin n, 0 ≤ lamW i := gram_eigenvalues_nonneg W UW lamW hUW_diag
  have hsum_lamW : (∑ i : Fin n, lamW i) ≤ (k : ℝ) := by
    have htr : ∑ i : Fin n, lamW i = Matrix.trace (Wᵀ * W) := by
      have h1 : Matrix.trace (Matrix.diagonal lamW) = ∑ i : Fin n, lamW i := by
        simp [Matrix.trace, Matrix.diag]
      rw [← h1, ← hUW_diag, Matrix.trace_mul_cycle, hUW_tr', Matrix.one_mul]
    rw [htr, trace_gram_eq_frob_sq W, matToVec_vecToMat]
    exact hw_norm
  let botIdx : Fin m ↪ Fin n :=
    ⟨fun j => ⟨m + j.val, by
      have hj : j.val < m := j.isLt
      have h2m : 2 * m = n := hm_mul2
      have : m + j.val < 2 * m := by omega
      exact h2m ▸ this⟩,
     fun a b h => by have hv := Fin.mk.inj h; exact Fin.ext (by omega)⟩
  have hlamW_bot : ∀ j : Fin m, lamW (botIdx j) ≤ (n : ℝ) / 4 := by
    intro j
    have hm_lt : m < n := by
      have h2m : 2 * m = n := hm_mul2
      have : m < 2 * m := by omega
      exact h2m ▸ this
    let idxM : Fin n := ⟨m, hm_lt⟩
    have hle_m : lamW (botIdx j) ≤ lamW idxM := by
      apply hlamW_anti
      change m ≤ m + j.val
      omega
    have hsum_top : ((m + 1 : Nat) : ℝ) * lamW idxM ≤ ∑ i : Fin n, lamW i := by
      let S : Finset (Fin n) := Finset.univ.filter fun i => i.val ≤ m
      have hScard : S.card = m + 1 := by
        have hbi : S = (Finset.range (m + 1)).attach.image
            (fun x => (⟨x.val, by
              have hx := Finset.mem_range.mp x.property
              have : x.val < 2 * m := by omega
              exact hm_mul2 ▸ this⟩ : Fin n)) := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.val, by omega, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩; change a ≤ m; omega
        rw [hbi, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (Fin.mk.inj hab)
      calc ((m + 1 : Nat) : ℝ) * lamW idxM
          = ∑ _i ∈ S, lamW idxM := by rw [Finset.sum_const, hScard, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, lamW i := by
            apply Finset.sum_le_sum
            intro i hi
            apply hlamW_anti
            exact (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, lamW i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              (fun i _ _ => hlamW_nn i)
    have hk_real : (k : ℝ) = (n : ℝ) * (n : ℝ) / 8 := by
      have h8 : (8 : ℝ) * (k : ℝ) = (n : ℝ) * (n : ℝ) := by
        exact_mod_cast hk_mul8
      linarith
    have hm_real : (m : ℝ) = (n : ℝ) / 2 := by
      have h2 : (2 : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hm_mul2
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlamM_nn : 0 ≤ lamW idxM := hlamW_nn idxM
    have hmul_le : ((n : ℝ) / 2) * lamW idxM ≤ (n : ℝ) * (n : ℝ) / 8 := by
      have h1 : ((m + 1 : Nat) : ℝ) = (n : ℝ) / 2 + 1 := by
        push_cast; linarith
      nlinarith
    nlinarith
  let Qm : Matrix (Fin n) (Fin m) ℝ := UW.submatrix id botIdx
  have hQm_ortho : Qmᵀ * Qm = 1 := by
    ext i j
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X (botIdx i) (botIdx j)) hUW_tr
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Qm, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at h ⊢
    rw [h]
    simp only [botIdx.injective.eq_iff]
  -- Lower-bound quadratic form of (U * Qm)ᵀ * (U * Qm)
  have hU_sub : U = Bmat - W := by
    ext i j
    simp [U, W, vecToMat, uVec, bVec, matToVec]
  have hquad_mv : ∀ z : Fin m → ℝ,
      ((n : ℝ) / 5) * (z ⬝ᵥ z) ≤ (U *ᵥ (Qm *ᵥ z)) ⬝ᵥ (U *ᵥ (Qm *ᵥ z)) := by
    intro z
    let x : Fin n → ℝ := Qm *ᵥ z
    have hx_norm : x ⬝ᵥ x = z ⬝ᵥ z := by
      rw [show x = Qm *ᵥ z from rfl, mulVec_dot_self, hQm_ortho, Matrix.one_mulVec]
    have hBx : (Bmat *ᵥ x) ⬝ᵥ (Bmat *ᵥ x) = (n : ℝ) * (z ⬝ᵥ z) := by
      rw [mulVec_dot_self, hadamardBasisMatrix_transpose_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hx_norm]
    have hWx : (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ ((n : ℝ) / 4) * (z ⬝ᵥ z) := by
      have h1 : (W *ᵥ x) ⬝ᵥ (W *ᵥ x) = z ⬝ᵥ ((Qmᵀ * (Wᵀ * W) * Qm) *ᵥ z) := by
        have hxW : W *ᵥ x = (W * Qm) *ᵥ z := by simp only [x, Matrix.mulVec_mulVec]
        rw [hxW, mulVec_dot_self, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc]
      have hQm_diag : Qmᵀ * (Wᵀ * W) * Qm = Matrix.diagonal (fun j : Fin m => lamW (botIdx j)) := by
        ext i j
        have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X (botIdx i) (botIdx j)) hUW_diag
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Qm, Matrix.submatrix_apply, id_eq,
          Matrix.diagonal_apply, botIdx.injective.eq_iff] at h ⊢
        exact h
      rw [h1, hQm_diag]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      calc (∑ j : Fin m, z j * (lamW (botIdx j) * z j))
          = ∑ j : Fin m, lamW (botIdx j) * (z j * z j) :=
              Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : Fin m, ((n : ℝ) / 4) * (z j * z j) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (hlamW_bot j) (mul_self_nonneg _)
        _ = ((n : ℝ) / 4) * (∑ j : Fin m, z j * z j) := by rw [← Finset.mul_sum]
    have hUx : (U *ᵥ x) = Bmat *ᵥ x - W *ᵥ x := by
      rw [hU_sub, Matrix.sub_mulVec]
    rw [hUx]
    have hpt : ∀ i : Fin n,
        (1 / 3 : ℝ) * (Bmat *ᵥ x) i ^ 2 - (1 / 2 : ℝ) * (W *ᵥ x) i ^ 2 ≤
          ((Bmat *ᵥ x) i - (W *ᵥ x) i) ^ 2 := fun i => by
      nlinarith [sq_nonneg (2 * (Bmat *ᵥ x) i - 3 * (W *ᵥ x) i)]
    have hsum_pt : (1 / 3 : ℝ) * ((Bmat *ᵥ x) ⬝ᵥ (Bmat *ᵥ x)) -
        (1 / 2 : ℝ) * ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) ≤
        (Bmat *ᵥ x - W *ᵥ x) ⬝ᵥ (Bmat *ᵥ x - W *ᵥ x) := by
      simp only [dotProduct, Pi.sub_apply]
      have hre1 : (1 / 3 : ℝ) * (∑ i : Fin n, (Bmat *ᵥ x) i * (Bmat *ᵥ x) i) -
          (1 / 2 : ℝ) * (∑ i : Fin n, (W *ᵥ x) i * (W *ᵥ x) i) =
          ∑ i : Fin n, ((1 / 3 : ℝ) * (Bmat *ᵥ x) i ^ 2 - (1 / 2 : ℝ) * (W *ᵥ x) i ^ 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [sq]
      rw [hre1]
      exact Finset.sum_le_sum fun i _ => by simpa [sq] using hpt i
    have hz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  -- Step 5: Spectral decomposition of M_U = (U * Qm)ᵀ * (U * Qm) to lower-bound det M_U
  let MU : Matrix (Fin m) (Fin m) ℝ := (U * Qm)ᵀ * (U * Qm)
  obtain ⟨UM, lamM, hUM_tr, _, _, hUM_diag⟩ := realSymmSpectral MU (gram_symm (U * Qm))
  have hlamM_ge : ∀ j : Fin m, (n : ℝ) / 5 ≤ lamM j := by
    intro j
    let z : Fin m → ℝ := fun i => UM i j
    have hz1 : z ⬝ᵥ z = 1 := by
      have h := congrArg (fun X : Matrix (Fin m) (Fin m) ℝ => X j j) hUM_tr
      simpa [z, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using h
    have hlam_eq : lamM j = (U *ᵥ (Qm *ᵥ z)) ⬝ᵥ (U *ᵥ (Qm *ᵥ z)) := by
      have h := congrArg (fun X : Matrix (Fin m) (Fin m) ℝ => X j j) hUM_diag
      simp only [Matrix.diagonal_apply_eq] at h
      rw [← h]
      have h1 : (UMᵀ * MU * UM) j j = z ⬝ᵥ (MU *ᵥ z) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, z]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      have h2 : (U *ᵥ (Qm *ᵥ z)) ⬝ᵥ (U *ᵥ (Qm *ᵥ z)) = z ⬝ᵥ (MU *ᵥ z) := by
        have hxU : U *ᵥ (Qm *ᵥ z) = (U * Qm) *ᵥ z := by rw [Matrix.mulVec_mulVec]
        rw [hxU, mulVec_dot_self]
      rw [h2]
    rw [hlam_eq]
    simpa [hz1] using hquad_mv z
  have hdet_MU : ((n : ℝ) / 5) ^ m ≤ MU.det := by
    have hdet_eq : MU.det = ∏ j : Fin m, lamM j := by
      have h1 := congrArg Matrix.det hUM_diag
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h1
      have hUdet : UM.det * UM.det = 1 := by
        have h2 := congrArg Matrix.det hUM_tr
        rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
      calc MU.det = (UM.det * UM.det) * MU.det := by rw [hUdet, one_mul]
        _ = UM.det * MU.det * UM.det := by ring
        _ = ∏ j : Fin m, lamM j := h1
    rw [hdet_eq]
    calc ((n : ℝ) / 5) ^ m = ∏ _j : Fin m, ((n : ℝ) / 5) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin m, lamM j :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hlamM_ge j)
  -- Step 6: Cauchy–Binet upper bound on MU.det gives an explicit large m × m minor of U
  have hcb := det_mul_ortho_le_sum_sq_minors U Qm hQm_ortho
  have hex_minor : ∃ (R C : KSubset n m),
      ((n : ℝ) / 5) ^ m / (2 : ℝ) ^ (2 * n) ≤
        (U.submatrix (kSubsetEmb R) (kSubsetEmb C)).det ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hcard_pos : 0 < Fintype.card (KSubset n m) := by
      rw [card_kSubset]
      exact Nat.choose_pos (by omega)
    have hne_univ : (Finset.univ : Finset (KSubset n m)).Nonempty :=
      Finset.card_pos.mp (by simpa [Finset.card_univ] using hcard_pos)
    have hlt : (∑ R : KSubset n m, ∑ C : KSubset n m,
        (U.submatrix (kSubsetEmb R) (kSubsetEmb C)).det ^ 2) <
        ∑ _R : KSubset n m, ∑ _C : KSubset n m, (((n : ℝ) / 5) ^ m / (2 : ℝ) ^ (2 * n)) := by
      apply Finset.sum_lt_sum_of_nonempty hne_univ
      intro R _
      apply Finset.sum_lt_sum_of_nonempty hne_univ
      intro C _
      exact hnone R C
    have hrhs_le : (∑ _R : KSubset n m, ∑ _C : KSubset n m,
        (((n : ℝ) / 5) ^ m / (2 : ℝ) ^ (2 * n))) ≤ ((n : ℝ) / 5) ^ m := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_kSubset]
      have hch : (Nat.choose n m : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.choose_le_two_pow n m
      have hch2 : (Nat.choose n m : ℝ) * (Nat.choose n m : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
        rw [two_mul, pow_add]
        exact mul_le_mul hch hch (Nat.cast_nonneg _) (by positivity)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
      have hnum_nn : (0 : ℝ) ≤ ((n : ℝ) / 5) ^ m := by positivity
      calc (Nat.choose n m : ℝ) * ((Nat.choose n m : ℝ) * (((n : ℝ) / 5) ^ m / (2 : ℝ) ^ (2 * n)))
          = ((Nat.choose n m : ℝ) * (Nat.choose n m : ℝ)) *
              (((n : ℝ) / 5) ^ m / (2 : ℝ) ^ (2 * n)) := by ring
        _ ≤ (2 : ℝ) ^ (2 * n) * (((n : ℝ) / 5) ^ m / (2 : ℝ) ^ (2 * n)) :=
              mul_le_mul_of_nonneg_right hch2 (div_nonneg hnum_nn (le_of_lt hpow_pos))
        _ = ((n : ℝ) / 5) ^ m := mul_div_cancel₀ _ (ne_of_gt hpow_pos)
    have hMU_lt : MU.det < ((n : ℝ) / 5) ^ m := lt_of_le_of_lt hcb (lt_of_lt_of_le hlt hrhs_le)
    linarith
  obtain ⟨R, C, hRC⟩ := hex_minor
  exact ⟨Λ, U, kSubsetEmb R, kSubsetEmb C, hΛ_ge1, hΛ_pow, hAu_bound, hRC⟩

/-! ## Section 4: Master Potential Inequality for Bounded-Coefficient Bilinear Circuits -/

/-- **Raz (2003) Master Bilinear Potential Inequality (`raz03_bilinear_master_ineq`):**
For every power of two `n = 2 ^ q` with `q ≥ 2`, every scalar bound `c ≥ 1`, and every
well-formed `c`-bounded bilinear circuit `B : BilinMatMulCirc ℝ n` computing `n × n` matrix
multiplication:
`(n : ℝ) ^ (n * n / 2) ≤ 2 ^ (10 * n * n) * (2 * c) ^ (8 * S_X + 4 * M + 2 * S_Y + 2 * S_Z)`. -/
theorem raz03_bilinear_master_ineq {q : Nat} (hq : 2 ≤ q)
    (B : BilinMatMulCirc ℝ (2 ^ q)) (hWF : B.WellFormed = true)
    (c : ℝ) (hc1 : 1 ≤ c) (hb : B.AllSymBounded c) (hcomp : B.ComputesMatMul) :
    let n : Nat := 2 ^ q
    ((n : ℝ) ^ (n * n / 2)) ≤
      (2 : ℝ) ^ (10 * (n * n)) *
        (2 * c) ^ (8 * B.leftCirc.size + 4 * B.numMul + 2 * B.rightCirc.size + 2 * B.outCirc.size) := by
  dsimp only
  let n := 2 ^ q
  let N := n * n
  let k := N / 8
  let m := n / 2
  have hn_ge4 : 4 ≤ n := by
    have : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    simpa [n] using this
  have h8_dvd_N : 8 ∣ N := by
    have h4_dvd : 4 ∣ n := by
      have hq' : q = (q - 2) + 2 := by omega
      rw [show n = 2 ^ q from rfl, hq', pow_add]
      exact dvd_mul_left (2 ^ 2) _
    rcases h4_dvd with ⟨t, ht⟩
    refine ⟨2 * t * t, ?_⟩
    dsimp only [N]; rw [ht]; ring
  have hk_mul8 : 8 * k = N := Nat.mul_div_cancel' h8_dvd_N
  have h2_dvd_n : 2 ∣ n := by
    have hq' : q = (q - 1) + 1 := by omega
    rw [show n = 2 ^ q from rfl, hq', pow_add]
    exact dvd_mul_left 2 _
  have hm_mul2 : 2 * m = n := Nat.mul_div_cancel' h2_dvd_n
  have hmn : m * n = N / 2 := by
    have : 2 * (m * n) = N := by dsimp only [N]; rw [← mul_assoc, hm_mul2]
    omega
  have hWF_parts := hWF
  simp only [BilinMatMulCirc.WellFormed, Bool.and_eq_true] at hWF_parts
  have hLWF : B.leftCirc.WellFormed = true := hWF_parts.1.1
  -- Apply exists_pruned_large_minor to A = B.leftCirc.toMatrix with minor bound (2 * c) ^ S_X
  have hB1 : (1 : ℝ) ≤ (2 * c) ^ B.leftCirc.size := one_le_pow₀ (by linarith)
  have hmin : ∀ (I : KSubset B.numMul k) (J : KSubset N k),
      |(B.leftCirc.toMatrix.submatrix (kSubsetEmb I) (kSubsetEmb J)).det| ≤
        (2 * c) ^ B.leftCirc.size := fun I J =>
    morgenstern_minor_sym_bound B.leftCirc hLWF c hc1 hb.1 (kSubsetEmb I) (kSubsetEmb J)
  obtain ⟨Λ, U, R, C, hΛ_ge1, hΛ_pow, hAu_bound, hRC_det⟩ :=
    exists_pruned_large_minor hq B.leftCirc.toMatrix ((2 * c) ^ B.leftCirc.size) hB1 hmin
  have hΛ_pos : (0 : ℝ) < Λ := lt_of_lt_of_le zero_lt_one hΛ_ge1
  -- Scale U ↦ Ũ = Λ⁻¹ • U
  let Utilde : Matrix (Fin n) (Fin n) ℝ := Λ⁻¹ • U
  have hL_vec : B.leftCirc.evalVec (matToVec Utilde) =
      Λ⁻¹ • (B.leftCirc.toMatrix *ᵥ matToVec U) := by
    rw [LinFormCirc.evalVec_eq_mulVec _ hLWF]
    have hmtv : matToVec Utilde = Λ⁻¹ • matToVec U := by
      ext p; simp [Utilde, matToVec]
    rw [hmtv, Matrix.mulVec_smul]
  -- Bound the product of product-gate weights via ∏_t max(1, |x_t|)² ≤ exp(∑_t x_t²) ≤ exp(N)
  have hprod_sq : (∏ t : Fin B.numMul, max (1 : ℝ) |B.leftCirc.evalVec (matToVec Utilde) t|) ^ 2 ≤
      (2 : ℝ) ^ (2 * N) := by
    rw [← Finset.prod_pow]
    have hpt : ∀ t : Fin B.numMul,
        (max (1 : ℝ) |B.leftCirc.evalVec (matToVec Utilde) t|) ^ 2 ≤
          Real.exp ((B.leftCirc.evalVec (matToVec Utilde) t) ^ 2) := by
      intro t
      set x := B.leftCirc.evalVec (matToVec Utilde) t
      have h1 : (max (1 : ℝ) |x|) ^ 2 ≤ x ^ 2 + 1 := by
        rcases le_total 1 |x| with hle | hge
        · rw [max_eq_right hle, sq_abs]; linarith
        · rw [max_eq_left hge]; nlinarith [sq_nonneg x]
      exact h1.trans (Real.add_one_le_exp (x ^ 2))
    have hsum_sq : (∑ t : Fin B.numMul, (B.leftCirc.evalVec (matToVec Utilde) t) ^ 2) ≤ (N : ℝ) := by
      have heq : (∑ t : Fin B.numMul, (B.leftCirc.evalVec (matToVec Utilde) t) ^ 2) =
          (Λ⁻¹ ^ 2) * ((B.leftCirc.toMatrix *ᵥ matToVec U) ⬝ᵥ (B.leftCirc.toMatrix *ᵥ matToVec U)) := by
        rw [hL_vec]
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum, sq]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      have hinv_nn : 0 ≤ Λ⁻¹ ^ 2 := by positivity
      calc (Λ⁻¹ ^ 2) * ((B.leftCirc.toMatrix *ᵥ matToVec U) ⬝ᵥ (B.leftCirc.toMatrix *ᵥ matToVec U))
          ≤ (Λ⁻¹ ^ 2) * (Λ ^ 2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hAu_bound hinv_nn
        _ = (Λ⁻¹ * Λ) ^ 2 * (N : ℝ) := by ring
        _ = (N : ℝ) := by rw [inv_mul_cancel₀ (ne_of_gt hΛ_pos), one_pow, one_mul]
    have hexp_N : Real.exp (N : ℝ) ≤ (2 : ℝ) ^ (2 * N) := by
      have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (N : ℝ) = Real.exp ((N : ℝ) * 1) := by ring_nf
        _ = (Real.exp 1) ^ N := by rw [Real.exp_nat_mul]
        _ ≤ (4 : ℝ) ^ N := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 N
        _ = ((2 : ℝ) ^ 2) ^ N := by norm_num
        _ = (2 : ℝ) ^ (2 * N) := by rw [← pow_mul]
    calc (∏ t : Fin B.numMul, (max (1 : ℝ) |B.leftCirc.evalVec (matToVec Utilde) t|) ^ 2)
        ≤ ∏ t : Fin B.numMul, Real.exp ((B.leftCirc.evalVec (matToVec Utilde) t) ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun t _ => hpt t)
      _ = Real.exp (∑ t : Fin B.numMul, (B.leftCirc.evalVec (matToVec Utilde) t) ^ 2) :=
            (Real.exp_sum _ _).symm
      _ ≤ Real.exp (N : ℝ) := Real.exp_le_exp.mpr hsum_sq
      _ ≤ (2 : ℝ) ^ (2 * N) := hexp_N
  -- Square morgenstern_fixLeft_minor_bound on Utilde
  have hmorg := morgenstern_fixLeft_minor_bound B hWF c hc1 hb hcomp Utilde R C
  have hmorg_sq : |(Utilde.submatrix R C).det| ^ (2 * n) ≤
      (2 * c) ^ (2 * (B.rightCirc.size + B.outCirc.size)) * (2 : ℝ) ^ (2 * N) := by
    have hsq1 : (|(Utilde.submatrix R C).det| ^ n) ^ 2 ≤
        ((2 * c) ^ (B.rightCirc.size + B.outCirc.size) *
          ∏ t : Fin B.numMul, max (1 : ℝ) |B.leftCirc.evalVec (matToVec Utilde) t|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmorg 2
    rw [← pow_mul, mul_comm n 2, mul_pow, ← pow_mul,
      mul_comm (B.rightCirc.size + B.outCirc.size) 2] at hsq1
    exact hsq1.trans (mul_le_mul_of_nonneg_left hprod_sq (by positivity))
  -- Relate |(Utilde.submatrix R C).det|^(2*n) to |(U.submatrix R C).det|^(2*n) / Λ^N
  have hUtilde_det : |(Utilde.submatrix R C).det| ^ (2 * n) * Λ ^ N =
      ((U.submatrix R C).det ^ 2) ^ n := by
    have hsub : Utilde.submatrix R C = Λ⁻¹ • (U.submatrix R C) := by
      ext i j; simp [Utilde, Matrix.submatrix_apply]
    rw [hsub, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hΛ_pos),
      mul_pow, ← pow_mul, inv_pow]
    have hexp : m * (2 * n) = N := by
      have : 2 * m = n := hm_mul2
      dsimp only [N]; nlinarith
    rw [hexp]
    calc (Λ ^ N)⁻¹ * |(U.submatrix R C).det| ^ (2 * n) * Λ ^ N
        = ((Λ ^ N)⁻¹ * Λ ^ N) * |(U.submatrix R C).det| ^ (2 * n) := by ring
      _ = |(U.submatrix R C).det| ^ (2 * n) := by
            rw [inv_mul_cancel₀ (pow_ne_zero N (ne_of_gt hΛ_pos)), one_mul]
      _ = ((U.submatrix R C).det ^ 2) ^ n := by rw [pow_mul, sq_abs]
  -- Lower bound ((U.submatrix R C).det ^ 2) ^ n ≥ ((n / 5) ^ (N / 2)) / 2 ^ (2 * N)
  have hdet_lb : ((n : ℝ) / 5) ^ (N / 2) / (2 : ℝ) ^ (2 * N) ≤
      ((U.submatrix R C).det ^ 2) ^ n := by
    have hpow := pow_le_pow_left₀ (by positivity) hRC_det n
    rw [div_pow, ← pow_mul, ← pow_mul, hmn] at hpow
    have h2n : 2 * n * n = 2 * N := by dsimp only [N]; ring
    rwa [h2n] at hpow
  -- Bound Λ ^ N = (Λ ^ (2 * k)) ^ 4 ≤ 2 ^ (4 * M + 4 * N) * (2 * c) ^ (8 * S_X)
  have hΛ_N : Λ ^ N ≤ (2 : ℝ) ^ (4 * B.numMul + 4 * N) * (2 * c) ^ (8 * B.leftCirc.size) := by
    have hN4 : (2 * k) * 4 = N := by omega
    calc Λ ^ N = (Λ ^ (2 * k)) ^ 4 := by rw [← pow_mul, hN4]
      _ ≤ ((2 : ℝ) ^ (B.numMul + N) * ((2 * c) ^ B.leftCirc.size) ^ 2) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hΛ_pow 4
      _ = (2 : ℝ) ^ ((B.numMul + N) * 4) * (2 * c) ^ (B.leftCirc.size * (2 * 4)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      _ = (2 : ℝ) ^ (4 * B.numMul + 4 * N) * (2 * c) ^ (8 * B.leftCirc.size) := by
            rw [show (B.numMul + N) * 4 = 4 * B.numMul + 4 * N by ring,
              show B.leftCirc.size * (2 * 4) = 8 * B.leftCirc.size by ring]
  -- Combine all bounds!
  have h5_bound : (5 : ℝ) ^ (N / 2) ≤ (2 : ℝ) ^ (2 * N) := by
    have h5le : (5 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
    calc (5 : ℝ) ^ (N / 2) ≤ ((2 : ℝ) ^ 4) ^ (N / 2) :=
            pow_le_pow_left₀ (by norm_num) h5le _
      _ = (2 : ℝ) ^ (4 * (N / 2)) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * N) := by
            apply pow_le_pow_right₀ (by norm_num)
            omega
  have h2M_le : (2 : ℝ) ^ (4 * B.numMul) ≤ (2 * c) ^ (4 * B.numMul) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hpos2N : (0 : ℝ) < (2 : ℝ) ^ (2 * N) := by positivity
  have hpos5 : (0 : ℝ) < (5 : ℝ) ^ (N / 2) := by positivity
  have hstep1 : ((n : ℝ) / 5) ^ (N / 2) ≤
      (2 : ℝ) ^ (2 * N) * (((U.submatrix R C).det ^ 2) ^ n) := by
    rwa [div_le_iff₀ hpos2N, mul_comm] at hdet_lb
  have hstep2 : ((U.submatrix R C).det ^ 2) ^ n ≤
      (2 * c) ^ (2 * (B.rightCirc.size + B.outCirc.size)) * (2 : ℝ) ^ (2 * N) *
        ((2 : ℝ) ^ (4 * B.numMul + 4 * N) * (2 * c) ^ (8 * B.leftCirc.size)) := by
    rw [← hUtilde_det]
    exact mul_le_mul hmorg_sq hΛ_N (by positivity) (by positivity)
  have hstep3 : (n : ℝ) ^ (N / 2) = ((n : ℝ) / 5) ^ (N / 2) * (5 : ℝ) ^ (N / 2) := by
    rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hpos5)]
  change (n : ℝ) ^ (N / 2) ≤ _
  rw [hstep3]
  calc ((n : ℝ) / 5) ^ (N / 2) * (5 : ℝ) ^ (N / 2)
      ≤ ((2 : ℝ) ^ (2 * N) * (((U.submatrix R C).det ^ 2) ^ n)) * (2 : ℝ) ^ (2 * N) := by
          exact mul_le_mul hstep1 h5_bound (by positivity) (by positivity)
    _ ≤ ((2 : ℝ) ^ (2 * N) *
          ((2 * c) ^ (2 * (B.rightCirc.size + B.outCirc.size)) * (2 : ℝ) ^ (2 * N) *
            ((2 : ℝ) ^ (4 * B.numMul + 4 * N) * (2 * c) ^ (8 * B.leftCirc.size)))) *
          (2 : ℝ) ^ (2 * N) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (2 : ℝ) ^ (10 * N) *
          ((2 : ℝ) ^ (4 * B.numMul) *
            ((2 * c) ^ (8 * B.leftCirc.size) *
              (2 * c) ^ (2 * (B.rightCirc.size + B.outCirc.size)))) := by
          rw [pow_add (2 : ℝ) (4 * B.numMul) (4 * N)]
          have h2pow : (2 : ℝ) ^ (2 * N) * (2 : ℝ) ^ (2 * N) * (2 : ℝ) ^ (4 * N) *
              (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (10 * N) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          rw [← h2pow]; ring
    _ ≤ (2 : ℝ) ^ (10 * N) *
          ((2 * c) ^ (4 * B.numMul) *
            ((2 * c) ^ (8 * B.leftCirc.size) *
              (2 * c) ^ (2 * (B.rightCirc.size + B.outCirc.size)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right h2M_le (by positivity)
    _ = (2 : ℝ) ^ (10 * N) *
          (2 * c) ^ (8 * B.leftCirc.size + 4 * B.numMul +
            2 * B.rightCirc.size + 2 * B.outCirc.size) := by
          rw [← pow_add, ← pow_add]; congr 2; omega

end PNP.Raz03MatrixProductRankPotentialCore
