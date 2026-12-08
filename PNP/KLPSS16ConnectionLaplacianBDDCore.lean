/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Connection Laplacians, Hermitian Block Diagonal Dominance (`bDD`), and Schur Closure (`KLPSS '16`)

This module formalizes the matrix foundation of Kyng, Lee, Peng, Sachdeva, and Spielman (*STOC* '16,
`doi:10.1145/2897518.2897640`, Sections 1.1, 3, and Appendices A–B):

1. **Block Matrices, Operator-Norm Loewner Bounds, and `bDD` Matrices (`Definition 1.1`, `Lemma B.1`,
   `Corollary B.2`):**
   - Represents an `n × n` block matrix with `r × r` complex blocks as
     `M : Matrix (V × Fin r) (V × Fin r) ℂ`, with explicit block extraction `block M i j`.
   - Defines `IsBDD M` (`M.IsHermitian` and `∀ i, (∑ j ≠ i, ‖block M i j‖) • 1 ≤ block M i i` in the
     Loewner order `MatrixOrder` using the `L2Operator` spectral norm).
   - Proves that every `bDD` matrix is positive semidefinite (`isBDD_posSemidef`), characterizes
     `IsBDD` via `D - A` splittings (`isBDD_iff_diag_sub`, `Lemma B.1`), and proves sign-flipping
     off-diagonal blocks preserves `bDD` and PSD-ness (`isBDD_sign_flip`, `Corollary B.2`).
2. **Connection Laplacians, Frustrated-Cycle Positive Definiteness, & Unitary Transfer (`Fact A.2`,
   `Lemma B.5`):**
   - Defines weighted unitary connection graphs `ConnectionGraph V r` with edge transport
     `U u v ∈ unitaryGroup (Fin r) ℂ` and vertex PSD potentials `P u`, and proves the exact quadratic
     form identity `ConnectionGraph.laplacian_quadratic_form` and `ConnectionGraph.laplacian_isBDD`.
   - Proves the consensus-kernel characterization for trivial transport (`trivialConnLaplacian_consensus_kernel`),
     and proves the **Frustrated-Cycle Holonomy Criterion (`frustrated_cycle_connLaplacian_posDef`)**:
     whenever a connected graph contains a cycle whose transport monodromy `H` has `IsUnit (1 - H)`,
     the connection Laplacian is strictly positive definite (`PosDef`).
   - Certifies an explicit `4`-vertex `O(2)` (`r = 2`) frustrated-cycle witness with Pythagorean
     rotation separating trivial singular consensus (`det = 0`) from frustrated `PosDef` invertibility
     (`o2_frustrated_cycle4_posDef_vs_trivial_singular`).
   - Proves finite-dimensional complex SVD (`matrix_svd`), `Fact A.2` (`singular_value_unitary_pair_decomp`),
     and `Lemma B.5` (`isBDD_unitary_transfer_decomp`).
3. **Block Schur Complement & `bDD` Closure (`Lemma B.3` + Quotient Identity):**
   - Defines block Schur complements `schurComp M` for partitioned block matrices
     `Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ`, proves Hermiticity, PSD/PD preservation, the
     Crabtree–Haynsworth elimination quotient identity `schurComp_split`, and full **block Schur
     complement `bDD` closure** (`schurComp_single_isBDD`, `schurComp_isBDD`, `Lemma B.3`).
4. **Deterministic `bDD` Spectral Sparsification (`Theorem 3.1`):**
   - Formalizes rank-agnostic Batson–Spielman–Srivastava / `[dCSHS11]` matrix-sum barrier
     sparsification (`bss_psd_sum_sparsification`) and combines it with `Lemma B.5` to prove
     `bdd_spectral_sparsification` (`Theorem 3.1`), producing a `bDD` spectral `ε`-sparsifier with
     at most `10 * n * r / ε^2` nonzero blocks for `0 < ε ≤ 4 / 5` (and `12 * n * r / ε^2` for all
     `0 < ε ≤ 1`).

## Prior-Art Attribution

Strictly extends beyond consensus-only symmetric PSD matrix-weighted Laplacians (`MatrixWeightedLaplacian`)
and exact scalar Kron reduction (`KronReduction`), kernel randomly-pivoted Cholesky (`rpcholesky`), and
mod-`p` streaming linear solvers (`KrylovWiedemann`), formalizing arbitrary `O(r)`/`U(r)` connection
Laplacians, frustrated-cycle invertibility, block Schur `bDD` closure, and `bDD` spectral sparsification.
-/

set_option autoImplicit false

namespace PNP.KLPSS16ConnectionLaplacianBDDCore

open scoped BigOperators InnerProductSpace Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open WithLp

/-! ## Section 1: Block matrices, operator-norm Loewner bounds, and `bDD` -/

section BlockBasics

variable {V : Type*} {r : ℕ}

/-- Extracts the `(i, j)`-th `r × r` block of a block matrix `M : Matrix (V × Fin r) (V × Fin r) ℂ`. -/
def block (M : Matrix (V × Fin r) (V × Fin r) ℂ) (i j : V) : Matrix (Fin r) (Fin r) ℂ :=
  fun a b => M (i, a) (j, b)

/-- Extracts the `i`-th `r`-dimensional subvector of `x : V × Fin r → ℂ`. -/
def blockVec (x : V × Fin r → ℂ) (i : V) : Fin r → ℂ :=
  fun a => x (i, a)

/-- Embeds a local vector `y : Fin r → ℂ` at block index `i₀ : V` and zero elsewhere. -/
def singleBlockVec [DecidableEq V] (i₀ : V) (y : Fin r → ℂ) : V × Fin r → ℂ :=
  fun p => if p.1 = i₀ then y p.2 else 0

/-- Entrywise evaluation of `block M i j`. -/
@[simp]
theorem block_apply (M : Matrix (V × Fin r) (V × Fin r) ℂ) (i j : V) (a b : Fin r) :
    block M i j a b = M (i, a) (j, b) := rfl

/-- Entrywise evaluation of `blockVec x i`. -/
@[simp]
theorem blockVec_apply (x : V × Fin r → ℂ) (i : V) (a : Fin r) :
    blockVec x i a = x (i, a) := rfl

/-- `singleBlockVec i₀ y` agrees with `y` on block `i₀`. -/
@[simp]
theorem singleBlockVec_same [DecidableEq V] (i₀ : V) (y : Fin r → ℂ) (a : Fin r) :
    singleBlockVec i₀ y (i₀, a) = y a := by
  simp [singleBlockVec]

/-- `singleBlockVec i₀ y` vanishes on every block `j ≠ i₀`. -/
@[simp]
theorem singleBlockVec_ne [DecidableEq V] {i₀ j : V} (h : j ≠ i₀) (y : Fin r → ℂ) (a : Fin r) :
    singleBlockVec i₀ y (j, a) = 0 := by
  simp [singleBlockVec, h]

/-- Extensionality for block matrices via their `r × r` blocks. -/
theorem block_ext {M N : Matrix (V × Fin r) (V × Fin r) ℂ}
    (h : ∀ i j : V, block M i j = block N i j) : M = N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrFun (congrFun (h i j) a) b

/-- Block extraction distributes over matrix addition. -/
@[simp]
theorem block_add (M N : Matrix (V × Fin r) (V × Fin r) ℂ) (i j : V) :
    block (M + N) i j = block M i j + block N i j := rfl

/-- Block extraction distributes over matrix subtraction. -/
@[simp]
theorem block_sub (M N : Matrix (V × Fin r) (V × Fin r) ℂ) (i j : V) :
    block (M - N) i j = block M i j - block N i j := rfl

/-- Block extraction commutes with negation. -/
@[simp]
theorem block_neg (M : Matrix (V × Fin r) (V × Fin r) ℂ) (i j : V) :
    block (-M) i j = -block M i j := rfl

/-- Block extraction commutes with real scalar multiplication. -/
@[simp]
theorem block_smul_real (c : ℝ) (M : Matrix (V × Fin r) (V × Fin r) ℂ) (i j : V) :
    block (c • M) i j = c • block M i j := rfl

/-- Block extraction commutes with complex scalar multiplication. -/
@[simp]
theorem block_smul_complex (c : ℂ) (M : Matrix (V × Fin r) (V × Fin r) ℂ) (i j : V) :
    block (c • M) i j = c • block M i j := rfl

/-- Every block of the zero block matrix is zero. -/
@[simp]
theorem block_zero (i j : V) : block (0 : Matrix (V × Fin r) (V × Fin r) ℂ) i j = 0 := rfl

/-- Blocks of the identity block matrix are `1` on the diagonal and `0` off-diagonal. -/
@[simp]
theorem block_one [DecidableEq V] (i j : V) :
    block (1 : Matrix (V × Fin r) (V × Fin r) ℂ) i j = if i = j then 1 else 0 := by
  ext a b
  by_cases hij : i = j
  · subst hij; simp [block, Matrix.one_apply]
  · simp [block, hij]

/-- Block `(i, j)` of `Mᴴ` is `(block M j i)ᴴ`. -/
@[simp]
theorem block_conjTranspose (M : Matrix (V × Fin r) (V × Fin r) ℂ) (i j : V) :
    block Mᴴ i j = (block M j i)ᴴ := rfl

/-- Block-matrix multiplication formula `(M * N)[i, j] = ∑ k, M[i, k] * N[k, j]`. -/
theorem block_mul [Fintype V] (M N : Matrix (V × Fin r) (V × Fin r) ℂ) (i j : V) :
    block (M * N) i j = ∑ k : V, block M i k * block N k j := by
  ext a b
  simp only [block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Block-matrix-vector multiplication formula `blockVec (M *ᵥ x) i = ∑ j, M[i, j] *ᵥ blockVec x j`. -/
theorem blockVec_mulVec [Fintype V] (M : Matrix (V × Fin r) (V × Fin r) ℂ) (x : V × Fin r → ℂ) (i : V) :
    blockVec (M *ᵥ x) i = ∑ j : V, block M i j *ᵥ blockVec x j := by
  ext a
  simp only [blockVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, block]

/-- Block decomposition of the quadratic form `star x ⬝ᵥ (M *ᵥ x)`. -/
theorem block_dotProduct_mulVec [Fintype V] (M : Matrix (V × Fin r) (V × Fin r) ℂ) (x : V × Fin r → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) =
      ∑ i : V, ∑ j : V, star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ a : Fin r, star (x (i, a)) * (M *ᵥ x) (i, a)
      = ∑ a : Fin r, star (x (i, a)) * ∑ j : V, ∑ b : Fin r, M (i, a) (j, b) * x (j, b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    _ = ∑ a : Fin r, ∑ j : V, ∑ b : Fin r, star (x (i, a)) * (M (i, a) (j, b) * x (j, b)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.mul_sum]
    _ = ∑ j : V, ∑ a : Fin r, ∑ b : Fin r, star (x (i, a)) * (M (i, a) (j, b) * x (j, b)) :=
          Finset.sum_comm
    _ = ∑ j : V, star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [dotProduct, blockVec, Matrix.mulVec, block, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => rfl

/-- A block matrix `M` is Hermitian iff `block M i j = (block M j i)ᴴ` for all `i, j`. -/
theorem isHermitian_iff_block (M : Matrix (V × Fin r) (V × Fin r) ℂ) :
    M.IsHermitian ↔ ∀ i j : V, block M i j = (block M j i)ᴴ := by
  constructor
  · intro h i j
    rw [← block_conjTranspose, h.eq]
  · intro h
    refine block_ext fun i j => ?_
    rw [block_conjTranspose, h j i, Matrix.conjTranspose_conjTranspose]

/-- Every diagonal block of a Hermitian block matrix is Hermitian. -/
theorem isHermitian_block_diag {M : Matrix (V × Fin r) (V × Fin r) ℂ}
    (hM : M.IsHermitian) (i : V) : (block M i i).IsHermitian :=
  ((isHermitian_iff_block M).mp hM i i).symm

/-- Predicate asserting that `D : Matrix (V × Fin r) (V × Fin r) ℂ` is block-diagonal. -/
def IsBlockDiag (D : Matrix (V × Fin r) (V × Fin r) ℂ) : Prop :=
  ∀ i j : V, i ≠ j → block D i j = 0

/-- Construct a block-diagonal matrix from its diagonal blocks `d : V → Matrix (Fin r) (Fin r) ℂ`. -/
def blockDiag [DecidableEq V] (d : V → Matrix (Fin r) (Fin r) ℂ) :
    Matrix (V × Fin r) (V × Fin r) ℂ :=
  fun p q => if p.1 = q.1 then d p.1 p.2 q.2 else 0

/-- Block `(i, j)` of `blockDiag d` is `d i` when `i = j` and `0` otherwise. -/
@[simp]
theorem block_blockDiag [DecidableEq V] (d : V → Matrix (Fin r) (Fin r) ℂ) (i j : V) :
    block (blockDiag d) i j = if i = j then d i else 0 := by
  ext a b
  by_cases hij : i = j
  · subst hij; simp [block, blockDiag]
  · simp [block, blockDiag, hij]

/-- `blockDiag d` is block-diagonal. -/
theorem isBlockDiag_blockDiag [DecidableEq V] (d : V → Matrix (Fin r) (Fin r) ℂ) :
    IsBlockDiag (blockDiag d) := by
  intro i j hij
  simp [hij]

/-- Product of two block-diagonal matrices is block-diagonal. -/
theorem isBlockDiag_mul [Fintype V] {D₁ D₂ : Matrix (V × Fin r) (V × Fin r) ℂ}
    (h₁ : IsBlockDiag D₁) (h₂ : IsBlockDiag D₂) : IsBlockDiag (D₁ * D₂) := by
  intro i j hij
  rw [block_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i = k
  · subst hik; rw [h₂ i j hij, Matrix.mul_zero]
  · rw [h₁ i k hik, Matrix.zero_mul]

/-- A block-diagonal matrix is Hermitian iff each diagonal block is Hermitian. -/
theorem isHermitian_blockDiag_iff [DecidableEq V] {d : V → Matrix (Fin r) (Fin r) ℂ} :
    (blockDiag d).IsHermitian ↔ ∀ i : V, (d i).IsHermitian := by
  rw [isHermitian_iff_block]
  constructor
  · intro h i
    have hi := h i i
    simp only [block_blockDiag, ↓reduceIte] at hi
    exact hi.symm
  · intro h i j
    by_cases hij : i = j
    · subst hij; simp [(h i).eq]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]

private theorem singleBlockVec_quad [Fintype V] [DecidableEq V]
    (M : Matrix (V × Fin r) (V × Fin r) ℂ) (i : V) (y : Fin r → ℂ) :
    star (singleBlockVec i y) ⬝ᵥ (M *ᵥ singleBlockVec i y) = star y ⬝ᵥ (block M i i *ᵥ y) := by
  rw [block_dotProduct_mulVec, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · have hv : blockVec (singleBlockVec i y) i = y := by ext a; simp [blockVec]
      simp [hv]
    · intro j _ hji
      have hvj : blockVec (singleBlockVec i y) j = 0 := by ext a; simp [blockVec, hji]
      simp [hvj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hki
    have hvk : blockVec (singleBlockVec i y) k = 0 := by ext a; simp [blockVec, hki]
    simp [hvk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A block-diagonal matrix is PSD iff each diagonal block is PSD. -/
theorem posSemidef_blockDiag_iff [Fintype V] [DecidableEq V]
    {d : V → Matrix (Fin r) (Fin r) ℂ} :
    (blockDiag d).PosSemidef ↔ ∀ i : V, (d i).PosSemidef := by
  constructor
  · intro h i
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_blockDiag_iff.mp h.1) i)
      fun y => ?_
    have hq := h.dotProduct_mulVec_nonneg (singleBlockVec i y)
    simp only [singleBlockVec_quad, block_blockDiag, ↓reduceIte] at hq; exact hq
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_blockDiag_iff.mpr fun i => (h i).1) fun x => ?_
    rw [block_dotProduct_mulVec]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simpa only [block_blockDiag, ↓reduceIte] using (h i).dotProduct_mulVec_nonneg (blockVec x i)
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A block-diagonal matrix is `PosDef` iff each diagonal block is `PosDef`. -/
theorem posDef_blockDiag_iff [Fintype V] [DecidableEq V]
    {d : V → Matrix (Fin r) (Fin r) ℂ} :
    (blockDiag d).PosDef ↔ ∀ i : V, (d i).PosDef := by
  constructor
  · intro h i
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ((isHermitian_blockDiag_iff.mp h.1) i)
      fun y hy => ?_
    have hne : singleBlockVec i y ≠ 0 := fun h0 => hy (by
      ext a; simpa using congrFun h0 (i, a))
    have hq := h.dotProduct_mulVec_pos hne
    simp only [singleBlockVec_quad, block_blockDiag, ↓reduceIte] at hq; exact hq
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_blockDiag_iff.mpr fun i => (h i).1) fun x hx => ?_
    have hne : ∃ i : V, blockVec x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (by ext ⟨i, a⟩; exact congrFun (hall i) a)
    obtain ⟨i₀, hi₀⟩ := hne
    rw [block_dotProduct_mulVec]
    have hdiag : ∀ i : V,
        (∑ j : V, star (blockVec x i) ⬝ᵥ (block (blockDiag d) i j *ᵥ blockVec x j)) =
          star (blockVec x i) ⬝ᵥ (d i *ᵥ blockVec x i) := fun i => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]
    exact Finset.sum_pos' (fun i _ => (h i).posSemidef.dotProduct_mulVec_nonneg (blockVec x i))
      ⟨i₀, Finset.mem_univ i₀, (h i₀).dotProduct_mulVec_pos hi₀⟩

/-- A block-diagonal matrix with invertible diagonal blocks has inverse given blockwise. -/
theorem blockDiag_inv [Fintype V] [DecidableEq V] {d : V → Matrix (Fin r) (Fin r) ℂ}
    (hd : ∀ i : V, IsUnit (d i)) :
    (blockDiag d)⁻¹ = blockDiag (fun i => (d i)⁻¹) := by
  have hmul : blockDiag d * blockDiag (fun i => (d i)⁻¹) = 1 := by
    refine block_ext fun i j => ?_
    rw [block_mul, block_one]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [block_blockDiag, ↓reduceIte]
        exact Matrix.mul_nonsing_inv (d i) ((Matrix.isUnit_iff_isUnit_det _).mp (hd i))
      · intro k _ hki
        have hki' : i ≠ k := Ne.symm hki
        simp [hki']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]
  exact Matrix.inv_eq_right_inv hmul

end BlockBasics

/-! ## Section 1B: Operator-norm Loewner bounds on `Matrix n n ℂ` -/

section OperatorNormLoewner

variable {n : Type*} [Fintype n]

/-- Real part of `star x ⬝ᵥ x` equals `‖toLp 2 x‖ ^ 2`. -/
theorem re_dotProduct_self_eq_norm_sq (x : n → ℂ) :
    RCLike.re (star x ⬝ᵥ x) = ‖toLp 2 x‖ ^ 2 := by
  have h1 : ⟪toLp 2 x, toLp 2 x⟫_ℂ = star x ⬝ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 : RCLike.re ⟪toLp 2 x, toLp 2 x⟫_ℂ = ‖toLp 2 x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
    simp [Complex.coe_algebraMap, ← Complex.ofReal_pow]
  rwa [← h1]

/-- Complex `star x ⬝ᵥ x` equals `(‖toLp 2 x‖ ^ 2 : ℂ)`. -/
theorem dotProduct_self_eq_norm_sq (x : n → ℂ) :
    star x ⬝ᵥ x = ((‖toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ⟪toLp 2 x, toLp 2 x⟫_ℂ = star x ⬝ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [← h1, inner_self_eq_norm_sq_to_K]
  simp [Complex.coe_algebraMap, ← Complex.ofReal_pow]

/-- If `x ≠ 0` then `0 < RCLike.re (star x ⬝ᵥ x)`. -/
theorem re_dotProduct_self_pos {x : n → ℂ} (hx : x ≠ 0) :
    0 < RCLike.re (star x ⬝ᵥ x) := by
  rw [re_dotProduct_self_eq_norm_sq]
  have hne : toLp 2 x ≠ 0 := fun h => hx (congrArg ofLp h)
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Hermitian quadratic form `star x ⬝ᵥ (H *ᵥ x)` is real (`Complex.im = 0`). -/
theorem hermitian_dotProduct_mulVec_im {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
  have hconj : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
    simpa [star_star] using hH.star_dotProduct_mulVec_comm x x
  have hre : (star (star x ⬝ᵥ (H *ᵥ x))).im = -(star x ⬝ᵥ (H *ᵥ x)).im := rfl
  linarith [congrArg Complex.im hconj]

/-- Real quadratic form nonnegativity implies `PosSemidef` for Hermitian matrices. -/
theorem posSemidef_of_re_dotProduct_nonneg {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (h : ∀ x : n → ℂ, 0 ≤ RCLike.re (star x ⬝ᵥ (H *ᵥ x))) : H.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [Complex.nonneg_iff]
  exact ⟨h x, (hermitian_dotProduct_mulVec_im hH x).symm⟩

/-- Real quadratic form positivity implies `PosDef` for Hermitian matrices. -/
theorem posDef_of_re_dotProduct_pos {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (h : ∀ x : n → ℂ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ (H *ᵥ x))) : H.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
  rw [Complex.pos_iff]
  exact ⟨h x hx, (hermitian_dotProduct_mulVec_im hH x).symm⟩

/-- Cauchy–Schwarz bound for the `L2Operator` norm of any square matrix. -/
theorem norm_dotProduct_mulVec_le [DecidableEq n] (A : Matrix n n ℂ) (u v : n → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ ‖A‖ * ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
  have hinner : star u ⬝ᵥ (A *ᵥ v) = ⟪toLp 2 u, toLp 2 (A *ᵥ v)⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner]
  calc ‖⟪toLp 2 u, toLp 2 (A *ᵥ v)⟫_ℂ‖
      ≤ ‖toLp 2 u‖ * ‖toLp 2 (A *ᵥ v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖toLp 2 u‖ * (‖A‖ * ‖toLp 2 v‖) := by
        gcongr
        exact A.l2_opNorm_mulVec (toLp 2 v)
    _ = ‖A‖ * ‖toLp 2 u‖ * ‖toLp 2 v‖ := by ring

omit [Fintype n] in
/-- Scalar `c • 1` is Hermitian when `c : ℝ`. -/
theorem isHermitian_real_smul_one [DecidableEq n] (c : ℝ) : (c • (1 : Matrix n n ℂ)).IsHermitian := by
  ext a b
  by_cases hab : a = b <;>
    simp [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, hab, eq_comm]

/-- Quadratic form of `(c • 1)` with real scalar `c`. -/
theorem re_dotProduct_real_smul_one [DecidableEq n] (c : ℝ) (x : n → ℂ) :
    RCLike.re (star x ⬝ᵥ ((c • (1 : Matrix n n ℂ)) *ᵥ x)) = c * ‖toLp 2 x‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
    dotProduct_self_eq_norm_sq, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]

omit [Fintype n] in
/-- `c • 1` is PSD for `0 ≤ c`. -/
theorem posSemidef_real_smul_one [DecidableEq n] {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix n n ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hc

omit [Fintype n] in
/-- `c • 1` is `PosDef` for `0 < c`. -/
theorem posDef_real_smul_one [DecidableEq n] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix n n ℂ)).PosDef :=
  Matrix.PosDef.one.smul hc

/-- Any Hermitian matrix `H` satisfies `-(‖H‖ • 1) ≤ H` and `H ≤ ‖H‖ • 1` in `MatrixOrder`. -/
theorem hermitian_le_norm_smul_one [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H ≤ ‖H‖ • (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff]
  refine posSemidef_of_re_dotProduct_nonneg ((isHermitian_real_smul_one ‖H‖).sub hH) fun x => ?_
  have hlin : RCLike.re (star x ⬝ᵥ ((‖H‖ • (1 : Matrix n n ℂ) - H) *ᵥ x)) =
      ‖H‖ * ‖toLp 2 x‖ ^ 2 - RCLike.re (star x ⬝ᵥ (H *ᵥ x)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, re_dotProduct_real_smul_one]
  rw [hlin]
  have hcs : RCLike.re (star x ⬝ᵥ (H *ᵥ x)) ≤ ‖H‖ * ‖toLp 2 x‖ ^ 2 := by
    calc RCLike.re (star x ⬝ᵥ (H *ᵥ x))
        ≤ ‖star x ⬝ᵥ (H *ᵥ x)‖ := Complex.re_le_norm _
      _ ≤ ‖H‖ * ‖toLp 2 x‖ * ‖toLp 2 x‖ := norm_dotProduct_mulVec_le H x x
      _ = ‖H‖ * ‖toLp 2 x‖ ^ 2 := by ring
  linarith

/-- Any Hermitian matrix `H` satisfies `-(‖H‖ • 1) ≤ H` in `MatrixOrder`. -/
theorem neg_norm_smul_one_le_hermitian [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    -(‖H‖ • (1 : Matrix n n ℂ)) ≤ H := by
  have hneg := hermitian_le_norm_smul_one hH.neg
  rw [norm_neg] at hneg
  rw [Matrix.le_iff, sub_neg_eq_add]
  rw [Matrix.le_iff, sub_neg_eq_add] at hneg
  rwa [add_comm]

/-- If `H` is Hermitian and `-(c • 1) ≤ H` and `H ≤ c • 1` with `0 ≤ c`, then `‖H‖ ≤ c`. -/
theorem norm_le_of_hermitian_sandwich [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c)
    (hlo : -(c • (1 : Matrix n n ℂ)) ≤ H) (hhi : H ≤ c • (1 : Matrix n n ℂ)) :
    ‖H‖ ≤ c := by
  have hnorm_diag : ‖H‖ = ‖Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues)‖ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [hnorm_diag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
  intro i
  let v : n → ℂ := ⇑(hH.eigenvectorBasis i)
  have hv_norm : ‖toLp 2 v‖ = 1 := by simp [v, hH.eigenvectorBasis.orthonormal.1 i]
  have hq_val : star v ⬝ᵥ (H *ᵥ v) = (hH.eigenvalues i : ℂ) := by
    rw [show H *ᵥ v = (hH.eigenvalues i : ℂ) • v by simpa [v, Complex.real_smul] using hH.mulVec_eigenvectorBasis i,
      dotProduct_smul, dotProduct_self_eq_norm_sq, hv_norm, one_pow, Complex.ofReal_one, smul_eq_mul, mul_one]
  have hlo_s : -c ≤ hH.eigenvalues i := by
    rw [Matrix.le_iff, sub_neg_eq_add] at hlo
    have hq_lo := hlo.re_dotProduct_nonneg v
    rw [Matrix.add_mulVec, dotProduct_add, map_add, re_dotProduct_real_smul_one, hq_val, hv_norm,
      one_pow, mul_one, RCLike.re_to_complex, Complex.ofReal_re] at hq_lo
    linarith
  have hhi_s : hH.eigenvalues i ≤ c := by
    have hq_hi := (Matrix.le_iff.mp hhi).re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, re_dotProduct_real_smul_one, hq_val, hv_norm,
      one_pow, mul_one, RCLike.re_to_complex, Complex.ofReal_re] at hq_hi
    linarith
  simpa [Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr ⟨hlo_s, hhi_s⟩

/-- If `0 ≤ A` and `A ≤ c • 1` (`0 ≤ c`), then `‖A‖ ≤ c`. -/
theorem norm_le_of_nonneg_le_smul_one [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hle : A ≤ c • (1 : Matrix n n ℂ)) : ‖A‖ ≤ c := by
  refine norm_le_of_hermitian_sandwich hA.1 hc ?_ hle
  rw [Matrix.le_iff, sub_neg_eq_add]
  exact hA.add (posSemidef_real_smul_one hc)

/-- If `c • 1 ≤ H` with `0 < c`, then `H.PosDef`, `IsUnit H`,
`H⁻¹ ≤ c⁻¹ • 1`, and `‖H⁻¹‖ ≤ c⁻¹`. -/
theorem posDef_and_inv_norm_le_of_smul_one_le [DecidableEq n] {H : Matrix n n ℂ}
    {c : ℝ} (hc : 0 < c) (hle : c • (1 : Matrix n n ℂ) ≤ H) :
    H.PosDef ∧ IsUnit H ∧ H⁻¹ ≤ c⁻¹ • (1 : Matrix n n ℂ) ∧ ‖H⁻¹‖ ≤ c⁻¹ := by
  have hpd : H.PosDef :=
    (add_sub_cancel (c • (1 : Matrix n n ℂ)) H) ▸ (posDef_real_smul_one hc).add_posSemidef (Matrix.le_iff.mp hle)
  let uH : (Matrix n n ℂ)ˣ := hpd.isUnit.unit
  let uc : (Matrix n n ℂ)ˣ := (posDef_real_smul_one (n := n) hc).isUnit.unit
  have hinv_c : (c • (1 : Matrix n n ℂ))⁻¹ = c⁻¹ • (1 : Matrix n n ℂ) := Matrix.inv_eq_right_inv (by
    rw [Algebra.smul_mul_assoc, Matrix.one_mul, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hc.ne', one_smul])
  have hinv_le : H⁻¹ ≤ c⁻¹ • (1 : Matrix n n ℂ) := by
    have hres := CStarAlgebra.inv_le_inv (posDef_real_smul_one (n := n) hc).posSemidef.nonneg
      (show (uc : Matrix n n ℂ) ≤ uH from hle)
    have hinv_uH : ((uH⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = H⁻¹ := (Matrix.inv_eq_right_inv uH.mul_inv).symm
    have hinv_uc : ((uc⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = (c • (1 : Matrix n n ℂ))⁻¹ :=
      (Matrix.inv_eq_right_inv uc.mul_inv).symm
    rwa [hinv_uH, hinv_uc, hinv_c] at hres
  exact ⟨hpd, hpd.isUnit, hinv_le, norm_le_of_nonneg_le_smul_one hpd.inv.posSemidef (inv_nonneg.mpr hc.le) hinv_le⟩

/-- Congruence preserves Loewner order `≤`: if `A ≤ B`, then `Cᴴ * A * C ≤ Cᴴ * B * C`. -/
theorem conjTranspose_mul_le_conjTranspose_mul {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (C : Matrix m n ℂ) (hAB : A ≤ B) :
    Cᴴ * A * C ≤ Cᴴ * B * C := by
  rw [Matrix.le_iff] at hAB ⊢
  have hdiff : Cᴴ * B * C - Cᴴ * A * C = Cᴴ * (B - A) * C := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact hAB.conjTranspose_mul_mul_same C

/-- Left-right congruence preserves Loewner order `≤`: if `A ≤ B`, then `C * A * Cᴴ ≤ C * B * Cᴴ`. -/
theorem mul_conjTranspose_le_mul_conjTranspose {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (C : Matrix n m ℂ) (hAB : A ≤ B) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    conjTranspose_mul_le_conjTranspose_mul Cᴴ hAB

end OperatorNormLoewner

/-! ## Section 1C: Hermitian Block Diagonally Dominant (`bDD`) matrices (`Def 1.1`, `Lemma B.1`, `Cor B.2`) -/

section BDDDefinition

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- **Hermitian Block Diagonally Dominant (`bDD`) Matrix (`KLPSS '16`, Definition 1.1):**
A Hermitian block matrix `M : Matrix (V × Fin r) (V × Fin r) ℂ` is `bDD` if for every block
row `i : V`, `block M i i ≥ (∑ j ≠ i, ‖block M i j‖) • 1` in the Loewner order. -/
def IsBDD (M : Matrix (V × Fin r) (V × Fin r) ℂ) : Prop :=
  M.IsHermitian ∧
    ∀ i : V, (∑ j ∈ Finset.univ.erase i, ‖block M i j‖) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      block M i i

/-- Every `bDD` matrix is Hermitian. -/
theorem IsBDD.isHermitian {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M) : M.IsHermitian :=
  hM.1

/-- Zero matrix is `bDD`. -/
theorem isBDD_zero : IsBDD (0 : Matrix (V × Fin r) (V × Fin r) ℂ) := by
  refine ⟨Matrix.isHermitian_zero, fun i => ?_⟩
  simp [block_zero]

/-- Sum of two `bDD` matrices is `bDD` (by triangle inequality for operator norm). -/
theorem isBDD_add {M N : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M) (hN : IsBDD N) :
    IsBDD (M + N) := by
  refine ⟨hM.1.add hN.1, fun i => ?_⟩
  have hsum_le : (∑ j ∈ Finset.univ.erase i, ‖block (M + N) i j‖) ≤
      (∑ j ∈ Finset.univ.erase i, ‖block M i j‖) +
      (∑ j ∈ Finset.univ.erase i, ‖block N i j‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => norm_add_le _ _
  have h1 : (∑ j ∈ Finset.univ.erase i, ‖block (M + N) i j‖) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      ((∑ j ∈ Finset.univ.erase i, ‖block M i j‖) +
       (∑ j ∈ Finset.univ.erase i, ‖block N i j‖)) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact posSemidef_real_smul_one (sub_nonneg.mpr hsum_le)
  have h2 : ((∑ j ∈ Finset.univ.erase i, ‖block M i j‖) +
      (∑ j ∈ Finset.univ.erase i, ‖block N i j‖)) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      block M i i + block N i i := by
    rw [add_smul]
    exact add_le_add (hM.2 i) (hN.2 i)
  exact h1.trans h2

/-- Nonnegative real scalar multiple of a `bDD` matrix is `bDD`. -/
theorem isBDD_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {M : Matrix (V × Fin r) (V × Fin r) ℂ}
    (hM : IsBDD M) : IsBDD (c • M) := by
  have hH : (c • M).IsHermitian := by
    ext p q
    simp [Matrix.conjTranspose_apply, Complex.real_smul, hM.1.apply]
  refine ⟨hH, fun i => ?_⟩
  have hsum : (∑ j ∈ Finset.univ.erase i, ‖block (c • M) i j‖) =
      c * (∑ j ∈ Finset.univ.erase i, ‖block M i j‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [block_smul_real, norm_smul, Real.norm_of_nonneg hc]
  rw [hsum, mul_smul, block_smul_real, Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp (hM.2 i)).smul hc

/-- Finite sum of `bDD` matrices is `bDD`. -/
theorem isBDD_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (V × Fin r) (V × Fin r) ℂ)
    (h : ∀ k ∈ s, IsBDD (M k)) : IsBDD (∑ k ∈ s, M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isBDD_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact isBDD_add (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

/-- Principal submatrix of a `bDD` matrix along an injective vertex map `e : W → V` is `bDD`. -/
theorem isBDD_principalSubmatrix {W : Type*} [Fintype W] [DecidableEq W]
    {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M) {e : W → V} (he : Function.Injective e) :
    IsBDD (M.submatrix (Prod.map e id) (Prod.map e id)) := by
  let M' := M.submatrix (Prod.map e id) (Prod.map e id)
  refine ⟨hM.1.submatrix _, fun i => ?_⟩
  have hblk : ∀ u v : W, block M' u v = block M (e u) (e v) := fun u v => rfl
  rw [hblk i i]
  have hsum_le : (∑ j ∈ Finset.univ.erase i, ‖block M' i j‖) ≤
      ∑ v ∈ Finset.univ.erase (e i), ‖block M (e i) v‖ := by
    simp_rw [hblk]
    calc (∑ j ∈ Finset.univ.erase i, ‖block M (e i) (e j)‖)
        = ∑ v ∈ (Finset.univ.erase i).image e, ‖block M (e i) v‖ := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact he hab
      _ ≤ ∑ v ∈ Finset.univ.erase (e i), ‖block M (e i) v‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
            exact Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_erase.mp hj).1 (he hEq), Finset.mem_univ _⟩
  have h1 : (∑ j ∈ Finset.univ.erase i, ‖block M' i j‖) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      (∑ v ∈ Finset.univ.erase (e i), ‖block M (e i) v‖) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact posSemidef_real_smul_one (sub_nonneg.mpr hsum_le)
  exact h1.trans (hM.2 (e i))

/-- **Every `bDD` matrix is positive semidefinite (`KLPSS '16`, Lemma B.5 corollary):**
proved directly via Cauchy–Schwarz + AM-GM on block off-diagonal bilinear pairings. -/
theorem IsBDD.posSemidef {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M) : M.PosSemidef := by
  refine posSemidef_of_re_dotProduct_nonneg hM.1 fun x => ?_
  rw [block_dotProduct_mulVec, map_sum RCLike.re]
  have hdiag_split : ∀ i : V,
      RCLike.re (∑ j : V, star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j)) =
      RCLike.re (star (blockVec x i) ⬝ᵥ (block M i i *ᵥ blockVec x i)) +
      ∑ j ∈ Finset.univ.erase i,
        RCLike.re (star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j)) := fun i => by
    rw [map_sum RCLike.re, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp_rw [hdiag_split, Finset.sum_add_distrib]
  have hdom : ∀ i : V,
      (∑ j ∈ Finset.univ.erase i, ‖block M i j‖ * ‖toLp 2 (blockVec x i)‖ ^ 2) ≤
      RCLike.re (star (blockVec x i) ⬝ᵥ (block M i i *ᵥ blockVec x i)) := fun i => by
    have hi := (Matrix.le_iff.mp (hM.2 i)).re_dotProduct_nonneg (blockVec x i)
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, re_dotProduct_real_smul_one] at hi
    rw [← Finset.sum_mul]; linarith
  have hsum_dom := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hdom i
  have hsym_norm : ∀ i j : V, ‖block M j i‖ = ‖block M i j‖ := fun i j => by
    rw [← Matrix.l2_opNorm_conjTranspose, ← (isHermitian_iff_block M).mp hM.1 i j]
  have hswap : (∑ i : V, ∑ j ∈ Finset.univ.erase i, ‖block M i j‖ * ‖toLp 2 (blockVec x j)‖ ^ 2) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, ‖block M i j‖ * ‖toLp 2 (blockVec x i)‖ ^ 2 := by
    have hrw : ∀ i : V, (∑ j ∈ Finset.univ.erase i, ‖block M i j‖ * ‖toLp 2 (blockVec x j)‖ ^ 2) =
        ∑ j : V, if i = j then 0 else ‖block M i j‖ * ‖toLp 2 (blockVec x j)‖ ^ 2 := fun i => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1.symm]
    have hrw' : ∀ i : V, (∑ j ∈ Finset.univ.erase i, ‖block M i j‖ * ‖toLp 2 (blockVec x i)‖ ^ 2) =
        ∑ j : V, if j = i then 0 else ‖block M j i‖ * ‖toLp 2 (blockVec x i)‖ ^ 2 := fun i => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1, hsym_norm i j]
    simp_rw [hrw, hrw']; exact Finset.sum_comm
  have havg : 0 ≤ ∑ i : V, ∑ j ∈ Finset.univ.erase i,
      (‖block M i j‖ * ((‖toLp 2 (blockVec x i)‖ ^ 2 + ‖toLp 2 (blockVec x j)‖ ^ 2) / 2) +
       RCLike.re (star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j))) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hcs : -RCLike.re (star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j)) ≤
        ‖block M i j‖ * ‖toLp 2 (blockVec x i)‖ * ‖toLp 2 (blockVec x j)‖ := by
      have hre : -RCLike.re (star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j)) ≤
          ‖-(star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j))‖ := by
        rw [← map_neg, RCLike.re_to_complex]; exact Complex.re_le_norm _
      rw [norm_neg] at hre; exact hre.trans (norm_dotProduct_mulVec_le _ _ _)
    have ham : ‖block M i j‖ * ‖toLp 2 (blockVec x i)‖ * ‖toLp 2 (blockVec x j)‖ ≤
        ‖block M i j‖ * ((‖toLp 2 (blockVec x i)‖ ^ 2 + ‖toLp 2 (blockVec x j)‖ ^ 2) / 2) := by
      nlinarith [norm_nonneg (block M i j),
        sq_nonneg (‖toLp 2 (blockVec x i)‖ - ‖toLp 2 (blockVec x j)‖)]
    linarith
  have hsplit_sum :
      (∑ i : V, ∑ j ∈ Finset.univ.erase i,
        (‖block M i j‖ * ((‖toLp 2 (blockVec x i)‖ ^ 2 + ‖toLp 2 (blockVec x j)‖ ^ 2) / 2) +
         RCLike.re (star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j)))) =
      (∑ i : V, ∑ j ∈ Finset.univ.erase i, ‖block M i j‖ * ‖toLp 2 (blockVec x i)‖ ^ 2) +
      ∑ i : V, ∑ j ∈ Finset.univ.erase i,
        RCLike.re (star (blockVec x i) ⬝ᵥ (block M i j *ᵥ blockVec x j)) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    have hhalf : ∀ i j : V,
        ‖block M i j‖ * ((‖toLp 2 (blockVec x i)‖ ^ 2 + ‖toLp 2 (blockVec x j)‖ ^ 2) / 2) =
        (1 / 2 : ℝ) * (‖block M i j‖ * ‖toLp 2 (blockVec x i)‖ ^ 2) +
        (1 / 2 : ℝ) * (‖block M i j‖ * ‖toLp 2 (blockVec x j)‖ ^ 2) := fun i j => by ring
    simp_rw [hhalf, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hswap]; ring
  linarith

/-- **Lemma B.1 (`KLPSS '16`):** A Hermitian block matrix `M` is `bDD` if and only if
`M = D - A` where `D` is block-diagonal, `A` is Hermitian, and
`∀ i, (∑ j : V, ‖block A i j‖) • 1 ≤ block D i i`. -/
theorem isBDD_iff_diag_sub (M : Matrix (V × Fin r) (V × Fin r) ℂ) :
    IsBDD M ↔ ∃ D A : Matrix (V × Fin r) (V × Fin r) ℂ,
      IsBlockDiag D ∧ A.IsHermitian ∧ M = D - A ∧
      ∀ i : V, (∑ j : V, ‖block A i j‖) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤ block D i i := by
  constructor
  · intro hM
    let D := blockDiag (fun i => block M i i)
    let A : Matrix (V × Fin r) (V × Fin r) ℂ := fun p q => if p.1 = q.1 then 0 else -M p q
    have hA_herm : A.IsHermitian := (isHermitian_iff_block A).mpr fun i j => by
      by_cases hij : i = j
      · subst hij; simp [show block A i i = 0 by ext a b; simp [A, block]]
      · ext a b; simp only [block, A, hij, Ne.symm hij, ↓reduceIte, Matrix.conjTranspose_apply]
        simpa [block, Matrix.conjTranspose_apply] using
          congrArg Neg.neg (congrFun (congrFun ((isHermitian_iff_block M).mp hM.1 i j) a) b)
    have hMA : M = D - A := block_ext fun i j => by
      rw [block_sub]; by_cases hij : i = j
      · subst hij; simp [D, show block A i i = 0 by ext a b; simp [A, block]]
      · rw [isBlockDiag_blockDiag _ i j hij, show block A i j = -block M i j by ext a b; simp [A, block, hij]]
        simp
    refine ⟨D, A, isBlockDiag_blockDiag _, hA_herm, hMA, fun i => ?_⟩
    have hsum : (∑ j : V, ‖block A i j‖) = ∑ j ∈ Finset.univ.erase i, ‖block M i j‖ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        show block A i i = 0 by ext a b; simp [A, block], norm_zero, zero_add]
      exact Finset.sum_congr rfl fun j hj => by
        rw [show block A i j = -block M i j by ext a b; simp [A, block, (Finset.mem_erase.mp hj).1.symm], norm_neg]
    rw [hsum]; simpa [D] using hM.2 i
  · rintro ⟨D, A, hD_diag, hA_herm, rfl, hdom⟩
    have hD_herm : D.IsHermitian := (isHermitian_iff_block D).mpr fun i j => by
      by_cases hij : i = j
      · subst hij
        have h1 : block D i i = (block D i i - (∑ k : V, ‖block A i k‖) • 1) +
            (∑ k : V, ‖block A i k‖) • (1 : Matrix (Fin r) (Fin r) ℂ) := (sub_add_cancel _ _).symm
        rw [h1]
        exact ((Matrix.le_iff.mp (hdom i)).1.add (isHermitian_real_smul_one _)).eq.symm
      · rw [hD_diag i j hij, hD_diag j i (Ne.symm hij), Matrix.conjTranspose_zero]
    refine ⟨hD_herm.sub hA_herm, fun i => ?_⟩
    have hsum_off : (∑ j ∈ Finset.univ.erase i, ‖block (D - A) i j‖) =
        ∑ j ∈ Finset.univ.erase i, ‖block A i j‖ := Finset.sum_congr rfl fun j hj => by
      rw [block_sub, hD_diag i j (Finset.mem_erase.mp hj).1.symm, zero_sub, norm_neg]
    rw [hsum_off, block_sub]
    have hD_dom := hdom i
    rw [← Finset.add_sum_erase Finset.univ (fun j => ‖block A i j‖) (Finset.mem_univ i), add_smul] at hD_dom
    rw [Matrix.le_iff] at hD_dom ⊢
    have hAii := Matrix.le_iff.mp (hermitian_le_norm_smul_one (isHermitian_block_diag hA_herm i))
    rw [show (block D i i - block A i i) -
        (∑ j ∈ Finset.univ.erase i, ‖block A i j‖) • (1 : Matrix (Fin r) (Fin r) ℂ) =
        (block D i i - (‖block A i i‖ • (1 : Matrix (Fin r) (Fin r) ℂ) +
          (∑ j ∈ Finset.univ.erase i, ‖block A i j‖) • 1)) +
        (‖block A i i‖ • (1 : Matrix (Fin r) (Fin r) ℂ) - block A i i) by abel]
    exact hD_dom.add hAii

/-- **Corollary B.2 (`KLPSS '16`):** Given a `bDD` matrix `M = D - A` where `D` is block-diagonal
and `A` has zero diagonal blocks, flipping the sign of off-diagonal blocks yields `D + A`, which
is also `bDD` and hence positive semidefinite. -/
theorem isBDD_sign_flip {M D A : Matrix (V × Fin r) (V × Fin r) ℂ}
    (hM : IsBDD M) (hD : IsBlockDiag D) (hA0 : ∀ i : V, block A i i = 0) (hMA : M = D - A) :
    IsBDD (D + A) ∧ (D + A).PosSemidef := by
  have hD_herm : D.IsHermitian := (isHermitian_iff_block D).mpr fun i j => by
    by_cases hij : i = j
    · subst hij
      rw [show block D i i = block M i i by rw [hMA, block_sub, hA0 i, sub_zero]]
      exact (isHermitian_block_diag hM.1 i).eq.symm
    · rw [hD i j hij, hD j i (Ne.symm hij), Matrix.conjTranspose_zero]
  have hflip : IsBDD (D + A) := by
    rw [show D + A = D - (-A) from (sub_neg_eq_add D A).symm]
    refine (isBDD_iff_diag_sub (D - (-A))).mpr ⟨D, -A, hD, (show A = D - M by rw [hMA]; abel) ▸
      (hD_herm.sub hM.1).neg, rfl, fun i => ?_⟩
    have hsum : (∑ j : V, ‖block (-A) i j‖) = ∑ j ∈ Finset.univ.erase i, ‖block M i j‖ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), block_neg, hA0 i, neg_zero, norm_zero, zero_add]
      exact Finset.sum_congr rfl fun j hj => by
        rw [block_neg, show block M i j = -block A i j by
          rw [hMA, block_sub, hD i j (Finset.mem_erase.mp hj).1.symm, zero_sub]]
    rw [hsum, show block D i i = block M i i by rw [hMA, block_sub, hA0 i, sub_zero]]; exact hM.2 i
  exact ⟨hflip, hflip.posSemidef⟩

end BDDDefinition

/-! ## Section 2: Connection Laplacians, Frustrated Cycles, `O(2)` Witness, & SVD (`Fact A.2`, `Lemma B.5`) -/

section ConnectionLaplacians

/-- A weighted unitary connection graph on vertex type `V` with fiber dimension `r`, carrying
symmetric nonnegative edge weights `w`, unitary parallel transport maps `U u v ∈ U(r)` with
`U u v = (U v u)ᴴ`, and positive semidefinite vertex potentials `P u`. -/
structure ConnectionGraph (V : Type*) (r : ℕ) where
  -- Symmetric edge weights.
  w : V → V → ℝ
  -- Edge weights are nonnegative.
  w_nonneg : ∀ u v : V, 0 ≤ w u v
  -- Edge weights are symmetric.
  w_symm : ∀ u v : V, w u v = w v u
  -- No self-loops in the edge weight function.
  w_diag : ∀ u : V, w u u = 0
  -- Edge parallel transport matrices in `Matrix.unitaryGroup (Fin r) ℂ`.
  U : V → V → Matrix (Fin r) (Fin r) ℂ
  -- Each transport matrix is unitary.
  U_unitary : ∀ u v : V, U u v ∈ Matrix.unitaryGroup (Fin r) ℂ
  -- Reversing an edge takes the conjugate transpose (inverse) transport.
  U_symm : ∀ u v : V, U u v = (U v u)ᴴ
  -- Identity transport on diagonal self-pairs.
  U_diag : ∀ u : V, U u u = 1
  -- Positive semidefinite local vertex potentials.
  P : V → Matrix (Fin r) (Fin r) ℂ
  -- Every vertex potential is PSD.
  P_posSemidef : ∀ u : V, (P u).PosSemidef

/-- The block connection Laplacian `L_G ∈ Matrix (V × Fin r) (V × Fin r) ℂ` of a unitary
connection graph `G` (`KLPSS '16`, Section 1.1). -/
def ConnectionGraph.laplacian {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    (G : ConnectionGraph V r) : Matrix (V × Fin r) (V × Fin r) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      G.P p.1 p.2 q.2 +
        ((∑ k : V, G.w p.1 k : ℝ) : ℂ) * ((1 : Matrix (Fin r) (Fin r) ℂ) p.2 q.2)
    else -(G.w p.1 q.1 : ℂ) * G.U p.1 q.1 p.2 q.2

/-- Block decomposition of `ConnectionGraph.laplacian`. -/
theorem ConnectionGraph.block_laplacian {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    (G : ConnectionGraph V r) (u v : V) :
    block G.laplacian u v =
      if u = v then G.P u + (∑ k : V, G.w u k) • (1 : Matrix (Fin r) (Fin r) ℂ)
      else -(G.w u v • G.U u v) := by
  ext a b
  by_cases huv : u = v
  · subst huv
    simp [block, ConnectionGraph.laplacian, Complex.real_smul]
  · simp [block, ConnectionGraph.laplacian, huv, Complex.real_smul]

/-- Unitary matrices preserve the Euclidean 2-norm of vectors. -/
theorem unitary_mulVec_norm {r : ℕ} {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) (y : Fin r → ℂ) :
    ‖toLp 2 (U *ᵥ y)‖ = ‖toLp 2 y‖ := by
  have hsq : ‖toLp 2 (U *ᵥ y)‖ ^ 2 = ‖toLp 2 y‖ ^ 2 := by
    rw [← re_dotProduct_self_eq_norm_sq, ← re_dotProduct_self_eq_norm_sq]
    have hmul : star (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = star y ⬝ᵥ y := by
      have hU1 : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
      calc star (U *ᵥ y) ⬝ᵥ (U *ᵥ y)
          = (star y ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ y) := by rw [Matrix.star_mulVec]
        _ = star y ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ y)) := (Matrix.dotProduct_mulVec (star y) Uᴴ (U *ᵥ y)).symm
        _ = star y ⬝ᵥ ((Uᴴ * U) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = star y ⬝ᵥ (1 *ᵥ y) := by rw [hU1]
        _ = star y ⬝ᵥ y := by rw [Matrix.one_mulVec]
    rw [hmul]
  nlinarith [norm_nonneg (toLp 2 (U *ᵥ y)), norm_nonneg (toLp 2 y)]

/-- Every unitary matrix has `L2Operator` norm at most `1`. -/
theorem unitary_l2_opNorm_le_one {r : ℕ} {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact (unitary_mulVec_norm hU (ofLp x)).le

/-- `G.laplacian` is Hermitian. -/
theorem ConnectionGraph.laplacian_isHermitian {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    (G : ConnectionGraph V r) : G.laplacian.IsHermitian := by
  rw [isHermitian_iff_block]
  intro u v
  rw [G.block_laplacian u v, G.block_laplacian v u]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Matrix.conjTranspose_add, (G.P_posSemidef u).1.eq,
      (isHermitian_real_smul_one (n := Fin r) _).eq]
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte, Matrix.conjTranspose_neg, neg_inj]
    ext a b
    have hU := congrFun (congrFun (G.U_symm u v) a) b
    simp only [Complex.real_smul, Matrix.conjTranspose_apply, Matrix.smul_apply, star_mul',
      RCLike.star_def, Complex.conj_ofReal, G.w_symm v u]
    have hUs : G.U u v a b = (starRingEnd ℂ) (G.U v u b a) := by
      simpa [Matrix.conjTranspose_apply] using hU
    rw [hUs]

/-- Every connection Laplacian `G.laplacian` is `bDD` (`KLPSS '16`, Definition 1.1). -/
theorem ConnectionGraph.laplacian_isBDD {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    (G : ConnectionGraph V r) : IsBDD G.laplacian := by
  refine ⟨G.laplacian_isHermitian, fun u => ?_⟩
  rw [G.block_laplacian u u]
  simp only [↓reduceIte]
  have hsum_le : (∑ v ∈ Finset.univ.erase u, ‖block G.laplacian u v‖) ≤ ∑ k : V, G.w u k := by
    calc (∑ v ∈ Finset.univ.erase u, ‖block G.laplacian u v‖)
        = ∑ v ∈ Finset.univ.erase u, G.w u v * ‖G.U u v‖ := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
            rw [G.block_laplacian u v]
            simp [huv, norm_neg, norm_smul, Real.norm_of_nonneg (G.w_nonneg u v)]
      _ ≤ ∑ v ∈ Finset.univ.erase u, G.w u v := by
            refine Finset.sum_le_sum fun v _ => ?_
            exact mul_le_of_le_one_right (G.w_nonneg u v)
              (unitary_l2_opNorm_le_one (G.U_unitary u v))
      _ = ∑ k : V, G.w u k := by
            rw [← Finset.add_sum_erase Finset.univ (G.w u) (Finset.mem_univ u), G.w_diag u,
              zero_add]
  have h1 : (∑ v ∈ Finset.univ.erase u, ‖block G.laplacian u v‖) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      (∑ k : V, G.w u k) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact posSemidef_real_smul_one (sub_nonneg.mpr hsum_le)
  have h2 : (∑ k : V, G.w u k) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      G.P u + (∑ k : V, G.w u k) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.le_iff, add_sub_cancel_right]
    exact G.P_posSemidef u
  exact h1.trans h2

/-- Every connection Laplacian `G.laplacian` is positive semidefinite. -/
theorem ConnectionGraph.laplacian_posSemidef {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    (G : ConnectionGraph V r) : G.laplacian.PosSemidef :=
  G.laplacian_isBDD.posSemidef

/-- Exact quadratic form of a connection Laplacian:
`Re(xᴴ L_G x) = ∑ u, Re(x_uᴴ P_u x_u) + (1/2) ∑ u v, w_{uv} ‖x_u - U_{uv} x_v‖₂²`. -/
theorem ConnectionGraph.laplacian_quadratic_form {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    (G : ConnectionGraph V r) (x : V × Fin r → ℂ) :
    RCLike.re (star x ⬝ᵥ (G.laplacian *ᵥ x)) =
      (∑ u : V, RCLike.re (star (blockVec x u) ⬝ᵥ (G.P u *ᵥ blockVec x u))) +
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        G.w u v * ‖toLp 2 (blockVec x u - G.U u v *ᵥ blockVec x v)‖ ^ 2 := by
  have hterm : ∀ u v : V,
      ‖toLp 2 (blockVec x u - G.U u v *ᵥ blockVec x v)‖ ^ 2 =
        ‖toLp 2 (blockVec x u)‖ ^ 2 + ‖toLp 2 (blockVec x v)‖ ^ 2 -
          RCLike.re (star (blockVec x u) ⬝ᵥ (G.U u v *ᵥ blockVec x v)) -
          RCLike.re (star (blockVec x v) ⬝ᵥ (G.U v u *ᵥ blockVec x u)) := fun u v => by
    rw [← re_dotProduct_self_eq_norm_sq]
    have hsub : star (blockVec x u - G.U u v *ᵥ blockVec x v) ⬝ᵥ
          (blockVec x u - G.U u v *ᵥ blockVec x v) =
        star (blockVec x u) ⬝ᵥ blockVec x u +
          star (G.U u v *ᵥ blockVec x v) ⬝ᵥ (G.U u v *ᵥ blockVec x v) -
          star (blockVec x u) ⬝ᵥ (G.U u v *ᵥ blockVec x v) -
          star (G.U u v *ᵥ blockVec x v) ⬝ᵥ blockVec x u := by
      simp [dotProduct_sub, sub_dotProduct]; ring
    have hunit : RCLike.re (star (G.U u v *ᵥ blockVec x v) ⬝ᵥ (G.U u v *ᵥ blockVec x v)) =
        ‖toLp 2 (blockVec x v)‖ ^ 2 := by
      rw [re_dotProduct_self_eq_norm_sq, unitary_mulVec_norm (G.U_unitary u v)]
    have hcross : star (G.U u v *ᵥ blockVec x v) ⬝ᵥ blockVec x u =
        star (blockVec x v) ⬝ᵥ (G.U v u *ᵥ blockVec x u) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← G.U_symm v u]
    rw [hsub, map_sub, map_sub, map_add, re_dotProduct_self_eq_norm_sq, hunit, hcross]
  have hsum_rhs :
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          G.w u v * ‖toLp 2 (blockVec x u - G.U u v *ᵥ blockVec x v)‖ ^ 2 =
        (∑ u : V, (∑ v : V, G.w u v) * ‖toLp 2 (blockVec x u)‖ ^ 2) -
          ∑ u : V, ∑ v : V, G.w u v *
            RCLike.re (star (blockVec x u) ⬝ᵥ (G.U u v *ᵥ blockVec x v)) := by
    simp_rw [hterm]
    have h1 : (∑ u : V, ∑ v : V, G.w u v * ‖toLp 2 (blockVec x u)‖ ^ 2) =
        ∑ u : V, (∑ v : V, G.w u v) * ‖toLp 2 (blockVec x u)‖ ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul]
    have h2 : (∑ u : V, ∑ v : V, G.w u v * ‖toLp 2 (blockVec x v)‖ ^ 2) =
        ∑ u : V, (∑ v : V, G.w u v) * ‖toLp 2 (blockVec x u)‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun u _ => G.w_symm u v
    have h3 : (∑ u : V, ∑ v : V,
          G.w u v * RCLike.re (star (blockVec x v) ⬝ᵥ (G.U v u *ᵥ blockVec x u))) =
        ∑ u : V, ∑ v : V,
          G.w u v * RCLike.re (star (blockVec x u) ⬝ᵥ (G.U u v *ᵥ blockVec x v)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun u _ => by rw [G.w_symm u v]
    have hexp : ∀ u v : V, G.w u v * (‖toLp 2 (blockVec x u)‖ ^ 2 + ‖toLp 2 (blockVec x v)‖ ^ 2 -
          RCLike.re (star (blockVec x u) ⬝ᵥ (G.U u v *ᵥ blockVec x v)) -
          RCLike.re (star (blockVec x v) ⬝ᵥ (G.U v u *ᵥ blockVec x u))) =
        (G.w u v * ‖toLp 2 (blockVec x u)‖ ^ 2 + G.w u v * ‖toLp 2 (blockVec x v)‖ ^ 2) -
          (G.w u v * RCLike.re (star (blockVec x u) ⬝ᵥ (G.U u v *ᵥ blockVec x v)) +
           G.w u v * RCLike.re (star (blockVec x v) ⬝ᵥ (G.U v u *ᵥ blockVec x u))) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]; ring
  rw [hsum_rhs, block_dotProduct_mulVec, map_sum RCLike.re]
  have hdiag_split : ∀ u : V,
      RCLike.re (∑ v : V, star (blockVec x u) ⬝ᵥ (block G.laplacian u v *ᵥ blockVec x v)) =
        RCLike.re (star (blockVec x u) ⬝ᵥ (G.P u *ᵥ blockVec x u)) +
        (∑ k : V, G.w u k) * ‖toLp 2 (blockVec x u)‖ ^ 2 -
        ∑ v : V, G.w u v * RCLike.re (star (blockVec x u) ⬝ᵥ (G.U u v *ᵥ blockVec x v)) := fun u => by
    rw [map_sum RCLike.re, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hdiag : RCLike.re (star (blockVec x u) ⬝ᵥ (block G.laplacian u u *ᵥ blockVec x u)) =
        RCLike.re (star (blockVec x u) ⬝ᵥ (G.P u *ᵥ blockVec x u)) +
        (∑ k : V, G.w u k) * ‖toLp 2 (blockVec x u)‖ ^ 2 := by
      rw [G.block_laplacian u u]
      simp only [↓reduceIte, Matrix.add_mulVec, dotProduct_add, map_add, re_dotProduct_real_smul_one]
    have hoff : (∑ v ∈ Finset.univ.erase u,
          RCLike.re (star (blockVec x u) ⬝ᵥ (block G.laplacian u v *ᵥ blockVec x v))) =
        -(∑ v : V, G.w u v * RCLike.re (star (blockVec x u) ⬝ᵥ (G.U u v *ᵥ blockVec x v))) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        show G.w u u * RCLike.re (star (blockVec x u) ⬝ᵥ (G.U u u *ᵥ blockVec x u)) = 0 by simp [G.w_diag u],
        zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [G.block_laplacian u v]
      simp only [(Finset.mem_erase.mp hv).1.symm, ↓reduceIte, Matrix.neg_mulVec, dotProduct_neg, map_neg,
        Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, RCLike.re_to_complex, Complex.re_ofReal_mul]
    rw [hdiag, hoff]; ring
  simp_rw [hdiag_split, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- Constructs the trivial (consensus) connection graph `U u v = 1`, `P u = 0` from symmetric
nonnegative edge weights `w`. -/
def trivialConnGraph {V : Type*} (r : ℕ) (w : V → V → ℝ)
    (hw_nn : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u) (hw_diag : ∀ u, w u u = 0) :
    ConnectionGraph V r where
  w := w
  w_nonneg := hw_nn
  w_symm := hw_symm
  w_diag := hw_diag
  U := fun _ _ => 1
  U_unitary := fun _ _ => Submonoid.one_mem _
  U_symm := fun _ _ => Matrix.conjTranspose_one.symm
  U_diag := fun _ => rfl
  P := fun _ => 0
  P_posSemidef := fun _ => Matrix.PosSemidef.zero

/-- Any constant section `x (u, a) = c a` lies in the kernel of a trivial connection Laplacian,
showing that trivial connection graphs with `Nonempty V` and `0 < r` are singular (never `PosDef`). -/
theorem trivialConnLaplacian_consensus_kernel {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u)
    (hw_diag : ∀ u, w u u = 0) (c : Fin r → ℂ) :
    let G := trivialConnGraph r w hw_nn hw_symm hw_diag
    let x : V × Fin r → ℂ := fun p => c p.2
    G.laplacian *ᵥ x = 0 ∧ RCLike.re (star x ⬝ᵥ (G.laplacian *ᵥ x)) = 0 := by
  intro G x
  have hmul : G.laplacian *ᵥ x = 0 := by
    ext ⟨u, a⟩
    have hvec := blockVec_mulVec G.laplacian x u
    have hblk : blockVec (G.laplacian *ᵥ x) u a = (G.laplacian *ᵥ x) (u, a) := rfl
    rw [← hblk, hvec]
    simp only [Finset.sum_apply]
    calc ∑ v : V, (block G.laplacian u v *ᵥ blockVec x v) a
        = (block G.laplacian u u *ᵥ c) a +
            ∑ v ∈ Finset.univ.erase u, (block G.laplacian u v *ᵥ c) a := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
          rfl
      _ = ((∑ k : V, w u k : ℝ) : ℂ) * c a +
            ∑ v ∈ Finset.univ.erase u, (-((w u v : ℝ) : ℂ) * c a) := by
          congr 1
          · rw [G.block_laplacian u u]
            simp [G, trivialConnGraph, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.real_smul]
          · refine Finset.sum_congr rfl fun v hv => ?_
            have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
            rw [G.block_laplacian u v]
            simp [huv, G, trivialConnGraph, Matrix.neg_mulVec, Matrix.smul_mulVec,
              Matrix.one_mulVec, Complex.real_smul]
      _ = ((∑ k : V, w u k : ℝ) : ℂ) * c a -
            (∑ v ∈ Finset.univ.erase u, ((w u v : ℝ) : ℂ) * c a) := by
          simp [Finset.sum_neg_distrib, sub_eq_add_neg]
      _ = 0 := by
          rw [← Finset.sum_mul, ← Finset.add_sum_erase Finset.univ (w u) (Finset.mem_univ u),
            hw_diag u, zero_add]
          push_cast
          rw [sub_self]
  exact ⟨hmul, by simp [hmul]⟩

/-- Parallel transport product along a vertex walk `v₀ :: ... :: vₖ`. -/
def walkTransport {V : Type*} {r : ℕ} (G : ConnectionGraph V r) :
    List V → Matrix (Fin r) (Fin r) ℂ
  | [] => 1
  | [_] => 1
  | u :: v :: rest => G.U u v * walkTransport G (v :: rest)

/-- Predicate asserting every consecutive step of a vertex walk has strictly positive edge weight. -/
def IsPosWeightWalk {V : Type*} {r : ℕ} (G : ConnectionGraph V r) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => 0 < G.w u v ∧ IsPosWeightWalk G (v :: rest)

/-- If `x` has zero energy under `G.laplacian`, then parallel transport along any positive-weight
walk `p` relates `blockVec x p.head` to `blockVec x (p.getLast _)`. -/
theorem walkTransport_eq_of_zero_energy {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    (G : ConnectionGraph V r) {x : V × Fin r → ℂ}
    (hx : RCLike.re (star x ⬝ᵥ (G.laplacian *ᵥ x)) = 0) :
    ∀ (p : List V) (hp : p ≠ []), IsPosWeightWalk G p →
      blockVec x (p.head hp) = walkTransport G p *ᵥ blockVec x (p.getLast hp)
  | [], hp, _ => absurd rfl hp
  | [u], _, _ => by simp [walkTransport, Matrix.one_mulVec]
  | u :: v :: rest, _, hwalk => by
    have hq := G.laplacian_quadratic_form x
    rw [hx] at hq
    have hP_nn : 0 ≤ ∑ y : V, RCLike.re (star (blockVec x y) ⬝ᵥ (G.P y *ᵥ blockVec x y)) :=
      Finset.sum_nonneg fun y _ => (G.P_posSemidef y).re_dotProduct_nonneg _
    have hW_nn : 0 ≤ (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
        G.w a b * ‖toLp 2 (blockVec x a - G.U a b *ᵥ blockVec x b)‖ ^ 2 := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => mul_nonneg (G.w_nonneg a b) (sq_nonneg _))
    have hW0 : ∑ a : V, ∑ b : V,
        G.w a b * ‖toLp 2 (blockVec x a - G.U a b *ᵥ blockVec x b)‖ ^ 2 = 0 := by linarith
    have huv0 : G.w u v * ‖toLp 2 (blockVec x u - G.U u v *ᵥ blockVec x v)‖ ^ 2 = 0 := by
      have hterm0 := Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (G.w_nonneg a b) (sq_nonneg _)) |>.mp hW0 u (Finset.mem_univ u)
      exact Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        mul_nonneg (G.w_nonneg u b) (sq_nonneg _)) |>.mp hterm0 v (Finset.mem_univ v)
    have hnorm0 : ‖toLp 2 (blockVec x u - G.U u v *ᵥ blockVec x v)‖ = 0 := by
      rcases mul_eq_zero.mp huv0 with h0 | hsq0
      · exact absurd h0 hwalk.1.ne'
      · exact sq_eq_zero_iff.mp hsq0
    have huv_eq : blockVec x u = G.U u v *ᵥ blockVec x v := by
      have hlp : toLp 2 (blockVec x u - G.U u v *ᵥ blockVec x v) = 0 := norm_eq_zero.mp hnorm0
      exact sub_eq_zero.mp (congrArg ofLp hlp)
    have ih := walkTransport_eq_of_zero_energy G hx (v :: rest) (List.cons_ne_nil v rest) hwalk.2
    simp only [List.head_cons] at ih ⊢
    rw [huv_eq, ih, walkTransport, Matrix.mulVec_mulVec]
    rfl

/-- **Frustrated-Cycle Positive Definiteness Criterion:**
If a connection graph `G` is connected to a base vertex `v₀` via positive-weight walks and admits a
closed positive-weight cycle at `v₀` whose holonomy matrix `H = walkTransport G cycle` satisfies
`IsUnit (1 - H)`, then `G.laplacian` is strictly positive definite (`PosDef`) and invertible. -/
theorem frustrated_cycle_connLaplacian_posDef {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    (G : ConnectionGraph V r) (v₀ : V) (cycle : List V) (hcy_ne : cycle ≠ [])
    (hcy_head : cycle.head hcy_ne = v₀) (hcy_last : cycle.getLast hcy_ne = v₀)
    (hcy_walk : IsPosWeightWalk G cycle)
    (hfrust : IsUnit (1 - walkTransport G cycle))
    (hconn : ∀ u : V, ∃ p : List V, ∃ hp : p ≠ [],
      p.head hp = u ∧ p.getLast hp = v₀ ∧ IsPosWeightWalk G p) :
    G.laplacian.PosDef ∧ IsUnit G.laplacian := by
  have hpd : G.laplacian.PosDef := by
    refine posDef_of_re_dotProduct_pos G.laplacian_isHermitian fun x hx => ?_
    have hnn := G.laplacian_posSemidef.re_dotProduct_nonneg x
    by_contra hle
    have hx0 : RCLike.re (star x ⬝ᵥ (G.laplacian *ᵥ x)) = 0 := le_antisymm (not_lt.mp hle) hnn
    have hhol := walkTransport_eq_of_zero_energy G hx0 cycle hcy_ne hcy_walk
    rw [hcy_head, hcy_last] at hhol
    have hsub0 : (1 - walkTransport G cycle) *ᵥ blockVec x v₀ = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hhol, sub_self]
    have hv0 : blockVec x v₀ = 0 := by
      have hinv := congrArg (fun z => (1 - walkTransport G cycle)⁻¹ *ᵥ z) hsub0
      rwa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hfrust),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    apply hx
    ext ⟨u, a⟩
    obtain ⟨p, hp, hhead, hlast, hp_walk⟩ := hconn u
    have hu := walkTransport_eq_of_zero_energy G hx0 p hp hp_walk
    rw [hhead, hlast, hv0, Matrix.mulVec_zero] at hu
    exact congrFun hu a
  exact ⟨hpd, hpd.isUnit⟩

/-- Concrete `2 × 2` real orthogonal rotation matrix embedded in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def o2RotationMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (-b : ℂ); (b : ℂ), (a : ℂ)]

/-- `o2RotationMatrix a b` is unitary whenever `a ^ 2 + b ^ 2 = 1`. -/
theorem o2RotationMatrix_mem_unitary {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    o2RotationMatrix a b ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [o2RotationMatrix, Matrix.mul_apply] <;>
    norm_cast <;> linarith

/-- Explicit 4-vertex `O(2)` (`r = 2`) frustrated 4-cycle connection graph with identity transport
along `0-1-2-3` and the `3/5, 4/5` Pythagorean rotation on `{0, 3}`. -/
noncomputable def cycle4FrustratedConnGraph : ConnectionGraph (Fin 4) 2 where
  w := fun u v =>
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
       (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
       (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
       (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then 1 else 0
  w_nonneg := fun u v => by split_ifs <;> norm_num
  w_symm := fun u v => by fin_cases u <;> fin_cases v <;> simp
  w_diag := fun u => by fin_cases u <;> simp
  U := fun u v =>
    if u = 0 ∧ v = 3 then o2RotationMatrix (3 / 5) (4 / 5)
    else if u = 3 ∧ v = 0 then (o2RotationMatrix (3 / 5) (4 / 5))ᴴ
    else 1
  U_unitary := fun u v => by
    have hpy : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
    have hrot := o2RotationMatrix_mem_unitary hpy
    split_ifs
    · exact hrot
    · exact Unitary.star_mem hrot
    · exact Submonoid.one_mem _
  U_symm := fun u v => by
    fin_cases u <;> fin_cases v <;> simp [o2RotationMatrix]
  U_diag := fun u => by fin_cases u <;> simp
  P := fun _ => 0
  P_posSemidef := fun _ => Matrix.PosSemidef.zero

/-- Explicit 4-vertex `r = 2` trivial-transport 4-cycle connection graph on the same underlying
weighted graph as `cycle4FrustratedConnGraph`. -/
noncomputable def cycle4TrivialConnGraph : ConnectionGraph (Fin 4) 2 :=
  trivialConnGraph 2 cycle4FrustratedConnGraph.w cycle4FrustratedConnGraph.w_nonneg
    cycle4FrustratedConnGraph.w_symm cycle4FrustratedConnGraph.w_diag

/-- **Concrete `O(2)` Frustrated-Cycle Witness:**
On the 4-cycle `C_4`, trivial transport yields a singular PSD Laplacian with a 2-dimensional
consensus kernel (`¬ PosDef`, `¬ IsUnit`), whereas rotating edge `{0, 3}` by the `(3/5, 4/5)`
Pythagorean `O(2)` matrix yields a strictly positive definite, invertible connection Laplacian. -/
theorem o2_frustrated_cycle4_posDef_vs_trivial_singular :
    cycle4TrivialConnGraph.laplacian.PosSemidef ∧
      ¬ cycle4TrivialConnGraph.laplacian.PosDef ∧
      ¬ IsUnit cycle4TrivialConnGraph.laplacian ∧
      cycle4FrustratedConnGraph.laplacian.PosDef ∧
      IsUnit cycle4FrustratedConnGraph.laplacian := by
  have hc_ne : (fun _ : Fin 4 × Fin 2 => (1 : ℂ)) ≠ 0 := fun h => by simpa using congrFun h (0, 0)
  have hmul0 : cycle4TrivialConnGraph.laplacian *ᵥ (fun _ => (1 : ℂ)) = 0 :=
    (trivialConnLaplacian_consensus_kernel cycle4FrustratedConnGraph.w cycle4FrustratedConnGraph.w_nonneg
      cycle4FrustratedConnGraph.w_symm cycle4FrustratedConnGraph.w_diag (fun _ : Fin 2 => (1 : ℂ))).1
  have htriv_npd : ¬ cycle4TrivialConnGraph.laplacian.PosDef := fun hpd =>
    lt_irrefl (0 : ℂ) (by simpa [hmul0] using hpd.dotProduct_mulVec_pos hc_ne)
  have htriv_nunit : ¬ IsUnit cycle4TrivialConnGraph.laplacian := fun hu => hc_ne (by
    have hinv := congrArg (cycle4TrivialConnGraph.laplacian⁻¹ *ᵥ ·) hmul0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv)
  have hdet_ne : (1 - walkTransport cycle4FrustratedConnGraph [0, 1, 2, 3, 0]).det ≠ 0 := by
    rw [show walkTransport cycle4FrustratedConnGraph [0, 1, 2, 3, 0] = (o2RotationMatrix (3 / 5) (4 / 5))ᴴ by
      simp [walkTransport, cycle4FrustratedConnGraph]]
    simp [o2RotationMatrix, Matrix.det_fin_two]; norm_num
  have hconn : ∀ u : Fin 4, ∃ p : List (Fin 4), ∃ hp : p ≠ [],
      p.head hp = u ∧ p.getLast hp = 0 ∧ IsPosWeightWalk cycle4FrustratedConnGraph p := fun u => by
    fin_cases u
    · exact ⟨[0], by simp, rfl, rfl, trivial⟩
    · exact ⟨[1, 0], by simp, rfl, rfl, by simp [IsPosWeightWalk, cycle4FrustratedConnGraph]⟩
    · exact ⟨[2, 1, 0], by simp, rfl, rfl, by simp [IsPosWeightWalk, cycle4FrustratedConnGraph]⟩
    · exact ⟨[3, 0], by simp, rfl, rfl, by simp [IsPosWeightWalk, cycle4FrustratedConnGraph]⟩
  have hfr := frustrated_cycle_connLaplacian_posDef cycle4FrustratedConnGraph 0 [0, 1, 2, 3, 0] (by simp) rfl rfl
    (by simp [IsPosWeightWalk, cycle4FrustratedConnGraph]) ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne))
    hconn
  exact ⟨cycle4TrivialConnGraph.laplacian_posSemidef, htriv_npd, htriv_nunit, hfr.1, hfr.2⟩

/-- **Finite-Dimensional Complex Singular Value Decomposition (SVD):**
Every matrix `A : Matrix (Fin r) (Fin r) ℂ` factors as `A = U * diagonal (↑ ∘ σ) * Vᴴ` with
`U, V ∈ Matrix.unitaryGroup (Fin r) ℂ` and singular values `0 ≤ σ i ≤ ‖A‖`. -/
theorem matrix_svd {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    ∃ U V : Matrix (Fin r) (Fin r) ℂ,
      U ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      V ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      ∃ σ : Fin r → ℝ,
        (∀ i : Fin r, 0 ≤ σ i ∧ σ i ≤ ‖A‖) ∧
        A = U * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ σ) * Vᴴ := by
  let H : Matrix (Fin r) (Fin r) ℂ := Aᴴ * A
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH := hH_psd.1
  let V : Matrix (Fin r) (Fin r) ℂ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  let σ : Fin r → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  let v : Fin r → Fin r → ℂ := fun i => ⇑(hH.eigenvectorBasis i)
  have hv_ortho : ∀ i j : Fin r, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := fun i j => by
    rw [← dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    by_cases hij : i = j
    · subst hij; simp [hH.eigenvectorBasis.orthonormal.1 i]
    · simp [hij, hH.eigenvectorBasis.orthonormal.2 hij]
  have hσ_nn : ∀ i : Fin r, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hσ_sq : ∀ i : Fin r, σ i ^ 2 = hH.eigenvalues i := fun i => Real.sq_sqrt (hH_psd.eigenvalues_nonneg i)
  have hAw_dot : ∀ i j : Fin r, star (A *ᵥ v i) ⬝ᵥ (A *ᵥ v j) =
      ((hH.eigenvalues j : ℝ) : ℂ) * (if i = j then 1 else 0) := fun i j => by
    calc star (A *ᵥ v i) ⬝ᵥ (A *ᵥ v j) = star (v i) ⬝ᵥ (H *ᵥ v j) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = ((hH.eigenvalues j : ℝ) : ℂ) * (if i = j then 1 else 0) := by
          have hHe : H *ᵥ v j = (hH.eigenvalues j : ℝ) • v j := hH.mulVec_eigenvectorBasis j
          rw [hHe, dotProduct_smul, Complex.real_smul, hv_ortho i j]
  have hσ_le : ∀ i : Fin r, σ i ≤ ‖A‖ := fun i => by
    have hnorm_sq : ‖toLp 2 (A *ᵥ v i)‖ ^ 2 = σ i ^ 2 := by
      rw [← re_dotProduct_self_eq_norm_sq, hAw_dot i i]; simp [hσ_sq i]
    have hnorm_le : ‖toLp 2 (A *ᵥ v i)‖ ≤ ‖A‖ :=
      (A.l2_opNorm_mulVec (toLp 2 (v i))).trans_eq (by rw [hH.eigenvectorBasis.orthonormal.1 i, mul_one])
    nlinarith [hσ_nn i, norm_nonneg A, show σ i ^ 2 ≤ ‖A‖ ^ 2 from hnorm_sq ▸
      sq_le_sq' (by linarith [norm_nonneg (toLp 2 (A *ᵥ v i)), norm_nonneg A]) hnorm_le]
  let s : Set (Fin r) := { i | 0 < σ i }
  let u₀ : Fin r → EuclideanSpace ℂ (Fin r) := fun i => ((σ i : ℂ)⁻¹) • toLp 2 (A *ᵥ v i)
  have hu₀_ortho : Orthonormal ℂ (s.domRestrict u₀) := by
    rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    have hi1 : ⟪u₀ i, u₀ j⟫_ℂ = ((σ i : ℂ)⁻¹) * ((σ j : ℂ)⁻¹) * (star (A *ᵥ v i) ⬝ᵥ (A *ᵥ v j)) := by
      simp only [u₀, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; ring
    rw [hi1, hAw_dot i j]; by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one, ← hσ_sq i]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (hi : 0 < σ i).ne']
    · simp [hij]
  obtain ⟨bU, hbU⟩ := hu₀_ortho.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace_fin.trans (Fintype.card_fin r).symm)
  let U : Matrix (Fin r) (Fin r) ℂ := (EuclideanSpace.basisFun (Fin r) ℂ).toBasis.toMatrix bU.toBasis
  have hcol : ∀ j : Fin r, (A * V) *ᵥ Pi.single j 1 =
      (U * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ σ)) *ᵥ Pi.single j 1 := fun j => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hH.eigenvectorUnitary_mulVec j,
      show Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ σ) *ᵥ Pi.single j 1 = (σ j : ℂ) • Pi.single j 1 by
        ext a; by_cases haj : a = j <;> simp [Matrix.diagonal, haj],
      Matrix.mulVec_smul, show U *ᵥ Pi.single j 1 = ⇑(bU j) by
        ext a; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl]
    by_cases hσj : 0 < σ j
    · rw [hbU j hσj]; ext a
      change (A *ᵥ v j) a = (σ j : ℂ) * ((σ j : ℂ)⁻¹ * (A *ᵥ v j) a)
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσj.ne'), one_mul]
    · have hσ0 := le_antisymm (not_lt.mp hσj) (hσ_nn j)
      have hnorm0 : ‖toLp 2 (A *ᵥ v j)‖ ^ 2 = 0 := by
        rw [← re_dotProduct_self_eq_norm_sq, hAw_dot j j, ← hσ_sq j, hσ0]; simp
      rw [show A *ᵥ v j = 0 from congrArg ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)), hσ0]; simp
  have hA_eq : A * V = U * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ σ) := by
    ext a j; simpa [Matrix.mulVec_single] using congrFun (hcol j) a
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin r) ℂ := hH.eigenvectorUnitary.2
  refine ⟨U, V, (EuclideanSpace.basisFun (Fin r) ℂ).toMatrix_orthonormalBasis_mem_unitary bU,
    hV_unit, σ, fun i => ⟨hσ_nn i, hσ_le i⟩, ?_⟩
  rw [← hA_eq, Matrix.mul_assoc, show V * Vᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hV_unit, Matrix.mul_one]

/-- **Fact A.2 (`KLPSS '16`):** Every matrix `d : Matrix (Fin r) (Fin r) ℂ` can be written as
`d = ((‖d‖ / 2 : ℝ) : ℂ) • (Q₁ + Q₂)` for two unitary matrices `Q₁, Q₂ ∈ Matrix.unitaryGroup (Fin r) ℂ`. -/
theorem singular_value_unitary_pair_decomp {r : ℕ} (d : Matrix (Fin r) (Fin r) ℂ) :
    ∃ Q₁ Q₂ : Matrix (Fin r) (Fin r) ℂ,
      Q₁ ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      Q₂ ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      d = ((‖d‖ / 2 : ℝ) : ℂ) • (Q₁ + Q₂) := by
  by_cases hd0 : ‖d‖ = 0
  · refine ⟨1, 1, Submonoid.one_mem _, Submonoid.one_mem _, ?_⟩; simp [norm_eq_zero.mp hd0]
  have hd_pos := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
  obtain ⟨U, V, hU, hV, σ, hσ_bnd, hsvd⟩ := matrix_svd d
  let θ : Fin r → ℝ := fun i => Real.arccos (σ i / ‖d‖)
  let D₁ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => Complex.exp (Complex.I * θ i)
  let D₂ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => Complex.exp (-(Complex.I * θ i))
  have hD_unit : ∀ (s : ℝ) (f : Fin r → ℝ),
      Matrix.diagonal (fun i => Complex.exp (s • (Complex.I * f i))) ∈ Matrix.unitaryGroup (Fin r) ℂ := fun s f => by
    rw [Matrix.mem_unitaryGroup_iff]; ext a b; by_cases hab : a = b
    · subst hab; simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single a _ (fun ha => absurd (Finset.mem_univ a) ha)]
      · simp only [Matrix.diagonal_apply_eq, RCLike.star_def]; rw [← Complex.exp_conj, ← Complex.exp_add]
        rw [show s • (Complex.I * (f a : ℂ)) + (starRingEnd ℂ) (s • (Complex.I * (f a : ℂ))) = 0 by
          simp [Complex.real_smul, Complex.conj_ofReal], Complex.exp_zero]
      · intro c _ hca; simp [hca.symm]
    · simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hac : a = c
      · subst hac; simp [Ne.symm hab]
      · simp [hac]
  refine ⟨U * D₁ * Vᴴ, U * D₂ * Vᴴ,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hU (by simpa [D₁] using hD_unit 1 θ)) (Unitary.star_mem hV),
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hU (by simpa [D₂] using hD_unit (-1) θ)) (Unitary.star_mem hV), ?_⟩
  have hD_sum : ((‖d‖ / 2 : ℝ) : ℂ) • (D₁ + D₂) = Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ σ) := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hcos := Real.cos_arccos (by linarith [div_nonneg (hσ_bnd i).1 hd_pos.le])
        ((div_le_one hd_pos).mpr (hσ_bnd i).2)
      simp only [Matrix.smul_apply, Matrix.add_apply, D₁, D₂, Matrix.diagonal_apply_eq, smul_eq_mul,
        Function.comp_apply]
      rw [show Complex.exp (Complex.I * θ i) + Complex.exp (-(Complex.I * θ i)) =
          (2 : ℂ) * ((σ i / ‖d‖ : ℝ) : ℂ) by
        calc Complex.exp (Complex.I * θ i) + Complex.exp (-(Complex.I * θ i))
            = Complex.exp ((θ i : ℂ) * Complex.I) + Complex.exp (-((θ i : ℂ) * Complex.I)) := by ring_nf
          _ = 2 * Complex.cos (θ i : ℂ) := by rw [Complex.cos]; simp [neg_mul]; ring
          _ = (2 : ℂ) * ((σ i / ‖d‖ : ℝ) : ℂ) := by rw [← Complex.ofReal_cos, hcos]]
      push_cast; field_simp [hd_pos.ne']; rfl
    · simp [D₁, D₂, hij]
  calc d = U * (((‖d‖ / 2 : ℝ) : ℂ) • (D₁ + D₂)) * Vᴴ := by rw [hD_sum]; exact hsvd
    _ = ((‖d‖ / 2 : ℝ) : ℂ) • (U * D₁ * Vᴴ + U * D₂ * Vᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_add, Matrix.add_mul]

/-- Number of nonzero `r × r` blocks in a block matrix `M : Matrix (V × Fin r) (V × Fin r) ℂ`. -/
noncomputable def nonzeroBlocks {V : Type*} [Fintype V] {r : ℕ}
    (M : Matrix (V × Fin r) (V × Fin r) ℂ) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun p => block M p.1 p.2 ≠ 0).card

/-- Number of nonzero off-diagonal `r × r` blocks in `M`. -/
noncomputable def offDiagNonzeroBlocks {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (M : Matrix (V × Fin r) (V × Fin r) ℂ) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2 ∧ block M p.1 p.2 ≠ 0).card

/-- `nonzeroBlocks M ≤ (Fintype.card V) ^ 2`. -/
theorem nonzeroBlocks_le_sq {V : Type*} [Fintype V] {r : ℕ}
    (M : Matrix (V × Fin r) (V × Fin r) ℂ) :
    nonzeroBlocks M ≤ Fintype.card V ^ 2 := by
  calc nonzeroBlocks M
      ≤ (Finset.univ : Finset (V × V)).card := Finset.card_filter_le _ _
    _ = Fintype.card V ^ 2 := by simp [sq]

/-- Single unitary edge-vertex transfer column matrix `B_col` with endpoints `(i, j)` (`i ≠ j`),
weight `w ≥ 0`, and unitary transfer `Q ∈ U(r)`:
`B_col[i] = √w • 1` and `B_col[j] = √w • Qᴴ`. -/
noncomputable def edgeTransferCol {V : Type*} [DecidableEq V] {r : ℕ}
    (i j : V) (w : ℝ) (Q : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (V × Fin r) (Fin r) ℂ :=
  fun p c =>
    if p.1 = i then ((Real.sqrt w : ℝ) : ℂ) * (1 : Matrix (Fin r) (Fin r) ℂ) p.2 c
    else if p.1 = j then ((Real.sqrt w : ℝ) : ℂ) * Qᴴ p.2 c
    else 0

/-- Outer product `(edgeTransferCol i j w Q) * (edgeTransferCol i j w Q)ᴴ` is PSD and `bDD`, and
equals `w • I` on `(i, i)` and `(j, j)`, `w • Q` on `(i, j)`, `w • Qᴴ` on `(j, i)`, and `0`
elsewhere. -/
theorem edgeTransferCol_mul_conjTranspose {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {i j : V} (hij : i ≠ j) {w : ℝ} (hw : 0 ≤ w) {Q : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    let B := edgeTransferCol i j w Q
    let A := B * Bᴴ
    A.PosSemidef ∧ IsBDD A ∧
      (∀ u v : V, block A u v =
        if u = i ∧ v = i then w • (1 : Matrix (Fin r) (Fin r) ℂ)
        else if u = j ∧ v = j then w • (1 : Matrix (Fin r) (Fin r) ℂ)
        else if u = i ∧ v = j then w • Q
        else if u = j ∧ v = i then w • Qᴴ
        else 0) := by
  intro B A
  have hBx_i : ∀ x : V, x = i →
      (Matrix.of fun a c => B (x, a) c) = ((Real.sqrt w : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    intro x hx; subst hx; ext a b; simp [B, edgeTransferCol]
  have hBx_j : ∀ x : V, x = j →
      (Matrix.of fun a c => B (x, a) c) = ((Real.sqrt w : ℝ) : ℂ) • Qᴴ := by
    intro x hx; subst hx; ext a b; simp [B, edgeTransferCol, hij.symm]
  have hBx_0 : ∀ x : V, x ≠ i → x ≠ j → (Matrix.of fun a c => B (x, a) c) = 0 := by
    intro x hni hnj; ext a b; simp [B, edgeTransferCol, hni, hnj]
  have hQ_unit : Q * Qᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hQ)
  have hQ_unit' : Qᴴ * Q = 1 := (Matrix.mem_unitaryGroup_iff'.mp hQ)
  have hblk_formula : ∀ u v : V, block A u v =
      if u = i ∧ v = i then w • (1 : Matrix (Fin r) (Fin r) ℂ)
      else if u = j ∧ v = j then w • (1 : Matrix (Fin r) (Fin r) ℂ)
      else if u = i ∧ v = j then w • Q
      else if u = j ∧ v = i then w • Qᴴ
      else 0 := fun u v => by
    have hmul : block A u v = (Matrix.of fun a c => B (u, a) c) * (Matrix.of fun a c => B (v, a) c)ᴴ := by
      ext a b; rfl
    have hsc : ∀ X Y : Matrix (Fin r) (Fin r) ℂ,
        (((Real.sqrt w : ℝ) : ℂ) • X) * ((((Real.sqrt w : ℝ) : ℂ) • Y)ᴴ) = w • (X * Yᴴ) := fun X Y => by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hw]
      ext a b; simp [Complex.real_smul]
    rw [hmul]
    by_cases hui : u = i
    · rw [hBx_i u hui]
      by_cases hvi : v = i
      · rw [hBx_i v hvi, hsc, Matrix.conjTranspose_one, Matrix.one_mul]; subst hui hvi; simp
      · by_cases hvj : v = j
        · rw [hBx_j v hvj, hsc, Matrix.conjTranspose_conjTranspose, Matrix.one_mul]
          subst hui hvj; simp [hij, hvi]
        · rw [hBx_0 v hvi hvj, Matrix.conjTranspose_zero, Matrix.mul_zero]; subst hui; simp [hvi, hvj]
    · by_cases huj : u = j
      · rw [hBx_j u huj]
        by_cases hvi : v = i
        · rw [hBx_i v hvi, hsc, Matrix.conjTranspose_one, Matrix.mul_one]
          subst huj hvi; simp [hij, hij.symm]
        · by_cases hvj : v = j
          · rw [hBx_j v hvj, hsc, Matrix.conjTranspose_conjTranspose, hQ_unit']
            subst huj hvj; simp [hij.symm]
          · rw [hBx_0 v hvi hvj, Matrix.conjTranspose_zero, Matrix.mul_zero]; subst huj; simp [hvi, hvj]
      · rw [hBx_0 u hui huj, Matrix.zero_mul]; simp [hui, huj]
  have hA_psd : A.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
  have hA_bdd : IsBDD A := ⟨hA_psd.1, fun u => by
    have hrow : ∀ v₀ : V, u ≠ v₀ → (∀ v : V, v ≠ u → v ≠ v₀ → block A u v = 0) →
        ‖block A u v₀‖ ≤ w → block A u u = w • 1 →
        (∑ v ∈ Finset.univ.erase u, ‖block A u v‖) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤ block A u u :=
      fun v₀ huv h0 hnv hdiag => by
        rw [hdiag, Matrix.le_iff, ← sub_smul]
        refine posSemidef_real_smul_one (sub_nonneg.mpr ?_)
        rw [Finset.sum_eq_single v₀]
        · exact hnv
        · intro v hv hvv; rw [h0 v (Finset.mem_erase.mp hv).1 hvv, norm_zero]
        · intro hv; exact absurd (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩) hv
    by_cases hui : u = i
    · subst hui
      refine hrow j hij (fun v hvu hvj => by rw [hblk_formula]; simp [hvu, hvj]) ?_
        (by rw [hblk_formula]; simp)
      rw [hblk_formula]; simp [hij, hij.symm, norm_smul, Real.norm_of_nonneg hw]
      exact mul_le_of_le_one_right hw (unitary_l2_opNorm_le_one hQ)
    · by_cases huj : u = j
      · subst huj
        refine hrow i hij.symm (fun v hvu hvi => by rw [hblk_formula]; simp [hvi, hvu]) ?_
          (by rw [hblk_formula]; simp [hij.symm])
        rw [hblk_formula]; simp [hij, hij.symm, norm_smul, Real.norm_of_nonneg hw]
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_of_le_one_right hw (unitary_l2_opNorm_le_one hQ)
      · have h0_row : ∀ v : V, block A u v = 0 := fun v => by rw [hblk_formula u v]; simp [hui, huj]
        simp [h0_row]⟩
  exact ⟨hA_psd, hA_bdd, hblk_formula⟩

/-- **Lemma B.5 (`KLPSS '16`, Unitary Edge-Vertex Transfer Decomposition):**
Every `bDD` matrix `M : Matrix (V × Fin r) (V × Fin r) ℂ` can be decomposed as
`M = X + ∑ e : E, A e` where:
- `X` is block-diagonal PSD (`IsBlockDiag X`, `X.PosSemidef`),
- `E` indexes at most `offDiagNonzeroBlocks M` unitary edge-vertex transfer gadgets
  `A e = B_e * B_eᴴ` (two per unordered nonzero off-diagonal block pair),
- each `A e` is PSD, `bDD`, and supported on a single pair `(i_e, j_e)` with `i_e ≠ j_e`,
- for every block-diagonal matrix `Y` such that `IsBDD (M - Y)`, we have `Y ≤ X`. -/
theorem isBDD_unitary_transfer_decomp {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E)
      (X : Matrix (V × Fin r) (V × Fin r) ℂ)
      (endpt : E → V × V)
      (A : E → Matrix (V × Fin r) (V × Fin r) ℂ),
      Fintype.card E ≤ offDiagNonzeroBlocks M ∧
      IsBlockDiag X ∧
      X.PosSemidef ∧
      (∀ e : E, (endpt e).1 ≠ (endpt e).2 ∧ (A e).PosSemidef ∧ IsBDD (A e) ∧
        (∀ u v : V, block (A e) u v ≠ 0 →
          (u = (endpt e).1 ∨ u = (endpt e).2) ∧ (v = (endpt e).1 ∨ v = (endpt e).2)) ∧
        (∀ u v : V, u ≠ v → block (A e) u v ≠ 0 →
          (u = (endpt e).1 ∧ v = (endpt e).2) ∨ (u = (endpt e).2 ∧ v = (endpt e).1))) ∧
      M = X + ∑ e : E, A e ∧
      (∀ Y : Matrix (V × Fin r) (V × Fin r) ℂ, IsBlockDiag Y → IsBDD (M - Y) → Y ≤ X) := by
  classical
  let eFin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Eupper : Finset (V × V) :=
    Finset.univ.filter fun p : V × V => eFin p.1 < eFin p.2 ∧ block M p.1 p.2 ≠ 0
  let Elower : Finset (V × V) :=
    Finset.univ.filter fun p : V × V => eFin p.2 < eFin p.1 ∧ block M p.1 p.2 ≠ 0
  let pEquiv : Fin Eupper.card ≃ ↥Eupper := Eupper.equivFin.symm
  let E : Type := Fin Eupper.card × Fin 2
  have hM_symm_ne : ∀ u v : V, block M u v ≠ 0 ↔ block M v u ≠ 0 := by
    intro u v
    have hblk := (isHermitian_iff_block M).mp hM.1 u v
    constructor
    · intro h heq
      apply h
      rw [hblk, heq, Matrix.conjTranspose_zero]
    · intro h heq
      apply h
      have hblk' := (isHermitian_iff_block M).mp hM.1 v u
      rw [hblk', heq, Matrix.conjTranspose_zero]
  have hcard_E : Fintype.card E ≤ offDiagNonzeroBlocks M := by
    have hlower_card : Elower.card = Eupper.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hne⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (hM_symm_ne p.1 p.2).mp hne⟩
      · intro p q _ _ heq
        ext <;> simp_all
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hne⟩
        exact ⟨(p.2, p.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (hM_symm_ne p.1 p.2).mp hne⟩, rfl⟩
    have hdisj : Disjoint Eupper Elower := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2.1
      have h2 := (Finset.mem_filter.mp hp2).2.1
      exact lt_asymm h1 h2
    have hsub : Eupper ∪ Elower ⊆
        (Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2 ∧ block M p.1 p.2 ≠ 0 := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rcases Finset.mem_filter.mp hp1 with ⟨_, hlt, hne⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq => by simp [hEq] at hlt, hne⟩
      · rcases Finset.mem_filter.mp hp2 with ⟨_, hlt, hne⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq => by simp [hEq] at hlt, hne⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hlower_card] at hle
    change Fintype.card (Fin Eupper.card × Fin 2) ≤ offDiagNonzeroBlocks M
    change Eupper.card + Eupper.card ≤ offDiagNonzeroBlocks M at hle
    simpa [Fintype.card_prod, Fintype.card_fin, two_mul, mul_two] using hle
  let qPair (idx : Fin Eupper.card) :=
    singular_value_unitary_pair_decomp (block M (pEquiv idx).1.1 (pEquiv idx).1.2)
  let Qof (idx : Fin Eupper.card) (k : Fin 2) : Matrix (Fin r) (Fin r) ℂ :=
    if k = 0 then Classical.choose (qPair idx)
    else Classical.choose (Classical.choose_spec (qPair idx))
  have hQ_unit : ∀ idx k, Qof idx k ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    intro idx k
    have hs := Classical.choose_spec (Classical.choose_spec (qPair idx))
    by_cases hk : k = 0
    · simpa [Qof, hk] using hs.1
    · simpa [Qof, hk] using hs.2.1
  have hQ_sum : ∀ idx,
      ((‖block M (pEquiv idx).1.1 (pEquiv idx).1.2‖ / 2 : ℝ) : ℂ) •
        (Qof idx 0 + Qof idx 1) = block M (pEquiv idx).1.1 (pEquiv idx).1.2 := by
    intro idx
    have hs := Classical.choose_spec (Classical.choose_spec (qPair idx))
    simpa [Qof] using hs.2.2.symm
  let endpt : E → V × V := fun e => (pEquiv e.1).1
  let Bcol : E → Matrix (V × Fin r) (Fin r) ℂ := fun e =>
    edgeTransferCol (endpt e).1 (endpt e).2
      (‖block M (endpt e).1 (endpt e).2‖ / 2) (Qof e.1 e.2)
  let A : E → Matrix (V × Fin r) (V × Fin r) ℂ := fun e => Bcol e * (Bcol e)ᴴ
  have hendpt_ne : ∀ e : E, (endpt e).1 ≠ (endpt e).2 := by
    intro e
    have hlt := (Finset.mem_filter.mp (pEquiv e.1).2).2.1
    intro hEq
    simp [endpt, hEq] at hlt
  have hA_prop : ∀ e : E, (A e).PosSemidef ∧ IsBDD (A e) ∧
      (∀ u v : V, block (A e) u v =
        let w := ‖block M (endpt e).1 (endpt e).2‖ / 2
        if u = (endpt e).1 ∧ v = (endpt e).1 then w • 1
        else if u = (endpt e).2 ∧ v = (endpt e).2 then w • 1
        else if u = (endpt e).1 ∧ v = (endpt e).2 then w • Qof e.1 e.2
        else if u = (endpt e).2 ∧ v = (endpt e).1 then w • (Qof e.1 e.2)ᴴ
        else 0) := fun e =>
    edgeTransferCol_mul_conjTranspose (hendpt_ne e) (by positivity) (hQ_unit e.1 e.2)
  let S : Matrix (V × Fin r) (V × Fin r) ℂ := ∑ e : E, A e
  let X : Matrix (V × Fin r) (V × Fin r) ℂ := M - S
  have hS_pair : ∀ idx : Fin Eupper.card, ∀ u v : V,
      let p := (pEquiv idx).1
      block (A (idx, 0) + A (idx, 1)) u v =
        if u = p.1 ∧ v = p.1 then ‖block M p.1 p.2‖ • (1 : Matrix (Fin r) (Fin r) ℂ)
        else if u = p.2 ∧ v = p.2 then ‖block M p.1 p.2‖ • (1 : Matrix (Fin r) (Fin r) ℂ)
        else if u = p.1 ∧ v = p.2 then block M p.1 p.2
        else if u = p.2 ∧ v = p.1 then block M p.2 p.1
        else 0 := by
    intro idx u v p
    have hMji : block M p.2 p.1 = (block M p.1 p.2)ᴴ := (isHermitian_iff_block M).mp hM.1 p.2 p.1
    have hpne : (pEquiv idx).1.1 ≠ (pEquiv idx).1.2 := hendpt_ne (idx, 0)
    have hcoe : ∀ (c : ℝ) (M' : Matrix (Fin r) (Fin r) ℂ), (c : ℂ) • M' = c • M' :=
      fun c M' => by ext a b; simp [Complex.real_smul]
    rw [block_add, (hA_prop (idx, 0)).2.2 u v, (hA_prop (idx, 1)).2.2 u v]
    dsimp only [endpt, p] at hMji ⊢
    by_cases c1 : u = (pEquiv idx).1.1 ∧ v = (pEquiv idx).1.1
    · rw [c1.1, c1.2]; simp [← add_smul]
    · by_cases c2 : u = (pEquiv idx).1.2 ∧ v = (pEquiv idx).1.2
      · rw [c2.1, c2.2]; simp [hpne.symm, ← add_smul]
      · by_cases c3 : u = (pEquiv idx).1.1 ∧ v = (pEquiv idx).1.2
        · rw [c3.1, c3.2]
          simp only [↓reduceIte, hpne, hpne.symm, and_self, and_false, false_and]
          rw [← hcoe, ← hcoe, ← smul_add]; exact hQ_sum idx
        · by_cases c4 : u = (pEquiv idx).1.2 ∧ v = (pEquiv idx).1.1
          · rw [c4.1, c4.2]
            simp only [↓reduceIte, hpne, hpne.symm, and_self, and_false, false_and]
            have hc := congrArg Matrix.conjTranspose (hQ_sum idx)
            rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              Matrix.conjTranspose_add, ← hMji] at hc
            rw [← hcoe, ← hcoe, ← smul_add]; exact hc
          · simp [c1, c2, c3, c4]
  have hS_sum : ∀ u v : V,
      block S u v = ∑ idx : Fin Eupper.card, block (A (idx, 0) + A (idx, 1)) u v := fun u v => by
    have hprod : ∑ e : Fin Eupper.card × Fin 2, A e =
        ∑ idx : Fin Eupper.card, (A (idx, 0) + A (idx, 1)) := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun idx _ => Fin.sum_univ_two _
    change block (∑ e : Fin Eupper.card × Fin 2, A e) u v = _
    rw [hprod]; ext a b; simp [block, Matrix.sum_apply]
  have hS_herm : S.IsHermitian := (Matrix.posSemidef_sum Finset.univ fun e _ => (hA_prop e).1).1
  have hS_off_lt : ∀ u v : V, eFin u < eFin v → block S u v = block M u v := fun u v hlt => by
    have huv : u ≠ v := fun h => by simp [h] at hlt
    rw [hS_sum u v]
    have h0_other : ∀ idx : Fin Eupper.card, (pEquiv idx).1 ≠ (u, v) →
        block (A (idx, 0) + A (idx, 1)) u v = 0 := fun idx hne_pair => by
      have h1 : ¬(u = (pEquiv idx).1.1 ∧ v = (pEquiv idx).1.2) :=
        fun h => hne_pair (Prod.ext h.1.symm h.2.symm)
      have h2 : ¬(u = (pEquiv idx).1.2 ∧ v = (pEquiv idx).1.1) := fun h => by
        have hlt2 := (Finset.mem_filter.mp (pEquiv idx).2).2.1
        rw [← h.1, ← h.2] at hlt2; exact lt_asymm hlt hlt2
      have h11 : ¬(u = (pEquiv idx).1.1 ∧ v = (pEquiv idx).1.1) := fun h => huv (h.1.trans h.2.symm)
      have h22 : ¬(u = (pEquiv idx).1.2 ∧ v = (pEquiv idx).1.2) := fun h => huv (h.1.trans h.2.symm)
      rw [hS_pair idx u v]; simp [h11, h22, h1, h2]
    by_cases hne0 : block M u v = 0
    · rw [hne0]
      refine Finset.sum_eq_zero fun idx _ => h0_other idx fun hEq => by
        have hp := (Finset.mem_filter.mp (pEquiv idx).2).2.2
        apply hp; rw [hEq]; exact hne0
    · have hmem : (u, v) ∈ Eupper := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne0⟩
      let idx₀ := pEquiv.symm ⟨(u, v), hmem⟩
      rw [Finset.sum_eq_single idx₀]
      · have hpu : (pEquiv idx₀).1 = (u, v) := congrArg Subtype.val (pEquiv.apply_symm_apply ⟨(u, v), hmem⟩)
        rw [hS_pair idx₀ u v]; simp [huv, huv.symm, hpu]
      · intro idx _ hidx
        exact h0_other idx fun hEq => hidx (pEquiv.injective (Subtype.ext (by
          calc (pEquiv idx).1 = (u, v) := hEq
            _ = (pEquiv idx₀).1 := (congrArg Subtype.val (pEquiv.apply_symm_apply ⟨(u, v), hmem⟩)).symm)))
      · intro h; exact absurd (Finset.mem_univ idx₀) h
  have hS_off : ∀ u v : V, u ≠ v → block S u v = block M u v := fun u v huv => by
    rcases lt_trichotomy (eFin u) (eFin v) with hlt | heq | hgt
    · exact hS_off_lt u v hlt
    · exact absurd (eFin.injective heq) huv
    · rw [(isHermitian_iff_block S).mp hS_herm u v, hS_off_lt v u hgt,
        ← (isHermitian_iff_block M).mp hM.1 u v]
  have hS_diag : ∀ u : V,
      block S u u = (∑ v ∈ Finset.univ.erase u, ‖block M u v‖) • (1 : Matrix (Fin r) (Fin r) ℂ) := fun u => by
    rw [hS_sum u u]
    have hnorm_symm : ∀ a b : V, ‖block M b a‖ = ‖block M a b‖ := fun a b => by
      rw [← Matrix.l2_opNorm_conjTranspose, ← (isHermitian_iff_block M).mp hM.1 a b]
    let g_p : V × V → ℝ := fun p =>
      if u = p.1 then ‖block M u p.2‖ else if u = p.2 then ‖block M u p.1‖ else 0
    have hterm : ∀ idx : Fin Eupper.card,
        block (A (idx, 0) + A (idx, 1)) u u = g_p (pEquiv idx).1 • (1 : Matrix (Fin r) (Fin r) ℂ) := fun idx => by
      rw [hS_pair idx u u]
      have hpne : (pEquiv idx).1.1 ≠ (pEquiv idx).1.2 := hendpt_ne (idx, 0)
      by_cases h1 : u = (pEquiv idx).1.1
      · subst h1; simp [g_p]
      · by_cases h2 : u = (pEquiv idx).1.2
        · subst h2; simp [g_p, h1, hnorm_symm]
        · simp [g_p, h1, h2]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    have hbij_idx : (∑ idx : Fin Eupper.card, g_p (pEquiv idx).1) = ∑ p ∈ Eupper, g_p p := by
      rw [Fintype.sum_equiv pEquiv _ (fun p : ↥Eupper => g_p p.1) (fun _ => rfl)]
      exact Finset.sum_coe_sort Eupper g_p
    have hsplit_E : ∑ p ∈ Eupper, g_p p = ∑ p ∈ Eupper.filter (fun p => u = p.1 ∨ u = p.2), g_p p := by
      have hz : ∑ p ∈ Eupper.filter (fun p => ¬(u = p.1 ∨ u = p.2)), g_p p = 0 := Finset.sum_eq_zero fun p hp => by
        have hn := not_or.mp (Finset.mem_filter.mp hp).2; simp [g_p, hn.1, hn.2]
      rw [← Finset.sum_filter_add_sum_filter_not Eupper (fun p => u = p.1 ∨ u = p.2) g_p, hz, add_zero]
    have hsum_Vnz : ∑ v ∈ Finset.univ.erase u, ‖block M u v‖ =
        ∑ v ∈ (Finset.univ.erase u).filter (fun v => block M u v ≠ 0), ‖block M u v‖ := by
      have hz : ∑ v ∈ (Finset.univ.erase u).filter (fun v => ¬(block M u v ≠ 0)), ‖block M u v‖ = 0 :=
        Finset.sum_eq_zero fun v hv => by simp [not_not.mp (Finset.mem_filter.mp hv).2]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase u) (fun v => block M u v ≠ 0)
          (fun v => ‖block M u v‖), hz, add_zero]
    rw [hbij_idx, hsplit_E, hsum_Vnz]
    refine Finset.sum_bij (fun p _ => if u = p.1 then p.2 else p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hu⟩
      rcases Finset.mem_filter.mp hpE with ⟨_, hlt, hne⟩
      have hpne : p.1 ≠ p.2 := fun hEq => by simp [hEq] at hlt
      by_cases h1 : u = p.1
      · simp only [h1, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hpne h.symm, Finset.mem_univ _⟩,
          by simpa [h1] using hne⟩
      · have h2 : u = p.2 := hu.resolve_left h1
        simp only [h1, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hpne (h.trans h2), Finset.mem_univ _⟩,
          by simpa [h2] using (hM_symm_ne p.1 p.2).mp hne⟩
    · intro p hp q hq heq
      rcases Finset.mem_filter.mp hp with ⟨hpE, hpu⟩; rcases Finset.mem_filter.mp hq with ⟨hqE, hqu⟩
      have hplt := (Finset.mem_filter.mp hpE).2.1; have hqlt := (Finset.mem_filter.mp hqE).2.1
      by_cases hp1 : u = p.1 <;> by_cases hq1 : u = q.1
      · simp only [← hp1, ← hq1, ↓reduceIte] at heq; exact Prod.ext (hp1.symm.trans hq1) heq
      · have hq2 := hqu.resolve_left hq1; rw [← hp1] at heq; simp only [hq1, ↓reduceIte] at heq
        rw [← hp1, heq] at hplt; rw [← hq2] at hqlt; exact absurd (lt_trans hplt hqlt) (lt_irrefl _)
      · have hp2 := hpu.resolve_left hp1; rw [← hq1] at heq; simp only [hp1, ↓reduceIte] at heq
        rw [← hq1, ← heq] at hqlt; rw [← hp2] at hplt; exact absurd (lt_trans hqlt hplt) (lt_irrefl _)
      · have hp2 := hpu.resolve_left hp1; have hq2 := hqu.resolve_left hq1
        simp only [hp1, hq1, ↓reduceIte] at heq; exact Prod.ext heq (hp2.symm.trans hq2)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hv_erase, hne0⟩
      have huv : u ≠ v := (Finset.mem_erase.mp hv_erase).1.symm
      rcases lt_trichotomy (eFin u) (eFin v) with hlt | heq | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne0⟩, Or.inl rfl⟩, by simp⟩
      · exact absurd (eFin.injective heq) huv
      · exact ⟨(v, u), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, (hM_symm_ne u v).mp hne0⟩, Or.inr rfl⟩, by simp⟩
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hu⟩
      have hpne : p.1 ≠ p.2 := fun hEq => by have hlt := (Finset.mem_filter.mp hpE).2.1; simp [hEq] at hlt
      by_cases h1 : u = p.1
      · simp [g_p, h1]
      · have h2 := hu.resolve_left h1; subst h2; simp [g_p, hpne.symm]
  have hX_diag : IsBlockDiag X := fun u v huv => by rw [block_sub, hS_off u v huv, sub_self]
  have hX_eq_diag : X = blockDiag (fun u => block X u u) := block_ext fun u v => by
    by_cases huv : u = v
    · subst huv; simp
    · simp [hX_diag u v huv, huv]
  have hX_psd : X.PosSemidef := by
    rw [hX_eq_diag, posSemidef_blockDiag_iff]
    intro u; rw [block_sub, hS_diag u]; exact Matrix.le_iff.mp (hM.2 u)
  have hX_max : ∀ Y : Matrix (V × Fin r) (V × Fin r) ℂ, IsBlockDiag Y → IsBDD (M - Y) → Y ≤ X := fun Y hY_diag hMY => by
    have hdiff_eq : X - Y = blockDiag (fun u => block X u u - block Y u u) := block_ext fun u v => by
      by_cases huv : u = v
      · subst huv; simp
      · simp [hX_diag u v huv, hY_diag u v huv, huv]
    rw [Matrix.le_iff, hdiff_eq, posSemidef_blockDiag_iff]
    intro u
    have hMY_u := hMY.2 u
    have hsum_MY : (∑ v ∈ Finset.univ.erase u, ‖block (M - Y) u v‖) =
        ∑ v ∈ Finset.univ.erase u, ‖block M u v‖ :=
      Finset.sum_congr rfl fun v hv => by
        rw [block_sub, hY_diag u v (Finset.mem_erase.mp hv).1.symm, sub_zero]
    rw [hsum_MY, block_sub, Matrix.le_iff] at hMY_u
    rw [block_sub, hS_diag u]
    rwa [show (block M u u - (∑ v ∈ Finset.univ.erase u, ‖block M u v‖) • 1) - block Y u u =
        (block M u u - block Y u u) - (∑ v ∈ Finset.univ.erase u, ‖block M u v‖) • 1 by abel]
  have hE_supp : ∀ e : E, (endpt e).1 ≠ (endpt e).2 ∧ (A e).PosSemidef ∧ IsBDD (A e) ∧
      (∀ u v : V, block (A e) u v ≠ 0 →
        (u = (endpt e).1 ∨ u = (endpt e).2) ∧ (v = (endpt e).1 ∨ v = (endpt e).2)) ∧
      (∀ u v : V, u ≠ v → block (A e) u v ≠ 0 →
        (u = (endpt e).1 ∧ v = (endpt e).2) ∨ (u = (endpt e).2 ∧ v = (endpt e).1)) := fun e => by
    refine ⟨hendpt_ne e, (hA_prop e).1, (hA_prop e).2.1, ?_, ?_⟩
    · intro u v hne; rw [(hA_prop e).2.2 u v] at hne
      split_ifs at hne with h1 h2 h3 h4 <;>
        [exact ⟨Or.inl h1.1, Or.inl h1.2⟩; exact ⟨Or.inr h2.1, Or.inr h2.2⟩;
         exact ⟨Or.inl h3.1, Or.inr h3.2⟩; exact ⟨Or.inr h4.1, Or.inl h4.2⟩; exact absurd rfl hne]
    · intro u v huv hne; rw [(hA_prop e).2.2 u v] at hne
      split_ifs at hne with h1 h2 h3 h4 <;>
        [exact absurd (h1.1.trans h1.2.symm) huv; exact absurd (h2.1.trans h2.2.symm) huv;
         exact Or.inl h3; exact Or.inr h4; exact absurd rfl hne]
  exact ⟨E, inferInstance, inferInstance, X, endpt, A, hcard_E, hX_diag, hX_psd,
    hE_supp, by simp [X, S], hX_max⟩

end ConnectionLaplacians

/-! ## Section 3: Block Schur Complements, Quotient Identity, `Fact A.3`, and `Lemma B.3` -/

section BlockSchurComplement

/-- Equivalence between partitioned product coordinates `(F × Fin r) ⊕ (C × Fin r)` and
`((F ⊕ C) × Fin r)`. -/
def blockSumEquiv (F C : Type*) (r : ℕ) : (F × Fin r) ⊕ (C × Fin r) ≃ (F ⊕ C) × Fin r :=
  (Equiv.sumProdDistrib F C (Fin r)).symm

/-- Top-left `F × F` block-submatrix of `M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ`. -/
def block₁₁ {F C : Type*} {r : ℕ} (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ) :
    Matrix (F × Fin r) (F × Fin r) ℂ :=
  M.submatrix (Prod.map Sum.inl id) (Prod.map Sum.inl id)

/-- Top-right `F × C` block-submatrix of `M`. -/
def block₁₂ {F C : Type*} {r : ℕ} (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ) :
    Matrix (F × Fin r) (C × Fin r) ℂ :=
  M.submatrix (Prod.map Sum.inl id) (Prod.map Sum.inr id)

/-- Bottom-left `C × F` block-submatrix of `M`. -/
def block₂₁ {F C : Type*} {r : ℕ} (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ) :
    Matrix (C × Fin r) (F × Fin r) ℂ :=
  M.submatrix (Prod.map Sum.inr id) (Prod.map Sum.inl id)

/-- Bottom-right `C × C` block-submatrix of `M`. -/
def block₂₂ {F C : Type*} {r : ℕ} (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ) :
    Matrix (C × Fin r) (C × Fin r) ℂ :=
  M.submatrix (Prod.map Sum.inr id) (Prod.map Sum.inr id)

/-- Reindexing `M` by `blockSumEquiv` turns it into `Matrix.fromBlocks`. -/
theorem submatrix_blockSumEquiv {F C : Type*} {r : ℕ}
    (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ) :
    M.submatrix (blockSumEquiv F C r) (blockSumEquiv F C r) =
      Matrix.fromBlocks (block₁₁ M) (block₁₂ M) (block₂₁ M) (block₂₂ M) := by
  ext (p | p) (q | q) <;> rfl

/-- The **block Schur complement** `Sc(M, C) = M[C, C] - M[C, F] M[F, F]⁻¹ M[F, C]` (`KLPSS '16`,
Eq. (1)). -/
noncomputable def schurComp {F C : Type*} [Fintype F] [DecidableEq F] {r : ℕ}
    (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ) :
    Matrix (C × Fin r) (C × Fin r) ℂ :=
  block₂₂ M - block₂₁ M * (block₁₁ M)⁻¹ * block₁₂ M

/-- Hermiticity of the four sub-blocks and `schurComp`. -/
theorem block₁₁_isHermitian {F C : Type*} {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (hM : M.IsHermitian) :
    (block₁₁ M).IsHermitian :=
  hM.submatrix _

/-- Bottom-right block `block₂₂ M` of a Hermitian matrix is Hermitian. -/
theorem block₂₂_isHermitian {F C : Type*} {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (hM : M.IsHermitian) :
    (block₂₂ M).IsHermitian :=
  hM.submatrix _

/-- `(block₂₁ M)ᴴ = block₁₂ M` when `M.IsHermitian`. -/
theorem block₂₁_conjTranspose {F C : Type*} {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (hM : M.IsHermitian) :
    (block₂₁ M)ᴴ = block₁₂ M := by
  ext p q
  exact congrFun (congrFun hM.eq (Sum.inl p.1, p.2)) (Sum.inr q.1, q.2)

/-- `(block₁₂ M)ᴴ = block₂₁ M` when `M.IsHermitian`. -/
theorem block₁₂_conjTranspose {F C : Type*} {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (hM : M.IsHermitian) :
    (block₁₂ M)ᴴ = block₂₁ M := by
  rw [← block₂₁_conjTranspose hM, Matrix.conjTranspose_conjTranspose]

/-- Schur complement of a Hermitian matrix is Hermitian. -/
theorem schurComp_isHermitian {F C : Type*} [Fintype F] [DecidableEq F] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (hM : M.IsHermitian) :
    (schurComp M).IsHermitian := by
  have h11 := block₁₁_isHermitian hM
  have hinv : (block₁₁ M)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, h11.eq]
  have hterm : (block₂₁ M * (block₁₁ M)⁻¹ * block₁₂ M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      block₁₂_conjTranspose hM, block₂₁_conjTranspose hM, hinv.eq, Matrix.mul_assoc]
  exact (block₂₂_isHermitian hM).sub hterm

/-- Quadratic form invariance under `Equiv` reindexing. -/
theorem star_dotProduct_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (e : n ≃ m) (y : n → ℂ) :
    star y ⬝ᵥ (A.submatrix e e *ᵥ y) = star (y ∘ e.symm) ⬝ᵥ (A *ᵥ (y ∘ e.symm)) := by
  have hmul : ∀ i : n, (A.submatrix e e *ᵥ y) i = (A *ᵥ (y ∘ e.symm)) (e i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv e (fun i_1 => A (e i) (e i_1) * y i_1)
      (fun b => A (e i) b * y (e.symm b)) fun j => by simp
  simp only [dotProduct, hmul]
  exact Fintype.sum_equiv e _ (fun a => star (y (e.symm a)) * (A *ᵥ (y ∘ e.symm)) a)
    fun i => by simp

/-- `PosSemidef` equivalence under `Equiv` reindexing. -/
theorem posSemidef_submatrix_equiv_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} (e : n ≃ m) :
    (A.submatrix e e).PosSemidef ↔ A.PosSemidef := by
  constructor
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext a b
      simpa using congrFun (congrFun h.1.eq (e.symm a)) (e.symm b)
    · have hq := h.dotProduct_mulVec_nonneg (x ∘ e)
      have heq := star_dotProduct_submatrix_equiv A e (x ∘ e)
      have hcomp : (x ∘ e) ∘ e.symm = x := by ext a; simp
      rw [hcomp] at heq
      rwa [heq] at hq
  · intro h
    exact h.submatrix e

/-- `PosDef` equivalence under `Equiv` reindexing. -/
theorem posDef_submatrix_equiv_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} (e : n ≃ m) :
    (A.submatrix e e).PosDef ↔ A.PosDef :=
  ⟨fun h => by simpa [Matrix.submatrix_submatrix] using h.submatrix e.symm.injective,
    fun h => h.submatrix e.injective⟩

/-- Completing-the-square congruence identity for a partitioned Hermitian matrix with invertible
`block₁₁ M`. -/
theorem schurComp_quadratic_form {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ}
    (hM : M.IsHermitian) (hu : IsUnit (block₁₁ M))
    (x : F × Fin r → ℂ) (y : C × Fin r → ℂ) :
    star (Sum.elim x y) ⬝ᵥ (M.submatrix (blockSumEquiv F C r) (blockSumEquiv F C r) *ᵥ
        Sum.elim x y) =
      star (x + ((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y) ⬝ᵥ
        (block₁₁ M *ᵥ (x + ((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y)) +
      star y ⬝ᵥ (schurComp M *ᵥ y) := by
  have := hu.invertible
  let L : Matrix ((F × Fin r) ⊕ (C × Fin r)) ((F × Fin r) ⊕ (C × Fin r)) ℂ :=
    Matrix.fromBlocks 1 0 (block₂₁ M * (block₁₁ M)⁻¹) 1
  have h11 : (block₁₁ M)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, (block₁₁_isHermitian hM).eq]
  have hLH : Lᴴ = Matrix.fromBlocks 1 ((block₁₁ M)⁻¹ * block₁₂ M) 0 1 := by
    dsimp only [L]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_mul, h11.eq, block₂₁_conjTranspose hM]
  have hLDU : M.submatrix (blockSumEquiv F C r) (blockSumEquiv F C r) =
      L * Matrix.fromBlocks (block₁₁ M) 0 0 (schurComp M) * Lᴴ := by
    rw [submatrix_blockSumEquiv, hLH, Matrix.fromBlocks_eq_of_invertible₁₁ (block₁₁ M)
      (block₁₂ M) (block₂₁ M) (block₂₂ M), Matrix.invOf_eq_nonsing_inv]; rfl
  let w : (F × Fin r) ⊕ (C × Fin r) → ℂ := Lᴴ *ᵥ Sum.elim x y
  have hw : w = Sum.elim (x + ((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y) y := by
    rw [show w = Lᴴ *ᵥ Sum.elim x y from rfl, hLH]
    ext (a | b) <;> simp [Matrix.fromBlocks_mulVec, Matrix.one_mulVec]
  calc star (Sum.elim x y) ⬝ᵥ
          (M.submatrix (blockSumEquiv F C r) (blockSumEquiv F C r) *ᵥ Sum.elim x y)
      = star (Sum.elim x y) ⬝ᵥ ((L * Matrix.fromBlocks (block₁₁ M) 0 0 (schurComp M) * Lᴴ) *ᵥ
          Sum.elim x y) := by rw [hLDU]
    _ = (star (Sum.elim x y) ᵥ* L) ⬝ᵥ ((Matrix.fromBlocks (block₁₁ M) 0 0 (schurComp M)) *ᵥ w) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    _ = star w ⬝ᵥ (Matrix.fromBlocks (block₁₁ M) 0 0 (schurComp M) *ᵥ w) := by
          rw [show star w = star (Sum.elim x y) ᵥ* L by
            dsimp [w]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
    _ = star (x + ((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y) ⬝ᵥ
          (block₁₁ M *ᵥ (x + ((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y)) +
        star y ⬝ᵥ (schurComp M *ᵥ y) := by
          rw [hw]; simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

/-- Any principal submatrix along an injection `e : W → V` of a `PosDef` matrix is `PosDef`. -/
theorem posDef_principalSubmatrix {V W : Type*} [Fintype V] [Fintype W] {r : ℕ}
    {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : M.PosDef) {e : W → V} (he : Function.Injective e) :
    (M.submatrix (Prod.map e id) (Prod.map e id)).PosDef :=
  hM.submatrix (he.prodMap Function.injective_id)

/-- Schur complement of a PSD matrix with `PosDef` top-left block is PSD. -/
theorem schurComp_posSemidef_of_posDef {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ}
    (hM : M.PosSemidef) (hF : (block₁₁ M).PosDef) : (schurComp M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (schurComp_isHermitian hM.1) fun y => ?_
  let x := -(((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y)
  have hqf := schurComp_quadratic_form hM.1 hF.isUnit x y
  have hzero : x + ((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y = 0 := neg_add_cancel _
  rw [hzero, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hqf
  rw [← hqf]
  exact ((posSemidef_submatrix_equiv_iff (blockSumEquiv F C r)).mpr hM).dotProduct_mulVec_nonneg _

/-- If `M.PosDef`, then `block₁₁ M`, `block₂₂ M`, and `schurComp M` are all `PosDef`. -/
theorem schurComp_posDef_of_posDef {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (hM : M.PosDef) :
    (block₁₁ M).PosDef ∧ (block₂₂ M).PosDef ∧ (schurComp M).PosDef := by
  have h11 : (block₁₁ M).PosDef := posDef_principalSubmatrix hM Sum.inl_injective
  have h22 : (block₂₂ M).PosDef := posDef_principalSubmatrix hM Sum.inr_injective
  refine ⟨h11, h22, Matrix.PosDef.of_dotProduct_mulVec_pos (schurComp_isHermitian hM.1) ?_⟩
  intro y hy
  let x := -(((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y)
  have hqf := schurComp_quadratic_form hM.1 h11.isUnit x y
  have hzero : x + ((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y = 0 := neg_add_cancel _
  rw [hzero, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hqf
  have hne : Sum.elim x y ≠ 0 := fun h0 => hy (by
    ext b
    exact congrFun h0 (Sum.inr b))
  rw [← hqf]
  exact ((posDef_submatrix_equiv_iff (blockSumEquiv F C r)).mpr hM).dotProduct_mulVec_pos hne

/-- **Variational Characterization of Schur Complement:** for `M.PosSemidef` with `(block₁₁ M).PosDef`,
every extension `Sum.elim x y` satisfies `Re(yᴴ Sc(M) y) ≤ Re((x, y)ᴴ M (x, y))`. -/
theorem schurComp_variational_le {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ}
    (hM : M.PosSemidef) (hF : (block₁₁ M).PosDef)
    (x : F × Fin r → ℂ) (y : C × Fin r → ℂ) :
    RCLike.re (star y ⬝ᵥ (schurComp M *ᵥ y)) ≤
      RCLike.re (star (Sum.elim x y) ⬝ᵥ
        (M.submatrix (blockSumEquiv F C r) (blockSumEquiv F C r) *ᵥ Sum.elim x y)) := by
  have hqf := schurComp_quadratic_form hM.1 hF.isUnit x y
  rw [hqf, map_add]
  linarith [hF.posSemidef.re_dotProduct_nonneg (x + ((block₁₁ M)⁻¹ * block₁₂ M) *ᵥ y)]

/-- **Fact A.3 (`KLPSS '16` / `[MP13]`, Schur Complement Monotonicity):**
If `M₁.PosSemidef`, `M₁ ≤ M₂`, and `(block₁₁ M₁).PosDef` and `(block₁₁ M₂).PosDef`,
then `schurComp M₁ ≤ schurComp M₂`. -/
theorem schurComp_mono {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M₁ M₂ : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ}
    (hM₁ : M₁.PosSemidef) (hle : M₁ ≤ M₂)
    (hF₁ : (block₁₁ M₁).PosDef) (hF₂ : (block₁₁ M₂).PosDef) :
    schurComp M₁ ≤ schurComp M₂ := by
  have hdiff : (M₂ - M₁).PosSemidef := Matrix.le_iff.mp hle
  have hM₂ : M₂.PosSemidef := (add_sub_cancel M₁ M₂) ▸ hM₁.add hdiff
  refine Matrix.le_iff.mpr (posSemidef_of_re_dotProduct_nonneg
    ((schurComp_isHermitian hM₂.1).sub (schurComp_isHermitian hM₁.1)) fun y => ?_)
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub]
  let x₂ := -(((block₁₁ M₂)⁻¹ * block₁₂ M₂) *ᵥ y)
  have hq1 := schurComp_variational_le hM₁ hF₁ x₂ y
  have hq2 := schurComp_quadratic_form hM₂.1 hF₂.isUnit x₂ y
  rw [neg_add_cancel, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hq2
  have hsub := ((posSemidef_submatrix_equiv_iff (blockSumEquiv F C r)).mpr hdiff).re_dotProduct_nonneg
    (Sum.elim x₂ y)
  rw [show (M₂ - M₁).submatrix (blockSumEquiv F C r) (blockSumEquiv F C r) =
      M₂.submatrix (blockSumEquiv F C r) (blockSumEquiv F C r) -
        M₁.submatrix (blockSumEquiv F C r) (blockSumEquiv F C r) from rfl,
    Matrix.sub_mulVec, dotProduct_sub, map_sub] at hsub
  have hq2_re : RCLike.re (star y ⬝ᵥ (schurComp M₂ *ᵥ y)) = RCLike.re (star (Sum.elim x₂ y) ⬝ᵥ
      (M₂.submatrix (blockSumEquiv F C r) (blockSumEquiv F C r) *ᵥ Sum.elim x₂ y)) := by rw [hq2]
  linarith

/-- Inverse of `M.submatrix (blockSumEquiv F C r)` has bottom-right block `(schurComp M)⁻¹`
when `block₁₁ M` and `schurComp M` are invertible. -/
theorem block₂₂_inv_eq_schurComp_inv {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ}
    (h11 : IsUnit (block₁₁ M)) (hSc : IsUnit (schurComp M)) :
    let E := blockSumEquiv F C r
    (M.submatrix E E)⁻¹.submatrix Sum.inr Sum.inr = (schurComp M)⁻¹ := by
  intro E
  let _ : Invertible (block₁₁ M) := h11.invertible
  let _ : Invertible (schurComp M) := hSc.invertible
  have hM_eq : M.submatrix E E =
      Matrix.fromBlocks (block₁₁ M) (block₁₂ M) (block₂₁ M) (block₂₂ M) :=
    submatrix_blockSumEquiv M
  have hSc_eq : block₂₂ M - block₂₁ M * ⅟(block₁₁ M) * block₁₂ M = schurComp M := by
    simp [schurComp, Matrix.invOf_eq_nonsing_inv]
  let _ : Invertible (block₂₂ M - block₂₁ M * ⅟(block₁₁ M) * block₁₂ M) :=
    hSc.invertible.copy _ hSc_eq
  let _ := Matrix.fromBlocks₁₁Invertible (block₁₁ M) (block₁₂ M) (block₂₁ M) (block₂₂ M)
  have hinv : (Matrix.fromBlocks (block₁₁ M) (block₁₂ M) (block₂₁ M) (block₂₂ M))⁻¹ =
      Matrix.fromBlocks (⅟(block₁₁ M) + ⅟(block₁₁ M) * block₁₂ M * ⅟(block₂₂ M -
        block₂₁ M * ⅟(block₁₁ M) * block₁₂ M) * block₂₁ M * ⅟(block₁₁ M))
        (-(⅟(block₁₁ M) * block₁₂ M * ⅟(block₂₂ M - block₂₁ M * ⅟(block₁₁ M) * block₁₂ M)))
        (-(⅟(block₂₂ M - block₂₁ M * ⅟(block₁₁ M) * block₁₂ M) * block₂₁ M * ⅟(block₁₁ M)))
        ⅟(block₂₂ M - block₂₁ M * ⅟(block₁₁ M) * block₁₂ M) := by
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact Matrix.invOf_fromBlocks₁₁_eq _ _ _ _
  rw [hM_eq, hinv]
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.invOf_eq_nonsing_inv]
  rfl

/-- **Crabtree–Haynsworth Quotient Identity (`schurComp_split`):**
Given a Hermitian PSD block matrix `M` over `((F₁ ⊕ F₂) ⊕ C) × Fin r` whose `F₁ ⊕ F₂` block is
`PosDef`, eliminating `F₁ ⊕ F₂` at once equals first eliminating `F₁` to obtain `Sc(M, F₂ ⊕ C)`
and then eliminating `F₂`. -/
theorem schurComp_split {F₁ F₂ C : Type*} [Fintype F₁] [Fintype F₂] [Fintype C]
    [DecidableEq F₁] [DecidableEq F₂] [DecidableEq C] {r : ℕ}
    {M : Matrix (((F₁ ⊕ F₂) ⊕ C) × Fin r) (((F₁ ⊕ F₂) ⊕ C) × Fin r) ℂ}
    (hM : M.IsHermitian) (hF : (block₁₁ M).PosDef) :
    let reassoc : (F₁ ⊕ (F₂ ⊕ C)) × Fin r ≃ ((F₁ ⊕ F₂) ⊕ C) × Fin r :=
      Equiv.prodCongr (Equiv.sumAssoc F₁ F₂ C).symm (Equiv.refl (Fin r))
    schurComp M = schurComp (schurComp (M.submatrix reassoc reassoc)) := by
  intro reassoc
  let M_assoc := M.submatrix reassoc reassoc
  let lam : ℝ := ‖schurComp M‖ + 1
  have hlam_pos : 0 < lam := by positivity
  let shift : Matrix (((F₁ ⊕ F₂) ⊕ C) × Fin r) (((F₁ ⊕ F₂) ⊕ C) × Fin r) ℂ :=
    Matrix.diagonal fun p => match p.1 with
      | Sum.inl _ => 0
      | Sum.inr _ => (lam : ℂ)
  have hshift_herm : shift.IsHermitian := by
    ext p q
    change star (shift q p) = shift p q
    by_cases hpq : p = q
    · subst hpq
      rcases p with ⟨(a | b), c⟩ <;> simp [shift]
    · simp [shift, hpq, Ne.symm hpq]
  let M' := M + shift
  have hM'_herm : M'.IsHermitian := hM.add hshift_herm
  have hb11' : block₁₁ M' = block₁₁ M := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp only [M', Matrix.add_apply, block₁₁, Matrix.submatrix_apply, shift,
      Matrix.diagonal_apply]; split_ifs <;> simp
  have hb12' : block₁₂ M' = block₁₂ M := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [M', block₁₂, shift]
  have hb21' : block₂₁ M' = block₂₁ M := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [M', block₂₁, shift]
  have hb22' : block₂₂ M' = block₂₂ M + lam • (1 : Matrix (C × Fin r) (C × Fin r) ℂ) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [M', block₂₂, Matrix.submatrix_apply, Matrix.add_apply, shift, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply]
    by_cases heq : (a, b) = (c, d)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [Complex.real_smul]
    · have hneq : ((Sum.inr a, b) : ((F₁ ⊕ F₂) ⊕ C) × Fin r) ≠ (Sum.inr c, d) := fun h =>
        heq (Prod.ext (Sum.inr.inj (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
      simp [hneq, heq]
  have hSc'_eq : schurComp M' = schurComp M + lam • (1 : Matrix (C × Fin r) (C × Fin r) ℂ) := by
    rw [schurComp, hb11', hb12', hb21', hb22', schurComp, add_sub_right_comm]
  have hSc'_pd : (schurComp M').PosDef := by
    have hlo := neg_norm_smul_one_le_hermitian (schurComp_isHermitian hM)
    have hpos : (1 : ℝ) • (1 : Matrix (C × Fin r) (C × Fin r) ℂ) ≤ schurComp M' := by
      rw [hSc'_eq, Matrix.le_iff]
      have hdiff : (schurComp M + lam • (1 : Matrix (C × Fin r) (C × Fin r) ℂ)) -
          (1 : ℝ) • (1 : Matrix (C × Fin r) (C × Fin r) ℂ) =
          schurComp M + ‖schurComp M‖ • (1 : Matrix (C × Fin r) (C × Fin r) ℂ) := by
        ext i j; simp [lam, Complex.real_smul]; ring
      rw [hdiff]; rwa [Matrix.le_iff, sub_neg_eq_add] at hlo
    exact (posDef_and_inv_norm_le_of_smul_one_le zero_lt_one hpos).1
  have hM'_pd : M'.PosDef := by
    have hb11_pd : (block₁₁ M').PosDef := by rw [hb11']; exact hF
    refine (posDef_submatrix_equiv_iff (blockSumEquiv (F₁ ⊕ F₂) C r)).mp ?_
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ((submatrix_blockSumEquiv M') ▸
      ((hM'_herm.submatrix (blockSumEquiv (F₁ ⊕ F₂) C r)))) fun z hz => ?_
    have hz_eq : z = Sum.elim (fun p => z (Sum.inl p)) (fun q => z (Sum.inr q)) := by ext (p | q) <;> rfl
    rw [hz_eq, schurComp_quadratic_form hM'_herm hb11_pd.isUnit]
    by_cases hy0 : (fun q => z (Sum.inr q)) = 0
    · have hx0 : (fun p => z (Sum.inl p)) +
          ((block₁₁ M')⁻¹ * block₁₂ M') *ᵥ (fun q => z (Sum.inr q)) ≠ 0 := fun h0 => hz (by
        ext (p | q)
        · simpa [hy0] using congrFun h0 p
        · exact congrFun hy0 q)
      have h1 := hb11_pd.dotProduct_mulVec_pos hx0
      simp only [hy0, Matrix.mulVec_zero, dotProduct_zero, add_zero] at h1 ⊢; exact h1
    · exact add_pos_of_nonneg_of_pos
        (hb11_pd.posSemidef.dotProduct_mulVec_nonneg _) (hSc'_pd.dotProduct_mulVec_pos hy0)
  let M'_assoc := M'.submatrix reassoc reassoc
  have hM'_assoc_pd : M'_assoc.PosDef := (posDef_submatrix_equiv_iff reassoc).mpr hM'_pd
  have hS1_pd : (schurComp M'_assoc).PosDef := (schurComp_posDef_of_posDef hM'_assoc_pd).2.2
  have hS2_pd : (schurComp (schurComp M'_assoc)).PosDef := (schurComp_posDef_of_posDef hS1_pd).2.2
  have hb11_assoc : (block₁₁ M'_assoc).PosDef := (schurComp_posDef_of_posDef hM'_assoc_pd).1
  have hinv_eq : (schurComp M')⁻¹ = (schurComp (schurComp M'_assoc))⁻¹ := by
    have hL := block₂₂_inv_eq_schurComp_inv (by rw [hb11']; exact hF.isUnit) hSc'_pd.isUnit
    have hR1 := block₂₂_inv_eq_schurComp_inv hb11_assoc.isUnit hS1_pd.isUnit
    have hR2 := block₂₂_inv_eq_schurComp_inv
      (schurComp_posDef_of_posDef hS1_pd).1.isUnit hS2_pd.isUnit
    dsimp only at hL hR1 hR2
    rw [Matrix.inv_submatrix_equiv, ← hR1] at hR2
    have hInvAssoc :
        (M'.submatrix (blockSumEquiv (F₁ ⊕ F₂) C r) (blockSumEquiv (F₁ ⊕ F₂) C r))⁻¹.submatrix
            Sum.inr Sum.inr =
          ((((M'_assoc.submatrix (blockSumEquiv F₁ (F₂ ⊕ C) r)
            (blockSumEquiv F₁ (F₂ ⊕ C) r))⁻¹.submatrix Sum.inr Sum.inr).submatrix
            (blockSumEquiv F₂ C r) (blockSumEquiv F₂ C r))).submatrix Sum.inr Sum.inr := by
      have heq_sub : M'_assoc.submatrix (blockSumEquiv F₁ (F₂ ⊕ C) r)
            (blockSumEquiv F₁ (F₂ ⊕ C) r) =
          M'.submatrix ((blockSumEquiv F₁ (F₂ ⊕ C) r).trans reassoc)
            ((blockSumEquiv F₁ (F₂ ⊕ C) r).trans reassoc) := rfl
      rw [heq_sub, Matrix.inv_submatrix_equiv, Matrix.inv_submatrix_equiv]; rfl
    rw [← hL, ← hR2, hInvAssoc]
  have hSc_lam_eq : schurComp M' = schurComp (schurComp M'_assoc) := by
    have h1 := congrArg (Inv.inv : Matrix (C × Fin r) (C × Fin r) ℂ → _) hinv_eq
    rwa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSc'_pd.isUnit),
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS2_pd.isUnit)] at h1
  have hb11_shift : block₁₁ M'_assoc = block₁₁ M_assoc := by
    ext ⟨a, b⟩ ⟨c, d⟩
    dsimp only [block₁₁, M'_assoc, M', M_assoc, Matrix.submatrix_apply, Prod.map_apply, id_eq,
      reassoc, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.sumAssoc_symm_apply_inl]
    rw [Matrix.add_apply]; dsimp only [shift]
    simp only [Matrix.diagonal_apply]; split_ifs <;> simp
  have hb12_shift : block₁₂ M'_assoc = block₁₂ M_assoc := by
    ext ⟨a, b⟩ ⟨(c | c), d⟩ <;> simp [block₁₂, M'_assoc, M', M_assoc, shift, reassoc]
  have hb21_shift : block₂₁ M'_assoc = block₂₁ M_assoc := by
    ext ⟨(a | a), b⟩ ⟨c, d⟩ <;> simp [block₂₁, M'_assoc, M', M_assoc, shift, reassoc]
  let shift22 : Matrix ((F₂ ⊕ C) × Fin r) ((F₂ ⊕ C) × Fin r) ℂ :=
    fun p q => match p.1, q.1 with
      | Sum.inr c, Sum.inr d => (lam • (1 : Matrix (C × Fin r) (C × Fin r) ℂ)) (c, p.2) (d, q.2)
      | _, _ => 0
  have hb22_shift : block₂₂ M'_assoc = block₂₂ M_assoc + shift22 := by
    ext ⟨(a | a), b⟩ ⟨(c | c), d⟩
    · dsimp only [block₂₂, M'_assoc, M', M_assoc, Matrix.submatrix_apply, Prod.map_apply, id_eq,
        reassoc, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.sumAssoc_symm_apply_inr_inl]
      rw [Matrix.add_apply, Matrix.add_apply]; dsimp only [shift, shift22]
      simp only [Matrix.diagonal_apply]; split_ifs <;> simp
    · dsimp only [block₂₂, M'_assoc, M', M_assoc, Matrix.submatrix_apply, Prod.map_apply, id_eq,
        reassoc, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.sumAssoc_symm_apply_inr_inl,
        Equiv.sumAssoc_symm_apply_inr_inr]
      rw [Matrix.add_apply, Matrix.add_apply]; dsimp only [shift, shift22]; simp
    · dsimp only [block₂₂, M'_assoc, M', M_assoc, Matrix.submatrix_apply, Prod.map_apply, id_eq,
        reassoc, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.sumAssoc_symm_apply_inr_inl,
        Equiv.sumAssoc_symm_apply_inr_inr]
      rw [Matrix.add_apply, Matrix.add_apply]; dsimp only [shift, shift22]; simp
    · dsimp only [block₂₂, M'_assoc, M', M_assoc, Matrix.submatrix_apply, Prod.map_apply, id_eq,
        reassoc, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.sumAssoc_symm_apply_inr_inr]
      rw [Matrix.add_apply, Matrix.add_apply]; dsimp only [shift, shift22]
      by_cases h : a = c ∧ b = d <;> simp [h]
  have hSc_assoc_eq : schurComp M'_assoc = schurComp M_assoc + shift22 := by
    change block₂₂ M'_assoc - block₂₁ M'_assoc * (block₁₁ M'_assoc)⁻¹ * block₁₂ M'_assoc = _
    rw [hb11_shift, hb12_shift, hb21_shift, hb22_shift, add_sub_right_comm]; rfl
  have hSc2_eq : schurComp (schurComp M'_assoc) =
      schurComp (schurComp M_assoc) + lam • (1 : Matrix (C × Fin r) (C × Fin r) ℂ) := by
    have h11 : block₁₁ (schurComp M'_assoc) = block₁₁ (schurComp M_assoc) := by
      ext ⟨a, b⟩ ⟨c, d⟩; dsimp only [block₁₁, Matrix.submatrix_apply, Prod.map_apply, id_eq]
      rw [hSc_assoc_eq, Matrix.add_apply]; dsimp only [shift22]; simp
    have h12 : block₁₂ (schurComp M'_assoc) = block₁₂ (schurComp M_assoc) := by
      ext ⟨a, b⟩ ⟨c, d⟩; dsimp only [block₁₂, Matrix.submatrix_apply, Prod.map_apply, id_eq]
      rw [hSc_assoc_eq, Matrix.add_apply]; dsimp only [shift22]; simp
    have h21 : block₂₁ (schurComp M'_assoc) = block₂₁ (schurComp M_assoc) := by
      ext ⟨a, b⟩ ⟨c, d⟩; dsimp only [block₂₁, Matrix.submatrix_apply, Prod.map_apply, id_eq]
      rw [hSc_assoc_eq, Matrix.add_apply]; dsimp only [shift22]; simp
    have h22 : block₂₂ (schurComp M'_assoc) =
        block₂₂ (schurComp M_assoc) + lam • (1 : Matrix (C × Fin r) (C × Fin r) ℂ) := by
      ext ⟨a, b⟩ ⟨c, d⟩; dsimp only [block₂₂, Matrix.submatrix_apply, Prod.map_apply, id_eq]
      rw [hSc_assoc_eq, Matrix.add_apply, Matrix.add_apply]; dsimp only [shift22]; simp
    change block₂₂ (schurComp M'_assoc) - block₂₁ (schurComp M'_assoc) *
        (block₁₁ (schurComp M'_assoc))⁻¹ * block₁₂ (schurComp M'_assoc) = _
    rw [h11, h12, h21, h22, add_sub_right_comm]; rfl
  rw [hSc'_eq, hSc2_eq] at hSc_lam_eq
  exact add_right_cancel hSc_lam_eq

/-- Single-vertex elimination preserves `bDD` (`KLPSS '16`, Lemma B.3 base step). -/
theorem schurComp_single_isBDD {C : Type*} [Fintype C] [DecidableEq C] {r : ℕ}
    {M : Matrix ((Unit ⊕ C) × Fin r) ((Unit ⊕ C) × Fin r) ℂ} (hM : IsBDD M) :
    IsBDD (schurComp M) := by
  let s : ℝ := ∑ k : C, ‖block M (Sum.inl ()) (Sum.inr k)‖
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs_eq : (∑ j ∈ Finset.univ.erase (Sum.inl () : Unit ⊕ C),
      ‖block M (Sum.inl ()) j‖) = s := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fintype.sum_sum_type, Fintype.sum_unique,
      add_sub_cancel_left]
  by_cases hs0 : s = 0
  · have hblk0 : ∀ k : C, block M (Sum.inl ()) (Sum.inr k) = 0 := fun k =>
      norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp hs0 k
        (Finset.mem_univ k))
    have h12_0 : block₁₂ M = 0 := by ext ⟨⟨⟩, a⟩ ⟨k, b⟩; exact congrFun (congrFun (hblk0 k) a) b
    have h21_0 : block₂₁ M = 0 := by rw [← block₁₂_conjTranspose hM.1, h12_0, Matrix.conjTranspose_zero]
    rw [show schurComp M = block₂₂ M by simp [schurComp, h12_0, h21_0]]
    exact isBDD_principalSubmatrix hM Sum.inr_injective
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
  let e1 : Fin r ≃ Unit × Fin r :=
    { toFun := fun a => ((), a), invFun := fun p => p.2, left_inv := fun _ => rfl, right_inv := fun ⟨(), _⟩ => rfl }
  have hb11_eq : block₁₁ M = (block M (Sum.inl ()) (Sum.inl ())).submatrix e1.symm e1.symm := rfl
  obtain ⟨hpd_r, hu_r, _, hinv_norm_r⟩ :=
    posDef_and_inv_norm_le_of_smul_one_le (H := block M (Sum.inl ()) (Sum.inl ())) (c := s) hs_pos
      (by have h := hM.2 (Sum.inl ()); rwa [hs_eq] at h)
  have hinv_block : (block₁₁ M)⁻¹ =
      (block M (Sum.inl ()) (Sum.inl ()))⁻¹.submatrix e1.symm e1.symm := by
    rw [hb11_eq, Matrix.inv_submatrix_equiv]
  let inv0 : Matrix (Fin r) (Fin r) ℂ := (block M (Sum.inl ()) (Sum.inl ()))⁻¹
  have hinv_blk_entry : ∀ c d : C,
      block (block₂₁ M * (block₁₁ M)⁻¹ * block₁₂ M) c d =
        block M (Sum.inr c) (Sum.inl ()) * inv0 * block M (Sum.inl ()) (Sum.inr d) := fun c d => by
    ext a b; simp [block, Matrix.mul_apply, Fintype.sum_prod_type, block₂₁,
      block₁₂, hinv_block, Matrix.submatrix_apply, inv0, e1]
  let D := blockDiag fun c : C => block M (Sum.inr c) (Sum.inr c)
  let A := -(schurComp M - D)
  rw [isBDD_iff_diag_sub]
  refine ⟨D, A, isBlockDiag_blockDiag _, ((schurComp_isHermitian hM.1).sub
    (isHermitian_blockDiag_iff.mpr fun c => isHermitian_block_diag hM.1 (Sum.inr c))).neg,
    by simp [A], fun c => ?_⟩
  have hsumA : (∑ d : C, ‖block A c d‖) ≤
      ∑ j ∈ Finset.univ.erase (Sum.inr c : Unit ⊕ C), ‖block M (Sum.inr c) j‖ := by
    have hA_blk : ∀ d : C, ‖block A c d‖ ≤
        (if c = d then 0 else ‖block M (Sum.inr c) (Sum.inr d)‖) +
          ‖block M (Sum.inr c) (Sum.inl ())‖ * s⁻¹ * ‖block M (Sum.inl ()) (Sum.inr d)‖ := fun d => by
      have hsub_blk : block A c d = (if c = d then 0 else -block M (Sum.inr c) (Sum.inr d)) +
          block M (Sum.inr c) (Sum.inl ()) * inv0 * block M (Sum.inl ()) (Sum.inr d) := by
        rw [← hinv_blk_entry c d]; simp only [A, schurComp, block_neg, block_sub, D, block_blockDiag]
        by_cases hcd : c = d
        · subst hcd; simp [sub_eq_add_neg]
          rw [show block (block₂₂ M) c c = block M (Sum.inr c) (Sum.inr c) from rfl]; abel
        · simp [hcd, sub_eq_add_neg]; abel
      rw [hsub_blk]
      refine (norm_add_le _ _).trans (add_le_add (by by_cases hcd : c = d <;> simp [hcd]) ?_)
      calc ‖block M (Sum.inr c) (Sum.inl ()) * inv0 * block M (Sum.inl ()) (Sum.inr d)‖
          ≤ ‖block M (Sum.inr c) (Sum.inl ()) * inv0‖ * ‖block M (Sum.inl ()) (Sum.inr d)‖ :=
              Matrix.l2_opNorm_mul _ _
        _ ≤ ‖block M (Sum.inr c) (Sum.inl ())‖ * ‖inv0‖ * ‖block M (Sum.inl ()) (Sum.inr d)‖ := by
              gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ ‖block M (Sum.inr c) (Sum.inl ())‖ * s⁻¹ * ‖block M (Sum.inl ()) (Sum.inr d)‖ := by gcongr
    calc (∑ d : C, ‖block A c d‖)
        ≤ ∑ d : C, ((if c = d then 0 else ‖block M (Sum.inr c) (Sum.inr d)‖) +
            ‖block M (Sum.inr c) (Sum.inl ())‖ * s⁻¹ * ‖block M (Sum.inl ()) (Sum.inr d)‖) :=
            Finset.sum_le_sum fun d _ => hA_blk d
      _ = (∑ d ∈ Finset.univ.erase c, ‖block M (Sum.inr c) (Sum.inr d)‖) +
            ‖block M (Sum.inr c) (Sum.inl ())‖ * s⁻¹ * s := by
          rw [Finset.sum_add_distrib]; congr 1
          · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]; simp only [↓reduceIte, zero_add]
            exact Finset.sum_congr rfl fun d hd => by simp [(Finset.mem_erase.mp hd).1.symm]
          · simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
      _ = (∑ d ∈ Finset.univ.erase c, ‖block M (Sum.inr c) (Sum.inr d)‖) +
            ‖block M (Sum.inr c) (Sum.inl ())‖ := by
          rw [mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
      _ = ∑ j ∈ Finset.univ.erase (Sum.inr c : Unit ⊕ C), ‖block M (Sum.inr c) j‖ := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ c),
            Finset.sum_erase_eq_sub (Finset.mem_univ (Sum.inr c : Unit ⊕ C)),
            Fintype.sum_sum_type, show (∑ x : Unit, ‖block M (Sum.inr c) (Sum.inl x)‖) =
              ‖block M (Sum.inr c) (Sum.inl ())‖ from Fintype.sum_unique _]
          ring
  have h1 : (∑ d : C, ‖block A c d‖) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      (∑ j ∈ Finset.univ.erase (Sum.inr c : Unit ⊕ C), ‖block M (Sum.inr c) j‖) • 1 := by
    rw [Matrix.le_iff, ← sub_smul]; exact posSemidef_real_smul_one (sub_nonneg.mpr hsumA)
  simpa [D] using h1.trans (hM.2 (Sum.inr c))

/-- **Lemma B.3 (`KLPSS '16`, Schur Complement Closure of `bDD` Matrices):**
For any finite partition `F ⊕ C` and any `bDD` matrix
`M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ`, its block Schur complement `schurComp M`
is `bDD`. -/
theorem schurComp_isBDD :
    ∀ (n : ℕ) {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C] {r : ℕ}
      {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ},
      Fintype.card F = n → IsBDD M → IsBDD (schurComp M)
  | 0, F, C, _, _, _, _, r, M, hcard, hM => by
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    have h12 : block₁₂ M = 0 := by ext ⟨f, _⟩; exact IsEmpty.elim inferInstance f
    have h21 : block₂₁ M = 0 := by ext _ ⟨f, _⟩; exact IsEmpty.elim inferInstance f
    rw [show schurComp M = block₂₂ M by simp [schurComp, h12, h21]]
    exact isBDD_principalSubmatrix hM Sum.inr_injective
  | k + 1, F, C, _, _, _, _, r, M, hcard, hM => by
    by_cases hunit : IsUnit (block₁₁ M)
    · have h11_psd : (block₁₁ M).PosSemidef := (isBDD_principalSubmatrix hM Sum.inl_injective).posSemidef
      have h11_pd : (block₁₁ M).PosDef := h11_psd.1.posDef_iff_eigenvalues_pos.mpr fun i =>
        lt_of_le_of_ne (h11_psd.eigenvalues_nonneg i) fun h0 =>
          ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero (by
            rw [h11_psd.1.det_eq_prod_eigenvalues]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0.symm]))
      obtain ⟨f₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
      let F' := { f : F // f ≠ f₀ }
      have hcard' : Fintype.card F' = k := by
        have h := Fintype.card_subtype_compl (fun f : F => f = f₀)
        have h1 : Fintype.card { f : F // f = f₀ } = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨f₀, rfl⟩, fun ⟨_, hg⟩ => Subtype.ext hg⟩
        change Fintype.card F' = Fintype.card F - Fintype.card { f : F // f = f₀ } at h
        rw [hcard, h1] at h; exact h.trans (Nat.add_sub_cancel k 1)
      let eF : Unit ⊕ F' ≃ F :=
        { toFun := Sum.elim (fun _ => f₀) Subtype.val
          invFun := fun f => if h : f = f₀ then Sum.inl () else Sum.inr ⟨f, h⟩
          left_inv := fun s => by
            rcases s with ⟨⟩ | ⟨f, hf⟩
            · simp
            · simp [hf]
          right_inv := fun f => by by_cases h : f = f₀ <;> simp [h] }
      let e₁ : (Unit ⊕ F') ⊕ C ≃ F ⊕ C := Equiv.sumCongr eF (Equiv.refl C)
      let M₁ := M.submatrix (Prod.map e₁ id) (Prod.map e₁ id)
      have hM₁_bdd : IsBDD M₁ := isBDD_principalSubmatrix hM e₁.injective
      have hM₁_11 : (block₁₁ M₁).PosDef := by
        let e11 : (Unit ⊕ F') × Fin r ≃ F × Fin r := Equiv.prodCongr eF (Equiv.refl (Fin r))
        rw [show block₁₁ M₁ = (block₁₁ M).submatrix e11 e11 by ext ⟨(u | f), a⟩ ⟨(v | g), b⟩ <;> rfl]
        exact (posDef_submatrix_equiv_iff e11).mpr h11_pd
      have hsplit := schurComp_split hM₁_bdd.1 hM₁_11
      let e_assoc : Unit ⊕ (F' ⊕ C) ≃ (Unit ⊕ F') ⊕ C := (Equiv.sumAssoc Unit F' C).symm
      have hsc_step1 : IsBDD (schurComp (M₁.submatrix (Equiv.prodCongr e_assoc (Equiv.refl (Fin r)))
          (Equiv.prodCongr e_assoc (Equiv.refl (Fin r))))) :=
        schurComp_single_isBDD (isBDD_principalSubmatrix hM₁_bdd e_assoc.injective)
      have hsc_eq : schurComp M = schurComp M₁ := by
        let eF1 := Equiv.prodCongr eF (Equiv.refl (Fin r))
        have hb11 : block₁₁ M₁ = (block₁₁ M).submatrix eF1 eF1 := by
          ext ⟨(u | f), a⟩ ⟨(v | g), b⟩ <;> rfl
        have hb12 : block₁₂ M₁ = (block₁₂ M).submatrix eF1 id := by
          ext ⟨(u | f), a⟩ ⟨c, b⟩ <;> rfl
        have hb21 : block₂₁ M₁ = (block₂₁ M).submatrix id eF1 := by
          ext ⟨c, a⟩ ⟨(u | f), b⟩ <;> rfl
        have hb22 : block₂₂ M₁ = block₂₂ M := by ext ⟨c, a⟩ ⟨d, b⟩; rfl
        simp only [schurComp, hb11, hb12, hb21, hb22, Matrix.inv_submatrix_equiv]
        congr 1; ext ⟨c, a⟩ ⟨d, b⟩
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        rw [← Equiv.sum_comp eF1]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1; exact (Equiv.sum_comp eF1 _).symm
      rw [hsc_eq, hsplit]
      exact schurComp_isBDD k hcard' hsc_step1
    · have hinv0 : (block₁₁ M)⁻¹ = 0 := by
        rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit _ hunit]
      rw [show schurComp M = block₂₂ M by simp [schurComp, hinv0]]
      exact isBDD_principalSubmatrix hM Sum.inr_injective
termination_by n => n

end BlockSchurComplement

/-! ## Section 4: Deterministic `bDD` Spectral Sparsification (`Theorem 3.1`) -/

section BDDSpectralSparsification

open Unitary

/-- **Spectral `ε`-Approximation (`≈_ε`):** `exp(-ε) • B ≤ A ≤ exp(ε) • B` in the Loewner
order `MatrixOrder`. -/
def SpectralApprox {K : Type*} [Fintype K] [DecidableEq K]
    (ε : ℝ) (A B : Matrix K K ℂ) : Prop :=
  Real.exp (-ε) • B ≤ A ∧ A ≤ Real.exp ε • B

/-- Sum of `ε`-spectral approximations is an `ε`-spectral approximation. -/
theorem spectralApprox_add {K : Type*} [Fintype K] [DecidableEq K] {ε : ℝ}
    {A₁ A₂ B₁ B₂ : Matrix K K ℂ}
    (h₁ : SpectralApprox ε A₁ B₁) (h₂ : SpectralApprox ε A₂ B₂) :
    SpectralApprox ε (A₁ + A₂) (B₁ + B₂) := by
  refine ⟨?_, ?_⟩
  · simpa [smul_add] using add_le_add h₁.1 h₂.1
  · simpa [smul_add] using add_le_add h₁.2 h₂.2

/-- Every PSD matrix `B` `ε`-approximates itself for `0 ≤ ε`. -/
theorem spectralApprox_refl {K : Type*} [Fintype K] [DecidableEq K] {ε : ℝ} (hε : 0 ≤ ε)
    {B : Matrix K K ℂ} (hB : B.PosSemidef) : SpectralApprox ε B B := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    have h : B - Real.exp (-ε) • B = (1 - Real.exp (-ε)) • B := by rw [sub_smul, one_smul]
    rw [h]
    exact hB.smul (sub_nonneg.mpr (by simpa [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hε)))
  · rw [Matrix.le_iff]
    have h : Real.exp ε • B - B = (Real.exp ε - 1) • B := by rw [sub_smul, one_smul]
    rw [h]
    exact hB.smul (sub_nonneg.mpr (by simpa [Real.exp_zero] using Real.exp_le_exp.mpr hε))

/-- Any block-diagonal PSD matrix is `bDD`. -/
theorem isBDD_of_isBlockDiag_posSemidef {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {X : Matrix (V × Fin r) (V × Fin r) ℂ}
    (hX_diag : IsBlockDiag X) (hX_psd : X.PosSemidef) : IsBDD X := by
  have hX_eq : X = blockDiag (fun i => block X i i) := by
    refine block_ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hX_diag i j hij, hij]
  have hblk_psd : ∀ i : V, (block X i i).PosSemidef :=
    (posSemidef_blockDiag_iff (V := V)).mp (hX_eq ▸ hX_psd)
  refine ⟨hX_psd.1, fun i => ?_⟩
  have hsum0 : (∑ j ∈ Finset.univ.erase i, ‖block X i j‖) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [hX_diag i j hij]
  rw [hsum0, zero_smul, Matrix.le_iff, sub_zero]
  exact hblk_psd i

section SpectralCFC

variable {K : Type*} [Fintype K] [DecidableEq K]

private theorem hcfc_isHermitian {A : Matrix K K ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian.cfc, conjStarAlgAut_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    show (star (hA.eigenvectorUnitary : Matrix K K ℂ))ᴴ = hA.eigenvectorUnitary by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose],
    show (hA.eigenvectorUnitary : Matrix K K ℂ)ᴴ = star (hA.eigenvectorUnitary : Matrix K K ℂ) from
      (Matrix.star_eq_conjTranspose _).symm, Matrix.diagonal_conjTranspose]
  congr 2; congr 1; ext i; simp

private theorem hcfc_congr {A : Matrix K K ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i : K, f (hA.eigenvalues i) = g (hA.eigenvalues i)) : hA.cfc f = hA.cfc g := by
  simp only [Matrix.IsHermitian.cfc]; congr 2; ext i; simp [h i]

private theorem hcfc_trace {A : Matrix K K ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ((∑ i : K, f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [Matrix.IsHermitian.cfc, conjStarAlgAut_apply, Matrix.trace_mul_cycle, coe_star_mul_self,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp [Complex.ofReal_sum]

private theorem hcfc_add {A : Matrix K K ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f + hA.cfc g = hA.cfc (fun x => f x + g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_add, Matrix.diagonal_add]; congr 2; ext i; simp

private theorem hcfc_sub {A : Matrix K K ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f - hA.cfc g = hA.cfc (fun x => f x - g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_sub, Matrix.diagonal_sub]; congr 2; ext i; simp

private theorem hcfc_mul {A : Matrix K K ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]; congr 2; ext i; simp

private theorem hcfc_smul {A : Matrix K K ℂ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    c • hA.cfc f = hA.cfc (fun x => c * f x) := by
  rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, conjStarAlgAut_apply, conjStarAlgAut_apply,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]

private theorem hcfc_const {A : Matrix K K ℂ} (hA : A.IsHermitian) (c : ℝ) :
    hA.cfc (fun _ => c) = c • (1 : Matrix K K ℂ) := by
  rw [Matrix.IsHermitian.cfc, conjStarAlgAut_apply,
    show Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ (fun _ => c) ∘ hA.eigenvalues) =
        c • (1 : Matrix K K ℂ) by ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul],
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Unitary.coe_star, coe_mul_star_self]

private theorem hcfc_one {A : Matrix K K ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun _ => 1) = (1 : Matrix K K ℂ) := by rw [hcfc_const, one_smul]

private theorem hcfc_id {A : Matrix K K ℂ} (hA : A.IsHermitian) : hA.cfc (fun x : ℝ => x) = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

private theorem hcfc_posSemidef_iff {A : Matrix K K ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} :
    (hA.cfc f).PosSemidef ↔ ∀ i : K, 0 ≤ f (hA.eigenvalues i) := by
  rw [Matrix.IsHermitian.cfc, conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posSemidef_diagonal_iff]
  simp [Complex.nonneg_iff]

private theorem hcfc_posDef_iff {A : Matrix K K ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} :
    (hA.cfc f).PosDef ↔ ∀ i : K, 0 < f (hA.eigenvalues i) := by
  rw [Matrix.IsHermitian.cfc, conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posDef_diagonal_iff]
  simp [Complex.pos_iff]

private theorem hcfc_le_iff {A : Matrix K K ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ} :
    hA.cfc f ≤ hA.cfc g ↔ ∀ i : K, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i) := by
  rw [Matrix.le_iff, hcfc_sub, hcfc_posSemidef_iff]; simp_rw [sub_nonneg]

private theorem eigenvalues_le_of_le_smul_one {X : Matrix K K ℂ} (hX : X.IsHermitian)
    {c : ℝ} (hle : X ≤ c • (1 : Matrix K K ℂ)) (i : K) : hX.eigenvalues i ≤ c := by
  rw [← hcfc_id hX, ← hcfc_const hX c, hcfc_le_iff] at hle; exact hle i

private theorem hcfc_inv {A : Matrix K K ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : K, f (hA.eigenvalues i) ≠ 0) : (hA.cfc f)⁻¹ = hA.cfc (fun x => (f x)⁻¹) :=
  Matrix.inv_eq_right_inv (by rw [hcfc_mul, hcfc_congr hA (g := fun _ => 1) fun i => mul_inv_cancel₀ (hf i), hcfc_one])

private theorem re_trace_posSemidef_nonneg {P : Matrix K K ℂ} (hP : P.PosSemidef) : 0 ≤ RCLike.re P.trace := by
  rw [hP.1.trace_eq_sum_eigenvalues]; simp only [RCLike.re_to_complex, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simpa using hP.eigenvalues_nonneg i

private theorem trace_le_of_le {P Q : Matrix K K ℂ} (hle : P ≤ Q) : RCLike.re P.trace ≤ RCLike.re Q.trace := by
  have hsub := re_trace_posSemidef_nonneg (Matrix.le_iff.mp hle)
  rwa [Matrix.trace_sub, map_sub, sub_nonneg] at hsub

private theorem psd_le_trace_smul_one {X : Matrix K K ℂ} (hX : X.PosSemidef) :
    X ≤ (RCLike.re X.trace) • (1 : Matrix K K ℂ) := by
  have htr : RCLike.re X.trace = ∑ j : K, hX.1.eigenvalues j := by
    rw [hX.1.trace_eq_sum_eigenvalues]; simp only [RCLike.re_to_complex, Complex.re_sum]; rfl
  rw [htr]; conv_lhs => rw [← hcfc_id hX.1]
  rw [← hcfc_const hX.1 (∑ j : K, hX.1.eigenvalues j), hcfc_le_iff]
  exact fun i => Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)

private theorem bss_barrier_prep {H B : Matrix K K ℂ} (hH : H.PosDef) (hB : B.PosSemidef) :
    ∃ S : Matrix K K ℂ,
      S.IsHermitian ∧ S.PosDef ∧ IsUnit S ∧ S * S = H⁻¹ ∧ S⁻¹ * S⁻¹ = H ∧
        (S * B * S).PosSemidef ∧
        RCLike.re (S * B * S).trace = RCLike.re (H⁻¹ * B).trace ∧
        S * (S * B * S) * S = H⁻¹ * B * H⁻¹ := by
  let S := hH.1.cfc (fun μ => Real.sqrt (μ⁻¹))
  have hpos : ∀ i : K, 0 < hH.1.eigenvalues i := hH.eigenvalues_pos
  have hS_herm : S.IsHermitian := hcfc_isHermitian hH.1 _
  have hS_pd : S.PosDef := (hcfc_posDef_iff hH.1).mpr fun i =>
    Real.sqrt_pos.mpr (inv_pos.mpr (hpos i))
  have hH_inv : H⁻¹ = hH.1.cfc (fun μ => μ⁻¹) := by
    conv_lhs => rw [← hcfc_id hH.1]
    exact hcfc_inv hH.1 fun i => (hpos i).ne'
  have hSS : S * S = H⁻¹ := by
    rw [hH_inv, hcfc_mul]
    exact hcfc_congr hH.1 fun i => Real.mul_self_sqrt (inv_nonneg.mpr (hpos i).le)
  have hS_inv_sq : S⁻¹ * S⁻¹ = H := by
    have hsi : S⁻¹ = hH.1.cfc (fun μ => (Real.sqrt (μ⁻¹))⁻¹) :=
      hcfc_inv hH.1 fun i => (Real.sqrt_pos.mpr (inv_pos.mpr (hpos i))).ne'
    rw [hsi, hcfc_mul]
    conv_rhs => rw [← hcfc_id hH.1]
    refine hcfc_congr hH.1 fun i => ?_
    rw [← mul_inv, Real.mul_self_sqrt (inv_nonneg.mpr (hpos i).le), inv_inv]
  have hX_psd : (S * B * S).PosSemidef := by
    have h := hB.conjTranspose_mul_mul_same S
    rwa [hS_herm.eq] at h
  have hX_tr : RCLike.re (S * B * S).trace = RCLike.re (H⁻¹ * B).trace := by
    rw [Matrix.mul_assoc S B S, Matrix.trace_mul_comm S (B * S),
      Matrix.mul_assoc B S S, hSS, Matrix.trace_mul_comm]
  have hSXS : S * (S * B * S) * S = H⁻¹ * B * H⁻¹ := by
    calc S * (S * B * S) * S = (S * S) * B * (S * S) := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * B * H⁻¹ := by rw [hSS]
  exact ⟨S, hS_herm, hS_pd, hS_pd.isUnit, hSS, hS_inv_sq, hX_psd, hX_tr, hSXS⟩

private theorem posDef_conj_inv_sqrt {S M : Matrix K K ℂ} (hS : S.IsHermitian) (hSu : IsUnit S)
    (hM : M.PosDef) :
    (S⁻¹ * M * S⁻¹).PosDef ∧ (S⁻¹ * M * S⁻¹)⁻¹ = S * M⁻¹ * S := by
  have hSinv_h : S⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS.eq]
  have hpd : (S⁻¹ * M * S⁻¹).PosDef := by
    refine posDef_of_re_dotProduct_pos (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hSinv_h.eq, hM.1.eq, Matrix.mul_assoc]) fun y hy => ?_
    have hy' : S⁻¹ *ᵥ y ≠ 0 := by
      intro h0
      apply hy
      have hS1 : S *ᵥ (S⁻¹ *ᵥ y) = 0 := by rw [h0, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSu),
        Matrix.one_mulVec] at hS1
    have hq := hM.re_dotProduct_pos hy'
    have heq : star y ⬝ᵥ ((S⁻¹ * M * S⁻¹) *ᵥ y) = star (S⁻¹ *ᵥ y) ⬝ᵥ (M *ᵥ (S⁻¹ *ᵥ y)) := by
      calc star y ⬝ᵥ ((S⁻¹ * M * S⁻¹) *ᵥ y)
          = star y ⬝ᵥ (S⁻¹ *ᵥ (M *ᵥ (S⁻¹ *ᵥ y))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (star y ᵥ* S⁻¹) ⬝ᵥ (M *ᵥ (S⁻¹ *ᵥ y)) := Matrix.dotProduct_mulVec _ _ _
        _ = star (S⁻¹ *ᵥ y) ⬝ᵥ (M *ᵥ (S⁻¹ *ᵥ y)) := by
            rw [Matrix.star_mulVec, hSinv_h.eq]
    rwa [heq]
  refine ⟨hpd, Matrix.inv_eq_right_inv ?_⟩
  have hL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hSu)
  have hM1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  calc (S⁻¹ * M * S⁻¹) * (S * M⁻¹ * S)
      = S⁻¹ * M * (S⁻¹ * S) * M⁻¹ * S := by simp only [Matrix.mul_assoc]
    _ = S⁻¹ * (M * M⁻¹) * S := by rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hM1, Matrix.mul_one, hL]

private theorem conj_inv_mid {S B : Matrix K K ℂ} (hSu : IsUnit S) :
    S⁻¹ * (S * B * S) * S⁻¹ = B := by
  have hL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hSu)
  have hR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSu)
  calc S⁻¹ * (S * B * S) * S⁻¹ = (S⁻¹ * S) * B * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]

private theorem bss_lower_barrier_step {A B : Matrix K K ℂ} (hA : A.IsHermitian)
    (hB : B.PosSemidef) {l' t : ℝ} (ht : 0 ≤ t) (hl : ∀ i : K, l' < hA.eigenvalues i) :
    let H := A - l' • (1 : Matrix K K ℂ)
    let R := H⁻¹
    let θ := RCLike.re (R * B).trace
    (H + t • B).PosDef ∧
      RCLike.re R.trace - RCLike.re (H + t • B)⁻¹.trace ≥
        (t / (1 + t * θ)) * RCLike.re (R * R * B).trace := by
  intro H R θ
  have hH_pd : H.PosDef := by
    rw [show H = hA.cfc (fun x => x - l') by dsimp [H]; rw [← hcfc_sub, hcfc_id, hcfc_const],
      hcfc_posDef_iff]
    exact fun i => sub_pos.mpr (hl i)
  obtain ⟨S, hS_herm, _, hS_unit, hSS, hS_inv_sq, hX_psd, hX_tr, hSXS⟩ := bss_barrier_prep hH_pd hB
  let X := S * B * S
  have hX_le : X ≤ θ • (1 : Matrix K K ℂ) := (psd_le_trace_smul_one hX_psd).trans_eq (by rw [hX_tr])
  have hθ_nn : 0 ≤ θ := by
    change 0 ≤ RCLike.re (H⁻¹ * B).trace; rw [← hX_tr]; exact re_trace_posSemidef_nonneg hX_psd
  have h1X_pd : (1 + t • X).PosDef :=
    (Matrix.PosDef.one : (1 : Matrix K K ℂ).PosDef).add_posSemidef (hX_psd.smul ht)
  have hfact : H + t • B = S⁻¹ * (1 + t • X) * S⁻¹ := by
    calc H + t • B = S⁻¹ * S⁻¹ + t • (S⁻¹ * X * S⁻¹) := by rw [hS_inv_sq, conj_inv_mid hS_unit]
      _ = S⁻¹ * (1 + t • X) * S⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨hpd, hinv⟩ := posDef_conj_inv_sqrt hS_herm hS_unit h1X_pd
  refine ⟨hfact ▸ hpd, ?_⟩
  have h1X_inv : (1 + t • X)⁻¹ = hX_psd.1.cfc (fun μ => (1 + t * μ)⁻¹) := by
    rw [show 1 + t • X = hX_psd.1.cfc (fun μ => 1 + t * μ) by
        dsimp only [X]; rw [← hcfc_add, hcfc_one, ← hcfc_smul, hcfc_id]]
    exact hcfc_inv hX_psd.1 fun i => by nlinarith [hX_psd.eigenvalues_nonneg i]
  have hmat_le : (t / (1 + t * θ)) • X ≤ 1 - (1 + t • X)⁻¹ := by
    rw [show (t / (1 + t * θ)) • X = hX_psd.1.cfc (fun μ => (t / (1 + t * θ)) * μ) by
        dsimp only [X]; conv_lhs => rw [← hcfc_id hX_psd.1]; rw [hcfc_smul]]
    rw [show 1 - (1 + t • X)⁻¹ = hX_psd.1.cfc (fun μ => 1 - (1 + t * μ)⁻¹) by
        rw [h1X_inv, ← hcfc_one hX_psd.1, hcfc_sub]]
    rw [hcfc_le_iff]; intro i
    have hμ0 := hX_psd.eigenvalues_nonneg i
    have hμθ := eigenvalues_le_of_le_smul_one hX_psd.1 hX_le i
    have hp1 : 0 < 1 + t * hX_psd.1.eigenvalues i := by nlinarith
    have hp2 : 0 < 1 + t * θ := by nlinarith
    rw [show 1 - (1 + t * hX_psd.1.eigenvalues i)⁻¹ =
        (t * hX_psd.1.eigenvalues i) / (1 + t * hX_psd.1.eigenvalues i) by field_simp [hp1.ne']; ring,
      show t / (1 + t * θ) * hX_psd.1.eigenvalues i = (t * hX_psd.1.eigenvalues i) / (1 + t * θ) by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg ht hμ0) hp1 (by nlinarith)
  have htr : S * ((t / (1 + t * θ)) • X) * S ≤ S * (1 - (1 + t • X)⁻¹) * S := by
    have hc := conjTranspose_mul_le_conjTranspose_mul S hmat_le
    rwa [hS_herm.eq] at hc
  have htr_le := trace_le_of_le htr
  rw [show S * ((t / (1 + t * θ)) • X) * S = (t / (1 + t * θ)) • (R * B * R) by
      rw [Matrix.mul_smul, Matrix.smul_mul, hSXS],
    show S * (1 - (1 + t • X)⁻¹) * S = R - (H + t • B)⁻¹ by
      rw [hfact, hinv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS],
    Matrix.trace_smul, Complex.real_smul, Matrix.trace_mul_cycle R B R, Matrix.trace_sub, map_sub] at htr_le
  simpa only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.sub_re] using htr_le

private theorem bss_upper_barrier_step {A B : Matrix K K ℂ} (hA : A.IsHermitian)
    (hB : B.PosSemidef) {u' t : ℝ} (ht : 0 ≤ t) (hu : ∀ i : K, hA.eigenvalues i < u')
    (htθ : t * RCLike.re (((u' • (1 : Matrix K K ℂ) - A)⁻¹ * B).trace) < 1) :
    let H := u' • (1 : Matrix K K ℂ) - A
    let R := H⁻¹
    let θ := RCLike.re (R * B).trace
    (H - t • B).PosDef ∧
      RCLike.re (H - t • B)⁻¹.trace - RCLike.re R.trace ≤
        (t / (1 - t * θ)) * RCLike.re (R * R * B).trace := by
  intro H R θ
  have hH_pd : H.PosDef := by
    rw [show H = hA.cfc (fun x => u' - x) by dsimp [H]; rw [← hcfc_sub, hcfc_const, hcfc_id],
      hcfc_posDef_iff]
    exact fun i => sub_pos.mpr (hu i)
  obtain ⟨S, hS_herm, _, hS_unit, hSS, hS_inv_sq, hX_psd, hX_tr, hSXS⟩ := bss_barrier_prep hH_pd hB
  let X := S * B * S
  have hX_le : X ≤ θ • (1 : Matrix K K ℂ) := (psd_le_trace_smul_one hX_psd).trans_eq (by rw [hX_tr])
  have h1X_cfc : 1 - t • X = hX_psd.1.cfc (fun μ => 1 - t * μ) := by
    dsimp only [X]; rw [← hcfc_sub, hcfc_one, ← hcfc_smul, hcfc_id]
  have hμθ_lt : ∀ i : K, 0 < 1 - t * hX_psd.1.eigenvalues i := fun i => by
    have hμθ := eigenvalues_le_of_le_smul_one hX_psd.1 hX_le i; nlinarith
  have h1X_pd : (1 - t • X).PosDef := by rw [h1X_cfc, hcfc_posDef_iff]; exact hμθ_lt
  have hfact : H - t • B = S⁻¹ * (1 - t • X) * S⁻¹ := by
    calc H - t • B = S⁻¹ * S⁻¹ - t • (S⁻¹ * X * S⁻¹) := by rw [hS_inv_sq, conj_inv_mid hS_unit]
      _ = S⁻¹ * (1 - t • X) * S⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨hpd, hinv⟩ := posDef_conj_inv_sqrt hS_herm hS_unit h1X_pd
  refine ⟨hfact ▸ hpd, ?_⟩
  have h1X_inv : (1 - t • X)⁻¹ = hX_psd.1.cfc (fun μ => (1 - t * μ)⁻¹) := by
    rw [h1X_cfc]; exact hcfc_inv hX_psd.1 fun i => (hμθ_lt i).ne'
  have hmat_le : (1 - t • X)⁻¹ - 1 ≤ (t / (1 - t * θ)) • X := by
    rw [show (t / (1 - t * θ)) • X = hX_psd.1.cfc (fun μ => (t / (1 - t * θ)) * μ) by
        dsimp only [X]; conv_lhs => rw [← hcfc_id hX_psd.1]; rw [hcfc_smul]]
    rw [show (1 - t • X)⁻¹ - 1 = hX_psd.1.cfc (fun μ => (1 - t * μ)⁻¹ - 1) by
        rw [h1X_inv, ← hcfc_one hX_psd.1, hcfc_sub]]
    rw [hcfc_le_iff]; intro i
    have hμ0 := hX_psd.eigenvalues_nonneg i
    have hμθ := eigenvalues_le_of_le_smul_one hX_psd.1 hX_le i
    have hp1 := hμθ_lt i
    have hp2 : 0 < 1 - t * θ := sub_pos.mpr htθ
    rw [show (1 - t * hX_psd.1.eigenvalues i)⁻¹ - 1 =
        (t * hX_psd.1.eigenvalues i) / (1 - t * hX_psd.1.eigenvalues i) by field_simp [hp1.ne']; ring,
      show t / (1 - t * θ) * hX_psd.1.eigenvalues i = (t * hX_psd.1.eigenvalues i) / (1 - t * θ) by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg ht hμ0) hp2 (by nlinarith)
  have htr : S * ((1 - t • X)⁻¹ - 1) * S ≤ S * ((t / (1 - t * θ)) • X) * S := by
    have hc := conjTranspose_mul_le_conjTranspose_mul S hmat_le
    rwa [hS_herm.eq] at hc
  have htr_le := trace_le_of_le htr
  rw [show S * ((1 - t • X)⁻¹ - 1) * S = (H - t • B)⁻¹ - R by
      rw [hfact, hinv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS],
    show S * ((t / (1 - t * θ)) • X) * S = (t / (1 - t * θ)) • (R * B * R) by
      rw [Matrix.mul_smul, Matrix.smul_mul, hSXS],
    Matrix.trace_smul, Complex.real_smul, Matrix.trace_mul_cycle R B R, Matrix.trace_sub, map_sub] at htr_le
  simpa only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.sub_re] using htr_le

private theorem trace_prod_posSemidef_nonneg {P Q : Matrix K K ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ RCLike.re (P * Q).trace := by
  let S := hP.1.cfc (fun μ => Real.sqrt μ)
  have hS_herm : S.IsHermitian := hcfc_isHermitian hP.1 _
  have hSS : S * S = P := by
    rw [hcfc_mul]
    conv_rhs => rw [← hcfc_id hP.1]
    exact hcfc_congr hP.1 fun i => Real.mul_self_sqrt (hP.eigenvalues_nonneg i)
  have hSPS : (S * Q * S).PosSemidef := by
    have h := hQ.conjTranspose_mul_mul_same S
    rwa [hS_herm.eq] at h
  have htr : (P * Q).trace = (S * Q * S).trace := by
    rw [← hSS, Matrix.mul_assoc S S Q, Matrix.trace_mul_comm S (S * Q)]
  rw [htr]
  exact re_trace_posSemidef_nonneg hSPS

private theorem bss_lower_potential_sum [Nonempty K] {A : Matrix K K ℂ} (hA : A.IsHermitian)
    {l δ_l ε_l : ℝ} (hδ : 0 < δ_l) (hδε : δ_l * ε_l < 1) (hl : ∀ i : K, l < hA.eigenvalues i)
    (hΦ : RCLike.re (A - l • (1 : Matrix K K ℂ))⁻¹.trace ≤ ε_l) :
    let R := hA.cfc (fun x => (x - (l + δ_l))⁻¹)
    let M := (A - l • (1 : Matrix K K ℂ))⁻¹
    let Δ := RCLike.re R.trace - RCLike.re M.trace
    (∀ i : K, l + δ_l < hA.eigenvalues i) ∧ 0 < Δ ∧
      1 / δ_l - ε_l ≤ RCLike.re (R * R).trace / Δ - RCLike.re R.trace := by
  intro R M Δ
  have hM_eq : M = hA.cfc (fun x => (x - l)⁻¹) := by
    dsimp [M]; rw [show A - l • (1 : Matrix K K ℂ) = hA.cfc (fun x => x - l) by
      rw [← hcfc_sub, hcfc_id, hcfc_const]]
    exact hcfc_inv hA fun i => (sub_pos.mpr (hl i)).ne'
  have hM_tr : RCLike.re M.trace = ∑ i : K, (hA.eigenvalues i - l)⁻¹ := by
    rw [hM_eq, hcfc_trace, RCLike.re_to_complex, Complex.ofReal_re]
  have hm_pos : ∀ i : K, 0 < (hA.eigenvalues i - l)⁻¹ := fun i => inv_pos.mpr (sub_pos.mpr (hl i))
  have hl' : ∀ i : K, l + δ_l < hA.eigenvalues i := fun i => by
    have hle_ε : (hA.eigenvalues i - l)⁻¹ ≤ ε_l :=
      (Finset.single_le_sum (fun j _ => (hm_pos j).le) (Finset.mem_univ i)).trans (hM_tr ▸ hΦ)
    have hsub := (div_lt_one (sub_pos.mpr (hl i))).mp (by
      simpa [div_eq_mul_inv] using (show δ_l * (hA.eigenvalues i - l)⁻¹ < 1 by nlinarith))
    linarith
  have hR_tr : RCLike.re R.trace = ∑ i : K, (hA.eigenvalues i - (l + δ_l))⁻¹ := by
    rw [hcfc_trace, RCLike.re_to_complex, Complex.ofReal_re]
  have hRR_tr : RCLike.re (R * R).trace = ∑ i : K, ((hA.eigenvalues i - (l + δ_l))⁻¹) ^ 2 := by
    rw [hcfc_mul, hcfc_trace, RCLike.re_to_complex, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun i _ => by ring
  let m : K → ℝ := fun i => (hA.eigenvalues i - l)⁻¹
  let r : K → ℝ := fun i => (hA.eigenvalues i - (l + δ_l))⁻¹
  have hr_pos : ∀ i : K, 0 < r i := fun i => inv_pos.mpr (sub_pos.mpr (hl' i))
  have hdiff : ∀ i : K, r i - m i = δ_l * m i * r i := fun i => by
    dsimp [m, r]; field_simp [(sub_pos.mpr (hl i)).ne', (sub_pos.mpr (hl' i)).ne']; ring
  have hΔ_eq : Δ = δ_l * ∑ i : K, m i * r i := by
    change RCLike.re R.trace - RCLike.re M.trace = _
    rw [hR_tr, hM_tr, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hdiff i, mul_assoc]
  have hΔ_pos : 0 < Δ := hΔ_eq ▸ mul_pos hδ
    (Finset.sum_pos (fun i _ => mul_pos (hm_pos i) (hr_pos i)) Finset.univ_nonempty)
  refine ⟨hl', hΔ_pos, ?_⟩
  have hcs : (∑ i : K, m i * r i) ^ 2 ≤ (∑ i : K, m i) * ∑ i : K, m i * (r i) ^ 2 := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (m i)) (fun i => Real.sqrt (m i) * r i)
    have h1 : (∑ i : K, Real.sqrt (m i) * (Real.sqrt (m i) * r i)) = ∑ i : K, m i * r i :=
      Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hm_pos i).le]
    have h2 : (∑ i : K, Real.sqrt (m i) ^ 2) = ∑ i : K, m i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hm_pos i).le
    have h3 : (∑ i : K, (Real.sqrt (m i) * r i) ^ 2) = ∑ i : K, m i * (r i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hm_pos i).le]
    simpa only [h1, h2, h3] using hcs0
  have hδsum : δ_l * ∑ i : K, m i ≤ 1 := by have : ∑ i : K, m i ≤ ε_l := hM_tr ▸ hΦ; nlinarith
  have hΔ_sq : Δ ^ 2 ≤ ∑ i : K, (r i) ^ 2 - ∑ i : K, m i * r i := by
    have h1 : Δ ^ 2 ≤ (δ_l * ∑ i : K, m i) * (δ_l * ∑ i : K, m i * (r i) ^ 2) := by
      calc Δ ^ 2 = δ_l ^ 2 * (∑ i : K, m i * r i) ^ 2 := by rw [hΔ_eq, mul_pow]
        _ ≤ δ_l ^ 2 * ((∑ i : K, m i) * ∑ i : K, m i * (r i) ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (δ_l * ∑ i : K, m i) * (δ_l * ∑ i : K, m i * (r i) ^ 2) := by ring
    have h2 : (δ_l * ∑ i : K, m i) * (δ_l * ∑ i : K, m i * (r i) ^ 2) ≤ δ_l * ∑ i : K, m i * (r i) ^ 2 := by
      have hpos : 0 ≤ δ_l * ∑ i : K, m i * (r i) ^ 2 :=
        mul_nonneg hδ.le (Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hm_pos i).le (sq_nonneg (r i)))
      nlinarith
    have h3 : δ_l * ∑ i : K, m i * (r i) ^ 2 = ∑ i : K, (r i) ^ 2 - ∑ i : K, m i * r i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linarith [congrArg (fun z => z * r i) (hdiff i)]
    linarith
  have hdiv : Δ ≤ RCLike.re (R * R).trace / Δ - 1 / δ_l := by
    have hne : ∑ i : K, m i * r i ≠ 0 :=
      (Finset.sum_pos (fun i _ => mul_pos (hm_pos i) (hr_pos i)) Finset.univ_nonempty).ne'
    have hd : Δ ≤ (∑ i : K, (r i) ^ 2 - ∑ i : K, m i * r i) / Δ :=
      (le_div_iff₀ hΔ_pos).mpr (by rw [← sq]; exact hΔ_sq)
    have hRR' : RCLike.re (R * R).trace = ∑ i : K, (r i) ^ 2 := hRR_tr
    rwa [sub_div, ← hRR', show (∑ i : K, m i * r i) / Δ = 1 / δ_l by rw [hΔ_eq]; field_simp [hδ.ne', hne]] at hd
  have hm_le : ∑ i : K, m i ≤ ε_l := hM_tr ▸ hΦ
  have hΔ_mr2 : Δ = RCLike.re R.trace - ∑ i : K, m i := by rw [← hM_tr]
  linarith

private theorem bss_upper_potential_sum [Nonempty K] {A : Matrix K K ℂ} (hA : A.IsHermitian)
    {u δ_u ε_u : ℝ} (hδ : 0 < δ_u) (hu : ∀ i : K, hA.eigenvalues i < u)
    (hΦ : RCLike.re (u • (1 : Matrix K K ℂ) - A)⁻¹.trace ≤ ε_u) :
    let R := hA.cfc (fun x => (u + δ_u - x)⁻¹)
    let M := (u • (1 : Matrix K K ℂ) - A)⁻¹
    let Δ := RCLike.re M.trace - RCLike.re R.trace
    (∀ i : K, hA.eigenvalues i < u + δ_u) ∧ 0 < Δ ∧
      RCLike.re (R * R).trace / Δ + RCLike.re R.trace ≤ 1 / δ_u + ε_u := by
  intro R M Δ
  have hu' : ∀ i : K, hA.eigenvalues i < u + δ_u := fun i => by linarith [hu i]
  have hM_eq : M = hA.cfc (fun x => (u - x)⁻¹) := by
    dsimp [M]; rw [show u • (1 : Matrix K K ℂ) - A = hA.cfc (fun x => u - x) by
      rw [← hcfc_sub, hcfc_const, hcfc_id]]
    exact hcfc_inv hA fun i => (sub_pos.mpr (hu i)).ne'
  have hM_tr : RCLike.re M.trace = ∑ i : K, (u - hA.eigenvalues i)⁻¹ := by
    rw [hM_eq, hcfc_trace, RCLike.re_to_complex, Complex.ofReal_re]
  have hR_tr : RCLike.re R.trace = ∑ i : K, (u + δ_u - hA.eigenvalues i)⁻¹ := by
    rw [hcfc_trace, RCLike.re_to_complex, Complex.ofReal_re]
  have hRR_tr : RCLike.re (R * R).trace = ∑ i : K, ((u + δ_u - hA.eigenvalues i)⁻¹) ^ 2 := by
    rw [hcfc_mul, hcfc_trace, RCLike.re_to_complex, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun i _ => by ring
  let m : K → ℝ := fun i => (u - hA.eigenvalues i)⁻¹
  let r : K → ℝ := fun i => (u + δ_u - hA.eigenvalues i)⁻¹
  have hm_pos : ∀ i : K, 0 < m i := fun i => inv_pos.mpr (sub_pos.mpr (hu i))
  have hr_pos : ∀ i : K, 0 < r i := fun i => inv_pos.mpr (sub_pos.mpr (hu' i))
  have hrm : ∀ i : K, r i ≤ m i := fun i => inv_anti₀ (sub_pos.mpr (hu i)) (by linarith)
  have hdiff : ∀ i : K, m i - r i = δ_u * m i * r i := fun i => by
    dsimp [m, r]; field_simp [(sub_pos.mpr (hu i)).ne', (sub_pos.mpr (hu' i)).ne']; ring
  have hΔ_eq : Δ = δ_u * ∑ i : K, m i * r i := by
    change RCLike.re M.trace - RCLike.re R.trace = _
    rw [hM_tr, hR_tr, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hdiff i, mul_assoc]
  have hΔ_pos : 0 < Δ := hΔ_eq ▸ mul_pos hδ
    (Finset.sum_pos (fun i _ => mul_pos (hm_pos i) (hr_pos i)) Finset.univ_nonempty)
  refine ⟨hu', hΔ_pos, ?_⟩
  have hdiv : RCLike.re (R * R).trace / Δ ≤ 1 / δ_u := by
    rw [hRR_tr, hΔ_eq]
    have hne : ∑ i : K, m i * r i ≠ 0 :=
      (Finset.sum_pos (fun i _ => mul_pos (hm_pos i) (hr_pos i)) Finset.univ_nonempty).ne'
    calc (∑ i : K, (r i) ^ 2) / (δ_u * ∑ i : K, m i * r i)
        ≤ (∑ i : K, m i * r i) / (δ_u * ∑ i : K, m i * r i) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
            (sq (r i)).symm ▸ mul_le_mul_of_nonneg_right (hrm i) (hr_pos i).le)
            (mul_nonneg hδ.le (Finset.sum_nonneg fun i _ => mul_nonneg (hm_pos i).le (hr_pos i).le))
      _ = 1 / δ_u := by field_simp [hδ.ne', hne]
  have hr_le_ε : RCLike.re R.trace ≤ ε_u := by
    rw [hR_tr]; exact (Finset.sum_le_sum fun i _ => hrm i).trans (hM_tr ▸ hΦ)
  linarith

private theorem bss_unit_sum_step [Nonempty K] {m : ℕ}
    {B : Fin m → Matrix K K ℂ} (hB_psd : ∀ e : Fin m, (B e).PosSemidef)
    (hB_sum : ∑ e : Fin m, B e = 1)
    {A : Matrix K K ℂ} (hA : A.IsHermitian)
    {l u δ_l δ_u ε_l ε_u : ℝ} (hδl : 0 < δ_l) (hδu : 0 < δ_u)
    (hδε : δ_l * ε_l < 1) (hgap : 1 / δ_u + ε_u < 1 / δ_l - ε_l)
    (hAl : (A - l • (1 : Matrix K K ℂ)).PosDef) (hAu : (u • (1 : Matrix K K ℂ) - A).PosDef)
    (hΦl : RCLike.re (A - l • (1 : Matrix K K ℂ))⁻¹.trace ≤ ε_l)
    (hΦu : RCLike.re (u • (1 : Matrix K K ℂ) - A)⁻¹.trace ≤ ε_u) :
    ∃ (e : Fin m) (t : ℝ), 0 < t ∧
      ((A + t • B e) - (l + δ_l) • (1 : Matrix K K ℂ)).PosDef ∧
      ((u + δ_u) • (1 : Matrix K K ℂ) - (A + t • B e)).PosDef ∧
      RCLike.re ((A + t • B e) - (l + δ_l) • (1 : Matrix K K ℂ))⁻¹.trace ≤ ε_l ∧
      RCLike.re ((u + δ_u) • (1 : Matrix K K ℂ) - (A + t • B e))⁻¹.trace ≤ ε_u := by
  have hl : ∀ i : K, l < hA.eigenvalues i := fun i => by
    have hpd := hAl; rw [← hcfc_id hA, ← hcfc_const hA l, hcfc_sub, hcfc_posDef_iff] at hpd
    exact sub_pos.mp (hpd i)
  have hu : ∀ i : K, hA.eigenvalues i < u := fun i => by
    have hpd := hAu; rw [← hcfc_id hA, ← hcfc_const hA u, hcfc_sub, hcfc_posDef_iff] at hpd
    exact sub_pos.mp (hpd i)
  obtain ⟨hl', hΔl_pos, hL_sum⟩ := bss_lower_potential_sum hA hδl hδε hl hΦl
  obtain ⟨hu', hΔu_pos, hU_sum⟩ := bss_upper_potential_sum hA hδu hu hΦu
  let R_l := hA.cfc (fun x => (x - (l + δ_l))⁻¹)
  let R_u := hA.cfc (fun x => (u + δ_u - x)⁻¹)
  let Δ_l := RCLike.re R_l.trace - RCLike.re (A - l • (1 : Matrix K K ℂ))⁻¹.trace
  let Δ_u := RCLike.re (u • (1 : Matrix K K ℂ) - A)⁻¹.trace - RCLike.re R_u.trace
  let L : Fin m → ℝ := fun e => RCLike.re (R_l * R_l * B e).trace / Δ_l - RCLike.re (R_l * B e).trace
  let U : Fin m → ℝ := fun e => RCLike.re (R_u * R_u * B e).trace / Δ_u + RCLike.re (R_u * B e).trace
  have hsum_L : ∑ e : Fin m, L e = RCLike.re (R_l * R_l).trace / Δ_l - RCLike.re R_l.trace := by
    simp only [L, Finset.sum_sub_distrib, ← Finset.sum_div, ← map_sum, ← Matrix.trace_sum,
      ← Matrix.mul_sum, hB_sum, Matrix.mul_one]
  have hsum_U : ∑ e : Fin m, U e = RCLike.re (R_u * R_u).trace / Δ_u + RCLike.re R_u.trace := by
    simp only [U, Finset.sum_add_distrib, ← Finset.sum_div, ← map_sum, ← Matrix.trace_sum,
      ← Matrix.mul_sum, hB_sum, Matrix.mul_one]
  have hsum_lt : ∑ e : Fin m, U e < ∑ e : Fin m, L e := by
    calc ∑ e : Fin m, U e = RCLike.re (R_u * R_u).trace / Δ_u + RCLike.re R_u.trace := hsum_U
      _ ≤ 1 / δ_u + ε_u := hU_sum
      _ < 1 / δ_l - ε_l := hgap
      _ ≤ RCLike.re (R_l * R_l).trace / Δ_l - RCLike.re R_l.trace := hL_sum
      _ = ∑ e : Fin m, L e := hsum_L.symm
  obtain ⟨e, _, he_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hRu_pd : R_u.PosDef := (hcfc_posDef_iff hA).mpr fun i => inv_pos.mpr (sub_pos.mpr (hu' i))
  have hRRu_pd : (R_u * R_u).PosDef := by
    rw [hcfc_mul, hcfc_posDef_iff]
    exact fun i => mul_pos (inv_pos.mpr (sub_pos.mpr (hu' i))) (inv_pos.mpr (sub_pos.mpr (hu' i)))
  have hθu_nn := trace_prod_posSemidef_nonneg hRu_pd.posSemidef (hB_psd e)
  have htr_uu_nn := trace_prod_posSemidef_nonneg hRRu_pd.posSemidef (hB_psd e)
  have hLe_pos : 0 < L e := lt_of_le_of_lt (add_nonneg (div_nonneg htr_uu_nn hΔu_pos.le) hθu_nn) he_lt
  let t : ℝ := (L e)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hLe_pos
  have hRl_eq : (A - (l + δ_l) • (1 : Matrix K K ℂ))⁻¹ = R_l := by
    rw [← hcfc_id hA, ← hcfc_const hA (l + δ_l), hcfc_sub]; exact hcfc_inv hA fun i => (sub_pos.mpr (hl' i)).ne'
  have hRu_eq : ((u + δ_u) • (1 : Matrix K K ℂ) - A)⁻¹ = R_u := by
    rw [← hcfc_id hA, ← hcfc_const hA (u + δ_u), hcfc_sub]; exact hcfc_inv hA fun i => (sub_pos.mpr (hu' i)).ne'
  have htθ_lt : t * RCLike.re (((u + δ_u) • (1 : Matrix K K ℂ) - A)⁻¹ * B e).trace < 1 := by
    rw [hRu_eq]
    calc t * RCLike.re (R_u * B e).trace
        < t * L e := mul_lt_mul_of_pos_left (lt_of_le_of_lt
            (le_add_of_nonneg_left (div_nonneg htr_uu_nn hΔu_pos.le)) he_lt) ht_pos
      _ = 1 := inv_mul_cancel₀ hLe_pos.ne'
  obtain ⟨hpd_l, hstep_l⟩ := bss_lower_barrier_step hA (hB_psd e) ht_pos.le hl'
  obtain ⟨hpd_u, hstep_u⟩ := bss_upper_barrier_step hA (hB_psd e) ht_pos.le hu' htθ_lt
  rw [hRl_eq] at hstep_l; rw [hRu_eq] at hstep_u
  have hEq_l : (A + t • B e) - (l + δ_l) • (1 : Matrix K K ℂ) = (A - (l + δ_l) • 1) + t • B e := by
    rw [add_sub_right_comm]
  have hEq_u : (u + δ_u) • (1 : Matrix K K ℂ) - (A + t • B e) = ((u + δ_u) • 1 - A) - t • B e := by
    rw [sub_add_eq_sub_sub]
  refine ⟨e, t, ht_pos, hEq_l ▸ hpd_l, hEq_u ▸ hpd_u, ?_, ?_⟩
  · rw [hEq_l]
    have hRl_pd : R_l.PosDef := (hcfc_posDef_iff hA).mpr fun i => inv_pos.mpr (sub_pos.mpr (hl' i))
    have h1θ : 0 < 1 + t * RCLike.re (R_l * B e).trace :=
      lt_add_of_pos_of_le zero_lt_one (mul_nonneg ht_pos.le (trace_prod_posSemidef_nonneg hRl_pd.posSemidef (hB_psd e)))
    have hgain : Δ_l ≤ t / (1 + t * RCLike.re (R_l * B e).trace) * RCLike.re (R_l * R_l * B e).trace := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1θ,
        show RCLike.re (R_l * R_l * B e).trace = Δ_l * (L e + RCLike.re (R_l * B e).trace) by
          dsimp only [L]; rw [sub_add_cancel, mul_div_cancel₀ _ hΔl_pos.ne']]
      dsimp only [t]
      rw [show (L e)⁻¹ * (Δ_l * (L e + RCLike.re (R_l * B e).trace)) =
        Δ_l * (1 + (L e)⁻¹ * RCLike.re (R_l * B e).trace) by field_simp [hLe_pos.ne']]
    have hΔ_l_val : Δ_l = RCLike.re R_l.trace - RCLike.re (A - l • (1 : Matrix K K ℂ))⁻¹.trace := rfl
    linarith [hstep_l, hgain, hΦl]
  · rw [hEq_u]
    have htθ_pos : 0 < 1 - t * RCLike.re (R_u * B e).trace := by rw [← hRu_eq]; exact sub_pos.mpr htθ_lt
    have hloss : t / (1 - t * RCLike.re (R_u * B e).trace) * RCLike.re (R_u * R_u * B e).trace ≤ Δ_u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ htθ_pos]
      have hsub_le : RCLike.re (R_u * R_u * B e).trace / Δ_u ≤ t⁻¹ - RCLike.re (R_u * B e).trace :=
        le_sub_iff_add_le.mpr (by dsimp [t]; rw [inv_inv]; exact he_lt.le)
      calc t * RCLike.re (R_u * R_u * B e).trace
          = t * (Δ_u * (RCLike.re (R_u * R_u * B e).trace / Δ_u)) := by rw [mul_div_cancel₀ _ hΔu_pos.ne']
        _ ≤ t * (Δ_u * (t⁻¹ - RCLike.re (R_u * B e).trace)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_le hΔu_pos.le) ht_pos.le
        _ = Δ_u * (1 - t * RCLike.re (R_u * B e).trace) := by
            rw [mul_left_comm, mul_sub, mul_inv_cancel₀ ht_pos.ne']
    have hΔ_u_val : Δ_u = RCLike.re (u • (1 : Matrix K K ℂ) - A)⁻¹.trace - RCLike.re R_u.trace := rfl
    linarith [hstep_u, hloss, hΦu]

private theorem bss_unit_sum_iter [Nonempty K] {m : ℕ}
    {B : Fin m → Matrix K K ℂ} (hB_psd : ∀ e : Fin m, (B e).PosSemidef)
    (hB_sum : ∑ e : Fin m, B e = 1)
    {δ_l δ_u ε_l ε_u : ℝ} (hδl : 0 < δ_l) (hδu : 0 < δ_u) (hεl : 0 < ε_l) (hεu : 0 < ε_u)
    (hδε : δ_l * ε_l < 1) (hgap : 1 / δ_u + ε_u < 1 / δ_l - ε_l) :
    ∀ T : ℕ, ∃ w : Fin m → ℝ,
      (∀ e : Fin m, 0 ≤ w e) ∧
      (Finset.univ.filter fun e : Fin m => w e ≠ 0).card ≤ T ∧
      let d : ℝ := (Fintype.card K : ℝ)
      let l_T := -d / ε_l + (T : ℝ) * δ_l
      let u_T := d / ε_u + (T : ℝ) * δ_u
      let A := ∑ e : Fin m, w e • B e
      (A - l_T • (1 : Matrix K K ℂ)).PosDef ∧
      (u_T • (1 : Matrix K K ℂ) - A).PosDef ∧
      RCLike.re (A - l_T • (1 : Matrix K K ℂ))⁻¹.trace ≤ ε_l ∧
      RCLike.re (u_T • (1 : Matrix K K ℂ) - A)⁻¹.trace ≤ ε_u := by
  intro T
  induction T with
  | zero =>
    set d : ℝ := (Fintype.card K : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    have hinv_c : ∀ c : ℝ, c ≠ 0 → ((d / c) • (1 : Matrix K K ℂ))⁻¹ = (c / d) • (1 : Matrix K K ℂ) :=
      fun c hc => Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← smul_assoc, smul_eq_mul,
          show (d / c) * (c / d) = 1 by field_simp [hd_pos.ne', hc], one_smul])
    have heq_l : (0 : Matrix K K ℂ) - (-d / ε_l) • (1 : Matrix K K ℂ) = (d / ε_l) • 1 := by
      rw [zero_sub, neg_div, neg_smul, neg_neg]
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_, ?_, ?_, ?_⟩
    · simp only [zero_smul, Finset.sum_const_zero, CharP.cast_eq_zero, zero_mul, add_zero]
      rw [heq_l]; exact posDef_real_smul_one (div_pos hd_pos hεl)
    · simp only [zero_smul, Finset.sum_const_zero, CharP.cast_eq_zero, zero_mul, add_zero, sub_zero]
      exact posDef_real_smul_one (div_pos hd_pos hεu)
    · simp only [zero_smul, Finset.sum_const_zero, CharP.cast_eq_zero, zero_mul, add_zero]
      rw [heq_l, hinv_c ε_l hεl.ne', Matrix.trace_smul, Matrix.trace_one, Complex.real_smul, RCLike.re_to_complex]
      simp [d]
    · simp only [zero_smul, Finset.sum_const_zero, CharP.cast_eq_zero, zero_mul, add_zero, sub_zero]
      rw [hinv_c ε_u hεu.ne', Matrix.trace_smul, Matrix.trace_one, Complex.real_smul, RCLike.re_to_complex]
      simp [d]
  | succ k ih =>
    obtain ⟨w, hw_nn, hw_card, hAl, hAu, hΦl, hΦu⟩ := ih
    let A := ∑ e : Fin m, w e • B e
    have hA_herm : A.IsHermitian := (Matrix.posSemidef_sum Finset.univ fun e _ =>
      (hB_psd e).smul (hw_nn e)).1
    obtain ⟨e₀, t, _, hAl', hAu', hΦl', hΦu'⟩ :=
      bss_unit_sum_step hB_psd hB_sum hA_herm hδl hδu hδε hgap hAl hAu hΦl hΦu
    let w' := Function.update w e₀ (w e₀ + t)
    have hcard : (Finset.univ.filter fun e : Fin m => w' e ≠ 0).card ≤ k + 1 := by
      have hsub : Finset.univ.filter (fun e : Fin m => w' e ≠ 0) ⊆
          insert e₀ (Finset.univ.filter fun e : Fin m => w e ≠ 0) := fun e he => by
        rcases Finset.mem_filter.mp he with ⟨_, hne⟩
        by_cases he0 : e = e₀
        · subst he0; exact Finset.mem_insert_self _ _
        · rw [show w' e = w e from Function.update_of_ne he0 (w e₀ + t) w] at hne
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hw_card 1))
    have hsum_eq : ∑ e : Fin m, w' e • B e = A + t • B e₀ := by
      simp_rw [show ∀ e, w' e • B e = w e • B e + if e = e₀ then t • B e₀ else 0 from fun e => by
        by_cases he : e = e₀ <;> simp [w', he, add_smul], Finset.sum_add_distrib]
      simp [A]
    have hl_succ : -((Fintype.card K : ℝ)) / ε_l + ((k + 1 : ℕ) : ℝ) * δ_l =
        (-((Fintype.card K : ℝ)) / ε_l + (k : ℝ) * δ_l) + δ_l := by push_cast; ring
    have hu_succ : ((Fintype.card K : ℝ)) / ε_u + ((k + 1 : ℕ) : ℝ) * δ_u =
        (((Fintype.card K : ℝ)) / ε_u + (k : ℝ) * δ_u) + δ_u := by push_cast; ring
    refine ⟨w', fun e => by
        by_cases he : e = e₀
        · simp [w', he]; linarith [hw_nn e₀]
        · simp [w', he]; exact hw_nn e,
      hcard, ?_, ?_, ?_, ?_⟩ <;> [rwa [hsum_eq, hl_succ]; rwa [hsum_eq, hu_succ];
        rwa [hsum_eq, hl_succ]; rwa [hsum_eq, hu_succ]]

end SpectralCFC

private theorem p4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  linarith

private theorem bss_deg7_pos_bound {E_max c1 c2 n3 n4 n5 c6 c7 B x : ℝ}
    (hx0 : 0 ≤ x) (hxE : x ≤ E_max)
    (hn4 : 0 ≤ n4) (hn5 : 0 ≤ n5) (hc6 : 0 ≤ c6) (hc7 : 0 ≤ c7)
    (hB0 : 0 ≤ B) (hBn3 : B ≤ n3) (h2 : B * E_max ≤ c2)
    (h1 : (n3 - B) * E_max ^ 2 + n4 * E_max ^ 3 + n5 * E_max ^ 4 ≤ c1) :
    0 ≤ c1 + c2 * x - n3 * x ^ 2 - n4 * x ^ 3 - n5 * x ^ 4 + c6 * x ^ 5 + c7 * x ^ 6 := by
  have hc2B : 0 ≤ x * (c2 - B * x) :=
    mul_nonneg hx0 (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hxE hB0).trans h2))
  have hx2 : x ^ 2 ≤ E_max ^ 2 := by nlinarith
  have hx3 : x ^ 3 ≤ E_max ^ 3 := by nlinarith
  have hx4 : x ^ 4 ≤ E_max ^ 4 := by nlinarith
  have h3 : 0 ≤ (n3 - B) * (E_max ^ 2 - x ^ 2) := mul_nonneg (sub_nonneg.mpr hBn3) (sub_nonneg.mpr hx2)
  have h4 : 0 ≤ n4 * (E_max ^ 3 - x ^ 3) := mul_nonneg hn4 (sub_nonneg.mpr hx3)
  have h5 : 0 ≤ n5 * (E_max ^ 4 - x ^ 4) := mul_nonneg hn5 (sub_nonneg.mpr hx4)
  have h67 : 0 ≤ c6 * x ^ 5 + c7 * x ^ 6 := by positivity
  linarith

private theorem bss_poly_17_8 {x : ℝ} (hx0 : 0 < x) (hxE : x ≤ 4 / 5) :
    ((17 / 8 : ℝ) + x) * (512 * (17 / 8 : ℝ) ^ 2) ≤
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) * ((17 / 8 : ℝ) - x) *
        (512 * (17 / 8 : ℝ) ^ 2 - x ^ 2) := by
  have hdiff :
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) * ((17 / 8 : ℝ) - x) *
          (512 * (17 / 8 : ℝ) ^ 2 - x ^ 2) -
        ((17 / 8 : ℝ) + x) * (512 * (17 / 8 : ℝ) ^ 2) =
      x * (289 + (1139 / 8 : ℝ) * x - (8119 / 24 : ℝ) * x ^ 2 -
        (2891 / 16 : ℝ) * x ^ 3 - (1539 / 16 : ℝ) * x ^ 4 +
        (5 / 64 : ℝ) * x ^ 5 + (1 / 24 : ℝ) * x ^ 6) := by ring
  rw [← sub_nonneg, hdiff]
  exact mul_nonneg hx0.le (bss_deg7_pos_bound (E_max := 4 / 5) (B := 100) hx0.le hxE
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private theorem bss_poly_9_4 {x : ℝ} (hx0 : 0 < x) (hxE : x ≤ 1) :
    ((9 / 4 : ℝ) + x) * (512 * (9 / 4 : ℝ) ^ 2) ≤
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) * ((9 / 4 : ℝ) - x) *
        (512 * (9 / 4 : ℝ) ^ 2 - x ^ 2) := by
  have hdiff :
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) * ((9 / 4 : ℝ) - x) *
          (512 * (9 / 4 : ℝ) ^ 2 - x ^ 2) -
        ((9 / 4 : ℝ) + x) * (512 * (9 / 4 : ℝ) ^ 2) =
      x * (648 + (1287 / 4 : ℝ) * x - (1301 / 4 : ℝ) * x ^ 2 -
        (1513 / 8 : ℝ) * x ^ 3 - (863 / 8 : ℝ) * x ^ 4 +
        (7 / 96 : ℝ) * x ^ 5 + (1 / 24 : ℝ) * x ^ 6) := by ring
  rw [← sub_nonneg, hdiff]
  exact mul_nonneg hx0.le (bss_deg7_pos_bound (E_max := 1) (B := 0) hx0.le hxE
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private theorem sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

private theorem bss_param_ratio {a ε d T_r s M δ_l δ_u ε_u l_T u_T σ : ℝ}
    (ha : 2 < a) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 0 < d) (hT : (a / ε) ^ 2 * d ≤ T_r)
    (hpoly : (a + ε) * (512 * a ^ 2) ≤
      (1 + ε + ε ^ 2 / 2 + ε ^ 3 / 6 + ε ^ 4 / 24) * (a - ε) * (512 * a ^ 2 - ε ^ 2))
    (hs : s = a / ε) (hM : M = (s - 1) * (1 - 1 / (512 * s ^ 2)) ^ 2)
    (hδl_def : δ_l = 1 / s) (hδu_def : δ_u = (s + 1) / (s * M)) (hεu_def : ε_u = M / (s + 1))
    (hlT_def : l_T = -d / 1 + T_r * δ_l) (huT_def : u_T = d / ε_u + T_r * δ_u)
    (hσ_def : σ = (Real.sqrt (l_T * u_T))⁻¹) :
    0 < M ∧ 0 < δ_l ∧ 0 < δ_u ∧ 0 < ε_u ∧ δ_l * 1 < 1 ∧ 1 / δ_u + ε_u < 1 / δ_l - 1 ∧
      0 < σ ∧ Real.exp (-ε) ≤ σ * l_T ∧ σ * u_T ≤ Real.exp ε := by
  have hs_gt2 : 2 < s := by rw [hs, lt_div_iff₀ hε0]; nlinarith only [ha, hε0, hε1]
  have hs_gt1 : 1 < s := by linarith only [hs_gt2]
  have h512_pos : 0 < 512 * s ^ 2 := by nlinarith only [hs_gt1]
  have hθ_pos : 0 < 1 - 1 / (512 * s ^ 2) := by rw [sub_pos, div_lt_one h512_pos]; nlinarith only [hs_gt1]
  have hM_pos : 0 < M := by rw [hM]; exact mul_pos (sub_pos.mpr hs_gt1) (sq_pos_of_pos hθ_pos)
  have hM_lt : M < s - 1 := by
    rw [hM]; refine mul_lt_of_lt_one_right (sub_pos.mpr hs_gt1) ?_
    have hθ_lt1 : 1 - 1 / (512 * s ^ 2) < 1 := sub_lt_self 1 (one_div_pos.mpr h512_pos)
    nlinarith only [hθ_pos, hθ_lt1]
  have hδl : 0 < δ_l := by rw [hδl_def]; exact one_div_pos.mpr (by linarith only [hs_gt1])
  have hδu : 0 < δ_u := by
    rw [hδu_def]; exact div_pos (by linarith only [hs_gt1]) (mul_pos (by linarith only [hs_gt1]) hM_pos)
  have hεu : 0 < ε_u := by rw [hεu_def]; exact div_pos hM_pos (by linarith only [hs_gt1])
  have hδε : δ_l * 1 < 1 := by rw [hδl_def, mul_one, div_lt_one (by linarith only [hs_gt1])]; exact hs_gt1
  have hgap : 1 / δ_u + ε_u < 1 / δ_l - 1 := by
    rw [show 1 / δ_u + ε_u = M by
        rw [hδu_def, hεu_def]; field_simp [(by linarith only [hs_gt1] : s + 1 ≠ 0), hM_pos.ne'],
      show 1 / δ_l - 1 = s - 1 by rw [hδl_def, one_div_one_div]]
    exact hM_lt
  set x : ℝ := T_r / (d * s)
  have hx_ge : s ≤ x := (le_div_iff₀ (mul_pos hd (by linarith only [hs_gt1]))).mpr
    (by calc s * (d * s) = (a / ε) ^ 2 * d := by rw [hs]; ring
          _ ≤ T_r := hT)
  have hx_gt1 : 1 < x := lt_of_lt_of_le hs_gt1 hx_ge
  have hx_eq : T_r = d * s * x := by dsimp [x]; field_simp [hd.ne', (by linarith only [hs_gt1] : s ≠ 0)]
  have hlT_eq : l_T = d * (x - 1) := by
    rw [hlT_def, hδl_def, hx_eq]; field_simp [hd.ne', (by linarith only [hs_gt1] : s ≠ 0)]; ring
  have huT_eq : u_T = d * (x + 1) * (s + 1) / M := by
    rw [huT_def, hεu_def, hδu_def, hx_eq]; field_simp [hd.ne', hM_pos.ne', (by linarith only [hs_gt1] : s ≠ 0)]; ring
  have hlT_pos : 0 < l_T := by rw [hlT_eq]; exact mul_pos hd (sub_pos.mpr hx_gt1)
  have huT_pos : 0 < u_T := by
    rw [huT_eq]; exact div_pos (mul_pos (mul_pos hd (by linarith only [hx_gt1])) (by linarith only [hs_gt1])) hM_pos
  have hσ_pos : 0 < σ := by rw [hσ_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hlT_pos huT_pos))
  have hmono : (x + 1) / (x - 1) ≤ (s + 1) / (s - 1) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hx_gt1) (sub_pos.mpr hs_gt1)]; nlinarith only [hx_ge]
  have hratio : u_T / l_T ≤ (Real.exp ε) ^ 2 := by
    have h1 : u_T / l_T = ((x + 1) / (x - 1)) * ((s + 1) / M) := by
      rw [huT_eq, hlT_eq]; field_simp [hd.ne', (sub_pos.mpr hx_gt1).ne', hM_pos.ne']
    have h3 : ((s + 1) / (s - 1)) * ((s + 1) / M) = (((s + 1) / (s - 1)) / (1 - 1 / (512 * s ^ 2))) ^ 2 := by
      rw [hM]; field_simp [(sub_pos.mpr hs_gt1).ne', hθ_pos.ne']
    have hae_pos : 0 < a - ε := by linarith only [ha, hε1]
    have h512a_pos : 0 < 512 * a ^ 2 - ε ^ 2 := by nlinarith only [ha, hε0, hε1]
    have h4 : ((s + 1) / (s - 1)) / (1 - 1 / (512 * s ^ 2)) =
        ((a + ε) * (512 * a ^ 2)) / ((a - ε) * (512 * a ^ 2 - ε ^ 2)) := by
      rw [hs]; field_simp [hε0.ne', hae_pos.ne', h512a_pos.ne']
    have hden_pos : 0 < (a - ε) * (512 * a ^ 2 - ε ^ 2) := mul_pos hae_pos h512a_pos
    have h6 : ((a + ε) * (512 * a ^ 2)) / ((a - ε) * (512 * a ^ 2 - ε ^ 2)) ≤ Real.exp ε :=
      ((div_le_iff₀ hden_pos).mpr (by linarith only [hpoly])).trans (p4_le_exp hε0.le)
    calc u_T / l_T = ((x + 1) / (x - 1)) * ((s + 1) / M) := h1
      _ ≤ (((s + 1) / (s - 1)) / (1 - 1 / (512 * s ^ 2))) ^ 2 :=
          (mul_le_mul_of_nonneg_right hmono (div_nonneg (by linarith only [hs_gt1]) hM_pos.le)).trans_eq h3
      _ ≤ (Real.exp ε) ^ 2 := by
          rw [h4]; exact pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith only [ha, hε0])
            (by nlinarith only [ha])) hden_pos.le) h6 2
  have hσ_sq : σ ^ 2 * (l_T * u_T) = 1 := by
    rw [hσ_def, inv_pow, Real.sq_sqrt (mul_pos hlT_pos huT_pos).le,
      inv_mul_cancel₀ (mul_pos hlT_pos huT_pos).ne']
  have hlo : Real.exp (-ε) ≤ σ * l_T := by
    have hsq : ((σ * l_T)⁻¹) ^ 2 = u_T / l_T := by
      calc ((σ * l_T)⁻¹) ^ 2 = (u_T / l_T) * (1 / (σ ^ 2 * (l_T * u_T))) := by
            field_simp [hlT_pos.ne', huT_pos.ne', hσ_pos.ne']
        _ = u_T / l_T := by rw [hσ_sq, div_one, mul_one]
    rw [Real.exp_neg, ← inv_inv (σ * l_T)]
    exact (inv_le_inv₀ (Real.exp_pos ε) (inv_pos.mpr (mul_pos hσ_pos hlT_pos))).mpr
      (sq_le_sq_nonneg (Real.exp_pos ε).le (hsq ▸ hratio))
  have hhi : σ * u_T ≤ Real.exp ε := by
    have hsq : (σ * u_T) ^ 2 = u_T / l_T := by
      calc (σ * u_T) ^ 2 = (σ ^ 2 * (l_T * u_T)) * (u_T / l_T) := by field_simp [hlT_pos.ne']
        _ = u_T / l_T := by rw [hσ_sq, one_mul]
    exact sq_le_sq_nonneg (Real.exp_pos ε).le (hsq ▸ hratio)
  exact ⟨hM_pos, hδl, hδu, hεu, hδε, hgap, hσ_pos, hlo, hhi⟩

private theorem bss_unit_sum_sparsification {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {m : ℕ} {B : Fin m → Matrix K K ℂ} (hB_psd : ∀ e : Fin m, (B e).PosSemidef)
    (hB_sum : ∑ e : Fin m, B e = 1) {a ε : ℝ} (ha : 2 < a) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hpoly : (a + ε) * (512 * a ^ 2) ≤
      (1 + ε + ε ^ 2 / 2 + ε ^ 3 / 6 + ε ^ 4 / 24) * (a - ε) * (512 * a ^ 2 - ε ^ 2)) :
    ∃ w : Fin m → ℝ, (∀ e : Fin m, 0 ≤ w e) ∧
      (Finset.univ.filter fun e : Fin m => w e ≠ 0).card ≤
        Nat.ceil (a ^ 2 * (Fintype.card K : ℝ) / ε ^ 2) ∧
      SpectralApprox ε (∑ e : Fin m, w e • B e) 1 := by
  set d : ℝ := (Fintype.card K : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set T : ℕ := Nat.ceil (a ^ 2 * d / ε ^ 2)
  have hT_ge : (a / ε) ^ 2 * d ≤ (T : ℝ) :=
    (show (a / ε) ^ 2 * d = a ^ 2 * d / ε ^ 2 by ring) ▸ Nat.le_ceil _
  set s := a / ε
  set M := (s - 1) * (1 - 1 / (512 * s ^ 2)) ^ 2
  set δ_l := 1 / s
  set δ_u := (s + 1) / (s * M)
  set ε_u := M / (s + 1)
  set l_T := -d / 1 + (T : ℝ) * δ_l
  set u_T := d / ε_u + (T : ℝ) * δ_u
  set σ := (Real.sqrt (l_T * u_T))⁻¹
  obtain ⟨_, hδl, hδu, hεu, hδε, hgap, hσ_pos, hlo_sc, hhi_sc⟩ :=
    bss_param_ratio ha hε0 hε1 hd_pos hT_ge hpoly rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨w, hw_nn, hw_card, hAl, hAu, _, _⟩ :=
    bss_unit_sum_iter hB_psd hB_sum hδl hδu zero_lt_one hεu hδε hgap T
  set A_T := ∑ e : Fin m, w e • B e
  refine ⟨fun e => σ * w e, fun e => mul_nonneg hσ_pos.le (hw_nn e), ?_, ?_⟩
  · refine (Finset.card_le_card fun e he => ?_).trans hw_card
    rcases Finset.mem_filter.mp he with ⟨_, hne⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne (by simp [h0])⟩
  rw [show (∑ e : Fin m, (σ * w e) • B e) = σ • A_T by dsimp only [A_T]; simp_rw [← smul_smul, ← Finset.smul_sum]]
  refine ⟨?_, ?_⟩
  · have h1 : (σ * l_T) • (1 : Matrix K K ℂ) ≤ σ • A_T := by
      rw [mul_smul, Matrix.le_iff, ← smul_sub]; exact hAl.posSemidef.smul hσ_pos.le
    exact ((Matrix.le_iff.mpr (by rw [← sub_smul]; exact posSemidef_real_smul_one (sub_nonneg.mpr hlo_sc))).trans h1)
  · have h1 : σ • A_T ≤ (σ * u_T) • (1 : Matrix K K ℂ) := by
      rw [mul_smul, Matrix.le_iff, ← smul_sub]; exact hAu.posSemidef.smul hσ_pos.le
    exact h1.trans (Matrix.le_iff.mpr (by rw [← sub_smul]; exact posSemidef_real_smul_one (sub_nonneg.mpr hhi_sc)))

private theorem offDiag_zero_of_diag_zero_posSemidef {K : Type*} [Fintype K] [DecidableEq K]
    {X : Matrix K K ℂ} (hX : X.PosSemidef) {i j : K} (hii : X i i = 0) : X i j = 0 := by
  by_contra hij
  by_cases heq : i = j
  · subst heq; exact hij hii
  let r : ℝ := ‖X j j‖ + 1
  let v : K → ℂ := fun k => if k = i then (-r : ℂ) else if k = j then star (X i j) else 0
  have hq : 0 ≤ RCLike.re (star v ⬝ᵥ (X *ᵥ v)) := hX.re_dotProduct_nonneg v
  have hsum_v : ∀ k : K, (∑ k' : K, X k k' * v k') = X k i * v i + X k j * v j := fun k => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ j⟩),
      Finset.sum_eq_zero (fun k' hk' => by
        simp [v, (Finset.mem_erase.mp hk').1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk').2).1]), add_zero]
  have hdot : star v ⬝ᵥ (X *ᵥ v) =
      star (v i) * (X i i * v i + X i j * v j) + star (v j) * (X j i * v i + X j j * v j) := by
    simp only [dotProduct, Matrix.mulVec, hsum_v]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ j⟩),
      Finset.sum_eq_zero (fun k hk => by
        simp [v, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]), add_zero]; rfl
  have hcomplex : star v ⬝ᵥ (X *ᵥ v) = (-2 * (r : ℂ) + X j j) * (Complex.normSq (X i j) : ℂ) := by
    rw [hdot, hii, show v i = (-r : ℂ) by simp [v], show v j = star (X i j) by simp [v, Ne.symm heq],
      (hX.1.apply j i).symm]
    have hns : X i j * star (X i j) = (Complex.normSq (X i j) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    rw [show star (-r : ℂ) = (-r : ℂ) by simp, star_star, zero_mul, zero_add]
    calc (-r : ℂ) * (X i j * star (X i j)) + X i j * (star (X i j) * (-r : ℂ) + X j j * star (X i j))
        = (-r : ℂ) * (X i j * star (X i j)) + (-r : ℂ) * (X i j * star (X i j)) +
            X j j * (X i j * star (X i j)) := by ring
      _ = (-2 * (r : ℂ) + X j j) * (Complex.normSq (X i j) : ℂ) := by rw [hns]; ring
  have hre : RCLike.re (star v ⬝ᵥ (X *ᵥ v)) = (-2 * r + (X j j).re) * Complex.normSq (X i j) := by
    rw [hcomplex, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp
  have hns_pos := Complex.normSq_pos.mpr hij
  have hj_re := Complex.re_le_norm (X j j)
  nlinarith [norm_nonneg (X j j)]

private theorem bss_psd_sum_sparsification_param {K : Type*} [Fintype K] [DecidableEq K]
    {m : ℕ} {Q : Fin m → Matrix K K ℂ} (hQ : ∀ e : Fin m, (Q e).PosSemidef)
    {a ε : ℝ} (ha : 2 < a) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hpoly : (a + ε) * (512 * a ^ 2) ≤
      (1 + ε + ε ^ 2 / 2 + ε ^ 3 / 6 + ε ^ 4 / 24) * (a - ε) * (512 * a ^ 2 - ε ^ 2)) :
    ∃ w : Fin m → ℝ, (∀ e : Fin m, 0 ≤ w e) ∧
      (Finset.univ.filter fun e : Fin m => w e ≠ 0).card ≤
        Nat.ceil (a ^ 2 * (Fintype.card K : ℝ) / ε ^ 2) ∧
      SpectralApprox ε (∑ e : Fin m, w e • Q e) (∑ e : Fin m, Q e) := by
  classical
  let S : Matrix K K ℂ := ∑ e : Fin m, Q e
  have hS : S.PosSemidef := Matrix.posSemidef_sum Finset.univ fun e _ => hQ e
  let Pos := { i : K // 0 < hS.1.eigenvalues i }
  by_cases hPos : Nonempty Pos
  · have : Nonempty Pos := hPos
    let U : Matrix K K ℂ := hS.1.eigenvectorUnitary
    have hU'U : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    have hUU' : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    have hS_diag : Uᴴ * S * U = Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hS.1.eigenvalues) := by
      conv_lhs => arg 1; arg 2; rw [hS.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
      calc Uᴴ * (U * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hS.1.eigenvalues) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hS.1.eigenvalues) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    let P : Matrix K Pos ℂ := fun k j => U k j.1 * ((Real.sqrt (hS.1.eigenvalues j.1))⁻¹ : ℝ)
    let Rlift : Matrix Pos K ℂ := fun j k => (Real.sqrt (hS.1.eigenvalues j.1) : ℝ) * star (U k j.1)
    let B : Fin m → Matrix Pos Pos ℂ := fun e => Pᴴ * Q e * P
    have hPSP : Pᴴ * S * P = 1 := by
      ext j₁ j₂
      have h1 : (Pᴴ * S * P) j₁ j₂ =
          (((Real.sqrt (hS.1.eigenvalues j₁.1))⁻¹ : ℝ) : ℂ) * (Uᴴ * S * U) j₁.1 j₂.1 *
            (((Real.sqrt (hS.1.eigenvalues j₂.1))⁻¹ : ℝ) : ℂ) := by
        calc (Pᴴ * S * P) j₁ j₂
            = ∑ l : K, (∑ k : K, star (P k j₁) * S k l) * P l j₂ := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          _ = (((Real.sqrt (hS.1.eigenvalues j₁.1))⁻¹ : ℝ) : ℂ) * (Uᴴ * S * U) j₁.1 j₂.1 *
                (((Real.sqrt (hS.1.eigenvalues j₂.1))⁻¹ : ℝ) : ℂ) := by
                simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
                  star_mul, Complex.star_def, Complex.conj_ofReal]
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
                simp only [← Complex.star_def]; ring
      rw [h1, hS_diag]
      by_cases hj : j₁ = j₂
      · subst hj; have hpos := j₁.2
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.one_apply_eq]
        change Complex.ofReal ((Real.sqrt (hS.1.eigenvalues j₁.1))⁻¹) *
            Complex.ofReal (hS.1.eigenvalues j₁.1) *
            Complex.ofReal ((Real.sqrt (hS.1.eigenvalues j₁.1))⁻¹) = Complex.ofReal 1
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
        field_simp [(Real.sqrt_pos.mpr hpos).ne']; exact (Real.sq_sqrt hpos.le).symm
      · simp [Matrix.diagonal_apply_ne _ (fun h => hj (Subtype.ext h)), hj]
    obtain ⟨w, hw_nn, hw_card, hB_approx⟩ := bss_unit_sum_sparsification
      (fun e => (hQ e).conjTranspose_mul_mul_same P)
      (by simp only [← Matrix.mul_sum, ← Matrix.sum_mul]; exact hPSP) ha hε0 hε1 hpoly
    let diagPos : Matrix K K ℂ :=
      Matrix.diagonal fun i : K => if 0 < hS.1.eigenvalues i then (1 : ℂ) else 0
    let projPos : Matrix K K ℂ := U * diagPos * Uᴴ
    have hPR : P * Rlift = projPos := by
      ext k₁ k₂
      have hLHS : (P * Rlift) k₁ k₂ = ∑ j : Pos, U k₁ j.1 * star (U k₂ j.1) := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_; dsimp [P, Rlift]
        have hne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr j.2).ne'
        rw [Complex.ofReal_inv, ← Complex.star_def]
        calc _ = (U k₁ j.1 * star (U k₂ j.1)) *
                (((Real.sqrt (hS.1.eigenvalues j.1) : ℂ)⁻¹) * (Real.sqrt (hS.1.eigenvalues j.1) : ℂ)) := by ring
          _ = U k₁ j.1 * star (U k₂ j.1) := by rw [inv_mul_cancel₀ hne, mul_one]
      have hRHS : projPos k₁ k₂ = ∑ i : K, (if 0 < hS.1.eigenvalues i then U k₁ i * star (U k₂ i) else 0) := by
        dsimp [projPos, diagPos]; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
        simp only [Matrix.conjTranspose_apply]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hLHS, hRHS, ← Finset.sum_filter (p := fun i => 0 < hS.1.eigenvalues i)]
      exact Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hRP : Rliftᴴ * Pᴴ = projPos := by
      have hdH : diagPosᴴ = diagPos := by
        ext i j; by_cases hij : i = j
        · subst hij; simp only [diagPos, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
        · simp [diagPos, hij, Ne.symm hij]
      have hH : projPosᴴ = projPos := by
        dsimp [projPos]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hdH]
      rw [← Matrix.conjTranspose_mul P Rlift, hPR, hH]
    have hproj_eq : ∀ X : Matrix K K ℂ, X.PosSemidef → X ≤ S → Rliftᴴ * (Pᴴ * X * P) * Rlift = X := by
      intro X hX hXS
      rw [show Rliftᴴ * (Pᴴ * X * P) * Rlift = projPos * X * projPos by
        calc Rliftᴴ * (Pᴴ * X * P) * Rlift = (Rliftᴴ * Pᴴ) * X * (P * Rlift) := by simp only [Matrix.mul_assoc]
          _ = projPos * X * projPos := by rw [hRP, hPR]]
      let Xtilde := Uᴴ * X * U
      have hXt_psd := hX.conjTranspose_mul_mul_same U
      have hXt_le := conjTranspose_mul_le_conjTranspose_mul U hXS
      have hXt_zero : ∀ i j : K, (hS.1.eigenvalues i ≤ 0 ∨ hS.1.eigenvalues j ≤ 0) → Xtilde i j = 0 := by
        have hii_0 : ∀ k : K, hS.1.eigenvalues k ≤ 0 → Xtilde k k = 0 := fun k hk => by
          have hk0 := le_antisymm hk (hS.eigenvalues_nonneg k)
          have hdq : ∀ M : Matrix K K ℂ, star (Pi.single k (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single k 1) = M k k := fun M => by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          have h1 := hdq Xtilde ▸ hXt_psd.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ))
          have h2 : Xtilde k k ≤ 0 := by
            have hle := (Matrix.le_iff.mp hXt_le).dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ))
            have hs : star (Pi.single k (1 : ℂ)) ⬝ᵥ ((Uᴴ * S * U) *ᵥ Pi.single k 1) = 0 := by
              rw [hdq, hS_diag]; simp [hk0]
            rw [Matrix.sub_mulVec, dotProduct_sub, hs, hdq, zero_sub, neg_nonneg] at hle; exact hle
          exact le_antisymm h2 h1
        intro i j hij; rcases hij with hi | hj
        · exact offDiag_zero_of_diag_zero_posSemidef hXt_psd (hii_0 i hi)
        · have hH := hXt_psd.1.apply i j
          rw [offDiag_zero_of_diag_zero_posSemidef hXt_psd (hii_0 j hj), star_zero] at hH; exact hH.symm
      have hUPU : Uᴴ * projPos * U = diagPos := by
        calc Uᴴ * (U * diagPos * Uᴴ) * U = (Uᴴ * U) * diagPos * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = diagPos := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
      have hconj_Xt : (Uᴴ * projPos * U) * Xtilde * (Uᴴ * projPos * U) = Xtilde := by
        rw [hUPU]; ext i j; simp only [diagPos, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hi : 0 < hS.1.eigenvalues i <;> by_cases hj : 0 < hS.1.eigenvalues j
        · simp [hi, hj]
        · simp only [hi, hj, ↓reduceIte, mul_zero]; exact (hXt_zero i j (Or.inr (not_lt.mp hj))).symm
        · simp only [hi, hj, ↓reduceIte, zero_mul]; exact (hXt_zero i j (Or.inl (not_lt.mp hi))).symm
        · simp only [hi, hj, ↓reduceIte, zero_mul]; exact (hXt_zero i j (Or.inl (not_lt.mp hi))).symm
      calc projPos * X * projPos
          = U * ((Uᴴ * projPos * U) * Xtilde * (Uᴴ * projPos * U)) * Uᴴ := by
            dsimp [Xtilde]
            calc projPos * X * projPos = (U * Uᴴ) * projPos * (U * Uᴴ) * X * (U * Uᴴ) * projPos * (U * Uᴴ) := by
                  simp only [hUU', Matrix.one_mul, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = X := by
            rw [hconj_Xt]; dsimp [Xtilde]
            calc U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
              _ = X := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
    have hS_lift : Rliftᴴ * (1 : Matrix Pos Pos ℂ) * Rlift = S := by rw [← hPSP]; exact hproj_eq S hS le_rfl
    have hQ_lift : Rliftᴴ * (∑ e : Fin m, w e • B e) * Rlift = ∑ e : Fin m, w e • Q e := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [B]; rw [hproj_eq (Q e) (hQ e) (Matrix.le_iff.mpr (by
        rw [show S - Q e = ∑ e' ∈ Finset.univ.erase e, Q e' by
          dsimp [S]; rw [← Finset.add_sum_erase Finset.univ Q (Finset.mem_univ e), add_sub_cancel_left]]
        exact Matrix.posSemidef_sum _ fun e' _ => hQ e'))]
    refine ⟨w, hw_nn, hw_card.trans (Nat.ceil_mono (by gcongr; exact Fintype.card_subtype_le _)), ?_⟩
    constructor
    · have hc := conjTranspose_mul_le_conjTranspose_mul Rlift hB_approx.1
      rwa [Matrix.mul_smul, Matrix.smul_mul, hS_lift, hQ_lift] at hc
    · have hc := conjTranspose_mul_le_conjTranspose_mul Rlift hB_approx.2
      rwa [Matrix.mul_smul, Matrix.smul_mul, hS_lift, hQ_lift] at hc
  · have hS0 : S = 0 := by
      rw [hS.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
      have hd0 : Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hS.1.eigenvalues) = 0 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [le_antisymm (not_lt.mp fun h => hPos ⟨⟨i, h⟩⟩) (hS.eigenvalues_nonneg i)]
        · simp [hij]
      rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
    simp only [zero_smul, Finset.sum_const_zero]
    rw [show (∑ e : Fin m, Q e) = 0 from hS0]
    exact spectralApprox_refl hε0.le Matrix.PosSemidef.zero

/-- **Rank-Agnostic BSS PSD-Sum Sparsification (`KLPSS '16` / `[dCSHS11]`, `0 < ε ≤ 4 / 5`):**
Every finite sum of Hermitian PSD matrices `S = ∑ e, Q e` on an `N`-dimensional space admits
nonnegative weights `w` supported on at most `⌈(17 / 8)^2 * N / ε^2⌉` terms such that
`SpectralApprox ε (∑ e, w e • Q e) S`. -/
theorem bss_psd_sum_sparsification {K : Type*} [Fintype K] [DecidableEq K]
    {m : ℕ} {Q : Fin m → Matrix K K ℂ} (hQ : ∀ e : Fin m, (Q e).PosSemidef)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 4 / 5) :
    ∃ w : Fin m → ℝ, (∀ e : Fin m, 0 ≤ w e) ∧
      (Finset.univ.filter fun e : Fin m => w e ≠ 0).card ≤
        Nat.ceil ((17 / 8 : ℝ) ^ 2 * (Fintype.card K : ℝ) / ε ^ 2) ∧
      SpectralApprox ε (∑ e : Fin m, w e • Q e) (∑ e : Fin m, Q e) :=
  bss_psd_sum_sparsification_param hQ (by norm_num) hε0 (by linarith) (bss_poly_17_8 hε0 hε)

private theorem bdd_sparsify_of_param {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M)
    {a L_coeff E_max ε : ℝ} (ha : 2 < a) (hE : E_max ≤ 1) (hε0 : 0 < ε) (hεE : ε ≤ E_max)
    (hLpos : 0 < L_coeff)
    (hL_bound : E_max ^ 2 + 2 * a ^ 2 + 2 * E_max ^ 4 / L_coeff ≤ L_coeff)
    (hpoly : (a + ε) * (512 * a ^ 2) ≤
      (1 + ε + ε ^ 2 / 2 + ε ^ 3 / 6 + ε ^ 4 / 24) * (a - ε) * (512 * a ^ 2 - ε ^ 2)) :
    ∃ M_tilde : Matrix (V × Fin r) (V × Fin r) ℂ,
      IsBDD M_tilde ∧ SpectralApprox ε M_tilde M ∧
        (nonzeroBlocks M_tilde : ℝ) ≤
          L_coeff * (Fintype.card V : ℝ) * (r : ℝ) / ε ^ 2 := by
  let n : ℕ := Fintype.card V
  by_cases hr0 : r = 0
  · subst hr0; refine ⟨M, hM, spectralApprox_refl hε0.le hM.posSemidef, ?_⟩
    simp [show nonzeroBlocks M = 0 from Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h =>
      h (by ext ⟨a, ha0⟩; exact Fin.elim0 ⟨a, ha0⟩))]
  by_cases hn0 : n = 0
  · have hV := Fintype.card_eq_zero_iff.mp hn0
    refine ⟨M, hM, spectralApprox_refl hε0.le hM.posSemidef, ?_⟩
    simp [show nonzeroBlocks M = 0 from Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ =>
      False.elim (hV.false p.1))]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  have hr_ge1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hr0)
  by_cases hsmall : (n : ℝ) ≤ L_coeff * (r : ℝ) / ε ^ 2
  · refine ⟨M, hM, spectralApprox_refl hε0.le hM.posSemidef, ?_⟩
    have hsq : (nonzeroBlocks M : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast nonzeroBlocks_le_sq M
    calc (nonzeroBlocks M : ℝ) ≤ (n : ℝ) * (n : ℝ) := by linarith [sq (n : ℝ)]
      _ ≤ L_coeff * (n : ℝ) * (r : ℝ) / ε ^ 2 := by
        calc (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * (L_coeff * (r : ℝ) / ε ^ 2) := mul_le_mul_of_nonneg_left hsmall hn_pos.le
          _ = _ := by ring
  push Not at hsmall
  obtain ⟨E, _, _, X, endpt, A, _, hX_diag, hX_psd, hE_prop, hM_eq, _⟩ := isBDD_unitary_transfer_decomp hM
  let eE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let Q : Fin (Fintype.card E) → Matrix (V × Fin r) (V × Fin r) ℂ := fun k => A (eE.symm k)
  obtain ⟨w, hw_nn, hw_card, hS_approx⟩ :=
    bss_psd_sum_sparsification_param (fun k => (hE_prop (eE.symm k)).2.1) ha hε0 (hεE.trans hE) hpoly
  let S_spar := ∑ k, w k • Q k
  let M_tilde := X + S_spar
  have hM_tilde_bdd : IsBDD M_tilde := isBDD_add (isBDD_of_isBlockDiag_posSemidef hX_diag hX_psd)
    (isBDD_sum Finset.univ _ fun k _ => isBDD_smul_nonneg (hw_nn k) (hE_prop (eE.symm k)).2.2.1)
  have hM_tilde_approx : SpectralApprox ε M_tilde M := by
    rw [show M = X + ∑ k, Q k by rw [hM_eq, Fintype.sum_equiv eE.symm Q A fun _ => rfl]]
    exact spectralApprox_add (spectralApprox_refl hε0.le hX_psd) hS_approx
  have hoff_card : offDiagNonzeroBlocks M_tilde ≤ 2 * (Finset.univ.filter fun k => w k ≠ 0).card := by
    let supp := Finset.univ.filter fun k : Fin (Fintype.card E) => w k ≠ 0
    have hsub : (Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ block M_tilde p.1 p.2 ≠ 0) ⊆
        supp.biUnion fun k => {endpt (eE.symm k), ((endpt (eE.symm k)).2, (endpt (eE.symm k)).1)} := by
      intro p hp; rcases Finset.mem_filter.mp hp with ⟨_, hp_ne, hp_nz⟩
      have hS_nz : block S_spar p.1 p.2 ≠ 0 := by simpa [M_tilde, hX_diag p.1 p.2 hp_ne] using hp_nz
      obtain ⟨k, hk⟩ : ∃ k, block (w k • Q k) p.1 p.2 ≠ 0 := by
        by_contra hall; push Not at hall; apply hS_nz; ext a b
        simp only [S_spar, block, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
        exact Finset.sum_eq_zero fun k _ => by simpa [block, Complex.real_smul] using congrFun (congrFun (hall k) a) b
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hk (by simp [h0])⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (hE_prop (eE.symm k)).2.2.2.2 p.1 p.2 hp_ne
          (fun h0 => hk (by change block (Q k) p.1 p.2 = 0 at h0; simp [h0])) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact Or.inl (Prod.ext h1 h2); exact Or.inr (Prod.ext h1 h2)]
    exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum fun _ _ => Finset.card_le_two).trans_eq (by dsimp [supp]; simp [Finset.sum_const, mul_comm])))
  have hnb_le : nonzeroBlocks M_tilde ≤ n + 2 * (Finset.univ.filter fun k => w k ≠ 0).card := by
    refine (Finset.card_le_card (t := (Finset.univ.image fun v : V => (v, v)) ∪
        (Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ block M_tilde p.1 p.2 ≠ 0)) fun p hp => ?_).trans
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add_right Finset.card_image_le _).trans
        (Nat.add_le_add_left hoff_card _)))
    by_cases heq : p.1 = p.2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl heq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq, (Finset.mem_filter.mp hp).2⟩)
  have hceil_r : ((Finset.univ.filter fun k => w k ≠ 0).card : ℝ) ≤ a ^ 2 * (n : ℝ) * (r : ℝ) / ε ^ 2 + 1 := by
    have h1 : ((Finset.univ.filter fun k => w k ≠ 0).card : ℝ) ≤
        (Nat.ceil (a ^ 2 * (Fintype.card (V × Fin r) : ℝ) / ε ^ 2) : ℝ) := by exact_mod_cast hw_card
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a ^ 2 * (Fintype.card (V × Fin r) : ℝ) / ε ^ 2)
    rw [show (Fintype.card (V × Fin r) : ℝ) = (n : ℝ) * (r : ℝ) by simp [n, Fintype.card_prod], ← mul_assoc] at h1 h2
    linarith
  have hε_sq_le : ε ^ 2 ≤ E_max ^ 2 := by nlinarith
  have h1_bound : (1 : ℝ) ≤ E_max ^ 4 * (n : ℝ) * (r : ℝ) / (L_coeff * ε ^ 2) := by
    have hmul : L_coeff < (n : ℝ) * ε ^ 2 / (r : ℝ) :=
      (lt_div_iff₀ hr_pos).mpr (by have := (div_lt_iff₀ (sq_pos_of_pos hε0)).mp hsmall; linarith)
    have hmul2 : 1 ≤ (n : ℝ) * ε ^ 2 / (L_coeff * (r : ℝ)) :=
      (one_le_div (mul_pos hLpos hr_pos)).mpr ((lt_div_iff₀ hr_pos).mp hmul).le
    have hε4 : ε ^ 4 ≤ E_max ^ 4 := by nlinarith
    have h1r : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    calc (1 : ℝ) ≤ (n : ℝ) * ε ^ 2 / (L_coeff * (r : ℝ)) := hmul2
      _ = ε ^ 4 * (n : ℝ) * 1 / (L_coeff * ε ^ 2 * (r : ℝ)) := by field_simp [hLpos.ne', hr_pos.ne', hε0.ne']
      _ ≤ E_max ^ 4 * (n : ℝ) * (r : ℝ) ^ 2 / (L_coeff * ε ^ 2 * (r : ℝ)) := by gcongr
      _ = E_max ^ 4 * (n : ℝ) * (r : ℝ) / (L_coeff * ε ^ 2) := by field_simp [hLpos.ne', hr_pos.ne', hε0.ne']
  have hn_bound : (n : ℝ) ≤ E_max ^ 2 * (n : ℝ) * (r : ℝ) / ε ^ 2 := by
    calc (n : ℝ) = ε ^ 2 * (n : ℝ) * 1 / ε ^ 2 := by field_simp [hε0.ne']
      _ ≤ E_max ^ 2 * (n : ℝ) * (r : ℝ) / ε ^ 2 := by gcongr
  have htotal : (nonzeroBlocks M_tilde : ℝ) ≤ L_coeff * (n : ℝ) * (r : ℝ) / ε ^ 2 := by
    have hnb_r : (nonzeroBlocks M_tilde : ℝ) ≤ (n : ℝ) + 2 * ((Finset.univ.filter fun k => w k ≠ 0).card : ℝ) := by
      exact_mod_cast hnb_le
    have h2_b : (2 : ℝ) ≤ (2 * E_max ^ 4 / L_coeff) * (n : ℝ) * (r : ℝ) / ε ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1_bound zero_le_two
      linarith [show 2 * (E_max ^ 4 * (n : ℝ) * (r : ℝ) / (L_coeff * ε ^ 2)) =
        (2 * E_max ^ 4 / L_coeff) * (n : ℝ) * (r : ℝ) / ε ^ 2 by ring]
    calc (nonzeroBlocks M_tilde : ℝ) ≤ (n : ℝ) + 2 * a ^ 2 * (n : ℝ) * (r : ℝ) / ε ^ 2 + 2 := by
          linarith [hnb_r, hceil_r, show 2 * (a ^ 2 * (n : ℝ) * (r : ℝ) / ε ^ 2 + 1) =
            2 * a ^ 2 * (n : ℝ) * (r : ℝ) / ε ^ 2 + 2 by ring]
      _ ≤ (E_max ^ 2 + 2 * a ^ 2 + 2 * E_max ^ 4 / L_coeff) * (n : ℝ) * (r : ℝ) / ε ^ 2 := by
          linarith [hn_bound, h2_b, show (E_max ^ 2 + 2 * a ^ 2 + 2 * E_max ^ 4 / L_coeff) * (n : ℝ) * (r : ℝ) / ε ^ 2 =
            E_max ^ 2 * (n : ℝ) * (r : ℝ) / ε ^ 2 + 2 * a ^ 2 * (n : ℝ) * (r : ℝ) / ε ^ 2 +
              (2 * E_max ^ 4 / L_coeff) * (n : ℝ) * (r : ℝ) / ε ^ 2 by ring]
      _ ≤ L_coeff * (n : ℝ) * (r : ℝ) / ε ^ 2 := by gcongr
  exact ⟨M_tilde, hM_tilde_bdd, hM_tilde_approx, htotal⟩

/-- **Deterministic `bDD` Spectral Sparsification (`KLPSS '16`, Theorem 3.1, `0 < ε ≤ 4 / 5`):**
Every `bDD` matrix `M` with `n` block rows/columns of block size `r` can be spectrally
`ε`-approximated (`SpectralApprox ε M_tilde M`) by a `bDD` matrix `M_tilde` having at most
`10 * n * r / ε^2` nonzero `r × r` blocks. -/
theorem bdd_spectral_sparsification {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 4 / 5) :
    ∃ M_tilde : Matrix (V × Fin r) (V × Fin r) ℂ,
      IsBDD M_tilde ∧ SpectralApprox ε M_tilde M ∧
        (nonzeroBlocks M_tilde : ℝ) ≤
          10 * (Fintype.card V : ℝ) * (r : ℝ) / ε ^ 2 :=
  bdd_sparsify_of_param hM (a := 17 / 8) (L_coeff := 10) (E_max := 4 / 5)
    (by norm_num) (by norm_num) hε0 hε (by norm_num) (by norm_num) (bss_poly_17_8 hε0 hε)

/-- **Deterministic `bDD` Spectral Sparsification over `(0, 1]` (`KLPSS '16`, Theorem 3.1):**
Extends `bdd_spectral_sparsification` to the full unit interval `0 < ε ≤ 1` with explicit block
bound `12 * n * r / ε^2`. -/
theorem bdd_spectral_sparsification_unit {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) :
    ∃ M_tilde : Matrix (V × Fin r) (V × Fin r) ℂ,
      IsBDD M_tilde ∧ SpectralApprox ε M_tilde M ∧
        (nonzeroBlocks M_tilde : ℝ) ≤
          12 * (Fintype.card V : ℝ) * (r : ℝ) / ε ^ 2 :=
  bdd_sparsify_of_param hM (a := 9 / 4) (L_coeff := 12) (E_max := 1)
    (by norm_num) (by norm_num) hε0 hε (by norm_num) (by norm_num) (bss_poly_9_4 hε0 hε)

end BDDSpectralSparsification

end PNP.KLPSS16ConnectionLaplacianBDDCore

