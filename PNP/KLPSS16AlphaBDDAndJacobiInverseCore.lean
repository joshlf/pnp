/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KLPSS16ConnectionLaplacianBDDCore

/-!
# `α-bDD` Matrices, Large `α-bDD` Subsets, Odd-`k` Jacobi Inverse, and Schur Squaring (`KLPSS '16`)

This module formalizes the `α`-strongly block diagonally dominant (`α-bDD`) subset selection,
Jacobi polynomial approximate inverse, and block-elimination squaring machinery of Kyng, Lee,
Peng, Sachdeva, and Spielman (*STOC* '16, `doi:10.1145/2897518.2897640`, Sections 3.1–3.2 and
Appendices D, E, G.1):

1. **`α`-Strongly Block Diagonally Dominant (`α-bDD`) Matrices (`Definition 3.4`, `Lemma D.1`):**
   - Defines `IsAlphaBDD α M` (`M.IsHermitian` and
     `((1 + α) * ∑ j ≠ i, ‖block M i j‖) • 1 ≤ block M i i` in `MatrixOrder`).
   - Proves exact `0-bDD ↔ IsBDD` equivalence (`alphaBDD_zero_iff`), `bDD` & PSD inheritance for
     `α ≥ 0`, parameter monotonicity (`isAlphaBDD_mono`), principal-submatrix closure
     (`isAlphaBDD_submatrix`), and the subset-domination criterion `isAlphaBDD_of_row_domination`
     (`Lemma D.1`).
2. **Large `α-bDD` & Bounded-Degree `α-bDD` Subsets (`Lemma 3.5`, `Lemma 3.8`):**
   - Proves deterministically via finite uniform `Fin ⌈3 * (1 + α)⌉`-coloring counting and Markov's
     inequality over block rows that every `bDD` matrix `M` over `n` vertices and every `α ≥ 0`
     admits a subset `F` of size `|F| ≥ n / (8 * (1 + α))` whose principal submatrix `M[F, F]` is
     `α-bDD` (`bdd_alphaBDD_subset_exists`, `Lemma 3.5`).
   - Filters high-degree vertices before applying `bdd_alphaBDD_subset_exists` to obtain a bounded-
     degree `α-bDD` subset `F` of size `|F| ≥ n / (16 * (1 + α))` with every row in `F` having at
     most `2 * offDiagNonzeroBlocks M / n` nonzero off-diagonal blocks (`bdd_bounded_degree_alphaBDD_subset`,
     `Lemma 3.8`).
3. **Block-Diagonal Splitting & Odd-`k` Jacobi Polynomial Sandwich (`Lemma 3.6`, `Lemma E.1`,
   `Theorem 3.7`):**
   - Proves `alphaBDD_splitting` (`Lemma 3.6`): every `α-bDD` matrix (`α > 0`) decomposes as
     `M = X + L` with block-diagonal `X`, `bDD` PSD `L`, `0 ≤ L ≤ (2 / α) • X`, `X.PosDef` when
     `M.PosDef`, and `SpectralApprox (1 / 2) X M` for `α ≥ 4` (using `isBDD_sign_flip`).
   - Defines the truncated Neumann / Jacobi polynomial operator
     `jacobiPolyOp X L k := X⁻¹ * ∑ j ∈ range (k + 1), (-L * X⁻¹)^j` and proves the **odd-`k`
     Jacobi sandwich (`odd_jacobi_sandwich`, `Lemma E.1`)**: for `0 ≤ L ≤ β • X` (`0 ≤ β < 1`) and
     `Odd k`, `jacobiPolyOp X L k` is Hermitian positive definite and satisfies
     `X + L ≤ (jacobiPolyOp X L k)⁻¹ ≤ X + (1 + β^k * (1 + β) / (1 - β^(k + 1))) • L`.
   - Instantiates `k = 2 * Nat.clog 2 (Nat.ceil (3 / ε)) + 1` (`O(log(1 / ε))`) to prove
     `jacobi_alphaBDD_theorem` (`Theorem 3.7`): `0 ≤ Z⁻¹ - M[F, F] ≤ ε • Sc(M, C)`.
4. **Block-Elimination Squaring Identity & `α`-Amplification (`Lemma G.8`, Eq. (10)):**
   - Proves the matrix algebraic identity `(D - A)⁻¹ = (1/2) • (D⁻¹ + (1 + D⁻¹A)(D - AD⁻¹A)⁻¹(1 + AD⁻¹))`
     (`matrix_sub_inv_square_identity`), exact Schur-complement preservation for Eq. (10)'s squared
     block matrix `schurSquareMatrix` (`schurSquare_block_identity`, `Lemma G.8`), and `bDD` strength
     amplification `IsAlphaBDD α (D - A) → IsAlphaBDD ((α + 1)^2 - 1) (D - A * D⁻¹ * A)`
     (`schurSquare_alphaBDD_amplification`).
-/

set_option autoImplicit false

namespace PNP.KLPSS16AlphaBDDAndJacobiInverseCore

open scoped BigOperators InnerProductSpace Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open ComplexOrder Matrix Unitary WithLp
open PNP.KLPSS16ConnectionLaplacianBDDCore

/-! ## Local Continuous Functional Calculus Helpers -/

section LocalCFC

variable {K : Type*} [Fintype K] [DecidableEq K]

private theorem lcfc_isHermitian {A : Matrix K K ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    show (star (hA.eigenvectorUnitary : Matrix K K ℂ))ᴴ = hA.eigenvectorUnitary by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose],
    show (hA.eigenvectorUnitary : Matrix K K ℂ)ᴴ = star (hA.eigenvectorUnitary : Matrix K K ℂ) from
      (Matrix.star_eq_conjTranspose _).symm, Matrix.diagonal_conjTranspose]
  congr 2; congr 1; ext i; simp

private theorem lcfc_congr {A : Matrix K K ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i : K, f (hA.eigenvalues i) = g (hA.eigenvalues i)) : hA.cfc f = hA.cfc g := by
  simp only [Matrix.IsHermitian.cfc]; congr 2; ext i; simp [h i]

private theorem lcfc_add {A : Matrix K K ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f + hA.cfc g = hA.cfc (fun x => f x + g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_add, Matrix.diagonal_add]; congr 2; ext i; simp

private theorem lcfc_sub {A : Matrix K K ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f - hA.cfc g = hA.cfc (fun x => f x - g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_sub, Matrix.diagonal_sub]; congr 2; ext i; simp

private theorem lcfc_mul {A : Matrix K K ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]; congr 2; ext i; simp

private theorem lcfc_smul {A : Matrix K K ℂ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    c • hA.cfc f = hA.cfc (fun x => c * f x) := by
  rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]

private theorem lcfc_const {A : Matrix K K ℂ} (hA : A.IsHermitian) (c : ℝ) :
    hA.cfc (fun _ => c) = c • (1 : Matrix K K ℂ) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    show Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ (fun _ => c) ∘ hA.eigenvalues) =
        c • (1 : Matrix K K ℂ) by ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul],
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self]

private theorem lcfc_one {A : Matrix K K ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun _ => 1) = (1 : Matrix K K ℂ) := by rw [lcfc_const, one_smul]

private theorem lcfc_id {A : Matrix K K ℂ} (hA : A.IsHermitian) : hA.cfc (fun x : ℝ => x) = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

private theorem lcfc_pow {A : Matrix K K ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∀ k : ℕ, (hA.cfc f) ^ k = hA.cfc (fun x => f x ^ k)
  | 0 => by rw [pow_zero]; exact (lcfc_one hA).symm
  | k + 1 => by
      rw [pow_succ, lcfc_pow hA f k, lcfc_mul]
      exact lcfc_congr hA (g := fun x => f x ^ (k + 1)) fun _ => (pow_succ _ _).symm

private theorem lcfc_sum_range {A : Matrix K K ℂ} (hA : A.IsHermitian) (f : ℕ → ℝ → ℝ) :
    ∀ n : ℕ, (∑ j ∈ Finset.range n, hA.cfc (f j)) = hA.cfc (fun x => ∑ j ∈ Finset.range n, f j x)
  | 0 => by simp [show hA.cfc (fun _ => (0 : ℝ)) = 0 by rw [lcfc_const, zero_smul]]
  | n + 1 => by
      rw [Finset.sum_range_succ, lcfc_sum_range hA f n, lcfc_add]
      refine lcfc_congr hA fun i => by rw [Finset.sum_range_succ]

private theorem lcfc_posSemidef_iff {A : Matrix K K ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} :
    (hA.cfc f).PosSemidef ↔ ∀ i : K, 0 ≤ f (hA.eigenvalues i) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posSemidef_diagonal_iff]
  simp [Complex.nonneg_iff]

private theorem lcfc_posDef_iff {A : Matrix K K ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} :
    (hA.cfc f).PosDef ↔ ∀ i : K, 0 < f (hA.eigenvalues i) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posDef_diagonal_iff]
  simp [Complex.pos_iff]

private theorem lcfc_le_iff {A : Matrix K K ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ} :
    hA.cfc f ≤ hA.cfc g ↔ ∀ i : K, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i) := by
  rw [Matrix.le_iff, lcfc_sub, lcfc_posSemidef_iff]; simp_rw [sub_nonneg]

private theorem lcfc_inv {A : Matrix K K ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : K, f (hA.eigenvalues i) ≠ 0) : (hA.cfc f)⁻¹ = hA.cfc (fun x => (f x)⁻¹) :=
  Matrix.inv_eq_right_inv (by rw [lcfc_mul, lcfc_congr hA (g := fun _ => 1) fun i => mul_inv_cancel₀ (hf i), lcfc_one])

private theorem le_smul_one_eigenvalues_le {X : Matrix K K ℂ} (hX : X.IsHermitian) {c : ℝ}
    (hle : X ≤ c • (1 : Matrix K K ℂ)) (i : K) : hX.eigenvalues i ≤ c := by
  rw [← lcfc_id hX, ← lcfc_const hX c, lcfc_le_iff] at hle; exact hle i

private theorem lcfc_posDef_sqrt_pair {X : Matrix K K ℂ} (hX : X.PosDef) :
    ∃ X_half X_negHalf : Matrix K K ℂ,
      X_half.IsHermitian ∧ X_negHalf.IsHermitian ∧
      X_half * X_half = X ∧ X_negHalf * X_half = 1 ∧
      X_half * X_negHalf = 1 ∧ X_negHalf * X_negHalf = X⁻¹ := by
  have hX_pos : ∀ i : K, 0 < hX.1.eigenvalues i :=
    (lcfc_posDef_iff hX.1).mp (by rw [lcfc_id hX.1]; exact hX)
  refine ⟨hX.1.cfc Real.sqrt, hX.1.cfc (fun x => (Real.sqrt x)⁻¹),
    lcfc_isHermitian hX.1 _, lcfc_isHermitian hX.1 _, ?_, ?_, ?_, ?_⟩
  · rw [lcfc_mul, lcfc_congr hX.1 (g := fun x => x) fun i => Real.mul_self_sqrt (hX_pos i).le,
      lcfc_id hX.1]
  · rw [lcfc_mul, lcfc_congr hX.1 (g := fun _ => 1) fun i =>
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hX_pos i)).ne', lcfc_one hX.1]
  · rw [lcfc_mul, lcfc_congr hX.1 (g := fun _ => 1) fun i =>
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hX_pos i)).ne', lcfc_one hX.1]
  · rw [lcfc_mul, lcfc_congr hX.1 (g := fun x => x⁻¹) fun i => by
        rw [← mul_inv, Real.mul_self_sqrt (hX_pos i).le],
      ← lcfc_inv hX.1 (fun i => (hX_pos i).ne'), lcfc_id hX.1]

end LocalCFC

/-! ## Section 1: `α-bDD` Definition, Equivalence, and `Lemma D.1` -/

section AlphaBDD

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- **Hermitian `α`-Strongly Block Diagonally Dominant (`α-bDD`) Matrix (`KLPSS '16`, Definition 3.4):**
A Hermitian block matrix `M : Matrix (V × Fin r) (V × Fin r) ℂ` is `α-bDD` if for every block
row `i : V`, `block M i i ≥ ((1 + α) * ∑ j ≠ i, ‖block M i j‖) • 1` in the Loewner order. -/
def IsAlphaBDD (α : ℝ) (M : Matrix (V × Fin r) (V × Fin r) ℂ) : Prop :=
  M.IsHermitian ∧
    ∀ i : V, ((1 + α) * ∑ j ∈ Finset.univ.erase i, ‖block M i j‖) •
        (1 : Matrix (Fin r) (Fin r) ℂ) ≤ block M i i

/-- Every `α-bDD` matrix is Hermitian. -/
theorem IsAlphaBDD.isHermitian {α : ℝ} {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsAlphaBDD α M) :
    M.IsHermitian :=
  hM.1

/-- `0-bDD` coincides exactly with `IsBDD`. -/
theorem alphaBDD_zero_iff (M : Matrix (V × Fin r) (V × Fin r) ℂ) :
    IsAlphaBDD 0 M ↔ IsBDD M := by
  simp only [IsAlphaBDD, IsBDD]
  constructor
  · intro ⟨hH, hb⟩; refine ⟨hH, fun i => by simpa using hb i⟩
  · intro ⟨hH, hb⟩; refine ⟨hH, fun i => by simpa using hb i⟩

/-- Every `α-bDD` matrix with `0 ≤ α` is `bDD`. -/
theorem IsAlphaBDD.isBDD {α : ℝ} (hα : 0 ≤ α) {M : Matrix (V × Fin r) (V × Fin r) ℂ}
    (hM : IsAlphaBDD α M) : IsBDD M := by
  refine ⟨hM.1, fun i => ?_⟩
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖block M i j‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle : (∑ j ∈ Finset.univ.erase i, ‖block M i j‖) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      ((1 + α) * ∑ j ∈ Finset.univ.erase i, ‖block M i j‖) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact posSemidef_real_smul_one (by nlinarith)
  exact hle.trans (hM.2 i)

/-- Every `α-bDD` matrix with `0 ≤ α` is positive semidefinite. -/
theorem IsAlphaBDD.posSemidef {α : ℝ} (hα : 0 ≤ α) {M : Matrix (V × Fin r) (V × Fin r) ℂ}
    (hM : IsAlphaBDD α M) : M.PosSemidef :=
  (hM.isBDD hα).posSemidef

/-- Monotonicity of `IsAlphaBDD` in `α`: if `β ≤ α` and `M` is `α-bDD`, then `M` is `β-bDD`. -/
theorem isAlphaBDD_mono {α β : ℝ} (hβα : β ≤ α) {M : Matrix (V × Fin r) (V × Fin r) ℂ}
    (hM : IsAlphaBDD α M) : IsAlphaBDD β M := by
  refine ⟨hM.1, fun i => ?_⟩
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖block M i j‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle : ((1 + β) * ∑ j ∈ Finset.univ.erase i, ‖block M i j‖) •
        (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      ((1 + α) * ∑ j ∈ Finset.univ.erase i, ‖block M i j‖) •
        (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact posSemidef_real_smul_one (by nlinarith)
  exact hle.trans (hM.2 i)

/-- Any principal block-submatrix along an injection `e : W → V` of an `α-bDD` matrix (`-1 ≤ α`)
remains `α-bDD`. -/
theorem isAlphaBDD_submatrix {W : Type*} [Fintype W] [DecidableEq W] {α : ℝ} (hα : -1 ≤ α)
    {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsAlphaBDD α M) {e : W → V}
    (he : Function.Injective e) :
    IsAlphaBDD α (M.submatrix (Prod.map e id) (Prod.map e id)) := by
  let M' := M.submatrix (Prod.map e id) (Prod.map e id)
  refine ⟨hM.1.submatrix _, fun i => ?_⟩
  have hblk : ∀ u v : W, block M' u v = block M (e u) (e v) := fun _ _ => rfl
  have hsum_le : (∑ j ∈ Finset.univ.erase i, ‖block M' i j‖) ≤
      ∑ v ∈ Finset.univ.erase (e i), ‖block M (e i) v‖ := by
    simp_rw [hblk]
    calc (∑ j ∈ Finset.univ.erase i, ‖block M (e i) (e j)‖)
        = ∑ v ∈ (Finset.univ.erase i).image e, ‖block M (e i) v‖ := by
            rw [Finset.sum_image (fun a _ b _ hab => he hab)]
      _ ≤ ∑ v ∈ Finset.univ.erase (e i), ‖block M (e i) v‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
            intro v hv; rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
            exact Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_erase.mp hj).1 (he hEq), Finset.mem_univ _⟩
  have h1 : ((1 + α) * ∑ j ∈ Finset.univ.erase i, ‖block M' i j‖) •
        (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      ((1 + α) * ∑ v ∈ Finset.univ.erase (e i), ‖block M (e i) v‖) •
        (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.le_iff, ← sub_smul, ← mul_sub]
    exact posSemidef_real_smul_one
      (mul_nonneg (show 0 ≤ 1 + α by linarith) (sub_nonneg.mpr hsum_le))
  rw [hblk i i]; exact h1.trans (hM.2 (e i))

/-- **Subset-Domination Criterion (`KLPSS '16`, Lemma D.1):**
If `M` is `bDD`, `α ≥ 0`, `F ⊆ F'`, and every `i ∈ F` satisfies
`(1 + α) * ∑_{j ∈ F' \ {i}} ‖M[i, j]‖ ≤ ∑_{j ∈ V \ {i}} ‖M[i, j]‖`,
then the principal submatrix `M[F, F]` is `α-bDD`. -/
theorem isAlphaBDD_of_row_domination {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M)
    {α : ℝ} (hα : 0 ≤ α) {F F' : Finset V} (hFF' : F ⊆ F')
    (hdom : ∀ i ∈ F, (1 + α) * ∑ j ∈ F'.erase i, ‖block M i j‖ ≤
      ∑ j ∈ Finset.univ.erase i, ‖block M i j‖) :
    IsAlphaBDD α (M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
      (Prod.map (Subtype.val : ↥F → V) id)) := by
  let M_F := M.submatrix (Prod.map (Subtype.val : ↥F → V) id) (Prod.map (Subtype.val : ↥F → V) id)
  refine ⟨hM.1.submatrix _, fun i => ?_⟩
  have hsum_F : (∑ j ∈ Finset.univ.erase i, ‖block M_F i j‖) ≤
      ∑ v ∈ F'.erase i.1, ‖block M i.1 v‖ := by
    calc (∑ j ∈ Finset.univ.erase i, ‖block M i.1 j.1‖)
        = ∑ v ∈ (Finset.univ.erase i).image Subtype.val, ‖block M i.1 v‖ := by
            rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
      _ ≤ ∑ v ∈ F'.erase i.1, ‖block M i.1 v‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
            intro v hv; rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
            exact Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_erase.mp hj).1 (Subtype.ext hEq), hFF' j.2⟩
  have hscale : (1 + α) * ∑ j ∈ Finset.univ.erase i, ‖block M_F i j‖ ≤
      ∑ v ∈ Finset.univ.erase i.1, ‖block M i.1 v‖ :=
    (mul_le_mul_of_nonneg_left hsum_F (by linarith)).trans (hdom i.1 i.2)
  have h1 : ((1 + α) * ∑ j ∈ Finset.univ.erase i, ‖block M_F i j‖) •
        (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      (∑ v ∈ Finset.univ.erase i.1, ‖block M i.1 v‖) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact posSemidef_real_smul_one (sub_nonneg.mpr hscale)
  exact h1.trans (hM.2 i.1)

end AlphaBDD

/-! ## Section 2: Large `α-bDD` Subsets (`Lemma 3.5`, `Lemma 3.8`) -/

section AlphaBDDSubsets

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- **Existence of Large `α-bDD` Submatrices (`KLPSS '16`, Lemma 3.5):**
For every `bDD` matrix `M` over `n` block vertices and every `α ≥ 0`, there exists a vertex subset
`F : Finset V` of cardinality `(F.card : ℝ) ≥ n / (8 * (1 + α))` whose principal submatrix
`M[F, F]` is `α-bDD`. -/
theorem bdd_alphaBDD_subset_exists {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ F : Finset V, (Fintype.card V : ℝ) / (8 * (1 + α)) ≤ (F.card : ℝ) ∧
      IsAlphaBDD α (M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
        (Prod.map (Subtype.val : ↥F → V) id)) := by
  classical
  have h1α_ge1 : (1 : ℝ) ≤ 1 + α := by linarith
  by_cases hn0 : Fintype.card V = 0
  · refine ⟨∅, ?_, ?_⟩
    · simp [hn0]
    · have : IsEmpty (↥(∅ : Finset V)) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
      exact ⟨hM.1.submatrix _, fun i => False.elim (IsEmpty.false i)⟩
  by_cases hn1 : Fintype.card V = 1
  · refine ⟨Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ, hn1]; simp only [Nat.cast_one]
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    · have hsub : Subsingleton (↥(Finset.univ : Finset V)) := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe, Finset.card_univ, hn1]
      refine isAlphaBDD_of_row_domination hM hα (Finset.Subset.refl _) fun i _ => ?_
      have her : Finset.univ.erase i = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        (Finset.mem_erase.mp hx).1 (congrArg Subtype.val (@Subsingleton.elim _ hsub
          ⟨x, Finset.mem_univ x⟩ ⟨i, Finset.mem_univ i⟩))
      simp [her]
  have hn_ge2 : 2 ≤ Fintype.card V := by omega
  let k : ℕ := Nat.ceil (3 * (1 + α))
  have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by
    calc (3 : ℝ) ≤ 3 * (1 + α) := by nlinarith
      _ ≤ (k : ℝ) := Nat.le_ceil _
  have hk3 : 3 ≤ k := by exact_mod_cast hk3_r
  have hk_lt : (k : ℝ) < 4 * (1 + α) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (1 + α))).trans_le (by linarith)
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  let z0 : Fin k := ⟨0, hk_pos_nat⟩
  let C := V → Fin k
  let F' : C → Finset V := fun c => Finset.univ.filter fun v : V => c v = z0
  let rowSum : Finset V → V → ℝ := fun S u => ∑ j ∈ S.erase u, ‖block M u j‖
  let S_all : V → ℝ := fun u => rowSum Finset.univ u
  let F : C → Finset V := fun c => (F' c).filter fun v => (1 + α) * rowSum (F' c) v ≤ S_all v
  have hgood_u : ∀ u : V, (Fintype.card C : ℝ) / (8 * (1 + α)) ≤
      ((Finset.univ.filter fun c : C => u ∈ F c).card : ℝ) := fun u => by
    let Cu : Finset C := Finset.univ.filter fun c : C => c u = z0
    let bad : Finset C := Cu.filter fun c : C => ¬ ((1 + α) * rowSum (F' c) u ≤ S_all u)
    let good : Finset C := Cu.filter fun c : C => (1 + α) * rowSum (F' c) u ≤ S_all u
    have hfilt_eq : (Finset.univ.filter fun c : C => u ∈ F c) = good := by
      ext c; simp [good, Cu, F, F', S_all, Finset.mem_filter]
    have hCu_card : Cu.card = k ^ (Fintype.card V - 1) := by
      let eCu : ↥Cu ≃ ({v : V // v ≠ u} → Fin k) :=
        { toFun := fun c v => c.1 v.1
          invFun := fun g => ⟨fun v => if h : v = u then z0 else g ⟨v, h⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
          left_inv := fun ⟨c, hc⟩ => Subtype.ext (funext fun v => by
            dsimp; split_ifs with h
            · subst h; exact (Finset.mem_filter.mp hc).2.symm
            · rfl)
          right_inv := fun g => funext fun ⟨v, hv⟩ => by dsimp; split_ifs with h; exact absurd h hv; rfl }
      rw [← Fintype.card_coe Cu, Fintype.card_congr eCu, Fintype.card_fun]
      have hc : Fintype.card {v : V // v ≠ u} = (Finset.univ.erase u).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp)
      rw [hc, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have hC_card : Fintype.card C = k ^ Fintype.card V := by simp [C]
    have hCuj_card : ∀ j ∈ Finset.univ.erase u,
        (Cu.filter fun c : C => c j = z0).card = k ^ (Fintype.card V - 2) := fun j hj => by
      have hju : j ≠ u := (Finset.mem_erase.mp hj).1
      let eCuj : ↥(Cu.filter fun c : C => c j = z0) ≃ ({v : V // v ≠ u ∧ v ≠ j} → Fin k) :=
        { toFun := fun c v => c.1 v.1
          invFun := fun g => ⟨fun v => if h1 : v = u then z0 else if h2 : v = j then z0 else g ⟨v, h1, h2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
              dsimp; split_ifs with h1 h2
              · exact absurd h1 hju
              · rfl
              · exact absurd rfl h2⟩⟩
          left_inv := fun ⟨c, hc⟩ => Subtype.ext (funext fun v => by
            rcases Finset.mem_filter.mp hc with ⟨hcCu, hcj⟩
            dsimp; split_ifs with h1 h2
            · subst h1; exact (Finset.mem_filter.mp hcCu).2.symm
            · subst h2; exact hcj.symm
            · rfl)
          right_inv := fun g => funext fun ⟨v, hvu, hvj⟩ => by
            dsimp; by_cases h1 : v = u
            · exact absurd h1 hvu
            · by_cases h2 : v = j
              · exact absurd h2 hvj
              · simp [h1, h2] }
      rw [← Fintype.card_coe _, Fintype.card_congr eCuj, Fintype.card_fun]
      have hc : Fintype.card {v : V // v ≠ u ∧ v ≠ j} = ((Finset.univ.erase u).erase j).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by
          simp [Finset.mem_erase, and_comm])
      rw [hc, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Nat.sub_sub, Fintype.card_fin]
    have hsum_Cu : (∑ c ∈ Cu, rowSum (F' c) u) = (k : ℝ) ^ (Fintype.card V - 2) * S_all u := by
      have hrw : ∀ c : C, rowSum (F' c) u =
          ∑ j ∈ Finset.univ.erase u, (if c j = z0 then ‖block M u j‖ else 0) := fun c => by
        have hfeq : (F' c).erase u = (Finset.univ.erase u).filter fun j => c j = z0 := by
          ext j; simp [F', Finset.mem_erase, Finset.mem_filter, and_comm]
        dsimp only [rowSum]; rw [hfeq, Finset.sum_filter]
      simp_rw [hrw]; rw [Finset.sum_comm]
      calc (∑ j ∈ Finset.univ.erase u, ∑ c ∈ Cu, if c j = z0 then ‖block M u j‖ else 0)
          = ∑ j ∈ Finset.univ.erase u, ((Cu.filter fun c => c j = z0).card : ℝ) * ‖block M u j‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ Finset.univ.erase u, (k : ℝ) ^ (Fintype.card V - 2) * ‖block M u j‖ := by
              refine Finset.sum_congr rfl fun j hj => ?_; rw [hCuj_card j hj]; push_cast; rfl
        _ = (k : ℝ) ^ (Fintype.card V - 2) * S_all u := by rw [← Finset.mul_sum]
    have hbad_le : (bad.card : ℝ) ≤ (1 + α) * (k : ℝ) ^ (Fintype.card V - 2) := by
      by_cases hS0 : S_all u = 0
      · have hbad_empty : bad = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
          have hsub_le : rowSum (F' c) u ≤ S_all u :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset_erase _ (Finset.filter_subset _ _)) fun _ _ _ => norm_nonneg _
          have hnn : 0 ≤ rowSum (F' c) u := Finset.sum_nonneg fun _ _ => norm_nonneg _
          have hzero : rowSum (F' c) u = 0 := le_antisymm (hS0 ▸ hsub_le) hnn
          exact (Finset.mem_filter.mp hc).2 (by rw [hzero, mul_zero, hS0])
        rw [hbad_empty, Finset.card_empty, Nat.cast_zero]; positivity
      · have hS_pos : 0 < S_all u :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Ne.symm hS0)
        have hmarkov : (bad.card : ℝ) * S_all u ≤ (1 + α) * (k : ℝ) ^ (Fintype.card V - 2) * S_all u :=
          calc (bad.card : ℝ) * S_all u
              = ∑ _ ∈ bad, S_all u := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ c ∈ bad, (1 + α) * rowSum (F' c) u := Finset.sum_le_sum fun c hc =>
                  le_of_lt (not_le.mp (Finset.mem_filter.mp hc).2)
            _ ≤ ∑ c ∈ Cu, (1 + α) * rowSum (F' c) u := Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset _ _) fun c _ _ =>
                    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            _ = (1 + α) * (k : ℝ) ^ (Fintype.card V - 2) * S_all u := by
                  rw [← Finset.mul_sum, hsum_Cu, mul_assoc]
        exact le_of_mul_le_mul_right hmarkov hS_pos
    have hsplit_Cu : good.card + bad.card = Cu.card :=
      Finset.card_filter_add_card_filter_not (fun c => (1 + α) * rowSum (F' c) u ≤ S_all u) (s := Cu)
    have hgood_ge : (2 / 3 : ℝ) * (k : ℝ) ^ (Fintype.card V - 1) ≤ (good.card : ℝ) := by
      have hCu_r : (Cu.card : ℝ) = (k : ℝ) ^ (Fintype.card V - 1) := by exact_mod_cast hCu_card
      have hpow_step : (k : ℝ) ^ (Fintype.card V - 1) = (k : ℝ) ^ (Fintype.card V - 2) * (k : ℝ) := by
        have hsub : Fintype.card V - 1 = (Fintype.card V - 2) + 1 := by omega
        rw [hsub, pow_succ]
      have hk_ge_3α : 3 * (1 + α) ≤ (k : ℝ) := Nat.le_ceil _
      have hsum_r : (good.card : ℝ) + (bad.card : ℝ) = (k : ℝ) ^ (Fintype.card V - 1) := by
        rw [← hCu_r]; exact_mod_cast hsplit_Cu
      nlinarith [pow_nonneg hk_pos.le (Fintype.card V - 2)]
    rw [hfilt_eq]
    have hC_r : (Fintype.card C : ℝ) = (k : ℝ) ^ (Fintype.card V - 1) * (k : ℝ) := by
      have hsub : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
      rw [hC_card, hsub, pow_succ]; push_cast; ring
    have hk_div : (k : ℝ) / (8 * (1 + α)) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc (Fintype.card C : ℝ) / (8 * (1 + α))
        = (k : ℝ) ^ (Fintype.card V - 1) * ((k : ℝ) / (8 * (1 + α))) := by rw [hC_r]; ring
      _ ≤ (k : ℝ) ^ (Fintype.card V - 1) * (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hk_div (pow_nonneg hk_pos.le _)
      _ ≤ (good.card : ℝ) := by linarith
  have hC_nonempty : Nonempty C := ⟨fun _ => z0⟩
  have hsum_all : (Fintype.card C : ℝ) * ((Fintype.card V : ℝ) / (8 * (1 + α))) ≤
      ∑ c : C, ((F c).card : ℝ) := by
    have hswap : (∑ c : C, ((F c).card : ℝ)) =
        ∑ u : V, ((Finset.univ.filter fun c : C => u ∈ F c).card : ℝ) := by
      simp_rw [show ∀ c : C, ((F c).card : ℝ) = ∑ u : V, (if u ∈ F c then (1 : ℝ) else 0) by
        intro c
        have hfc : (F c).card = (Finset.univ.filter fun u => u ∈ F c).card :=
          congrArg Finset.card (by ext u; simp)
        rw [hfc, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfilt_u : (Finset.univ.filter fun c : C => u ∈ F c).card =
          ∑ c : C, if u ∈ F c then 1 else 0 := Finset.card_filter _ _
      rw [hfilt_u, Nat.cast_sum]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    rw [hswap]
    calc (Fintype.card C : ℝ) * ((Fintype.card V : ℝ) / (8 * (1 + α)))
        = ∑ _ : V, (Fintype.card C : ℝ) / (8 * (1 + α)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ u : V, ((Finset.univ.filter fun c : C => u ∈ F c).card : ℝ) :=
            Finset.sum_le_sum fun u _ => hgood_u u
  have hex_c : ∃ c : C, (Fintype.card V : ℝ) / (8 * (1 + α)) ≤ ((F c).card : ℝ) := by
    by_contra hall; push Not at hall
    have hlt : ∑ c : C, ((F c).card : ℝ) <
        ∑ _ : C, (Fintype.card V : ℝ) / (8 * (1 + α)) :=
      Finset.sum_lt_sum (fun c _ => (hall c).le) ⟨Classical.arbitrary C, Finset.mem_univ _, hall _⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨c, hc⟩ := hex_c
  refine ⟨F c, hc, isAlphaBDD_of_row_domination hM hα (Finset.filter_subset _ _) fun i hi => ?_⟩
  exact (Finset.mem_filter.mp hi).2

/-- Number of nonzero off-diagonal `r × r` blocks in block row `u` of `M`. -/
noncomputable def blockRowDeg {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (M : Matrix (V × Fin r) (V × Fin r) ℂ) (u : V) : ℕ :=
  ((Finset.univ.erase u).filter fun v => block M u v ≠ 0).card

/-- Sum of `blockRowDeg M u` over `u : V` equals `offDiagNonzeroBlocks M`. -/
theorem sum_blockRowDeg {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (M : Matrix (V × Fin r) (V × Fin r) ℂ) :
    (∑ u : V, blockRowDeg M u) = offDiagNonzeroBlocks M := by
  have h1 : ∀ u : V, blockRowDeg M u =
      ∑ v : V, if u ≠ v ∧ block M u v ≠ 0 then 1 else 0 := fun u => by
    rw [blockRowDeg, Finset.card_filter]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun v hv => by
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      by_cases h0 : block M u v ≠ 0 <;> simp [huv, h0]
  simp_rw [h1]
  rw [offDiagNonzeroBlocks, Finset.card_filter, Fintype.sum_prod_type]

/-- **Existence of Bounded-Degree Large `α-bDD` Submatrices (`KLPSS '16`, Lemma 3.8):**
For every `bDD` matrix `M` over `n` block vertices and every `α ≥ 0`, there exists `F : Finset V`
of size `|F| ≥ n / (16 * (1 + α))` such that `M[F, F]` is `α-bDD` and every vertex `u ∈ F` has
row degree at most `2 * offDiagNonzeroBlocks M / n` (and hence at most `2 * nonzeroBlocks M / n`). -/
theorem bdd_bounded_degree_alphaBDD_subset {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ F : Finset V,
      (Fintype.card V : ℝ) / (16 * (1 + α)) ≤ (F.card : ℝ) ∧
      IsAlphaBDD α (M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
        (Prod.map (Subtype.val : ↥F → V) id)) ∧
      ∀ u ∈ F, (blockRowDeg M u : ℝ) ≤
        2 * (offDiagNonzeroBlocks M : ℝ) / (Fintype.card V : ℝ) ∧
        (blockRowDeg M u : ℝ) ≤ 2 * (nonzeroBlocks M : ℝ) / (Fintype.card V : ℝ) := by
  by_cases hn0 : Fintype.card V = 0
  · refine ⟨∅, ?_, ?_, fun u hu => False.elim (Finset.notMem_empty u hu)⟩
    · simp [hn0]
    · have : IsEmpty (↥(∅ : Finset V)) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
      exact ⟨hM.1.submatrix _, fun i => False.elim (IsEmpty.false i)⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let avg : ℝ := (offDiagNonzeroBlocks M : ℝ) / (Fintype.card V : ℝ)
  let S_low : Finset V := Finset.univ.filter fun u => (blockRowDeg M u : ℝ) ≤ 2 * avg
  let S_hi : Finset V := Finset.univ.filter fun u => ¬ ((blockRowDeg M u : ℝ) ≤ 2 * avg)
  have hS_low_card : (Fintype.card V : ℝ) / 2 ≤ (S_low.card : ℝ) := by
    have hsplit : S_low.card + S_hi.card = Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not (fun u => (blockRowDeg M u : ℝ) ≤ 2 * avg)
    have hhi_le : (S_hi.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      by_cases hne : S_hi.Nonempty
      · have havg_pos : 0 < avg := by
          obtain ⟨u₀, hu₀⟩ := hne
          have hgt := not_le.mp (Finset.mem_filter.mp hu₀).2
          have hd0 : (0 : ℝ) < blockRowDeg M u₀ := by
            have := Nat.cast_nonneg (α := ℝ) (blockRowDeg M u₀)
            by_contra hle; have := show avg ≤ 0 from by nlinarith
            have havg_nn : 0 ≤ avg := by positivity
            linarith
          have hsum_pos : (0 : ℝ) < offDiagNonzeroBlocks M := by
            rw [← sum_blockRowDeg M]; push_cast
            exact lt_of_lt_of_le hd0 (Finset.single_le_sum
              (fun u _ => Nat.cast_nonneg (α := ℝ) (blockRowDeg M u)) (Finset.mem_univ u₀))
          exact div_pos hsum_pos hn_pos
        have hm : 2 * avg * (S_hi.card : ℝ) < (Fintype.card V : ℝ) * avg := by
          calc 2 * avg * (S_hi.card : ℝ)
              = ∑ _ ∈ S_hi, 2 * avg := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ < ∑ u ∈ S_hi, (blockRowDeg M u : ℝ) :=
                  Finset.sum_lt_sum (fun u hu => (not_le.mp (Finset.mem_filter.mp hu).2).le)
                    ⟨hne.choose, hne.choose_spec, not_le.mp (Finset.mem_filter.mp hne.choose_spec).2⟩
            _ ≤ ∑ u : V, (blockRowDeg M u : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => Nat.cast_nonneg _
            _ = (offDiagNonzeroBlocks M : ℝ) := by exact_mod_cast sum_blockRowDeg M
            _ = (Fintype.card V : ℝ) * avg := by dsimp [avg]; field_simp [hn_pos.ne']
        have hlt : 2 * (S_hi.card : ℝ) < (Fintype.card V : ℝ) := by nlinarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hsplit_r : (S_low.card : ℝ) + (S_hi.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hsplit
    linarith
  let MS := M.submatrix (Prod.map (Subtype.val : ↥S_low → V) id) (Prod.map (Subtype.val : ↥S_low → V) id)
  have hMS_bdd : IsBDD MS := isBDD_principalSubmatrix hM Subtype.val_injective
  obtain ⟨F_sub, hF_size, hF_alpha⟩ := bdd_alphaBDD_subset_exists hMS_bdd hα
  let F : Finset V := F_sub.image Subtype.val
  let eF : ↥F_sub ≃ ↥F :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun y =>
        let hy := Finset.mem_image.mp y.2
        ⟨hy.choose, hy.choose_spec.1⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Finset.mem_image.mp (Finset.mem_image_of_mem _ x.2)).choose_spec.2)
      right_inv := fun y => Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
  have hcard_eq : F.card = F_sub.card := Finset.card_image_of_injective _ Subtype.val_injective
  refine ⟨F, ?_, ?_, fun u hu => ?_⟩
  · calc (Fintype.card V : ℝ) / (16 * (1 + α))
        = ((Fintype.card V : ℝ) / 2) / (8 * (1 + α)) := by field_simp; ring
      _ ≤ (S_low.card : ℝ) / (8 * (1 + α)) := div_le_div_of_nonneg_right hS_low_card (by positivity)
      _ = (Fintype.card ↥S_low : ℝ) / (8 * (1 + α)) := by rw [Fintype.card_coe]
      _ ≤ (F_sub.card : ℝ) := hF_size
      _ = (F.card : ℝ) := by rw [hcard_eq]
  · have hsub_eq : (M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
          (Prod.map (Subtype.val : ↥F → V) id)) =
        (MS.submatrix (Prod.map (Subtype.val : ↥F_sub → ↥S_low) id)
          (Prod.map (Subtype.val : ↥F_sub → ↥S_low) id)).submatrix
            (Prod.map (eF.symm : ↥F → ↥F_sub) id) (Prod.map (eF.symm : ↥F → ↥F_sub) id) := by
      ext ⟨u, a⟩ ⟨v, b⟩
      dsimp [MS, eF]
      have hu_eq := (Finset.mem_image.mp u.2).choose_spec.2
      have hv_eq := (Finset.mem_image.mp v.2).choose_spec.2
      rw [hu_eq, hv_eq]
    rw [hsub_eq]
    exact isAlphaBDD_submatrix (by linarith) hF_alpha eF.symm.injective
  · rcases Finset.mem_image.mp hu with ⟨⟨u', huS⟩, _, rfl⟩
    have h1 : (blockRowDeg M u' : ℝ) ≤ 2 * (offDiagNonzeroBlocks M : ℝ) / (Fintype.card V : ℝ) := by
      have := (Finset.mem_filter.mp huS).2
      simpa [avg, mul_div_assoc] using this
    have hoff_le : offDiagNonzeroBlocks M ≤ nonzeroBlocks M := Finset.card_le_card (fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩)
    refine ⟨h1, h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hoff_le) zero_le_two) hn_pos.le)⟩

end AlphaBDDSubsets

/-! ## Section 3: Splitting, Odd-`k` Jacobi Sandwich, and `Theorem 3.7` -/

section JacobiAlphaBDD

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- **Block-Diagonal Splitting of `α-bDD` Matrices (`KLPSS '16`, Lemma 3.6):**
Every `α-bDD` matrix `M` (`α > 0`) decomposes as `M = X + L` where:
- `X` is block-diagonal PSD (`IsBlockDiag X`, `X.PosSemidef`), and `X.PosDef` when `M.PosDef`;
- `L` is `bDD` (`IsBDD L`, `L.PosSemidef`) with `0 ≤ L ≤ (2 / α) • X`;
- when `α ≥ 4`, `X` spectrally `(1/2)`-approximates `M` (`SpectralApprox (1 / 2) X M`). -/
theorem alphaBDD_splitting {α : ℝ} (hα : 0 < α) {M : Matrix (V × Fin r) (V × Fin r) ℂ}
    (hM : IsAlphaBDD α M) :
    ∃ X L : Matrix (V × Fin r) (V × Fin r) ℂ,
      M = X + L ∧ IsBlockDiag X ∧ X.PosSemidef ∧ IsBDD L ∧
      (∀ i : V, block X i i = block M i i -
        (∑ j ∈ Finset.univ.erase i, ‖block M i j‖) • (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
      (0 : Matrix (V × Fin r) (V × Fin r) ℂ) ≤ L ∧ L ≤ (2 / α) • X ∧
      (M.PosDef → X.PosDef) ∧
      (4 ≤ α → SpectralApprox (1 / 2) X M) := by
  let y_s : V → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, ‖block M i j‖
  let Y : Matrix (V × Fin r) (V × Fin r) ℂ :=
    blockDiag fun i => y_s i • (1 : Matrix (Fin r) (Fin r) ℂ)
  let A : Matrix (V × Fin r) (V × Fin r) ℂ := fun p q => if p.1 = q.1 then 0 else -M p q
  let L : Matrix (V × Fin r) (V × Fin r) ℂ := Y - A
  let X : Matrix (V × Fin r) (V × Fin r) ℂ := M - L
  have hY_diag : IsBlockDiag Y := isBlockDiag_blockDiag _
  have hA0 : ∀ i : V, block A i i = 0 := fun i => by ext a b; simp [block, A]
  have hA_herm : A.IsHermitian := (isHermitian_iff_block A).mpr fun i j => by
    by_cases hij : i = j
    · subst hij; simp [hA0 i]
    · ext a b; simp only [block, A, hij, Ne.symm hij, ↓reduceIte, Matrix.conjTranspose_apply]
      simpa [block, Matrix.conjTranspose_apply] using
        congrArg Neg.neg (congrFun (congrFun ((isHermitian_iff_block M).mp hM.1 i j) a) b)
  have hL_bdd : IsBDD L := (isBDD_iff_diag_sub L).mpr ⟨Y, A, hY_diag, hA_herm, rfl, fun i => by
    have hsum : (∑ j : V, ‖block A i j‖) = y_s i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hA0 i, norm_zero, zero_add]
      exact Finset.sum_congr rfl fun j hj => by
        rw [show block A i j = -block M i j by ext a b; simp [block, A, (Finset.mem_erase.mp hj).1.symm], norm_neg]
    rw [hsum, block_blockDiag]; simp only [↓reduceIte]; exact le_rfl⟩
  have hL_off : ∀ i j : V, i ≠ j → block L i j = block M i j := fun i j hij => by
    rw [block_sub, hY_diag i j hij, zero_sub]
    ext a b; simp [block, A, hij]
  have hX_diag : IsBlockDiag X := fun i j hij => by rw [block_sub, hL_off i j hij, sub_self]
  have hX_blk : ∀ i : V, block X i i = block M i i - y_s i • (1 : Matrix (Fin r) (Fin r) ℂ) := fun i => by
    rw [block_sub, show block L i i = y_s i • 1 by
      rw [block_sub, block_blockDiag]; simp [hA0 i]]
  have hX_eq : X = blockDiag fun i => block X i i := block_ext fun i j => by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hX_diag i j hij, hij]
  have hαY_le_X : α • Y ≤ X := by
    rw [Matrix.le_iff]
    have hdiff : X - α • Y = blockDiag fun i => block X i i - (α * y_s i) • (1 : Matrix (Fin r) (Fin r) ℂ) :=
      block_ext fun i j => by
        rw [block_sub, block_smul_real]
        by_cases hij : i = j
        · subst hij; simp [Y, mul_smul]
        · simp [hX_diag i j hij, hY_diag i j hij, hij]
    rw [hdiff, posSemidef_blockDiag_iff]
    intro i
    rw [hX_blk i, show (block M i i - y_s i • (1 : Matrix (Fin r) (Fin r) ℂ)) -
        (α * y_s i) • 1 = block M i i - ((1 + α) * y_s i) • 1 by
      rw [sub_sub, ← add_smul, add_mul, one_mul]]
    exact Matrix.le_iff.mp (hM.2 i)
  have hX_psd : X.PosSemidef := by
    have hY_psd : (α • Y).PosSemidef := by
      rw [show α • Y = blockDiag fun i => (α * y_s i) • (1 : Matrix (Fin r) (Fin r) ℂ) by
        refine block_ext fun i j => ?_; rw [block_smul_real]
        by_cases hij : i = j
        · subst hij; simp [Y, mul_smul]
        · simp [hY_diag i j hij, hij], posSemidef_blockDiag_iff]
      intro i; exact posSemidef_real_smul_one (mul_nonneg hα.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    exact (sub_add_cancel X (α • Y)) ▸ (Matrix.le_iff.mp hαY_le_X).add hY_psd
  have hL_le_2Y : L ≤ (2 : ℝ) • Y := by
    have hflip := (isBDD_sign_flip hL_bdd hY_diag hA0 rfl).2
    rw [Matrix.le_iff, show (2 : ℝ) • Y - L = Y + A by rw [two_smul]; dsimp [L]; abel]
    exact hflip
  have hL_le_X : L ≤ (2 / α) • X := by
    have h1 : L ≤ (2 / α) • (α • Y) := by
      rw [← mul_smul, show (2 / α) * α = 2 by field_simp [hα.ne']]
      exact hL_le_2Y
    have h2 : (2 / α) • (α • Y) ≤ (2 / α) • X := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hαY_le_X).smul (div_nonneg zero_le_two hα.le)
    exact h1.trans h2
  refine ⟨X, L, (sub_add_cancel M L).symm, hX_diag, hX_psd, hL_bdd, hX_blk,
    hL_bdd.posSemidef.nonneg, hL_le_X, ?_, ?_⟩
  · intro hM_pd
    rw [hX_eq, posDef_blockDiag_iff]
    intro i
    by_cases hy0 : y_s i = 0
    · rw [hX_blk i, hy0, zero_smul, sub_zero]
      exact hM_pd.submatrix fun a b h => (Prod.ext_iff.mp h).2
    · have hy_pos : 0 < y_s i := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Ne.symm hy0)
      have hsub := Matrix.le_iff.mp (hM.2 i)
      have hsplit : block X i i = (α * y_s i) • 1 + (block M i i - ((1 + α) * y_s i) • 1) := by
        rw [hX_blk i]; ext a b; simp [Complex.real_smul]; ring
      rw [hsplit]
      exact (posDef_real_smul_one (mul_pos hα hy_pos)).add_posSemidef hsub
  · intro hα4
    have h2α : (2 / α) ≤ 1 / 2 := by rw [div_le_div_iff₀ hα zero_lt_two]; linarith
    have hL_half : L ≤ (1 / 2 : ℝ) • X := by
      have h1 : (2 / α) • X ≤ (1 / 2 : ℝ) • X := by
        rw [Matrix.le_iff, ← sub_smul]; exact hX_psd.smul (sub_nonneg.mpr h2α)
      exact hL_le_X.trans h1
    refine ⟨?_, ?_⟩
    · have hM_le_X : M ≤ (3 / 2 : ℝ) • X := by
        rw [show M = X + L by dsimp [X]; abel, show (3 / 2 : ℝ) • X = (1 : ℝ) • X + (1 / 2 : ℝ) • X by
          rw [← add_smul]; norm_num, one_smul]
        exact add_le_add le_rfl hL_half
      have hce : Real.exp (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ≤ 1 := by
        rw [Real.exp_neg, inv_mul_eq_div, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      calc Real.exp (-(1 / 2 : ℝ)) • M
          ≤ Real.exp (-(1 / 2 : ℝ)) • ((3 / 2 : ℝ) • X) := by
              rw [Matrix.le_iff, ← smul_sub]
              exact (Matrix.le_iff.mp hM_le_X).smul (Real.exp_pos _).le
        _ = (Real.exp (-(1 / 2 : ℝ)) * (3 / 2 : ℝ)) • X := by rw [smul_smul]
        _ ≤ (1 : ℝ) • X := by rw [Matrix.le_iff, ← sub_smul]; exact hX_psd.smul (sub_nonneg.mpr hce)
        _ = X := one_smul _ _
    · have hM_eq_XL : M = X + L := (sub_add_cancel M L).symm
      have hX_le_M : X ≤ M := by
        rw [hM_eq_XL, Matrix.le_iff]; simpa only [add_sub_cancel_left] using hL_bdd.posSemidef
      have hM_psd : M.PosSemidef := by
        rw [hM_eq_XL]; exact hX_psd.add hL_bdd.posSemidef
      have hM_le_exp : M ≤ Real.exp (1 / 2 : ℝ) • M := by
        rw [Matrix.le_iff]
        have he1 : 0 ≤ Real.exp (1 / 2 : ℝ) - 1 := by
          linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        have hsm : Real.exp (1 / 2 : ℝ) • M - M = (Real.exp (1 / 2 : ℝ) - 1) • M := by
          rw [sub_smul, one_smul]
        rw [hsm]
        exact hM_psd.smul he1
      exact hX_le_M.trans hM_le_exp

/-- Truncated degree-`k` Jacobi / Neumann polynomial approximate inverse operator
`X⁻¹ * ∑ j ∈ range (k + 1), ((-L) * X⁻¹)^j` (`KLPSS '16`, Lemma E.1). -/
noncomputable def jacobiPolyOp {K : Type*} [Fintype K] [DecidableEq K]
    (X L : Matrix K K ℂ) (k : ℕ) : Matrix K K ℂ :=
  X⁻¹ * ∑ j ∈ Finset.range (k + 1), ((-L) * X⁻¹) ^ j

/-- **Odd-`k` Jacobi Polynomial Sandwich (`KLPSS '16`, Lemma E.1):**
If `X.PosDef`, `L.IsHermitian`, `0 ≤ L ≤ β • X` with `0 ≤ β < 1`, and `Odd k`, then
`Z = jacobiPolyOp X L k` is positive definite and satisfies
`X + L ≤ Z⁻¹ ≤ X + (1 + β^k * (1 + β) / (1 - β^(k + 1))) • L`. -/
theorem odd_jacobi_sandwich {K : Type*} [Fintype K] [DecidableEq K]
    {X L : Matrix K K ℂ} (hX : X.PosDef) (hL : L.IsHermitian)
    (hL_nn : (0 : Matrix K K ℂ) ≤ L) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hLX : L ≤ β • X) {k : ℕ} (hk : Odd k) :
    let Z := jacobiPolyOp X L k
    Z.PosDef ∧
      X + L ≤ Z⁻¹ ∧
      Z⁻¹ ≤ X + (1 + β ^ k * (1 + β) / (1 - β ^ (k + 1))) • L := by
  intro Z
  obtain ⟨X_half, X_negHalf, hXh_herm, hXnh_herm, hXh_sq, hXnh_mul_h, hXh_mul_nh, hXnh_sq⟩ :=
    lcfc_posDef_sqrt_pair hX
  let Mt : Matrix K K ℂ := X_negHalf * L * X_negHalf
  have hMt_herm : Mt.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [Mt]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hXnh_herm.eq, hL.eq, Matrix.mul_assoc]
  have hMt_nn : (0 : Matrix K K ℂ) ≤ Mt := by
    simpa [Mt, hXnh_herm.eq] using conjTranspose_mul_le_conjTranspose_mul X_negHalf hL_nn
  have hXnh_βX_Xnh : X_negHalf * (β • X) * X_negHalf = β • (1 : Matrix K K ℂ) := by
    calc X_negHalf * (β • X) * X_negHalf
        = β • ((X_negHalf * X_half) * (X_half * X_negHalf)) := by
            rw [← hXh_sq, Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            simp only [Matrix.mul_assoc]
      _ = β • (1 : Matrix K K ℂ) := by rw [hXnh_mul_h, hXh_mul_nh, Matrix.one_mul]
  have hMt_le_β : Mt ≤ β • (1 : Matrix K K ℂ) := by
    have h1 := conjTranspose_mul_le_conjTranspose_mul X_negHalf hLX
    rw [hXnh_herm.eq, hXnh_βX_Xnh] at h1
    exact h1
  have hMt_ev_nn : ∀ i : K, 0 ≤ hMt_herm.eigenvalues i := fun i => by
    have h0 : hMt_herm.cfc (fun _ => (0 : ℝ)) ≤ hMt_herm.cfc (fun x => x) := by
      rw [lcfc_const hMt_herm 0, zero_smul, lcfc_id hMt_herm]; exact hMt_nn
    exact (lcfc_le_iff hMt_herm).mp h0 i
  have hMt_ev_le : ∀ i : K, hMt_herm.eigenvalues i ≤ β :=
    fun i => le_smul_one_eigenvalues_le hMt_herm hMt_le_β i
  have hpow_eq : ∀ j : ℕ, X⁻¹ * ((-L) * X⁻¹) ^ j = X_negHalf * (-Mt) ^ j * X_negHalf := by
    intro j
    induction j with
    | zero => simp [hXnh_sq]
    | succ j ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]
        have hstep : X_negHalf * (-Mt) ^ j * X_negHalf * ((-L) * X⁻¹) =
            X_negHalf * ((-Mt) ^ j * (-Mt)) * X_negHalf := by
          calc X_negHalf * (-Mt) ^ j * X_negHalf * ((-L) * X⁻¹)
              = X_negHalf * (-Mt) ^ j * (X_negHalf * ((-L) * (X_negHalf * X_negHalf))) := by
                  rw [hXnh_sq]; simp only [Matrix.mul_assoc]
            _ = X_negHalf * ((-Mt) ^ j * (-(X_negHalf * L * X_negHalf))) * X_negHalf := by
                  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            _ = X_negHalf * ((-Mt) ^ j * (-Mt)) * X_negHalf := rfl
        exact hstep
  let pk : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (k + 1), (-x) ^ j
  let P : Matrix K K ℂ := hMt_herm.cfc pk
  have hP_herm : P.IsHermitian := lcfc_isHermitian hMt_herm pk
  have hZ_eq : Z = X_negHalf * P * X_negHalf := by
    have hneg : -Mt = hMt_herm.cfc (fun x => -x) := by
      have hc : hMt_herm.cfc (fun x => -x) = (-1 : ℝ) • Mt := by
        calc hMt_herm.cfc (fun x => -x)
            = hMt_herm.cfc (fun x => (-1 : ℝ) * x) := lcfc_congr hMt_herm fun _ => by ring
          _ = (-1 : ℝ) • hMt_herm.cfc (fun x => x) := (lcfc_smul hMt_herm (-1) _).symm
          _ = (-1 : ℝ) • Mt := by rw [lcfc_id hMt_herm]
      rw [hc, neg_one_smul]
    have hsum : (∑ j ∈ Finset.range (k + 1), (-Mt) ^ j) = P := by
      calc (∑ j ∈ Finset.range (k + 1), (-Mt) ^ j)
          = ∑ j ∈ Finset.range (k + 1), hMt_herm.cfc (fun x => (-x) ^ j) :=
              Finset.sum_congr rfl fun j _ => by rw [hneg, lcfc_pow]
        _ = hMt_herm.cfc pk := lcfc_sum_range hMt_herm (fun j x => (-x) ^ j) (k + 1)
    calc Z = X⁻¹ * ∑ j ∈ Finset.range (k + 1), ((-L) * X⁻¹) ^ j := rfl
      _ = ∑ j ∈ Finset.range (k + 1), X⁻¹ * ((-L) * X⁻¹) ^ j := Matrix.mul_sum _ _ _
      _ = ∑ j ∈ Finset.range (k + 1), X_negHalf * (-Mt) ^ j * X_negHalf :=
            Finset.sum_congr rfl fun j _ => hpow_eq j
      _ = X_negHalf * (∑ j ∈ Finset.range (k + 1), (-Mt) ^ j) * X_negHalf := by
            rw [Matrix.mul_sum, Finset.sum_mul]
      _ = X_negHalf * P * X_negHalf := by rw [hsum]
  have hgeom : ∀ (x : ℝ) (m : ℕ), (1 + x) * (∑ j ∈ Finset.range m, (-x) ^ j) = 1 - (-x) ^ m := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have heven : Even (k + 1) := hk.add_odd odd_one
  have hβk1_lt : β ^ (k + 1) < 1 := pow_lt_one₀ hβ0 hβ1 (Nat.succ_ne_zero k)
  have hdenom_pos : 0 < 1 - β ^ (k + 1) := sub_pos.mpr hβk1_lt
  have hpk_pos : ∀ x : ℝ, 0 ≤ x → x ≤ β → 0 < pk x ∧ (pk x)⁻¹ = (1 + x) / (1 - x ^ (k + 1)) := by
    intro x hx0 hxβ
    have hmul := hgeom x (k + 1)
    rw [heven.neg_pow] at hmul
    change (1 + x) * pk x = 1 - x ^ (k + 1) at hmul
    have hxk1 : x ^ (k + 1) ≤ β ^ (k + 1) := pow_le_pow_left₀ hx0 hxβ _
    have hnum_pos : 0 < 1 - x ^ (k + 1) := by linarith
    have h1x_pos : 0 < 1 + x := by linarith
    have hpk0 : 0 < pk x := by nlinarith
    refine ⟨hpk0, ?_⟩
    rw [eq_div_iff hnum_pos.ne', inv_mul_eq_iff_eq_mul₀ hpk0.ne']
    linarith
  have hP_pd : P.PosDef := (lcfc_posDef_iff hMt_herm).mpr fun i => (hpk_pos _ (hMt_ev_nn i) (hMt_ev_le i)).1
  have hZ_pd : Z.PosDef := by
    rw [hZ_eq]
    have hZ_herm : (X_negHalf * P * X_negHalf).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hXnh_herm.eq, hP_herm.eq, Matrix.mul_assoc]
    refine posDef_of_re_dotProduct_pos hZ_herm fun z hz => ?_
    have hne : X_negHalf *ᵥ z ≠ 0 := fun h0 => hz (by
      have := congrArg (fun v => X_half *ᵥ v) h0
      simpa [Matrix.mulVec_mulVec, hXh_mul_nh] using this)
    have hq : star z ⬝ᵥ ((X_negHalf * P * X_negHalf) *ᵥ z) =
        star (X_negHalf *ᵥ z) ⬝ᵥ (P *ᵥ (X_negHalf *ᵥ z)) := by
      calc star z ⬝ᵥ ((X_negHalf * P * X_negHalf) *ᵥ z)
          = star z ⬝ᵥ (X_negHalf *ᵥ (P *ᵥ (X_negHalf *ᵥ z))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star z ᵥ* X_negHalf) ⬝ᵥ (P *ᵥ (X_negHalf *ᵥ z)) := by rw [Matrix.dotProduct_mulVec]
        _ = star (X_negHalf *ᵥ z) ⬝ᵥ (P *ᵥ (X_negHalf *ᵥ z)) := by
              rw [Matrix.star_mulVec, hXnh_herm.eq]
    rw [hq]
    exact hP_pd.re_dotProduct_pos hne
  have hP_unit : IsUnit P := hP_pd.isUnit
  have hZ_inv : Z⁻¹ = X_half * P⁻¹ * X_half := by
    refine Matrix.inv_eq_right_inv ?_
    have hPP : P * P⁻¹ = 1 := by
      have := hP_unit.invertible; exact Matrix.mul_inv_of_invertible P
    calc Z * (X_half * P⁻¹ * X_half)
        = (X_negHalf * P * X_negHalf) * (X_half * P⁻¹ * X_half) := by rw [hZ_eq]
      _ = X_negHalf * P * ((X_negHalf * X_half) * P⁻¹) * X_half := by simp only [Matrix.mul_assoc]
      _ = X_negHalf * (P * P⁻¹) * X_half := by rw [hXnh_mul_h, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = X_negHalf * X_half := by rw [hPP, Matrix.mul_one]
      _ = 1 := hXnh_mul_h
  have hP_inv_eq : P⁻¹ = hMt_herm.cfc (fun x => (pk x)⁻¹) :=
    lcfc_inv hMt_herm fun i => (hpk_pos _ (hMt_ev_nn i) (hMt_ev_le i)).1.ne'
  let C : ℝ := β ^ k * (1 + β) / (1 - β ^ (k + 1))
  have h_mid_lb : hMt_herm.cfc (fun x => 1 + x) ≤ P⁻¹ := by
    rw [hP_inv_eq, lcfc_le_iff]
    intro i
    have h0 := hMt_ev_nn i
    have hβ := hMt_ev_le i
    rw [(hpk_pos _ h0 hβ).2, le_div_iff₀ (by
      have := pow_le_pow_left₀ h0 hβ (k + 1); linarith)]
    have hxk_nn : 0 ≤ (hMt_herm.eigenvalues i) ^ (k + 1) := pow_nonneg h0 _
    nlinarith
  have h_mid_ub : P⁻¹ ≤ hMt_herm.cfc (fun x => 1 + (1 + C) * x) := by
    rw [hP_inv_eq, lcfc_le_iff]
    intro i
    have h0 := hMt_ev_nn i
    have hβ := hMt_ev_le i
    have h1x := pow_le_pow_left₀ h0 hβ (k + 1)
    have hden_pos : 0 < 1 - (hMt_herm.eigenvalues i) ^ (k + 1) := by linarith
    rw [(hpk_pos _ h0 hβ).2, div_le_iff₀ hden_pos]
    have hxk_le : (hMt_herm.eigenvalues i) ^ k ≤ β ^ k := pow_le_pow_left₀ h0 hβ k
    have hratio : (hMt_herm.eigenvalues i) ^ k * (1 + hMt_herm.eigenvalues i) /
        (1 - (hMt_herm.eigenvalues i) ^ (k + 1)) ≤ C := by
      dsimp [C]
      exact div_le_div₀ (mul_nonneg (pow_nonneg hβ0 k) (by linarith))
        (mul_le_mul hxk_le (by linarith) (by linarith) (pow_nonneg hβ0 k))
        hdenom_pos (by linarith)
    have hmul_x : hMt_herm.eigenvalues i *
        ((hMt_herm.eigenvalues i) ^ k * (1 + hMt_herm.eigenvalues i) /
          (1 - (hMt_herm.eigenvalues i) ^ (k + 1))) ≤
        C * hMt_herm.eigenvalues i := by
      rw [mul_comm C (hMt_herm.eigenvalues i)]
      exact mul_le_mul_of_nonneg_left hratio h0
    have halg : 1 + hMt_herm.eigenvalues i +
        hMt_herm.eigenvalues i *
          ((hMt_herm.eigenvalues i) ^ k * (1 + hMt_herm.eigenvalues i) /
            (1 - (hMt_herm.eigenvalues i) ^ (k + 1))) =
        (1 + hMt_herm.eigenvalues i) / (1 - (hMt_herm.eigenvalues i) ^ (k + 1)) := by
      field_simp [hden_pos.ne']
      rw [pow_succ']
      ring
    have hle1 : (1 + hMt_herm.eigenvalues i) / (1 - (hMt_herm.eigenvalues i) ^ (k + 1)) ≤
        1 + (1 + C) * hMt_herm.eigenvalues i := by
      linarith
    exact (div_le_iff₀ hden_pos).mp hle1
  have hL_conj : X_half * Mt * X_half = L := by
    calc X_half * (X_negHalf * L * X_negHalf) * X_half
        = (X_half * X_negHalf) * L * (X_negHalf * X_half) := by simp only [Matrix.mul_assoc]
      _ = L := by rw [hXh_mul_nh, hXnh_mul_h, Matrix.one_mul, Matrix.mul_one]
  have h1_conj : X_half * (1 : Matrix K K ℂ) * X_half = X := by
    rw [Matrix.mul_one, hXh_sq]
  have h_id_eq : hMt_herm.cfc (fun x => 1 + x) = 1 + Mt := by
    rw [← lcfc_add, lcfc_one, lcfc_id]
  have h_c_eq : hMt_herm.cfc (fun x => 1 + (1 + C) * x) = 1 + (1 + C) • Mt := by
    rw [← lcfc_add, lcfc_one, ← lcfc_smul, lcfc_id]
  refine ⟨hZ_pd, ?_, ?_⟩
  · have hc := conjTranspose_mul_le_conjTranspose_mul X_half h_mid_lb
    rw [hXh_herm.eq, h_id_eq, Matrix.mul_add, Matrix.add_mul, h1_conj, hL_conj, ← hZ_inv] at hc
    exact hc
  · have hc := conjTranspose_mul_le_conjTranspose_mul X_half h_mid_ub
    rw [hXh_herm.eq, h_c_eq, Matrix.mul_add, Matrix.add_mul, h1_conj,
      Matrix.mul_smul, Matrix.smul_mul, hL_conj, ← hZ_inv] at hc
    exact hc

/-- Canonical partition equivalence `(V \ F) ⊕ F ≃ V` eliminating the complement `V \ F` on the
left in `schurComp`. -/
noncomputable def complementSplitEquiv {V : Type*} [DecidableEq V] (F : Finset V) :
    ({v : V // v ∉ F} ⊕ ↥F) ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if h : v ∈ F then Sum.inr ⟨v, h⟩ else Sum.inl ⟨v, h⟩
  left_inv x := by
    rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
    · dsimp; split_ifs; rfl
    · dsimp; split_ifs; rfl
  right_inv v := by by_cases h : v ∈ F <;> simp [h]

/-- Schur complement `Sc(M, V \ F)` obtained by eliminating the complement `V \ F` and retaining the
block indices `F` (`KLPSS '16`, Sections 2–3). -/
noncomputable def schurCompKeeping {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (M : Matrix (V × Fin r) (V × Fin r) ℂ) (F : Finset V) :
    Matrix (↥F × Fin r) (↥F × Fin r) ℂ :=
  schurComp (M.submatrix (Prod.map (complementSplitEquiv F) id)
    (Prod.map (complementSplitEquiv F) id))

/-- **Jacobi `α-bDD` Approximate Inverse (`KLPSS '16`, Theorem 3.7):**
Let `M` be `bDD` and positive definite, `4 ≤ α`, `F : Finset V` satisfy `IsAlphaBDD α M[F, F]`,
and `0 < ε`. With odd Jacobi order `k = 2 * Nat.clog 2 (Nat.ceil (3 / ε)) + 1` (`O(log (1 / ε))`),
let `M[F, F] = X + L` be the `alphaBDD_splitting` decomposition and `Z = jacobiPolyOp X L k`.
Then `X ≈_{1/2} M[F, F]`, `Z.PosDef`, and `0 ≤ Z⁻¹ - M[F, F] ≤ ε • schurCompKeeping M F`. -/
theorem jacobi_alphaBDD_theorem {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {M : Matrix (V × Fin r) (V × Fin r) ℂ} (hM : IsBDD M) (hM_pd : M.PosDef)
    {α : ℝ} (hα : 4 ≤ α) {F : Finset V}
    (hMF : IsAlphaBDD α (M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
      (Prod.map (Subtype.val : ↥F → V) id)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (X L Z : Matrix (↥F × Fin r) (↥F × Fin r) ℂ) (k : ℕ),
      k = 2 * Nat.clog 2 (Nat.ceil (3 / ε)) + 1 ∧
      M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
        (Prod.map (Subtype.val : ↥F → V) id) = X + L ∧
      IsBlockDiag X ∧ X.PosDef ∧ IsBDD L ∧
      SpectralApprox (1 / 2) X (M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
        (Prod.map (Subtype.val : ↥F → V) id)) ∧
      Z = jacobiPolyOp X L k ∧
      Z.PosDef ∧
      (0 : Matrix (↥F × Fin r) (↥F × Fin r) ℂ) ≤
        Z⁻¹ - M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
          (Prod.map (Subtype.val : ↥F → V) id) ∧
      Z⁻¹ - M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
        (Prod.map (Subtype.val : ↥F → V) id) ≤ ε • schurCompKeeping M F := by
  classical
  let M_F := M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
    (Prod.map (Subtype.val : ↥F → V) id)
  have hMF_pd : M_F.PosDef := posDef_principalSubmatrix hM_pd Subtype.val_injective
  obtain ⟨X, L, hMF_eq, hX_diag, hX_psd, hL_bdd, hX_blk, hL_nn, hL_le_X, hX_pd_fn, hX_approx⟩ :=
    alphaBDD_splitting (by linarith : 0 < α) hMF
  have hX_pd : X.PosDef := hX_pd_fn hMF_pd
  have h2α : 2 / α ≤ (1 / 2 : ℝ) := by rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  have hL_half : L ≤ (1 / 2 : ℝ) • X :=
    hL_le_X.trans (by rw [Matrix.le_iff, ← sub_smul]; exact hX_psd.smul (sub_nonneg.mpr h2α))
  let t : ℕ := Nat.clog 2 (Nat.ceil (3 / ε))
  let k : ℕ := 2 * t + 1
  have hk_odd : Odd k := ⟨t, rfl⟩
  let Z := jacobiPolyOp X L k
  obtain ⟨hZ_pd, hZ_lb, hZ_ub⟩ :=
    odd_jacobi_sandwich hX_pd hL_bdd.1 hL_nn (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      hL_half hk_odd
  let C_bnd : ℝ := (1 / 2 : ℝ) ^ k * (1 + 1 / 2) / (1 - (1 / 2 : ℝ) ^ (k + 1))
  have hC_le_ε : C_bnd ≤ ε := by
    have hk_ge1 : 1 ≤ k := by omega
    have hpow2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
      have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hden_ge : (3 / 4 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (k + 1) := by linarith
    have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ (k + 1) := by linarith
    have hC_le_two : C_bnd ≤ 2 * (1 / 2 : ℝ) ^ k := by
      dsimp [C_bnd]
      rw [div_le_iff₀ hden_pos]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      nlinarith
    by_cases hε3 : 3 ≤ ε
    · have hk1 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge1).trans_eq (pow_one _)
      linarith
    · have h2t_ge : 3 / ε ≤ (2 : ℝ) ^ t := by
        have h1 : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (3 / ε) : ℕ) ≤ 2 ^ t := Nat.le_pow_clog (by omega) _
        exact h1.trans (by exact_mod_cast h2)
      have hk_ge_t1 : t + 1 ≤ k := by omega
      have h2_pow : (2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ t := by
        have hp : (1 / 2 : ℝ) ^ (2 * t) ≤ (1 / 2 : ℝ) ^ t :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hk_eq : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (2 * t) / 2 := by
          dsimp [k]; rw [pow_succ]; ring
        linarith
      have hinv2t : (1 / 2 : ℝ) ^ t ≤ ε / 3 := by
        rw [one_div, inv_pow, ← one_div, div_le_iff₀ (by positivity)]
        have h1 := (div_le_iff₀ hε).mp h2t_ge
        linarith
      linarith
  have hL_le_sc : L ≤ schurCompKeeping M F := by
    let e := complementSplitEquiv F
    let M_split := M.submatrix (Prod.map e id) (Prod.map e id)
    let L_pad : Matrix (({v : V // v ∉ F} ⊕ ↥F) × Fin r)
        (({v : V // v ∉ F} ⊕ ↥F) × Fin r) ℂ :=
      fun p q => match p.1, q.1 with
      | Sum.inr f₁, Sum.inr f₂ => L (f₁, p.2) (f₂, q.2)
      | _, _ => 0
    have hLpad_herm : L_pad.IsHermitian := (isHermitian_iff_block L_pad).mpr fun i j => by
      rcases i with c | f <;> rcases j with c' | f' <;> ext a b <;>
        simp only [block, L_pad, Matrix.conjTranspose_apply, star_zero]
      · simpa [block, Matrix.conjTranspose_apply] using
          congrFun (congrFun ((isHermitian_iff_block L).mp hL_bdd.1 f f') a) b
    have hML_bdd : IsBDD (M_split - L_pad) := by
      refine ⟨(hM.1.submatrix _).sub hLpad_herm, fun u => ?_⟩
      rcases u with c | f
      · have hdiag : block (M_split - L_pad) (Sum.inl c) (Sum.inl c) = block M c.1 c.1 := by
          ext a b
          change M (c.1, a) (c.1, b) - 0 = M (c.1, a) (c.1, b)
          exact sub_zero _
        have hoff : ∀ v : {v : V // v ∉ F} ⊕ ↥F,
            block (M_split - L_pad) (Sum.inl c) v = block M c.1 (e v) := fun v => by
          ext a b
          rcases v with c' | f'
          · change M (c.1, a) (c'.1, b) - 0 = M (c.1, a) (c'.1, b); exact sub_zero _
          · change M (c.1, a) (f'.1, b) - 0 = M (c.1, a) (f'.1, b); exact sub_zero _
        rw [hdiag]
        have hsum_le : (∑ v ∈ Finset.univ.erase (Sum.inl c),
              ‖block (M_split - L_pad) (Sum.inl c) v‖) ≤
            ∑ w ∈ Finset.univ.erase c.1, ‖block M c.1 w‖ := by
          simp_rw [hoff]
          calc (∑ v ∈ Finset.univ.erase (Sum.inl c), ‖block M c.1 (e v)‖)
              = ∑ w ∈ (Finset.univ.erase (Sum.inl c)).image e, ‖block M c.1 w‖ :=
                  (Finset.sum_image (f := fun w => ‖block M c.1 w‖)
                    fun _ _ _ _ h => e.injective h).symm
            _ ≤ ∑ w ∈ Finset.univ.erase c.1, ‖block M c.1 w‖ := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
                  intro w hw; rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
                  exact Finset.mem_erase.mpr
                    ⟨fun hEq => (Finset.mem_erase.mp hv).1 (e.injective hEq), Finset.mem_univ _⟩
        have hsc_le : (∑ v ∈ Finset.univ.erase (Sum.inl c),
              ‖block (M_split - L_pad) (Sum.inl c) v‖) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
            (∑ w ∈ Finset.univ.erase c.1, ‖block M c.1 w‖) • 1 := by
          rw [Matrix.le_iff, ← sub_smul]; exact posSemidef_real_smul_one (sub_nonneg.mpr hsum_le)
        exact hsc_le.trans (hM.2 c.1)
      · have hL_off : ∀ f₁ f₂ : ↥F, f₁ ≠ f₂ → block L f₁ f₂ = block M f₁.1 f₂.1 := by
          intro f₁ f₂ hf12
          have hMF_blk := congrArg (fun N => block N f₁ f₂) hMF_eq
          have hX0 : block X f₁ f₂ = 0 := hX_diag f₁ f₂ hf12
          rw [block_add, hX0, zero_add] at hMF_blk
          exact hMF_blk.symm
        have hdiag_blk : block (M_split - L_pad) (Sum.inr f) (Sum.inr f) = block X f f := by
          ext a b
          have hMF_blk := congrFun (congrFun (congrArg (fun N => block N f f) hMF_eq) a) b
          change M (f.1, a) (f.1, b) - L (f, a) (f, b) = X (f, a) (f, b)
          change M (f.1, a) (f.1, b) = X (f, a) (f, b) + L (f, a) (f, b) at hMF_blk
          rw [hMF_blk]; ring
        have hsum_split : (∑ v ∈ Finset.univ.erase (Sum.inr f),
              ‖block (M_split - L_pad) (Sum.inr f) v‖) +
            ∑ f' ∈ Finset.univ.erase f, ‖block M_F f f'‖ ≤
            ∑ w ∈ Finset.univ.erase f.1, ‖block M f.1 w‖ := by
          have h_inr0 : ∀ f' : ↥F, f' ≠ f →
              block (M_split - L_pad) (Sum.inr f) (Sum.inr f') = 0 := fun f' hf' => by
            rw [block_sub]
            have h1 : block M_split (Sum.inr f) (Sum.inr f') = block M f.1 f'.1 := by
              ext a b; rfl
            have h2 : block L_pad (Sum.inr f) (Sum.inr f') = block L f f' := by
              ext a b; rfl
            rw [h1, h2, hL_off f f' hf'.symm, sub_self]
          have h_inl : ∀ c : {v : V // v ∉ F},
              block (M_split - L_pad) (Sum.inr f) (Sum.inl c) = block M f.1 c.1 := fun c => by
            ext a b
            change M (f.1, a) (c.1, b) - 0 = M (f.1, a) (c.1, b)
            exact sub_zero _
          have hsum_left : (∑ v ∈ Finset.univ.erase (Sum.inr f),
                ‖block (M_split - L_pad) (Sum.inr f) v‖) =
              ∑ c : {v : V // v ∉ F}, ‖block M f.1 c.1‖ := by
            have hsplit_sum : (∑ v : {v : V // v ∉ F} ⊕ ↥F,
                  (if v = Sum.inr f then 0 else ‖block (M_split - L_pad) (Sum.inr f) v‖)) =
                ∑ v ∈ Finset.univ.erase (Sum.inr f), ‖block (M_split - L_pad) (Sum.inr f) v‖ := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inr f))]
              simp only [↓reduceIte, zero_add]
              exact Finset.sum_congr rfl fun v hv => by
                simp [(Finset.mem_erase.mp hv).1]
            rw [← hsplit_sum, Fintype.sum_sum_type]
            have h2zero : (∑ f' : ↥F,
                if (Sum.inr f' : {v : V // v ∉ F} ⊕ ↥F) = Sum.inr f then 0
                else ‖block (M_split - L_pad) (Sum.inr f) (Sum.inr f')‖) = 0 :=
              Finset.sum_eq_zero fun f' _ => by
                by_cases hff : f' = f
                · simp [hff]
                · simp [hff, h_inr0 f' hff]
            rw [h2zero, add_zero]
            refine Finset.sum_congr rfl fun c _ => by simp [h_inl c]
          rw [hsum_left]
          have h_total : (∑ c : {v : V // v ∉ F}, ‖block M f.1 c.1‖) +
              (∑ f' ∈ Finset.univ.erase f, ‖block M_F f f'‖) =
              ∑ w ∈ Finset.univ.erase f.1, ‖block M f.1 w‖ := by
            have hM_sum := Fintype.sum_equiv e (fun v => if e v = f.1 then 0 else ‖block M f.1 (e v)‖)
              (fun w => if w = f.1 then 0 else ‖block M f.1 w‖) (fun _ => rfl)
            have hRHS : (∑ w : V, if w = f.1 then 0 else ‖block M f.1 w‖) =
                ∑ w ∈ Finset.univ.erase f.1, ‖block M f.1 w‖ := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f.1)]
              simp only [↓reduceIte, zero_add]
              exact Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1]
            rw [← hRHS, ← hM_sum, Fintype.sum_sum_type]
            have h1 : (∑ c : {v : V // v ∉ F},
                  if e (Sum.inl c) = f.1 then 0 else ‖block M f.1 (e (Sum.inl c))‖) =
                ∑ c : {v : V // v ∉ F}, ‖block M f.1 c.1‖ := Finset.sum_congr rfl fun c _ => by
              have hne : c.1 ≠ f.1 := fun hEq => c.2 (hEq ▸ f.2)
              simp [e, complementSplitEquiv, hne]
            have h2 : (∑ f' : ↥F,
                  if e (Sum.inr f') = f.1 then 0 else ‖block M f.1 (e (Sum.inr f'))‖) =
                ∑ f' ∈ Finset.univ.erase f, ‖block M_F f f'‖ := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f)]
              have hz : (if e (Sum.inr f) = f.1 then 0 else ‖block M f.1 (e (Sum.inr f))‖) = 0 := by
                simp [e, complementSplitEquiv]
              rw [hz, zero_add]
              exact Finset.sum_congr rfl fun f' hf' => by
                have hne : f'.1 ≠ f.1 := fun hEq => (Finset.mem_erase.mp hf').1 (Subtype.ext hEq)
                change (if f'.1 = f.1 then 0 else ‖block M f.1 f'.1‖) = ‖block M_F f f'‖
                split_ifs with hEq
                · exact absurd hEq hne
                · rfl
            rw [h1, h2]
          exact h_total.le
        rw [hdiag_blk, hX_blk f]
        have hMF_diag : block M_F f f = block M f.1 f.1 := rfl
        rw [hMF_diag, Matrix.le_iff]
        have hdiff_eq : block M f.1 f.1 -
            (∑ f' ∈ Finset.univ.erase f, ‖block M_F f f'‖) • (1 : Matrix (Fin r) (Fin r) ℂ) -
            (∑ v ∈ Finset.univ.erase (Sum.inr f),
              ‖block (M_split - L_pad) (Sum.inr f) v‖) • (1 : Matrix (Fin r) (Fin r) ℂ) =
            (block M f.1 f.1 -
              (∑ w ∈ Finset.univ.erase f.1, ‖block M f.1 w‖) • (1 : Matrix (Fin r) (Fin r) ℂ)) +
            (∑ w ∈ Finset.univ.erase f.1, ‖block M f.1 w‖ -
              ((∑ v ∈ Finset.univ.erase (Sum.inr f),
                  ‖block (M_split - L_pad) (Sum.inr f) v‖) +
                ∑ f' ∈ Finset.univ.erase f, ‖block M_F f f'‖)) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
          simp only [sub_smul, add_smul]
          abel
        rw [hdiff_eq]
        exact (Matrix.le_iff.mp (hM.2 f.1)).add
          (posSemidef_real_smul_one (sub_nonneg.mpr hsum_split))
    have hML_psd : (M_split - L_pad).PosSemidef := hML_bdd.posSemidef
    have hM_split_pd : M_split.PosDef :=
      (posDef_submatrix_equiv_iff (Equiv.prodCongr e (Equiv.refl (Fin r)))).mpr hM_pd
    have h11_pd : (block₁₁ M_split).PosDef := posDef_principalSubmatrix hM_split_pd Sum.inl_injective
    refine posSemidef_of_re_dotProduct_nonneg ((schurComp_isHermitian hM_split_pd.1).sub hL_bdd.1) fun y => ?_
    let x : {v : V // v ∉ F} × Fin r → ℂ := -(((block₁₁ M_split)⁻¹ * block₁₂ M_split) *ᵥ y)
    have hvar := schurComp_quadratic_form hM_split_pd.1 h11_pd.isUnit x y
    have hzero : x + ((block₁₁ M_split)⁻¹ * block₁₂ M_split) *ᵥ y = 0 := neg_add_cancel _
    rw [hzero, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hvar
    have hLquad : star (Sum.elim x y) ⬝ᵥ
        (L_pad.submatrix (blockSumEquiv {v : V // v ∉ F} ↥F r)
          (blockSumEquiv {v : V // v ∉ F} ↥F r) *ᵥ Sum.elim x y) = star y ⬝ᵥ (L *ᵥ y) := by
      have hLmul : L_pad.submatrix (blockSumEquiv {v : V // v ∉ F} ↥F r)
          (blockSumEquiv {v : V // v ∉ F} ↥F r) = Matrix.fromBlocks 0 0 0 L := by
        ext (a | a) (b | b) <;> rfl
      rw [hLmul]
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    have hdiff_nn : 0 ≤ RCLike.re (star (Sum.elim x y) ⬝ᵥ
        ((M_split - L_pad).submatrix (blockSumEquiv {v : V // v ∉ F} ↥F r)
          (blockSumEquiv {v : V // v ∉ F} ↥F r) *ᵥ Sum.elim x y)) :=
      ((posSemidef_submatrix_equiv_iff (blockSumEquiv _ _ r)).mpr hML_psd).re_dotProduct_nonneg _
    rw [show (M_split - L_pad).submatrix (blockSumEquiv _ _ r) (blockSumEquiv _ _ r) =
          M_split.submatrix (blockSumEquiv _ _ r) (blockSumEquiv _ _ r) -
          L_pad.submatrix (blockSumEquiv _ _ r) (blockSumEquiv _ _ r) from rfl,
      Matrix.sub_mulVec, dotProduct_sub, map_sub, hvar, hLquad] at hdiff_nn
    simpa only [schurCompKeeping, Matrix.sub_mulVec, dotProduct_sub, map_sub] using hdiff_nn
  refine ⟨X, L, Z, k, rfl, hMF_eq, hX_diag, hX_pd, hL_bdd, hX_approx hα, rfl, hZ_pd, ?_, ?_⟩
  · rw [hMF_eq]; exact sub_nonneg.mpr hZ_lb
  · have h1 : Z⁻¹ - M_F ≤ C_bnd • L := by
      have h1' : Z⁻¹ - (X + L) ≤ C_bnd • L := by
        have hsub := sub_le_sub_right hZ_ub (X + L)
        have hrhs : X + (1 + C_bnd) • L - (X + L) = C_bnd • L := by
          rw [add_smul, one_smul]; abel
        exact hsub.trans_eq hrhs
      dsimp only [M_F]
      rw [hMF_eq]
      exact h1'
    have h2 : C_bnd • L ≤ C_bnd • schurCompKeeping M F := by
      rw [Matrix.le_iff, ← smul_sub]
      have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ (k + 1) := by
        have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hC_nn : 0 ≤ C_bnd :=
        div_nonneg (mul_nonneg (pow_nonneg (by norm_num) k) (by norm_num)) hden_pos.le
      exact (Matrix.le_iff.mp hL_le_sc).smul hC_nn
    have hM_split_pd : (M.submatrix (Prod.map (complementSplitEquiv F) id)
        (Prod.map (complementSplitEquiv F) id)).PosDef :=
      (posDef_submatrix_equiv_iff
        (Equiv.prodCongr (complementSplitEquiv F) (Equiv.refl (Fin r)))).mpr hM_pd
    have hsc_psd : (schurCompKeeping M F).PosSemidef :=
      schurComp_posSemidef_of_posDef hM_split_pd.posSemidef
        (posDef_principalSubmatrix hM_split_pd Sum.inl_injective)
    have h3 : C_bnd • schurCompKeeping M F ≤ ε • schurCompKeeping M F := by
      rw [Matrix.le_iff, ← sub_smul]; exact hsc_psd.smul (sub_nonneg.mpr hC_le_ε)
    exact h1.trans (h2.trans h3)

end JacobiAlphaBDD

/-! ## Section 4: Block-Elimination Squaring Identity and `α`-Amplification (`Lemma G.8`) -/

section SchurSquare

/-- **Squaring Inverse Identity (`KLPSS '16`, Eq. (19) / `[PS14]`):**
For matrices `D, A : Matrix K K ℂ` with `D`, `D - A`, and `D - A * D⁻¹ * A` invertible,
`(D - A)⁻¹ = (1/2 : ℂ) • (D⁻¹ + (1 + D⁻¹ * A) * (D - A * D⁻¹ * A)⁻¹ * (1 + A * D⁻¹))`. -/
theorem matrix_sub_inv_square_identity {K : Type*} [Fintype K] [DecidableEq K]
    {D A : Matrix K K ℂ} (hD : IsUnit D) (hDA : IsUnit (D - A))
    (hS : IsUnit (D - A * D⁻¹ * A)) :
    (D - A)⁻¹ = (1 / 2 : ℂ) •
      (D⁻¹ + (1 + D⁻¹ * A) * (D - A * D⁻¹ * A)⁻¹ * (1 + A * D⁻¹)) := by
  have := hD.invertible
  have := hDA.invertible
  have := hS.invertible
  have h1 : (D - A) * (1 + D⁻¹ * A) = D - A * D⁻¹ * A := by
    calc (D - A) * (1 + D⁻¹ * A)
        = D * 1 + D * (D⁻¹ * A) - A * 1 - A * (D⁻¹ * A) := by noncomm_ring
      _ = D + (D * D⁻¹) * A - A - A * D⁻¹ * A := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = D - A * D⁻¹ * A := by rw [Matrix.mul_inv_of_invertible D, Matrix.one_mul]; abel
  have h2 : (D - A) * D⁻¹ = 1 - A * D⁻¹ := by
    rw [Matrix.sub_mul, Matrix.mul_inv_of_invertible D]
  have h3 : (D - A) * ((1 + D⁻¹ * A) * (D - A * D⁻¹ * A)⁻¹ * (1 + A * D⁻¹)) = 1 + A * D⁻¹ := by
    calc (D - A) * ((1 + D⁻¹ * A) * (D - A * D⁻¹ * A)⁻¹ * (1 + A * D⁻¹))
        = ((D - A) * (1 + D⁻¹ * A)) * (D - A * D⁻¹ * A)⁻¹ * (1 + A * D⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = ((D - A * D⁻¹ * A) * (D - A * D⁻¹ * A)⁻¹) * (1 + A * D⁻¹) := by rw [h1]
      _ = 1 + A * D⁻¹ := by rw [Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hmul : (D - A) * (D⁻¹ + (1 + D⁻¹ * A) * (D - A * D⁻¹ * A)⁻¹ * (1 + A * D⁻¹)) =
      (2 : ℂ) • (1 : Matrix K K ℂ) := by
    rw [Matrix.mul_add, h2, h3, two_smul]; abel
  have hleft := congrArg (fun M => (D - A)⁻¹ * M) hmul
  rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible (D - A), Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at hleft
  have hhalf := congrArg (fun M => (1 / 2 : ℂ) • M) hleft
  rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at hhalf
  exact hhalf.symm

/-- **Ideal Block-Elimination Squared Matrix (`KLPSS '16`, Eq. (10)):**
Given a partitioned matrix `M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ` and splitting
`block₁₁ M = D - A`, defines the squared matrix `M₂` whose top-left block is
`(1/2) • (D - A * D⁻¹ * A)`. -/
noncomputable def schurSquareMatrix {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F]
    [DecidableEq C] {r : ℕ}
    (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ)
    (D A : Matrix (F × Fin r) (F × Fin r) ℂ) :
    Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ :=
  fun p q => match p.1, q.1 with
  | Sum.inl f₁, Sum.inl f₂ => ((1 / 2 : ℂ) • (D - A * D⁻¹ * A)) (f₁, p.2) (f₂, q.2)
  | Sum.inl f₁, Sum.inr c₂ =>
      ((1 / 2 : ℂ) • (((1 : Matrix (F × Fin r) (F × Fin r) ℂ) + A * D⁻¹) * block₁₂ M))
        (f₁, p.2) (c₂, q.2)
  | Sum.inr c₁, Sum.inl f₂ =>
      ((1 / 2 : ℂ) • (block₂₁ M * ((1 : Matrix (F × Fin r) (F × Fin r) ℂ) + D⁻¹ * A)))
        (c₁, p.2) (f₂, q.2)
  | Sum.inr c₁, Sum.inr c₂ =>
      ((1 / 2 : ℂ) • ((2 : ℂ) • block₂₂ M - block₂₁ M * D⁻¹ * block₁₂ M)) (c₁, p.2) (c₂, q.2)

/-- **Exact Schur Complement Preservation Under Squaring (`KLPSS '16`, Lemma G.8):**
If `block₁₁ M = D - A` and `D`, `D - A`, and `D - A * D⁻¹ * A` are invertible, then
`schurComp (schurSquareMatrix M D A) = schurComp M`. -/
theorem schurSquare_block_identity {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ}
    {D A : Matrix (F × Fin r) (F × Fin r) ℂ}
    (h11 : block₁₁ M = D - A) (hD : IsUnit D) (hDA : IsUnit (D - A))
    (hS : IsUnit (D - A * D⁻¹ * A)) :
    schurComp (schurSquareMatrix M D A) = schurComp M := by
  let M₂ := schurSquareMatrix M D A
  let S := D - A * D⁻¹ * A
  have hb11 : block₁₁ M₂ = (1 / 2 : ℂ) • S := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  have hb12 : block₁₂ M₂ = (1 / 2 : ℂ) • ((1 + A * D⁻¹) * block₁₂ M) := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  have hb21 : block₂₁ M₂ = (1 / 2 : ℂ) • (block₂₁ M * (1 + D⁻¹ * A)) := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  have hb22 : block₂₂ M₂ = (1 / 2 : ℂ) • ((2 : ℂ) • block₂₂ M - block₂₁ M * D⁻¹ * block₁₂ M) := by
    ext ⟨i, a⟩ ⟨j, b⟩; rfl
  have := hS.invertible
  have h11_inv : (block₁₁ M₂)⁻¹ = (2 : ℂ) • S⁻¹ := by
    rw [hb11]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    exact Matrix.mul_inv_of_invertible S
  rw [schurComp, hb22, hb21, h11_inv, hb12]
  have hmid : ((1 / 2 : ℂ) • (block₂₁ M * (1 + D⁻¹ * A))) * ((2 : ℂ) • S⁻¹) *
      ((1 / 2 : ℂ) • ((1 + A * D⁻¹) * block₁₂ M)) =
      (1 / 2 : ℂ) • (block₂₁ M * ((1 + D⁻¹ * A) * S⁻¹ * (1 + A * D⁻¹)) * block₁₂ M) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    norm_num
  rw [hmid, ← smul_sub]
  have hid := matrix_sub_inv_square_identity hD hDA hS
  rw [schurComp, h11, hid]
  calc (1 / 2 : ℂ) • ((2 : ℂ) • block₂₂ M - block₂₁ M * D⁻¹ * block₁₂ M -
        block₂₁ M * ((1 + D⁻¹ * A) * S⁻¹ * (1 + A * D⁻¹)) * block₁₂ M)
      = (1 / 2 : ℂ) • ((2 : ℂ) • block₂₂ M -
          block₂₁ M * (D⁻¹ + (1 + D⁻¹ * A) * S⁻¹ * (1 + A * D⁻¹)) * block₁₂ M) := by
            congr 1
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
            abel
    _ = block₂₂ M -
          block₂₁ M * ((1 / 2 : ℂ) • (D⁻¹ + (1 + D⁻¹ * A) * S⁻¹ * (1 + A * D⁻¹))) * block₁₂ M := by
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul,
              show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- **Squaring `α`-Amplification (`KLPSS '16`, Lemma G.2 / Section 3.2):**
If `D` is block-diagonal positive definite, `A` is Hermitian with zero diagonal blocks, and
`D - A` is `α-bDD` (`α ≥ 0`), then `D - A * D⁻¹ * A` is `((α + 1)^2 - 1)-bDD`. -/
theorem schurSquare_alphaBDD_amplification {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {α : ℝ} (hα : 0 ≤ α) {D A : Matrix (V × Fin r) (V × Fin r) ℂ}
    (hD_diag : IsBlockDiag D) (hD_pd : D.PosDef) (hA_herm : A.IsHermitian)
    (hA_diag0 : ∀ i : V, block A i i = 0) (hM : IsAlphaBDD α (D - A)) :
    IsAlphaBDD ((α + 1) ^ 2 - 1) (D - A * D⁻¹ * A) := by
  have hAD_herm : (A * D⁻¹ * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA_herm.eq,
      hD_pd.1.inv.eq, Matrix.mul_assoc]
  refine ⟨hD_pd.1.sub hAD_herm, fun i => ?_⟩
  have hD_eq : D = blockDiag fun j => block D j j := block_ext fun u v => by
    by_cases huv : u = v
    · subst huv; simp
    · simp [hD_diag u v huv, huv]
  have hD_bpd : ∀ j : V, (block D j j).PosDef :=
    posDef_blockDiag_iff.mp (hD_eq ▸ hD_pd)
  have hD_inv : D⁻¹ = blockDiag fun j => (block D j j)⁻¹ := by
    conv_lhs => rw [hD_eq]
    exact blockDiag_inv fun j => (hD_bpd j).isUnit
  have hADinv : ∀ u j : V, block (A * D⁻¹) u j = block A u j * (block D j j)⁻¹ := fun u j => by
    rw [block_mul, hD_inv, Finset.sum_eq_single j]
    · simp only [block_blockDiag, ↓reduceIte]
    · intro k _ hkj; simp only [block_blockDiag, hkj, ↓reduceIte, Matrix.mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hADinvA : ∀ u w : V,
      block (A * D⁻¹ * A) u w = ∑ j : V, block A u j * (block D j j)⁻¹ * block A j w :=
    fun u w => by
      rw [block_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hADinv u j]
  let s : V → ℝ := fun j => ∑ k ∈ Finset.univ.erase j, ‖block A j k‖
  have hs_nn : ∀ j : V, 0 ≤ s j := fun j => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs_all : ∀ j : V, (∑ k : V, ‖block A j k‖) = s j := fun j => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hA_diag0 j, norm_zero, zero_add]
  have hM_row : ∀ j : V,
      ((1 + α) * s j) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤ block D j j := fun j => by
    have hmj := hM.2 j
    have hdiag_eq : block (D - A) j j = block D j j := by rw [block_sub, hA_diag0 j, sub_zero]
    have hsum_eq : (∑ k ∈ Finset.univ.erase j, ‖block (D - A) j k‖) = s j :=
      Finset.sum_congr rfl fun k hk => by
        rw [block_sub, hD_diag j k (Finset.mem_erase.mp hk).1.symm, zero_sub, norm_neg]
    rwa [hdiag_eq, hsum_eq] at hmj
  have h1α_pos : 0 < 1 + α := by linarith
  have hinv_row : ∀ j : V, ‖(block D j j)⁻¹‖ * s j ≤ 1 / (1 + α) := fun j => by
    by_cases hs0 : s j = 0
    · rw [hs0, mul_zero]; positivity
    · have hs_pos : 0 < s j := lt_of_le_of_ne (hs_nn j) (Ne.symm hs0)
      have hn := (posDef_and_inv_norm_le_of_smul_one_le (mul_pos h1α_pos hs_pos) (hM_row j)).2.2.2
      calc ‖(block D j j)⁻¹‖ * s j
          ≤ ((1 + α) * s j)⁻¹ * s j := mul_le_mul_of_nonneg_right hn (hs_nn j)
        _ = 1 / (1 + α) := by field_simp
  have hsum_ADinvA : (∑ k : V, ‖block (A * D⁻¹ * A) i k‖) ≤ s i / (1 + α) := by
    calc (∑ k : V, ‖block (A * D⁻¹ * A) i k‖)
        ≤ ∑ k : V, ∑ j : V, ‖block A i j * (block D j j)⁻¹ * block A j k‖ :=
            Finset.sum_le_sum fun k _ => by rw [hADinvA i k]; exact norm_sum_le _ _
      _ ≤ ∑ k : V, ∑ j : V, ‖block A i j‖ * (‖(block D j j)⁻¹‖ * ‖block A j k‖) :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => by
              have h1 := Matrix.l2_opNorm_mul (block A i j * (block D j j)⁻¹) (block A j k)
              have h2 := Matrix.l2_opNorm_mul (block A i j) ((block D j j)⁻¹)
              calc ‖block A i j * (block D j j)⁻¹ * block A j k‖
                  ≤ ‖block A i j * (block D j j)⁻¹‖ * ‖block A j k‖ := h1
                _ ≤ (‖block A i j‖ * ‖(block D j j)⁻¹‖) * ‖block A j k‖ :=
                      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
                _ = ‖block A i j‖ * (‖(block D j j)⁻¹‖ * ‖block A j k‖) := mul_assoc _ _ _
      _ = ∑ j : V, ‖block A i j‖ * (‖(block D j j)⁻¹‖ * ∑ k : V, ‖block A j k‖) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by simp_rw [← Finset.mul_sum]
      _ = ∑ j : V, ‖block A i j‖ * (‖(block D j j)⁻¹‖ * s j) := by simp_rw [hs_all]
      _ ≤ ∑ j : V, ‖block A i j‖ * (1 / (1 + α)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hinv_row j) (norm_nonneg _)
      _ = s i / (1 + α) := by rw [← Finset.sum_mul, hs_all i]; ring
  let d : ℝ := ‖block (A * D⁻¹ * A) i i‖
  let off : ℝ := ∑ k ∈ Finset.univ.erase i, ‖block (D - A * D⁻¹ * A) i k‖
  have hoff_eq : off = ∑ k ∈ Finset.univ.erase i, ‖block (A * D⁻¹ * A) i k‖ :=
    Finset.sum_congr rfl fun k hk => by
      rw [block_sub, hD_diag i k (Finset.mem_erase.mp hk).1.symm, zero_sub, norm_neg]
  have hd_off_le : d + off ≤ s i / (1 + α) := by
    rw [hoff_eq]
    dsimp only [d]
    rw [Finset.add_sum_erase Finset.univ (fun k => ‖block (A * D⁻¹ * A) i k‖) (Finset.mem_univ i)]
    exact hsum_ADinvA
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hoff_nn : 0 ≤ off := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1α_sq : (1 : ℝ) ≤ (1 + α) ^ 2 := by nlinarith
  have hscalar : d + (1 + ((α + 1) ^ 2 - 1)) * off ≤ (1 + α) * s i := by
    have hclear : (1 + α) * (d + off) ≤ s i := (le_div_iff₀' h1α_pos).mp hd_off_le
    calc d + (1 + ((α + 1) ^ 2 - 1)) * off
        = d + (1 + α) ^ 2 * off := by ring
      _ ≤ (1 + α) ^ 2 * d + (1 + α) ^ 2 * off := by nlinarith
      _ = (1 + α) * ((1 + α) * (d + off)) := by ring
      _ ≤ (1 + α) * s i := mul_le_mul_of_nonneg_left hclear h1α_pos.le
  have h_off_bnd : ((1 + ((α + 1) ^ 2 - 1)) * off) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      ((1 + α) * s i - d) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact posSemidef_real_smul_one (by linarith)
  have h_diag_bnd : ((1 + α) * s i - d) • (1 : Matrix (Fin r) (Fin r) ℂ) ≤
      block (D - A * D⁻¹ * A) i i := by
    have hnorm := hermitian_le_norm_smul_one (isHermitian_block_diag hAD_herm i)
    rw [block_sub, sub_smul]
    exact sub_le_sub (hM_row i) hnorm
  exact h_off_bnd.trans h_diag_bnd

end SchurSquare

end PNP.KLPSS16AlphaBDDAndJacobiInverseCore
