/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kozen94KleeneAlgebraCore
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sum

/-!
# Kozen (1994) Matrix Kleene Algebra Theorem (`Mat_n(K)`)

This module formalizes Dexter Kozen's Matrix Kleene Algebra Theorem from
*"A Completeness Theorem for Kleene Algebras and the Algebra of Regular Events"*,
*Information and Computation* 110(2):366–390 (May 1994), `doi:10.1006/inco.1994.1037`.

## Main Results

1. **Entrywise Matrix Order & Vector/Rectangular Induction:** Characterizes `kleeneLE` entrywise
   on rectangular matrices `Matrix α β K`, and lifts square-matrix `star_ind_left` / `star_ind_right`
   to column vectors (`mat_star_ind_left_vec`), row vectors (`mat_star_ind_right_vec`), and
   arbitrary rectangular matrices (`mat_star_ind_left_rect`, `mat_star_ind_right_rect`).
2. **Block `2 × 2` Kleene Star Closure (`block2x2_kleeneAlg`):** For any finite index types `α, β`
   such that `Matrix α α K` and `Matrix β β K` are Kleene algebras, the block matrix
   `M = [[A, B], [C, D]]` over `α ⊕ β` has Kleene star
   `M⋆ = [[F⋆, F⋆ B D⋆], [D⋆ C F⋆, D⋆ + D⋆ C F⋆ B D⋆]]` where `F = A + B D⋆ C`,
   satisfying all four Kozen axioms.
3. **Kozen's Matrix Kleene Algebra Theorem (`kozen94_matrix_kleene_algebra`):** Every square matrix
   ring `MatKA n K := Matrix (Fin n) (Fin n) K` over a Kleene algebra `K` is a Kleene algebra,
   and every split `Fin (m + k) ≃ Fin m ⊕ Fin k` agrees with the block `2 × 2` formula.
4. **Linear-System Least-Solution Theorem (`kozen94_linear_system_least_solution`):** For every
   `M : MatKA n K` and `v : Fin n → K`, `M⋆ *ᵥ v` is the unique least solution of
   `v + M *ᵥ x ≤ₖ x`.
5. **Rectangular Matrix Bisimulation (`kozen94_matrix_bisimulation`):** For any finite index sets
   `Q₁, Q₂`, `M₁ * X = X * M₂ → M₁⋆ * X = X * M₂⋆`.
6. **Homomorphism Commutation (`matStar_map_hom`):** Any `KleeneHom K₁ K₂` commutes entrywise with
   matrix Kleene star.
-/

namespace PNP.Kozen94MatrixKleeneCore

open PNP.Kozen94KleeneAlgebraCore

universe u v

/-- Square `n × n` matrices over a Kleene algebra `K`. -/
abbrev MatKA (n : ℕ) (K : Type u) := Matrix (Fin n) (Fin n) K

section RectangularOrder

variable {K : Type u} [Semiring K]
variable {α β γ : Type*}

/-- Entrywise characterization of `kleeneLE` on rectangular matrices `Matrix α β K`. -/
theorem mat_kleeneLE_iff {A B : Matrix α β K} :
    A ≤ₖ B ↔ ∀ i j, A i j ≤ₖ B i j := by
  constructor
  · intro h i j
    exact congrFun (congrFun h i) j
  · intro h
    ext i j
    exact h i j

/-- Block decomposition of `kleeneLE` on `Matrix.fromBlocks`. -/
theorem fromBlocks_kleeneLE_iff
    {A₁ A₂ : Matrix α α K} {B₁ B₂ : Matrix α β K}
    {C₁ C₂ : Matrix β α K} {D₁ D₂ : Matrix β β K} :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ ≤ₖ Matrix.fromBlocks A₂ B₂ C₂ D₂ ↔
      A₁ ≤ₖ A₂ ∧ B₁ ≤ₖ B₂ ∧ C₁ ≤ₖ C₂ ∧ D₁ ≤ₖ D₂ := by
  unfold kleeneLE
  rw [Matrix.fromBlocks_add, Matrix.fromBlocks_inj]

/-- Transitivity of `kleeneLE` on rectangular matrices. -/
theorem mat_kleeneLE_trans {A B C : Matrix α β K} (hAB : A ≤ₖ B) (hBC : B ≤ₖ C) : A ≤ₖ C :=
  mat_kleeneLE_iff.mpr fun i j =>
    kleeneLE_trans (mat_kleeneLE_iff.mp hAB i j) (mat_kleeneLE_iff.mp hBC i j)

instance : Trans (kleeneLE (K := Matrix α β K)) (kleeneLE (K := Matrix α β K))
    (kleeneLE (K := Matrix α β K)) where
  trans := mat_kleeneLE_trans

/-- Antisymmetry of `kleeneLE` on rectangular matrices. -/
theorem mat_kleeneLE_antisymm {A B : Matrix α β K} (hAB : A ≤ₖ B) (hBA : B ≤ₖ A) : A = B := by
  ext i j
  exact kleeneLE_antisymm (mat_kleeneLE_iff.mp hAB i j) (mat_kleeneLE_iff.mp hBA i j)

/-- The zero matrix is below every matrix under `kleeneLE`. -/
theorem mat_zero_kleeneLE (A : Matrix α β K) : (0 : Matrix α β K) ≤ₖ A :=
  mat_kleeneLE_iff.mpr fun i j => zero_kleeneLE (A i j)

variable [KleeneAlg K]

/-- Reflexivity of `kleeneLE` on rectangular matrices. -/
theorem mat_kleeneLE_refl (A : Matrix α β K) : A ≤ₖ A :=
  mat_kleeneLE_iff.mpr fun i j => kleeneLE_refl (A i j)

/-- Join characterization of matrix addition under `kleeneLE`. -/
theorem mat_add_kleeneLE_iff {A B C : Matrix α β K} : A + B ≤ₖ C ↔ A ≤ₖ C ∧ B ≤ₖ C := by
  simp only [mat_kleeneLE_iff, Matrix.add_apply, add_kleeneLE_iff, forall_and]

/-- Left summand inequality for matrices. -/
theorem mat_kleeneLE_add_left (A B : Matrix α β K) : A ≤ₖ A + B :=
  mat_kleeneLE_iff.mpr fun i j => kleeneLE_add_left (A i j) (B i j)

/-- Right summand inequality for matrices. -/
theorem mat_kleeneLE_add_right (A B : Matrix α β K) : B ≤ₖ A + B :=
  mat_kleeneLE_iff.mpr fun i j => kleeneLE_add_right (A i j) (B i j)

/-- Addition of rectangular matrices is monotone under `kleeneLE`. -/
theorem mat_kleeneLE_add_mono {A₁ A₂ B₁ B₂ : Matrix α β K}
    (hA : A₁ ≤ₖ A₂) (hB : B₁ ≤ₖ B₂) : A₁ + B₁ ≤ₖ A₂ + B₂ :=
  mat_kleeneLE_iff.mpr fun i j =>
    kleeneLE_add_mono (mat_kleeneLE_iff.mp hA i j) (mat_kleeneLE_iff.mp hB i j)

/-- Rectangular matrix multiplication is monotone in both factors under `kleeneLE`. -/
theorem mat_kleeneLE_mul_mono [Fintype β] [DecidableEq β]
    {A₁ A₂ : Matrix α β K} {B₁ B₂ : Matrix β γ K}
    (hA : A₁ ≤ₖ A₂) (hB : B₁ ≤ₖ B₂) : A₁ * B₁ ≤ₖ A₂ * B₂ := by
  rw [mat_kleeneLE_iff]
  intro i j
  simp only [Matrix.mul_apply]
  exact finset_sum_kleeneLE_mono Finset.univ _ _ fun k _ =>
    kleeneLE_mul_mono (mat_kleeneLE_iff.mp hA i k) (mat_kleeneLE_iff.mp hB k j)

/-- Left multiplication of rectangular matrices is monotone under `kleeneLE`. -/
theorem mat_kleeneLE_mul_left [Fintype β] [DecidableEq β]
    (A : Matrix α β K) {B₁ B₂ : Matrix β γ K} (hB : B₁ ≤ₖ B₂) : A * B₁ ≤ₖ A * B₂ :=
  mat_kleeneLE_mul_mono (mat_kleeneLE_refl A) hB

/-- Right multiplication of rectangular matrices is monotone under `kleeneLE`. -/
theorem mat_kleeneLE_mul_right [Fintype β] [DecidableEq β]
    {A₁ A₂ : Matrix α β K} (hA : A₁ ≤ₖ A₂) (B : Matrix β γ K) : A₁ * B ≤ₖ A₂ * B :=
  mat_kleeneLE_mul_mono hA (mat_kleeneLE_refl B)

end RectangularOrder

section RectangularInduction

variable {K : Type u} [Semiring K]
variable {α β γ : Type*} [Fintype α] [DecidableEq α]

/-- Lift square-matrix left induction to column vectors `α → K`. -/
theorem mat_star_ind_left_vec [KleeneAlg (Matrix α α K)]
    (M : Matrix α α K) (w x : α → K)
    (h : ∀ i, w i + (Matrix.mulVec M x) i ≤ₖ x i) :
    ∀ i, (Matrix.mulVec (M⋆) w) i ≤ₖ x i := by
  intro i
  let Wsq : Matrix α α K := fun r _ => w r
  let Xsq : Matrix α α K := fun r _ => x r
  have hsq : Wsq + M * Xsq ≤ₖ Xsq := by
    rw [mat_kleeneLE_iff]
    intro r c
    rw [Matrix.add_apply, Matrix.mul_apply]
    simpa only [Wsq, Xsq, Matrix.mulVec, dotProduct] using h r
  have hind := KleeneAlg.star_ind_left M Wsq Xsq hsq
  have hi := mat_kleeneLE_iff.mp hind i i
  rw [Matrix.mul_apply] at hi
  simpa only [Wsq, Xsq, Matrix.mulVec, dotProduct] using hi

/-- Lift square-matrix right induction to row vectors `α → K`. -/
theorem mat_star_ind_right_vec [KleeneAlg (Matrix α α K)]
    (M : Matrix α α K) (w x : α → K)
    (h : ∀ j, w j + (Matrix.vecMul x M) j ≤ₖ x j) :
    ∀ j, (Matrix.vecMul w (M⋆)) j ≤ₖ x j := by
  intro j
  let Wsq : Matrix α α K := fun _ c => w c
  let Xsq : Matrix α α K := fun _ c => x c
  have hsq : Wsq + Xsq * M ≤ₖ Xsq := by
    rw [mat_kleeneLE_iff]
    intro r c
    rw [Matrix.add_apply, Matrix.mul_apply]
    simpa only [Wsq, Xsq, Matrix.vecMul, dotProduct] using h c
  have hind := KleeneAlg.star_ind_right M Wsq Xsq hsq
  have hj := mat_kleeneLE_iff.mp hind j j
  rw [Matrix.mul_apply] at hj
  simpa only [Wsq, Xsq, Matrix.vecMul, dotProduct] using hj

/-- Lift square-matrix left induction to arbitrary rectangular matrices `Matrix α γ K`. -/
theorem mat_star_ind_left_rect [KleeneAlg (Matrix α α K)]
    (M : Matrix α α K) (W X : Matrix α γ K)
    (h : W + M * X ≤ₖ X) : M⋆ * W ≤ₖ X := by
  rw [mat_kleeneLE_iff]
  intro i j
  have hj := mat_star_ind_left_vec M (fun r => W r j) (fun r => X r j) (fun r => by
    have hrc := mat_kleeneLE_iff.mp h r j
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hrc)
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj i

/-- Lift square-matrix right induction to arbitrary rectangular matrices `Matrix γ α K`. -/
theorem mat_star_ind_right_rect [KleeneAlg (Matrix α α K)]
    (M : Matrix α α K) (W X : Matrix γ α K)
    (h : W + X * M ≤ₖ X) : W * M⋆ ≤ₖ X := by
  rw [mat_kleeneLE_iff]
  intro i j
  have hi := mat_star_ind_right_vec M (fun c => W i c) (fun c => X i c) (fun c => by
    have hrc := mat_kleeneLE_iff.mp h i c
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hrc)
  simpa only [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hi j

variable [KleeneAlg K]

/-- Kozen's Rectangular Left Matrix Simulation Rule: `M₁ * X ≤ₖ X * M₂ → M₁⋆ * X ≤ₖ X * M₂⋆`. -/
theorem mat_star_sim_left [Fintype β] [DecidableEq β]
    [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    {M₁ : Matrix α α K} {M₂ : Matrix β β K} {X : Matrix α β K}
    (h : M₁ * X ≤ₖ X * M₂) : M₁⋆ * X ≤ₖ X * M₂⋆ := by
  apply mat_star_ind_left_rect M₁ X (X * M₂⋆)
  refine mat_add_kleeneLE_iff.mpr ⟨?_, ?_⟩
  · calc
      X = X * (1 : Matrix β β K) := (Matrix.mul_one X).symm
      _ ≤ₖ X * M₂⋆ := mat_kleeneLE_mul_left X (one_kleeneLE_star M₂)
  · calc
      M₁ * (X * M₂⋆) = (M₁ * X) * M₂⋆ := (Matrix.mul_assoc M₁ X (M₂⋆)).symm
      _ ≤ₖ (X * M₂) * M₂⋆ := mat_kleeneLE_mul_right h (M₂⋆)
      _ = X * (M₂ * M₂⋆) := Matrix.mul_assoc X M₂ (M₂⋆)
      _ ≤ₖ X * M₂⋆ := mat_kleeneLE_mul_left X (mul_star_kleeneLE_star M₂)

/-- Kozen's Rectangular Right Matrix Simulation Rule: `X * M₂ ≤ₖ M₁ * X → X * M₂⋆ ≤ₖ M₁⋆ * X`. -/
theorem mat_star_sim_right [Fintype β] [DecidableEq β]
    [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    {M₁ : Matrix α α K} {M₂ : Matrix β β K} {X : Matrix α β K}
    (h : X * M₂ ≤ₖ M₁ * X) : X * M₂⋆ ≤ₖ M₁⋆ * X := by
  apply mat_star_ind_right_rect M₂ X (M₁⋆ * X)
  refine mat_add_kleeneLE_iff.mpr ⟨?_, ?_⟩
  · calc
      X = (1 : Matrix α α K) * X := (Matrix.one_mul X).symm
      _ ≤ₖ M₁⋆ * X := mat_kleeneLE_mul_right (one_kleeneLE_star M₁) X
  · calc
      (M₁⋆ * X) * M₂ = M₁⋆ * (X * M₂) := Matrix.mul_assoc (M₁⋆) X M₂
      _ ≤ₖ M₁⋆ * (M₁ * X) := mat_kleeneLE_mul_left (M₁⋆) h
      _ = (M₁⋆ * M₁) * X := (Matrix.mul_assoc (M₁⋆) M₁ X).symm
      _ ≤ₖ M₁⋆ * X := mat_kleeneLE_mul_right (star_mul_kleeneLE_star M₁) X

/-- Kozen's Rectangular Matrix Bisimulation Theorem: `M₁ * X = X * M₂ → M₁⋆ * X = X * M₂⋆`. -/
theorem kozen94_matrix_bisimulation [Fintype β] [DecidableEq β]
    [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    {M₁ : Matrix α α K} {M₂ : Matrix β β K} {X : Matrix α β K}
    (h : M₁ * X = X * M₂) : M₁⋆ * X = X * M₂⋆ :=
  mat_kleeneLE_antisymm
    (mat_star_sim_left (h ▸ mat_kleeneLE_refl (M₁ * X)))
    (mat_star_sim_right (h ▸ mat_kleeneLE_refl (M₁ * X)))

end RectangularInduction

section Block2x2Construction

variable {K : Type u} [Semiring K] [KleeneAlg K]
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Kozen's recursive block-`2 × 2` Kleene star formula on `Matrix (α ⊕ β) (α ⊕ β) K`:
for `M = [[A, B], [C, D]]` and `F = A + B D⋆ C`,
`blockStar M = [[F⋆, F⋆ B D⋆], [D⋆ C F⋆, D⋆ + D⋆ C F⋆ B D⋆]]`. -/
def blockStar [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    (M : Matrix (α ⊕ β) (α ⊕ β) K) : Matrix (α ⊕ β) (α ⊕ β) K :=
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let C := M.toBlocks₂₁
  let D := M.toBlocks₂₂
  let F := A + B * D⋆ * C
  Matrix.fromBlocks (F⋆) (F⋆ * B * D⋆) (D⋆ * C * F⋆) (D⋆ + D⋆ * C * F⋆ * B * D⋆)

omit [KleeneAlg K] in
/-- Unfolding `blockStar` on an explicit `Matrix.fromBlocks A B C D`. -/
theorem blockStar_fromBlocks [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K) :
    blockStar (Matrix.fromBlocks A B C D) =
      let F := A + B * D⋆ * C
      Matrix.fromBlocks (F⋆) (F⋆ * B * D⋆) (D⋆ * C * F⋆) (D⋆ + D⋆ * C * F⋆ * B * D⋆) := by
  rfl

private theorem blockStar_unfold_left_aux [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K) :
    let F := A + B * D⋆ * C
    let S := Matrix.fromBlocks (F⋆) (F⋆ * B * D⋆) (D⋆ * C * F⋆) (D⋆ + D⋆ * C * F⋆ * B * D⋆)
    (1 : Matrix (α ⊕ β) (α ⊕ β) K) + Matrix.fromBlocks A B C D * S ≤ₖ S := by
  intro F S
  have h1 : (1 : Matrix (α ⊕ β) (α ⊕ β) K) = Matrix.fromBlocks 1 0 0 1 := by
    rw [Matrix.fromBlocks_one]
  rw [h1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, fromBlocks_kleeneLE_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1,1): 1 + (A * F⋆ + B * (D⋆ * C * F⋆)) ≤ₖ F⋆
    have hEq : A * F⋆ + B * (D⋆ * C * F⋆) = F * F⋆ := by
      simp only [F, Matrix.add_mul, Matrix.mul_assoc]
    rw [hEq]
    exact KleeneAlg.star_unfold_left F
  · -- (1,2): 0 + (A * (F⋆ * B * D⋆) + B * (D⋆ + D⋆ * C * F⋆ * B * D⋆)) ≤ₖ F⋆ * B * D⋆
    rw [zero_add]
    have hEq : A * (F⋆ * B * D⋆) + B * (D⋆ + D⋆ * C * F⋆ * B * D⋆) =
        (1 + F * F⋆) * B * D⋆ := by
      simp only [F, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
      ac_rfl
    rw [hEq, star_unfold_left_eq F]
    exact mat_kleeneLE_refl _
  · -- (2,1): 0 + (C * F⋆ + D * (D⋆ * C * F⋆)) ≤ₖ D⋆ * C * F⋆
    rw [zero_add]
    have hEq : C * F⋆ + D * (D⋆ * C * F⋆) = (1 + D * D⋆) * C * F⋆ := by
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [hEq, star_unfold_left_eq D]
    exact mat_kleeneLE_refl _
  · -- (2,2): 1 + (C * (F⋆ * B * D⋆) + D * (D⋆ + D⋆ * C * F⋆ * B * D⋆)) ≤ₖ D⋆ + D⋆ * C * F⋆ * B * D⋆
    have hEq : (1 : Matrix β β K) + (C * (F⋆ * B * D⋆) + D * (D⋆ + D⋆ * C * F⋆ * B * D⋆)) =
        (1 + D * D⋆) + (1 + D * D⋆) * C * F⋆ * B * D⋆ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
      ac_rfl
    rw [hEq, star_unfold_left_eq D]
    exact mat_kleeneLE_refl _

private theorem blockStar_unfold_right_aux [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K) :
    let F := A + B * D⋆ * C
    let S := Matrix.fromBlocks (F⋆) (F⋆ * B * D⋆) (D⋆ * C * F⋆) (D⋆ + D⋆ * C * F⋆ * B * D⋆)
    (1 : Matrix (α ⊕ β) (α ⊕ β) K) + S * Matrix.fromBlocks A B C D ≤ₖ S := by
  intro F S
  have h1 : (1 : Matrix (α ⊕ β) (α ⊕ β) K) = Matrix.fromBlocks 1 0 0 1 := by
    rw [Matrix.fromBlocks_one]
  rw [h1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, fromBlocks_kleeneLE_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1,1): 1 + (F⋆ * A + F⋆ * B * D⋆ * C) ≤ₖ F⋆
    have hEq : F⋆ * A + F⋆ * B * D⋆ * C = F⋆ * F := by
      simp only [F, Matrix.mul_add, Matrix.mul_assoc]
    rw [hEq]
    exact KleeneAlg.star_unfold_right F
  · -- (1,2): 0 + (F⋆ * B + F⋆ * B * D⋆ * D) ≤ₖ F⋆ * B * D⋆
    rw [zero_add]
    have hEq : F⋆ * B + F⋆ * B * D⋆ * D = F⋆ * B * (1 + D⋆ * D) := by
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    rw [hEq, star_unfold_right_eq D]
    exact mat_kleeneLE_refl _
  · -- (2,1): 0 + (D⋆ * C * F⋆ * A + (D⋆ + D⋆ * C * F⋆ * B * D⋆) * C) ≤ₖ D⋆ * C * F⋆
    rw [zero_add]
    have hEq : D⋆ * C * F⋆ * A + (D⋆ + D⋆ * C * F⋆ * B * D⋆) * C =
        D⋆ * C * (1 + F⋆ * F) := by
      simp only [F, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      ac_rfl
    rw [hEq, star_unfold_right_eq F]
    exact mat_kleeneLE_refl _
  · -- (2,2): 1 + (D⋆ * C * F⋆ * B + (D⋆ + D⋆ * C * F⋆ * B * D⋆) * D) ≤ₖ D⋆ + D⋆ * C * F⋆ * B * D⋆
    have hEq : (1 : Matrix β β K) + (D⋆ * C * F⋆ * B + (D⋆ + D⋆ * C * F⋆ * B * D⋆) * D) =
        (1 + D⋆ * D) + D⋆ * C * F⋆ * B * (1 + D⋆ * D) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      ac_rfl
    rw [hEq, star_unfold_right_eq D]
    exact mat_kleeneLE_refl _

private theorem blockStar_ind_left_col [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    {γ : Type*} (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K)
    (S U : Matrix α γ K) (T V : Matrix β γ K)
    (h1 : S + (A * U + B * V) ≤ₖ U) (h2 : T + (C * U + D * V) ≤ₖ V) :
    let F := A + B * D⋆ * C
    F⋆ * S + F⋆ * B * D⋆ * T ≤ₖ U ∧
      D⋆ * C * F⋆ * S + (D⋆ + D⋆ * C * F⋆ * B * D⋆) * T ≤ₖ V := by
  intro F
  have h2' : (T + C * U) + D * V ≤ₖ V := by
    simpa only [add_assoc] using h2
  have hV : D⋆ * (T + C * U) ≤ₖ V := mat_star_ind_left_rect D (T + C * U) V h2'
  have hU_in : (S + B * D⋆ * T) + F * U ≤ₖ U := by
    calc
      (S + B * D⋆ * T) + F * U = S + (A * U + B * (D⋆ * (T + C * U))) := by
        simp only [F, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        ac_rfl
      _ ≤ₖ S + (A * U + B * V) :=
        mat_kleeneLE_add_mono (mat_kleeneLE_refl S)
          (mat_kleeneLE_add_mono (mat_kleeneLE_refl (A * U)) (mat_kleeneLE_mul_left B hV))
      _ ≤ₖ U := h1
  have hU : F⋆ * (S + B * D⋆ * T) ≤ₖ U := mat_star_ind_left_rect F (S + B * D⋆ * T) U hU_in
  have hU_exp : F⋆ * S + F⋆ * B * D⋆ * T ≤ₖ U := by
    simpa only [Matrix.mul_add, Matrix.mul_assoc] using hU
  refine ⟨hU_exp, ?_⟩
  calc
    D⋆ * C * F⋆ * S + (D⋆ + D⋆ * C * F⋆ * B * D⋆) * T =
        D⋆ * (T + C * (F⋆ * S + F⋆ * B * D⋆ * T)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      ac_rfl
    _ ≤ₖ D⋆ * (T + C * U) :=
      mat_kleeneLE_mul_left (D⋆)
        (mat_kleeneLE_add_mono (mat_kleeneLE_refl T) (mat_kleeneLE_mul_left C hU_exp))
    _ ≤ₖ V := hV

private theorem blockStar_ind_right_row [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    {γ : Type*} (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K)
    (S U : Matrix γ α K) (T V : Matrix γ β K)
    (h1 : S + (U * A + V * C) ≤ₖ U) (h2 : T + (U * B + V * D) ≤ₖ V) :
    let F := A + B * D⋆ * C
    S * F⋆ + T * (D⋆ * C * F⋆) ≤ₖ U ∧
      S * (F⋆ * B * D⋆) + T * (D⋆ + D⋆ * C * F⋆ * B * D⋆) ≤ₖ V := by
  intro F
  have h2' : (T + U * B) + V * D ≤ₖ V := by
    simpa only [add_assoc] using h2
  have hV : (T + U * B) * D⋆ ≤ₖ V := mat_star_ind_right_rect D (T + U * B) V h2'
  have hU_in : (S + T * D⋆ * C) + U * F ≤ₖ U := by
    calc
      (S + T * D⋆ * C) + U * F = S + (U * A + ((T + U * B) * D⋆) * C) := by
        simp only [F, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        ac_rfl
      _ ≤ₖ S + (U * A + V * C) :=
        mat_kleeneLE_add_mono (mat_kleeneLE_refl S)
          (mat_kleeneLE_add_mono (mat_kleeneLE_refl (U * A)) (mat_kleeneLE_mul_right hV C))
      _ ≤ₖ U := h1
  have hU : (S + T * D⋆ * C) * F⋆ ≤ₖ U := mat_star_ind_right_rect F (S + T * D⋆ * C) U hU_in
  have hU_exp : S * F⋆ + T * (D⋆ * C * F⋆) ≤ₖ U := by
    simpa only [Matrix.add_mul, Matrix.mul_assoc] using hU
  refine ⟨hU_exp, ?_⟩
  calc
    S * (F⋆ * B * D⋆) + T * (D⋆ + D⋆ * C * F⋆ * B * D⋆) =
        (T + (S * F⋆ + T * (D⋆ * C * F⋆)) * B) * D⋆ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      ac_rfl
    _ ≤ₖ (T + U * B) * D⋆ :=
      mat_kleeneLE_mul_right
        (mat_kleeneLE_add_mono (mat_kleeneLE_refl T) (mat_kleeneLE_mul_right hU_exp B)) (D⋆)
    _ ≤ₖ V := hV

/-- Kozen's Block `2 × 2` Kleene Algebra Closure Theorem: if `Matrix α α K` and `Matrix β β K`
are Kleene algebras, then `Matrix (α ⊕ β) (α ⊕ β) K` with `blockStar` is a Kleene algebra. -/
@[instance_reducible]
def block2x2_kleeneAlg [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)] :
    KleeneAlg (Matrix (α ⊕ β) (α ⊕ β) K) where
  add_idem M := by
    ext i j
    exact KleeneAlg.add_idem (M i j)
  kstar := blockStar
  star_unfold_left M := by
    rw [← Matrix.fromBlocks_toBlocks M]
    exact blockStar_unfold_left_aux M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
  star_unfold_right M := by
    rw [← Matrix.fromBlocks_toBlocks M]
    exact blockStar_unfold_right_aux M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
  star_ind_left M Y X h := by
    rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks Y,
      ← Matrix.fromBlocks_toBlocks X] at h ⊢
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, fromBlocks_kleeneLE_iff] at h
    rcases h with ⟨h11, h12, h21, h22⟩
    rw [blockStar_fromBlocks, Matrix.fromBlocks_multiply, fromBlocks_kleeneLE_iff]
    have col1 := blockStar_ind_left_col M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
      Y.toBlocks₁₁ X.toBlocks₁₁ Y.toBlocks₂₁ X.toBlocks₂₁ h11 h21
    have col2 := blockStar_ind_left_col M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
      Y.toBlocks₁₂ X.toBlocks₁₂ Y.toBlocks₂₂ X.toBlocks₂₂ h12 h22
    exact ⟨col1.1, col2.1, col1.2, col2.2⟩
  star_ind_right M Y X h := by
    rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks Y,
      ← Matrix.fromBlocks_toBlocks X] at h ⊢
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, fromBlocks_kleeneLE_iff] at h
    rcases h with ⟨h11, h12, h21, h22⟩
    rw [blockStar_fromBlocks, Matrix.fromBlocks_multiply, fromBlocks_kleeneLE_iff]
    have row1 := blockStar_ind_right_row M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
      Y.toBlocks₁₁ X.toBlocks₁₁ Y.toBlocks₁₂ X.toBlocks₁₂ h11 h12
    have row2 := blockStar_ind_right_row M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
      Y.toBlocks₂₁ X.toBlocks₂₁ Y.toBlocks₂₂ X.toBlocks₂₂ h21 h22
    exact ⟨row1.1, row1.2, row2.1, row2.2⟩

end Block2x2Construction

section MatrixReindexAndInduction

variable {K : Type u} [Semiring K] [KleeneAlg K]

/-- Matrix reindexing along an equivalence `e : α ≃ β` is a ring equivalence
`Matrix α α K ≃+* Matrix β β K`. -/
def reindexRingEquiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) : Matrix α α K ≃+* Matrix β β K where
  toFun := Matrix.reindex e e
  invFun := Matrix.reindex e.symm e.symm
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' A B := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))).symm
  map_add' A B := by ext i j; rfl

/-- Explicit equivalence `Fin (n + 1) ≃ Fin n ⊕ Fin 1` splitting off the last index. -/
def finSuccSumEquiv (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Fin 1 where
  toFun i :=
    if h : i.val < n then Sum.inl ⟨i.val, h⟩ else Sum.inr 0
  invFun
    | Sum.inl i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    | Sum.inr _ => ⟨n, Nat.lt_succ_self n⟩
  left_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · have heq : i.val = n := by omega
      ext
      simp [heq]
  right_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr j =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp

/-- Base case `n = 0`: `MatKA 0 K` is a subsingleton Kleene algebra. -/
@[instance_reducible]
def matKA0_kleeneAlg : KleeneAlg (MatKA 0 K) where
  add_idem _ := Subsingleton.elim _ _
  kstar _ := 0
  star_unfold_left _ := Subsingleton.elim _ _
  star_unfold_right _ := Subsingleton.elim _ _
  star_ind_left _ _ _ _ := Subsingleton.elim _ _
  star_ind_right _ _ _ _ := Subsingleton.elim _ _

/-- Base case `n = 1`: `MatKA 1 K ≃+* K` inherits `KleeneAlg` directly from `K`. -/
@[instance_reducible]
def matKA1_kleeneAlg : KleeneAlg (MatKA 1 K) :=
  kleeneAlgOfRingEquiv
    { toFun := fun x _ _ => x
      invFun := fun M => M 0 0
      left_inv := fun _ => rfl
      right_inv := fun M => by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj; rfl
      map_mul' := fun x y => by
        ext i j
        change x * y = ∑ _ : Fin 1, x * y
        simp
      map_add' := fun _ _ => rfl }

/-- Recursive construction of the `KleeneAlg` instance on `MatKA n K` for every `n : ℕ`. -/
@[instance_reducible]
def matKA_kleeneAlg : (n : ℕ) → KleeneAlg (MatKA n K)
  | 0 => matKA0_kleeneAlg
  | n + 1 =>
    letI : KleeneAlg (MatKA n K) := matKA_kleeneAlg n
    letI : KleeneAlg (MatKA 1 K) := matKA1_kleeneAlg
    letI : KleeneAlg (Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) K) := block2x2_kleeneAlg
    kleeneAlgOfRingEquiv (reindexRingEquiv (finSuccSumEquiv n).symm)

instance instKleeneAlgMatKA (n : ℕ) : KleeneAlg (MatKA n K) :=
  matKA_kleeneAlg n

/-- Explicit formula for `kstar` on `1 × 1` matrices. -/
theorem matKA1_kstar_apply (M : MatKA 1 K) : (M⋆) 0 0 = (M 0 0)⋆ := by
  have h1 : (instKleeneAlgMatKA (K := K) 1).kstar M =
      (matKA1_kleeneAlg (K := K)).kstar M := by
    let _ : KleeneAlg (MatKA 1 K) := matKA1_kleeneAlg
    apply star_unique
    · exact (instKleeneAlgMatKA 1).star_unfold_left M
    · intro X hX
      simpa only [mul_one] using (instKleeneAlgMatKA 1).star_ind_left M 1 X hX
  rw [show (M⋆) = (instKleeneAlgMatKA 1).kstar M from rfl, h1]
  rfl

/-- Any Kleene algebra instance on `Matrix (α ⊕ β) (α ⊕ β) K` agrees with `blockStar`! -/
theorem matrix_kstar_eq_blockStar {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    [instSum : KleeneAlg (Matrix (α ⊕ β) (α ⊕ β) K)]
    (M : Matrix (α ⊕ β) (α ⊕ β) K) :
    instSum.kstar M = blockStar M := by
  let _ : KleeneAlg (Matrix (α ⊕ β) (α ⊕ β) K) := block2x2_kleeneAlg
  apply star_unique
  · exact instSum.star_unfold_left M
  · intro X hX
    simpa only [mul_one] using instSum.star_ind_left M 1 X hX

/-- **Kozen's Matrix Kleene Algebra Theorem (`1994`):** For every Kleene algebra `K` and every
finite dimension `n : ℕ`, `MatKA n K` is a Kleene algebra satisfying all four Kozen axioms,
and for any block split `m + k`, `kstar` on `Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K` equals
Kozen's block-`2 × 2` formula `blockStar`. -/
theorem kozen94_matrix_kleene_algebra (n : ℕ) :
    (∀ M : MatKA n K, 1 + M * M⋆ ≤ₖ M⋆) ∧
    (∀ M : MatKA n K, 1 + M⋆ * M ≤ₖ M⋆) ∧
    (∀ M B X : MatKA n K, B + M * X ≤ₖ X → M⋆ * B ≤ₖ X) ∧
    (∀ M B X : MatKA n K, B + X * M ≤ₖ X → B * M⋆ ≤ₖ X) ∧
    (∀ (m k : ℕ) (M : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K),
      (block2x2_kleeneAlg (K := K) (α := Fin m) (β := Fin k)).kstar M = blockStar M) :=
  ⟨KleeneAlg.star_unfold_left, KleeneAlg.star_unfold_right,
   KleeneAlg.star_ind_left, KleeneAlg.star_ind_right,
   fun _ _ _ => rfl⟩

/-- **Linear-System Least-Solution Theorem over `MatKA n K`:** For every `M : MatKA n K` and
vector `v : Fin n → K`, `x⋆ := M⋆ *ᵥ v` solves `v + M *ᵥ x = x` and is the unique least
solution of `v + M *ᵥ x ≤ₖ x`. -/
theorem kozen94_linear_system_least_solution {n : ℕ} (M : MatKA n K) (v : Fin n → K) :
    (∀ i, v i + (Matrix.mulVec M (Matrix.mulVec (M⋆) v)) i = (Matrix.mulVec (M⋆) v) i) ∧
    (∀ x : Fin n → K, (∀ i, v i + (Matrix.mulVec M x) i ≤ₖ x i) →
      ∀ i, (Matrix.mulVec (M⋆) v) i ≤ₖ x i) := by
  constructor
  · intro i
    have hmul : Matrix.mulVec M (Matrix.mulVec (M⋆) v) = Matrix.mulVec (M * M⋆) v :=
      Matrix.mulVec_mulVec v M (M⋆)
    rw [hmul]
    have hadd : v i + (Matrix.mulVec (M * M⋆) v) i = (Matrix.mulVec (1 + M * M⋆) v) i := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    rw [hadd, star_unfold_left_eq M]
  · intro x hx
    exact mat_star_ind_left_vec M v x hx

/-- General finite-index matrix Kleene algebra instance on `Matrix Q Q K` for any
`[Fintype Q] [DecidableEq Q]`, transported from `MatKA (Fintype.card Q) K`. -/
@[instance_reducible]
noncomputable def matrixKleeneAlg (Q : Type*) [Fintype Q] [DecidableEq Q] :
    KleeneAlg (Matrix Q Q K) :=
  kleeneAlgOfRingEquiv (reindexRingEquiv (Fintype.equivFin Q).symm)

omit [KleeneAlg K] in
/-- Uniqueness of `kstar` across any two `KleeneAlg` instances on `Matrix Q Q K`. -/
theorem matrix_kstar_eq_of_inst {Q : Type*} [Fintype Q] [DecidableEq Q]
    (inst₁ inst₂ : KleeneAlg (Matrix Q Q K))
    (M : Matrix Q Q K) :
    inst₁.kstar M = inst₂.kstar M := by
  let _ : KleeneAlg (Matrix Q Q K) := inst₂
  exact star_unique (inst₁.star_unfold_left M) fun X hX => by
    simpa only [mul_one] using inst₁.star_ind_left M 1 X hX

omit [KleeneAlg K] in
/-- Reindexing a matrix commutes with matrix Kleene star for any `KleeneAlg` instances. -/
theorem reindex_kstar {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [KleeneAlg (Matrix α α K)] [KleeneAlg (Matrix β β K)]
    (e : α ≃ β) (M : Matrix α α K) :
    Matrix.reindex e e (M⋆) = (Matrix.reindex e e M)⋆ := by
  let re : Matrix α α K ≃+* Matrix β β K := reindexRingEquiv e
  have hre : ∀ A : Matrix α α K, Matrix.reindex e e A = re A := fun _ => rfl
  rw [hre, hre]
  apply star_unique
  · have h := KleeneAlg.star_unfold_left M
    have h' := ringHom_kleeneLE re.toRingHom h
    rw [map_add, map_one, map_mul] at h'
    exact h'
  · intro X hX
    have hX' : (1 : Matrix α α K) + M * re.symm X ≤ₖ re.symm X := by
      have h' := ringHom_kleeneLE re.symm.toRingHom hX
      rw [map_add, map_one, map_mul] at h'
      change 1 + re.symm (re M) * re.symm X ≤ₖ re.symm X at h'
      rwa [RingEquiv.symm_apply_apply] at h'
    have hind : M⋆ ≤ₖ re.symm X := by
      simpa only [mul_one] using KleeneAlg.star_ind_left M 1 (re.symm X) hX'
    have h' := ringHom_kleeneLE re.toRingHom hind
    change re (M⋆) ≤ₖ re (re.symm X) at h'
    rwa [RingEquiv.apply_symm_apply] at h'

end MatrixReindexAndInduction

section HomomorphismCommutation

variable {K₁ : Type u} {K₂ : Type v} [Semiring K₁] [Semiring K₂]

/-- Entrywise application of a ring homomorphism preserves matrix multiplication. -/
theorem map_mul_matrix {α β γ : Type*} [Fintype β]
    (f : K₁ →+* K₂) (A : Matrix α β K₁) (B : Matrix β γ K₁) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- Entrywise application of a ring homomorphism preserves matrix addition. -/
theorem map_add_matrix {α β : Type*}
    (f : K₁ →+* K₂) (A B : Matrix α β K₁) :
    (A + B).map f = A.map f + B.map f := by
  ext i j
  simp [map_add]

/-- Entrywise application of a ring homomorphism preserves `Matrix.fromBlocks`. -/
theorem map_fromBlocks {α β : Type*}
    (f : K₁ →+* K₂) (A : Matrix α α K₁) (B : Matrix α β K₁)
    (C : Matrix β α K₁) (D : Matrix β β K₁) :
    (Matrix.fromBlocks A B C D).map f =
      Matrix.fromBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext i j
  cases i <;> cases j <;> rfl

variable [KleeneAlg K₁] [KleeneAlg K₂]

/-- Entrywise application of a `KleeneHom` commutes with `blockStar`. -/
theorem map_blockStar {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [KleeneAlg (Matrix α α K₁)] [KleeneAlg (Matrix β β K₁)]
    [KleeneAlg (Matrix α α K₂)] [KleeneAlg (Matrix β β K₂)]
    (f : KleeneHom K₁ K₂)
    (hα : ∀ M : Matrix α α K₁, (M⋆).map f.toRingHom = (M.map f.toRingHom)⋆)
    (hβ : ∀ M : Matrix β β K₁, (M⋆).map f.toRingHom = (M.map f.toRingHom)⋆)
    (M : Matrix (α ⊕ β) (α ⊕ β) K₁) :
    (blockStar M).map f.toRingHom = blockStar (M.map f.toRingHom) := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let C := M.toBlocks₂₁
  let D := M.toBlocks₂₂
  have hto₁₁ : (M.map f.toRingHom).toBlocks₁₁ = A.map f.toRingHom := rfl
  have hto₁₂ : (M.map f.toRingHom).toBlocks₁₂ = B.map f.toRingHom := rfl
  have hto₂₁ : (M.map f.toRingHom).toBlocks₂₁ = C.map f.toRingHom := rfl
  have hto₂₂ : (M.map f.toRingHom).toBlocks₂₂ = D.map f.toRingHom := rfl
  have hF : (A + B * D⋆ * C).map f.toRingHom =
      A.map f.toRingHom + B.map f.toRingHom * (D.map f.toRingHom)⋆ * C.map f.toRingHom := by
    rw [map_add_matrix, map_mul_matrix, map_mul_matrix, hβ]
  unfold blockStar
  rw [map_fromBlocks, hto₁₁, hto₁₂, hto₂₁, hto₂₂]
  congr 1
  · rw [hα, hF]
  · rw [map_mul_matrix, map_mul_matrix, hα, hβ, hF]
  · rw [map_mul_matrix, map_mul_matrix, hα, hβ, hF]
  · rw [map_add_matrix, map_mul_matrix, map_mul_matrix, map_mul_matrix, map_mul_matrix,
      hα, hβ, hF]

/-- Entrywise application of a `KleeneHom` commutes with `MatKA n` Kleene star for every `n : ℕ`. -/
theorem matStar_map_hom_fin (f : KleeneHom K₁ K₂) :
    ∀ (n : ℕ) (M : MatKA n K₁), (M⋆).map f.toRingHom = (M.map f.toRingHom)⋆
  | 0, _ => Subsingleton.elim _ _
  | n + 1, M => by
    let e := finSuccSumEquiv n
    let _ : KleeneAlg (Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) K₁) := block2x2_kleeneAlg
    let _ : KleeneAlg (Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) K₂) := block2x2_kleeneAlg
    have h1 : ∀ N : MatKA 1 K₁, (N⋆).map f.toRingHom = (N.map f.toRingHom)⋆ := by
      intro N
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi; subst hj
      simp only [Matrix.map_apply, matKA1_kstar_apply, f.map_kstar]
    have hre1 : M⋆ = Matrix.reindex e.symm e.symm ((Matrix.reindex e e M)⋆) := by
      rw [reindex_kstar]
      simp [Matrix.reindex_apply]
    have hre2 : (M.map f.toRingHom)⋆ =
        Matrix.reindex e.symm e.symm ((Matrix.reindex e e (M.map f.toRingHom))⋆) := by
      rw [reindex_kstar]
      simp [Matrix.reindex_apply]
    rw [hre1, hre2]
    have hmap_re : ∀ (N : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) K₁),
        (Matrix.reindex e.symm e.symm N).map f.toRingHom =
          Matrix.reindex e.symm e.symm (N.map f.toRingHom) := fun _ => rfl
    rw [hmap_re]
    congr 1
    exact map_blockStar f (matStar_map_hom_fin f n) h1 (Matrix.reindex e e M)

/-- Entrywise application of a `KleeneHom` commutes with Kleene star on `Matrix Q Q K` for
any finite index type `Q`. -/
theorem matStar_map_hom {Q : Type*} [Fintype Q] [DecidableEq Q]
    [KleeneAlg (Matrix Q Q K₁)] [KleeneAlg (Matrix Q Q K₂)]
    (f : KleeneHom K₁ K₂) (M : Matrix Q Q K₁) :
    (M⋆).map f.toRingHom = (M.map f.toRingHom)⋆ := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  have h1 : M⋆ = Matrix.reindex e.symm e.symm ((Matrix.reindex e e M)⋆) := by
    rw [reindex_kstar]
    simp [Matrix.reindex_apply]
  have h2 : (M.map f.toRingHom)⋆ =
      Matrix.reindex e.symm e.symm ((Matrix.reindex e e (M.map f.toRingHom))⋆) := by
    rw [reindex_kstar]
    simp [Matrix.reindex_apply]
  rw [h1, h2]
  have hmap_re : ∀ (N : MatKA (Fintype.card Q) K₁),
      (Matrix.reindex e.symm e.symm N).map f.toRingHom =
        Matrix.reindex e.symm e.symm (N.map f.toRingHom) := fun _ => rfl
  rw [hmap_re]
  congr 1
  exact matStar_map_hom_fin f (Fintype.card Q) (Matrix.reindex e e M)

end HomomorphismCommutation

end PNP.Kozen94MatrixKleeneCore
