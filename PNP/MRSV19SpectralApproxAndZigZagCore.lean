/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AKLLR79GraphRandomWalkCore
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.INW94SpectralExpanderCore
import PNP.RV05DerandomizedSquaringCore

/-!
# MRSV '19 Spectral Approximation Calculus, RVW Zig-Zag Family, & All-Size Expanders

This module builds the spectral-approximation foundation and the zero-black-box strongly explicit
all-size constant-degree expander family for Jack Murtagh, Omer Reingold, Aaron Sidford, and
Salil Vadhan, *Deterministic Approximation of Random Walks in Small Space* (*APPROX/RANDOM 2019*,
LIPIcs Vol. 145, Art. 42, pp. 42:1–42:22, `https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2019.42`;
full version `https://arxiv.org/abs/1903.06361`).

## Main Contents

1. **Quadratic Forms, PSD Loewner Order, & `SpectralApprox` (`Section 1`):**
   - Polymorphic bilinear/quadratic forms `bilinForm`, `quadForm`, `IsSymmPSD`, `LoewnerLe`,
     `SpectralApprox ε Ltilde L`, and all six parts of **Proposition 2.2** (plus finite convex
     combinations for random-walk matrix polynomials).
   - Purely algebraic, spectral-theorem-free proof of **Lemma 2.4** (`λ(H) ≤ λ ↔ I - T ≈_λ I - J`)
     for regular symmetric `PortGraph`s.
2. **Pseudoinverse-Free Directed Approximation, Kernel Invariance, & Power Lemmas (`Section 2`):**
   - Formalizes `DirectedApprox` via the bilinear characterization (**Lemma 2.7**), proves
     symmetrization (**Lemma 2.8**), proves symmetric equivalence (**Lemma 2.9**) via the 3-line
     algebraic polarization identity (`[MRSV19-P2-2]`, eliminating Moore–Penrose `L^{†/2}`), and
     proves **Appendix B kernel invariance** (`ε < 1 → ker L = ker Ltilde`).
   - Proves **Claims C.1–C.3** (block matrix `blockTwo N` and exact minimizer `y = N x`) and
     **Lemma 4.2** (commuting plus-one preservation) via explicit sum-of-squares power
     factorizations (`[MRSV19-P2-2]`, eliminating simultaneous diagonalization).
3. **RVW Zig-Zag Family, Uniform `2 ^ 200`-Degree Tensor, & Repaired Theorem 3.3 (`Section 3`):**
   - Defines involutive `portGraphPow`, `zigZagPortGraph`, `tensorPortGraph`, and complete-graph
     multiples `completeMultPortGraph` directly atop `RV05DerandomizedSquaringCore.cubeExpanderPortGraph`.
   - Constructs the linear RVW zig-zag tower `rvwTower k` (`G₁ = H²`, `G_{k+1} = G_k² Ⓩ H`) atop
     `cubeExpanderPortGraph 80` (`|V(H)| = 2^80`, `D = 2^20`, `λ(H) ≤ 79/1024`), proving
     `λ(G_k) ≤ 1/2` via `430177 / 1048576 < 1/2`.
   - Applies the power-of-2 uniform-degree repair (`[MRSV19-P2-1]`): `m = 2^s ∈ [n, 2n - 1]`,
     `s = 80k + r`, giving exact uniform degree `2^200` and `λ(H') ≤ 1/8 < 1/4` for every `n ≥ 1`.
   - Proves **Repaired Theorem 3.3** (`[MRSV19-E1]`): 0-indexed vertex pairing `u' ↔ n + u'` and
     the exact Cauchy–Schwarz PSD proof `T_U = (1/(2m)) w wᵀ + (1/2) P_unp`, `λ(U) ≤ 1/2`
     (fixing the `-1/40` negative-entry counterexample at `(n = 4, m = 5)`), yielding uniform-degree
     expanders `allSizeExpander n t : PortGraph n ((2 ^ 201) ^ t)` of arbitrary target expansion
     `λ ∈ (0, 1)` for every size `n ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MRSV19SpectralApproxAndZigZagCore

open scoped BigOperators Matrix
open Finset PNP.AKLLR79GraphRandomWalkCore PNP.INW94SpectralExpanderCore
open PNP.RV05DerandomizedSquaringCore PNP.HPV24SpectralINWLowerBoundCore

/-! ## Section 1: Quadratic Forms, Loewner Order, Proposition 2.2, & Lemma 2.4 -/

section SpectralOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Standard real bilinear form `xᵀ A y = ∑ i j, x i * A i j * y j`. -/
def bilinForm (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, x i * A i j * y j

/-- Standard real quadratic form `vᵀ A v = ∑ i j, v i * A i j * v j`. -/
def quadForm (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  bilinForm A v v

/-- Bilinear form expressed via `Matrix.mulVec`. -/
theorem bilinForm_eq_sum_mulVec (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm A x y = ∑ i : ι, x i * A.mulVec y i := by
  unfold bilinForm
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Bilinear form of the transpose swaps its vector arguments. -/
theorem bilinForm_transpose (A : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    bilinForm Aᵀ x y = bilinForm A y x := by
  unfold bilinForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    simp only [Matrix.transpose_apply]
    ring

/-- Bilinear form of a symmetric matrix is symmetric in its vector arguments. -/
theorem bilinForm_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    bilinForm A x y = bilinForm A y x := by
  rw [← bilinForm_transpose, hA.eq]

private theorem isSymm_one_mat [DecidableEq ι] : (1 : Matrix ι ι ℝ).IsSymm := by
  ext i j; simp [Matrix.one_apply, eq_comm]

private theorem isSymm_add_mat {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (A + B).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, hA.apply, hB.apply]

private theorem isSymm_sub_mat {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (A - B).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sub_apply, hA.apply, hB.apply]

private theorem isSymm_smul_mat (c : ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (c • A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, hA.apply]

/-- Bilinear form is additive in the matrix argument. -/
theorem bilinForm_add (A B : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm (A + B) x y = bilinForm A x y + bilinForm B x y := by
  unfold bilinForm
  simp_rw [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Bilinear form respects subtraction in the matrix argument. -/
theorem bilinForm_sub (A B : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm (A - B) x y = bilinForm A x y - bilinForm B x y := by
  unfold bilinForm
  simp_rw [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Bilinear form respects negation in the matrix argument. -/
theorem bilinForm_neg (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm (-A) x y = -bilinForm A x y := by
  unfold bilinForm
  simp_rw [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- Bilinear form respects scalar multiplication in the matrix argument. -/
theorem bilinForm_smul (c : ℝ) (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm (c • A) x y = c * bilinForm A x y := by
  unfold bilinForm
  simp_rw [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Bilinear form respects negation in its first vector argument. -/
theorem bilinForm_neg_left (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm A (-x) y = -bilinForm A x y := by
  unfold bilinForm
  simp_rw [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Bilinear form respects scalar multiplication in its first vector argument. -/
theorem bilinForm_smul_left (A : Matrix ι κ ℝ) (c : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm A (c • x) y = c * bilinForm A x y := by
  unfold bilinForm
  simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Bilinear form respects scalar multiplication in its second vector argument. -/
theorem bilinForm_smul_right (A : Matrix ι κ ℝ) (x : ι → ℝ) (c : ℝ) (y : κ → ℝ) :
    bilinForm A x (c • y) = c * bilinForm A x y := by
  unfold bilinForm
  simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Bilinear form is additive in its first vector argument. -/
theorem bilinForm_add_left (A : Matrix ι κ ℝ) (x₁ x₂ : ι → ℝ) (y : κ → ℝ) :
    bilinForm A (x₁ + x₂) y = bilinForm A x₁ y + bilinForm A x₂ y := by
  unfold bilinForm
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Bilinear form is additive in its second vector argument. -/
theorem bilinForm_add_right (A : Matrix ι κ ℝ) (x : ι → ℝ) (y₁ y₂ : κ → ℝ) :
    bilinForm A x (y₁ + y₂) = bilinForm A x y₁ + bilinForm A x y₂ := by
  unfold bilinForm
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Bilinear form respects subtraction in its first vector argument. -/
theorem bilinForm_sub_left (A : Matrix ι κ ℝ) (x₁ x₂ : ι → ℝ) (y : κ → ℝ) :
    bilinForm A (x₁ - x₂) y = bilinForm A x₁ y - bilinForm A x₂ y := by
  unfold bilinForm
  simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Bilinear form respects subtraction in its second vector argument. -/
theorem bilinForm_sub_right (A : Matrix ι κ ℝ) (x : ι → ℝ) (y₁ y₂ : κ → ℝ) :
    bilinForm A x (y₁ - y₂) = bilinForm A x y₁ - bilinForm A x y₂ := by
  unfold bilinForm
  simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Bilinear form on a zero matrix vanishes. -/
theorem bilinForm_zero (x : ι → ℝ) (y : κ → ℝ) : bilinForm (0 : Matrix ι κ ℝ) x y = 0 := by
  simp [bilinForm]

/-- Bilinear form of a matrix product `A * B` moves `B` onto the right vector. -/
theorem bilinForm_mul_right {μ : Type} [Fintype μ] (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ)
    (x : ι → ℝ) (y : μ → ℝ) :
    bilinForm (A * B) x y = bilinForm A x (B.mulVec y) := by
  unfold bilinForm
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- Bilinear form of `Vᵀ * A` moves `V` onto the left vector. -/
theorem bilinForm_transpose_mul {μ : Type} [Fintype μ] (V : Matrix κ ι ℝ) (A : Matrix κ μ ℝ)
    (x : ι → ℝ) (y : μ → ℝ) :
    bilinForm (Vᵀ * A) x y = bilinForm A (V.mulVec x) y := by
  rw [← bilinForm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    bilinForm_mul_right, bilinForm_transpose]

/-- Bilinear form of a rectangular congruence `Vᵀ * A * W` moves `V` and `W` onto the vectors. -/
theorem bilinForm_conj {μ ν : Type} [Fintype μ] [Fintype ν]
    (V : Matrix κ ι ℝ) (A : Matrix κ μ ℝ) (W : Matrix μ ν ℝ) (x : ι → ℝ) (y : ν → ℝ) :
    bilinForm (Vᵀ * A * W) x y = bilinForm A (V.mulVec x) (W.mulVec y) := by
  rw [bilinForm_mul_right, bilinForm_transpose_mul]

/-- Quadratic form of the identity matrix equals the squared Euclidean norm `∑ i, v i ^ 2`. -/
theorem quadForm_one [DecidableEq ι] (v : ι → ℝ) :
    quadForm (1 : Matrix ι ι ℝ) v = ∑ i : ι, v i ^ 2 := by
  unfold quadForm bilinForm
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply, sq]

/-- Quadratic form of a matrix sum. -/
theorem quadForm_add (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (A + B) v = quadForm A v + quadForm B v :=
  bilinForm_add A B v v

/-- Quadratic form of a matrix difference. -/
theorem quadForm_sub (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (A - B) v = quadForm A v - quadForm B v :=
  bilinForm_sub A B v v

/-- Quadratic form of a scalar multiple. -/
theorem quadForm_smul (c : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (c • A) v = c * quadForm A v :=
  bilinForm_smul c A v v

/-- Quadratic form of a transpose equals the quadratic form of the original matrix. -/
theorem quadForm_transpose (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm Aᵀ v = quadForm A v :=
  bilinForm_transpose A v v

/-- Quadratic form of a rectangular congruence `Vᵀ * A * V` evaluates `A` at `V *ᵥ v`. -/
theorem quadForm_conj (V : Matrix κ ι ℝ) (A : Matrix κ κ ℝ) (v : ι → ℝ) :
    quadForm (Vᵀ * A * V) v = quadForm A (V.mulVec v) :=
  bilinForm_conj V A V v v

/-- Quadratic form of `Aᵀ * A` equals the squared Euclidean norm `∑ i, (A *ᵥ v) i ^ 2`. -/
theorem quadForm_transpose_mul_self [DecidableEq κ] (A : Matrix κ ι ℝ) (v : ι → ℝ) :
    quadForm (Aᵀ * A) v = ∑ i : κ, (A.mulVec v i) ^ 2 := by
  have h1 : Aᵀ * A = Aᵀ * (1 : Matrix κ κ ℝ) * A := by simp
  rw [h1, quadForm_conj, quadForm_one]

/-- Quadratic form of `A * A` for symmetric `A` equals `∑ i, (A *ᵥ v) i ^ 2`. -/
theorem quadForm_sq_of_symm [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (v : ι → ℝ) :
    quadForm (A * A) v = ∑ i : ι, (A.mulVec v i) ^ 2 := by
  have h1 : A * A = Aᵀ * A := by rw [hA.eq]
  rw [h1, quadForm_transpose_mul_self]

/-- Quadratic form of a finite sum of matrices equals the sum of their quadratic forms. -/
theorem quadForm_finset_sum {α : Type} (s : Finset α) (f : α → Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (∑ a ∈ s, f a) v = ∑ a ∈ s, quadForm (f a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadForm, bilinForm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, quadForm_add, ih, Finset.sum_insert ha]

/-- Symmetrized part `(1 / 2) • (L + Lᵀ)` of a square matrix `L`. -/
noncomputable def symPart (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((2 : ℝ)⁻¹) • (L + Lᵀ)

/-- The symmetrized part `symPart L` is symmetric. -/
theorem symPart_isSymm (L : Matrix ι ι ℝ) : (symPart L).IsSymm := by
  ext i j
  simp only [symPart, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- For symmetric `L`, `symPart L = L`. -/
theorem symPart_eq_self {L : Matrix ι ι ℝ} (hL : L.IsSymm) : symPart L = L := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hij : Lᵀ i j = L i j := congrFun (congrFun hL.eq i) j
  rw [hij]
  ring

/-- `symPart L` has the exact same quadratic form as `L`. -/
theorem quadForm_symPart (L : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (symPart L) v = quadForm L v := by
  rw [symPart, quadForm_smul, quadForm_add, quadForm_transpose]
  ring

/-- A square real matrix is symmetric positive semidefinite (PSD). -/
def IsSymmPSD (A : Matrix ι ι ℝ) : Prop :=
  A.IsSymm ∧ ∀ v : ι → ℝ, 0 ≤ quadForm A v

/-- Loewner partial order `A ≼ B` on square real matrices (`∀ v, vᵀ A v ≤ vᵀ B v`). -/
def LoewnerLe (A B : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, quadForm A v ≤ quadForm B v

/-- Two-sided `ε`-spectral approximation (`Ltilde ≈_ε L`, Definition 2.1 of MRSV '19):
`∀ v, (1 - ε) vᵀ L v ≤ vᵀ Ltilde v ≤ (1 + ε) vᵀ L v`. -/
def SpectralApprox (ε : ℝ) (Ltilde L : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ,
    (1 - ε) * quadForm L v ≤ quadForm Ltilde v ∧
    quadForm Ltilde v ≤ (1 + ε) * quadForm L v

/-- Equivalent absolute-value form of `SpectralApprox ε Ltilde L`. -/
theorem spectralApprox_iff_abs {ε : ℝ} {Ltilde L : Matrix ι ι ℝ} :
    SpectralApprox ε Ltilde L ↔
      ∀ v : ι → ℝ, |quadForm Ltilde v - quadForm L v| ≤ ε * quadForm L v := by
  constructor
  · intro h v
    obtain ⟨hl, hu⟩ := h v
    rw [abs_le]
    constructor <;> linarith
  · intro h v
    have hv := abs_le.mp (h v)
    constructor <;> linarith

/-- Reflexivity of spectral approximation at error `0`. -/
theorem spectralApprox_refl (L : Matrix ι ι ℝ) : SpectralApprox 0 L L := fun v => by
  simp

/-- Monotonicity of `SpectralApprox` in the error parameter `ε` for PSD `L`. -/
theorem spectralApprox_mono {ε₁ ε₂ : ℝ} {Ltilde L : Matrix ι ι ℝ}
    (hle : ε₁ ≤ ε₂) (hL : ∀ v, 0 ≤ quadForm L v) (h : SpectralApprox ε₁ Ltilde L) :
    SpectralApprox ε₂ Ltilde L := by
  intro v
  obtain ⟨hl, hu⟩ := h v
  have hv := hL v
  constructor <;> nlinarith

/-- **Proposition 2.2, Part 1 (Symmetry):** if `X ≈_ε Y` with `0 ≤ ε < 1` and `Y ≽ 0`,
then `Y ≈_{ε / (1 - ε)} X`. -/
theorem prop2_2_symm {ε : ℝ} {X Y : Matrix ι ι ℝ}
    (_hε0 : 0 ≤ ε) (hε1 : ε < 1) (hY : ∀ v, 0 ≤ quadForm Y v)
    (hXY : SpectralApprox ε X Y) :
    SpectralApprox (ε / (1 - ε)) Y X := by
  intro v
  obtain ⟨hl, hu⟩ := hXY v
  have h1m : 0 < 1 - ε := by linarith
  have hYv : 0 ≤ quadForm Y v := hY v
  have hXv : 0 ≤ quadForm X v := by nlinarith
  constructor
  · by_cases hnum : 0 ≤ 1 - ε / (1 - ε)
    · have hprod : (1 - ε / (1 - ε)) * (1 + ε) ≤ 1 := by
        have hEq : (1 - ε / (1 - ε)) * (1 + ε) = 1 - (2 * ε ^ 2) / (1 - ε) := by
          field_simp [h1m.ne']
          ring
        rw [hEq]
        have hpos : 0 ≤ (2 * ε ^ 2) / (1 - ε) := by positivity
        linarith
      calc (1 - ε / (1 - ε)) * quadForm X v
          ≤ (1 - ε / (1 - ε)) * ((1 + ε) * quadForm Y v) :=
              mul_le_mul_of_nonneg_left hu hnum
        _ = ((1 - ε / (1 - ε)) * (1 + ε)) * quadForm Y v := by ring
        _ ≤ 1 * quadForm Y v := mul_le_mul_of_nonneg_right hprod hYv
        _ = quadForm Y v := one_mul _
    · push Not at hnum
      have hle0 : (1 - ε / (1 - ε)) * quadForm X v ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hnum.le hXv
      linarith
  · have hEq : 1 + ε / (1 - ε) = 1 / (1 - ε) := by
      field_simp [h1m.ne']
      ring
    rw [hEq, one_div, inv_mul_eq_div, le_div_iff₀ h1m]
    linarith

/-- **Proposition 2.2, Part 2 (Transitivity):** if `X ≈_{ε₁} Y` and `Y ≈_{ε₂} Z` for PSD `X, Z`
with `0 ≤ ε₁, 0 ≤ ε₂`, then `X ≈_{ε₁ + ε₂ + ε₁ * ε₂} Z`. -/
theorem prop2_2_trans {ε₁ ε₂ : ℝ} {X Y Z : Matrix ι ι ℝ}
    (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂)
    (hX : ∀ v, 0 ≤ quadForm X v) (hZ : ∀ v, 0 ≤ quadForm Z v)
    (hXY : SpectralApprox ε₁ X Y) (hYZ : SpectralApprox ε₂ Y Z) :
    SpectralApprox (ε₁ + ε₂ + ε₁ * ε₂) X Z := by
  intro v
  obtain ⟨hXYl, hXYu⟩ := hXY v
  obtain ⟨hYZl, hYZu⟩ := hYZ v
  have hXv := hX v
  have hZv := hZ v
  constructor
  · by_cases h1le : ε₁ ≤ 1
    · have h1m : 0 ≤ 1 - ε₁ := by linarith
      have hprod : (1 - ε₁) * ((1 - ε₂) * quadForm Z v) ≤ quadForm X v :=
        le_trans (mul_le_mul_of_nonneg_left hYZl h1m) hXYl
      nlinarith [mul_nonneg (mul_nonneg h1 h2) hZv]
    · push Not at h1le
      have hneg : 1 - (ε₁ + ε₂ + ε₁ * ε₂) ≤ 0 := by nlinarith
      nlinarith
  · have h1p : 0 ≤ 1 + ε₁ := by linarith
    have hprod : quadForm X v ≤ (1 + ε₁) * ((1 + ε₂) * quadForm Z v) :=
      le_trans hXYu (mul_le_mul_of_nonneg_left hYZu h1p)
    nlinarith

/-- **Proposition 2.2, Part 3 (Congruence):** for any rectangular matrix `V`, `X ≈_ε Y` implies
`Vᵀ * X * V ≈_ε Vᵀ * Y * V`. -/
theorem prop2_2_conj {ε : ℝ} {X Y : Matrix κ κ ℝ} (V : Matrix κ ι ℝ)
    (hXY : SpectralApprox ε X Y) :
    SpectralApprox ε (Vᵀ * X * V) (Vᵀ * Y * V) := by
  intro v
  simpa only [quadForm_conj] using hXY (V.mulVec v)

/-- **Proposition 2.2, Part 4 (Adding a PSD matrix):** if `X ≈_ε Y`, `0 ≤ ε`, and `Z ≽ 0`,
then `X + Z ≈_ε Y + Z`. -/
theorem prop2_2_add_same {ε : ℝ} {X Y Z : Matrix ι ι ℝ}
    (hε : 0 ≤ ε) (hZ : ∀ v, 0 ≤ quadForm Z v) (hXY : SpectralApprox ε X Y) :
    SpectralApprox ε (X + Z) (Y + Z) := by
  intro v
  obtain ⟨hl, hu⟩ := hXY v
  have hZv := hZ v
  simp only [quadForm_add]
  constructor <;> nlinarith

/-- **Proposition 2.2, Part 5 (Sum of approximations):** if `W ≈_{ε₁} X` and `Y ≈_{ε₂} Z` for
PSD `X, Z`, then `W + Y ≈_{max ε₁ ε₂} X + Z`. -/
theorem prop2_2_add {ε₁ ε₂ : ℝ} {W X Y Z : Matrix ι ι ℝ}
    (hX : ∀ v, 0 ≤ quadForm X v) (hZ : ∀ v, 0 ≤ quadForm Z v)
    (hWX : SpectralApprox ε₁ W X) (hYZ : SpectralApprox ε₂ Y Z) :
    SpectralApprox (max ε₁ ε₂) (W + Y) (X + Z) := by
  have h1 := spectralApprox_mono (le_max_left ε₁ ε₂) hX hWX
  have h2 := spectralApprox_mono (le_max_right ε₁ ε₂) hZ hYZ
  intro v
  obtain ⟨h1l, h1u⟩ := h1 v
  obtain ⟨h2l, h2u⟩ := h2 v
  simp only [quadForm_add]
  constructor <;> linarith

/-- **Proposition 2.2, Part 6 (Nonnegative scaling):** for `0 ≤ c`, `X ≈_ε Y` implies
`c • X ≈_ε c • Y`. -/
theorem prop2_2_smul {ε c : ℝ} {X Y : Matrix ι ι ℝ}
    (hc : 0 ≤ c) (hXY : SpectralApprox ε X Y) :
    SpectralApprox ε (c • X) (c • Y) := by
  intro v
  obtain ⟨hl, hu⟩ := hXY v
  simp only [quadForm_smul]
  constructor <;> nlinarith

/-- Finite nonnegative linear combination corollary of Proposition 2.2 (Parts 5 and 6). -/
theorem prop2_2_finset_sum_smul {α : Type} {ε : ℝ} (s : Finset α)
    (w : α → ℝ) (A B : α → Matrix ι ι ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a)
    (hAB : ∀ a ∈ s, SpectralApprox ε (A a) (B a)) :
    SpectralApprox ε (∑ a ∈ s, w a • A a) (∑ a ∈ s, w a • B a) := by
  intro v
  simp only [quadForm_finset_sum, quadForm_smul, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun a ha => ?_
    have hwa := hw a ha
    have hl := (hAB a ha v).1
    nlinarith
  · refine Finset.sum_le_sum fun a ha => ?_
    have hwa := hw a ha
    have hu := (hAB a ha v).2
    nlinarith

/-- The `n × n` uniform complete-graph transition matrix `J_n` with every entry equal to `1 / n`. -/
noncomputable def completeWalkMat (n : Nat) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ => (1 : ℝ) / (n : ℝ)

/-- `completeWalkMat n` is symmetric. -/
theorem completeWalkMat_isSymm (n : Nat) : (completeWalkMat n).IsSymm := by
  ext i j
  rfl

/-- Quadratic form of `completeWalkMat n` equals `(∑ i, v i)^2 / n`. -/
theorem quadForm_completeWalkMat (n : Nat) (v : Fin n → ℝ) :
    quadForm (completeWalkMat n) v = (∑ i : Fin n, v i) ^ 2 / (n : ℝ) := by
  unfold quadForm bilinForm completeWalkMat
  have h1 : ∀ i : Fin n,
      (∑ j : Fin n, v i * ((1 : ℝ) / (n : ℝ)) * v j) =
        (v i * (∑ j : Fin n, v j)) / (n : ℝ) := by
    intro i
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1, ← Finset.sum_div, ← Finset.sum_mul, sq]

/-- `completeWalkMat n` is symmetric PSD for every `n`. -/
theorem completeWalkMat_isSymmPSD (n : Nat) : IsSymmPSD (completeWalkMat n) := by
  refine ⟨completeWalkMat_isSymm n, fun v => ?_⟩
  rw [quadForm_completeWalkMat]
  positivity

/-- For `0 < n`, `1 - completeWalkMat n` has quadratic form `∑ i, (v i - avg v)^2`. -/
theorem quadForm_one_sub_completeWalkMat {n : Nat} (hn : 0 < n) (v : Fin n → ℝ) :
    quadForm (1 - completeWalkMat n) v = ∑ i : Fin n, (v i - avg v) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [quadForm_sub, quadForm_one, quadForm_completeWalkMat]
  have havg : avg v = (∑ i : Fin n, v i) / (n : ℝ) := by
    simp [avg, Fintype.card_fin]
  have hexp : ∑ i : Fin n, (v i - avg v) ^ 2 =
      (∑ i : Fin n, v i ^ 2) - 2 * avg v * (∑ i : Fin n, v i) + (n : ℝ) * avg v ^ 2 := by
    have hpt : ∀ i : Fin n, (v i - avg v) ^ 2 = v i ^ 2 - 2 * avg v * v i + avg v ^ 2 := by
      intro i; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hexp, havg]
  field_simp [hnR]
  ring

/-- `1 - completeWalkMat n` is symmetric PSD for every `n > 0`. -/
theorem one_sub_completeWalkMat_isSymmPSD {n : Nat} (hn : 0 < n) :
    IsSymmPSD (1 - completeWalkMat n) := by
  refine ⟨by ext i j; simp [Matrix.one_apply, completeWalkMat, eq_comm], fun v => ?_⟩
  rw [quadForm_one_sub_completeWalkMat hn]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Every `PortGraph n d` (`0 < d`) has a symmetric walk matrix. -/
theorem portGraph_walkMat_isSymm {n d : Nat} (_hd : 0 < d) (G : PortGraph n d) :
    (walkMat (portGraphToLabelled G)).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply]
  have h1 : ∀ x y : Fin n,
      walkMat (portGraphToLabelled G) x y =
        ((Finset.univ.filter fun p : Fin d => G.stepPort x p = y).card : ℝ) / (d : ℝ) := by
    intro x y
    rw [walkMat_eq_card_div, Fintype.card_fin]
    rfl
  rw [h1 v u, h1 u v]
  congr 1
  norm_cast
  refine Finset.card_bij
    (fun (p : Fin d) (hp : p ∈ Finset.univ.filter fun p : Fin d => G.stepPort v p = u) =>
      (G.rot (v, p)).2)
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    unfold PortGraph.stepPort at hp ⊢
    have hinv := G.rot_invol (v, p)
    rw [show (u, (G.rot (v, p)).2) = G.rot (v, p) from Prod.ext hp.symm rfl, hinv]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    unfold PortGraph.stepPort at hp₁ hp₂
    have hpair : G.rot (v, p₁) = G.rot (v, p₂) := Prod.ext (hp₁.trans hp₂.symm) heq
    have hinv := congrArg G.rot hpair
    rw [G.rot_invol, G.rot_invol] at hinv
    exact congrArg Prod.snd hinv
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    unfold PortGraph.stepPort at hq
    refine ⟨(G.rot (u, q)).2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold PortGraph.stepPort
      have hinv := G.rot_invol (u, q)
      rw [show (v, (G.rot (u, q)).2) = G.rot (u, q) from Prod.ext hq.symm rfl, hinv]
    · have hinv := G.rot_invol (u, q)
      rw [show (v, (G.rot (u, q)).2) = G.rot (u, q) from Prod.ext hq.symm rfl, hinv]

/-- For a symmetric stochastic matrix `T` (preserving constants), numerical radius `≤ lam` on `1^⊥`
is equivalent to operator norm `≤ lam` on `1^⊥`, proved purely algebraically without the spectral
theorem. -/
theorem symm_stochastic_numRadius_iff_opNorm {n : Nat} (_hn : 0 < n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hTsymm : T.IsSymm)
    (hTconst : ∀ c : ℝ, T.mulVec (fun _ => c) = fun _ => c)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ w : Fin n → ℝ, ∑ i, w i = 0 → |quadForm T w| ≤ lam * ∑ i, w i ^ 2) ↔
      (∀ w : Fin n → ℝ, ∑ i, w i = 0 → ∑ i, (T.mulVec w i) ^ 2 ≤ lam ^ 2 * ∑ i, w i ^ 2) := by
  have hTperp : ∀ w : Fin n → ℝ, ∑ i, w i = 0 → ∑ i, T.mulVec w i = 0 := by
    intro w hw
    have h1 : ∑ i : Fin n, T.mulVec w i = bilinForm T (fun _ => 1) w := by
      rw [bilinForm_eq_sum_mulVec]
      simp
    rw [h1, bilinForm_symm hTsymm, bilinForm_eq_sum_mulVec, hTconst 1]
    simpa using hw
  constructor
  · intro hnum w hw
    have hpol : ∀ u v : Fin n → ℝ, ∑ i, u i = 0 → ∑ i, v i = 0 →
        2 * bilinForm T u v ≤ lam * ((∑ i, u i ^ 2) + (∑ i, v i ^ 2)) := by
      intro u v hu hv
      have hsum_add : ∑ i, (u + v) i = 0 := by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hu, hv, add_zero]
      have hsum_sub : ∑ i, (u - v) i = 0 := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hu, hv, sub_self]
      have h1 := (abs_le.mp (hnum (u + v) hsum_add)).2
      have h2 := (abs_le.mp (hnum (u - v) hsum_sub)).1
      have h4 : quadForm T (u + v) - quadForm T (u - v) = 4 * bilinForm T u v := by
        unfold quadForm
        rw [bilinForm_add_left, bilinForm_add_right, bilinForm_add_right,
          bilinForm_sub_left, bilinForm_sub_right, bilinForm_sub_right,
          bilinForm_symm hTsymm v u]
        ring
      have hnorm : (∑ i, (u + v) i ^ 2) + (∑ i, (u - v) i ^ 2) =
          2 * ((∑ i, u i ^ 2) + (∑ i, v i ^ 2)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring
      nlinarith
    set A : ℝ := ∑ i, w i ^ 2 with hA_def
    set B : ℝ := ∑ i, (T.mulVec w i) ^ 2 with hB_def
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hTw_perp : ∑ i, T.mulVec w i = 0 := hTperp w hw
    have hstep : ∀ t : ℝ, 2 * t * B ≤ lam * (B + t ^ 2 * A) := by
      intro t
      have htw_perp : ∑ i, (t • w) i = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw, mul_zero]
      have hp := hpol (T.mulVec w) (t • w) hTw_perp htw_perp
      have hbil : bilinForm T (T.mulVec w) (t • w) = t * B := by
        rw [bilinForm_smul_right, bilinForm_eq_sum_mulVec]
        simp [hB_def, sq]
      have htw_norm : ∑ i, (t • w) i ^ 2 = t ^ 2 * A := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hA_def]
      rw [hbil, htw_norm] at hp
      linarith
    by_cases hBzero : B = 0
    · rw [hBzero]; positivity
    · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBzero)
      by_cases hlam0 : lam = 0
      · have h1 := hstep 1
        rw [hlam0] at h1
        linarith
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
        by_cases hAzero : A = 0
        · have hw0 : ∀ i, w i = 0 := by
            intro i
            have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j)) |>.mp
              hAzero i (Finset.mem_univ i)
            exact sq_eq_zero_iff.mp hi
          have hTw0 : ∀ i, T.mulVec w i = 0 := by
            intro i
            simp [Matrix.mulVec, dotProduct, hw0]
          have hB0' : B = 0 := Finset.sum_eq_zero fun i _ => by simp [hTw0 i]
          exact absurd hB0' hBzero
        · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAzero)
          have hdenom : 0 < lam * A := mul_pos hlam_pos hApos
          have ht := hstep (B / (lam * A))
          have hcalc : lam * (B + (B / (lam * A)) ^ 2 * A) =
              lam * B + B ^ 2 / (lam * A) := by
            field_simp [hlam_pos.ne', hApos.ne']
          rw [hcalc] at ht
          have hkey : B ^ 2 / (lam * A) ≤ lam * B := by
            have h2 : 2 * (B / (lam * A)) * B = 2 * (B ^ 2 / (lam * A)) := by ring
            linarith
          have hmul : B ^ 2 ≤ lam ^ 2 * A * B := by
            have h := (div_le_iff₀ hdenom).mp hkey
            nlinarith
          nlinarith
  · intro hop w hw
    have hcs : (∑ i : Fin n, w i * T.mulVec w i) ^ 2 ≤
        (∑ i : Fin n, w i ^ 2) * (∑ i : Fin n, (T.mulVec w i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (T.mulVec w)
    have hq : quadForm T w = ∑ i : Fin n, w i * T.mulVec w i := bilinForm_eq_sum_mulVec T w w
    have hopw := hop w hw
    have hA0 : 0 ≤ ∑ i : Fin n, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (quadForm T w) ^ 2 ≤ (lam * ∑ i : Fin n, w i ^ 2) ^ 2 := by
      rw [hq]
      calc (∑ i : Fin n, w i * T.mulVec w i) ^ 2
          ≤ (∑ i : Fin n, w i ^ 2) * (∑ i : Fin n, (T.mulVec w i) ^ 2) := hcs
        _ ≤ (∑ i : Fin n, w i ^ 2) * (lam ^ 2 * ∑ i : Fin n, w i ^ 2) :=
            mul_le_mul_of_nonneg_left hopw hA0
        _ = (lam * ∑ i : Fin n, w i ^ 2) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq (mul_nonneg hlam hA0)

/-- **Lemma 2.4 (MRSV '19 — Expander vs. Complete-Graph Spectral Approximation):**
For any `c`-regular undirected `PortGraph` `H` on `n > 0` vertices (`c > 0`) with walk matrix `T`
and complete-graph matrix `J = completeWalkMat n`, `λ(H) ≤ λ` holds if and only if
`I - T ≈_λ I - J` (for `λ ≥ 0`). -/
theorem lemma2_4_portGraph_iff {n c : Nat} (hn : 0 < n) (hc : 0 < c)
    (H : PortGraph n c) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsSpectral (portGraphToLabelled H) lam ↔
      SpectralApprox lam (1 - walkMat (portGraphToLabelled H)) (1 - completeWalkMat n) := by
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  set T := walkMat (portGraphToLabelled H) with hT_def
  have hTsymm : T.IsSymm := portGraph_walkMat_isSymm hc H
  have hTconst : ∀ a : ℝ, T.mulVec (fun _ => a) = fun _ => a := by
    intro a
    funext u
    have h := walk_eq_mulVec (portGraphToLabelled H) (fun _ => a) u
    rw [walk_const] at h
    exact h.symm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hquad_shift : ∀ v : Fin n → ℝ,
      let w : Fin n → ℝ := fun i => v i - avg v
      quadForm (1 - T) v = (∑ i, w i ^ 2) - quadForm T w := by
    intro v w
    have hw_sum : ∑ i : Fin n, w i = 0 := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        avg, Fintype.card_fin]
      field_simp [hnR.ne']
      ring
    have hv_eq : v = w + (fun _ => avg v) := by
      funext i; simp [w]
    have h1 : quadForm (1 - T) v = quadForm (1 - T) w := by
      have hmul0 : (1 - T).mulVec (fun _ => avg v) = 0 := by
        funext i
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, hTconst]
        ring
      have h1T_symm : (1 - T).IsSymm := isSymm_sub_mat isSymm_one_mat hTsymm
      rw [hv_eq]
      unfold quadForm
      rw [bilinForm_add_left, bilinForm_add_right, bilinForm_add_right,
        bilinForm_symm h1T_symm (fun _ => avg v) w]
      have hb0 : ∀ z : Fin n → ℝ, bilinForm (1 - T) z (fun _ => avg v) = 0 := by
        intro z
        rw [bilinForm_eq_sum_mulVec, hmul0]
        simp
      rw [hb0 w, hb0 (fun _ => avg v)]
      ring
    rw [h1, quadForm_sub, quadForm_one]
  have hiff_num :
      SpectralApprox lam (1 - T) (1 - completeWalkMat n) ↔
        ∀ w : Fin n → ℝ, ∑ i, w i = 0 → |quadForm T w| ≤ lam * ∑ i, w i ^ 2 := by
    rw [spectralApprox_iff_abs]
    constructor
    · intro h w hw
      have havg0 : avg w = 0 := by
        simp [avg, Fintype.card_fin, hw]
      have hq1 := hquad_shift w
      dsimp only at hq1
      simp only [havg0, sub_zero] at hq1
      have hqJ := quadForm_one_sub_completeWalkMat hn w
      simp only [havg0, sub_zero] at hqJ
      have hstep := h w
      rw [hq1, hqJ] at hstep
      have hdiff : ((∑ i, w i ^ 2) - quadForm T w) - ∑ i, w i ^ 2 = -quadForm T w := by ring
      rw [hdiff, abs_neg] at hstep
      exact hstep
    · intro h v
      set w : Fin n → ℝ := fun i => v i - avg v
      have hw : ∑ i : Fin n, w i = 0 := by
        simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          avg, Fintype.card_fin]
        field_simp [hnR.ne']
        ring
      have hq1 := hquad_shift v
      dsimp only at hq1
      have hqJ := quadForm_one_sub_completeWalkMat hn v
      rw [hq1, hqJ]
      have hdiff : ((∑ i, w i ^ 2) - quadForm T w) - ∑ i, w i ^ 2 = -quadForm T w := by ring
      rw [hdiff, abs_neg]
      exact h w hw
  rw [hiff_num, symm_stochastic_numRadius_iff_opNorm hn hTsymm hTconst hlam]
  constructor
  · rintro ⟨_, _, hspec⟩ w hw
    have havg0 : avg w = 0 := by simp [avg, Fintype.card_fin, hw]
    have hs := hspec w havg0
    have hwalk : ∀ u : Fin n, walk (portGraphToLabelled H) w u = T.mulVec w u :=
      walk_eq_mulVec (portGraphToLabelled H) w
    simp_rw [hwalk, avg, Fintype.card_fin] at hs
    rw [← mul_div_assoc] at hs
    exact (div_le_div_iff_of_pos_right hnR).mp hs
  · intro hop
    refine ⟨hlam, portGraph_inRegular hc H, fun w havg0 => ?_⟩
    have hw : ∑ i : Fin n, w i = 0 := by
      simp only [avg, Fintype.card_fin, div_eq_zero_iff] at havg0
      exact havg0.resolve_right hnR.ne'
    have hwalk : ∀ u : Fin n, walk (portGraphToLabelled H) w u = T.mulVec w u :=
      walk_eq_mulVec (portGraphToLabelled H) w
    simp_rw [hwalk, avg, Fintype.card_fin]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hop w hw) hnR.le

/-- Corollary: for any `c`-regular `PortGraph` `H` (`c > 0`), `1 - walkMat H` is symmetric PSD. -/
theorem portGraph_one_sub_walkMat_isSymmPSD {n c : Nat} (hc : 0 < c) (H : PortGraph n c) :
    IsSymmPSD (1 - walkMat (portGraphToLabelled H)) := by
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  refine ⟨isSymm_sub_mat isSymm_one_mat (portGraph_walkMat_isSymm hc H), fun v => ?_⟩
  by_cases hn : n = 0
  · subst hn; simp [quadForm, bilinForm]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h1 : IsSpectral (portGraphToLabelled H) 1 := by
      refine ⟨zero_le_one, portGraph_inRegular hc H, fun g _ => ?_⟩
      simpa [one_pow, one_mul] using inRegular_avg_walk_sq_le (portGraph_inRegular hc H) g
    have happrox := (lemma2_4_portGraph_iff hn_pos hc H zero_le_one).mp h1 v
    have h0 := happrox.1
    linarith

end SpectralOrder

/-! ## Section 2: Directed Approximation, Kernel Invariance, Claims C.1–C.3, & Lemma 4.2 -/

section DirectedAndPowerLemmas

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Directed `ε`-Approximation (`DirectedApprox`, Lemma 2.7 / Definition 2.6 of MRSV '19):**
bilinear formulation eliminating the Moore–Penrose pseudoinverse `L^{†/2}` (`[MRSV19-P2-2]`):
`∀ x y, xᵀ (Ltilde - L) y ≤ (ε / 2) * (xᵀ U x + yᵀ U y)` where `U = (L + Lᵀ) / 2`. -/
def DirectedApprox (ε : ℝ) (Ltilde L : Matrix ι ι ℝ) : Prop :=
  ∀ x y : ι → ℝ,
    bilinForm (Ltilde - L) x y ≤
      (ε / 2) * (quadForm (symPart L) x + quadForm (symPart L) y)

/-- **Lemma 2.7 (Absolute-Value Bilinear Form):** `DirectedApprox ε Ltilde L` implies
`|xᵀ (Ltilde - L) y| ≤ (ε / 2) * (xᵀ U x + yᵀ U y)` for all `x, y`. -/
theorem lemma2_7_directedApprox_abs {ε : ℝ} {Ltilde L : Matrix ι ι ℝ}
    (h : DirectedApprox ε Ltilde L) (x y : ι → ℝ) :
    |bilinForm (Ltilde - L) x y| ≤
      (ε / 2) * (quadForm (symPart L) x + quadForm (symPart L) y) := by
  rw [abs_le]
  refine ⟨?_, h x y⟩
  have hneg := h (-x) y
  rw [bilinForm_neg_left] at hneg
  have hq : quadForm (symPart L) (-x) = quadForm (symPart L) x := by
    unfold quadForm
    rw [bilinForm_neg_left]
    have h2 : bilinForm (symPart L) x (-x) = -bilinForm (symPart L) x x := by
      rw [bilinForm_symm (symPart_isSymm L), bilinForm_neg_left, bilinForm_symm (symPart_isSymm L)]
    rw [h2, neg_neg]
  rw [hq] at hneg
  linarith

/-- **Lemma 2.8 (MRSV '19 / CKP+ Lemma 3.6):** Directed `ε`-approximation implies undirected
`ε`-spectral approximation of the symmetrized parts `Utilde ≈_ε U`. -/
theorem lemma2_8_directed_imp_symm {ε : ℝ} {Ltilde L : Matrix ι ι ℝ}
    (h : DirectedApprox ε Ltilde L) :
    SpectralApprox ε (symPart Ltilde) (symPart L) := by
  rw [spectralApprox_iff_abs]
  intro v
  have habs := lemma2_7_directedApprox_abs h v v
  have hdiff : quadForm (symPart Ltilde) v - quadForm (symPart L) v =
      bilinForm (Ltilde - L) v v := by
    rw [quadForm_symPart, quadForm_symPart]
    exact (quadForm_sub Ltilde L v).symm
  rw [hdiff]
  linarith

/-- **3-Line Algebraic Polarization Lemma (`[MRSV19-P2-2]`):**
For symmetric matrices `A, B` with `-A ≼ B ≼ A` (i.e., `A - B ≽ 0` and `A + B ≽ 0`),
`|xᵀ B y| ≤ (1 / 2) * (xᵀ A x + yᵀ A y)` for all `x, y`, with zero pseudoinverses. -/
theorem symm_polarization_bilin_le {A B : Matrix ι ι ℝ}
    (hAsymm : A.IsSymm) (hBsymm : B.IsSymm)
    (hsub : ∀ z : ι → ℝ, 0 ≤ quadForm (A - B) z)
    (hadd : ∀ z : ι → ℝ, 0 ≤ quadForm (A + B) z)
    (x y : ι → ℝ) :
    |bilinForm B x y| ≤ (2 : ℝ)⁻¹ * (quadForm A x + quadForm A y) := by
  have hbound : ∀ u v : ι → ℝ,
      bilinForm B u v ≤ (2 : ℝ)⁻¹ * (quadForm A u + quadForm A v) := by
    intro u v
    have h1 := hsub (u + v)
    have h2 := hadd (u - v)
    have hid : quadForm (A - B) (u + v) + quadForm (A + B) (u - v) =
        2 * (quadForm A u + quadForm A v - 2 * bilinForm B u v) := by
      rw [quadForm_sub, quadForm_add]
      unfold quadForm
      rw [bilinForm_add_left, bilinForm_add_right, bilinForm_add_right,
        bilinForm_add_left, bilinForm_add_right, bilinForm_add_right,
        bilinForm_sub_left, bilinForm_sub_right, bilinForm_sub_right,
        bilinForm_sub_left, bilinForm_sub_right, bilinForm_sub_right,
        bilinForm_symm hAsymm v u, bilinForm_symm hBsymm v u]
      ring
    linarith
  rw [abs_le]
  refine ⟨?_, hbound x y⟩
  have hneg := hbound (-x) y
  rw [bilinForm_neg_left] at hneg
  have hqA : quadForm A (-x) = quadForm A x := by
    unfold quadForm
    rw [bilinForm_neg_left, bilinForm_symm hAsymm x (-x), bilinForm_neg_left,
      bilinForm_symm hAsymm x x, neg_neg]
  rw [hqA] at hneg
  linarith

/-- **Lemma 2.9 (MRSV '19 — Symmetric Directed vs. Undirected Equivalence, `[MRSV19-P2-2]`):**
For symmetric matrices `Ltilde, L`, `DirectedApprox ε Ltilde L ↔ SpectralApprox ε Ltilde L`,
proved purely via 3-line algebraic polarization without Moore–Penrose `L^{†/2}`. -/
theorem lemma2_9_symm_directed_iff_spectral {ε : ℝ} {Ltilde L : Matrix ι ι ℝ}
    (hLtilde : Ltilde.IsSymm) (hL : L.IsSymm) :
    DirectedApprox ε Ltilde L ↔ SpectralApprox ε Ltilde L := by
  constructor
  · intro h
    have hsym := lemma2_8_directed_imp_symm h
    rwa [symPart_eq_self hLtilde, symPart_eq_self hL] at hsym
  · intro h x y
    have hAsymm : (ε • L).IsSymm := isSymm_smul_mat ε hL
    have hBsymm : (Ltilde - L).IsSymm := isSymm_sub_mat hLtilde hL
    have hsub : ∀ z : ι → ℝ, 0 ≤ quadForm (ε • L - (Ltilde - L)) z := by
      intro z
      rw [quadForm_sub, quadForm_smul, quadForm_sub]
      linarith [(h z).2]
    have hadd : ∀ z : ι → ℝ, 0 ≤ quadForm (ε • L + (Ltilde - L)) z := by
      intro z
      rw [quadForm_add, quadForm_smul, quadForm_sub]
      linarith [(h z).1]
    have hpol := (abs_le.mp (symm_polarization_bilin_le hAsymm hBsymm hsub hadd x y)).2
    rw [quadForm_smul, quadForm_smul] at hpol
    rw [symPart_eq_self hL]
    linarith

/-- For a symmetric PSD matrix `L`, `vᵀ L v = 0` holds iff `L *ᵥ v = 0`. -/
theorem quadForm_eq_zero_iff_mulVec_eq_zero {L : Matrix ι ι ℝ} (hL : IsSymmPSD L)
    (v : ι → ℝ) :
    quadForm L v = 0 ↔ L.mulVec v = 0 := by
  constructor
  · intro hq0
    have hbil0 : ∀ u : ι → ℝ, bilinForm L v u = 0 := by
      intro u
      by_contra hbne
      set b : ℝ := bilinForm L v u with hb_def
      set q : ℝ := quadForm L u with hq_def
      have hq_nonneg : 0 ≤ q := hL.2 u
      have hden_pos : 0 < q + 1 := by linarith
      set t : ℝ := -b / (q + 1) with ht_def
      have hge0 : 0 ≤ quadForm L (v + t • u) := hL.2 (v + t • u)
      have hexp : quadForm L (v + t • u) = quadForm L v + 2 * t * b + t ^ 2 * q := by
        rw [hb_def, hq_def]
        unfold quadForm
        rw [bilinForm_add_left, bilinForm_add_right, bilinForm_add_right,
          bilinForm_smul_left, bilinForm_smul_right, bilinForm_smul_right,
          bilinForm_smul_left, bilinForm_symm hL.1 u v]
        ring
      rw [hexp, hq0] at hge0
      have hval : 0 + 2 * t * b + t ^ 2 * q = -(b ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
        rw [ht_def]
        field_simp [hden_pos.ne']
        ring
      rw [hval] at hge0
      have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hbne
      have hneg : -(b ^ 2 * (q + 2)) / (q + 1) ^ 2 < 0 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hden_pos)]
        nlinarith
      linarith
    funext i
    have hi := hbil0 (Pi.single i 1)
    rw [bilinForm_symm hL.1, bilinForm_eq_sum_mulVec] at hi
    simpa [Pi.single_apply] using hi
  · intro hmv
    rw [quadForm, bilinForm_eq_sum_mulVec, hmv]
    simp

/-- **Appendix B Kernel Invariance (with mandatory `ε < 1` guard):**
If `L, Ltilde` are symmetric PSD and `Ltilde ≈_ε L` with `ε < 1`, then `ker L = ker Ltilde`. -/
theorem appB_kernel_invariance {ε : ℝ} {Ltilde L : Matrix ι ι ℝ}
    (hε1 : ε < 1) (hL : IsSymmPSD L) (hLtilde : IsSymmPSD Ltilde)
    (happrox : SpectralApprox ε Ltilde L) (v : ι → ℝ) :
    L.mulVec v = 0 ↔ Ltilde.mulVec v = 0 := by
  rw [← quadForm_eq_zero_iff_mulVec_eq_zero hL, ← quadForm_eq_zero_iff_mulVec_eq_zero hLtilde]
  obtain ⟨hl, hu⟩ := happrox v
  have hLv := hL.2 v
  have hLtv := hLtilde.2 v
  constructor
  · intro h0
    rw [h0] at hu
    linarith
  · intro h0
    rw [h0] at hl
    have h1m : 0 < 1 - ε := by linarith
    nlinarith

/-- **Directed Kernel Inclusion (Definition 2.6, Condition 1):**
If `DirectedApprox ε Ltilde L` with `0 ≤ ε` and `U = symPart L` is PSD, then
`ker U ⊆ ker (Ltilde - L) ∩ ker ((Ltilde - L)ᵀ)`. -/
theorem directedApprox_ker_subset {ε : ℝ} {Ltilde L : Matrix ι ι ℝ}
    (hε : 0 ≤ ε) (hU : IsSymmPSD (symPart L)) (hdir : DirectedApprox ε Ltilde L)
    (x : ι → ℝ) (hx : (symPart L).mulVec x = 0) :
    (Ltilde - L).mulVec x = 0 ∧ (Ltilde - L)ᵀ.mulVec x = 0 := by
  have hqx : quadForm (symPart L) x = 0 := (quadForm_eq_zero_iff_mulVec_eq_zero hU x).mpr hx
  have hzero_left : ∀ y : ι → ℝ, bilinForm (Ltilde - L) x y = 0 := by
    intro y
    by_contra hne
    set b : ℝ := |bilinForm (Ltilde - L) x y| with hb_def
    have hb_pos : 0 < b := abs_pos.mpr hne
    set q : ℝ := quadForm (symPart L) y with hq_def
    have hq0 : 0 ≤ q := hU.2 y
    have hden_pos : 0 < ε * q + 1 := by nlinarith
    set t : ℝ := b / (ε * q + 1) with ht_def
    have ht_pos : 0 < t := div_pos hb_pos hden_pos
    have habs := lemma2_7_directedApprox_abs hdir x (t • y)
    have hqy : quadForm (symPart L) (t • y) = t ^ 2 * q := by
      rw [hq_def]
      unfold quadForm
      rw [bilinForm_smul_left, bilinForm_smul_right]
      ring
    rw [bilinForm_smul_right, abs_mul, abs_of_pos ht_pos, ← hb_def, hqx, hqy, zero_add] at habs
    have hcancel : b ≤ (ε / 2) * (t * q) := by nlinarith
    have hbound : (ε / 2) * (t * q) < b := by
      have hnum : ε * q < 2 * (ε * q + 1) := by nlinarith
      have h1 : (ε / 2) * (t * q) = b * ((ε * q) / (2 * (ε * q + 1))) := by
        rw [ht_def]; field_simp [hden_pos.ne']
      rw [h1]
      have hlt1 : (ε * q) / (2 * (ε * q + 1)) < 1 := (div_lt_one (by linarith)).mpr hnum
      nlinarith
    linarith
  have hzero_right : ∀ y : ι → ℝ, bilinForm (Ltilde - L) y x = 0 := by
    intro y
    by_contra hne
    set b : ℝ := |bilinForm (Ltilde - L) y x| with hb_def
    have hb_pos : 0 < b := abs_pos.mpr hne
    set q : ℝ := quadForm (symPart L) y with hq_def
    have hq0 : 0 ≤ q := hU.2 y
    have hden_pos : 0 < ε * q + 1 := by nlinarith
    set t : ℝ := b / (ε * q + 1) with ht_def
    have ht_pos : 0 < t := div_pos hb_pos hden_pos
    have habs := lemma2_7_directedApprox_abs hdir (t • y) x
    have hqy : quadForm (symPart L) (t • y) = t ^ 2 * q := by
      rw [hq_def]
      unfold quadForm
      rw [bilinForm_smul_left, bilinForm_smul_right]
      ring
    rw [bilinForm_smul_left, abs_mul, abs_of_pos ht_pos, ← hb_def, hqx, hqy, add_zero] at habs
    have hcancel : b ≤ (ε / 2) * (t * q) := by nlinarith
    have hbound : (ε / 2) * (t * q) < b := by
      have hnum : ε * q < 2 * (ε * q + 1) := by nlinarith
      have h1 : (ε / 2) * (t * q) = b * ((ε * q) / (2 * (ε * q + 1))) := by
        rw [ht_def]; field_simp [hden_pos.ne']
      rw [h1]
      have hlt1 : (ε * q) / (2 * (ε * q + 1)) < 1 := (div_lt_one (by linarith)).mpr hnum
      nlinarith
    linarith
  constructor
  · funext i
    have hi := hzero_right (Pi.single i 1)
    rw [bilinForm_eq_sum_mulVec] at hi
    simpa [Pi.single_apply] using hi
  · funext i
    have hi := hzero_left (Pi.single i 1)
    rw [← bilinForm_transpose, bilinForm_eq_sum_mulVec] at hi
    simpa [Pi.single_apply] using hi

/-- **Claim C.1 (MRSV '19 Appendix C):** If `N, Ntilde` are symmetric, `N` is PSD, `0 ≤ ε`, and
`I - Ntilde ≈_ε I - N`, then `I + Ntilde ≈_ε I + N`. -/
theorem claimC_1_one_add_approx {ε : ℝ} {Ntilde N : Matrix ι ι ℝ}
    (hε : 0 ≤ ε) (hNpsd : ∀ v : ι → ℝ, 0 ≤ quadForm N v)
    (happrox : SpectralApprox ε (1 - Ntilde) (1 - N)) :
    SpectralApprox ε (1 + Ntilde) (1 + N) := by
  rw [spectralApprox_iff_abs] at happrox ⊢
  intro v
  have h1 := happrox v
  have hNv := hNpsd v
  rw [quadForm_sub, quadForm_sub] at h1
  rw [quadForm_add, quadForm_add]
  have hdiff : (quadForm 1 v + quadForm Ntilde v) - (quadForm 1 v + quadForm N v) =
      -((quadForm 1 v - quadForm Ntilde v) - (quadForm 1 v - quadForm N v)) := by ring
  rw [hdiff, abs_neg]
  nlinarith

/-- The `2 × 2` block matrix `[[I, -N], [-N, I]]` on `ι ⊕ ι` used in Claims C.2–C.3 and Lemma 4.1. -/
def blockTwo (N : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
  | .inl i, .inl j => if i = j then 1 else 0
  | .inl i, .inr j => -N i j
  | .inr i, .inl j => -N i j
  | .inr i, .inr j => if i = j then 1 else 0

/-- Exact quadratic-form expansion of `blockTwo U` on `Sum.elim x y`. -/
theorem quadForm_blockTwo_expand {U : Matrix ι ι ℝ} (hU : U.IsSymm) (x y : ι → ℝ) :
    quadForm (blockTwo U) (Sum.elim x y) =
      (∑ i : ι, x i ^ 2) + (∑ i : ι, y i ^ 2) - 2 * bilinForm U x y := by
  conv_lhs => unfold quadForm bilinForm
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, blockTwo, Finset.sum_add_distrib]
  have h11 : ∑ i : ι, ∑ j : ι, x i * (if i = j then (1 : ℝ) else 0) * x j = ∑ i : ι, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have h22 : ∑ i : ι, ∑ j : ι, y i * (if i = j then (1 : ℝ) else 0) * y j = ∑ i : ι, y i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have h12 : ∑ i : ι, ∑ j : ι, x i * (-U i j) * y j = -bilinForm U x y := by
    unfold bilinForm
    simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib]
  have h21 : ∑ i : ι, ∑ j : ι, y i * (-U i j) * x j = -bilinForm U x y := by
    rw [← bilinForm_symm hU y x]
    unfold bilinForm
    simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib]
  rw [h11, h22, h12, h21]
  ring

/-- Polarization identity for `blockTwo U` (used in Claim C.2):
`[x; y]ᵀ (blockTwo U) [x; y] = (1/2) ((x+y)ᵀ (I-U) (x+y) + (x-y)ᵀ (I+U) (x-y))`. -/
theorem quadForm_blockTwo_eq_avg {U : Matrix ι ι ℝ} (hU : U.IsSymm) (x y : ι → ℝ) :
    quadForm (blockTwo U) (Sum.elim x y) =
      (2 : ℝ)⁻¹ * (quadForm (1 - U) (x + y) + quadForm (1 + U) (x - y)) := by
  rw [quadForm_blockTwo_expand hU, quadForm_sub, quadForm_add, quadForm_one, quadForm_one]
  have hsum : (∑ i : ι, (x + y) i ^ 2) + (∑ i : ι, (x - y) i ^ 2) =
      2 * ((∑ i : ι, x i ^ 2) + (∑ i : ι, y i ^ 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hUdiff : quadForm U (x + y) - quadForm U (x - y) = 4 * bilinForm U x y := by
    unfold quadForm
    rw [bilinForm_add_left, bilinForm_add_right, bilinForm_add_right,
      bilinForm_sub_left, bilinForm_sub_right, bilinForm_sub_right,
      bilinForm_symm hU y x]
    ring
  linarith

/-- **Claim C.2 (MRSV '19 Appendix C):** If `I - Ntilde ≈_ε I - N` and `I + Ntilde ≈_ε I + N`
for symmetric `N, Ntilde`, then `blockTwo Ntilde ≈_ε blockTwo N`. -/
theorem claimC_2_blockTwo_approx {ε : ℝ} {Ntilde N : Matrix ι ι ℝ}
    (hNt : Ntilde.IsSymm) (hN : N.IsSymm)
    (hsub : SpectralApprox ε (1 - Ntilde) (1 - N))
    (hadd : SpectralApprox ε (1 + Ntilde) (1 + N)) :
    SpectralApprox ε (blockTwo Ntilde) (blockTwo N) := by
  intro z
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    funext s; cases s <;> rfl
  rw [hz, quadForm_blockTwo_eq_avg hNt, quadForm_blockTwo_eq_avg hN]
  set x := z ∘ Sum.inl
  set y := z ∘ Sum.inr
  obtain ⟨h1l, h1u⟩ := hsub (x + y)
  obtain ⟨h2l, h2u⟩ := hadd (x - y)
  constructor <;> linarith

/-- **Claim C.3 (MRSV '19 Appendix C — Schur-Complement-Free Minimization):**
For symmetric `N` and all `x, y`, `[x; y]ᵀ (blockTwo N) [x; y] ≥ xᵀ (I - N²) x` with exact gap
`∑ i, (y i - (N *ᵥ x) i)^2`, attaining equality at `y = N *ᵥ x`. -/
theorem claimC_3_blockTwo_min {N : Matrix ι ι ℝ} (hN : N.IsSymm) (x y : ι → ℝ) :
    quadForm (blockTwo N) (Sum.elim x y) - quadForm (1 - N * N) x =
      ∑ i : ι, (y i - N.mulVec x i) ^ 2 := by
  rw [quadForm_blockTwo_expand hN, quadForm_sub, quadForm_one, quadForm_sq_of_symm hN]
  have hbil : bilinForm N x y = ∑ i : ι, y i * N.mulVec x i := by
    rw [bilinForm_symm hN, bilinForm_eq_sum_mulVec]
  rw [hbil]
  have hexp : ∑ i : ι, (y i - N.mulVec x i) ^ 2 =
      (∑ i : ι, y i ^ 2) - 2 * (∑ i : ι, y i * N.mulVec x i) + ∑ i : ι, (N.mulVec x i) ^ 2 := by
    have hpt : ∀ i : ι, (y i - N.mulVec x i) ^ 2 =
        y i ^ 2 - 2 * (y i * N.mulVec x i) + (N.mulVec x i) ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Lower bound form of Claim C.3: `xᵀ (I - N²) x ≤ [x; y]ᵀ (blockTwo N) [x; y]`. -/
theorem claimC_3_le {N : Matrix ι ι ℝ} (hN : N.IsSymm) (x y : ι → ℝ) :
    quadForm (1 - N * N) x ≤ quadForm (blockTwo N) (Sum.elim x y) := by
  have h := claimC_3_blockTwo_min hN x y
  have hnonneg : 0 ≤ ∑ i : ι, (y i - N.mulVec x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Tightness of Claim C.3 at `y = N *ᵥ x`. -/
theorem claimC_3_eq_at_mulVec {N : Matrix ι ι ℝ} (hN : N.IsSymm) (x : ι → ℝ) :
    quadForm (blockTwo N) (Sum.elim x (N.mulVec x)) = quadForm (1 - N * N) x := by
  have h := claimC_3_blockTwo_min hN x (N.mulVec x)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at h
  linarith

/-- **Lemma 4.2 (Operator-Order Core, Pseudoinverse-Free):**
For symmetric `Ntilde, N₁, N₂` with `N₂ * N₁ = N₁ * N₂`, `I - Ntilde ≈_ε I - N₁` (`0 ≤ ε`),
and the two Loewner inequalities `N₂ (I - N₁) N₂ ≼ I - N₁ ≼ I - N₂ N₁`, we have
`I - (1/2) (Ntilde N₂ + N₂ Ntilde) ≈_ε I - N₂ N₁`. -/
theorem lemma4_2_of_loewner {ε : ℝ} {Ntilde N₁ N₂ : Matrix ι ι ℝ}
    (hε : 0 ≤ ε)
    (hNt : Ntilde.IsSymm) (hN₁ : N₁.IsSymm) (hN₂ : N₂.IsSymm)
    (_hcomm : N₂ * N₁ = N₁ * N₂)
    (happrox : SpectralApprox ε (1 - Ntilde) (1 - N₁))
    (hlo1 : LoewnerLe (N₂ * (1 - N₁) * N₂) (1 - N₁))
    (hlo2 : LoewnerLe (1 - N₁) (1 - N₂ * N₁)) :
    SpectralApprox ε (1 - ((2 : ℝ)⁻¹) • (Ntilde * N₂ + N₂ * Ntilde)) (1 - N₂ * N₁) := by
  have h1Nt : (1 - Ntilde).IsSymm := isSymm_sub_mat isSymm_one_mat hNt
  have h1N₁ : (1 - N₁).IsSymm := isSymm_sub_mat isSymm_one_mat hN₁
  have hdir := (lemma2_9_symm_directed_iff_spectral h1Nt h1N₁).mpr happrox
  rw [spectralApprox_iff_abs]
  intro v
  have habs := lemma2_7_directedApprox_abs hdir (N₂.mulVec v) v
  rw [symPart_eq_self h1N₁] at habs
  have hLHS : quadForm (1 - ((2 : ℝ)⁻¹) • (Ntilde * N₂ + N₂ * Ntilde)) v -
      quadForm (1 - N₂ * N₁) v =
      bilinForm ((1 - Ntilde) - (1 - N₁)) (N₂.mulVec v) v := by
    have hmat : (1 - Ntilde) - (1 - N₁) = N₁ - Ntilde := by
      ext i j; simp [Matrix.sub_apply]
    rw [hmat, ← hN₂.eq, ← bilinForm_transpose_mul, hN₂.eq, Matrix.mul_sub]
    have hsym_q : quadForm (((2 : ℝ)⁻¹) • (Ntilde * N₂ + N₂ * Ntilde)) v =
        quadForm (N₂ * Ntilde) v := by
      rw [quadForm_smul, quadForm_add]
      have htr : (Ntilde * N₂)ᵀ = N₂ * Ntilde := by
        rw [Matrix.transpose_mul, hN₂.eq, hNt.eq]
      rw [← quadForm_transpose (Ntilde * N₂), htr]
      ring
    rw [quadForm_sub, quadForm_sub, hsym_q]
    unfold quadForm
    rw [bilinForm_sub, hN₂.eq]
    ring
  have hq_N2 : quadForm (1 - N₁) (N₂.mulVec v) ≤ quadForm (1 - N₂ * N₁) v := by
    have hconj : quadForm (1 - N₁) (N₂.mulVec v) = quadForm (N₂ * (1 - N₁) * N₂) v := by
      have h := quadForm_conj N₂ (1 - N₁) v
      rw [hN₂.eq] at h
      exact h.symm
    rw [hconj]
    exact le_trans (hlo1 v) (hlo2 v)
  have hq_v : quadForm (1 - N₁) v ≤ quadForm (1 - N₂ * N₁) v := hlo2 v
  rw [hLHS]
  calc |bilinForm ((1 - Ntilde) - (1 - N₁)) (N₂.mulVec v) v|
      ≤ (ε / 2) * (quadForm (1 - N₁) (N₂.mulVec v) + quadForm (1 - N₁) v) := habs
    _ ≤ (ε / 2) * (quadForm (1 - N₂ * N₁) v + quadForm (1 - N₂ * N₁) v) := by nlinarith
    _ = ε * quadForm (1 - N₂ * N₁) v := by ring

/-- Powers of a symmetric matrix are symmetric. -/
theorem isSymm_pow {X : Matrix ι ι ℝ} (hX : X.IsSymm) : ∀ k : Nat, (X ^ k).IsSymm
  | 0 => by ext i j; simp [Matrix.one_apply, eq_comm]
  | k + 1 => by
      rw [pow_succ, Matrix.IsSymm, Matrix.transpose_mul, (isSymm_pow hX k).eq, hX.eq]
      exact (Commute.pow_left (Commute.refl X) k).eq.symm

/-- Even powers `X ^ (2 * a)` of any symmetric matrix `X` are PSD. -/
theorem isSymmPSD_pow_even {X : Matrix ι ι ℝ} (hX : X.IsSymm) (a : Nat) :
    IsSymmPSD (X ^ (2 * a)) := by
  refine ⟨isSymm_pow hX (2 * a), fun v => ?_⟩
  have hmul : X ^ (2 * a) = X ^ a * X ^ a := by rw [← pow_add, two_mul]
  rw [hmul, quadForm_sq_of_symm (isSymm_pow hX a)]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Any power of a symmetric PSD matrix `X` is PSD (even `X^(2k) = (X^k)²`, odd `X^(2k+1) = X^k X X^k`). -/
theorem isSymmPSD_pow_of_isSymmPSD {X : Matrix ι ι ℝ} (hX : IsSymmPSD X) (k : Nat) :
    IsSymmPSD (X ^ k) := by
  refine ⟨isSymm_pow hX.1 k, fun v => ?_⟩
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hmul : X ^ (a + a) = X ^ a * X ^ a := pow_add X a a
    rw [hmul, quadForm_sq_of_symm (isSymm_pow hX.1 a)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hmul : X ^ (2 * a + 1) = (X ^ a)ᵀ * X * X ^ a := by
      rw [(isSymm_pow hX.1 a).eq, pow_succ, two_mul, pow_add]
      have hc : X ^ a * X = X * X ^ a := (Commute.pow_left (Commute.refl X) a).eq
      calc X ^ a * X ^ a * X = X ^ a * (X ^ a * X) := by rw [Matrix.mul_assoc]
        _ = X ^ a * (X * X ^ a) := by rw [hc]
        _ = X ^ a * X * X ^ a := by rw [Matrix.mul_assoc]
    rw [hmul, quadForm_conj]
    exact hX.2 _

/-- Contraction bound `∀ v, ‖X v‖² ≤ ‖v‖²` for symmetric `X` implies both `I - X ≽ 0` and `I + X ≽ 0`. -/
theorem contraction_imp_one_sub_and_add_psd {X : Matrix ι ι ℝ} (hX : X.IsSymm)
    (hnorm : ∀ v : ι → ℝ, quadForm (X * X) v ≤ quadForm 1 v) :
    IsSymmPSD (1 - X) ∧ IsSymmPSD (1 + X) := by
  have habs : ∀ v : ι → ℝ, |quadForm X v| ≤ quadForm 1 v := by
    intro v
    have hcs : (∑ i : ι, v i * X.mulVec v i) ^ 2 ≤
        (∑ i : ι, v i ^ 2) * (∑ i : ι, (X.mulVec v i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (X.mulVec v)
    have hq : quadForm X v = ∑ i : ι, v i * X.mulVec v i := bilinForm_eq_sum_mulVec X v v
    have h1 := hnorm v
    rw [quadForm_sq_of_symm hX, quadForm_one] at h1
    rw [quadForm_one]
    have h0 : 0 ≤ ∑ i : ι, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (quadForm X v) ^ 2 ≤ (∑ i : ι, v i ^ 2) ^ 2 := by
      rw [hq]
      nlinarith
    exact abs_le_of_sq_le_sq hsq h0
  refine ⟨⟨isSymm_sub_mat isSymm_one_mat hX, fun v => ?_⟩,
    ⟨isSymm_add_mat isSymm_one_mat hX, fun v => ?_⟩⟩
  · rw [quadForm_sub]; linarith [(abs_le.mp (habs v)).2]
  · rw [quadForm_add]; linarith [(abs_le.mp (habs v)).1]

/-- Contraction `‖X‖ ≤ 1` is preserved under matrix powers `X ^ k`. -/
theorem contraction_pow {X : Matrix ι ι ℝ} (hX : X.IsSymm)
    (hnorm : ∀ v : ι → ℝ, quadForm (X * X) v ≤ quadForm 1 v) :
    ∀ k : Nat, ∀ v : ι → ℝ, quadForm (X ^ k * X ^ k) v ≤ quadForm 1 v
  | 0, v => by simp
  | k + 1, v => by
      have hmul : X ^ (k + 1) * X ^ (k + 1) = (X ^ k)ᵀ * (X * X) * X ^ k := by
        rw [(isSymm_pow hX k).eq, pow_succ]
        have hc : X ^ k * X = X * X ^ k := (Commute.pow_left (Commute.refl X) k).eq
        calc (X ^ k * X) * (X ^ k * X) = X ^ k * (X * (X ^ k * X)) := by simp [Matrix.mul_assoc]
          _ = X ^ k * (X * (X * X ^ k)) := by rw [hc]
          _ = X ^ k * (X * X) * X ^ k := by simp [Matrix.mul_assoc]
      rw [hmul, quadForm_conj]
      calc quadForm (X * X) ((X ^ k).mulVec v)
          ≤ quadForm 1 ((X ^ k).mulVec v) := hnorm _
        _ = quadForm (X ^ k * X ^ k) v := by
            rw [quadForm_one, quadForm_sq_of_symm (isSymm_pow hX k)]
        _ ≤ quadForm 1 v := contraction_pow hX hnorm k v

/-- Telescoping matrix geometric identity: `(1 - Y) * ∑ j ∈ range a, Y^j = 1 - Y^a`. -/
theorem one_sub_mul_geom_sum (Y : Matrix ι ι ℝ) (a : Nat) :
    (1 - Y) * (∑ j ∈ Finset.range a, Y ^ j) = 1 - Y ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, pow_succ']
      abel

/-- **Algebraic Power Factorization 1 (`[MRSV19-P2-2]`, eliminating simultaneous diagonalization):**
For any symmetric contraction `X` (`‖X‖ ≤ 1`) and any `a : Nat`,
`X (I - X^{2a}) X ≼ I - X^{2a} ≼ I - X^{2a+1}`. -/
theorem loewner_pow_even_step {X : Matrix ι ι ℝ} (hX : X.IsSymm)
    (hnorm : ∀ v : ι → ℝ, quadForm (X * X) v ≤ quadForm 1 v) (a : Nat) :
    LoewnerLe (X * (1 - X ^ (2 * a)) * X) (1 - X ^ (2 * a)) ∧
    LoewnerLe (1 - X ^ (2 * a)) (1 - X * X ^ (2 * a)) := by
  have h1mX : IsSymmPSD (1 - X) := (contraction_imp_one_sub_and_add_psd hX hnorm).1
  constructor
  · intro v
    have hdiff : (1 - X ^ (2 * a)) - X * (1 - X ^ (2 * a)) * X =
        ∑ j ∈ Finset.range a, ((1 - X ^ 2) * X ^ j)ᵀ * ((1 - X ^ 2) * X ^ j) := by
      have hcomm1 : ∀ j : Nat, (1 - X ^ 2) * X ^ j = X ^ j * (1 - X ^ 2) := by
        intro j
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          ← pow_add, ← pow_add, Nat.add_comm]
      have hterm : ∀ j : Nat,
          ((1 - X ^ 2) * X ^ j)ᵀ * ((1 - X ^ 2) * X ^ j) =
            (1 - X ^ 2) * (1 - X ^ 2) * (X ^ 2) ^ j := by
        intro j
        have h1X2 : (1 - X ^ 2).IsSymm := isSymm_sub_mat isSymm_one_mat (isSymm_pow hX 2)
        rw [Matrix.transpose_mul, (isSymm_pow hX j).eq, h1X2.eq]
        calc X ^ j * (1 - X ^ 2) * ((1 - X ^ 2) * X ^ j)
            = ((1 - X ^ 2) * X ^ j) * ((1 - X ^ 2) * X ^ j) := by rw [hcomm1 j]
          _ = (1 - X ^ 2) * (X ^ j * (1 - X ^ 2)) * X ^ j := by simp [Matrix.mul_assoc]
          _ = (1 - X ^ 2) * ((1 - X ^ 2) * X ^ j) * X ^ j := by rw [← hcomm1 j]
          _ = (1 - X ^ 2) * (1 - X ^ 2) * (X ^ j * X ^ j) := by simp [Matrix.mul_assoc]
          _ = (1 - X ^ 2) * (1 - X ^ 2) * (X ^ 2) ^ j := by
                rw [← pow_add, ← two_mul, pow_mul]
      simp_rw [hterm, ← Matrix.mul_sum, Matrix.mul_assoc (1 - X ^ 2),
        one_sub_mul_geom_sum (X ^ 2) a, ← pow_mul]
      have hcomm2 : X * (1 - X ^ (2 * a)) * X = X ^ 2 * (1 - X ^ (2 * a)) := by
        have hc : X ^ (2 * a) * X = X * X ^ (2 * a) := (Commute.pow_left (Commute.refl X) _).eq
        calc X * (1 - X ^ (2 * a)) * X
            = (X - X * X ^ (2 * a)) * X := by rw [Matrix.mul_sub, Matrix.mul_one]
          _ = X * X - X * X ^ (2 * a) * X := by rw [Matrix.sub_mul]
          _ = X ^ 2 - X * (X ^ (2 * a) * X) := by rw [pow_two, Matrix.mul_assoc]
          _ = X ^ 2 - X * (X * X ^ (2 * a)) := by rw [hc]
          _ = X ^ 2 - X ^ 2 * X ^ (2 * a) := by rw [← Matrix.mul_assoc, ← pow_two]
          _ = X ^ 2 * (1 - X ^ (2 * a)) := by rw [Matrix.mul_sub, Matrix.mul_one]
      rw [hcomm2, Matrix.sub_mul, Matrix.one_mul]
    have hnonneg : 0 ≤ quadForm ((1 - X ^ (2 * a)) - X * (1 - X ^ (2 * a)) * X) v := by
      rw [hdiff, quadForm_finset_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [quadForm_transpose_mul_self]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [quadForm_sub] at hnonneg
    linarith
  · intro v
    have hdiff : (1 - X * X ^ (2 * a)) - (1 - X ^ (2 * a)) = (X ^ a)ᵀ * (1 - X) * X ^ a := by
      have hc : X * X ^ a = X ^ a * X := (Commute.pow_right (Commute.refl X) a).eq
      have h2 : X ^ a * (X * X ^ a) = X * X ^ (2 * a) := by
        calc X ^ a * (X * X ^ a) = X ^ a * (X ^ a * X) := by rw [hc]
          _ = (X ^ a * X ^ a) * X := by rw [Matrix.mul_assoc]
          _ = X ^ (2 * a) * X := by rw [← pow_add, ← two_mul]
          _ = X * X ^ (2 * a) := (Commute.pow_left (Commute.refl X) (2 * a)).eq
      rw [(isSymm_pow hX a).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_assoc, ← pow_add, ← two_mul, h2]
      ext i j; simp [Matrix.sub_apply]
    have hnonneg : 0 ≤ quadForm ((1 - X * X ^ (2 * a)) - (1 - X ^ (2 * a))) v := by
      rw [hdiff, quadForm_conj]
      exact h1mX.2 _
    rw [quadForm_sub] at hnonneg
    linarith

/-- **Algebraic Power Factorization 2 (`[MRSV19-P2-2]`, for Lemma 4.3 symmetric call):**
For any symmetric PSD contraction `X` (`0 ≼ X`, `‖X‖ ≤ 1`) and any `a : Nat`,
`X^{2a} (I - X) X^{2a} ≼ I - X ≼ I - X^{2a+1}`. -/
theorem loewner_step_pow_even {X : Matrix ι ι ℝ} (hXpsd : IsSymmPSD X)
    (hnorm : ∀ v : ι → ℝ, quadForm (X * X) v ≤ quadForm 1 v) (a : Nat) :
    LoewnerLe (X ^ (2 * a) * (1 - X) * X ^ (2 * a)) (1 - X) ∧
    LoewnerLe (1 - X) (1 - X ^ (2 * a) * X) := by
  have h1mX : IsSymmPSD (1 - X) := (contraction_imp_one_sub_and_add_psd hXpsd.1 hnorm).1
  have h1pX : IsSymmPSD (1 + X) := (contraction_imp_one_sub_and_add_psd hXpsd.1 hnorm).2
  have h1mX_symm : (1 - X).IsSymm := h1mX.1
  have hcomm_1mX : ∀ k : Nat, (1 - X) * X ^ k = X ^ k * (1 - X) := by
    intro k
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    have hc : X * X ^ k = X ^ k * X := (Commute.pow_right (Commute.refl X) k).eq
    rw [hc]
  have hcomm_1pX : ∀ k : Nat, (1 + X) * X ^ k = X ^ k * (1 + X) := by
    intro k
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    have hc : X * X ^ k = X ^ k * X := (Commute.pow_right (Commute.refl X) k).eq
    rw [hc]
  have hsq_pow : ∀ j : Nat, X ^ j * X ^ j = (X ^ 2) ^ j := by
    intro j
    calc X ^ j * X ^ j = X ^ (j + j) := (pow_add X j j).symm
      _ = X ^ (2 * j) := by rw [two_mul]
      _ = (X ^ 2) ^ j := pow_mul X 2 j
  constructor
  · intro v
    have hdiff : (1 - X) - X ^ (2 * a) * (1 - X) * X ^ (2 * a) =
        ∑ j ∈ Finset.range (2 * a),
          ((1 - X) * X ^ j)ᵀ * (1 + X) * ((1 - X) * X ^ j) := by
      have hterm : ∀ j : Nat,
          ((1 - X) * X ^ j)ᵀ * (1 + X) * ((1 - X) * X ^ j) =
            (1 - X) * ((1 - X ^ 2) * (X ^ 2) ^ j) := by
        intro j
        rw [Matrix.transpose_mul, (isSymm_pow hXpsd.1 j).eq, h1mX_symm.eq]
        have h1m1p : (1 - X) * (1 + X) = 1 - X ^ 2 := by
          rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            pow_two]
          ext i j; simp [Matrix.add_apply, Matrix.sub_apply]; ring
        have hcomm_1p1m : (1 + X) * (1 - X) = (1 - X) * (1 + X) := by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            h1m1p, pow_two]
          ext i j; simp [Matrix.add_apply, Matrix.sub_apply]
        calc X ^ j * (1 - X) * (1 + X) * ((1 - X) * X ^ j)
            = ((1 - X) * X ^ j) * (1 + X) * ((1 - X) * X ^ j) := by rw [hcomm_1mX j]
          _ = (1 - X) * (X ^ j * (1 + X)) * ((1 - X) * X ^ j) := by simp [Matrix.mul_assoc]
          _ = (1 - X) * ((1 + X) * X ^ j) * ((1 - X) * X ^ j) := by rw [← hcomm_1pX j]
          _ = (1 - X) * (1 + X) * (X ^ j * (1 - X)) * X ^ j := by simp [Matrix.mul_assoc]
          _ = (1 - X) * (1 + X) * ((1 - X) * X ^ j) * X ^ j := by rw [← hcomm_1mX j]
          _ = (1 - X) * ((1 + X) * (1 - X)) * (X ^ j * X ^ j) := by simp [Matrix.mul_assoc]
          _ = (1 - X) * ((1 - X) * (1 + X)) * (X ^ 2) ^ j := by
                rw [hcomm_1p1m, hsq_pow j]
          _ = (1 - X) * ((1 - X ^ 2) * (X ^ 2) ^ j) := by rw [h1m1p, Matrix.mul_assoc]
      simp_rw [hterm, ← Matrix.mul_sum, one_sub_mul_geom_sum (X ^ 2) (2 * a), ← pow_mul]
      have h4a : 2 * (2 * a) = 2 * a + 2 * a := by omega
      have hmove : X ^ (2 * a) * (1 - X) * X ^ (2 * a) =
          (1 - X) * (X ^ (2 * a) * X ^ (2 * a)) := by
        rw [← hcomm_1mX (2 * a), Matrix.mul_assoc]
      rw [hmove, h4a, Matrix.mul_sub, Matrix.mul_one, pow_add]
    have hnonneg : 0 ≤ quadForm ((1 - X) - X ^ (2 * a) * (1 - X) * X ^ (2 * a)) v := by
      rw [hdiff, quadForm_finset_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [quadForm_conj]
      exact h1pX.2 _
    rw [quadForm_sub] at hnonneg
    linarith
  · intro v
    have hstep_id : X * (1 - X ^ 2) =
        (1 - X)ᵀ * X * (1 - X) + (2 : ℝ) • (Xᵀ * (1 - X) * X) := by
      rw [h1mX_symm.eq, hXpsd.1.eq]
      have h1 : (1 - X) * X * (1 - X) = X - (2 : ℝ) • (X ^ 2) + X ^ 3 := by
        have hx1 : (1 - X) * X = X - X ^ 2 := by
          rw [Matrix.sub_mul, Matrix.one_mul, pow_two]
        rw [hx1, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← pow_two, ← pow_succ]
        ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
      have h2 : (2 : ℝ) • (X * (1 - X) * X) = (2 : ℝ) • (X ^ 2) - (2 : ℝ) • (X ^ 3) := by
        have hx2 : X * (1 - X) * X = X ^ 2 - X ^ 3 := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, pow_two, pow_succ, pow_two]
        rw [hx2, smul_sub]
      rw [h1, h2, Matrix.mul_sub, Matrix.mul_one, ← pow_succ']
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hdiff : (1 - X ^ (2 * a) * X) - (1 - X) =
        ∑ j ∈ Finset.range a,
          (((1 - X) * X ^ j)ᵀ * X * ((1 - X) * X ^ j) +
           (2 : ℝ) • ((X ^ (j + 1))ᵀ * (1 - X) * X ^ (j + 1))) := by
      have hterm : ∀ j : Nat,
          ((1 - X) * X ^ j)ᵀ * X * ((1 - X) * X ^ j) +
            (2 : ℝ) • ((X ^ (j + 1))ᵀ * (1 - X) * X ^ (j + 1)) =
          X * ((1 - X ^ 2) * (X ^ 2) ^ j) := by
        intro j
        have hA : ((1 - X) * X ^ j)ᵀ * X * ((1 - X) * X ^ j) =
            ((1 - X)ᵀ * X * (1 - X)) * (X ^ 2) ^ j := by
          rw [Matrix.transpose_mul, (isSymm_pow hXpsd.1 j).eq, h1mX_symm.eq]
          have hcX : X ^ j * X = X * X ^ j := (Commute.pow_left (Commute.refl X) j).eq
          calc X ^ j * (1 - X) * X * ((1 - X) * X ^ j)
              = ((1 - X) * X ^ j) * X * ((1 - X) * X ^ j) := by rw [hcomm_1mX j]
            _ = (1 - X) * (X ^ j * X) * ((1 - X) * X ^ j) := by simp [Matrix.mul_assoc]
            _ = (1 - X) * (X * X ^ j) * ((1 - X) * X ^ j) := by rw [hcX]
            _ = (1 - X) * X * (X ^ j * (1 - X)) * X ^ j := by simp [Matrix.mul_assoc]
            _ = (1 - X) * X * ((1 - X) * X ^ j) * X ^ j := by rw [← hcomm_1mX j]
            _ = (1 - X) * X * (1 - X) * (X ^ j * X ^ j) := by simp [Matrix.mul_assoc]
            _ = (1 - X) * X * (1 - X) * (X ^ 2) ^ j := by rw [hsq_pow j]
        have hB : (X ^ (j + 1))ᵀ * (1 - X) * X ^ (j + 1) =
            (Xᵀ * (1 - X) * X) * (X ^ 2) ^ j := by
          rw [(isSymm_pow hXpsd.1 (j + 1)).eq, hXpsd.1.eq]
          have h1p : X ^ (j + 1) = X * X ^ j := pow_succ' X j
          rw [h1p]
          calc X * X ^ j * (1 - X) * (X * X ^ j)
              = X * (X ^ j * (1 - X)) * (X * X ^ j) := by simp [Matrix.mul_assoc]
            _ = X * ((1 - X) * X ^ j) * (X * X ^ j) := by rw [← hcomm_1mX j]
            _ = X * (1 - X) * (X ^ j * X) * X ^ j := by simp [Matrix.mul_assoc]
            _ = X * (1 - X) * (X * X ^ j) * X ^ j := by
                  rw [(Commute.pow_left (Commute.refl X) j).eq]
            _ = X * (1 - X) * X * (X ^ j * X ^ j) := by simp [Matrix.mul_assoc]
            _ = X * (1 - X) * X * (X ^ 2) ^ j := by rw [hsq_pow j]
        rw [hA, hB, ← Matrix.smul_mul, ← Matrix.add_mul, ← hstep_id, Matrix.mul_assoc]
      simp_rw [hterm, ← Matrix.mul_sum, one_sub_mul_geom_sum (X ^ 2) a, ← pow_mul,
        Matrix.mul_sub, Matrix.mul_one]
      have hc : X * X ^ (2 * a) = X ^ (2 * a) * X := (Commute.pow_right (Commute.refl X) _).eq
      rw [hc]
      ext i j; simp [Matrix.sub_apply]
    have hnonneg : 0 ≤ quadForm ((1 - X ^ (2 * a) * X) - (1 - X)) v := by
      rw [hdiff, quadForm_finset_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [quadForm_add, quadForm_conj, quadForm_smul, quadForm_conj]
      linarith [hXpsd.2 (((1 - X) * X ^ j).mulVec v), h1mX.2 ((X ^ (j + 1)).mulVec v)]
    rw [quadForm_sub] at hnonneg
    linarith

/-- **Lemma 4.2 (Even-Power Plus-One Instantiation, Zero Diagonalization):**
For any symmetric contraction `X` (`‖X‖ ≤ 1`), symmetric `Ntilde`, `a : Nat`, and `0 ≤ ε`,
`I - Ntilde ≈_ε I - X^{2a}` implies `I - (1/2) (Ntilde X + X Ntilde) ≈_ε I - X^{2a+1}`. -/
theorem lemma4_2_pow_even_step {ε : ℝ} {Ntilde X : Matrix ι ι ℝ}
    (hε : 0 ≤ ε) (hNt : Ntilde.IsSymm) (hX : X.IsSymm)
    (hnorm : ∀ v : ι → ℝ, quadForm (X * X) v ≤ quadForm 1 v) (a : Nat)
    (happrox : SpectralApprox ε (1 - Ntilde) (1 - X ^ (2 * a))) :
    SpectralApprox ε (1 - ((2 : ℝ)⁻¹) • (Ntilde * X + X * Ntilde)) (1 - X ^ (2 * a + 1)) := by
  have hcomm : X * X ^ (2 * a) = X ^ (2 * a) * X := (Commute.pow_right (Commute.refl X) _).eq
  have hlo := loewner_pow_even_step hX hnorm a
  have hres := lemma4_2_of_loewner hε hNt (isSymm_pow hX (2 * a)) hX hcomm happrox hlo.1 hlo.2
  rwa [pow_succ']

/-- **Lemma 4.2 (Symmetric PSD Even-Power Multiplication Instantiation, Zero Diagonalization):**
For any symmetric PSD contraction `X` (`0 ≼ X`, `‖X‖ ≤ 1`), symmetric `Ntilde`, `a : Nat`, and
`0 ≤ ε`, `I - Ntilde ≈_ε I - X` implies
`I - (1/2) (Ntilde X^{2a} + X^{2a} Ntilde) ≈_ε I - X^{2a+1}`. -/
theorem lemma4_2_step_pow_even {ε : ℝ} {Ntilde X : Matrix ι ι ℝ}
    (hε : 0 ≤ ε) (hNt : Ntilde.IsSymm) (hXpsd : IsSymmPSD X)
    (hnorm : ∀ v : ι → ℝ, quadForm (X * X) v ≤ quadForm 1 v) (a : Nat)
    (happrox : SpectralApprox ε (1 - Ntilde) (1 - X)) :
    SpectralApprox ε
      (1 - ((2 : ℝ)⁻¹) • (Ntilde * X ^ (2 * a) + X ^ (2 * a) * Ntilde))
      (1 - X ^ (2 * a + 1)) := by
  have hcomm : X ^ (2 * a) * X = X * X ^ (2 * a) := (Commute.pow_left (Commute.refl X) _).eq
  have hlo := loewner_step_pow_even hXpsd hnorm a
  have hres := lemma4_2_of_loewner hε hNt hXpsd.1 (isSymm_pow hXpsd.1 (2 * a)) hcomm happrox
    hlo.1 hlo.2
  rwa [pow_succ]

end DirectedAndPowerLemmas

/-! ## Section 3: RVW Zig-Zag Family, Uniform `2 ^ 200`-Degree Tensor, & Repaired Theorem 3.3 -/

section AllSizeExpanders

/-- Explicit computable equivalence `Fin a × Fin b ≃ Fin (a * b)`. -/
def pairFinEquiv (a b : Nat) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.1 * b + p.2.1, by
    have h1 : p.1.1 + 1 ≤ a := p.1.isLt
    have h2 : p.2.1 < b := p.2.isLt
    calc p.1.1 * b + p.2.1 < p.1.1 * b + b := Nat.add_lt_add_left h2 _
      _ = (p.1.1 + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b h1⟩
  invFun z :=
    if hb : 0 < b then
      (⟨z.1 / b, (Nat.div_lt_iff_lt_mul hb).mpr z.isLt⟩, ⟨z.1 % b, Nat.mod_lt z.1 hb⟩)
    else
      False.elim (by
        have hz : z.1 < a * b := z.isLt
        have h0 : b = 0 := by omega
        have h1 : a * b = 0 := by rw [h0, Nat.mul_zero]
        omega)
  left_inv := by
    rintro ⟨x, y⟩
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 y
    simp only [hb, ↓reduceDIte]
    ext
    · dsimp only
      rw [Nat.mul_comm x.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm x.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
  right_inv := by
    intro z
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by
      have hz : z.1 < a * b := z.isLt
      have h1 : a * b = 0 := by rw [h0, Nat.mul_zero]
      omega
    simp only [hb, ↓reduceDIte]
    ext
    dsimp only
    rw [Nat.mul_comm (z.1 / b) b, Nat.div_add_mod]

/-- Tail-recursive list walk along a `PortGraph`, accumulating reversed return ports. -/
def portWalkAcc {n d : Nat} (G : PortGraph n d) :
    Fin n → List (Fin d) → List (Fin d) → Fin n × List (Fin d)
  | u, [], acc => (u, acc)
  | u, p :: ps, acc =>
      let r := G.rot (u, p)
      portWalkAcc G r.1 ps (r.2 :: acc)

private theorem portWalkAcc_append {n d : Nat} (G : PortGraph n d) (u : Fin n)
    (ps₁ ps₂ acc : List (Fin d)) :
    portWalkAcc G u (ps₁ ++ ps₂) acc =
      let r := portWalkAcc G u ps₁ acc
      portWalkAcc G r.1 ps₂ r.2 := by
  induction ps₁ generalizing u acc with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.cons_append, portWalkAcc]
      exact ih (G.rot (u, p)).1 ((G.rot (u, p)).2 :: acc)

private theorem portWalkAcc_acc_shift {n d : Nat} (G : PortGraph n d) (u : Fin n)
    (ps acc : List (Fin d)) :
    portWalkAcc G u ps acc =
      ((portWalkAcc G u ps []).1, (portWalkAcc G u ps []).2 ++ acc) := by
  induction ps generalizing u acc with
  | nil => simp [portWalkAcc]
  | cons p ps ih =>
      simp only [portWalkAcc]
      rw [ih (G.rot (u, p)).1 ((G.rot (u, p)).2 :: acc),
        ih (G.rot (u, p)).1 [(G.rot (u, p)).2], List.append_assoc, List.singleton_append]

private theorem portWalkAcc_length {n d : Nat} (G : PortGraph n d) (u : Fin n)
    (ps acc : List (Fin d)) :
    (portWalkAcc G u ps acc).2.length = ps.length + acc.length := by
  induction ps generalizing u acc with
  | nil => simp [portWalkAcc]
  | cons p ps ih =>
      simp only [portWalkAcc, List.length_cons]
      rw [ih]
      simp only [List.length_cons]
      omega

private theorem portWalkAcc_invol {n d : Nat} (G : PortGraph n d) (u : Fin n)
    (ps : List (Fin d)) :
    let r := portWalkAcc G u ps []
    portWalkAcc G r.1 r.2 [] = (u, ps) := by
  induction ps generalizing u with
  | nil => simp [portWalkAcc]
  | cons p ps ih =>
      dsimp only [portWalkAcc]
      rw [portWalkAcc_acc_shift G (G.rot (u, p)).1 ps [(G.rot (u, p)).2]]
      dsimp only
      rw [portWalkAcc_append]
      have hih := ih (G.rot (u, p)).1
      dsimp only at hih
      rw [hih]
      simp only [portWalkAcc]
      have hrot := G.rot_invol (u, p)
      rw [show ((G.rot (u, p)).1, (G.rot (u, p)).2) = G.rot (u, p) from rfl, hrot]

private theorem portWalkAcc_fst_eq_powNbr {n d : Nat} (G : PortGraph n d) :
    ∀ (t : Nat) (u : Fin n) (f : Fin t → Fin d),
      (portWalkAcc G u (List.ofFn f) []).1 = powNbr (portGraphToLabelled G) t u f
  | 0, u, _ => rfl
  | t + 1, u, f => by
      rw [List.ofFn_succ, portWalkAcc, portWalkAcc_acc_shift]
      exact portWalkAcc_fst_eq_powNbr G t (G.rot (u, f 0)).1 (Fin.tail f)

/-- Canonical equivalence `(Fin t → Fin d) ≃ Fin (d ^ t)` for `PortGraph` walk powers. -/
def finFunEquivPow (d : Nat) : (t : Nat) → (Fin t → Fin d) ≃ Fin (d ^ t)
  | 0 =>
      { toFun := fun _ => ⟨0, by simp⟩
        invFun := fun _ => Fin.elim0
        left_inv := fun f => by funext i; exact Fin.elim0 i
        right_inv := fun z => Fin.ext (by
          have h1 : z.1 < d ^ 0 := z.isLt
          have h2 : d ^ 0 = 1 := Nat.pow_zero d
          omega) }
  | t + 1 =>
      (Fin.consEquiv (fun _ => Fin d)).symm.trans <|
        ((Equiv.refl (Fin d)).prodCongr (finFunEquivPow d t)).trans <|
          (pairFinEquiv d (d ^ t)).trans (finCongr (by rw [pow_succ']))

private theorem portWalkAcc_ofFn_len {n d t : Nat} (G : PortGraph n d) (u : Fin n)
    (f : Fin t → Fin d) :
    (portWalkAcc G u (List.ofFn f) []).2.length = t := by
  have h := portWalkAcc_length G u (List.ofFn f) []
  simpa using h

private def portPowStep {n d t : Nat} (G : PortGraph n d) (uf : Fin n × (Fin t → Fin d)) :
    Fin n × (Fin t → Fin d) :=
  let r := portWalkAcc G uf.1 (List.ofFn uf.2) []
  (r.1, fun i => r.2.get (i.cast (portWalkAcc_ofFn_len G uf.1 uf.2).symm))

private theorem portPowStep_invol {n d t : Nat} (G : PortGraph n d) (uf : Fin n × (Fin t → Fin d)) :
    portPowStep G (portPowStep G uf) = uf := by
  rcases uf with ⟨u, f⟩
  unfold portPowStep
  dsimp only
  let r : Fin n × List (Fin d) := portWalkAcc G u (List.ofFn f) []
  let g : Fin t → Fin d := fun i => r.2.get (i.cast (portWalkAcc_ofFn_len G u f).symm)
  have hofFn : List.ofFn g = r.2 := by
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      exact (portWalkAcc_ofFn_len G u f).symm
    · intro i hi1 hi2
      simp [g]
  have hinv := portWalkAcc_invol G u (List.ofFn f)
  dsimp only at hinv
  have hwalk : portWalkAcc G r.1 (List.ofFn g) [] = (u, List.ofFn f) := by
    rw [hofFn]; exact hinv
  apply Prod.ext
  · dsimp only
    exact congrArg Prod.fst hwalk
  · dsimp only
    funext i
    have hlist : (portWalkAcc G r.1 (List.ofFn g) []).2 = List.ofFn f :=
      congrArg Prod.snd hwalk
    have hget : ∀ (l₁ l₂ : List (Fin d)) (h : l₁ = l₂) (h1 : l₁.length = t) (h2 : l₂.length = t),
        l₁.get (i.cast h1.symm) = l₂.get (i.cast h2.symm) := by
      rintro _ _ rfl _ _; rfl
    rw [hget _ (List.ofFn f) hlist (portWalkAcc_ofFn_len G r.1 g) List.length_ofFn]
    simp

/-- **`t`-th Walk Power of a `PortGraph` (`portGraphPow G t : PortGraph n (d ^ t)`):**
follows `t` consecutive steps and reverses the list of return ports, forming an exact involution
whose walk operator matches `LabelledGraph.pow`. -/
def portGraphPow {n d : Nat} (G : PortGraph n d) (t : Nat) : PortGraph n (d ^ t) where
  rot := fun ⟨u, idx⟩ =>
    let res := portPowStep G (u, (finFunEquivPow d t).symm idx)
    (res.1, finFunEquivPow d t res.2)
  rot_invol := by
    rintro ⟨u, idx⟩
    dsimp only
    simp only [Equiv.symm_apply_apply]
    have h := portPowStep_invol G (u, (finFunEquivPow d t).symm idx)
    apply Prod.ext
    · dsimp only
      exact congrArg Prod.fst h
    · dsimp only
      rw [congrArg Prod.snd h, Equiv.apply_symm_apply]

/-- Spectral contraction of `portGraphPow G t`: `λ(G ^ t) ≤ λ(G) ^ t`. -/
theorem portGraphPow_isSpectral {n d : Nat} (hd : 0 < d) (G : PortGraph n d)
    {lam : ℝ} (hG : IsSpectral (portGraphToLabelled G) lam) (t : Nat) :
    IsSpectral (portGraphToLabelled (portGraphPow G t)) (lam ^ t) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpow : IsSpectral ((portGraphToLabelled G).pow t) (lam ^ t) := hG.pow t
  have hrelabel : portGraphToLabelled (portGraphPow G t) =
      relabelEdges ((portGraphToLabelled G).pow t) (finFunEquivPow d t).symm := by
    cases G; unfold portGraphToLabelled relabelEdges LabelledGraph.pow
    congr 1; funext u idx
    exact portWalkAcc_fst_eq_powNbr _ t u ((finFunEquivPow d t).symm idx)
  rw [hrelabel]
  exact isSpectral_relabelEdges hpow (finFunEquivPow d t).symm

/-- **RVW Zig-Zag Product of `PortGraph`s (`zigZagPortGraph A B : PortGraph (N * M) (D * D)`):**
given outer graph `A : PortGraph N M` and inner cloud graph `B : PortGraph M D`, maps vertex
`(u, a) ∈ Fin N × Fin M` and port pair `(i, j) ∈ Fin D × Fin D` through
`(a', i') = B.rot (a, i)`, `(v, b') = A.rot (u, a')`, `(b, j') = B.rot (b', j)` to
`((v, b), (j', i'))`. -/
def zigZagPortGraph {N M D : Nat} (A : PortGraph N M) (B : PortGraph M D) :
    PortGraph (N * M) (D * D) where
  rot := fun ⟨vIdx, pIdx⟩ =>
    let ua := (pairFinEquiv N M).symm vIdx
    let ij := (pairFinEquiv D D).symm pIdx
    let step1 := B.rot (ua.2, ij.1)
    let step2 := A.rot (ua.1, step1.1)
    let step3 := B.rot (step2.2, ij.2)
    (pairFinEquiv N M (step2.1, step3.1), pairFinEquiv D D (step3.2, step1.2))
  rot_invol := by
    rintro ⟨vIdx, pIdx⟩
    dsimp only
    simp only [Equiv.symm_apply_apply]
    set ua := (pairFinEquiv N M).symm vIdx
    set ij := (pairFinEquiv D D).symm pIdx
    set step1 := B.rot (ua.2, ij.1)
    set step2 := A.rot (ua.1, step1.1)
    set step3 := B.rot (step2.2, ij.2)
    have h1 : B.rot (step3.1, step3.2) = (step2.2, ij.2) := B.rot_invol (step2.2, ij.2)
    have h2 : A.rot (step2.1, (B.rot (step3.1, step3.2)).1) = (ua.1, step1.1) := by
      rw [h1]; exact A.rot_invol (ua.1, step1.1)
    have h3 : B.rot (step1.1, step1.2) = (ua.2, ij.1) := B.rot_invol (ua.2, ij.1)
    ext
    · dsimp only
      have hpair : ((A.rot (step2.1, (B.rot (step3.1, step3.2)).1)).1,
          (B.rot ((A.rot (step2.1, (B.rot (step3.1, step3.2)).1)).2, step1.2)).1) = ua := by
        rw [h2, h3]
      rw [hpair, Equiv.apply_symm_apply]
    · dsimp only
      have hpair : ((B.rot ((A.rot (step2.1, (B.rot (step3.1, step3.2)).1)).2, step1.2)).2,
          (B.rot (step3.1, step3.2)).2) = ij := by
        rw [h2, h3, h1]
      rw [hpair, Equiv.apply_symm_apply]

/-- `L₂`-norm triangle inequality under finite uniform averages `avg`. -/
private theorem sqrt_avg_add_le {α : Type} [Fintype α] (f g : α → ℝ) :
    √(avg (fun x => (f x + g x) ^ 2)) ≤
      √(avg (fun x => f x ^ 2)) + √(avg (fun x => g x ^ 2)) := by
  have hf0 : 0 ≤ avg (fun x => f x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hg0 : 0 ≤ avg (fun x => g x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hcs : avg (fun x => f x * g x) ≤ √(avg (fun x => f x ^ 2)) * √(avg (fun x => g x ^ 2)) :=
    (le_abs_self _).trans (abs_avg_mul_le f g)
  have hexp : avg (fun x => (f x + g x) ^ 2) =
      avg (fun x => f x ^ 2) + 2 * avg (fun x => f x * g x) + avg (fun x => g x ^ 2) := by
    have hpt : (fun x => (f x + g x) ^ 2) =
        fun x => (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 := by funext x; ring
    rw [hpt, avg_add, avg_add, avg_const_mul]
  have hsq : avg (fun x => (f x + g x) ^ 2) ≤
      (√(avg (fun x => f x ^ 2)) + √(avg (fun x => g x ^ 2))) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hf0, Real.sq_sqrt hg0]
    linarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩

/-- **RVW Zig-Zag Spectral Contraction Bound (`zigZagPortGraph_isSpectral`):**
If `λ(A) ≤ α` and `λ(B) ≤ β` (`0 ≤ α, 0 ≤ β`), then
`λ(A Ⓩ B) ≤ α + 2 * β + β ^ 2`, proved via the 4-term `B̃ R_A B̃ = (P + E) R_A (P + E)` expansion. -/
theorem zigZagPortGraph_isSpectral {N M D : Nat} (_hN : 0 < N) (hM : 0 < M) (hD : 0 < D)
    (A : PortGraph N M) (B : PortGraph M D) {α β : ℝ}
    (hA : IsSpectral (portGraphToLabelled A) α)
    (hB : IsSpectral (portGraphToLabelled B) β) :
    IsSpectral (portGraphToLabelled (zigZagPortGraph A B)) (α + 2 * β + β ^ 2) := by
  obtain ⟨hα0, _, hAspec⟩ := hA
  obtain ⟨hβ0, _, hBspec⟩ := hB
  have hlam0 : 0 ≤ α + 2 * β + β ^ 2 := by positivity
  refine ⟨hlam0, portGraph_inRegular (Nat.mul_pos hD hD) (zigZagPortGraph A B), fun g hg => ?_⟩
  let f : Fin N × Fin M → ℝ := fun p => g (pairFinEquiv N M p)
  have hf_avg : avg f = 0 := by
    rw [← avg_equiv (pairFinEquiv N M) g] at hg
    exact hg
  let Bop : (Fin N × Fin M → ℝ) → (Fin N × Fin M → ℝ) :=
    fun h p => walk (portGraphToLabelled B) (fun x => h (p.1, x)) p.2
  let Rop : (Fin N × Fin M → ℝ) → (Fin N × Fin M → ℝ) :=
    fun h p => h (A.rot p)
  let Pop : (Fin N × Fin M → ℝ) → (Fin N × Fin M → ℝ) :=
    fun h p => avg (fun x : Fin M => h (p.1, x))
  let Eop : (Fin N × Fin M → ℝ) → (Fin N × Fin M → ℝ) :=
    fun h p => Bop h p - Pop h p
  -- Express `walk (zigZagPortGraph A B) g` as `Bop (Rop (Bop f))`
  have hwalk_eq : ∀ p : Fin N × Fin M,
      walk (portGraphToLabelled (zigZagPortGraph A B)) g (pairFinEquiv N M p) =
        Bop (Rop (Bop f)) p := by
    intro ⟨u, a⟩
    unfold walk portGraphToLabelled PortGraph.stepPort zigZagPortGraph
    dsimp only
    rw [← avg_equiv (pairFinEquiv D D)]
    simp only [Equiv.symm_apply_apply]
    rw [avg_prod]
    rfl
  -- Transport averages between `Fin (N * M)` and `Fin N × Fin M`
  have hLHS : avg (fun v : Fin (N * M) =>
        walk (portGraphToLabelled (zigZagPortGraph A B)) g v ^ 2) =
      avg (fun p : Fin N × Fin M => Bop (Rop (Bop f)) p ^ 2) := by
    rw [← avg_equiv (pairFinEquiv N M)]
    congr 1; funext p; rw [hwalk_eq p]
  have hRHS : avg (fun v : Fin (N * M) => g v ^ 2) = avg (fun p : Fin N × Fin M => f p ^ 2) :=
    (avg_equiv (pairFinEquiv N M) (fun v => g v ^ 2)).symm
  rw [hLHS, hRHS]
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  -- Operator norm bounds on `Pop`, `Rop`, `Eop`, and `Pop ∘ Rop ∘ Pop`
  have hPop_norm : ∀ h : Fin N × Fin M → ℝ,
      avg (fun p => Pop h p ^ 2) ≤ avg (fun p => h p ^ 2) := by
    intro h
    rw [avg_prod, avg_prod]
    refine avg_mono fun u => ?_
    have hconst : avg (fun _ : Fin M => avg (fun x : Fin M => h (u, x)) ^ 2) =
        avg (fun x : Fin M => h (u, x)) ^ 2 := avg_const _
    rw [hconst]
    have hcs := avg_mul_sq_le (fun _ : Fin M => (1 : ℝ)) (fun x : Fin M => h (u, x))
    simpa [one_mul, one_pow, avg_const] using hcs
  have hRop_norm : ∀ h : Fin N × Fin M → ℝ,
      avg (fun p => Rop h p ^ 2) = avg (fun p => h p ^ 2) := by
    intro h
    exact avg_equiv (portGraphRotEquiv A) (fun p => h p ^ 2)
  have hEop_norm : ∀ h : Fin N × Fin M → ℝ,
      avg (fun p => Eop h p ^ 2) ≤ β ^ 2 * avg (fun p => h p ^ 2) := by
    intro h
    rw [avg_prod, avg_prod, ← avg_const_mul]
    refine avg_mono fun u => ?_
    let hu : Fin M → ℝ := fun x => h (u, x) - avg (fun y : Fin M => h (u, y))
    have hhu0 : avg hu = 0 := by
      simp only [hu, avg_sub, avg_const, sub_self]
    have hEeq : (fun x : Fin M => Eop h (u, x)) = walk (portGraphToLabelled B) hu := by
      funext x
      simp only [Eop, Bop, Pop, hu, walk_sub, walk_const]
    have hstep := hBspec hu hhu0
    have hsub : avg (fun x : Fin M => hu x ^ 2) ≤ avg (fun x : Fin M => h (u, x) ^ 2) :=
      avg_sq_sub_avg_le (fun x => h (u, x))
    have hsq_eq : (fun x : Fin M => Eop h (u, x) ^ 2) =
        fun x => walk (portGraphToLabelled B) hu x ^ 2 := by
      funext x; rw [congrFun hEeq x]
    rw [hsq_eq]
    calc avg (fun x : Fin M => walk (portGraphToLabelled B) hu x ^ 2)
        ≤ β ^ 2 * avg (fun x : Fin M => hu x ^ 2) := hstep
      _ ≤ β ^ 2 * avg (fun x : Fin M => h (u, x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsub (sq_nonneg β)
  have hPRP_norm : avg (fun p => Pop (Rop (Pop f)) p ^ 2) ≤ α ^ 2 * avg (fun p => f p ^ 2) := by
    let fbar : Fin N → ℝ := fun u => avg (fun x : Fin M => f (u, x))
    have hfbar0 : avg fbar = 0 := by
      rw [← avg_prod f]; exact hf_avg
    have hPRPe : ∀ u : Fin N, ∀ a : Fin M,
        Pop (Rop (Pop f)) (u, a) = walk (portGraphToLabelled A) fbar u := by
      intro u a; rfl
    rw [avg_prod]
    have hL1 : avg (fun u : Fin N => avg (fun a : Fin M => Pop (Rop (Pop f)) (u, a) ^ 2)) =
        avg (fun u : Fin N => walk (portGraphToLabelled A) fbar u ^ 2) := by
      congr 1; funext u
      have hconst : (fun a : Fin M => Pop (Rop (Pop f)) (u, a) ^ 2) =
          fun _ => walk (portGraphToLabelled A) fbar u ^ 2 := by funext a; rw [hPRPe u a]
      rw [hconst, avg_const]
    rw [hL1]
    have hstep := hAspec fbar hfbar0
    have hfb_le : avg (fun u : Fin N => fbar u ^ 2) ≤ avg (fun p : Fin N × Fin M => f p ^ 2) := by
      have h1 : avg (fun u : Fin N => fbar u ^ 2) = avg (fun p : Fin N × Fin M => Pop f p ^ 2) := by
        rw [avg_prod]
        congr 1; funext u
        exact (avg_const (fbar u ^ 2)).symm
      rw [h1]
      exact hPop_norm f
    exact hstep.trans (mul_le_mul_of_nonneg_left hfb_le (sq_nonneg α))
  -- Expand `Bop (Rop (Bop f)) = PRP + PRE + ERP + ERE`
  have hexpand : Bop (Rop (Bop f)) = fun p =>
      (Pop (Rop (Pop f)) p + Pop (Rop (Eop f)) p) +
      (Eop (Rop (Pop f)) p + Eop (Rop (Eop f)) p) := by
    funext p
    have hB_split : ∀ h : Fin N × Fin M → ℝ, ∀ q, Bop h q = Pop h q + Eop h q := fun h q => by
      dsimp only [Eop]; ring
    have hR_add : ∀ h₁ h₂ : Fin N × Fin M → ℝ, Rop (fun q => h₁ q + h₂ q) =
        fun q => Rop h₁ q + Rop h₂ q := fun _ _ => rfl
    have hP_add : ∀ h₁ h₂ : Fin N × Fin M → ℝ, Pop (fun q => h₁ q + h₂ q) =
        fun q => Pop h₁ q + Pop h₂ q := fun h₁ h₂ => by
      funext q; exact avg_add _ _
    have hB_add : ∀ h₁ h₂ : Fin N × Fin M → ℝ, Bop (fun q => h₁ q + h₂ q) =
        fun q => Bop h₁ q + Bop h₂ q := fun h₁ h₂ => by
      funext q; exact congrFun (walk_add (portGraphToLabelled B) _ _) q.2
    have hE_add : ∀ h₁ h₂ : Fin N × Fin M → ℝ, Eop (fun q => h₁ q + h₂ q) =
        fun q => Eop h₁ q + Eop h₂ q := fun h₁ h₂ => by
      funext q
      dsimp only [Eop]
      rw [congrFun (hB_add h₁ h₂) q, congrFun (hP_add h₁ h₂) q]
      ring
    have hf_split : Bop f = fun q => Pop f q + Eop f q := funext (hB_split f)
    rw [hB_split (Rop (Bop f)) p, hf_split, hR_add, congrFun (hP_add _ _) p,
      congrFun (hE_add _ _) p]
  -- Apply `L₂` triangle inequality with opaque norm variables so `linarith` stays instant
  set nf := √(avg (fun p : Fin N × Fin M => f p ^ 2)) with hnf_def
  set s1 := √(avg (fun p => Pop (Rop (Pop f)) p ^ 2))
  set s2 := √(avg (fun p => Pop (Rop (Eop f)) p ^ 2))
  set s3 := √(avg (fun p => Eop (Rop (Pop f)) p ^ 2))
  set s4 := √(avg (fun p => Eop (Rop (Eop f)) p ^ 2))
  have h1 : s1 ≤ α * nf := by
    calc s1 ≤ √(α ^ 2 * avg (fun p => f p ^ 2)) := Real.sqrt_le_sqrt hPRP_norm
      _ = α * nf := by rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα0]
  have h2 : s2 ≤ β * nf := by
    have hle : avg (fun p => Pop (Rop (Eop f)) p ^ 2) ≤ β ^ 2 * avg (fun p => f p ^ 2) :=
      (hPop_norm (Rop (Eop f))).trans ((hRop_norm (Eop f)).le.trans (hEop_norm f))
    calc s2 ≤ √(β ^ 2 * avg (fun p => f p ^ 2)) := Real.sqrt_le_sqrt hle
      _ = β * nf := by rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ0]
  have h3 : s3 ≤ β * nf := by
    have hle : avg (fun p => Eop (Rop (Pop f)) p ^ 2) ≤ β ^ 2 * avg (fun p => f p ^ 2) := by
      calc avg (fun p => Eop (Rop (Pop f)) p ^ 2)
          ≤ β ^ 2 * avg (fun p => Rop (Pop f) p ^ 2) := hEop_norm (Rop (Pop f))
        _ = β ^ 2 * avg (fun p => Pop f p ^ 2) := by rw [hRop_norm (Pop f)]
        _ ≤ β ^ 2 * avg (fun p => f p ^ 2) := mul_le_mul_of_nonneg_left (hPop_norm f) (sq_nonneg β)
    calc s3 ≤ √(β ^ 2 * avg (fun p => f p ^ 2)) := Real.sqrt_le_sqrt hle
      _ = β * nf := by rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ0]
  have h4 : s4 ≤ β ^ 2 * nf := by
    have hle : avg (fun p => Eop (Rop (Eop f)) p ^ 2) ≤ (β ^ 2) ^ 2 * avg (fun p => f p ^ 2) := by
      calc avg (fun p => Eop (Rop (Eop f)) p ^ 2)
          ≤ β ^ 2 * avg (fun p => Rop (Eop f) p ^ 2) := hEop_norm (Rop (Eop f))
        _ = β ^ 2 * avg (fun p => Eop f p ^ 2) := by rw [hRop_norm (Eop f)]
        _ ≤ β ^ 2 * (β ^ 2 * avg (fun p => f p ^ 2)) :=
            mul_le_mul_of_nonneg_left (hEop_norm f) (sq_nonneg β)
        _ = (β ^ 2) ^ 2 * avg (fun p => f p ^ 2) := by ring
    calc s4 ≤ √((β ^ 2) ^ 2 * avg (fun p => f p ^ 2)) := Real.sqrt_le_sqrt hle
      _ = β ^ 2 * nf := by rw [Real.sqrt_mul (sq_nonneg (β ^ 2)), Real.sqrt_sq (sq_nonneg β)]
  set sTot := √(avg (fun p => Bop (Rop (Bop f)) p ^ 2)) with hsTot_def
  have htri : sTot ≤ (α + 2 * β + β ^ 2) * nf := by
    have hEq : sTot = √(avg (fun p =>
        ((Pop (Rop (Pop f)) p + Pop (Rop (Eop f)) p) +
         (Eop (Rop (Pop f)) p + Eop (Rop (Eop f)) p)) ^ 2)) := by
      rw [hsTot_def, hexpand]
    set sL := √(avg (fun p => (Pop (Rop (Pop f)) p + Pop (Rop (Eop f)) p) ^ 2))
    set sR := √(avg (fun p => (Eop (Rop (Pop f)) p + Eop (Rop (Eop f)) p) ^ 2))
    have ht1 : sTot ≤ sL + sR := by
      rw [hEq]
      exact sqrt_avg_add_le
        (fun p => Pop (Rop (Pop f)) p + Pop (Rop (Eop f)) p)
        (fun p => Eop (Rop (Pop f)) p + Eop (Rop (Eop f)) p)
    have ht2 : sL ≤ s1 + s2 := sqrt_avg_add_le (Pop (Rop (Pop f))) (Pop (Rop (Eop f)))
    have ht3 : sR ≤ s3 + s4 := sqrt_avg_add_le (Eop (Rop (Pop f))) (Eop (Rop (Eop f)))
    linarith
  have hsTot0 : 0 ≤ sTot := Real.sqrt_nonneg _
  have hsq_l : avg (fun p => Bop (Rop (Bop f)) p ^ 2) = sTot ^ 2 :=
    (Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)).symm
  have hsq_r : (α + 2 * β + β ^ 2) ^ 2 * avg (fun p => f p ^ 2) =
      ((α + 2 * β + β ^ 2) * nf) ^ 2 := by
    rw [mul_pow, hnf_def, Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)]
  rw [hsq_l, hsq_r]
  nlinarith

/-- Transport a `PortGraph n d` along equalities of vertex count and degree. -/
def portGraphCast {n₁ d₁ n₂ d₂ : Nat} (hn : n₁ = n₂) (hd : d₁ = d₂) (G : PortGraph n₁ d₁) :
    PortGraph n₂ d₂ :=
  hn ▸ hd ▸ G

/-- `portGraphCast` preserves `IsSpectral`. -/
theorem portGraphCast_isSpectral {n₁ d₁ n₂ d₂ : Nat} (hn : n₁ = n₂) (hd : d₁ = d₂)
    (G : PortGraph n₁ d₁) {lam : ℝ} (hG : IsSpectral (portGraphToLabelled G) lam) :
    IsSpectral (portGraphToLabelled (portGraphCast hn hd G)) lam := by
  subst hn; subst hd; exact hG

/-- Base explicit expander `H_base := cubeExpanderPortGraph 80 (ℓ := 10)` on `2 ^ 80` vertices
and degree `2 ^ 20`, with `λ(H_base) ≤ 79 / 1024`. -/
noncomputable def rvwBaseExpander : PortGraph (2 ^ 80) (2 ^ 20) :=
  cubeExpanderPortGraph 80 (ℓ := 10) (by decide : 10 ≠ 0)

/-- Spectral expansion of `rvwBaseExpander`: `λ ≤ 79 / 1024`. -/
theorem rvwBaseExpander_isSpectral :
    IsSpectral (portGraphToLabelled rvwBaseExpander) ((79 : ℝ) / 1024) := by
  have h := cubeExpanderPortGraph_isSpectral 80 (ℓ := 10) (by decide : 10 ≠ 0)
  have hval : (((80 - 1 : Nat) : ℝ) / (2 : ℝ) ^ 10) = (79 : ℝ) / 1024 := by norm_num
  rwa [hval] at h

private theorem pow2_80_eq_mul_one : 2 ^ 80 = 2 ^ (80 * (0 + 1)) := by simp
private theorem pow2_20_sq : (2 ^ 20) ^ 2 = 2 ^ 40 := by rw [← Nat.pow_mul]
private theorem pow2_40_sq : (2 ^ 40) ^ 2 = 2 ^ 80 := by rw [← Nat.pow_mul]
private theorem pow2_40_cube : (2 ^ 40) ^ 3 = 2 ^ 120 := by rw [← Nat.pow_mul]
private theorem pow2_20_mul_20 : 2 ^ 20 * 2 ^ 20 = 2 ^ 40 := by rw [← Nat.pow_add]
private theorem pow2_120_mul_80 : 2 ^ 120 * 2 ^ 80 = 2 ^ 200 := by rw [← Nat.pow_add]
private theorem two_mul_pow2_200 : 2 * 2 ^ 200 = 2 ^ 201 := by rw [← Nat.pow_succ']
private theorem pow2_tower_step (k : Nat) :
    2 ^ (80 * (k + 1)) * 2 ^ 80 = 2 ^ (80 * (k + 1 + 1)) := by
  rw [← Nat.pow_add]
  congr 1

/-- Linear RVW zig-zag expander family `rvwTower k : PortGraph (2 ^ (80 * (k + 1))) (2 ^ 40)`
with `G₁ = H²` and `G_{k+1} = G_k² Ⓩ H`. -/
noncomputable def rvwTower : (k : Nat) → PortGraph (2 ^ (80 * (k + 1))) (2 ^ 40)
  | 0 =>
      portGraphCast pow2_80_eq_mul_one pow2_20_sq (portGraphPow rvwBaseExpander 2)
  | k + 1 =>
      let prevSq : PortGraph (2 ^ (80 * (k + 1))) (2 ^ 80) :=
        portGraphCast rfl pow2_40_sq (portGraphPow (rvwTower k) 2)
      portGraphCast (pow2_tower_step k) pow2_20_mul_20 (zigZagPortGraph prevSq rvwBaseExpander)

/-- Every graph in `rvwTower k` is a `(1 / 2)`-spectral expander (inductive step
`430177 / 1048576 < 1 / 2`). -/
theorem rvwTower_isSpectral :
    ∀ k : Nat, IsSpectral (portGraphToLabelled (rvwTower k)) ((1 : ℝ) / 2)
  | 0 => by
      have h2 := portGraphPow_isSpectral (Nat.pow_pos (by decide : 0 < 2)) rvwBaseExpander
        rvwBaseExpander_isSpectral 2
      have hcast := portGraphCast_isSpectral pow2_80_eq_mul_one pow2_20_sq
        (portGraphPow rvwBaseExpander 2) h2
      exact isSpectral_mono hcast (by norm_num)
  | k + 1 => by
      have ih := rvwTower_isSpectral k
      have hsq := portGraphPow_isSpectral (Nat.pow_pos (by decide : 0 < 2)) (rvwTower k) ih 2
      have hsq_cast := portGraphCast_isSpectral rfl pow2_40_sq (portGraphPow (rvwTower k) 2) hsq
      have hzz := zigZagPortGraph_isSpectral
        (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 2))
        (Nat.pow_pos (by decide : 0 < 2))
        (portGraphCast rfl pow2_40_sq (portGraphPow (rvwTower k) 2))
        rvwBaseExpander hsq_cast rvwBaseExpander_isSpectral
      have hcast := portGraphCast_isSpectral (pow2_tower_step k) pow2_20_mul_20 _ hzz
      exact isSpectral_mono hcast (by norm_num)

/-- The `m`-fold complete multigraph with self-loops `m · K_b^+ : PortGraph b (b * m)` where every
pair `(u, v)` has exact edge multiplicity `m`. -/
def completeMultPortGraph (b m : Nat) : PortGraph b (b * m) where
  rot := fun ⟨u, p⟩ =>
    let vc := (pairFinEquiv b m).symm p
    (vc.1, pairFinEquiv b m (u, vc.2))
  rot_invol := by
    rintro ⟨u, p⟩
    dsimp only
    simp only [Equiv.symm_apply_apply]
    ext <;> simp

/-- `completeMultPortGraph b m` (`b, m > 0`) is a `0`-spectral expander (exact complete walk). -/
theorem completeMultPortGraph_isSpectral {b m : Nat} (hb : 0 < b) (hm : 0 < m) :
    IsSpectral (portGraphToLabelled (completeMultPortGraph b m)) 0 := by
  refine ⟨le_refl 0, portGraph_inRegular (Nat.mul_pos hb hm) _, fun g hg => ?_⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hwalk0 : ∀ u : Fin b, walk (portGraphToLabelled (completeMultPortGraph b m)) g u = 0 := by
    intro u
    unfold walk portGraphToLabelled PortGraph.stepPort completeMultPortGraph
    dsimp only
    rw [← avg_equiv (pairFinEquiv b m) (fun p : Fin (b * m) => g ((pairFinEquiv b m).symm p).1)]
    simp only [Equiv.symm_apply_apply]
    rw [avg_prod]
    have hconst : (fun v : Fin b => avg (fun _ : Fin m => g v)) = g := by
      funext v; exact avg_const (g v)
    rw [hconst, hg]
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  simp [hwalk0, avg_const]

/-- Tensor product of two `PortGraph`s: `A ⊗ B : PortGraph (N₁ * N₂) (D₁ * D₂)`. -/
def tensorPortGraph {N₁ D₁ N₂ D₂ : Nat} (A : PortGraph N₁ D₁) (B : PortGraph N₂ D₂) :
    PortGraph (N₁ * N₂) (D₁ * D₂) where
  rot := fun ⟨uIdx, pIdx⟩ =>
    let u := (pairFinEquiv N₁ N₂).symm uIdx
    let p := (pairFinEquiv D₁ D₂).symm pIdx
    let r₁ := A.rot (u.1, p.1)
    let r₂ := B.rot (u.2, p.2)
    (pairFinEquiv N₁ N₂ (r₁.1, r₂.1), pairFinEquiv D₁ D₂ (r₁.2, r₂.2))
  rot_invol := by
    rintro ⟨uIdx, pIdx⟩
    dsimp only
    simp only [Equiv.symm_apply_apply]
    set u := (pairFinEquiv N₁ N₂).symm uIdx
    set p := (pairFinEquiv D₁ D₂).symm pIdx
    have h1 := A.rot_invol (u.1, p.1)
    have h2 := B.rot_invol (u.2, p.2)
    ext
    · dsimp only
      have hpair : ((A.rot (A.rot (u.1, p.1))).1, (B.rot (B.rot (u.2, p.2))).1) = u := by
        rw [h1, h2]
      rw [hpair, Equiv.apply_symm_apply]
    · dsimp only
      have hpair : ((A.rot (A.rot (u.1, p.1))).2, (B.rot (B.rot (u.2, p.2))).2) = p := by
        rw [h1, h2]
      rw [hpair, Equiv.apply_symm_apply]

/-- Tensoring a `λ`-expander `A` with `completeMultPortGraph b m` preserves spectral expansion `≤ λ`
(5-line Cauchy–Schwarz over fibers). -/
theorem tensorCompleteMult_isSpectral {N D b m : Nat} (hD : 0 < D) (hb : 0 < b) (hm : 0 < m)
    (A : PortGraph N D) {lam : ℝ} (hA : IsSpectral (portGraphToLabelled A) lam) :
    IsSpectral (portGraphToLabelled (tensorPortGraph A (completeMultPortGraph b m))) lam := by
  obtain ⟨hlam, _, hAspec⟩ := hA
  refine ⟨hlam, portGraph_inRegular (Nat.mul_pos hD (Nat.mul_pos hb hm)) _, fun g hg => ?_⟩
  let f : Fin N × Fin b → ℝ := fun p => g (pairFinEquiv N b p)
  let fbar : Fin N → ℝ := fun u => avg (fun y : Fin b => f (u, y))
  have hfbar0 : avg fbar = 0 := by
    rw [← avg_prod f]
    rw [← avg_equiv (pairFinEquiv N b) g] at hg
    exact hg
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hwalk_eq : ∀ u : Fin N, ∀ y : Fin b,
      walk (portGraphToLabelled (tensorPortGraph A (completeMultPortGraph b m))) g
        (pairFinEquiv N b (u, y)) = walk (portGraphToLabelled A) fbar u := by
    intro u y
    unfold walk portGraphToLabelled PortGraph.stepPort tensorPortGraph completeMultPortGraph
    dsimp only
    rw [← avg_equiv (pairFinEquiv D (b * m))]
    simp only [Equiv.symm_apply_apply]
    rw [avg_prod]
    congr 1; funext p₁
    rw [← avg_equiv (pairFinEquiv b m)]
    simp only [Equiv.symm_apply_apply]
    rw [avg_prod]
    congr 1; funext v
    dsimp only
    exact avg_const (α := Fin m) _
  have hLHS : avg (fun idx : Fin (N * b) =>
        walk (portGraphToLabelled (tensorPortGraph A (completeMultPortGraph b m))) g idx ^ 2) =
      avg (fun u : Fin N => walk (portGraphToLabelled A) fbar u ^ 2) := by
    rw [← avg_equiv (pairFinEquiv N b), avg_prod]
    congr 1; funext u
    have hc : (fun y : Fin b =>
        walk (portGraphToLabelled (tensorPortGraph A (completeMultPortGraph b m))) g
          (pairFinEquiv N b (u, y)) ^ 2) =
        fun _ => walk (portGraphToLabelled A) fbar u ^ 2 := by
      funext y; rw [hwalk_eq u y]
    rw [hc, avg_const]
  have hRHS : avg (fun idx : Fin (N * b) => g idx ^ 2) = avg (fun p : Fin N × Fin b => f p ^ 2) :=
    (avg_equiv (pairFinEquiv N b) (fun idx => g idx ^ 2)).symm
  rw [hLHS, hRHS]
  have hfbar_le : avg (fun u : Fin N => fbar u ^ 2) ≤ avg (fun p : Fin N × Fin b => f p ^ 2) := by
    rw [avg_prod]
    refine avg_mono fun u => ?_
    have hcs := avg_mul_sq_le (fun _ : Fin b => (1 : ℝ)) (fun y : Fin b => f (u, y))
    simpa [fbar, one_mul, one_pow, avg_const] using hcs
  calc avg (fun u : Fin N => walk (portGraphToLabelled A) fbar u ^ 2)
      ≤ lam ^ 2 * avg (fun u : Fin N => fbar u ^ 2) := hAspec fbar hfbar0
    _ ≤ lam ^ 2 * avg (fun p : Fin N × Fin b => f p ^ 2) :=
        mul_le_mul_of_nonneg_left hfbar_le (sq_nonneg lam)

private theorem pow2_add_200 {s : Nat} (hs : s < 80) : 2 ^ s * 2 ^ (200 - s) = 2 ^ 200 := by
  rw [← Nat.pow_add]; congr 1; omega

private theorem pow2_add_80 {r : Nat} (hr : r < 80) : 2 ^ r * 2 ^ (80 - r) = 2 ^ 80 := by
  rw [← Nat.pow_add]; congr 1; omega

private theorem pow2_split_s {s : Nat} (hs : ¬ s < 80) :
    2 ^ (80 * ((s / 80 - 1) + 1)) * 2 ^ (s % 80) = 2 ^ s := by
  rw [← Nat.pow_add]; congr 1; omega

/-- **Uniform `2 ^ 200`-Degree Power-of-2 Expander (`[MRSV19-P2-1]` Repair):**
For EVERY `s : Nat`, constructs `pow2UniformExpander s : PortGraph (2 ^ s) (2 ^ 200)` with
exact constant degree `2 ^ 200` (independent of `s`) and `λ ≤ 1 / 8 < 1 / 4`:
- for `s < 80`: `2^{200 - s} · K_{2^s}^+` (`λ = 0 ≤ 1 / 8`);
- for `s ≥ 80` (`s = 80 k + r`, `k ≥ 1`, `r < 80`): `G_k^3 ⊗ (2^{80 - r} · K_{2^r}^+)` (`λ ≤ 1 / 8`). -/
noncomputable def pow2UniformExpander (s : Nat) : PortGraph (2 ^ s) (2 ^ 200) :=
  if hs : s < 80 then
    portGraphCast rfl (pow2_add_200 hs) (completeMultPortGraph (2 ^ s) (2 ^ (200 - s)))
  else
    let k := s / 80
    let r := s % 80
    have hr : r < 80 := Nat.mod_lt s (by decide : 0 < 80)
    let gk3 : PortGraph (2 ^ (80 * ((k - 1) + 1))) (2 ^ 120) :=
      portGraphCast rfl pow2_40_cube (portGraphPow (rvwTower (k - 1)) 3)
    let kb : PortGraph (2 ^ r) (2 ^ 80) :=
      portGraphCast rfl (pow2_add_80 hr) (completeMultPortGraph (2 ^ r) (2 ^ (80 - r)))
    portGraphCast (pow2_split_s hs) pow2_120_mul_80 (tensorPortGraph gk3 kb)

private theorem tensorPortGraph_cast_right {N₁ D₁ N₂ D₂ D₂' : Nat} (hd : D₂ = D₂')
    (A : PortGraph N₁ D₁) (B : PortGraph N₂ D₂) :
    tensorPortGraph A (portGraphCast rfl hd B) =
      portGraphCast rfl (congrArg (D₁ * ·) hd) (tensorPortGraph A B) := by
  subst hd
  rfl

/-- Every `pow2UniformExpander s` satisfies `λ ≤ 1 / 8` at uniform degree `2 ^ 200`. -/
theorem pow2UniformExpander_isSpectral (s : Nat) :
    IsSpectral (portGraphToLabelled (pow2UniformExpander s)) ((1 : ℝ) / 8) := by
  unfold pow2UniformExpander
  split_ifs with hs
  · have hc := completeMultPortGraph_isSpectral (b := 2 ^ s) (m := 2 ^ (200 - s))
      (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 2))
    have hcast := portGraphCast_isSpectral rfl (pow2_add_200 hs) _ hc
    exact isSpectral_mono hcast (by norm_num)
  · let k := s / 80
    let r := s % 80
    have hr : r < 80 := Nat.mod_lt s (by decide : 0 < 80)
    have hgk := rvwTower_isSpectral (k - 1)
    have hgk3 := portGraphPow_isSpectral (Nat.pow_pos (by decide : 0 < 2)) (rvwTower (k - 1)) hgk 3
    have hgk3_cast := portGraphCast_isSpectral rfl pow2_40_cube _ hgk3
    have h18 : ((1 : ℝ) / 2) ^ 3 = (1 : ℝ) / 8 := by norm_num
    rw [h18] at hgk3_cast
    have hten := tensorCompleteMult_isSpectral (b := 2 ^ r) (m := 2 ^ (80 - r))
      (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 2))
      (Nat.pow_pos (by decide : 0 < 2))
      (portGraphCast rfl pow2_40_cube (portGraphPow (rvwTower (k - 1)) 3))
      hgk3_cast
    have hdeg_r : 2 ^ r * 2 ^ (80 - r) = 2 ^ 80 := pow2_add_80 hr
    have hcast_eq := tensorPortGraph_cast_right hdeg_r
      (portGraphCast rfl pow2_40_cube (portGraphPow (rvwTower (k - 1)) 3))
      (completeMultPortGraph (2 ^ r) (2 ^ (80 - r)))
    have hinner : IsSpectral (portGraphToLabelled (tensorPortGraph
        (portGraphCast rfl pow2_40_cube (portGraphPow (rvwTower (k - 1)) 3))
        (portGraphCast rfl hdeg_r (completeMultPortGraph (2 ^ r) (2 ^ (80 - r))))))
        ((1 : ℝ) / 8) := by
      rw [hcast_eq]
      exact portGraphCast_isSpectral rfl (congrArg ((2 ^ 120) * ·) hdeg_r) _ hten
    exact portGraphCast_isSpectral (pow2_split_s hs) pow2_120_mul_80 _ hinner

/-- The exact power-of-2 ceiling `pow2Ceil n = 2 ^ (Nat.clog 2 n)` satisfying `n ≤ m < 2 * n`. -/
def pow2Ceil (n : Nat) : Nat := 2 ^ Nat.clog 2 n

/-- For every `n ≥ 1`, `n ≤ pow2Ceil n` and `pow2Ceil n < 2 * n`. -/
theorem pow2Ceil_bounds {n : Nat} (hn : 1 ≤ n) :
    n ≤ pow2Ceil n ∧ pow2Ceil n < 2 * n := by
  unfold pow2Ceil
  constructor
  · exact Nat.le_pow_clog (by decide : 1 < 2) n
  · by_cases hn1 : n = 1
    · subst hn1; decide
    · have hn2 : 1 < n := by omega
      have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) hn2
      have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
        Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn2
      have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos]
        rw [pow_succ']
      omega

private def mergeEncode {n m c' : Nat} (hm2n : m < 2 * n)
    (xj : Fin m × Fin c') : Fin n × Fin (2 * c') :=
  if hx : xj.1.1 < n then
    (⟨xj.1.1, hx⟩, ⟨xj.2.1, by omega⟩)
  else
    (⟨xj.1.1 - n, by omega⟩, ⟨xj.2.1 + c', by omega⟩)

private def mergeDecode? {n m c' : Nat} (hnm : n ≤ m)
    (up : Fin n × Fin (2 * c')) : Option (Fin m × Fin c') :=
  if hi : up.2.1 < c' then
    some (⟨up.1.1, by omega⟩, ⟨up.2.1, hi⟩)
  else if hu : up.1.1 < m - n then
    some (⟨n + up.1.1, by omega⟩, ⟨up.2.1 - c', by omega⟩)
  else
    none

private theorem mergeDecode_mergeEncode {n m c' : Nat} (hnm : n ≤ m) (hm2n : m < 2 * n)
    (xj : Fin m × Fin c') :
    mergeDecode? hnm (mergeEncode hm2n xj) = some xj := by
  unfold mergeEncode mergeDecode?
  by_cases hx : xj.1.1 < n
  · simp only [hx, ↓reduceDIte, xj.2.isLt]
  · simp only [hx, ↓reduceDIte]
    have h1 : ¬ (xj.2.1 + c' < c') := by omega
    have h2 : xj.1.1 - n < m - n := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    ext <;> dsimp only <;> omega

private theorem mergeEncode_mergeDecode {n m c' : Nat} (hnm : n ≤ m) (hm2n : m < 2 * n)
    (up : Fin n × Fin (2 * c')) (xj : Fin m × Fin c')
    (h : mergeDecode? hnm up = some xj) :
    mergeEncode hm2n xj = up := by
  unfold mergeDecode? at h
  by_cases hi : up.2.1 < c'
  · simp only [hi, ↓reduceDIte, Option.some.injEq] at h
    subst h
    unfold mergeEncode
    simp only [up.1.isLt, ↓reduceDIte]
  · by_cases hu : up.1.1 < m - n
    · simp only [hi, hu, ↓reduceDIte, Option.some.injEq] at h
      subst h
      unfold mergeEncode
      have hnot : ¬ (n + up.1.1 < n) := by omega
      simp only [hnot, ↓reduceDIte]
      ext <;> dsimp only <;> omega
    · simp only [hi, hu, ↓reduceDIte, reduceCtorEq] at h

/-- **0-Indexed Vertex-Merging Construction (`[MRSV19-E1]` Repair for Theorem 3.3):**
Given `n ≤ m < 2 * n` and `H' : PortGraph m c'`, pairs `u' < m - n` with `n + u'` (`0`-indexed,
fixing the published 1-indexed bug that dropped vertex `m` at `m = 2n`) and adds `c'` self-loops
to every unpaired vertex `m - n ≤ u' < n`, producing `mergeExpander : PortGraph n (2 * c')`. -/
def mergeExpander {n m c' : Nat} (hnm : n ≤ m) (hm2n : m < 2 * n)
    (H' : PortGraph m c') : PortGraph n (2 * c') where
  rot := fun up =>
    match mergeDecode? hnm up with
    | some xj => mergeEncode hm2n (H'.rot xj)
    | none => up
  rot_invol := by
    intro up
    cases h : mergeDecode? hnm up with
    | none =>
        simp only [h]
    | some xj =>
        rw [mergeDecode_mergeEncode hnm hm2n (H'.rot xj)]
        dsimp only
        rw [H'.rot_invol xj]
        exact mergeEncode_mergeDecode hnm hm2n up xj h

/-- Merge map `mergeIdx n m : Fin m → Fin n` sending `x < n` to `x` and `n ≤ x < m` to `x - n`. -/
def mergeIdx {n m : Nat} (hm2n : m < 2 * n) (x : Fin m) : Fin n :=
  if hx : x.1 < n then ⟨x.1, hx⟩ else ⟨x.1 - n, by omega⟩

/-- The `m × n` indicator merge matrix `B` with `B x w = 1` iff `mergeIdx hm2n x = w`. -/
def mergeMat {n m : Nat} (hm2n : m < 2 * n) : Matrix (Fin m) (Fin n) ℝ :=
  fun x w => if mergeIdx hm2n x = w then 1 else 0

/-- `(mergeMat hm2n).mulVec v x = v (mergeIdx hm2n x)`. -/
theorem mergeMat_mulVec {n m : Nat} (hm2n : m < 2 * n) (v : Fin n → ℝ) (x : Fin m) :
    (mergeMat hm2n).mulVec v x = v (mergeIdx hm2n x) := by
  simp [Matrix.mulVec, dotProduct, mergeMat]

/-- Exact quadratic-form Dirichlet identity for any `PortGraph n d` (`d > 0`):
`vᵀ (I - T_G) v = (1 / (2 d)) ∑_{(u, p)} (v u - v (G.stepPort u p))²`. -/
theorem portGraph_quadForm_one_sub_walkMat {n d : Nat} (hd : 0 < d) (G : PortGraph n d)
    (v : Fin n → ℝ) :
    quadForm (1 - walkMat (portGraphToLabelled G)) v =
      ((2 * d : ℝ))⁻¹ * ∑ up : Fin n × Fin d, (v up.1 - v (G.stepPort up.1 up.2)) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [quadForm, bilinForm]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hdir := portGraph_dirichlet_identity hd G v
    have hq_eq : quadForm (1 - walkMat (portGraphToLabelled G)) v =
        (n : ℝ) * (avg (fun u => v u ^ 2) -
          avg (fun u => v u * walk (portGraphToLabelled G) v u)) := by
      rw [quadForm_sub, quadForm_one, quadForm, bilinForm_eq_sum_mulVec]
      have hmul_eq : ∀ u : Fin n,
          v u * (walkMat (portGraphToLabelled G)).mulVec v u =
            v u * walk (portGraphToLabelled G) v u := by
        intro u
        rw [walk_eq_mulVec (portGraphToLabelled G) v u]
        rfl
      simp_rw [hmul_eq]
      simp only [avg, Fintype.card_fin]
      field_simp [hnR]
    rw [hq_eq, hdir]
    simp only [avg, Fintype.card_fin, ← Finset.sum_div, Fintype.sum_prod_type]
    field_simp [hnR, hdR]

/-- Exact Laplacian-pullback identity for `mergeExpander`:
`vᵀ (I - T_H) v = (1 / 2) * (B v)ᵀ (I - T_{H'}) (B v)`. -/
theorem mergeExpander_quadForm_eq {n m c' : Nat} (hnm : n ≤ m) (hm2n : m < 2 * n)
    (hc' : 0 < c') (H' : PortGraph m c') (v : Fin n → ℝ) :
    quadForm (1 - walkMat (portGraphToLabelled (mergeExpander hnm hm2n H'))) v =
      (2 : ℝ)⁻¹ * quadForm (1 - walkMat (portGraphToLabelled H')) ((mergeMat hm2n).mulVec v) := by
  rw [portGraph_quadForm_one_sub_walkMat (by omega) (mergeExpander hnm hm2n H') v,
    portGraph_quadForm_one_sub_walkMat hc' H' ((mergeMat hm2n).mulVec v)]
  have hsum :
      ∑ up : Fin n × Fin (2 * c'),
        (v up.1 - v ((mergeExpander hnm hm2n H').stepPort up.1 up.2)) ^ 2 =
      ∑ xj : Fin m × Fin c',
        ((mergeMat hm2n).mulVec v xj.1 - (mergeMat hm2n).mulVec v (H'.stepPort xj.1 xj.2)) ^ 2 := by
    let active : Finset (Fin n × Fin (2 * c')) :=
      Finset.univ.filter fun up => up.2.1 < c' ∨ up.1.1 < m - n
    have hsplit :
        ∑ up : Fin n × Fin (2 * c'),
          (v up.1 - v ((mergeExpander hnm hm2n H').stepPort up.1 up.2)) ^ 2 =
        ∑ up ∈ active,
          (v up.1 - v ((mergeExpander hnm hm2n H').stepPort up.1 up.2)) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun up _ hnot => ?_
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
      have hself : (mergeExpander hnm hm2n H').stepPort up.1 up.2 = up.1 := by
        unfold PortGraph.stepPort mergeExpander
        dsimp only
        have hnone : mergeDecode? hnm up = none := by
          unfold mergeDecode?; simp [hnot.1, hnot.2]
        rw [hnone]
      rw [hself, sub_self, zero_pow (by decide : 2 ≠ 0)]
    rw [hsplit]
    refine Finset.sum_bij
      (fun (up : Fin n × Fin (2 * c')) (hup : up ∈ active) =>
        if hi : up.2.1 < c' then
          (⟨up.1.1, by omega⟩, ⟨up.2.1, hi⟩)
        else
          (⟨n + up.1.1, by
            simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hup
            have hu : up.1.1 < m - n := hup.resolve_left hi
            omega⟩, ⟨up.2.1 - c', by omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro up₁ hup₁ up₂ hup₂ heq
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hup₁ hup₂
      by_cases h1 : up₁.2.1 < c' <;> by_cases h2 : up₂.2.1 < c'
      · simp only [h1, h2, ↓reduceDIte] at heq
        ext
        · exact congrArg (fun p : Fin m × Fin c' => p.1.1) heq
        · exact congrArg (fun p : Fin m × Fin c' => p.2.1) heq
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hf := congrArg (fun p : Fin m × Fin c' => p.1.1) heq
        dsimp only at hf
        omega
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hf := congrArg (fun p : Fin m × Fin c' => p.1.1) heq
        dsimp only at hf
        omega
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hf := congrArg (fun p : Fin m × Fin c' => p.1.1) heq
        have hs := congrArg (fun p : Fin m × Fin c' => p.2.1) heq
        dsimp only at hf hs
        ext <;> omega
    · intro xj _
      by_cases hx : xj.1.1 < n
      · refine ⟨(⟨xj.1.1, hx⟩, ⟨xj.2.1, by omega⟩), ?_, ?_⟩
        · simp [active, xj.2.isLt]
        · simp [xj.2.isLt]
      · refine ⟨(⟨xj.1.1 - n, by omega⟩, ⟨xj.2.1 + c', by omega⟩), ?_, ?_⟩
        · simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
          right; omega
        · have hnot : ¬ (xj.2.1 + c' < c') := by omega
          simp only [hnot, ↓reduceDIte]
          ext <;> dsimp only <;> omega
    · intro up hup
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hup
      simp only [mergeMat_mulVec]
      by_cases hi : up.2.1 < c'
      · simp only [hi, ↓reduceDIte]
        have hm1 : mergeIdx hm2n ⟨up.1.1, by omega⟩ = up.1 := by
          simp [mergeIdx, up.1.isLt]
        have hm2 : (mergeExpander hnm hm2n H').stepPort up.1 up.2 =
            mergeIdx hm2n (H'.stepPort ⟨up.1.1, by omega⟩ ⟨up.2.1, hi⟩) := by
          unfold PortGraph.stepPort mergeExpander
          dsimp only
          have hdec : mergeDecode? hnm up = some (⟨up.1.1, by omega⟩, ⟨up.2.1, hi⟩) := by
            unfold mergeDecode?; simp [hi]
          rw [hdec]
          dsimp only
          unfold mergeEncode mergeIdx
          split_ifs <;> rfl
        rw [hm1, hm2]
      · have hu : up.1.1 < m - n := hup.resolve_left hi
        simp only [hi, ↓reduceDIte]
        have hm1 : mergeIdx hm2n ⟨n + up.1.1, by omega⟩ = up.1 := by
          unfold mergeIdx
          have hnot : ¬ (n + up.1.1 < n) := by omega
          simp only [hnot, ↓reduceDIte]
          ext; dsimp only; omega
        have hm2 : (mergeExpander hnm hm2n H').stepPort up.1 up.2 =
            mergeIdx hm2n (H'.stepPort ⟨n + up.1.1, by omega⟩ ⟨up.2.1 - c', by omega⟩) := by
          unfold PortGraph.stepPort mergeExpander
          dsimp only
          have hdec : mergeDecode? hnm up = some (⟨n + up.1.1, by omega⟩, ⟨up.2.1 - c', by omega⟩) := by
            unfold mergeDecode?; simp [hi, hu]
          rw [hdec]
          dsimp only
          unfold mergeEncode mergeIdx
          split_ifs <;> rfl
        rw [hm1, hm2]
  rw [hsum]
  have hc'R : (c' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc'.ne'
  push_cast
  field_simp [hc'R]

/-- Vertex multiplicity weight `w_i = 2` for paired vertices `i < m - n` and `w_i = 1` for
unpaired vertices `m - n ≤ i < n` in the repaired Theorem 3.3 graph `U` (`[MRSV19-E1]`). -/
def mergedWeight (n m : Nat) (i : Fin n) : ℝ :=
  if i.1 < m - n then 2 else 1

/-- The merged-complete-graph walk matrix `T_U = (1 / (2 m)) w wᵀ + (1 / 2) P_unp` (`[MRSV19-E1]`),
where `w_i = mergedWeight n m i`. -/
noncomputable def mergedCompleteWalkMat (n m : Nat) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (mergedWeight n m i * mergedWeight n m j) / (2 * (m : ℝ)) +
      (if m - n ≤ i.1 ∧ i = j then (2 : ℝ)⁻¹ else 0)

private theorem sum_mergeIdx_eq {n m : Nat} (hnm : n ≤ m) (hm2n : m < 2 * n) (f : Fin n → ℝ) :
    ∑ x : Fin m, f (mergeIdx hm2n x) = ∑ i : Fin n, mergedWeight n m i * f i := by
  have hsplit : ∑ x : Fin m, f (mergeIdx hm2n x) =
      (∑ i : Fin n, f i) + (∑ i : Fin n, if i.1 < m - n then f i else 0) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin m => x.1 < n) (fun x => f (mergeIdx hm2n x))).symm
    rw [hpart]
    congr 1
    · refine Finset.sum_bij (fun (x : Fin m) hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => Fin.ext (Fin.mk.inj h))
        (fun i _ => ⟨⟨i.1, by omega⟩, by simp [i.isLt], rfl⟩)
        (fun x hx => by simp [mergeIdx, (Finset.mem_filter.mp hx).2])
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun (x : Fin m) hx => (⟨x.1 - n, by have hnot := (Finset.mem_filter.mp hx).2; omega⟩ : Fin n))
        (fun x hx => by
          have hnot := (Finset.mem_filter.mp hx).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
        (fun x₁ hx₁ x₂ hx₂ h => by
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun i hi => by
          have hlt := (Finset.mem_filter.mp hi).2
          refine ⟨⟨n + i.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext; dsimp only; omega)
        (fun x hx => by
          have hnot := (Finset.mem_filter.mp hx).2
          simp [mergeIdx, hnot])
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    unfold mergedWeight; split_ifs <;> ring

private theorem card_lt_sub_eq {n m : Nat} (hm2n : m < 2 * n) :
    (Finset.univ.filter fun i : Fin n => i.1 < m - n).card = m - n := by
  have hbij : (Finset.univ.filter fun i : Fin n => i.1 < m - n).card =
      (Finset.univ : Finset (Fin (m - n))).card := by
    refine Finset.card_bij (fun (i : Fin n) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (m - n)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], rfl⟩)
  simpa using hbij

/-- Exact identity relating `(1/2) Bᵀ (I - J_m) B` and `I - T_U` (`[MRSV19-E1]`). -/
theorem mergedComplete_quadForm_eq {n m : Nat} (hnm : n ≤ m) (hm2n : m < 2 * n)
    (v : Fin n → ℝ) :
    (2 : ℝ)⁻¹ * quadForm (1 - completeWalkMat m) ((mergeMat hm2n).mulVec v) =
      quadForm (1 - mergedCompleteWalkMat n m) v := by
  have hsum_v : ∑ x : Fin m, (mergeMat hm2n).mulVec v x =
      ∑ i : Fin n, mergedWeight n m i * v i := by
    simp_rw [mergeMat_mulVec]
    exact sum_mergeIdx_eq hnm hm2n v
  have hsum_v2 : ∑ x : Fin m, ((mergeMat hm2n).mulVec v x) ^ 2 =
      ∑ i : Fin n, mergedWeight n m i * v i ^ 2 := by
    simp_rw [mergeMat_mulVec]
    exact sum_mergeIdx_eq hnm hm2n (fun i => v i ^ 2)
  have hTU : quadForm (mergedCompleteWalkMat n m) v =
      (∑ i : Fin n, mergedWeight n m i * v i) ^ 2 / (2 * (m : ℝ)) +
        (2 : ℝ)⁻¹ * ∑ i : Fin n, if m - n ≤ i.1 then v i ^ 2 else 0 := by
    unfold quadForm bilinForm mergedCompleteWalkMat
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ i : Fin n,
          ∑ j : Fin n, v i * (mergedWeight n m i * mergedWeight n m j / (2 * (m : ℝ))) * v j =
            (mergedWeight n m i * v i * (∑ j : Fin n, mergedWeight n m j * v j)) /
              (2 * (m : ℝ)) := by
        intro i
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, ← Finset.sum_div, ← Finset.sum_mul, sq]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : m - n ≤ i.1
      · simp only [hi, true_and, ↓reduceIte]
        have hdiag : ∑ j : Fin n, v i * (if i = j then (2 : ℝ)⁻¹ else 0) * v j =
            (2 : ℝ)⁻¹ * v i ^ 2 := by
          simp [sq]; ring
        exact hdiag
      · simp only [hi, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [quadForm_sub, quadForm_one, quadForm_completeWalkMat, hsum_v, hsum_v2,
    quadForm_sub, quadForm_one, hTU]
  have hdiag_diff : (∑ i : Fin n, v i ^ 2) -
      (2 : ℝ)⁻¹ * (∑ i : Fin n, if m - n ≤ i.1 then v i ^ 2 else 0) =
      (2 : ℝ)⁻¹ * ∑ i : Fin n, mergedWeight n m i * v i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold mergedWeight
    by_cases hi : i.1 < m - n
    · have hnot : ¬ (m - n ≤ i.1) := by omega
      simp only [hi, hnot, ↓reduceIte]; ring
    · have hge : m - n ≤ i.1 := by omega
      simp only [hi, hge, ↓reduceIte]; ring
  have hdiv : (2 : ℝ)⁻¹ * ((∑ i : Fin n, mergedWeight n m i * v i) ^ 2 / (m : ℝ)) =
      (∑ i : Fin n, mergedWeight n m i * v i) ^ 2 / (2 * (m : ℝ)) := by ring
  linarith

/-- **Repaired `[MRSV19-E1]` Spectral Bound `λ(U) ≤ 1 / 2`:**
For all `n ≥ 1` and `n ≤ m < 2 * n`, `I - T_U ≈_{1/2} I - J_n`, proved via the exact 4-line
Cauchy–Schwarz PSD bound `0 ≤ vᵀ T_U v = S² / (2 m) + (1 / 2) ‖v_unp‖² ≤ (1 / 2) ‖v‖²` on `1^⊥`. -/
theorem mergedComplete_spectralApprox_half {n m : Nat} (hn : 0 < n) (hnm : n ≤ m)
    (hm2n : m < 2 * n) :
    SpectralApprox ((1 : ℝ) / 2) (1 - mergedCompleteWalkMat n m) (1 - completeWalkMat n) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_w : ∑ i : Fin n, mergedWeight n m i = (m : ℝ) := by
    have hsplit : ∑ i : Fin n, mergedWeight n m i =
        (∑ _i : Fin n, (1 : ℝ)) + ∑ i : Fin n, if i.1 < m - n then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by unfold mergedWeight; split_ifs <;> norm_num
    rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Finset.sum_boole,
      card_lt_sub_eq hm2n]
    have hnp : n + (m - n) = m := by omega
    exact_mod_cast hnp
  have hTU_symm : (mergedCompleteWalkMat n m).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, mergedCompleteWalkMat]
    by_cases hij : j = i
    · subst hij; ring
    · have hji : i ≠ j := Ne.symm hij
      simp only [hij, hji, and_false, ↓reduceIte, add_zero]
      ring
  have hTU_const : ∀ a : ℝ, (mergedCompleteWalkMat n m).mulVec (fun _ => a) = fun _ => a := by
    intro a
    funext i
    simp only [Matrix.mulVec, dotProduct, mergedCompleteWalkMat, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n,
        (mergedWeight n m i * mergedWeight n m j / (2 * (m : ℝ))) * a =
        (mergedWeight n m i * a) / 2 := by
      have hrw : ∀ j : Fin n,
          (mergedWeight n m i * mergedWeight n m j / (2 * (m : ℝ))) * a =
          (mergedWeight n m i * a / (2 * (m : ℝ))) * mergedWeight n m j := fun j => by ring
      simp_rw [hrw, ← Finset.mul_sum, hsum_w]
      field_simp [hm_pos.ne']
    have h2 : ∑ j : Fin n, (if m - n ≤ i.1 ∧ i = j then (2 : ℝ)⁻¹ else 0) * a =
        if m - n ≤ i.1 then a / 2 else 0 := by
      by_cases hi : m - n ≤ i.1
      · simp only [hi, true_and, ↓reduceIte]
        simp [div_eq_mul_inv, mul_comm]
      · simp [hi]
    rw [h1, h2]
    unfold mergedWeight
    by_cases hi : i.1 < m - n
    · have hnot : ¬ (m - n ≤ i.1) := by omega
      simp only [hi, hnot, ↓reduceIte]; ring
    · have hge : m - n ≤ i.1 := by omega
      simp only [hi, hge, ↓reduceIte]; ring
  intro v
  set z : Fin n → ℝ := fun i => v i - avg v
  have hz_sum : ∑ i : Fin n, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      avg, Fintype.card_fin]
    field_simp [hn_pos.ne']
    ring
  have hq_shift : quadForm (1 - mergedCompleteWalkMat n m) v =
      (∑ i : Fin n, z i ^ 2) - quadForm (mergedCompleteWalkMat n m) z := by
    have hv : v = z + fun _ => avg v := by funext i; simp [z]
    have h1TU_symm : (1 - mergedCompleteWalkMat n m).IsSymm :=
      isSymm_sub_mat isSymm_one_mat hTU_symm
    have hmul0 : (1 - mergedCompleteWalkMat n m).mulVec (fun _ => avg v) = 0 := by
      funext i
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, hTU_const]
      ring
    have hb0 : ∀ u : Fin n → ℝ, bilinForm (1 - mergedCompleteWalkMat n m) u (fun _ => avg v) = 0 := by
      intro u; rw [bilinForm_eq_sum_mulVec, hmul0]; simp
    have h1 : quadForm (1 - mergedCompleteWalkMat n m) v =
        quadForm (1 - mergedCompleteWalkMat n m) z := by
      rw [hv]
      unfold quadForm
      rw [bilinForm_add_left, bilinForm_add_right, bilinForm_add_right,
        bilinForm_symm h1TU_symm (fun _ => avg v) z, hb0 z, hb0 (fun _ => avg v)]
      ring
    rw [h1, quadForm_sub, quadForm_one]
  set S : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m - n), z i
  have hwz : ∑ i : Fin n, mergedWeight n m i * z i = S := by
    have hsplit : ∑ i : Fin n, mergedWeight n m i * z i =
        (∑ i : Fin n, z i) + ∑ i : Fin n, if i.1 < m - n then z i else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by unfold mergedWeight; split_ifs <;> ring
    rw [hsplit, hz_sum, zero_add, ← Finset.sum_filter]
  have hTUz : quadForm (mergedCompleteWalkMat n m) z =
      S ^ 2 / (2 * (m : ℝ)) +
        (2 : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < m - n), z i ^ 2 := by
    unfold quadForm bilinForm mergedCompleteWalkMat
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ i : Fin n,
          ∑ j : Fin n, z i * (mergedWeight n m i * mergedWeight n m j / (2 * (m : ℝ))) * z j =
            (mergedWeight n m i * z i * (∑ j : Fin n, mergedWeight n m j * z j)) /
              (2 * (m : ℝ)) := by
        intro i
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, ← Finset.sum_div, ← Finset.sum_mul, hwz, sq]
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < m - n
      · have hnot : ¬ (m - n ≤ i.1) := by omega
        simp [hi, hnot]
      · have hge : m - n ≤ i.1 := by omega
        simp only [hi, hge, true_and, ↓reduceIte, not_false_eq_true]
        simp [sq]; ring
  have hTUz_nonneg : 0 ≤ quadForm (mergedCompleteWalkMat n m) z := by
    rw [hTUz]
    have h1 : 0 ≤ S ^ 2 / (2 * (m : ℝ)) := by positivity
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < m - n), z i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hTUz_le : quadForm (mergedCompleteWalkMat n m) z ≤ (2 : ℝ)⁻¹ * ∑ i : Fin n, z i ^ 2 := by
    rw [hTUz]
    have hpart : ∑ i : Fin n, z i ^ 2 =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m - n), z i ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < m - n), z i ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hcs : S ^ 2 ≤ ((m - n : Nat) : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m - n), z i ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ.filter fun i : Fin n => i.1 < m - n) (fun _ => (1 : ℝ)) z
      simpa [S, one_mul, one_pow, Finset.sum_const, card_lt_sub_eq hm2n, nsmul_eq_mul] using h
    have hpm : ((m - n : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show m - n ≤ m by omega)
    have hS_bound : S ^ 2 / (2 * (m : ℝ)) ≤
        (2 : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m - n), z i ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m - n), z i ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    rw [hpart]
    linarith
  rw [hq_shift, quadForm_one_sub_completeWalkMat hn v]
  constructor <;> linarith

/-- **Concrete `[MRSV19-E1]` Counterexample Witness (`n = 4, m = 5`):**
At `n = 4, m = 5`, two distinct unpaired vertices `(2, 3)` satisfy
`(T_U)_{2, 3} - (1 / 2) * (J_4)_{2, 3} = 1 / 10 - 1 / 8 = -1 / 40 < 0`, refuting the published
decomposition `T_U = (1 / 2) J_m + (1 / 2) E` with nonnegative `E`. -/
theorem mrsv19_e1_negative_entry_counterexample :
    mergedCompleteWalkMat 4 5 ⟨2, by decide⟩ ⟨3, by decide⟩ -
      ((1 : ℝ) / 2) * completeWalkMat 4 ⟨2, by decide⟩ ⟨3, by decide⟩ =
    -(1 : ℝ) / 40 := by
  unfold mergedCompleteWalkMat mergedWeight completeWalkMat
  norm_num

/-- **Base All-Size Uniform-Degree Expander (`allSizeBaseExpander n : PortGraph n (2 ^ 201)`):**
for every `n ≥ 1`, produces an explicit `2 ^ 201`-regular `PortGraph` on `n` vertices with
`λ ≤ 11 / 16` (`< 3 / 4`). -/
noncomputable def allSizeBaseExpander (n : Nat) (hn : 1 ≤ n) : PortGraph n (2 ^ 201) :=
  portGraphCast rfl two_mul_pow2_200
    (mergeExpander (pow2Ceil_bounds hn).1 (pow2Ceil_bounds hn).2
      (pow2UniformExpander (Nat.clog 2 n)))

/-- Every `allSizeBaseExpander n hn` satisfies `λ ≤ 11 / 16`. -/
theorem allSizeBaseExpander_isSpectral (n : Nat) (hn : 1 ≤ n) :
    IsSpectral (portGraphToLabelled (allSizeBaseExpander n hn)) ((11 : ℝ) / 16) := by
  have hn_pos : 0 < n := hn
  have hnm : n ≤ pow2Ceil n := (pow2Ceil_bounds hn).1
  have hm2n : pow2Ceil n < 2 * n := (pow2Ceil_bounds hn).2
  have hm_pos : 0 < pow2Ceil n := by omega
  have hc200 : 0 < 2 ^ 200 := Nat.pow_pos (by decide : 0 < 2)
  have hc201 : 0 < 2 * 2 ^ 200 := Nat.mul_pos (by decide : 0 < 2) hc200
  set H' := pow2UniformExpander (Nat.clog 2 n)
  have hH' : IsSpectral (portGraphToLabelled H') ((1 : ℝ) / 8) :=
    pow2UniformExpander_isSpectral (Nat.clog 2 n)
  have hH'_approx : SpectralApprox ((1 : ℝ) / 8)
      (1 - walkMat (portGraphToLabelled H')) (1 - completeWalkMat (pow2Ceil n)) :=
    (lemma2_4_portGraph_iff hm_pos hc200 H' (by norm_num)).mp hH'
  set H := mergeExpander hnm hm2n H'
  have hH_TU : SpectralApprox ((1 : ℝ) / 8)
      (1 - walkMat (portGraphToLabelled H)) (1 - mergedCompleteWalkMat n (pow2Ceil n)) := by
    intro v
    rw [mergeExpander_quadForm_eq hnm hm2n hc200 H' v,
      ← mergedComplete_quadForm_eq hnm hm2n v]
    have hstep := hH'_approx ((mergeMat hm2n).mulVec v)
    constructor
    · calc (1 - (1 : ℝ) / 8) *
            ((2 : ℝ)⁻¹ * quadForm (1 - completeWalkMat (pow2Ceil n)) ((mergeMat hm2n).mulVec v))
          = (2 : ℝ)⁻¹ * ((1 - (1 : ℝ) / 8) *
              quadForm (1 - completeWalkMat (pow2Ceil n)) ((mergeMat hm2n).mulVec v)) := by ring
        _ ≤ (2 : ℝ)⁻¹ *
              quadForm (1 - walkMat (portGraphToLabelled H')) ((mergeMat hm2n).mulVec v) :=
            mul_le_mul_of_nonneg_left hstep.1 (by norm_num)
    · calc (2 : ℝ)⁻¹ *
            quadForm (1 - walkMat (portGraphToLabelled H')) ((mergeMat hm2n).mulVec v)
          ≤ (2 : ℝ)⁻¹ * ((1 + (1 : ℝ) / 8) *
              quadForm (1 - completeWalkMat (pow2Ceil n)) ((mergeMat hm2n).mulVec v)) :=
            mul_le_mul_of_nonneg_left hstep.2 (by norm_num)
        _ = (1 + (1 : ℝ) / 8) * ((2 : ℝ)⁻¹ *
              quadForm (1 - completeWalkMat (pow2Ceil n)) ((mergeMat hm2n).mulVec v)) := by ring
  have hTU_J := mergedComplete_spectralApprox_half hn_pos hnm hm2n
  have hH_psd : ∀ v, 0 ≤ quadForm (1 - walkMat (portGraphToLabelled H)) v :=
    (portGraph_one_sub_walkMat_isSymmPSD hc201 H).2
  have hJ_psd : ∀ v, 0 ≤ quadForm (1 - completeWalkMat n) v :=
    (one_sub_completeWalkMat_isSymmPSD hn_pos).2
  have hcomp := prop2_2_trans (by norm_num) (by norm_num) hH_psd hJ_psd hH_TU hTU_J
  have h11 : (1 : ℝ) / 8 + (1 : ℝ) / 2 + (1 : ℝ) / 8 * ((1 : ℝ) / 2) = (11 : ℝ) / 16 := by
    norm_num
  rw [h11] at hcomp
  have hspecH : IsSpectral (portGraphToLabelled H) ((11 : ℝ) / 16) :=
    (lemma2_4_portGraph_iff hn_pos hc201 H (by norm_num)).mpr hcomp
  exact portGraphCast_isSpectral rfl two_mul_pow2_200 H hspecH

/-- **All-Size Powered Uniform-Degree Expander (`allSizeExpander n hn t`):**
`t`-th walk power of `allSizeBaseExpander n hn`, with exact uniform degree `(2 ^ 201) ^ t`
(independent of `n`) and spectral expansion `λ ≤ (11 / 16) ^ t`. -/
noncomputable def allSizeExpander (n : Nat) (hn : 1 ≤ n) (t : Nat) :
    PortGraph n ((2 ^ 201) ^ t) :=
  portGraphPow (allSizeBaseExpander n hn) t

/-- Spectral bound for `allSizeExpander n hn t`: `λ ≤ (11 / 16) ^ t`. -/
theorem allSizeExpander_isSpectral (n : Nat) (hn : 1 ≤ n) (t : Nat) :
    IsSpectral (portGraphToLabelled (allSizeExpander n hn t)) (((11 : ℝ) / 16) ^ t) :=
  portGraphPow_isSpectral (Nat.pow_pos (by decide : 0 < 2)) (allSizeBaseExpander n hn)
    (allSizeBaseExpander_isSpectral n hn) t

/-- Required powering exponent `expanderPowExp invLam := 3 * Nat.clog 2 invLam` guaranteeing
`(11 / 16) ^ (expanderPowExp invLam) ≤ 1 / invLam`. -/
def expanderPowExp (invLam : Nat) : Nat :=
  3 * Nat.clog 2 invLam

/-- **Repaired Theorem 3.3 (MRSV '19 — Uniform-Degree Explicit Expanders of Every Size):**
For every `invLam ≥ 1`, there is a single constant degree `c = (2 ^ 201) ^ (3 * Nat.clog 2 invLam)`
with polynomial upper bound `c ≤ ((2 * invLam) ^ 201) ^ 3` (`= (2 * invLam) ^ 603`) such that for
EVERY size `n ≥ 1`, `allSizeExpander n hn (expanderPowExp invLam)` is a `c`-regular `PortGraph` on
`n` vertices with `λ ≤ 1 / invLam` (handling both `n = 1` and `n ≥ 2` uniformly). -/
theorem theorem3_3_all_size_expanders (invLam : Nat) (hinv : 1 ≤ invLam) :
    ∃ (c : Nat) (H : (n : Nat) → (1 ≤ n) → PortGraph n c),
      0 < c ∧
      c ≤ ((2 * invLam) ^ 201) ^ 3 ∧
      ∀ (n : Nat) (hn : 1 ≤ n),
        IsSpectral (portGraphToLabelled (H n hn)) ((1 : ℝ) / (invLam : ℝ)) := by
  let t := expanderPowExp invLam
  have hc_pos : 0 < (2 ^ 201) ^ t := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
  refine ⟨(2 ^ 201) ^ t, fun n hn => allSizeExpander n hn t, hc_pos, ?_, fun n hn => ?_⟩
  · have hpow_le : 2 ^ Nat.clog 2 invLam ≤ 2 * invLam := (pow2Ceil_bounds hinv).2.le
    calc (2 ^ 201) ^ (3 * Nat.clog 2 invLam)
        = 2 ^ (201 * (3 * Nat.clog 2 invLam)) := (Nat.pow_mul 2 201 _).symm
      _ = 2 ^ (Nat.clog 2 invLam * 201 * 3) := by congr 1; omega
      _ = (2 ^ (Nat.clog 2 invLam * 201)) ^ 3 := Nat.pow_mul 2 _ 3
      _ = ((2 ^ Nat.clog 2 invLam) ^ 201) ^ 3 := by rw [Nat.pow_mul]
      _ ≤ ((2 * invLam) ^ 201) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow_le 201) 3
  · have hspec := allSizeExpander_isSpectral n hn t
    refine isSpectral_mono hspec ?_
    have hcube : ((11 : ℝ) / 16) ^ 3 ≤ (1 : ℝ) / 2 := by norm_num
    have hpow1 : ((11 : ℝ) / 16) ^ (3 * Nat.clog 2 invLam) ≤
        ((1 : ℝ) / 2) ^ Nat.clog 2 invLam := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hcube _
    have hceil : (invLam : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 invLam := by
      exact_mod_cast (pow2Ceil_bounds hinv).1
    have hinv_pos : (0 : ℝ) < (invLam : ℝ) := Nat.cast_pos.mpr hinv
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 invLam := by positivity
    have hpow2 : ((1 : ℝ) / 2) ^ Nat.clog 2 invLam ≤ (1 : ℝ) / (invLam : ℝ) := by
      rw [one_div, inv_pow, one_div]
      exact (inv_le_inv₀ h2pos hinv_pos).mpr hceil
    exact hpow1.trans hpow2

/-- Real-parameter form of **Repaired Theorem 3.3**: for every `λ > 0`, there exists a single
uniform degree `c` (`0 < c`) with `c ≤ ((2 * (Nat.ceil (1 / λ) + 1)) ^ 201) ^ 3` such that every
`n ≥ 1` has a `c`-regular expander with spectral expansion `≤ λ`. -/
theorem theorem3_3_all_size_expanders_real {lam : ℝ} (hlam : 0 < lam) :
    ∃ (c : Nat) (H : (n : Nat) → (1 ≤ n) → PortGraph n c),
      0 < c ∧
      c ≤ ((2 * (Nat.ceil ((1 : ℝ) / lam) + 1)) ^ 201) ^ 3 ∧
      ∀ (n : Nat) (hn : 1 ≤ n),
        IsSpectral (portGraphToLabelled (H n hn)) lam := by
  let invLam := Nat.ceil ((1 : ℝ) / lam) + 1
  have hinv : 1 ≤ invLam := by omega
  obtain ⟨c, H, hc_pos, hc_le, hH⟩ := theorem3_3_all_size_expanders invLam hinv
  refine ⟨c, H, hc_pos, hc_le, fun n hn => isSpectral_mono (hH n hn) ?_⟩
  have hceil : (1 : ℝ) / lam ≤ (invLam : ℝ) := by
    have h1 : (1 : ℝ) / lam ≤ (Nat.ceil ((1 : ℝ) / lam) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((1 : ℝ) / lam) : ℝ) ≤ (invLam : ℝ) := by
      exact_mod_cast (show Nat.ceil ((1 : ℝ) / lam) ≤ invLam by omega)
    exact h1.trans h2
  have hinv_pos : (0 : ℝ) < (invLam : ℝ) := Nat.cast_pos.mpr hinv
  rw [div_le_iff₀ hinv_pos]
  have hmul := (div_le_iff₀ hlam).mp hceil
  linarith

end AllSizeExpanders

end PNP.MRSV19SpectralApproxAndZigZagCore
