/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import PNP.HK71BilinearTensorRankCore
import PNP.HK71StrassenRank7UpperCore

/-!
# Hopcroft–Kerr (1971) & Winograd (1971) Exact Lower Bound `R(⟨2, 2, 2⟩) = 7`

This module proves the flagship unconditional multiplicative-complexity theorem of:

- **J. E. Hopcroft & L. R. Kerr**, *"On Minimizing the Number of Multiplications Necessary for
  Matrix Multiplication"*, *SIAM Journal on Applied Mathematics* 20(1):30–36 (1971),
  `doi:10.1137/0120004`, and
- **Volker Strassen**, *"Gaussian elimination is not optimal"*, *Numerische Mathematik*
  13(4):354–356 (1969), `doi:10.1007/bf02165411`.

## Main Theorems

1. **Exact Bilinear Tensor Rank `R(⟨2, 2, 2⟩) = 7` Over Every Field
   (`hk71_two_by_two_rank_ge_seven`, `hk71_strassen69_two_by_two_exact_rank`,
   `hk71_no_rank_six_decomp`):**
   - Zero characteristic or field-size assumptions: holds over every `[Field F]`, including `ZMod 2`,
     `ℚ`, `ℝ`, `ℂ`, and all finite fields.
   - Proof outline (pure elementary linear algebra on `2 × 2` and `4 × 4` matrices):
     1. Represent any rank-`6` decomposition of `⟨2, 2, 2⟩` in block-diagonal slice form
        `diagBlock A = ∑ t : Fin 6, frob (U t) A • (u t ⊗ v t)` (`diagBlock_of_decomp`).
     2. **No-Invertible-Triple-Kernel (`det_eq_zero_of_three_vanish`):** If three pairwise distinct
        indices `t₁, t₂, t₃ : Fin 6` annihilate `A`, then `diagBlock A` is a sum of `3` rank-1
        matrices (`rank ≤ 3`), forcing `A.det = 0` (since `A.det ≠ 0 → (diagBlock A).rank = 4`).
     3. **Triple General Position (`linearIndependent_triple_of_rank_six`):** Every three pairwise
        distinct indices `t₁, t₂, t₃ : Fin 6` have linearly independent left matrices
        `U t₁, U t₂, U t₃`. Otherwise their joint kernel has dimension `≥ 2`, contains two linearly
        independent rank-1 matrices `X, Y` with `det(X + Y) = 0`, hence shares either a left or
        right factor, producing `4` linearly independent rows (or columns) inside a `3`-dimensional
        span — contradiction!
     4. **Dual-Basis Pairwise Compatibility Contradiction (`hk71_no_rank_six_decomp`):** Extract a
        `4`-element basis `U (b 0), …, U (b 3)` and an outside index `t₅ : Fin 6`. Every dual-basis
        matrix `A j` is annihilated by `3` basis forms, hence has rank `1` (`A j = p_j ⊗ q_j`).
        Expanding `U t₅ = ∑ j, c j • U (b j)`, triple general position forces at least `3` nonzero
        coefficients `c j₁, c j₂, c j₃`. For every pair `p ≠ q` among `{j₁, j₂, j₃}`,
        `c q • A p - c p • A q` is killed by `3` distinct forms, so its determinant
        `c q * (-c p) * det2(p_p, p_q) * det2(q_p, q_q)` vanishes. Thus every pair shares either
        left or right direction, which is impossible for `3` linearly independent rank-1 `2 × 2`
        matrices!
2. **General `k`-Step Substitution Lower Bounds (`matMulTensor_step_right`,
   `matMulTensor_brockett_dobkin_lb`, `matMulTensor_square_2n2_minus_n`,
   `hk71_two_by_two_by_one_exact_rank`, `hk71_two_by_two_by_n_ge`,
   `hk71_two_by_two_by_three_sandwich`):**
   - Proves `R(⟨m, k, n + 1⟩) ≥ R(⟨m, k, n⟩) + k` over every field `F` (`m ≥ 1`) by iterating
     `row_substitution_drop` across the `k` rows of the last column of `B`.
   - Deduces `R(⟨m, k, n⟩) ≥ m * k + k * (n - 1) ≥ m * k + n - 1`,
     `R(⟨n, n, n⟩) ≥ 2 * n^2 - n`, `R(⟨2, 2, 1⟩) = 4`,
     `R(⟨2, 2, n⟩) ≥ 2 * n + 3` for all `n ≥ 2`, and `9 ≤ R(⟨2, 2, 3⟩) ≤ 11`.
3. **Concrete `𝔽₂` & `ℚ` Witnesses and Non-Commutative vs. Commutative Contrast
   (`hk71_zmod2_exact_rank_seven`, `hk71_rat_exact_rank_seven`,
   `hk71_noncomm_vs_field_contrast`):**
   - Instantiates the exact rank-7 theorem over `ZMod 2` and `ℚ`, contrasting Strassen's
     non-commutative ring identity `strassen2x2_eq_mul` (valid over any `[Ring R]`) with the
     characteristic-free field lower bound `R(⟨2, 2, 2⟩) = 7`.
-/

namespace PNP.HK71TwoByTwoRankSevenTheorem

open scoped BigOperators Matrix
open PNP.HK71BilinearTensorRankCore
open PNP.HK71StrassenRank7UpperCore

/-! ## Section 1: Elementary `2 × 2` Matrix & Block-Diagonal Toolkit -/

/-- Frobenius bilinear pairing `⟨X, Y⟩ = ∑ i j, X i j * Y i j` on `2 × 2` matrices. -/
def frob2 {F : Type*} [CommSemiring F] (X Y : Matrix (Fin 2) (Fin 2) F) : F :=
  ∑ i : Fin 2, ∑ j : Fin 2, X i j * Y i j

/-- `frob2` is linear in its first argument: `frob2 (X + Y) Z = frob2 X Z + frob2 Y Z`. -/
theorem frob2_add_left {F : Type*} [CommSemiring F] (X Y Z : Matrix (Fin 2) (Fin 2) F) :
    frob2 (X + Y) Z = frob2 X Z + frob2 Y Z := by
  simp only [frob2, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- `frob2` is linear in its second argument: `frob2 X (Y + Z) = frob2 X Y + frob2 X Z`. -/
theorem frob2_add_right {F : Type*} [CommSemiring F] (X Y Z : Matrix (Fin 2) (Fin 2) F) :
    frob2 X (Y + Z) = frob2 X Y + frob2 X Z := by
  simp only [frob2, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- `frob2` scales in its first argument: `frob2 (c • X) Y = c * frob2 X Y`. -/
theorem frob2_smul_left {F : Type*} [CommSemiring F] (c : F) (X Y : Matrix (Fin 2) (Fin 2) F) :
    frob2 (c • X) Y = c * frob2 X Y := by
  simp only [frob2, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- `frob2` scales in its second argument: `frob2 X (c • Y) = c * frob2 X Y`. -/
theorem frob2_smul_right {F : Type*} [CommSemiring F] (c : F) (X Y : Matrix (Fin 2) (Fin 2) F) :
    frob2 X (c • Y) = c * frob2 X Y := by
  simp only [frob2, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `frob2` of a finite sum in the first argument. -/
theorem frob2_sum_left {F ι : Type*} [CommSemiring F] (s : Finset ι)
    (f : ι → Matrix (Fin 2) (Fin 2) F) (Y : Matrix (Fin 2) (Fin 2) F) :
    frob2 (∑ k ∈ s, f k) Y = ∑ k ∈ s, frob2 (f k) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frob2_add_left, ih, Finset.sum_insert ha]

/-- `frob2` of a finite sum in the second argument. -/
theorem frob2_sum_right {F ι : Type*} [CommSemiring F] (s : Finset ι)
    (X : Matrix (Fin 2) (Fin 2) F) (f : ι → Matrix (Fin 2) (Fin 2) F) :
    frob2 X (∑ k ∈ s, f k) = ∑ k ∈ s, frob2 X (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frob2_add_right, ih, Finset.sum_insert ha]

/-- `frob2` with subtraction in the second argument. -/
theorem frob2_sub_right {F : Type*} [CommRing F] (X Y Z : Matrix (Fin 2) (Fin 2) F) :
    frob2 X (Y - Z) = frob2 X Y - frob2 X Z := by
  simp only [frob2, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Block-diagonal `4 × 4` matrix `diag(A, A)` indexed by `Fin 2 × Fin 2` (block index, row/col
within block): `diagBlock A (l₁, i) (l₂, j) = if l₁ = l₂ then A i j else 0`. -/
def diagBlock {F : Type*} [Zero F] (A : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F :=
  fun p q => if p.1 = q.1 then A p.2 q.2 else 0

/-- `diagBlock` preserves matrix multiplication: `diagBlock A * diagBlock B = diagBlock (A * B)`. -/
theorem diagBlock_mul {F : Type*} [CommSemiring F] (A B : Matrix (Fin 2) (Fin 2) F) :
    diagBlock A * diagBlock B = diagBlock (A * B) := by
  ext p q
  rcases p with ⟨l₁, i⟩
  rcases q with ⟨l₂, j⟩
  simp only [Matrix.mul_apply, diagBlock, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l₁]
  · by_cases h : l₁ = l₂
    · subst h; simp
    · simp [h]
  · intro l _ hne
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ l₁) h

/-- `diagBlock 1 = 1`. -/
theorem diagBlock_one {F : Type*} [CommSemiring F] :
    diagBlock (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext p q
  rcases p with ⟨l₁, i⟩
  rcases q with ⟨l₂, j⟩
  simp only [diagBlock, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : l₁ = l₂ <;> by_cases h2 : i = j <;> simp [h1, h2]

/-- `diagBlock` is injective: `diagBlock A = 0 → A = 0`. -/
theorem eq_zero_of_diagBlock_eq_zero {F : Type*} [Zero F] {A : Matrix (Fin 2) (Fin 2) F}
    (h : diagBlock A = 0) : A = 0 := by
  ext i j
  have h0 := congrFun (congrFun h (0, i)) (0, j)
  simpa [diagBlock] using h0

/-- Invertible `2 × 2` matrices produce rank-`4` block-diagonal matrices `diagBlock A`. -/
theorem diagBlock_rank_eq_four_of_det_ne_zero {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} (hdet : A.det ≠ 0) :
    (diagBlock A).rank = 4 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hmul : diagBlock A * diagBlock A⁻¹ = 1 := by
    rw [diagBlock_mul, hinv, diagBlock_one]
  apply le_antisymm
  · calc
      (diagBlock A).rank ≤ Fintype.card (Fin 2 × Fin 2) := Matrix.rank_le_card_width (diagBlock A)
      _ = 4 := by decide
  · have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F).rank = 4 := by
      rw [Matrix.rank_one]
      decide
    calc
      4 = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F).rank := h1.symm
      _ = (diagBlock A * diagBlock A⁻¹).rank := by rw [hmul]
      _ ≤ (diagBlock A).rank := Matrix.rank_mul_le_left (diagBlock A) (diagBlock A⁻¹)

/-- From a rank-`r` bilinear decomposition of `matMulTensor F 2 2 2`, extract the exact
block-diagonal decomposition `diagBlock A = ∑ t, frob2 (U t) A • (u t ⊗ v t)`. -/
theorem diagBlock_decomp_of_hasBilinearDecomp {F : Type*} [CommSemiring F] {r : Nat}
    (h : HasBilinearDecomp (matMulTensor F 2 2 2) r) :
    ∃ (U : Fin r → Matrix (Fin 2) (Fin 2) F)
      (u v : Fin r → (Fin 2 × Fin 2) → F),
      ∀ (A : Matrix (Fin 2) (Fin 2) F) (p q : Fin 2 × Fin 2),
        diagBlock A p q = ∑ t : Fin r, frob2 (U t) A * u t p * v t q := by
  rw [hasBilinearDecomp_matMulTensor_iff] at h
  obtain ⟨U, V, W, hEq⟩ := h
  refine ⟨U, fun t p => W t p.2 p.1, fun t q => V t q.2 q.1, fun A p q => ?_⟩
  rcases p with ⟨l₁, i⟩
  rcases q with ⟨l₂, j⟩
  let B : Matrix (Fin 2) (Fin 2) F := Matrix.of fun j' l' => if j' = j ∧ l' = l₂ then 1 else 0
  have hAB : (A * B) i l₁ = diagBlock A (l₁, i) (l₂, j) := by
    rw [Matrix.mul_apply]
    simp only [B, Matrix.of_apply, diagBlock]
    rw [Finset.sum_eq_single j]
    · by_cases hl : l₁ = l₂ <;> simp [hl]
    · intro j' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hVB : ∀ t : Fin r, ∑ j' : Fin 2, ∑ l' : Fin 2, V t j' l' * B j' l' = V t j l₂ := by
    intro t
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single l₂]
      · simp [B]
      · intro l' _ hne; simp [B, hne]
      · intro hmem; exact absurd (Finset.mem_univ l₂) hmem
    · intro j' _ hne
      refine Finset.sum_eq_zero fun l' _ => ?_
      simp [B, hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hres := hEq A B i l₁
  rw [hAB] at hres
  rw [hres]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hVB t]
  change (frob2 (U t) A * V t j l₂) * W t i l₁ = frob2 (U t) A * W t i l₁ * V t j l₂
  ring

/-- `2 × 2` vector determinant `det2 x y = x 0 * y 1 - x 1 * y 0`. -/
def det2 {F : Type*} [Ring F] (x y : Fin 2 → F) : F :=
  x 0 * y 1 - x 1 * y 0

/-- Exact `2 × 2` determinant formula for a linear combination of two rank-1 matrices:
`det (α • (p₁ ⊗ q₁) + β • (p₂ ⊗ q₂)) = α * β * det2 p₁ p₂ * det2 q₁ q₂`. -/
theorem det_add_smul_rankOneMat {F : Type*} [CommRing F]
    (α β : F) (p₁ q₁ p₂ q₂ : Fin 2 → F) :
    (α • rankOneMat p₁ q₁ + β • rankOneMat p₂ q₂).det =
      α * β * det2 p₁ p₂ * det2 q₁ q₂ := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    rankOneMat, det2]
  ring

/-- Every nonzero singular `2 × 2` matrix over a field factors as a rank-1 outer product `p ⊗ q`
with `p ≠ 0` and `q ≠ 0`. -/
theorem exists_rankOneMat_of_det_eq_zero {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ≠ 0) (hdet : A.det = 0) :
    ∃ (p q : Fin 2 → F), p ≠ 0 ∧ q ≠ 0 ∧ A = rankOneMat p q := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h00 : A 0 0 ≠ 0
  · refine ⟨![1, A 1 0 * (A 0 0)⁻¹], ![A 0 0, A 0 1], ?_, ?_, ?_⟩
    · intro hp; have := congrFun hp 0; simp at this
    · intro hq; have := congrFun hq 0; simp [h00] at this
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rankOneMat]
      · field_simp [h00]
      · have h11 : A 1 1 * A 0 0 = A 0 1 * A 1 0 := by linear_combination hdet
        field_simp [h00]
        linear_combination h11
  · push Not at h00
    by_cases h01 : A 0 1 ≠ 0
    · have h10 : A 1 0 = 0 := by
        have : -(A 0 1 * A 1 0) = 0 := by rw [h00, zero_mul, zero_sub] at hdet; exact hdet
        have hmul : A 0 1 * A 1 0 = 0 := neg_eq_zero.mp this
        exact (mul_eq_zero.mp hmul).resolve_left h01
      refine ⟨![1, A 1 1 * (A 0 1)⁻¹], ![0, A 0 1], ?_, ?_, ?_⟩
      · intro hp; have := congrFun hp 0; simp at this
      · intro hq; have := congrFun hq 1; simp [h01] at this
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rankOneMat, h00, h10]
        field_simp [h01]
    · push Not at h01
      refine ⟨![0, 1], ![A 1 0, A 1 1], ?_, ?_, ?_⟩
      · intro hp; have := congrFun hp 1; simp at this
      · intro hq
        apply hA
        ext i j
        fin_cases i <;> fin_cases j
        · exact h00
        · exact h01
        · simpa using congrFun hq 0
        · simpa using congrFun hq 1
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rankOneMat, h00, h01]

/-- Over a field, `det2 x y = 0` with `x ≠ 0` implies `y = λ • x` for some scalar `λ`. -/
theorem exists_smul_of_det2_eq_zero {F : Type*} [Field F]
    {x y : Fin 2 → F} (hx : x ≠ 0) (hdet : det2 x y = 0) :
    ∃ c : F, y = c • x := by
  simp only [det2] at hdet
  by_cases hx0 : x 0 ≠ 0
  · refine ⟨y 0 * (x 0)⁻¹, ?_⟩
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp [hx0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp [hx0]
      linear_combination hdet
  · push Not at hx0
    have hx1 : x 1 ≠ 0 := by
      intro hx1
      apply hx
      funext i
      fin_cases i
      · exact hx0
      · exact hx1
    have hy0 : y 0 = 0 := by
      have : -(x 1 * y 0) = 0 := by rw [hx0, zero_mul, zero_sub] at hdet; exact hdet
      exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hx1
    refine ⟨y 1 * (x 1)⁻¹, ?_⟩
    funext i
    fin_cases i
    · simp [hx0, hy0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp [hx1]

/-- Over a field, `det2 x y = 0` is transitive on nonzero vectors in `F²`. -/
theorem det2_trans_of_ne_zero {F : Type*} [Field F]
    {x y z : Fin 2 → F} (hy : y ≠ 0) (hxy : det2 x y = 0) (hyz : det2 y z = 0) :
    det2 x z = 0 := by
  have hyx : det2 y x = 0 := by simp only [det2] at hxy ⊢; linear_combination -hxy
  obtain ⟨a, ha⟩ := exists_smul_of_det2_eq_zero hy hyx
  obtain ⟨b, hb⟩ := exists_smul_of_det2_eq_zero hy hyz
  rw [ha, hb]
  simp only [det2, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Section 2: Hopcroft–Kerr / Winograd Lower Bound `R(⟨2, 2, 2⟩) ≥ 7` -/

/-- **Key Lemma 1 (No-Invertible-Triple-Kernel, `det_eq_zero_of_three_vanish`):**
In any rank-`6` block-diagonal decomposition `diagBlock A = ∑ t : Fin 6, frob2 (U t) A • (u t ⊗ v t)`,
if `A` is annihilated by three pairwise distinct indices `t₁, t₂, t₃ : Fin 6`, then `A.det = 0`. -/
theorem det_eq_zero_of_three_vanish {F : Type*} [Field F]
    (U : Fin 6 → Matrix (Fin 2) (Fin 2) F)
    (u v : Fin 6 → (Fin 2 × Fin 2) → F)
    (hdecomp : ∀ A p q, diagBlock A p q = ∑ t : Fin 6, frob2 (U t) A * u t p * v t q)
    {t₁ t₂ t₃ : Fin 6} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    {A : Matrix (Fin 2) (Fin 2) F}
    (hz1 : frob2 (U t₁) A = 0) (hz2 : frob2 (U t₂) A = 0) (hz3 : frob2 (U t₃) A = 0) :
    A.det = 0 := by
  by_contra hdet
  have hrank4 : (diagBlock A).rank = 4 := diagBlock_rank_eq_four_of_det_ne_zero hdet
  let T : Finset (Fin 6) := {t₁, t₂, t₃}
  let S : Finset (Fin 6) := Finset.univ \ T
  have hTcard : T.card = 3 := by
    simp only [T, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, h12, h13, h23, or_self, not_false_eq_true]
  have hScard : S.card = 3 := by
    have hsub : T ⊆ Finset.univ := Finset.subset_univ T
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
  let L : Matrix (Fin 2 × Fin 2) S F := fun p t => frob2 (U t.1) A * u t.1 p
  let R : Matrix S (Fin 2 × Fin 2) F := fun t q => v t.1 q
  have hLR : diagBlock A = L * R := by
    ext p q
    rw [hdecomp A p q, Matrix.mul_apply]
    simp only [L, R]
    rw [Finset.sum_coe_sort S (fun t => frob2 (U t) A * u t p * v t q)]
    symm
    refine Finset.sum_subset (Finset.sdiff_subset) fun t _ htS => ?_
    have htT : t ∈ T := by
      by_contra ht
      exact htS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩)
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT
    rcases htT with rfl | rfl | rfl <;> simp [hz1, hz2, hz3]
  have hle3 : (diagBlock A).rank ≤ 3 := by
    rw [hLR]
    calc
      (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
      _ ≤ Fintype.card S := Matrix.rank_le_card_width L
      _ = 3 := by rw [Fintype.card_coe, hScard]
  omega

/-- Helper: four row vectors built from two linearly independent `2`-vectors `q₁, q₂` placed in
disjoint `2`-coordinate blocks of `Fin 2 × Fin 2 → F` are linearly independent. -/
private theorem linearIndependent_four_block_vecs {F : Type*} [Field F]
    {c : F} (hc : c ≠ 0) {q₁ q₂ : Fin 2 → F}
    (hli : ∀ a b : F, a • q₁ + b • q₂ = 0 → a = 0 ∧ b = 0) :
    LinearIndependent F
      (![(fun q : Fin 2 × Fin 2 => if q.1 = 0 then c * q₁ q.2 else 0),
         (fun q : Fin 2 × Fin 2 => if q.1 = 1 then c * q₁ q.2 else 0),
         (fun q : Fin 2 × Fin 2 => if q.1 = 0 then c * q₂ q.2 else 0),
         (fun q : Fin 2 × Fin 2 => if q.1 = 1 then c * q₂ q.2 else 0)] :
        Fin 4 → (Fin 2 × Fin 2 → F)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hblk0 : (g 0 * c) • q₁ + (g 2 * c) • q₂ = 0 := by
    funext j
    have hj := congrFun hg (0, j)
    simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one,
      mul_zero, add_zero] at hj ⊢
    linear_combination hj
  have hblk1 : (g 1 * c) • q₁ + (g 3 * c) • q₂ = 0 := by
    funext j
    have hj := congrFun hg (1, j)
    simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, one_ne_zero,
      mul_zero, zero_add] at hj ⊢
    linear_combination hj
  obtain ⟨h0, h2⟩ := hli (g 0 * c) (g 2 * c) hblk0
  obtain ⟨h1, h3⟩ := hli (g 1 * c) (g 3 * c) hblk1
  intro k
  fin_cases k
  · exact (mul_eq_zero.mp h0).resolve_right hc
  · exact (mul_eq_zero.mp h1).resolve_right hc
  · exact (mul_eq_zero.mp h2).resolve_right hc
  · exact (mul_eq_zero.mp h3).resolve_right hc

/-- **Key Lemma 2 (Triple General Position, `linearIndependent_triple_of_rank_six`):**
In any rank-`6` decomposition of `⟨2, 2, 2⟩`, every three pairwise distinct left matrices
`U t₁, U t₂, U t₃` are linearly independent over `F`. -/
theorem linearIndependent_triple_of_rank_six {F : Type*} [Field F]
    (U : Fin 6 → Matrix (Fin 2) (Fin 2) F)
    (u v : Fin 6 → (Fin 2 × Fin 2) → F)
    (hdecomp : ∀ A p q, diagBlock A p q = ∑ t : Fin 6, frob2 (U t) A * u t p * v t q)
    {t₁ t₂ t₃ : Fin 6} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    LinearIndependent F (![U t₁, U t₂, U t₃] : Fin 3 → Matrix (Fin 2) (Fin 2) F) := by
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨α, hαsum, k₀, hk₀⟩ := hdep
  -- Build the linear map `L : M_2(F) →ₗ[F] (Fin 3 → F)` evaluating `frob2` at `U t₁, U t₂, U t₃`.
  let idx3 : Fin 3 → Fin 6 := ![t₁, t₂, t₃]
  let L : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 3 → F) :=
    { toFun := fun A k => frob2 (U (idx3 k)) A
      map_add' := fun A B => by funext k; exact frob2_add_right _ A B
      map_smul' := fun c A => by funext k; exact frob2_smul_right c _ A }
  -- `range L` lies in the hyperplane `ker (fun w => ∑ k, α k * w k)`, which has `finrank ≤ 2`.
  let ψ : (Fin 3 → F) →ₗ[F] F :=
    { toFun := fun w => ∑ k : Fin 3, α k * w k
      map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hRangeLe : LinearMap.range L ≤ LinearMap.ker ψ := by
    rintro w ⟨A, rfl⟩
    rw [LinearMap.mem_ker]
    have hsumU : ∑ k : Fin 3, α k • U (idx3 k) = 0 := by
      simpa [idx3, Fin.sum_univ_three] using hαsum
    calc
      ψ (L A) = ∑ k : Fin 3, α k * frob2 (U (idx3 k)) A := rfl
      _ = ∑ k : Fin 3, frob2 (α k • U (idx3 k)) A := by
          refine Finset.sum_congr rfl fun k _ => (frob2_smul_left _ _ _).symm
      _ = frob2 (∑ k : Fin 3, α k • U (idx3 k)) A := (frob2_sum_left _ _ _).symm
      _ = frob2 0 A := by rw [hsumU]
      _ = 0 := by simp [frob2]
  have hψSurj : LinearMap.range ψ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨fun k => if k = k₀ then y * (α k₀)⁻¹ else 0, ?_⟩
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k₀]
    · simp only [↓reduceIte]
      field_simp [hk₀]
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have hKerψ : Module.finrank F (LinearMap.ker ψ) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψSurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  have hRangeDim : Module.finrank F (LinearMap.range L) ≤ 2 := by
    calc
      Module.finrank F (LinearMap.range L) ≤ Module.finrank F (LinearMap.ker ψ) :=
        Submodule.finrank_mono hRangeLe
      _ = 2 := hKerψ
  have hKerL : 2 ≤ Module.finrank F (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hM2 : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
      rw [Module.finrank_matrix, Fintype.card_fin]
      norm_num
    omega
  -- Extract two linearly independent matrices `X, Y ∈ ker L`.
  let bK := Module.finBasis F (LinearMap.ker L)
  let j0 : Fin (Module.finrank F (LinearMap.ker L)) := ⟨0, by omega⟩
  let j1 : Fin (Module.finrank F (LinearMap.ker L)) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by
    intro heq
    have := congrArg Fin.val heq
    simp [j0, j1] at this
  let X : Matrix (Fin 2) (Fin 2) F := (bK j0).1
  let Y : Matrix (Fin 2) (Fin 2) F := (bK j1).1
  have hXY_li : ∀ a b : F, a • X + b • Y = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hK : a • bK j0 + b • bK j1 = 0 := Subtype.ext hab
    have hliK := bK.linearIndependent
    rw [Fintype.linearIndependent_iff] at hliK
    let g : Fin (Module.finrank F (LinearMap.ker L)) → F := fun j =>
      if j = j0 then a else if j = j1 then b else 0
    have hgsum : ∑ j, g j • bK j = 0 := by
      have hg0_eq : g j0 = a := by simp [g]
      have hrest : ∑ j ∈ Finset.univ.erase j0, g j • bK j = b • bK j1 := by
        rw [Finset.sum_eq_single j1]
        · simp [g, hj01.symm]
        · intro j hj hne
          have hne0 : j ≠ j0 := (Finset.mem_erase.mp hj).1
          simp [g, hne0, hne]
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ _⟩) hmem
      calc
        ∑ j, g j • bK j
            = g j0 • bK j0 + ∑ j ∈ Finset.univ.erase j0, g j • bK j :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
        _ = a • bK j0 + b • bK j1 := by rw [hg0_eq, hrest]
        _ = 0 := hK
    have hg0 := hliK g hgsum
    have ha0 := hg0 j0
    have hb0 := hg0 j1
    simp only [g, ↓reduceIte, hj01.symm] at ha0 hb0
    exact ⟨ha0, hb0⟩
  have hXne : X ≠ 0 := fun h0 => by
    have := (hXY_li 1 0 (by simp [h0])).1
    exact one_ne_zero this
  have hYne : Y ≠ 0 := fun h0 => by
    have := (hXY_li 0 1 (by simp [h0])).2
    exact one_ne_zero this
  have hker_eval : ∀ Z ∈ LinearMap.ker L,
      frob2 (U t₁) Z = 0 ∧ frob2 (U t₂) Z = 0 ∧ frob2 (U t₃) Z = 0 := by
    intro Z hZ
    rw [LinearMap.mem_ker] at hZ
    exact ⟨by simpa [L, idx3] using congrFun hZ 0,
      by simpa [L, idx3] using congrFun hZ 1,
      by simpa [L, idx3] using congrFun hZ 2⟩
  have hXker := hker_eval X (bK j0).2
  have hYker := hker_eval Y (bK j1).2
  have hXYker := hker_eval (X + Y) (Submodule.add_mem _ (bK j0).2 (bK j1).2)
  have hXdet : X.det = 0 :=
    det_eq_zero_of_three_vanish U u v hdecomp h12 h13 h23 hXker.1 hXker.2.1 hXker.2.2
  have hYdet : Y.det = 0 :=
    det_eq_zero_of_three_vanish U u v hdecomp h12 h13 h23 hYker.1 hYker.2.1 hYker.2.2
  have hXYdet : (X + Y).det = 0 :=
    det_eq_zero_of_three_vanish U u v hdecomp h12 h13 h23 hXYker.1 hXYker.2.1 hXYker.2.2
  obtain ⟨p₁, q₁, hp₁, hq₁, hXeq⟩ := exists_rankOneMat_of_det_eq_zero hXne hXdet
  obtain ⟨p₂, q₂, hp₂, hq₂, hYeq⟩ := exists_rankOneMat_of_det_eq_zero hYne hYdet
  have hprod0 : det2 p₁ p₂ * det2 q₁ q₂ = 0 := by
    have hdet' := det_add_smul_rankOneMat (1 : F) 1 p₁ q₁ p₂ q₂
    simp only [one_smul, one_mul] at hdet'
    rw [← hXeq, ← hYeq, hXYdet] at hdet'
    exact hdet'.symm
  -- Prepare the `3`-element surviving index set `S = univ \ {t₁, t₂, t₃}`.
  let T : Finset (Fin 6) := {t₁, t₂, t₃}
  let S : Finset (Fin 6) := Finset.univ \ T
  have hTcard : T.card = 3 := by
    simp only [T, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, h12, h13, h23, or_self, not_false_eq_true]
  have hScard : S.card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
  have hrow_mem : ∀ (Z : Matrix (Fin 2) (Fin 2) F),
      frob2 (U t₁) Z = 0 → frob2 (U t₂) Z = 0 → frob2 (U t₃) Z = 0 →
      ∀ p : Fin 2 × Fin 2,
        (fun q => diagBlock Z p q) ∈ Submodule.span F (Set.range fun t : S => v t.1) := by
    intro Z hz1 hz2 hz3 p
    have hEq : (fun q => diagBlock Z p q) =
        ∑ t : S, (frob2 (U t.1) Z * u t.1 p) • v t.1 := by
      funext q
      rw [hdecomp Z p q, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_coe_sort S (fun t => frob2 (U t) Z * u t p * v t q)]
      symm
      refine Finset.sum_subset Finset.sdiff_subset fun t _ htS => ?_
      have htT : t ∈ T := by
        by_contra ht
        exact htS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩)
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT
      rcases htT with rfl | rfl | rfl <;> simp [hz1, hz2, hz3]
    rw [hEq]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨t, rfl⟩
  have hcol_mem : ∀ (Z : Matrix (Fin 2) (Fin 2) F),
      frob2 (U t₁) Z = 0 → frob2 (U t₂) Z = 0 → frob2 (U t₃) Z = 0 →
      ∀ q : Fin 2 × Fin 2,
        (fun p => diagBlock Z p q) ∈ Submodule.span F (Set.range fun t : S => u t.1) := by
    intro Z hz1 hz2 hz3 q
    have hEq : (fun p => diagBlock Z p q) =
        ∑ t : S, (frob2 (U t.1) Z * v t.1 q) • u t.1 := by
      funext p
      rw [hdecomp Z p q, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_coe_sort S (fun t => frob2 (U t) Z * v t q * u t p)]
      symm
      calc
        ∑ t ∈ S, frob2 (U t) Z * v t q * u t p
            = ∑ t ∈ S, frob2 (U t) Z * u t p * v t q :=
              Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : Fin 6, frob2 (U t) Z * u t p * v t q := by
              refine Finset.sum_subset Finset.sdiff_subset fun t _ htS => ?_
              have htT : t ∈ T := by
                by_contra ht
                exact htS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩)
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT
              rcases htT with rfl | rfl | rfl <;> simp [hz1, hz2, hz3]
    rw [hEq]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨t, rfl⟩
  rcases mul_eq_zero.mp hprod0 with hp_det | hq_det
  · -- Shared column direction `p₂ = λ • p₁`: `4` linearly independent rows in `span {v t : t ∈ S}`!
    obtain ⟨lam, hlam⟩ := exists_smul_of_det2_eq_zero hp₁ hp_det
    let q₂' : Fin 2 → F := lam • q₂
    have hYeq' : Y = rankOneMat p₁ q₂' := by
      rw [hYeq, hlam]
      ext i j; simp only [rankOneMat, q₂', Pi.smul_apply, smul_eq_mul]; ring
    have hqli : ∀ a b : F, a • q₁ + b • q₂' = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      apply hXY_li a b
      rw [hXeq, hYeq']
      ext i j
      have hj := congrFun hab j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, rankOneMat,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
      calc
        a * (p₁ i * q₁ j) + b * (p₁ i * q₂' j) = p₁ i * (a * q₁ j + b * q₂' j) := by ring
        _ = p₁ i * 0 := by rw [hj]
        _ = 0 := mul_zero _
    have hex_i : ∃ i₀ : Fin 2, p₁ i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hp₁ (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    let rows : Fin 4 → (Fin 2 × Fin 2 → F) :=
      ![(fun q => if q.1 = 0 then p₁ i₀ * q₁ q.2 else 0),
        (fun q => if q.1 = 1 then p₁ i₀ * q₁ q.2 else 0),
        (fun q => if q.1 = 0 then p₁ i₀ * q₂' q.2 else 0),
        (fun q => if q.1 = 1 then p₁ i₀ * q₂' q.2 else 0)]
    have hli4 : LinearIndependent F rows :=
      linearIndependent_four_block_vecs hi₀ hqli
    have hsub4 : Submodule.span F (Set.range rows) ≤
        Submodule.span F (Set.range fun t : S => v t.1) := by
      rw [Submodule.span_le]
      rintro w ⟨k, rfl⟩
      fin_cases k
      · have heq : rows (0 : Fin 4) = fun q => diagBlock X (0, i₀) q := by
          funext q; simp only [rows, diagBlock, hXeq, rankOneMat, Matrix.cons_val_zero]
          by_cases hq1 : q.1 = 0 <;> simp [hq1, eq_comm]
        change rows (0 : Fin 4) ∈ _
        rw [heq]; exact hrow_mem X hXker.1 hXker.2.1 hXker.2.2 (0, i₀)
      · have heq : rows (1 : Fin 4) = fun q => diagBlock X (1, i₀) q := by
          funext q; simp only [rows, diagBlock, hXeq, rankOneMat, Matrix.cons_val_one]
          by_cases hq1 : q.1 = 1 <;> simp [hq1, eq_comm]
        change rows (1 : Fin 4) ∈ _
        rw [heq]; exact hrow_mem X hXker.1 hXker.2.1 hXker.2.2 (1, i₀)
      · have heq : rows (2 : Fin 4) = fun q => diagBlock Y (0, i₀) q := by
          funext q; simp only [rows, diagBlock, hYeq', rankOneMat, Matrix.cons_val_two]
          by_cases hq1 : q.1 = 0 <;> simp [hq1, eq_comm]
        change rows (2 : Fin 4) ∈ _
        rw [heq]; exact hrow_mem Y hYker.1 hYker.2.1 hYker.2.2 (0, i₀)
      · have heq : rows (3 : Fin 4) = fun q => diagBlock Y (1, i₀) q := by
          funext q; simp only [rows, diagBlock, hYeq', rankOneMat, Matrix.cons_val_three]
          by_cases hq1 : q.1 = 1 <;> simp [hq1, eq_comm]
        change rows (3 : Fin 4) ∈ _
        rw [heq]; exact hrow_mem Y hYker.1 hYker.2.1 hYker.2.2 (1, i₀)
    have h4le3 : 4 ≤ 3 := by
      classical
      calc
        4 = Module.finrank F (Submodule.span F (Set.range rows)) := by
            rw [finrank_span_eq_card hli4, Fintype.card_fin]
        _ ≤ Module.finrank F (Submodule.span F (Set.range fun t : S => v t.1)) :=
            Submodule.finrank_mono hsub4
        _ ≤ (Set.range fun t : S => v t.1).toFinset.card := finrank_span_le_card _
        _ = (Finset.univ.image fun t : S => v t.1).card := by rw [Set.toFinset_range]
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = 3 := by rw [Finset.card_univ, Fintype.card_coe, hScard]
    omega
  · -- Shared row direction `q₂ = λ • q₁`: `4` linearly independent columns in `span {u t : t ∈ S}`!
    obtain ⟨lam, hlam⟩ := exists_smul_of_det2_eq_zero hq₁ hq_det
    let p₂' : Fin 2 → F := lam • p₂
    have hYeq' : Y = rankOneMat p₂' q₁ := by
      rw [hYeq, hlam]
      ext i j; simp only [rankOneMat, p₂', Pi.smul_apply, smul_eq_mul]; ring
    have hpli : ∀ a b : F, a • p₁ + b • p₂' = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      apply hXY_li a b
      rw [hXeq, hYeq']
      ext i j
      have hi := congrFun hab i
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, rankOneMat,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      calc
        a * (p₁ i * q₁ j) + b * (p₂' i * q₁ j) = (a * p₁ i + b * p₂' i) * q₁ j := by ring
        _ = 0 * q₁ j := by rw [hi]
        _ = 0 := zero_mul _
    have hex_j : ∃ j₀ : Fin 2, q₁ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq₁ (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    let cols : Fin 4 → (Fin 2 × Fin 2 → F) :=
      ![(fun p => if p.1 = 0 then q₁ j₀ * p₁ p.2 else 0),
        (fun p => if p.1 = 1 then q₁ j₀ * p₁ p.2 else 0),
        (fun p => if p.1 = 0 then q₁ j₀ * p₂' p.2 else 0),
        (fun p => if p.1 = 1 then q₁ j₀ * p₂' p.2 else 0)]
    have hli4 : LinearIndependent F cols :=
      linearIndependent_four_block_vecs hj₀ hpli
    have hsub4 : Submodule.span F (Set.range cols) ≤
        Submodule.span F (Set.range fun t : S => u t.1) := by
      rw [Submodule.span_le]
      rintro w ⟨k, rfl⟩
      fin_cases k
      · have heq : cols (0 : Fin 4) = fun p => diagBlock X p (0, j₀) := by
          funext p; simp only [cols, diagBlock, hXeq, rankOneMat, Matrix.cons_val_zero]
          by_cases hp1 : p.1 = 0 <;> simp [hp1, mul_comm]
        change cols (0 : Fin 4) ∈ _
        rw [heq]; exact hcol_mem X hXker.1 hXker.2.1 hXker.2.2 (0, j₀)
      · have heq : cols (1 : Fin 4) = fun p => diagBlock X p (1, j₀) := by
          funext p; simp only [cols, diagBlock, hXeq, rankOneMat, Matrix.cons_val_one]
          by_cases hp1 : p.1 = 1 <;> simp [hp1, mul_comm]
        change cols (1 : Fin 4) ∈ _
        rw [heq]; exact hcol_mem X hXker.1 hXker.2.1 hXker.2.2 (1, j₀)
      · have heq : cols (2 : Fin 4) = fun p => diagBlock Y p (0, j₀) := by
          funext p; simp only [cols, diagBlock, hYeq', rankOneMat, Matrix.cons_val_two]
          by_cases hp1 : p.1 = 0 <;> simp [hp1, mul_comm]
        change cols (2 : Fin 4) ∈ _
        rw [heq]; exact hcol_mem Y hYker.1 hYker.2.1 hYker.2.2 (0, j₀)
      · have heq : cols (3 : Fin 4) = fun p => diagBlock Y p (1, j₀) := by
          funext p; simp only [cols, diagBlock, hYeq', rankOneMat, Matrix.cons_val_three]
          by_cases hp1 : p.1 = 1 <;> simp [hp1, mul_comm]
        change cols (3 : Fin 4) ∈ _
        rw [heq]; exact hcol_mem Y hYker.1 hYker.2.1 hYker.2.2 (1, j₀)
    have h4le3 : 4 ≤ 3 := by
      classical
      calc
        4 = Module.finrank F (Submodule.span F (Set.range cols)) := by
            rw [finrank_span_eq_card hli4, Fintype.card_fin]
        _ ≤ Module.finrank F (Submodule.span F (Set.range fun t : S => u t.1)) :=
            Submodule.finrank_mono hsub4
        _ ≤ (Set.range fun t : S => u t.1).toFinset.card := finrank_span_le_card _
        _ = (Finset.univ.image fun t : S => u t.1).card := by rw [Set.toFinset_range]
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = 3 := by rw [Finset.card_univ, Fintype.card_coe, hScard]
    omega

/-- Helper: three linearly independent rank-1 `2 × 2` matrices `p_i ⊗ q_i` over any field cannot
be pairwise compatible (`∀ i ≠ j, det2 (p i) (p j) = 0 ∨ det2 (q i) (q j) = 0`). -/
private theorem not_pairwise_compatible_three_rankOne {F : Type*} [Field F]
    (p q : Fin 3 → Fin 2 → F)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hli : LinearIndependent F (fun i : Fin 3 => rankOneMat (p i) (q i)))
    (hcompat : ∀ i j : Fin 3, i ≠ j → det2 (p i) (p j) = 0 ∨ det2 (q i) (q j) = 0) :
    False := by
  have hnot_all_p : ¬ (det2 (p 0) (p 1) = 0 ∧ det2 (p 0) (p 2) = 0) := by
    rintro ⟨h01, h02⟩
    obtain ⟨a, ha⟩ := exists_smul_of_det2_eq_zero (hp 0) h01
    obtain ⟨b, hb⟩ := exists_smul_of_det2_eq_zero (hp 0) h02
    -- All three matrices lie in the `2`-dimensional space `{p 0 ⊗ w : w ∈ F^2}`!
    let f : (Fin 2 → F) →ₗ[F] Matrix (Fin 2) (Fin 2) F :=
      { toFun := fun w => rankOneMat (p 0) w
        map_add' := fun w₁ w₂ => by ext i j; simp [rankOneMat, mul_add]
        map_smul' := fun c w => by ext i j; simp [rankOneMat]; ring }
    have hle : Submodule.span F (Set.range fun i : Fin 3 => rankOneMat (p i) (q i)) ≤
        LinearMap.range f := by
      rw [Submodule.span_le]
      rintro M ⟨i, rfl⟩
      fin_cases i
      · exact ⟨q 0, rfl⟩
      · refine ⟨a • q 1, ?_⟩
        ext r c
        have h1 : (⟨1, by decide⟩ : Fin 3) = (1 : Fin 3) := rfl
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, rankOneMat, h1, ha, Pi.smul_apply,
          smul_eq_mul]
        ring
      · refine ⟨b • q 2, ?_⟩
        ext r c
        have h2 : (⟨2, by decide⟩ : Fin 3) = (2 : Fin 3) := rfl
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, rankOneMat, h2, hb, Pi.smul_apply,
          smul_eq_mul]
        ring
    have h3le2 : 3 ≤ 2 := by
      calc
        3 = Module.finrank F (Submodule.span F (Set.range fun i : Fin 3 => rankOneMat (p i) (q i))) := by
            rw [finrank_span_eq_card hli, Fintype.card_fin]
        _ ≤ Module.finrank F (LinearMap.range f) := Submodule.finrank_mono hle
        _ ≤ Module.finrank F (Fin 2 → F) := LinearMap.finrank_range_le f
        _ = 2 := Module.finrank_fin_fun F
    omega
  have hnot_all_q : ¬ (det2 (q 0) (q 1) = 0 ∧ det2 (q 0) (q 2) = 0) := by
    rintro ⟨h01, h02⟩
    obtain ⟨a, ha⟩ := exists_smul_of_det2_eq_zero (hq 0) h01
    obtain ⟨b, hb⟩ := exists_smul_of_det2_eq_zero (hq 0) h02
    let f : (Fin 2 → F) →ₗ[F] Matrix (Fin 2) (Fin 2) F :=
      { toFun := fun w => rankOneMat w (q 0)
        map_add' := fun w₁ w₂ => by ext i j; simp [rankOneMat, add_mul]
        map_smul' := fun c w => by ext i j; simp [rankOneMat]; ring }
    have hle : Submodule.span F (Set.range fun i : Fin 3 => rankOneMat (p i) (q i)) ≤
        LinearMap.range f := by
      rw [Submodule.span_le]
      rintro M ⟨i, rfl⟩
      fin_cases i
      · exact ⟨p 0, rfl⟩
      · refine ⟨a • p 1, ?_⟩
        ext r c
        have h1 : (⟨1, by decide⟩ : Fin 3) = (1 : Fin 3) := rfl
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, rankOneMat, h1, ha, Pi.smul_apply,
          smul_eq_mul]
        ring
      · refine ⟨b • p 2, ?_⟩
        ext r c
        have h2 : (⟨2, by decide⟩ : Fin 3) = (2 : Fin 3) := rfl
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, rankOneMat, h2, hb, Pi.smul_apply,
          smul_eq_mul]
        ring
    have h3le2 : 3 ≤ 2 := by
      calc
        3 = Module.finrank F (Submodule.span F (Set.range fun i : Fin 3 => rankOneMat (p i) (q i))) := by
            rw [finrank_span_eq_card hli, Fintype.card_fin]
        _ ≤ Module.finrank F (LinearMap.range f) := Submodule.finrank_mono hle
        _ ≤ Module.finrank F (Fin 2 → F) := LinearMap.finrank_range_le f
        _ = 2 := Module.finrank_fin_fun F
    omega
  have hnot_both_01 : ¬ (det2 (p 0) (p 1) = 0 ∧ det2 (q 0) (q 1) = 0) := by
    rintro ⟨hp01, hq01⟩
    obtain ⟨a, ha⟩ := exists_smul_of_det2_eq_zero (hp 0) hp01
    obtain ⟨b, hb⟩ := exists_smul_of_det2_eq_zero (hq 0) hq01
    have hdep : (a * b) • rankOneMat (p 0) (q 0) + (-1 : F) • rankOneMat (p 1) (q 1) = 0 := by
      ext r c
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, rankOneMat, ha, hb,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [Fintype.linearIndependent_iff] at hli
    have h0 := hli ![a * b, -1, 0] (by simpa [Fin.sum_univ_three] using hdep) 1
    simp at h0
  rcases hcompat 0 1 (by decide) with hp01 | hq01
  · have hp02 : det2 (p 0) (p 2) ≠ 0 := fun h => hnot_all_p ⟨hp01, h⟩
    have hq02 : det2 (q 0) (q 2) = 0 := (hcompat 0 2 (by decide)).resolve_left hp02
    have hp12 : det2 (p 1) (p 2) ≠ 0 := fun h => hp02 (det2_trans_of_ne_zero (hp 1) hp01 h)
    have hq12 : det2 (q 1) (q 2) = 0 := (hcompat 1 2 (by decide)).resolve_left hp12
    have hq21 : det2 (q 2) (q 1) = 0 := by simp only [det2] at hq12 ⊢; linear_combination -hq12
    have hq01 : det2 (q 0) (q 1) = 0 := det2_trans_of_ne_zero (hq 2) hq02 hq21
    exact hnot_both_01 ⟨hp01, hq01⟩
  · have hq02 : det2 (q 0) (q 2) ≠ 0 := fun h => hnot_all_q ⟨hq01, h⟩
    have hp02 : det2 (p 0) (p 2) = 0 := (hcompat 0 2 (by decide)).resolve_right hq02
    have hq12 : det2 (q 1) (q 2) ≠ 0 := fun h => hq02 (det2_trans_of_ne_zero (hq 1) hq01 h)
    have hp12 : det2 (p 1) (p 2) = 0 := (hcompat 1 2 (by decide)).resolve_right hq12
    have hp21 : det2 (p 2) (p 1) = 0 := by simp only [det2] at hp12 ⊢; linear_combination -hp12
    have hp01 : det2 (p 0) (p 1) = 0 := det2_trans_of_ne_zero (hp 2) hp02 hp21
    exact hnot_both_01 ⟨hp01, hq01⟩

/-- **Hopcroft–Kerr (1971) / Winograd (1971) Rank-6 Impossibility (`hk71_no_rank_six_decomp`):**
Over EVERY field `F` (zero characteristic or field-size assumptions), `2 × 2` matrix
multiplication admits NO rank-`6` bilinear decomposition. -/
theorem hk71_no_rank_six_decomp (F : Type*) [Field F] :
    ¬ HasBilinearDecomp (matMulTensor F 2 2 2) 6 := by
  intro h6
  obtain ⟨U, u, v, hdecomp⟩ := diagBlock_decomp_of_hasBilinearDecomp h6
  -- Step 1: `{U t : t ∈ Fin 6}` spans all of `M_2(F)`.
  have hspanU : Submodule.span F (Set.range U) = ⊤ := by
    by_contra hne
    -- Pick a nonzero linear functional on `M_2(F)` vanishing on `span (range U)` via `frob2`.
    let evalU : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 6 → F) :=
      { toFun := fun A t => frob2 (U t) A
        map_add' := fun A B => by funext t; exact frob2_add_right _ A B
        map_smul' := fun c A => by funext t; exact frob2_smul_right c _ A }
    have hinj : LinearMap.ker evalU = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro A hA
      rw [LinearMap.mem_ker] at hA
      apply eq_zero_of_diagBlock_eq_zero
      ext p q
      rw [hdecomp A p q]
      refine Finset.sum_eq_zero fun t _ => ?_
      have ht : frob2 (U t) A = 0 := congrFun hA t
      simp [ht]
    -- The `6 × 4` matrix `M t p = U t p.1 p.2` has full column rank `4`, hence row rank `4`.
    have hdimU : Module.finrank F (Submodule.span F (Set.range U)) = 4 := by
      let M : Matrix (Fin 6) (Fin 2 × Fin 2) F := Matrix.of fun t p => U t p.1 p.2
      have hMinj : Function.Injective M.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        rw [LinearMap.mem_ker] at hx
        let A : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j => x (i, j)
        have hAker : A ∈ LinearMap.ker evalU := by
          rw [LinearMap.mem_ker]
          funext t
          have ht := congrFun hx t
          rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at ht
          simpa [evalU, frob2, M, A] using ht
        rw [hinj, Submodule.mem_bot] at hAker
        funext p
        exact congrFun (congrFun hAker p.1) p.2
      have hMrank : M.rank = 4 := by
        rw [Matrix.rank, LinearMap.finrank_range_of_inj hMinj]
        rw [Module.finrank_fintype_fun_eq_card]
        decide
      have hMTrank : Mᵀ.rank = 4 := by rw [Matrix.rank_transpose, hMrank]
      let eMat : (Fin 2 × Fin 2 → F) ≃ₗ[F] Matrix (Fin 2) (Fin 2) F :=
        { toFun := fun x => Matrix.of fun i j => x (i, j)
          invFun := fun A p => A p.1 p.2
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hImg : (LinearMap.range Mᵀ.mulVecLin).map eMat.toLinearMap =
          Submodule.span F (Set.range U) := by
        apply le_antisymm
        · rintro A ⟨x, ⟨c, rfl⟩, rfl⟩
          have hEq : eMat (Mᵀ.mulVecLin c) = ∑ t : Fin 6, c t • U t := by
            ext i j
            change (Mᵀ.mulVecLin c) (i, j) = (∑ t : Fin 6, c t • U t) i j
            rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
            exact mul_comm _ _
          change eMat (Mᵀ.mulVecLin c) ∈ Submodule.span F (Set.range U)
          rw [hEq]
          exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
        · rw [Submodule.span_le]
          rintro A ⟨t, rfl⟩
          refine ⟨Mᵀ.mulVecLin (stdBasisVec t), ⟨stdBasisVec t, rfl⟩, ?_⟩
          ext i j
          change (Mᵀ.mulVecLin (stdBasisVec t)) (i, j) = U t i j
          rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single t]
          · simp [M, stdBasisVec]
          · intro t' _ hne'; simp [stdBasisVec, hne']
          · intro hmem; exact absurd (Finset.mem_univ t) hmem
      rw [← hImg, LinearEquiv.finrank_map_eq, ← Matrix.rank, hMTrank]
    have htop : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
      rw [Module.finrank_matrix, Fintype.card_fin]
      norm_num
    exact hne (Submodule.eq_top_of_finrank_eq (hdimU.trans htop.symm))
  -- Step 2: Extract a `4`-element basis `{U (b 0), …, U (b 3)}` from `{U t : t ∈ Fin 6}`.
  classical
  obtain ⟨s, hsSub, hsSpan, hsLi⟩ := exists_linearIndependent F (Set.range U)
  rw [hspanU] at hsSpan
  have hsFin : s.Finite := Set.Finite.subset (Set.finite_range U) hsSub
  have : Fintype s := hsFin.fintype
  let bS : Module.Basis s F (Matrix (Fin 2) (Fin 2) F) :=
    Module.Basis.mk hsLi (by rw [Subtype.range_coe, hsSpan])
  have hScard : Fintype.card s = 4 := by
    have hcard := Module.finrank_eq_card_basis bS
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at hcard
    omega
  let e4 : Fin 4 ≃ s := (Fintype.equivFinOfCardEq hScard).symm
  have hb_ex : ∀ i : Fin 4, ∃ t : Fin 6, U t = (e4 i).1 := fun i => hsSub (e4 i).2
  choose b hb using hb_ex
  have hb_li : LinearIndependent F (fun i : Fin 4 => U (b i)) := by
    have hcomp : (fun i : Fin 4 => U (b i)) = (fun x : s => (x : Matrix (Fin 2) (Fin 2) F)) ∘ e4 := by
      funext i; exact hb i
    rw [hcomp]
    exact hsLi.comp e4 e4.injective
  have hb_inj : Function.Injective b := by
    intro i j hij
    have hEq : U (b i) = U (b j) := congrArg U hij
    exact hb_li.injective hEq
  -- Step 3: Pick an outside index `t₅ : Fin 6` not in `range b`.
  have hne_out : (Finset.univ \ Finset.univ.image b).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (Finset.univ.image b).card ≤ 4 :=
      le_trans Finset.card_image_le (by simp)
    have h2 : (Finset.univ \ Finset.univ.image b).card + (Finset.univ.image b).card = 6 := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
      simp
    omega
  obtain ⟨t₅, ht₅⟩ := hne_out
  have ht₅_ne : ∀ i : Fin 4, t₅ ≠ b i := by
    intro i heq
    have hmem : t₅ ∈ Finset.univ.image b :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩
    exact (Finset.mem_sdiff.mp ht₅).2 hmem
  -- Step 4: Construct the dual basis `A : Fin 4 → M_2(F)` via the invertible `4 × 4` matrix `Psq`.
  let eProd : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  let Psq : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => U (b i) (eProd j).1 (eProd j).2
  have hPsq_det : IsUnit Psq.det := by
    have hinjSq : Function.Injective Psqᵀ.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      rw [Fintype.linearIndependent_iff] at hb_li
      funext i
      apply hb_li c _ i
      ext r col
      have hrc := congrFun hc (eProd.symm (r, col))
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hrc
      rw [Matrix.sum_apply]
      calc
        ∑ j : Fin 4, (c j • U (b j)) r col = ∑ j : Fin 4, Psqᵀ (eProd.symm (r, col)) j * c j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Psq, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
            Equiv.apply_symm_apply]
          exact mul_comm _ _
        _ = 0 := hrc
    have hsurjSq : Function.Surjective Psqᵀ.mulVecLin :=
      LinearMap.surjective_of_injective hinjSq
    let eLin := LinearEquiv.ofBijective Psqᵀ.mulVecLin ⟨hinjSq, hsurjSq⟩
    have hdetT : IsUnit Psqᵀ.det := by
      let invM : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => eLin.symm (stdBasisVec j) i
      have hmul : Psqᵀ * invM = 1 := by
        ext i j
        have hj := congrFun (eLin.apply_symm_apply (stdBasisVec j)) i
        change (Psqᵀ.mulVec (eLin.symm (stdBasisVec j))) i = stdBasisVec j i at hj
        rw [Matrix.mul_apply, Matrix.one_apply]
        simpa only [invM, Matrix.of_apply, Matrix.mulVec, dotProduct, stdBasisVec] using hj
      have hdet1 : Psqᵀ.det * invM.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
      exact ⟨⟨Psqᵀ.det, invM.det, hdet1, by rw [mul_comm]; exact hdet1⟩, rfl⟩
    rwa [Matrix.det_transpose] at hdetT
  let Qsq : Matrix (Fin 4) (Fin 4) F := Psq⁻¹
  have hPQ : Psq * Qsq = 1 := Matrix.mul_nonsing_inv Psq hPsq_det
  have hQP : Qsq * Psq = 1 := Matrix.nonsing_inv_mul Psq hPsq_det
  let A : Fin 4 → Matrix (Fin 2) (Fin 2) F := fun j r col => Qsq (eProd.symm (r, col)) j
  have hdual : ∀ i j : Fin 4, frob2 (U (b i)) (A j) = if i = j then 1 else 0 := by
    intro i j
    have hij := congrFun (congrFun hPQ i) j
    simp only [Matrix.mul_apply, Matrix.one_apply, Psq, Matrix.of_apply] at hij
    rw [← hij]
    simp only [frob2, A]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eProd]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hA_li : LinearIndependent F A := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : frob2 (U (b i)) (∑ j : Fin 4, g j • A j) = 0 := by rw [hg]; simp [frob2]
    rw [frob2_sum_right] at hi
    rw [Finset.sum_eq_single i] at hi
    · rw [frob2_smul_right, hdual i i] at hi
      simpa only [↓reduceIte, mul_one] using hi
    · intro j _ hne
      rw [frob2_smul_right, hdual i j]
      simp only [hne.symm, ↓reduceIte, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  -- Step 5: Every `A j` is nonzero and singular, hence rank-1 (`A j = p j ⊗ q j`).
  have hA_ne : ∀ j : Fin 4, A j ≠ 0 := fun j h0 => by
    have := hdual j j
    rw [h0] at this
    simp [frob2] at this
  have hA_det : ∀ j : Fin 4, (A j).det = 0 := by
    intro j
    -- Pick the three indices in `Fin 4` different from `j`.
    fin_cases j
    · exact det_eq_zero_of_three_vanish U u v hdecomp (t₁ := b 1) (t₂ := b 2) (t₃ := b 3)
        (hb_inj.ne (by decide)) (hb_inj.ne (by decide)) (hb_inj.ne (by decide))
        (by simpa using hdual 1 0) (by simpa using hdual 2 0) (by simpa using hdual 3 0)
    · exact det_eq_zero_of_three_vanish U u v hdecomp (t₁ := b 0) (t₂ := b 2) (t₃ := b 3)
        (hb_inj.ne (by decide)) (hb_inj.ne (by decide)) (hb_inj.ne (by decide))
        (by simpa using hdual 0 1) (by simpa using hdual 2 1) (by simpa using hdual 3 1)
    · exact det_eq_zero_of_three_vanish U u v hdecomp (t₁ := b 0) (t₂ := b 1) (t₃ := b 3)
        (hb_inj.ne (by decide)) (hb_inj.ne (by decide)) (hb_inj.ne (by decide))
        (by simpa using hdual 0 2) (by simpa using hdual 1 2) (by simpa using hdual 3 2)
    · exact det_eq_zero_of_three_vanish U u v hdecomp (t₁ := b 0) (t₂ := b 1) (t₃ := b 2)
        (hb_inj.ne (by decide)) (hb_inj.ne (by decide)) (hb_inj.ne (by decide))
        (by simpa using hdual 0 3) (by simpa using hdual 1 3) (by simpa using hdual 2 3)
  have hA_rank1 : ∀ j : Fin 4, ∃ p q : Fin 2 → F, p ≠ 0 ∧ q ≠ 0 ∧ A j = rankOneMat p q :=
    fun j => exists_rankOneMat_of_det_eq_zero (hA_ne j) (hA_det j)
  choose p q hp hq hAeq using hA_rank1
  -- Step 6: Expand `U t₅ = ∑ j : Fin 4, c j • U (b j)` where `c j = frob2 (U t₅) (A j)`.
  let c : Fin 4 → F := fun j => frob2 (U t₅) (A j)
  have hUt5_exp : U t₅ = ∑ j : Fin 4, c j • U (b j) := by
    ext r col
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, c, frob2, A]
    have hsum1 : ∑ j : Fin 4, (∑ i₁ : Fin 2, ∑ i₂ : Fin 2,
          U t₅ i₁ i₂ * Qsq (eProd.symm (i₁, i₂)) j) * U (b j) r col =
        ∑ k : Fin 4, U t₅ (eProd k).1 (eProd k).2 * (Qsq * Psq) k (eProd.symm (r, col)) := by
      calc
        ∑ j : Fin 4, (∑ i₁ : Fin 2, ∑ i₂ : Fin 2,
              U t₅ i₁ i₂ * Qsq (eProd.symm (i₁, i₂)) j) * U (b j) r col
            = ∑ j : Fin 4, (∑ k : Fin 4, U t₅ (eProd k).1 (eProd k).2 * Qsq k j) *
                Psq j (eProd.symm (r, col)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              · rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eProd]
                refine Finset.sum_congr rfl fun k _ => by simp
              · simp [Psq]
        _ = ∑ j : Fin 4, ∑ k : Fin 4,
              U t₅ (eProd k).1 (eProd k).2 * (Qsq k j * Psq j (eProd.symm (r, col))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin 4, ∑ j : Fin 4,
              U t₅ (eProd k).1 (eProd k).2 * (Qsq k j * Psq j (eProd.symm (r, col))) :=
              Finset.sum_comm
        _ = ∑ k : Fin 4, U t₅ (eProd k).1 (eProd k).2 * (Qsq * Psq) k (eProd.symm (r, col)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum, Matrix.mul_apply]
    rw [hsum1, hQP]
    rw [Finset.sum_eq_single (eProd.symm (r, col))]
    · simp
    · intro k _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  -- Step 7: Show at least `3` of `c 0, c 1, c 2, c 3` are nonzero (via `linearIndependent_triple_of_rank_six`).
  have hsupport3 : 3 ≤ (Finset.univ.filter fun j : Fin 4 => c j ≠ 0).card := by
    by_contra hlt
    push Not at hlt
    have hle2 : (Finset.univ.filter fun j : Fin 4 => c j ≠ 0).card ≤ 2 := by omega
    obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hle2 (by simp)
    obtain ⟨i₁, i₂, hi12, rfl⟩ := Finset.card_eq_two.mp hTcard
    have hzero : ∀ j : Fin 4, j ≠ i₁ → j ≠ i₂ → c j = 0 := by
      intro j h1 h2
      by_contra hne
      have hmem : j ∈ ({i₁, i₂} : Finset (Fin 4)) := hST (by simp [hne])
      simp [h1, h2] at hmem
    have hUeq : U t₅ = c i₁ • U (b i₁) + c i₂ • U (b i₂) := by
      rw [hUt5_exp]
      rw [← Finset.sum_subset (s₁ := {i₁, i₂}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hi12]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hzero j hj.1 hj.2]
    have hli3 := linearIndependent_triple_of_rank_six U u v hdecomp
      (ht₅_ne i₁) (ht₅_ne i₂) (hb_inj.ne hi12)
    rw [Fintype.linearIndependent_iff] at hli3
    have hrel : ∑ k : Fin 3, (![(-1 : F), c i₁, c i₂] k) • (![U t₅, U (b i₁), U (b i₂)] k) = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_smul, one_smul, hUeq]
      abel
    have hcontra := hli3 ![(-1 : F), c i₁, c i₂] hrel 0
    simp at hcontra
  -- Step 8: Extract three distinct indices `idx : Fin 3 → Fin 4` with `c (idx k) ≠ 0` and apply
  -- pairwise compatibility to reach a contradiction!
  have hex3 : ∃ idx : Fin 3 → Fin 4, Function.Injective idx ∧ ∀ k : Fin 3, c (idx k) ≠ 0 := by
    let S3 := Finset.univ.filter fun j : Fin 4 => c j ≠ 0
    have hcard3 : 3 ≤ S3.card := hsupport3
    obtain ⟨T3, hT3sub, hT3card⟩ := Finset.exists_subset_card_eq hcard3
    let e3 : Fin 3 ≃ T3 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT3card])).symm
    refine ⟨fun k => (e3 k).1, fun k₁ k₂ h => e3.injective (Subtype.ext h), fun k => ?_⟩
    exact (Finset.mem_filter.mp (hT3sub (e3 k).2)).2
  obtain ⟨idx, hidx_inj, hidx_nz⟩ := hex3
  have hli_sub : LinearIndependent F (fun k : Fin 3 => rankOneMat (p (idx k)) (q (idx k))) := by
    have hEq : (fun k : Fin 3 => rankOneMat (p (idx k)) (q (idx k))) = A ∘ idx := by
      funext k; exact (hAeq (idx k)).symm
    rw [hEq]
    exact hA_li.comp idx hidx_inj
  have hcompat : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ →
      det2 (p (idx k₁)) (p (idx k₂)) = 0 ∨ det2 (q (idx k₁)) (q (idx k₂)) = 0 := by
    intro k₁ k₂ hk12
    have hne : idx k₁ ≠ idx k₂ := hidx_inj.ne hk12
    -- Find the two remaining indices `r₁, r₂ : Fin 4` outside `{idx k₁, idx k₂}`.
    have hex_rem : ∃ r₁ r₂ : Fin 4, r₁ ≠ r₂ ∧ r₁ ≠ idx k₁ ∧ r₁ ≠ idx k₂ ∧
        r₂ ≠ idx k₁ ∧ r₂ ≠ idx k₂ := by
      let rem := Finset.univ \ ({idx k₁, idx k₂} : Finset (Fin 4))
      have hcard2 : rem.card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hne]
      obtain ⟨r₁, r₂, hr12, hrem⟩ := Finset.card_eq_two.mp hcard2
      have hm1 : r₁ ∈ rem := by rw [hrem]; simp
      have hm2 : r₂ ∈ rem := by rw [hrem]; simp
      simp only [rem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hm1 hm2
      exact ⟨r₁, r₂, hr12, hm1.1, hm1.2, hm2.1, hm2.2⟩
    obtain ⟨r₁, r₂, hr12, hr1a, hr1b, hr2a, hr2b⟩ := hex_rem
    let X : Matrix (Fin 2) (Fin 2) F := c (idx k₂) • A (idx k₁) + (-c (idx k₁)) • A (idx k₂)
    have hX_r1 : frob2 (U (b r₁)) X = 0 := by
      simp only [X, frob2_add_right, frob2_smul_right, hdual r₁ (idx k₁), hdual r₁ (idx k₂),
        hr1a, hr1b, ↓reduceIte, mul_zero, add_zero]
    have hX_r2 : frob2 (U (b r₂)) X = 0 := by
      simp only [X, frob2_add_right, frob2_smul_right, hdual r₂ (idx k₁), hdual r₂ (idx k₂),
        hr2a, hr2b, ↓reduceIte, mul_zero, add_zero]
    have hX_t5 : frob2 (U t₅) X = 0 := by
      simp only [X, frob2_add_right, frob2_smul_right]
      change c (idx k₂) * c (idx k₁) + -c (idx k₁) * c (idx k₂) = 0
      ring
    have hXdet : X.det = 0 := det_eq_zero_of_three_vanish U u v hdecomp
      (hb_inj.ne hr12) (ht₅_ne r₁).symm (ht₅_ne r₂).symm hX_r1 hX_r2 hX_t5
    have hdetF : X.det = c (idx k₂) * (-c (idx k₁)) *
        det2 (p (idx k₁)) (p (idx k₂)) * det2 (q (idx k₁)) (q (idx k₂)) := by
      simpa [X, hAeq (idx k₁), hAeq (idx k₂)] using
        det_add_smul_rankOneMat (c (idx k₂)) (-c (idx k₁))
          (p (idx k₁)) (q (idx k₁)) (p (idx k₂)) (q (idx k₂))
    rw [hdetF] at hXdet
    have hc12 : c (idx k₂) * (-c (idx k₁)) ≠ 0 :=
      mul_ne_zero (hidx_nz k₂) (neg_ne_zero.mpr (hidx_nz k₁))
    have hprod0 : det2 (p (idx k₁)) (p (idx k₂)) * det2 (q (idx k₁)) (q (idx k₂)) = 0 := by
      rw [mul_assoc] at hXdet
      exact (mul_eq_zero.mp hXdet).resolve_left hc12
    exact mul_eq_zero.mp hprod0
  exact not_pairwise_compatible_three_rankOne (fun k => p (idx k)) (fun k => q (idx k))
    (fun k => hp (idx k)) (fun k => hq (idx k)) hli_sub hcompat

/-- **Hopcroft–Kerr (1971) / Winograd (1971) Flagship Lower Bound (`hk71_two_by_two_rank_ge_seven`):**
Over EVERY field `F` (zero characteristic or field-size assumptions),
`7 ≤ bilinearRank (matMulTensor F 2 2 2)`. -/
theorem hk71_two_by_two_rank_ge_seven (F : Type*) [Field F] :
    7 ≤ bilinearRank (matMulTensor F 2 2 2) := by
  by_contra hlt
  push Not at hlt
  have hle6 : bilinearRank (matMulTensor F 2 2 2) ≤ 6 := by omega
  exact hk71_no_rank_six_decomp F ((bilinearRank_le_iff _).mp hle6)

/-- **Hopcroft–Kerr (1971) & Strassen (1969) Exact Rank-7 Theorem
(`hk71_strassen69_two_by_two_exact_rank`):**
Over EVERY field `F` (including `ZMod 2`, `ℚ`, `ℝ`, `ℂ`, and all finite fields), the exact
bilinear tensor rank of `2 × 2` matrix multiplication is **`7`**:
`bilinearRank (matMulTensor F 2 2 2) = 7`. -/
theorem hk71_strassen69_two_by_two_exact_rank (F : Type*) [Field F] :
    bilinearRank (matMulTensor F 2 2 2) = 7 :=
  le_antisymm (strassen69_two_by_two_rank_le_seven F) (hk71_two_by_two_rank_ge_seven F)

/-! ## Section 3: General `k`-Step Substitution & Rectangular `⟨2, 2, n⟩` / `⟨m, k, n⟩` Bounds -/

/-- Helper: reindexing rows of a matrix family by a bijection `e : Fin m' ≃ Fin m` preserves
`HasMatrixFamilyRank`. -/
private theorem hasMatrixFamilyRank_reindexRows {F : Type*} [CommSemiring F] {s m m' n r : Nat}
    {S : Fin s → Matrix (Fin m) (Fin n) F} (e : Fin m' ≃ Fin m)
    (h : HasMatrixFamilyRank S r) :
    HasMatrixFamilyRank (fun l => Matrix.of fun i j => S l (e i) j) r := by
  rw [hasMatrixFamilyRank_iff] at h ⊢
  obtain ⟨u, v, c, hc⟩ := h
  refine ⟨fun t i => u t (e i), v, c, fun l => ?_⟩
  ext i j
  have hij := congrFun (congrFun (hc l) (e i)) j
  simpa [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat] using hij

/-- Iterative `d`-row substitution along `d` rows that vanish on all columns outside `colMask`
while each row `i` carries a unique pivot `(slice i, pivotCol)` equal to `1` (`0` on other rows). -/
private theorem row_substitution_iter {F : Type*} [Field F] {s n cols : Nat} :
    ∀ (d : Nat) (S : Fin s → Matrix (Fin (d + n)) (Fin cols) F) (r : Nat),
      HasMatrixFamilyRank S r →
      (∀ t : Fin d, ∃ (l : Fin s) (j : Fin cols),
        S l (Fin.castAdd n t) j ≠ 0 ∧ ∀ t' : Fin d, t'.val < t.val → S l (Fin.castAdd n t') j = 0) →
      d ≤ r ∧
        ∃ (D : Matrix (Fin n) (Fin d) F),
          HasMatrixFamilyRank
            (fun l => Matrix.of fun (i : Fin n) (j : Fin cols) =>
              S l (Fin.natAdd d i) j - ∑ t : Fin d, D i t * S l (Fin.castAdd n t) j)
            (r - d)
  | 0, S, r, hrank, _ => by
    refine ⟨Nat.zero_le r, 0, ?_⟩
    have hEq : (fun l => Matrix.of fun (i : Fin n) (j : Fin cols) =>
        S l (Fin.natAdd 0 i) j - ∑ t : Fin 0, (0 : Matrix (Fin n) (Fin 0) F) i t *
          S l (Fin.castAdd n t) j) =
        (fun l => Matrix.of fun (i : Fin n) (j : Fin cols) => S l (finCongr (Nat.zero_add n).symm i) j) := by
      funext l; ext i j
      simp only [Matrix.of_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      congr 1
      exact Fin.ext (by simp)
    rw [Nat.sub_zero, hEq]
    exact hasMatrixFamilyRank_reindexRows (finCongr (Nat.zero_add n).symm) hrank
  | d + 1, S, r, hrank, hpivot => by
    -- Eliminate row `0` via `row_substitution_drop` using `hpivot 0`.
    obtain ⟨l₀, j₀, hnz0, _⟩ := hpivot 0
    have hrow0 : ∃ (l : Fin s) (j : Fin cols), S l 0 j ≠ 0 := by
      refine ⟨l₀, j₀, ?_⟩
      have h0 : Fin.castAdd n (0 : Fin (d + 1)) = (0 : Fin (d + 1 + n)) := Fin.ext rfl
      rw [← h0]; exact hnz0
    -- Reindex `Fin (d + 1 + n)` as `Fin ((d + n) + 1)` with `0 ↦ 0` and `i.succ ↦ i.succ`.
    let eShift : Fin ((d + n) + 1) ≃ Fin (d + 1 + n) := finCongr (by omega)
    have hrank' : HasMatrixFamilyRank (fun l => Matrix.of fun i j => S l (eShift i) j) r :=
      hasMatrixFamilyRank_reindexRows eShift hrank
    have hrow0' : ∃ (l : Fin s) (j : Fin cols),
        (Matrix.of fun i j => S l (eShift i) j) 0 j ≠ 0 := by
      rcases hrow0 with ⟨l, j, hlj⟩
      refine ⟨l, j, ?_⟩
      have h0 : eShift 0 = 0 := Fin.ext rfl
      simpa [h0] using hlj
    obtain ⟨hr1, d₀, hdrop⟩ := row_substitution_drop _ hrank' hrow0'
    let S₁ : Fin s → Matrix (Fin (d + n)) (Fin cols) F := fun l =>
      Matrix.of fun i j => S l (eShift i.succ) j - d₀ i * S l (eShift 0) j
    have hpivot₁ : ∀ t : Fin d, ∃ (l : Fin s) (j : Fin cols),
        S₁ l (Fin.castAdd n t) j ≠ 0 ∧
        ∀ t' : Fin d, t'.val < t.val → S₁ l (Fin.castAdd n t') j = 0 := by
      intro t
      obtain ⟨l, j, hnz, hprev⟩ := hpivot t.succ
      have hprev0 : S l (eShift 0) j = 0 := by
        have h0 : eShift 0 = Fin.castAdd n (0 : Fin (d + 1)) := Fin.ext rfl
        rw [h0]
        exact hprev 0 (Nat.succ_pos t.val)
      have hidx : eShift (Fin.castAdd n t).succ = Fin.castAdd n t.succ := Fin.ext (by simp [eShift])
      refine ⟨l, j, ?_, fun t' ht' => ?_⟩
      · simp only [S₁, Matrix.of_apply, hidx, hprev0, mul_zero, sub_zero]
        exact hnz
      · have hidx' : eShift (Fin.castAdd n t').succ = Fin.castAdd n t'.succ :=
          Fin.ext (by simp [eShift])
        simp only [S₁, Matrix.of_apply, hidx', hprev0, mul_zero, sub_zero]
        exact hprev t'.succ (Nat.succ_lt_succ ht')
    obtain ⟨hrd, D₁, hrec⟩ := row_substitution_iter d S₁ (r - 1) hdrop hpivot₁
    refine ⟨by omega, Matrix.of fun i t =>
        Fin.cases (d₀ (Fin.natAdd d i) - ∑ u : Fin d, D₁ i u * d₀ (Fin.castAdd n u))
          (fun u => D₁ i u) t, ?_⟩
    have hsub : r - 1 - d = r - (d + 1) := by omega
    rw [← hsub]
    have hEq :
        (fun l => Matrix.of fun (i : Fin n) (j : Fin cols) =>
          S l (Fin.natAdd (d + 1) i) j -
            ∑ t : Fin (d + 1),
              (Matrix.of fun i' t' =>
                Fin.cases (d₀ (Fin.natAdd d i') - ∑ u : Fin d, D₁ i' u * d₀ (Fin.castAdd n u))
                  (fun u => D₁ i' u) t') i t *
                S l (Fin.castAdd n t) j) =
        (fun l => Matrix.of fun (i : Fin n) (j : Fin cols) =>
          S₁ l (Fin.natAdd d i) j - ∑ t : Fin d, D₁ i t * S₁ l (Fin.castAdd n t) j) := by
      funext l; ext i j
      simp only [Matrix.of_apply, S₁, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
      have h0 : eShift 0 = Fin.castAdd n (0 : Fin (d + 1)) := Fin.ext rfl
      have hnat : eShift (Fin.natAdd d i).succ = Fin.natAdd (d + 1) i :=
        Fin.ext (by simp [eShift]; omega)
      have hcast : ∀ u : Fin d, eShift (Fin.castAdd n u).succ = Fin.castAdd n u.succ :=
        fun u => Fin.ext (by simp [eShift])
      rw [h0, hnat]
      simp_rw [hcast, mul_sub]
      rw [Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
      have hmul : ∑ u : Fin d, D₁ i u * (d₀ (Fin.castAdd n u) * S l (Fin.castAdd n 0) j) =
          ∑ u : Fin d, D₁ i u * d₀ (Fin.castAdd n u) * S l (Fin.castAdd n 0) j :=
        Finset.sum_congr rfl fun u _ => by ring
      rw [hmul]
      ring
    rw [hEq]
    exact hrec

/-- **General `k`-Step Substitution Lower Bound (`matMulTensor_step_right`):**
Over EVERY field `F` and for all `m ≥ 1, k, n`:
`bilinearRank (matMulTensor F m k n) + k ≤ bilinearRank (matMulTensor F m k (n + 1))`. -/
theorem matMulTensor_step_right (F : Type*) [Field F] {m k n : Nat} (hm : 1 ≤ m) :
    bilinearRank (matMulTensor F m k n) + k ≤ bilinearRank (matMulTensor F m k (n + 1)) := by
  set r := bilinearRank (matMulTensor F m k (n + 1))
  have hr : HasMatrixFamilyRank (leftSlice (matMulTensor F m k (n + 1))) r :=
    hasBilinearDecomp_bilinearRank (matMulTensor F m k (n + 1))
  have hkn : k * (n + 1) = k + k * n := by ring
  let eRows : Fin (k + k * n) ≃ Fin (k * (n + 1)) :=
    { toFun := fun idx =>
        if h : idx.val < k then finProdFinEquiv (⟨idx.val, h⟩, Fin.last n)
        else
          let p := finProdFinEquiv.symm (⟨idx.val - k, by omega⟩ : Fin (k * n))
          finProdFinEquiv (p.1, p.2.castSucc)
      invFun := fun idxB =>
        let p := finProdFinEquiv.symm idxB
        if h : p.2.val < n then ⟨k + (finProdFinEquiv (p.1, ⟨p.2.val, h⟩)).val, by
          have := (finProdFinEquiv (p.1, ⟨p.2.val, h⟩)).isLt; omega⟩
        else ⟨p.1.val, by have := p.1.isLt; omega⟩
      left_inv := fun idx => by
        by_cases h : idx.val < k
        · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply, Fin.val_last, lt_self_iff_false]
        · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply, Fin.val_castSucc, Fin.is_lt,
            Fin.eta, Prod.mk.eta, Equiv.apply_symm_apply]
          exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
      right_inv := fun idxB => by
        set p := finProdFinEquiv.symm idxB with hp
        by_cases h : p.2.val < n
        · have hge : ¬ (k + (finProdFinEquiv (p.1, (⟨p.2.val, h⟩ : Fin n))).val < k) := by omega
          simp only [← hp, h, ↓reduceDIte, hge]
          have hsub : (⟨k + (finProdFinEquiv (p.1, (⟨p.2.val, h⟩ : Fin n))).val - k, by
              have := (finProdFinEquiv (p.1, (⟨p.2.val, h⟩ : Fin n))).isLt
              rw [Nat.add_sub_cancel_left]; exact this⟩ : Fin (k * n)) =
              finProdFinEquiv (p.1, ⟨p.2.val, h⟩) := Fin.ext (Nat.add_sub_cancel_left _ _)
          rw [hsub, Equiv.symm_apply_apply]
          have hpair : (p.1, (⟨p.2.val, h⟩ : Fin n).castSucc) = p := Prod.ext rfl (Fin.ext rfl)
          rw [hpair, hp]
          exact finProdFinEquiv.apply_symm_apply idxB
        · have hlt : p.1.val < k := p.1.isLt
          have hlast : Fin.last n = p.2 := Fin.ext (by have := p.2.isLt; simp; omega)
          simp only [← hp, h, ↓reduceDIte, hlt, Fin.eta, hlast]
          rw [hp]
          exact finProdFinEquiv.apply_symm_apply idxB }
  let S := fun l => Matrix.of fun i j => leftSlice (matMulTensor F m k (n + 1)) l (eRows i) j
  have hSrank : HasMatrixFamilyRank S r := hasMatrixFamilyRank_reindexRows eRows hr
  have hpivot : ∀ t : Fin k, ∃ (l : Fin (m * k)) (j : Fin (m * (n + 1))),
      S l (Fin.castAdd (k * n) t) j ≠ 0 ∧
      ∀ t' : Fin k, t'.val < t.val → S l (Fin.castAdd (k * n) t') j = 0 := by
    intro t
    let i₀ : Fin m := ⟨0, hm⟩
    refine ⟨finProdFinEquiv (i₀, t), finProdFinEquiv (i₀, Fin.last n), ?_, fun t' ht' => ?_⟩
    · have hrow : eRows (Fin.castAdd (k * n) t) = finProdFinEquiv (t, Fin.last n) := by
        simp [eRows, Fin.val_castAdd, t.isLt]
      dsimp only [S, Matrix.of_apply, leftSlice, matMulTensor]
      rw [hrow, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp
    · have hrow : eRows (Fin.castAdd (k * n) t') = finProdFinEquiv (t', Fin.last n) := by
        simp [eRows, Fin.val_castAdd, t'.isLt]
      have hne : t ≠ t' := fun heq => by rw [heq] at ht'; exact lt_irrefl _ ht'
      dsimp only [S, Matrix.of_apply, leftSlice, matMulTensor]
      rw [hrow, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [hne]
  obtain ⟨hkr, D, hdrop⟩ := row_substitution_iter k S r hSrank hpivot
  let R : Matrix (Fin (m * (n + 1))) (Fin (m * n)) F := fun idxC idxC' =>
    let p' := finProdFinEquiv.symm idxC'
    if idxC = finProdFinEquiv (p'.1, p'.2.castSucc) then 1 else 0
  have hproj := hdrop.mul_left_right (1 : Matrix (Fin (k * n)) (Fin (k * n)) F) R
  have hEq :
      (fun l => (1 : Matrix (Fin (k * n)) (Fin (k * n)) F) *
        (Matrix.of fun (i : Fin (k * n)) (j : Fin (m * (n + 1))) =>
          S l (Fin.natAdd k i) j - ∑ t : Fin k, D i t * S l (Fin.castAdd (k * n) t) j) * R) =
      leftSlice (matMulTensor F m k n) := by
    funext l; ext idxB idxC'
    rw [Matrix.one_mul, Matrix.mul_apply]
    set pC := finProdFinEquiv.symm idxC' with hpC
    have hsumR : (∑ x : Fin (m * (n + 1)),
        (Matrix.of fun (i : Fin (k * n)) (j : Fin (m * (n + 1))) =>
          S l (Fin.natAdd k i) j - ∑ t : Fin k, D i t * S l (Fin.castAdd (k * n) t) j) idxB x *
          R x idxC') =
        S l (Fin.natAdd k idxB) (finProdFinEquiv (pC.1, pC.2.castSucc)) -
          ∑ t : Fin k, D idxB t *
            S l (Fin.castAdd (k * n) t) (finProdFinEquiv (pC.1, pC.2.castSucc)) := by
      simp only [R, ← hpC, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.of_apply]
    rw [hsumR]
    have hkill : ∀ t : Fin k,
        S l (Fin.castAdd (k * n) t) (finProdFinEquiv (pC.1, pC.2.castSucc)) = 0 := by
      intro t
      have hrow : eRows (Fin.castAdd (k * n) t) = finProdFinEquiv (t, Fin.last n) := by
        simp [eRows, Fin.val_castAdd, t.isLt]
      have hne : Fin.last n ≠ pC.2.castSucc := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_last, Fin.val_castSucc] at hval
        have hlt := pC.2.isLt
        omega
      dsimp only [S, Matrix.of_apply, leftSlice, matMulTensor]
      rw [hrow, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [hne]
    simp only [hkill, mul_zero, Finset.sum_const_zero, sub_zero]
    have hnat : eRows (Fin.natAdd k idxB) =
        finProdFinEquiv ((finProdFinEquiv.symm idxB).1, (finProdFinEquiv.symm idxB).2.castSucc) := by
      have hge : ¬ (k + idxB.val < k) := by omega
      simp only [eRows, Equiv.coe_fn_mk, Fin.val_natAdd, hge, ↓reduceDIte]
      have hsub : (⟨k + idxB.val - k, by rw [Nat.add_sub_cancel_left]; exact idxB.isLt⟩ :
          Fin (k * n)) = idxB := Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hsub]
    dsimp only [S, Matrix.of_apply, leftSlice, matMulTensor]
    rw [hnat, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← hpC]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, Fin.castSucc_injective n h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, congrArg Fin.castSucc h3⟩
  rw [hEq] at hproj
  have hle : bilinearRank (matMulTensor F m k n) ≤ r - k := (bilinearRank_le_iff _).mpr hproj
  omega

/-- **Brockett–Dobkin / Alder–Strassen General Rectangular Lower Bound
(`matMulTensor_brockett_dobkin_lb`):**
Over EVERY field `F` and for all `m ≥ 1, k ≥ 1, n ≥ 1`:
`m * k + k * (n - 1) ≤ bilinearRank (matMulTensor F m k n)`
(and in particular `m * k + n - 1 ≤ bilinearRank (matMulTensor F m k n)`). -/
theorem matMulTensor_brockett_dobkin_lb (F : Type*) [Field F] {m k n : Nat}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    m * k + k * (n - 1) ≤ bilinearRank (matMulTensor F m k n) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  induction n' with
  | zero =>
    have h := matMulTensor_rank_vec (F := F) hm hk
    simp [h]
  | succ d ih =>
    have hstep := matMulTensor_step_right F (m := m) (k := k) (n := d + 1) hm
    have hih := ih (by omega)
    have hmul : k * (d + 1 + 1 - 1) = k * (d + 1 - 1) + k := by
      simp only [Nat.add_sub_cancel, Nat.mul_succ]
    omega

/-- Corollary: `m * k + n - 1 ≤ bilinearRank (matMulTensor F m k n)` over every field `F`. -/
theorem matMulTensor_mk_plus_n_sub_one_lb (F : Type*) [Field F] {m k n : Nat}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    m * k + n - 1 ≤ bilinearRank (matMulTensor F m k n) := by
  have h := matMulTensor_brockett_dobkin_lb F hm hk hn
  have h1 : n - 1 ≤ k * (n - 1) := Nat.le_mul_of_pos_left (n - 1) hk
  omega

/-- **General Square `2 n² - n` Lower Bound (`matMulTensor_square_2n2_minus_n`):**
For every field `F` and `n ≥ 1`, `2 * n * n - n ≤ bilinearRank (matMulTensor F n n n)`. -/
theorem matMulTensor_square_2n2_minus_n (F : Type*) [Field F] {n : Nat} (hn : 1 ≤ n) :
    2 * n * n - n ≤ bilinearRank (matMulTensor F n n n) := by
  have h := matMulTensor_brockett_dobkin_lb F hn hn hn
  have hcalc : n * n + n * (n - 1) = 2 * n * n - n := by
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (d + 1) * (d + 1) + (d + 1) * d + (d + 1) = 2 * (d + 1) * (d + 1) := by ring
    omega
  omega

/-- Exact rank of `2 × 2` by `2 × 1` matrix-vector multiplication: `R(⟨2, 2, 1⟩) = 4`. -/
theorem hk71_two_by_two_by_one_exact_rank (F : Type*) [Field F] :
    bilinearRank (matMulTensor F 2 2 1) = 4 :=
  matMulTensor_rank_vec (F := F) (by omega) (by omega)

/-- **Hopcroft–Kerr Sharp `⟨2, 2, n⟩` Lower Bound (`hk71_two_by_two_by_n_ge`):**
Starting from `R(⟨2, 2, 2⟩) = 7` and iterating `matMulTensor_step_right`, for every field `F`
and every `n ≥ 2`, `2 * n + 3 ≤ bilinearRank (matMulTensor F 2 2 n)`. -/
theorem hk71_two_by_two_by_n_ge (F : Type*) [Field F] {n : Nat} (hn : 2 ≤ n) :
    2 * n + 3 ≤ bilinearRank (matMulTensor F 2 2 n) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  induction d with
  | zero =>
    simpa using hk71_two_by_two_rank_ge_seven F
  | succ k ih =>
    have hstep := matMulTensor_step_right F (m := 2) (k := 2) (n := k + 2) (by omega)
    have hih := ih (by omega)
    have h1 : k + 1 + 2 = (k + 2) + 1 := by omega
    rw [h1]
    omega

/-- **Hopcroft–Kerr `⟨2, 2, 3⟩` Sandwich (`hk71_two_by_two_by_three_sandwich`):**
Over every field `F`, `9 ≤ bilinearRank (matMulTensor F 2 2 3) ≤ 11`. -/
theorem hk71_two_by_two_by_three_sandwich (F : Type*) [Field F] :
    9 ≤ bilinearRank (matMulTensor F 2 2 3) ∧
    bilinearRank (matMulTensor F 2 2 3) ≤ 11 :=
  ⟨by simpa using hk71_two_by_two_by_n_ge F (n := 3) (by omega),
   strassen69_two_by_two_by_three_rank_le_eleven F⟩

/-! ## Section 4: Concrete `𝔽₂` & `ℚ` Witnesses and Non-Commutative vs. Field Contrast -/

/-- **Concrete `𝔽₂` (`ZMod 2`) Witness (`hk71_zmod2_exact_rank_seven`):**
Over the binary field `ZMod 2`, `2 × 2` matrix multiplication has exact bilinear rank `7`
(Strassen's 7 products succeed and 6 products fail — demonstrating zero characteristic-2 or
small-field exceptions!). -/
theorem hk71_zmod2_exact_rank_seven :
    bilinearRank (matMulTensor (ZMod 2) 2 2 2) = 7 ∧
    HasBilinearDecomp (matMulTensor (ZMod 2) 2 2 2) 7 ∧
    ¬ HasBilinearDecomp (matMulTensor (ZMod 2) 2 2 2) 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨hk71_strassen69_two_by_two_exact_rank (ZMod 2),
    strassen69_rank7_decomp (ZMod 2),
    hk71_no_rank_six_decomp (ZMod 2)⟩

/-- **Concrete `ℚ` Witness (`hk71_rat_exact_rank_seven`):**
Over `ℚ`, `2 × 2` matrix multiplication has exact bilinear rank `7`. -/
theorem hk71_rat_exact_rank_seven :
    bilinearRank (matMulTensor ℚ 2 2 2) = 7 ∧
    HasBilinearDecomp (matMulTensor ℚ 2 2 2) 7 ∧
    ¬ HasBilinearDecomp (matMulTensor ℚ 2 2 2) 6 :=
  ⟨hk71_strassen69_two_by_two_exact_rank ℚ,
   strassen69_rank7_decomp ℚ,
   hk71_no_rank_six_decomp ℚ⟩

/-- **Non-Commutative Ring Upper Bound vs. Arbitrary-Field Exact Rank Contrast
(`hk71_noncomm_vs_field_contrast`):**
1. Strassen's 7-product identity `strassen2x2 A B = A * B` holds over EVERY (possibly
   non-commutative!) ring `[Ring R]`, enabling block recursion on matrix rings.
2. Over EVERY commutative ring `[CommRing R]`, `R(⟨2, 2, 2⟩) ≤ 7` and `R(⟨2^k, 2^k, 2^k⟩) ≤ 7^k`.
3. Over EVERY field `[Field F]` (including `ZMod 2` and `ℚ`), the exact bilinear rank is
   unconditionally `R(⟨2, 2, 2⟩) = 7` (6 bilinear products never suffice), alongside
   `R(⟨2, 2, 1⟩) = 4`, `9 ≤ R(⟨2, 2, 3⟩) ≤ 11`, and `2 * n^2 - n ≤ R(⟨n, n, n⟩)`. -/
theorem hk71_noncomm_vs_field_contrast :
    (∀ (R : Type) [Ring R] (A B : Matrix (Fin 2) (Fin 2) R), strassen2x2 A B = A * B) ∧
    (∀ (R : Type) [CommRing R] (k : Nat),
      bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k) ∧
    (∀ (F : Type) [Field F],
      bilinearRank (matMulTensor F 2 2 2) = 7 ∧
      ¬ HasBilinearDecomp (matMulTensor F 2 2 2) 6 ∧
      bilinearRank (matMulTensor F 2 2 1) = 4 ∧
      (∀ {n : Nat}, 2 ≤ n → 2 * n + 3 ≤ bilinearRank (matMulTensor F 2 2 n)) ∧
      (∀ {n : Nat}, 1 ≤ n → 2 * n * n - n ≤ bilinearRank (matMulTensor F n n n))) :=
  ⟨fun _ _ A B => strassen2x2_eq_mul A B,
   fun R _ k => strassen69_pow2_rank_le R k,
   fun F _ => ⟨hk71_strassen69_two_by_two_exact_rank F,
     hk71_no_rank_six_decomp F,
     hk71_two_by_two_by_one_exact_rank F,
     fun hn => hk71_two_by_two_by_n_ge F hn,
     fun hn => matMulTensor_square_2n2_minus_n F hn⟩⟩

end PNP.HK71TwoByTwoRankSevenTheorem
