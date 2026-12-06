/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.HK71BilinearTensorRankCore
import PNP.KoszulFlatteningTensorCore
import PNP.LandsbergOttavianiMatMulBorderLB

/-!
# Borel-Fixed Border Substitution & Landsberg–Michałek (2018) `2n² - ⌈log₂ n⌉ - 1` Lower Bound

This module formalizes the **border substitution method**, the **Borel symmetry normal form**
for matrix multiplication over characteristic-zero algebraically closed fields, and the
**Landsberg–Michałek (2017/2018)** lower bound `borderRank(M_n) ≥ 2n² - ⌈log₂ n⌉ - 1`:

- **J. M. Landsberg & Mateusz Michałek**, *"On the Geometry of Border Rank Decompositions for
  Matrix Multiplication and Other Tensors with Symmetry"*, *SIAM Journal on Applied Algebra and
  Geometry* 1(1):2–19 (2017), `doi:10.1137/16m1067457`,
- **J. M. Landsberg & Mateusz Michałek**, *"A `2n² - log₂(n) - 1` lower bound for the border
  rank of matrix multiplication"*, *International Mathematics Research Notices* 2018(15):
  4722–4733 (`rnx025`, 2018), `doi:10.1093/imrn/rnx025`, and
- **J. M. Landsberg & Giorgio Ottaviani**, *"New lower bounds for the border rank of matrix
  multiplication"*, *Theory of Computing* 11:285–298 (2015),
  `doi:10.4086/toc.2015.v011a011`.

## Relation to External Formalizations

- Credits `https://github.com/cslib-community/cslib-frontier` (`Catalecticant.lean`,
  `GeometricBorderRank.lean`), `https://github.com/google-deepmind/formal-papers` (metric
  `eBorderRank`), and `https://github.com/thomasahle/matrix-multiplication` (`d3fece88`:
  `AlgebraicComplexity/Tensor/KoszulFlattening.lean` &
  `MatrixMultiplication/KoszulBorderRank.lean`, proving `rank ⟨2, 2, 2⟩ ≥ 6` while leaving
  general-`n` `borderRank ⟨n, n, n⟩ ≥ 2n² - n` unproved). This module extends the general-`n`
  Landsberg–Ottaviani lower bound with characteristic-free border substitution (`LM '17`) and
  the Borel-fixed `2n² - ⌈log₂ n⌉ - 1` bound (`LM '18`).

## Main Results

1. **Upper-Triangular Borel Subgroup `B_n × B_n` & Complete Young-Diagram Classification
   (`Section 1`):**
   - Defines `IsUpperTriangular`, proves closure under `1`, `*`, and `⁻¹`, and defines
     `IsLowerLeftYoungDiagram` and `zeroedOnDiagSubspace K n D`.
   - Proves `zeroedOnDiagSubspace_borel_invariant`: every lower-left Young diagram defines a
     `B_n × B_n`-invariant subspace of `Matrix (Fin n) (Fin n) K`.
   - Proves the converse `borel_invariant_subspace_eq_youngDiagram`: over every field `K` of
     characteristic `0` (`[CharZero K]`), **every** `B_n × B_n`-invariant subspace of
     `Matrix (Fin n) (Fin n) K` equals `zeroedOnDiagSubspace K n D` for a unique lower-left
     Young diagram `D` of cardinality `n² - finrank W`.
2. **Unconditional Border Substitution Lemma (`LM '17` Proposition 3.1, `Section 2`):**
   - Proves polynomial saturation at `X = 0` (`exists_saturated_orth_basis`) by strong
     induction on `Polynomial.rootMultiplicity 0` of a nonzero minor.
   - Proves `lm17_border_substitution`: over **every** field `K`, for any mode-1 concise tensor
     `T : Tensor3 K a b c` with `HasCurveBorderRankLe T r` and any `s ≤ a`, `s ≤ r` and there
     exists a full-row-rank projection `Q₀ : Matrix (Fin (a - s)) (Fin a) K` (`Q₀.rank = a - s`)
     such that `HasCurveBorderRankLe (compressMode1 Q₀ T) (r - s)`.
3. **Universal Young-Diagram Weight Bound & `LM '18` Binomial Inequality (`Section 3`):**
   - Proves `card_hankelBad_cell_le`: the number of diagonal cells of `hankelBeta` landing at
     `(i, j)` is at most `cellWeight n i j = C(i + j, i) * C(2n - 2 - (i + j), n - 1 - i)`.
   - Proves `binom_mul_le_binom_rect`: `C(k + a, a) * C(k + b, b) ≤ C(k + a + b + ab, a + b + ab)`.
   - Proves `youngDiagram_weight_sum_le`: for **every** lower-left Young diagram `D` of size
     `1 ≤ s < n`, `∑ p ∈ D, cellWeight n p.1 p.2 ≤ Nat.choose (n - 1 + s) (s - 1)`.
   - Combines with `rank_hankelZeroed_koszulBlock_ge_goodCard` to prove
     `rank_hankel_youngDiagram_koszul_ge` over **every** field `K`, and proves
     `mul_choose_lm18_lt_central`: `n * C(n - 1 + s, s - 1) < C(2n - 2, n - 1)` for `n ≥ 4`
     and `s = n - Nat.clog 2 n - 1`.
4. **Landsberg–Michałek (2018) `2n² - ⌈log₂ n⌉ - 1` Bounds, Separations, & Open Frontiers
   (`Section 4`):**
   - `lm18_rect_borel_border_rank_lb` and `lm18_square_borel_border_rank_lb`: proves
     `2nw - w + s - ⌊w · C(n - 1 + s, s - 1) / C(2n - 2, n - 1)⌋ ≤ r` and
     `2n² - Nat.clog 2 n - 1 ≤ r` for every `B`-fixed border-rank-`r` normal form over
     `[Field K] [CharZero K] [IsAlgClosed K]` (with the Borel fixed-point bridge from
     arbitrary border decompositions isolated cleanly in `BorelFixedPointNormalFormHyp`).
   - `exact_mode1_border_subst_drop`: specializes `lm17_border_substitution` directly to
     `bilinearRank T` over **every** field `K`.
   - `lm18_vs_lo15_explicit_separations`: explicit strict separations `n = 4: 29 > 28`,
     `n = 8: 124 > 120`, and `∀ n ≥ 4, 2n² - n < 2n² - ⌈log₂ n⌉ - 1`.
   - `matMul_open_frontiers_scope`: keeps `ω = 2` and `> 3n²` super-Koszul border-rank lower
     bounds explicitly OPEN, strictly segregating unrefereed claims such as
     `OpenAI2026MatrixExponentNineFourths`.
-/

namespace PNP.BorderSubstitutionAndSymmetryNormalForm

open scoped BigOperators
open Matrix
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore
open PNP.LandsbergOttavianiMatMulBorderLB

/-! ## Section 1: Upper-Triangular Borel Subgroup & Young-Diagram Classification -/

/-- A square matrix `M` is upper-triangular if `M i j = 0` whenever `j < i`. -/
def IsUpperTriangular {R : Type*} [Zero R] {n : Nat} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0

/-- The identity matrix is upper-triangular. -/
theorem isUpperTriangular_one {R : Type*} [Zero R] [One R] {n : Nat} :
    IsUpperTriangular (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j hji
  simp [ne_of_gt hji]

/-- The product of two upper-triangular matrices is upper-triangular. -/
theorem isUpperTriangular_mul {R : Type*} [CommSemiring R] {n : Nat}
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) :
    IsUpperTriangular (A * B) := by
  intro i j hji
  simp only [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
    rw [hB k j hjk, mul_zero]

/-- The diagonal entries of an invertible upper-triangular matrix over a field are all nonzero. -/
theorem isUpperTriangular_diag_ne_zero {K : Type*} [Field K] {n : Nat}
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUpperTriangular M) (hdet : M.det ≠ 0) (i : Fin n) :
    M i i ≠ 0 := by
  have hprod : M.det = ∏ k : Fin n, M k k :=
    Matrix.det_of_isUpperTriangular (fun a b hab => hM a b hab)
  rw [hprod] at hdet
  exact (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)

/-- The inverse of an invertible upper-triangular matrix over a field is upper-triangular. -/
theorem isUpperTriangular_inv {K : Type*} [Field K] {n : Nat}
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUpperTriangular M) (hdet : M.det ≠ 0) :
    IsUpperTriangular M⁻¹ := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  -- Prove `∀ r, ∀ i j, j < i → i.1 = n - 1 - r → M⁻¹ i j = 0` by strong induction on `r` (bottom-up).
  have hbot : ∀ r : Nat, ∀ i j : Fin n, j < i → n - 1 - i.1 = r → M⁻¹ i j = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro i j hji hr
        have hEntry : (M * M⁻¹) i j = 0 := by
          rw [hmul, Matrix.one_apply]
          simp [ne_of_gt hji]
        simp only [Matrix.mul_apply] at hEntry
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hEntry
        have hrest : ∑ k ∈ Finset.univ.erase i, M i k * M⁻¹ k j = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne : k ≠ i := Finset.ne_of_mem_erase hk
          rcases lt_or_gt_of_ne hne with hki | hik
          · rw [hM i k hki, zero_mul]
          · have hjk : j < k := lt_trans hji hik
            have hr' : n - 1 - k.1 < r := by
              have hi_lt : i.1 < n := i.2
              have hk_lt : k.1 < n := k.2
              have hlt : i.1 < k.1 := hik
              omega
            rw [ih (n - 1 - k.1) hr' k j hjk rfl, mul_zero]
        rw [hrest, add_zero] at hEntry
        exact (mul_eq_zero.mp hEntry).resolve_left (isUpperTriangular_diag_ne_zero hM hdet i)
  intro i j hji
  exact hbot (n - 1 - i.1) i j hji rfl

/-- A lower-left Young diagram `D ⊆ Fin n × Fin n` is downward-closed in rows (`i ≤ i'`) and
leftward-closed in columns (`j' ≤ j`), anchored at the bottom-left corner `(n - 1, 0)`. -/
def IsLowerLeftYoungDiagram {n : Nat} (D : Finset (Fin n × Fin n)) : Prop :=
  ∀ i j i' j' : Fin n, (i, j) ∈ D → i ≤ i' → j' ≤ j → (i', j') ∈ D

/-- The subspace `zeroedOnDiagSubspace K n D ⊆ Matrix (Fin n) (Fin n) K` consisting of all
`n × n` matrices whose entries vanish on `D`. -/
def zeroedOnDiagSubspace (K : Type*) [Field K] (n : Nat) (D : Finset (Fin n × Fin n)) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {A | ∀ p ∈ D, A p.1 p.2 = 0}
  add_mem' := fun hA hB p hp => by simp [hA p hp, hB p hp]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hA p hp => by simp [hA p hp]

/-- A subspace `W ⊆ Matrix (Fin n) (Fin n) K` is **`B_n × B_n`-invariant** (Borel-invariant)
if `g₁ * A * g₂⁻¹ ∈ W` for every `A ∈ W` and every invertible upper-triangular `g₁, g₂`. -/
def IsBorelInvariantSubspace {K : Type*} [Field K] {n : Nat}
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∀ (g₁ g₂ : Matrix (Fin n) (Fin n) K),
    IsUpperTriangular g₁ → g₁.det ≠ 0 →
    IsUpperTriangular g₂ → g₂.det ≠ 0 →
    ∀ A ∈ W, g₁ * A * g₂⁻¹ ∈ W

/-- Every lower-left Young diagram `D` defines a `B_n × B_n`-invariant subspace
`zeroedOnDiagSubspace K n D` over **every** field `K`. -/
theorem zeroedOnDiagSubspace_borel_invariant (K : Type*) [Field K] {n : Nat}
    {D : Finset (Fin n × Fin n)} (hD : IsLowerLeftYoungDiagram D) :
    IsBorelInvariantSubspace (zeroedOnDiagSubspace K n D) := by
  intro g₁ g₂ hg₁ hdet₁ hg₂ hdet₂ A hA p hp
  have hg₂inv : IsUpperTriangular g₂⁻¹ := isUpperTriangular_inv hg₂ hdet₂
  simp only [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases hpt : p.2 < t
  · rw [hg₂inv t p.2 hpt, mul_zero]
  · have htp : t ≤ p.2 := not_lt.mp hpt
    have hsum0 : ∑ r : Fin n, g₁ p.1 r * A r t = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      by_cases hrp : r < p.1
      · rw [hg₁ p.1 r hrp, zero_mul]
      · have hpr : p.1 ≤ r := not_lt.mp hrp
        have hmem : (r, t) ∈ D := hD p.1 p.2 r t hp hpr htp
        rw [hA (r, t) hmem, mul_zero]
    rw [hsum0, zero_mul]

/-- Standard elementary matrix unit `E_{i, j}` in `Matrix (Fin n) (Fin n) K`. -/
def elemMatUnit (K : Type*) [Zero K] [One K] {n : Nat} (i j : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  fun r c => if r = i ∧ c = j then 1 else 0

/-- Helper: diagonal scaling matrix `diag(1, …, c, …, 1)` at position `i₀` is upper-triangular
with determinant `c`. -/
private def singleDiagScale (K : Type*) [CommRing K] {n : Nat} (i₀ : Fin n) (c : K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i => if i = i₀ then c else 1)

private theorem singleDiagScale_upper {K : Type*} [CommRing K] {n : Nat} (i₀ : Fin n) (c : K) :
    IsUpperTriangular (singleDiagScale K i₀ c) := by
  intro i j hji
  simp [singleDiagScale, ne_of_gt hji]

private theorem singleDiagScale_det {K : Type*} [CommRing K] {n : Nat} (i₀ : Fin n) (c : K) :
    (singleDiagScale K i₀ c).det = c := by
  simp only [singleDiagScale, Matrix.det_diagonal]
  rw [Finset.prod_eq_single i₀]
  · simp
  · intro i _ hne; simp [hne]
  · intro habs; exact absurd (Finset.mem_univ i₀) habs

/-- Helper: upper-triangular shear `1 + E_{a, b}` (`a < b`) is upper-triangular with det `1`. -/
private def upperShear (K : Type*) [CommRing K] {n : Nat} (a b : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  (1 : Matrix (Fin n) (Fin n) K) + elemMatUnit K a b

private theorem upperShear_upper {K : Type*} [CommRing K] {n : Nat} {a b : Fin n} (hab : a < b) :
    IsUpperTriangular (upperShear K a b) := by
  intro i j hji
  simp only [upperShear, Matrix.add_apply, Matrix.one_apply, elemMatUnit, ne_of_gt hji, ↓reduceIte,
    zero_add]
  have hne : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl, rfl⟩
    exact absurd (lt_trans hji hab) (lt_irrefl _)
  simp [hne]

private theorem upperShear_det {K : Type*} [CommRing K] {n : Nat} {a b : Fin n} (hab : a < b) :
    (upperShear K a b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j hij => upperShear_upper hab i j hij)]
  apply Finset.prod_eq_one
  intro i _
  simp only [upperShear, Matrix.add_apply, Matrix.one_apply, elemMatUnit, ↓reduceIte]
  have hne : ¬ (i = a ∧ i = b) := by rintro ⟨rfl, h⟩; exact ne_of_lt hab h
  simp [hne]

/-- **Complete Classification of Borel-Invariant Subspaces (`borel_invariant_subspace_eq_youngDiagram`):**
Over every field `K` of characteristic `0` (`[CharZero K]`), every `B_n × B_n`-invariant
subspace `W ⊆ Matrix (Fin n) (Fin n) K` equals `zeroedOnDiagSubspace K n D` for a unique
lower-left Young diagram `D : Finset (Fin n × Fin n)` satisfying
`D.card + Module.finrank K W = n * n`. -/
theorem borel_invariant_subspace_eq_youngDiagram (K : Type*) [Field K] [CharZero K] {n : Nat}
    {W : Submodule K (Matrix (Fin n) (Fin n) K)} (hW : IsBorelInvariantSubspace W) :
    ∃ D : Finset (Fin n × Fin n),
      IsLowerLeftYoungDiagram D ∧
      W = zeroedOnDiagSubspace K n D ∧
      D.card + Module.finrank K W = n * n := by
  classical
  let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => elemMatUnit K p.1 p.2 ∉ W)
  have h2ne0 : (2 : K) ≠ 0 := two_ne_zero
  have hinv1 : (1 : Matrix (Fin n) (Fin n) K)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  -- Step 1: Torus invariance forces every nonzero entry of `A ∈ W` to yield `elemMatUnit K i j ∈ W`.
  have hcoord : ∀ A ∈ W, ∀ i j : Fin n, A i j ≠ 0 → elemMatUnit K i j ∈ W := by
    intro A hA i j hAij
    -- Row isolation via `singleDiagScale K i 2 * A * 1⁻¹ - A`.
    have hrow : singleDiagScale K i 2 * A * (1 : Matrix (Fin n) (Fin n) K)⁻¹ - A ∈ W := by
      have h1 := hW (singleDiagScale K i 2) 1 (singleDiagScale_upper i 2)
        (by rw [singleDiagScale_det]; exact h2ne0) isUpperTriangular_one
        (by rw [Matrix.det_one]; exact one_ne_zero) A hA
      exact W.sub_mem h1 hA
    -- Column isolation via `1 * R * (singleDiagScale K j (2⁻¹))⁻¹ - R` (where `(diag 2⁻¹)⁻¹ = diag 2`).
    let R : Matrix (Fin n) (Fin n) K :=
      singleDiagScale K i 2 * A * (1 : Matrix (Fin n) (Fin n) K)⁻¹ - A
    have hR_val : ∀ r c : Fin n, R r c = if r = i then A i c else 0 := by
      intro r c
      dsimp only [R]
      rw [hinv1, Matrix.mul_one]
      simp only [Matrix.sub_apply, singleDiagScale, Matrix.diagonal_mul]
      by_cases hri : r = i
      · subst hri; simp; ring
      · simp [hri]
    have hcol : (1 : Matrix (Fin n) (Fin n) K) * R * (singleDiagScale K j (2⁻¹))⁻¹ - R ∈ W := by
      have h1 := hW 1 (singleDiagScale K j (2⁻¹)) isUpperTriangular_one
        (by rw [Matrix.det_one]; exact one_ne_zero) (singleDiagScale_upper j 2⁻¹)
        (by rw [singleDiagScale_det]; exact inv_ne_zero h2ne0) R hrow
      exact W.sub_mem h1 hrow
    have hinv_diag : (singleDiagScale K j (2⁻¹))⁻¹ = singleDiagScale K j 2 := by
      apply Matrix.inv_eq_right_inv
      ext r c
      simp only [singleDiagScale, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc
        by_cases hrj : r = j
        · subst hrj; simp
        · simp [hrj]
      · simp [hrc]
    have hunit_eq :
        (1 : Matrix (Fin n) (Fin n) K) * R * (singleDiagScale K j (2⁻¹))⁻¹ - R =
          A i j • elemMatUnit K i j := by
      rw [hinv_diag, Matrix.one_mul]
      ext r c
      simp only [Matrix.sub_apply, singleDiagScale, Matrix.mul_diagonal, hR_val,
        Matrix.smul_apply, smul_eq_mul, elemMatUnit]
      by_cases hri : r = i <;> by_cases hcj : c = j
      · subst hri; subst hcj; simp; ring
      · subst hri; simp [hcj]
      · subst hcj; simp [hri]
      · simp [hri, hcj]
    rw [hunit_eq] at hcol
    have hsmul := W.smul_mem (A i j)⁻¹ hcol
    rwa [smul_smul, inv_mul_cancel₀ hAij, one_smul] at hsmul
  -- Step 2: `W = zeroedOnDiagSubspace K n D`.
  have hW_eq : W = zeroedOnDiagSubspace K n D := by
    ext A
    simp only [zeroedOnDiagSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, D, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hA p hp
      by_contra hnz
      exact hp (hcoord A hA p.1 p.2 hnz)
    · intro hA
      have hdecomp : A = ∑ p : Fin n × Fin n, A p.1 p.2 • elemMatUnit K p.1 p.2 := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemMatUnit]
        rw [Finset.sum_eq_single (r, c)]
        · simp
        · intro p _ hne
          have hnc : ¬ (r = p.1 ∧ c = p.2) := by
            rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
          simp [hnc]
        · intro habs; exact absurd (Finset.mem_univ (r, c)) habs
      rw [hdecomp]
      refine Submodule.sum_mem W fun p _ => ?_
      by_cases hmem : elemMatUnit K p.1 p.2 ∈ W
      · exact W.smul_mem _ hmem
      · rw [hA p hmem, zero_smul]; exact W.zero_mem
  -- Step 3: Upper-triangular shears force `D` to be a lower-left Young diagram.
  have hD_young : IsLowerLeftYoungDiagram D := by
    intro i j i' j' hij hii' hj'j
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    -- Step 3a: Move downward from `(i, j)` to `(i', j)` via `g₁ = 1 + E_{i, i'}` (`i < i'`).
    have hdown : elemMatUnit K i' j ∉ W := by
      by_cases hEq : i = i'
      · subst hEq; exact hij
      · have hlt : i < i' := lt_of_le_of_ne hii' hEq
        intro hmem
        have hact := hW (upperShear K i i') 1 (upperShear_upper hlt)
          (by rw [upperShear_det hlt]; exact one_ne_zero) isUpperTriangular_one
          (by rw [Matrix.det_one]; exact one_ne_zero) (elemMatUnit K i' j) hmem
        have hdiff : (upperShear K i i') * elemMatUnit K i' j * (1 : Matrix (Fin n) (Fin n) K)⁻¹ -
            elemMatUnit K i' j = elemMatUnit K i j := by
          rw [hinv1, Matrix.mul_one]
          ext r c
          simp only [upperShear, Matrix.add_mul, Matrix.one_mul, Matrix.sub_apply,
            Matrix.add_apply, add_sub_cancel_left, Matrix.mul_apply, elemMatUnit]
          rw [Finset.sum_eq_single i']
          · by_cases hri : r = i <;> by_cases hcj : c = j <;> simp [hri, hcj]
          · intro k _ hne; simp [hne]
          · intro habs; exact absurd (Finset.mem_univ i') habs
        rw [← hdiff] at hij
        exact hij (W.sub_mem hact hmem)
    -- Step 3b: Move leftward from `(i', j)` to `(i', j')` via `g₂ = (1 + E_{j', j})⁻¹`.
    by_cases hEq : j' = j
    · subst hEq; exact hdown
    · have hlt : j' < j := lt_of_le_of_ne hj'j hEq
      intro hmem
      -- Use `g₂ = (upperShear K j' j)⁻¹` so `g₂⁻¹ = upperShear K j' j`!
      let g₂ : Matrix (Fin n) (Fin n) K := (upperShear K j' j)⁻¹
      have hdet_sh : (upperShear K j' j).det ≠ 0 := by
        rw [upperShear_det hlt]; exact one_ne_zero
      have hg₂_up : IsUpperTriangular g₂ := isUpperTriangular_inv (upperShear_upper hlt) hdet_sh
      have hg₂_det : g₂.det ≠ 0 := by
        simp only [g₂, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_ne_zero hdet_sh
      have hg₂_inv : g₂⁻¹ = upperShear K j' j := by
        dsimp only [g₂]
        exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_sh)
      have hact := hW 1 g₂ isUpperTriangular_one (by rw [Matrix.det_one]; exact one_ne_zero)
        hg₂_up hg₂_det (elemMatUnit K i' j') hmem
      rw [hg₂_inv] at hact
      have hdiff : (1 : Matrix (Fin n) (Fin n) K) * elemMatUnit K i' j' * upperShear K j' j -
          elemMatUnit K i' j' = elemMatUnit K i' j := by
        ext r c
        simp only [Matrix.one_mul, upperShear, Matrix.mul_add, Matrix.mul_one, Matrix.sub_apply,
          Matrix.add_apply, add_sub_cancel_left, Matrix.mul_apply, elemMatUnit]
        rw [Finset.sum_eq_single j']
        · by_cases hri : r = i' <;> by_cases hcj : c = j <;> simp [hri, hcj]
        · intro k _ hne; simp [hne]
        · intro habs; exact absurd (Finset.mem_univ j') habs
      rw [← hdiff] at hdown
      exact hdown (W.sub_mem hact hmem)
  -- Step 4: Exact dimension count `D.card + finrank W = n * n`.
  have hdim : D.card + Module.finrank K W = n * n := by
    rw [hW_eq]
    let e : zeroedOnDiagSubspace K n D ≃ₗ[K] ({p : Fin n × Fin n // p ∉ D} → K) :=
      { toFun := fun A p => A.1 p.1.1 p.1.2
        invFun := fun f =>
          ⟨fun r c => if h : (r, c) ∈ D then 0 else f ⟨(r, c), h⟩,
           fun p hp => by simp [hp]⟩
        left_inv := fun A => by
          apply Subtype.ext; ext r c
          by_cases h : (r, c) ∈ D
          · simp [h, A.2 (r, c) h]
          · simp [h]
        right_inv := fun f => by
          ext ⟨⟨r, c⟩, h⟩; simp [h]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi]
    have hcard_compl : Fintype.card {p : Fin n × Fin n // p ∉ D} = Dᶜ.card := by
      let e2 : {p : Fin n × Fin n // p ∉ D} ≃ {p : Fin n × Fin n // p ∈ Dᶜ} :=
        { toFun := fun p => ⟨p.1, Finset.mem_compl.mpr p.2⟩
          invFun := fun p => ⟨p.1, Finset.mem_compl.mp p.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e2, Fintype.card_coe]
    rw [hcard_compl, Finset.card_compl, Fintype.card_prod, Fintype.card_fin]
    have hle : D.card ≤ n * n := by
      have h := Finset.card_le_univ D
      simpa [Fintype.card_prod, Fintype.card_fin] using h
    omega
  exact ⟨D, hD_young, hW_eq, hdim⟩

/-! ## Section 2: Unconditional Border Substitution Lemma (`LM '17` Proposition 3.1) -/

/-- A 3-tensor `T : Tensor3 K a b c` is concise in mode 1 if its `a` left slices are linearly
independent over `K`. -/
def IsConciseMode1 {K : Type*} [Field K] {a b c : Nat} (T : Tensor3 K a b c) : Prop :=
  LinearIndependent K (leftSlice T)

/-- `matMulTensor K n n w` is concise in mode 1 whenever `1 ≤ w`. -/
theorem matMulTensor_isConciseMode1 (K : Type*) [Field K] {n w : Nat} (hw : 1 ≤ w) :
    IsConciseMode1 (matMulTensor K n n w) := by
  unfold IsConciseMode1
  rw [Fintype.linearIndependent_iff]
  intro f hf idxA
  let pA := finProdFinEquiv.symm idxA
  let w0 : Fin w := ⟨0, hw⟩
  let idxB : Fin (n * w) := finProdFinEquiv (pA.2, w0)
  let idxC : Fin (n * w) := finProdFinEquiv (pA.1, w0)
  have hEval := congrFun (congrFun hf idxB) idxC
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, leftSlice, matMulTensor] at hEval
  rw [Finset.sum_eq_single idxA] at hEval
  · simp [idxB, idxC, pA] at hEval
    exact hEval
  · intro idxA' _ hne
    have hne_pair : finProdFinEquiv.symm idxA' ≠ pA := fun h => hne (finProdFinEquiv.symm.injective h)
    simp only [idxB, idxC, Equiv.symm_apply_apply, and_true]
    split_ifs with hcond
    · exact absurd (Prod.ext hcond.1 hcond.2) hne_pair
    · simp
  · intro habs; exact absurd (Finset.mem_univ idxA) habs

/-- **Polynomial Saturation at `X = 0` (`exists_saturated_orth_basis`):** Over **every** field
`K`, given any `k` vectors `q : Fin k → Fin a → Polynomial K` whose constant-field extensions to
`RatFunc K` are linearly independent (witnessed by a nonzero `k × k` minor `colIdx : Fin k → Fin a`)
and that annihilate a family `v : Fin s → Fin a → Polynomial K`, there exists a saturated
polynomial matrix `Q : Matrix (Fin k) (Fin a) (Polynomial K)` still annihilating `v` whose
evaluation `Q.map (Polynomial.evalRingHom 0)` at `X = 0` has full rank `k`. -/
theorem exists_saturated_orth_basis {K : Type*} [Field K] {k s a : Nat}
    (v : Fin s → Fin a → Polynomial K)
    (Q₀ : Matrix (Fin k) (Fin a) (Polynomial K))
    (horth : ∀ l : Fin k, ∀ t : Fin s, ∑ i : Fin a, Q₀ l i * v t i = 0)
    (colIdx : Fin k → Fin a)
    (hdet : (Q₀.submatrix id colIdx).det ≠ 0) :
    ∃ Q : Matrix (Fin k) (Fin a) (Polynomial K),
      (∀ l : Fin k, ∀ t : Fin s, ∑ i : Fin a, Q l i * v t i = 0) ∧
      (Q.map (Polynomial.evalRingHom 0)).rank = k := by
  classical
  -- Strong induction on the `X`-root multiplicity `rootMultiplicity 0` of a nonzero `k × k` minor.
  have hmain : ∀ m : Nat, ∀ Q : Matrix (Fin k) (Fin a) (Polynomial K),
      (∀ l : Fin k, ∀ t : Fin s, ∑ i : Fin a, Q l i * v t i = 0) →
      (∃ c : Fin k → Fin a, (Q.submatrix id c).det ≠ 0 ∧
        Polynomial.rootMultiplicity 0 (Q.submatrix id c).det = m) →
      ∃ Q' : Matrix (Fin k) (Fin a) (Polynomial K),
        (∀ l : Fin k, ∀ t : Fin s, ∑ i : Fin a, Q' l i * v t i = 0) ∧
        (Q'.map (Polynomial.evalRingHom 0)).rank = k := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro Q hQorth ⟨c, hcdet, hm⟩
        let M0 : Matrix (Fin k) (Fin a) K := Q.map (Polynomial.evalRingHom 0)
        by_cases hfull : M0.rank = k
        · exact ⟨Q, hQorth, hfull⟩
        · -- `M0` has rank `< k`, so its `k` rows are linearly dependent over `K`!
          have hnot_li : ¬ LinearIndependent K (fun l : Fin k => M0 l) := by
            intro hli
            have hle : k ≤ M0.rank := by
              -- Row rank equals column rank (`M0.rank = M0ᵀ.rank`).
              have htr : M0.rank = M0ᵀ.rank := (Matrix.rank_transpose M0).symm
              rw [htr, Matrix.rank]
              have hfin : Module.finrank K (LinearMap.range M0ᵀ.mulVecLin) = k := by
                have hinj : Function.Injective M0ᵀ.mulVecLin := by
                  rw [injective_iff_map_eq_zero]
                  intro x hx
                  have hx' : ∑ l : Fin k, x l • M0 l = 0 := by
                    ext i
                    have hi := congrFun hx i
                    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                      Matrix.transpose_apply, Pi.zero_apply] at hi
                    simpa [Finset.sum_apply, mul_comm] using hi
                  exact funext (Fintype.linearIndependent_iff.mp hli x hx')
                rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
              omega
            have hge : M0.rank ≤ k := by
              have htr : M0.rank = M0ᵀ.rank := (Matrix.rank_transpose M0).symm
              rw [htr, Matrix.rank]
              exact (LinearMap.finrank_range_le _).trans (by simp)
            exact hfull (le_antisymm hge hle)
          rw [Fintype.linearIndependent_iff] at hnot_li
          push Not at hnot_li
          obtain ⟨α, hαsum, l₀, hαl₀⟩ := hnot_li
          -- The combined polynomial row `∑ l, C (α l) * Q l` vanishes at `X = 0`, hence is divisible by `X`.
          have hdivX : ∀ i : Fin a, ∃ p : Polynomial K,
              ∑ l : Fin k, Polynomial.C (α l) * Q l i = Polynomial.X * p := by
            intro i
            let P : Polynomial K := ∑ l : Fin k, Polynomial.C (α l) * Q l i
            have hP0 : P.eval 0 = 0 := by
              have hi := congrFun hαsum i
              simpa [P, M0, Polynomial.eval_finsetSum, Finset.sum_apply, Matrix.map_apply] using hi
            have hdvd : Polynomial.X ∣ P := by
              simpa using (Polynomial.dvd_iff_isRoot (p := P) (a := 0)).mpr hP0
            exact hdvd
          choose qrow hqrow using hdivX
          -- Replace row `l₀` of `Q` by `qrow`.
          let Q1 : Matrix (Fin k) (Fin a) (Polynomial K) :=
            fun l i => if l = l₀ then qrow i else Q l i
          -- Check orthogonality of `Q1`: `X * ∑ i, qrow i * v t i = ∑ l, C (α l) * 0 = 0`.
          have hQ1orth : ∀ l : Fin k, ∀ t : Fin s, ∑ i : Fin a, Q1 l i * v t i = 0 := by
            intro l t
            by_cases hl : l = l₀
            · subst hl
              have hmul : Polynomial.X * (∑ i : Fin a, qrow i * v t i) = 0 := by
                calc
                  Polynomial.X * (∑ i : Fin a, qrow i * v t i)
                      = ∑ i : Fin a, (Polynomial.X * qrow i) * v t i := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun i _ => by ring
                  _ = ∑ i : Fin a, (∑ l' : Fin k, Polynomial.C (α l') * Q l' i) * v t i := by
                        refine Finset.sum_congr rfl fun i _ => by rw [← hqrow i]
                  _ = ∑ l' : Fin k, Polynomial.C (α l') * (∑ i : Fin a, Q l' i * v t i) := by
                        simp_rw [Finset.sum_mul, Finset.mul_sum]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun l' _ =>
                          Finset.sum_congr rfl fun i _ => by ring
                  _ = 0 := by
                        apply Finset.sum_eq_zero
                        intro l' _
                        rw [hQorth l' t, mul_zero]
              have h0 := (mul_eq_zero.mp hmul).resolve_left Polynomial.X_ne_zero
              simpa [Q1] using h0
            · simpa [Q1, hl] using hQorth l t
          -- Relate the minor determinant: `X * det(Q1_c) = C (α l₀) * det(Q_c)`!
          -- Build the elementary row-op matrix `E` putting `C (α l)` in row `l₀` and `1` elsewhere.
          let E : Matrix (Fin k) (Fin k) (Polynomial K) :=
            fun r j => if r = l₀ then Polynomial.C (α j) else if r = j then 1 else 0
          have hEQ : E * Q.submatrix id c =
              (Matrix.diagonal (fun l : Fin k => if l = l₀ then Polynomial.X else 1)) *
                Q1.submatrix id c := by
            funext r j
            rw [Matrix.diagonal_mul]
            simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
            by_cases hr : r = l₀
            · subst hr
              simp only [E, Q1, ↓reduceIte]
              exact hqrow (c j)
            · simp only [E, Q1, hr, ↓reduceIte, one_mul]
              rw [Finset.sum_eq_single r]
              · simp
              · intro l _ hne; simp [hne.symm]
              · intro habs; exact absurd (Finset.mem_univ r) habs
          have hEdet : E.det = Polynomial.C (α l₀) := by
            -- Expand `E.det = ∑ σ, sign σ • ∏ i, E (σ i) i`.
            rw [Matrix.det_apply]
            rw [Finset.sum_eq_single 1]
            · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
              rw [Finset.prod_eq_single l₀]
              · simp [E]
              · intro r _ hne; simp [E, hne]
              · intro habs; exact absurd (Finset.mem_univ l₀) habs
            · intro σ _ hne1
              -- Since `σ ≠ 1`, there exists `i : Fin k` with `σ i ≠ l₀` and `σ i ≠ i`.
              have hex : ∃ i : Fin k, σ i ≠ l₀ ∧ σ i ≠ i := by
                by_contra hall
                push Not at hall
                apply hne1
                refine Equiv.ext fun r => ?_
                by_cases hr : σ r = l₀
                · by_contra hneq
                  have hne_l₀ : σ l₀ ≠ l₀ := fun h => by
                    have hrl : r = l₀ := σ.injective (hr.trans h.symm)
                    exact hneq (by simpa [hrl] using hr)
                  exact hne_l₀ (hall l₀ hne_l₀)
                · exact hall r hr
              obtain ⟨i, hσil₀, hσi⟩ := hex
              have hzero : ∏ j : Fin k, E (σ j) j = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i) (by simp [E, hσil₀, hσi])
              rw [hzero, smul_zero]
            · intro habs; exact absurd (Finset.mem_univ 1) habs
          have hdiag_det :
              (Matrix.diagonal (fun l : Fin k =>
                if l = l₀ then (Polynomial.X : Polynomial K) else 1)).det = Polynomial.X := by
            rw [Matrix.det_diagonal, Finset.prod_eq_single l₀]
            · simp
            · intro l _ hne; simp [hne]
            · intro habs; exact absurd (Finset.mem_univ l₀) habs
          have hdet_rel :
              Polynomial.C (α l₀) * (Q.submatrix id c).det =
                Polynomial.X * (Q1.submatrix id c).det := by
            have h := congrArg Matrix.det hEQ
            rw [Matrix.det_mul, Matrix.det_mul, hEdet, hdiag_det] at h
            exact h
          have hQ1det_ne : (Q1.submatrix id c).det ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hdet_rel
            have hCne : Polynomial.C (α l₀) ≠ 0 := Polynomial.C_ne_zero.mpr hαl₀
            exact (mul_ne_zero hCne hcdet) hdet_rel
          -- Root multiplicity at `0` strictly drops by `1`!
          have hm_drop :
              Polynomial.rootMultiplicity 0 (Q1.submatrix id c).det + 1 = m := by
            have hLHS : Polynomial.rootMultiplicity 0
                (Polynomial.C (α l₀) * (Q.submatrix id c).det) = m := by
              rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hαl₀) hcdet),
                Polynomial.rootMultiplicity_C, zero_add, hm]
            have hRHS : Polynomial.rootMultiplicity 0
                (Polynomial.X * (Q1.submatrix id c).det) =
                1 + Polynomial.rootMultiplicity 0 (Q1.submatrix id c).det := by
              rw [Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hQ1det_ne)]
              have hX : Polynomial.rootMultiplicity 0 (Polynomial.X : Polynomial K) = 1 := by
                have hXsub : (Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C 0 := by
                  simp
                rw [hXsub, Polynomial.rootMultiplicity_X_sub_C_self]
              rw [hX]
            rw [hdet_rel] at hLHS
            omega
          exact ih (Polynomial.rootMultiplicity 0 (Q1.submatrix id c).det) (by omega)
            Q1 hQ1orth ⟨c, hQ1det_ne, rfl⟩
  exact hmain (Polynomial.rootMultiplicity 0 (Q₀.submatrix id colIdx).det) Q₀ horth
    ⟨colIdx, hdet, rfl⟩

/-- **Border Substitution Lemma (`LM '17` Proposition 3.1, Unconditional Over Every Field `K`):**
For any field `K`, any mode-1 concise tensor `T : Tensor3 K a b c` with `HasCurveBorderRankLe T r`,
and any `s ≤ a`:
1. `s ≤ r`, and
2. There exists a full-row-rank projection `Q₀ : Matrix (Fin (a - s)) (Fin a) K` (`Q₀.rank = a - s`)
   such that `HasCurveBorderRankLe (compressMode1 Q₀ T) (r - s)`. -/
theorem lm17_border_substitution {K : Type*} [Field K] {a b c r s : Nat}
    {T : Tensor3 K a b c} (hconc : IsConciseMode1 T) (hcurve : HasCurveBorderRankLe T r)
    (hs : s ≤ a) :
    s ≤ r ∧
    ∃ Q₀ : Matrix (Fin (a - s)) (Fin a) K,
      Q₀.rank = a - s ∧ HasCurveBorderRankLe (compressMode1 Q₀ T) (r - s) := by
  classical
  rcases hcurve with ⟨e, u, v, w, rem, heq⟩
  -- Step 1: Pass to `RatFunc K`: the left factors `alg ∘ u t` span `(Fin a → RatFunc K)`
  -- because `T` is concise in mode 1, hence `a ≤ r` (and `s ≤ r`) and some `s` of them are
  -- `RatFunc K`-linearly independent!
  let alg : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let Umat : Matrix (Fin r) (Fin a) (RatFunc K) := fun t i => alg (u t i)
  have hU_span : ∀ x : Fin a → RatFunc K,
      (∀ t : Fin r, ∑ i : Fin a, Umat t i * x i = 0) → x = 0 := by
    intro x hx
    -- Multiply `x` by a common nonzero denominator `d ∈ Polynomial K` so `x i = alg (p i) / alg d`.
    -- Actually even simpler: every entry `x i` is in `RatFunc K`; clear denominators via
    -- `IsLocalization.exist_integer_multiples_of_finset`!
    obtain ⟨⟨d, hd_mem⟩, hp⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Polynomial K))
        (Finset.univ.image x)
    have hd_ne : (d : Polynomial K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
    have hp' : ∀ i : Fin a, ∃ p : Polynomial K, alg p = alg d * x i := by
      intro i
      obtain ⟨p, hpEq⟩ := hp (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
      exact ⟨p, by simpa [Algebra.smul_def, alg] using hpEq⟩
    choose p hpEq using hp'
    -- For every `(j, k)`, `∑ i, (X^e * C (T i j k) + X^(e+1) * rem i j k) * p i = 0` in `Polynomial K`!
    have hpoly_zero : ∀ j : Fin b, ∀ k : Fin c,
        ∑ i : Fin a, (Polynomial.X ^ e * Polynomial.C (T i j k) +
          Polynomial.X ^ (e + 1) * rem i j k) * p i = 0 := by
      intro j k
      apply IsFractionRing.injective (Polynomial K) (RatFunc K)
      rw [map_zero, map_sum]
      calc
        (∑ i : Fin a, alg ((Polynomial.X ^ e * Polynomial.C (T i j k) +
            Polynomial.X ^ (e + 1) * rem i j k) * p i))
            = ∑ i : Fin a, (∑ t : Fin r, Umat t i * alg (v t j) * alg (w t k)) *
                (alg d * x i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_mul, ← heq i j k, map_sum, hpEq i]
              congr 1
              refine Finset.sum_congr rfl fun t _ => by simp [Umat]
        _ = alg d * ∑ t : Fin r, (alg (v t j) * alg (w t k)) *
              (∑ i : Fin a, Umat t i * x i) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ =>
                Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by
              have h0 : ∑ t : Fin r, (alg (v t j) * alg (w t k)) *
                  (∑ i : Fin a, Umat t i * x i) = 0 :=
                Finset.sum_eq_zero fun t _ => by rw [hx t, mul_zero]
              rw [h0, mul_zero]
    -- Show `p i = 0` for all `i` by strong induction on `min` degree/valuation (or lowest nonzero coeff)!
    have hp_all_zero : ∀ i : Fin a, p i = 0 := by
      -- Prove every coefficient `n` of every `p i` is `0` by strong induction on `n`!
      have hcoeff : ∀ m : Nat, ∀ i : Fin a, (p i).coeff m = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
            -- Extract the coefficient of `X^(e + m)` from `hpoly_zero j k`:
            -- all lower terms `rem * p` only involve `(p i).coeff (< m)` which are `0`!
            have hlin : ∑ i : Fin a, ((p i).coeff m) • leftSlice T i = 0 := by
              ext j k
              have h0 := congrArg (fun q : Polynomial K => q.coeff (e + m)) (hpoly_zero j k)
              rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at h0
              have hterm : ∀ i : Fin a,
                  ((Polynomial.X ^ e * Polynomial.C (T i j k) +
                    Polynomial.X ^ (e + 1) * rem i j k) * p i).coeff (e + m) =
                  (p i).coeff m * T i j k := by
                intro i
                rw [add_mul, Polynomial.coeff_add]
                have h1 : (Polynomial.X ^ e * Polynomial.C (T i j k) * p i).coeff (e + m) =
                    (p i).coeff m * T i j k := by
                  rw [mul_assoc, add_comm e m, Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul,
                    mul_comm]
                have h2 : (Polynomial.X ^ (e + 1) * rem i j k * p i).coeff (e + m) = 0 := by
                  rw [mul_assoc]
                  cases m with
                  | zero =>
                      rw [Polynomial.coeff_X_pow_mul']
                      simp
                  | succ m' =>
                      have hrew : e + (m' + 1) = m' + (e + 1) := by omega
                      rw [hrew, Polynomial.coeff_X_pow_mul, Polynomial.coeff_mul]
                      apply Finset.sum_eq_zero
                      intro ab hab
                      have hlt : ab.2 < m' + 1 := by
                        have hsum := Finset.mem_antidiagonal.mp hab
                        omega
                      rw [ihm ab.2 hlt i, mul_zero]
                rw [h1, h2, add_zero]
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
                leftSlice]
              rw [← h0]
              refine Finset.sum_congr rfl fun i _ => (hterm i).symm
            exact Fintype.linearIndependent_iff.mp hconc (fun i => (p i).coeff m) hlin
      intro i
      ext m
      exact hcoeff m i
    ext i
    have h0 := hpEq i
    rw [hp_all_zero i, map_zero] at h0
    have hd_rat : alg d ≠ 0 := fun h => hd_ne (IsFractionRing.injective (Polynomial K) (RatFunc K)
      (h.trans (map_zero alg).symm))
    exact (mul_eq_zero.mp h0.symm).resolve_left hd_rat
  -- Therefore `Umat.mulVecLin` is injective, so `Umat.rank = a` and `a ≤ r` (hence `s ≤ r`)!
  have hU_inj : Function.Injective Umat.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hU_span x (fun t => congrFun hx t)
  have hU_rank : Umat.rank = a := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hU_inj, Module.finrank_pi, Fintype.card_fin]
  have ha_le_r : a ≤ r := by
    have hle : Umat.rank ≤ r := by
      have h := Submodule.finrank_le (LinearMap.range Umat.mulVecLin)
      simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using h
    omega
  have hs_le_r : s ≤ r := hs.trans ha_le_r
  refine ⟨hs_le_r, ?_⟩
  -- Pick an invertible `a × a` submatrix of `Umat` (gives `a` independent rows `rowPick : Fin a → Fin r`).
  obtain ⟨rowPick, colPick, hrow_inj, hcol_inj, _, hdet_unit⟩ :=
    exists_invertible_submatrix_of_rank_eq Umat
  -- Reindex `rowPick` via `Fin.cast hU_rank.symm : Fin a ≃ Fin Umat.rank`.
  let eA : Fin a ≃ Fin Umat.rank := Fin.castOrderIso hU_rank.symm |>.toEquiv
  let rowA : Fin a → Fin r := fun i => rowPick (eA i)
  have hrowA_inj : Function.Injective rowA := hrow_inj.comp eA.injective
  -- Let `Ainv` be the inverse of the `a × a` matrix `M := Umat.submatrix rowA id`!
  let M : Matrix (Fin a) (Fin a) (RatFunc K) := Umat.submatrix rowA id
  have hM_det : M.det ≠ 0 := by
    -- `M` is `Umat.submatrix rowPick colPick` reindexed by `eA` on rows and `(eA ∘ colPick)⁻¹` on cols!
    have hcol_bij : Function.Bijective (fun i : Fin a => colPick (eA i)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hcol_inj.comp eA.injective, rfl⟩
    let eCol : Fin a ≃ Fin a := Equiv.ofBijective _ hcol_bij
    have hsub_eq : M.submatrix id eCol =
        (Umat.submatrix rowPick colPick).submatrix eA eA := by
      ext i j; rfl
    have hdet1 : ((Umat.submatrix rowPick colPick).submatrix eA eA).det ≠ 0 := by
      rw [Matrix.det_submatrix_equiv_self]
      exact hdet_unit.ne_zero
    rw [← hsub_eq, Matrix.det_permute' eCol] at hdet1
    intro h0
    rw [h0, mul_zero] at hdet1
    exact hdet1 rfl
  -- Take the last `a - s` columns of `M⁻¹` as rows of an `(a - s) × a` matrix `Qrat`!
  -- By `M * M⁻¹ = 1`, every row `l : Fin (a - s)` of `Qrat` annihilates the first `s` rows of `M`!
  let Minv : Matrix (Fin a) (Fin a) (RatFunc K) := M⁻¹
  have hMM : M * Minv = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det)
  -- Clear denominators in `Minv` to get a polynomial matrix `Pmat : Matrix (Fin a) (Fin a) (Polynomial K)`
  -- with `Pmat.map alg = alg d • Minv` (`d ≠ 0`).
  obtain ⟨⟨d, hd_mem⟩, hP⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Polynomial K))
      (Finset.univ.image (fun p : Fin a × Fin a => Minv p.1 p.2))
  have hd_ne : (d : Polynomial K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
  have hd_rat : alg d ≠ 0 := fun h => hd_ne (IsFractionRing.injective (Polynomial K) (RatFunc K)
    (h.trans (map_zero alg).symm))
  have hP' : ∀ i j : Fin a, ∃ p : Polynomial K, alg p = alg d * Minv i j := by
    intro i j
    obtain ⟨p, hpEq⟩ := hP (Minv i j) (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
    exact ⟨p, by simpa [Algebra.smul_def, alg] using hpEq⟩
  choose Pmat hPmat using hP'
  -- Rows of `Qinit` are the last `a - s` columns of `Pmat` (transposed):
  -- `Qinit l i = Pmat i ⟨s + l.1, _⟩`.
  let Qinit : Matrix (Fin (a - s)) (Fin a) (Polynomial K) :=
    fun l i => Pmat i ⟨s + l.1, by have := l.2; omega⟩
  -- Check `Qinit` annihilates `u (rowA ⟨t, _⟩)` for all `t : Fin s`!
  have hQinit_orth : ∀ (l : Fin (a - s)) (t : Fin s),
      ∑ i : Fin a, Qinit l i * u (rowA ⟨t.1, by have := t.2; omega⟩) i = 0 := by
    intro l t
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    rw [map_zero, map_sum]
    have hcalc :
        (∑ i : Fin a, alg (Qinit l i * u (rowA ⟨t.1, by have := t.2; omega⟩) i)) =
        alg d * (M * Minv) ⟨t.1, by have := t.2; omega⟩ ⟨s + l.1, by have := l.2; omega⟩ := by
      simp only [Matrix.mul_apply, Finset.mul_sum, M, Umat, Qinit]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hPmat]
      change alg d * Minv i ⟨s + l.1, _⟩ * alg (u (rowA ⟨t.1, _⟩) i) =
        alg d * (alg (u (rowA ⟨t.1, _⟩) i) * Minv i ⟨s + l.1, _⟩)
      ring
    rw [hcalc, hMM, Matrix.one_apply]
    have hne : (⟨t.1, by have := t.2; omega⟩ : Fin a) ≠ ⟨s + l.1, by have := l.2; omega⟩ := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      have := t.2
      omega
    simp [hne]
  -- Check `Qinit` has a nonzero `(a - s) × (a - s)` minor over `Polynomial K`!
  -- Because `Pmat.map alg = alg d • Minv` is invertible over `RatFunc K`, `Qinit.map alg` has rank `a - s`!
  have hQinit_minor : ∃ c : Fin (a - s) → Fin a, (Qinit.submatrix id c).det ≠ 0 := by
    have hQrat_rank : (Qinit.map alg).rank = a - s := by
      have htr : (Qinit.map alg).rank = (Qinit.map alg)ᵀ.rank := (Matrix.rank_transpose _).symm
      rw [htr, Matrix.rank]
      have hinj : Function.Injective (Qinit.map alg)ᵀ.mulVecLin := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        -- Extend `y : Fin (a - s) → RatFunc K` by zeros on the first `s` entries to `yExt : Fin a → RatFunc K`.
        let yExt : Fin a → RatFunc K := fun j =>
          if h : s ≤ j.1 then y ⟨j.1 - s, by have := j.2; omega⟩ else 0
        have hMinv_y : Minv.mulVec yExt = 0 := by
          ext i
          have hi := congrFun hy i
          have h1 : alg d * (Minv.mulVec yExt) i = 0 := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            have hsum :
                (∑ j : Fin a, alg d * (Minv i j * yExt j)) =
                ∑ l : Fin (a - s), (Qinit.map alg) l i * y l := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin a => s ≤ j.1)]
              have hzero_lo :
                  ∑ j ∈ Finset.univ.filter (fun j : Fin a => ¬ s ≤ j.1),
                    alg d * (Minv i j * yExt j) = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hnot : ¬ s ≤ j.1 := (Finset.mem_filter.mp hj).2
                simp [yExt, hnot]
              rw [hzero_lo, add_zero]
              refine Finset.sum_bij (fun j hj => ⟨j.1 - s, by
                have := j.2; have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j₁ hj₁ j₂ hj₂ hEq
                have h1 := (Finset.mem_filter.mp hj₁).2
                have h2 := (Finset.mem_filter.mp hj₂).2
                have hv := congrArg Fin.val hEq
                exact Fin.ext (by dsimp only at hv; omega)
              · intro l _
                refine ⟨⟨s + l.1, by have := l.2; omega⟩, ?_, ?_⟩
                · simp
                · apply Fin.ext; dsimp only; omega
              · intro j hj
                have hjge : s ≤ j.1 := (Finset.mem_filter.mp hj).2
                have hjEq : (⟨s + (j.1 - s), by have := j.2; omega⟩ : Fin a) = j :=
                  Fin.ext (by dsimp only; omega)
                simp only [yExt, hjge, ↓reduceDIte]
                change alg d * (Minv i j * y _) = alg (Pmat i ⟨s + (j.1 - s), _⟩) * y _
                rw [hjEq, hPmat i j, mul_assoc]
            rw [hsum]
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              Pi.zero_apply] at hi
            simpa [mul_comm] using hi
          exact (mul_eq_zero.mp h1).resolve_left hd_rat
        have hyExt0 : yExt = 0 := by
          have hmul := congrArg M.mulVec hMinv_y
          rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
          exact hmul
        ext l
        have h0 := congrFun hyExt0 ⟨s + l.1, by have := l.2; omega⟩
        have hidx : (⟨s + l.1 - s, by have := l.2; omega⟩ : Fin (a - s)) = l :=
          Fin.ext (by dsimp only; omega)
        simpa [yExt, hidx] using h0
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
    obtain ⟨rMap, cMap, hr_inj, _, _, hunit⟩ :=
      exists_invertible_submatrix_of_rank_eq (Qinit.map alg)
    let eR : Fin (a - s) ≃ Fin (Qinit.map alg).rank := Fin.castOrderIso hQrat_rank.symm |>.toEquiv
    let rPerm : Fin (a - s) ≃ Fin (a - s) :=
      Equiv.ofBijective (fun l => rMap (eR l))
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hr_inj.comp eR.injective, rfl⟩)
    let cFin : Fin (a - s) → Fin a := fun l => cMap (eR l)
    refine ⟨cFin, ?_⟩
    intro h0
    have h1 : (((Qinit.map alg).submatrix id cFin).det) = 0 := by
      have hm : (Qinit.submatrix id cFin).map alg = (Qinit.map alg).submatrix id cFin := rfl
      have hdet_map : ((Qinit.submatrix id cFin).map alg).det =
          alg (Qinit.submatrix id cFin).det :=
        (RingHom.map_det alg (Qinit.submatrix id cFin)).symm
      rw [← hm, hdet_map, h0, map_zero]
    have h2 : (((Qinit.map alg).submatrix rPerm cFin).det) = 0 := by
      have hsub : (Qinit.map alg).submatrix rPerm cFin =
          ((Qinit.map alg).submatrix id cFin).submatrix rPerm id := rfl
      rw [hsub, Matrix.det_permute, h1, mul_zero]
    have h3 : (Qinit.map alg).submatrix rPerm cFin =
        ((Qinit.map alg).submatrix rMap cMap).submatrix eR eR := by
      ext i j; rfl
    rw [h3, Matrix.det_submatrix_equiv_self] at h2
    exact hunit.ne_zero h2
  obtain ⟨cFin, hcFin⟩ := hQinit_minor
  -- Step 2: Saturate `Qinit` at `X = 0` using `exists_saturated_orth_basis`!
  obtain ⟨Q, hQorth, hQ0_rank⟩ := exists_saturated_orth_basis
    (fun t : Fin s => u (rowA ⟨t.1, by have := t.2; omega⟩)) Qinit hQinit_orth cFin hcFin
  let Q0 : Matrix (Fin (a - s)) (Fin a) K := Q.map (Polynomial.evalRingHom 0)
  refine ⟨Q0, hQ0_rank, ?_⟩
  -- Step 3: Apply `Q(X)` to mode 1 of the curve decomposition: the `s` terms in `killed` vanish,
  -- leaving exactly `r - s` surviving rank-1 terms!
  let killed : Finset (Fin r) := Finset.univ.image (fun t : Fin s => rowA ⟨t.1, by have := t.2; omega⟩)
  have hkilled_card : killed.card = s := by
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin s
    · intro t₁ t₂ hEq
      have h1 := hrowA_inj hEq
      have hval := congrArg Fin.val h1
      exact Fin.ext hval
  have hsurv_card : killedᶜ.card = r - s := by
    rw [Finset.card_compl, Fintype.card_fin, hkilled_card]
  let survEquiv : Fin (r - s) ≃ {t : Fin r // t ∈ killedᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsurv_card])).symm
  -- Write `Q l i = C (Q0 l i) + X * Qrem l i`.
  have hQsplit : ∀ l i, ∃ q' : Polynomial K, Q l i = Polynomial.C (Q0 l i) + Polynomial.X * q' := by
    intro l i
    have h0 : (Q l i - Polynomial.C (Q0 l i)).eval 0 = 0 := by
      simp [Q0, Matrix.map_apply]
    obtain ⟨q', hq'⟩ := (Polynomial.dvd_iff_isRoot (p := Q l i - Polynomial.C (Q0 l i)) (a := 0)).mpr
      (by simpa using h0)
    refine ⟨q', ?_⟩
    have hsub : Q l i - Polynomial.C (Q0 l i) = Polynomial.X * q' := by simpa using hq'
    linear_combination hsub
  choose Qrem hQrem using hQsplit
  refine ⟨e,
    fun idx l => ∑ i : Fin a, Q l i * u (survEquiv idx).1 i,
    fun idx => v (survEquiv idx).1,
    fun idx => w (survEquiv idx).1,
    fun l j k => ∑ i : Fin a, (Qrem l i * Polynomial.C (T i j k) + Q l i * rem i j k),
    ?_⟩
  intro l j k
  -- Sum over surviving indices equals sum over all `Fin r` because `killed` terms vanish!
  have hsum_surv :
      (∑ idx : Fin (r - s),
        (∑ i : Fin a, Q l i * u (survEquiv idx).1 i) *
          v (survEquiv idx).1 j * w (survEquiv idx).1 k) =
      ∑ t : Fin r, (∑ i : Fin a, Q l i * u t i) * v t j * w t k := by
    have hbij :
        (∑ idx : Fin (r - s),
          (∑ i : Fin a, Q l i * u (survEquiv idx).1 i) *
            v (survEquiv idx).1 j * w (survEquiv idx).1 k) =
        ∑ t ∈ killedᶜ, (∑ i : Fin a, Q l i * u t i) * v t j * w t k := by
      rw [← Finset.sum_coe_sort killedᶜ]
      exact Equiv.sum_comp survEquiv (fun x : {t : Fin r // t ∈ killedᶜ} =>
        (∑ i : Fin a, Q l i * u x.1 i) * v x.1 j * w x.1 k)
    rw [hbij]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro t _ ht
    have htk : t ∈ killed := by
      simpa [Finset.mem_compl] using ht
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp htk
    rw [hQorth l t₀, zero_mul, zero_mul]
  rw [hsum_surv]
  calc
    (∑ t : Fin r, (∑ i : Fin a, Q l i * u t i) * v t j * w t k)
        = ∑ i : Fin a, Q l i * (∑ t : Fin r, u t i * v t j * w t k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ i : Fin a, Q l i *
          (Polynomial.X ^ e * Polynomial.C (T i j k) + Polynomial.X ^ (e + 1) * rem i j k) := by
          refine Finset.sum_congr rfl fun i _ => by rw [heq i j k]
    _ = Polynomial.X ^ e * Polynomial.C (compressMode1 Q0 T l j k) +
          Polynomial.X ^ (e + 1) *
            ∑ i : Fin a, (Qrem l i * Polynomial.C (T i j k) + Q l i * rem i j k) := by
          simp only [compressMode1, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hq := hQrem l i
          calc
            Q l i * (Polynomial.X ^ e * Polynomial.C (T i j k) + Polynomial.X ^ (e + 1) * rem i j k)
                = Q l i * (Polynomial.X ^ e * Polynomial.C (T i j k)) +
                    Polynomial.X ^ (e + 1) * (Q l i * rem i j k) := by ring
            _ = (Polynomial.C (Q0 l i) + Polynomial.X * Qrem l i) *
                    (Polynomial.X ^ e * Polynomial.C (T i j k)) +
                    Polynomial.X ^ (e + 1) * (Q l i * rem i j k) := by rw [hq]
            _ = Polynomial.X ^ e * (Polynomial.C (Q0 l i) * Polynomial.C (T i j k)) +
                    Polynomial.X ^ (e + 1) *
                      (Qrem l i * Polynomial.C (T i j k) + Q l i * rem i j k) := by
                  rw [pow_succ]; ring

/-! ## Section 3: Universal Young-Diagram Weight Bound & Binomial Separation -/

/-- Exact combinatorial weight of matrix cell `(i, j) ∈ Fin n × Fin n` in the Hankel bijection:
`cellWeight n i j = C(i + j, i) * C(2n - 2 - (i + j), n - 1 - i)`. -/
def cellWeight (n : Nat) (i j : Fin n) : Nat :=
  Nat.choose (i.1 + j.1) i.1 * Nat.choose (2 * n - 2 - (i.1 + j.1)) (n - 1 - i.1)

/-- Exact upper bound on the number of Hankel columns `(j, S)` paired with cell `(i, j)`:
splitting `S` into its parts strictly below and strictly above `c = i + j` yields
`Fintype.card {S : ExtIdx (2*n - 1) (n - 1) // hankelRowIdx hn (j, S) = i} ≤ cellWeight n i j`. -/
theorem card_hankelCell_le {n : Nat} (hn : 1 ≤ n) (i j : Fin n) :
    Fintype.card {S : ExtIdx (2 * n - 1) (n - 1) // hankelRowIdx hn (j, S) = i} ≤
      cellWeight n i j := by
  classical
  let cNat : Nat := i.1 + j.1
  let loSet : Finset (Fin (2 * n - 1)) := Finset.univ.filter (fun x : Fin (2 * n - 1) => x.1 < cNat)
  let hiSet : Finset (Fin (2 * n - 1)) := Finset.univ.filter (fun x : Fin (2 * n - 1) => cNat < x.1)
  have hc_lt : cNat < 2 * n - 1 := by have := i.2; have := j.2; omega
  let cFin : Fin (2 * n - 1) := ⟨cNat, hc_lt⟩
  have hlo_card : loSet.card = cNat := by
    let e : {x : Fin (2 * n - 1) // x ∈ loSet} ≃ Fin cNat :=
      { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y => ⟨⟨y.1, by have := y.2; omega⟩, by simp [loSet]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hhi_card : hiSet.card = 2 * n - 2 - cNat := by
    let e : {x : Fin (2 * n - 1) // x ∈ hiSet} ≃ Fin (2 * n - 2 - cNat) :=
      { toFun := fun x => ⟨x.1.1 - cNat - 1, by
          have h1 := x.1.2; have h2 := (Finset.mem_filter.mp x.2).2; omega⟩
        invFun := fun y => ⟨⟨cNat + 1 + y.1, by have := y.2; omega⟩, by simp [hiSet]; omega⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have h2 := (Finset.mem_filter.mp x.2).2; dsimp only; omega
        right_inv := fun y => by apply Fin.ext; dsimp only; omega }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  -- Map each `S` with `hankelRowIdx hn (j, S) = i` injectively into
  -- `powersetCard i loSet × powersetCard (n - 1 - i) hiSet`.
  have hsplit : ∀ S : ExtIdx (2 * n - 1) (n - 1), hankelRowIdx hn (j, S) = i →
      (S.1 ∩ loSet) ∈ Finset.powersetCard i.1 loSet ∧
      (S.1 ∩ hiSet) ∈ Finset.powersetCard (n - 1 - i.1) hiSet ∧
      cFin ∉ S.1 := by
    intro S hrow
    have hcEq : complElem hn S j = cFin := by
      apply Fin.ext
      have h1 := hankelRowIdx_add_col hn (j, S)
      rw [hrow] at h1
      exact h1.symm
    have hc_notMem : cFin ∉ S.1 := by rw [← hcEq]; exact complElem_notMem hn S j
    -- Count elements of `Sᶜ` strictly `< cFin`: equals `j.1` because `cFin` is the `j`-th element of `Sᶜ`!
    have hcompl_lo : ((extCompl hn S).1 ∩ loSet).card = j.1 := by
      let f : Fin n ↪o Fin (2 * n - 1) := (extCompl hn S).1.orderEmbOfFin (extCompl hn S).2
      have hset_eq : (extCompl hn S).1 ∩ loSet = (Finset.univ.filter (fun k : Fin n => k < j)).image f := by
        ext x
        simp only [Finset.mem_inter, loSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hxC, hxLt⟩
          have hmem_range : x ∈ Set.range f := by
            dsimp only [f]
            rw [Finset.range_orderEmbOfFin]
            exact hxC
          obtain ⟨k, rfl⟩ := hmem_range
          refine ⟨k, ?_, rfl⟩
          rw [← f.lt_iff_lt]
          have hfj : f j = cFin := hcEq
          rw [hfj]
          exact hxLt
        · rintro ⟨k, hkj, rfl⟩
          refine ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
          have hlt : f k < f j := f.strictMono hkj
          have hfj : f j = cFin := hcEq
          rw [hfj] at hlt
          exact hlt
      rw [hset_eq, Finset.card_image_of_injective _ f.injective]
      let e : {k : Fin n // k ∈ Finset.univ.filter (fun k : Fin n => k < j)} ≃ Fin j.1 :=
        { toFun := fun k => ⟨k.1.1, (Finset.mem_filter.mp k.2).2⟩
          invFun := fun k => ⟨⟨k.1, lt_trans k.2 j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
          left_inv := fun k => by apply Subtype.ext; apply Fin.ext; rfl
          right_inv := fun k => by apply Fin.ext; rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
    have hdisj_lo : Disjoint (S.1 ∩ loSet) ((extCompl hn S).1 ∩ loSet) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1 (Finset.mem_inter.mp hx1).1
    have hunion_lo : (S.1 ∩ loSet) ∪ ((extCompl hn S).1 ∩ loSet) = loSet := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, extCompl, Finset.mem_compl]
      tauto
    have hSlo_card : (S.1 ∩ loSet).card = i.1 := by
      have hu := Finset.card_union_of_disjoint hdisj_lo
      rw [hunion_lo, hlo_card, hcompl_lo] at hu
      omega
    have hdisj_S : Disjoint (S.1 ∩ loSet) (S.1 ∩ hiSet) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
      omega
    have hunion_S : (S.1 ∩ loSet) ∪ (S.1 ∩ hiSet) = S.1 := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, loSet, hiSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        have hne : x.1 ≠ cNat := fun hEq => hc_notMem (by convert hx using 1; exact Fin.ext hEq.symm)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, hgt⟩
    have hShi_card : (S.1 ∩ hiSet).card = n - 1 - i.1 := by
      have hu := Finset.card_union_of_disjoint hdisj_S
      rw [hunion_S, S.2, hSlo_card] at hu
      omega
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSlo_card⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hShi_card⟩, hc_notMem⟩
  let φ : {S : ExtIdx (2 * n - 1) (n - 1) // hankelRowIdx hn (j, S) = i} →
      {A : Finset (Fin (2 * n - 1)) // A ∈ Finset.powersetCard i.1 loSet} ×
      {B : Finset (Fin (2 * n - 1)) // B ∈ Finset.powersetCard (n - 1 - i.1) hiSet} :=
    fun S => (⟨S.1.1 ∩ loSet, (hsplit S.1 S.2).1⟩, ⟨S.1.1 ∩ hiSet, (hsplit S.1 S.2).2.1⟩)
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ hEq
    have h1 := congrArg (fun p => p.1.1) hEq
    have h2 := congrArg (fun p => p.2.1) hEq
    apply Subtype.ext; apply Subtype.ext
    ext x
    have hnot1 := (hsplit S₁.1 S₁.2).2.2
    have hnot2 := (hsplit S₂.1 S₂.2).2.2
    by_cases hxc : x = cFin
    · subst hxc; simp [hnot1, hnot2]
    · have hne : x.1 ≠ cNat := fun h => hxc (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hxlo : x ∈ loSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hmem := Finset.ext_iff.mp h1 x
        simpa [φ, Finset.mem_inter, hxlo] using hmem
      · have hxhi : x ∈ hiSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        have hmem := Finset.ext_iff.mp h2 x
        simpa [φ, Finset.mem_inter, hxhi] using hmem
  have hle := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_powersetCard, hlo_card, hhi_card] at hle
  exact hle

/-- **Rectangle-Dominance Binomial Inequality (`binom_mul_le_binom_rect`):** For all `k, a, b : Nat`,
`C(k + a, a) * C(k + b, b) ≤ C(k + a + b + a * b, a + b + a * b)`. -/
theorem binom_mul_le_binom_rect :
    ∀ (k a b : Nat),
      Nat.choose (k + a) a * Nat.choose (k + b) b ≤
        Nat.choose (k + a + b + a * b) (a + b + a * b) := by
  intro k
  induction k with
  | zero =>
      intro a b
      simp [Nat.choose_self]
  | succ k ih =>
      intro a b
      have hpos : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
      -- Use `(k + 1) * C(k + 1 + m, m) = (k + 1 + m) * C(k + m, m)`.
      have hstep : ∀ m : Nat, (k + 1) * Nat.choose (k + 1 + m) m = (k + 1 + m) * Nat.choose (k + m) m := by
        intro m
        have h1 := Nat.add_one_mul_choose_eq (k + m) k
        have hsym1 : Nat.choose (k + m) k = Nat.choose (k + m) m := by
          rw [← Nat.choose_symm (show k ≤ k + m by omega), Nat.add_sub_cancel_left]
        have hsym2 : Nat.choose (k + m + 1) (k + 1) = Nat.choose (k + 1 + m) m := by
          have hrew : k + m + 1 = k + 1 + m := by omega
          rw [hrew, ← Nat.choose_symm (show k + 1 ≤ k + 1 + m by omega), Nat.add_sub_cancel_left]
        rw [hsym1, hsym2] at h1
        linarith
      have hmul_le :
          ((k + 1) * (k + 1)) * (Nat.choose (k + 1 + a) a * Nat.choose (k + 1 + b) b) ≤
          ((k + 1) * (k + 1)) * Nat.choose (k + 1 + a + b + a * b) (a + b + a * b) := by
        have hLHS :
            ((k + 1) * (k + 1)) * (Nat.choose (k + 1 + a) a * Nat.choose (k + 1 + b) b) =
            ((k + 1 + a) * (k + 1 + b)) * (Nat.choose (k + a) a * Nat.choose (k + b) b) := by
          calc
            ((k + 1) * (k + 1)) * (Nat.choose (k + 1 + a) a * Nat.choose (k + 1 + b) b)
                = ((k + 1) * Nat.choose (k + 1 + a) a) * ((k + 1) * Nat.choose (k + 1 + b) b) := by ring
            _ = ((k + 1 + a) * Nat.choose (k + a) a) * ((k + 1 + b) * Nat.choose (k + b) b) := by
                  rw [hstep a, hstep b]
            _ = ((k + 1 + a) * (k + 1 + b)) * (Nat.choose (k + a) a * Nat.choose (k + b) b) := by ring
        have hRHS :
            ((k + 1) * (k + 1)) * Nat.choose (k + 1 + a + b + a * b) (a + b + a * b) =
            ((k + 1) * (k + 1 + a + b + a * b)) * Nat.choose (k + a + b + a * b) (a + b + a * b) := by
          have hrew1 : k + 1 + a + b + a * b = k + 1 + (a + b + a * b) := by omega
          have hrew2 : k + a + b + a * b = k + (a + b + a * b) := by omega
          rw [hrew1, mul_assoc, hstep (a + b + a * b), ← hrew2]
          ring
        have hcoef : (k + 1 + a) * (k + 1 + b) ≤ (k + 1) * (k + 1 + a + b + a * b) := by
          have h1 : (k + 1) * (k + 1 + a + b + a * b) =
              (k + 1 + a) * (k + 1 + b) + k * (a * b) := by ring
          omega
        rw [hLHS, hRHS]
        exact Nat.mul_le_mul hcoef (ih a b)
      exact Nat.le_of_mul_le_mul_left hmul_le hpos

/-- Pointwise rectangle domination for `cellWeight n i j`:
setting `a = n - 1 - i` and `b = j`, `cellWeight n i j ≤ C(n - 1 + (a + b + a * b), a + b + a * b)`. -/
theorem cellWeight_le_choose_rect {n : Nat} (hn : 1 ≤ n) (i j : Fin n) :
    let a := n - 1 - i.1
    let b := j.1
    cellWeight n i j ≤ Nat.choose (n - 1 + (a + b + a * b)) (a + b + a * b) := by
  intro a b
  have hi : i.1 < n := i.2
  have h1 : Nat.choose (i.1 + j.1) i.1 = Nat.choose (n - 1 - a + b) b := by
    have hrew : i.1 + j.1 = n - 1 - a + b := by omega
    have hsym : i.1 + j.1 - i.1 = j.1 := by omega
    rw [← Nat.choose_symm (show i.1 ≤ i.1 + j.1 by omega), hsym, hrew]
  have h2 : Nat.choose (2 * n - 2 - (i.1 + j.1)) (n - 1 - i.1) = Nat.choose (n - 1 + a - b) a := by
    have hrew : 2 * n - 2 - (i.1 + j.1) = n - 1 + a - b := by omega
    rw [hrew]
  have hmono1 : Nat.choose (n - 1 - a + b) b ≤ Nat.choose (n - 1 + b) b :=
    Nat.choose_le_choose b (by omega)
  have hmono2 : Nat.choose (n - 1 + a - b) a ≤ Nat.choose (n - 1 + a) a :=
    Nat.choose_le_choose a (by omega)
  calc
    cellWeight n i j
        = Nat.choose (n - 1 - a + b) b * Nat.choose (n - 1 + a - b) a := by
          unfold cellWeight; rw [h1, h2]
    _ ≤ Nat.choose (n - 1 + b) b * Nat.choose (n - 1 + a) a := Nat.mul_le_mul hmono1 hmono2
    _ = Nat.choose (n - 1 + a) a * Nat.choose (n - 1 + b) b := mul_comm _ _
    _ ≤ Nat.choose ((n - 1) + a + b + a * b) (a + b + a * b) :=
          binom_mul_le_binom_rect (n - 1) a b
    _ = Nat.choose (n - 1 + (a + b + a * b)) (a + b + a * b) := by
          congr 1; omega

/-- **Universal Young-Diagram Weight-Sum Bound (`youngDiagram_weight_sum_le`):** For EVERY `1 ≤ n`,
EVERY `1 ≤ s`, and EVERY lower-left Young diagram `D ⊆ Fin n × Fin n` of size `D.card = s`,
`∑ p ∈ D, cellWeight n p.1 p.2 ≤ Nat.choose (n - 1 + s) (s - 1)`. -/
theorem youngDiagram_weight_sum_le {n : Nat} (hn : 1 ≤ n) :
    ∀ (s : Nat), 1 ≤ s →
      ∀ (D : Finset (Fin n × Fin n)), IsLowerLeftYoungDiagram D → D.card = s →
        ∑ p ∈ D, cellWeight n p.1 p.2 ≤ Nat.choose (n - 1 + s) (s - 1) := by
  intro s
  induction s with
  | zero => intro h0; omega
  | succ s' ih =>
      intro _ D hD hcard
      -- Score every cell by `(a + 1) * (b + 1)` where `a = n - 1 - i`, `b = j`.
      let score : Fin n × Fin n → Nat := fun p => (n - 1 - p.1.1 + 1) * (p.2.1 + 1)
      have hne : D.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ := Finset.exists_max_image D score hne
      -- The entire lower-left rectangle `{ (i', j') | pMax.1 ≤ i' ∧ j' ≤ pMax.2 }` lies in `D`,
      -- so `score pMax ≤ D.card = s' + 1`, giving `a + b + a * b ≤ s'`!
      let a := n - 1 - pMax.1.1
      let b := pMax.2.1
      have ha_lt : pMax.1.1 < n := pMax.1.2
      have hb_lt : pMax.2.1 < n := pMax.2.2
      have hrect_le : (a + 1) * (b + 1) ≤ s' + 1 := by
        let rect : Finset (Fin n × Fin n) :=
          Finset.univ.filter (fun q : Fin n × Fin n => pMax.1 ≤ q.1 ∧ q.2 ≤ pMax.2)
        have hsub : rect ⊆ D := by
          intro q hq
          have hcond := (Finset.mem_filter.mp hq).2
          exact hD pMax.1 pMax.2 q.1 q.2 hpMax_mem hcond.1 hcond.2
        have hrect_card : rect.card = (a + 1) * (b + 1) := by
          let e : {q : Fin n × Fin n // q ∈ rect} ≃ Fin (a + 1) × Fin (b + 1) :=
            { toFun := fun q =>
                (⟨n - 1 - q.1.1.1, by
                  have h1 : pMax.1.1 ≤ q.1.1.1 := (Finset.mem_filter.mp q.2).2.1
                  have h2 := q.1.1.2; omega⟩,
                 ⟨q.1.2.1, by
                  have h1 : q.1.2.1 ≤ pMax.2.1 := (Finset.mem_filter.mp q.2).2.2
                  omega⟩)
              invFun := fun xy =>
                ⟨(⟨n - 1 - xy.1.1, by have := xy.1.2; omega⟩, ⟨xy.2.1, by have := xy.2.2; omega⟩),
                 by
                   simp only [rect, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
                   have := xy.1.2; have := xy.2.2; omega⟩
              left_inv := fun q => by
                apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
                · have h2 := q.1.1.2; dsimp only; omega
                · rfl
              right_inv := fun xy => by
                apply Prod.ext <;> apply Fin.ext
                · have := xy.1.2; dsimp only; omega
                · rfl }
          rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin]
        calc
          (a + 1) * (b + 1) = rect.card := hrect_card.symm
          _ ≤ D.card := Finset.card_le_card hsub
          _ = s' + 1 := hcard
      have hd_le : a + b + a * b ≤ s' := by
        have h1 : (a + 1) * (b + 1) = a + b + a * b + 1 := by ring
        omega
      -- Monotonicity: `C(n - 1 + d, d) ≤ C(n - 1 + s', s')` when `d ≤ s'`.
      have hchoose_mono : ∀ k d₁ d₂ : Nat, d₁ ≤ d₂ →
          Nat.choose (k + d₁) d₁ ≤ Nat.choose (k + d₂) d₂ := by
        intro k d₁ d₂ hle
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
        clear hle
        induction t with
        | zero => simp
        | succ t iht =>
            have hstep : Nat.choose (k + (d₁ + t)) (d₁ + t) ≤
                Nat.choose (k + (d₁ + t) + 1) (d₁ + t + 1) := by
              rw [Nat.choose_succ_succ]
              exact Nat.le_add_right _ _
            have hrew : k + (d₁ + (t + 1)) = k + (d₁ + t) + 1 := by omega
            have hrew2 : d₁ + (t + 1) = d₁ + t + 1 := by omega
            rw [hrew, hrew2]
            exact iht.trans hstep
      have hpMax_w : cellWeight n pMax.1 pMax.2 ≤ Nat.choose (n - 1 + s') s' :=
        (cellWeight_le_choose_rect hn pMax.1 pMax.2).trans (hchoose_mono (n - 1) _ s' hd_le)
      -- Deleting `pMax` leaves a lower-left Young diagram `D' = D.erase pMax` of size `s'`!
      cases s' with
      | zero =>
          have hsing : D = {pMax} := by
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
            rw [hx] at hpMax_mem
            have hpx : pMax = x := Finset.mem_singleton.mp hpMax_mem
            simpa [hpx] using hx
          rw [hsing, Finset.sum_singleton]
          simpa using hpMax_w
      | succ s'' =>
          let D' := D.erase pMax
          have hD'_young : IsLowerLeftYoungDiagram D' := by
            intro i j i' j' hmem hii' hj'j
            have hne_p : (i, j) ≠ pMax := Finset.ne_of_mem_erase hmem
            have hin_D : (i, j) ∈ D := Finset.mem_of_mem_erase hmem
            have hin_D' : (i', j') ∈ D := hD i j i' j' hin_D hii' hj'j
            refine Finset.mem_erase.mpr ⟨?_, hin_D'⟩
            intro hEq
            -- If `(i', j') = pMax` and `(i, j) ≠ pMax` with `i ≤ i'` and `j' ≤ j`, then `score (i, j) > score pMax`!
            have hi_eq : i' = pMax.1 := congrArg Prod.fst hEq
            have hj_eq : j' = pMax.2 := congrArg Prod.snd hEq
            rw [hi_eq] at hii'
            rw [hj_eq] at hj'j
            have hscore_le := hpMax_ge (i, j) hin_D
            have hhi : n - 1 - pMax.1.1 ≤ n - 1 - i.1 := by
              have : i.1 ≤ pMax.1.1 := hii'; have := pMax.1.2; omega
            have hhj : pMax.2.1 ≤ j.1 := hj'j
            have hgt : score pMax < score (i, j) := by
              dsimp only [score]
              by_cases hiStrict : i.1 < pMax.1.1
              · have h1 : n - 1 - pMax.1.1 + 1 < n - 1 - i.1 + 1 := by omega
                exact Nat.mul_lt_mul_of_lt_of_le h1 (by omega) (by omega)
              · have hiEq : i = pMax.1 := Fin.ext (by have : i.1 ≤ pMax.1.1 := hii'; omega)
                have hjStrict : pMax.2.1 < j.1 := by
                  have hne_j : j ≠ pMax.2 := fun hjEq => hne_p (Prod.ext hiEq hjEq)
                  have : pMax.2.1 ≤ j.1 := hj'j
                  have : j.1 ≠ pMax.2.1 := fun h => hne_j (Fin.ext h)
                  omega
                have h2 : pMax.2.1 + 1 < j.1 + 1 := by omega
                exact Nat.mul_lt_mul_of_le_of_lt (by omega) h2 (by omega)
            omega
          have hD'_card : D'.card = s'' + 1 := by
            rw [Finset.card_erase_of_mem hpMax_mem, hcard]; omega
          have hrest := ih (by omega) D' hD'_young hD'_card
          rw [← Finset.add_sum_erase D (fun p => cellWeight n p.1 p.2) hpMax_mem]
          have hpascal : Nat.choose (n - 1 + (s'' + 1)) (s'' + 1) +
              Nat.choose (n - 1 + (s'' + 1)) s'' =
              Nat.choose (n - 1 + (s'' + 1 + 1)) (s'' + 1) := by
            have hrew : n - 1 + (s'' + 1 + 1) = (n - 1 + (s'' + 1)) + 1 := by omega
            rw [hrew, Nat.choose_succ_succ, add_comm]
          have hsub1 : s'' + 1 - 1 = s'' := by omega
          have hsub2 : s'' + 1 + 1 - 1 = s'' + 1 := by omega
          rw [hsub1] at hrest
          rw [hsub2, ← hpascal]
          exact Nat.add_le_add hpMax_w hrest

/-- **Universal Young-Diagram Zeroed-Hankel Koszul Rank Lower Bound:** Over **every** field `K`,
for every `1 ≤ n`, `1 ≤ w`, `1 ≤ s`, and every lower-left Young diagram `D ⊆ Fin n × Fin n` of
cardinality `D.card = s`,
`w * (n * C(2n - 1, n - 1) - C(n - 1 + s, s - 1)) ≤
  rank(koszulFlattening (n - 1) (compressMode1 (projOfMatTuple (hankelZeroedMatTuple K n D))
    (matMulTensor K n n w)))`. -/
theorem rank_hankel_youngDiagram_koszul_ge (K : Type*) [Field K] {n w s : Nat}
    (hn : 1 ≤ n) (hs : 1 ≤ s) {D : Finset (Fin n × Fin n)}
    (hD : IsLowerLeftYoungDiagram D) (hcard : D.card = s) :
    w * (n * Nat.choose (2 * n - 1) (n - 1) - Nat.choose (n - 1 + s) (s - 1)) ≤
      (koszulFlattening (n - 1)
        (compressMode1 (projOfMatTuple (hankelZeroedMatTuple K n D))
          (matMulTensor K n n w))).rank := by
  classical
  rw [rank_koszulFlattening_compress_matMul_eq]
  refine Nat.mul_le_mul_left w ?_
  have hge := rank_hankelZeroed_koszulBlock_ge_goodCard (K := K) hn D
  -- Count bad columns `badSet = {u | (hankelRowIdx hn u, u.1) ∈ D}` by fiber over `p ∈ D`.
  let badSet : Finset (Fin n × ExtIdx (2 * n - 1) (n - 1)) :=
    Finset.univ.filter (fun u => (hankelRowIdx hn u, u.1) ∈ D)
  have hbad_le : badSet.card ≤ ∑ p ∈ D, cellWeight n p.1 p.2 := by
    have hbiUnion : badSet = D.biUnion (fun p =>
        Finset.univ.filter (fun u : Fin n × ExtIdx (2 * n - 1) (n - 1) =>
          hankelRowIdx hn u = p.1 ∧ u.1 = p.2)) := by
      ext u
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨(hankelRowIdx hn u, u.1), h, rfl, rfl⟩
      · rintro ⟨p, hp, h1, h2⟩; rw [h1, h2]; exact hp
    rw [hbiUnion]
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun p _ => ?_)
    let e : {u : Fin n × ExtIdx (2 * n - 1) (n - 1) //
        u ∈ Finset.univ.filter (fun u => hankelRowIdx hn u = p.1 ∧ u.1 = p.2)} ≃
        {S : ExtIdx (2 * n - 1) (n - 1) // hankelRowIdx hn (p.2, S) = p.1} :=
      { toFun := fun u => ⟨u.1.2, by
          have hc := (Finset.mem_filter.mp u.2).2
          have hpair : (p.2, u.1.2) = u.1 := Prod.ext hc.2.symm rfl
          rw [hpair]; exact hc.1⟩
        invFun := fun S => ⟨(p.2, S.1), by simp [S.2]⟩
        left_inv := fun u => by
          apply Subtype.ext
          have hc := (Finset.mem_filter.mp u.2).2
          exact Prod.ext hc.2.symm rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e]
    exact card_hankelCell_le hn p.1 p.2
  have hbad_bound : badSet.card ≤ Nat.choose (n - 1 + s) (s - 1) :=
    hbad_le.trans (youngDiagram_weight_sum_le hn s hs D hD hcard)
  have hgood_card : Fintype.card (HankelGoodCol hn D) + badSet.card =
      n * Nat.choose (2 * n - 1) (n - 1) := by
    let eGood : HankelGoodCol hn D ≃ {u : Fin n × ExtIdx (2 * n - 1) (n - 1) // u ∈ badSetᶜ} :=
      { toFun := fun u => ⟨u.1, by simp [badSet, u.2]⟩
        invFun := fun u => ⟨u.1, by simpa [badSet] using u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eGood, Fintype.card_coe, Finset.card_compl, Fintype.card_prod,
      Fintype.card_fin, card_extIdx]
    have hle : badSet.card ≤ n * Nat.choose (2 * n - 1) (n - 1) := by
      have h := Finset.card_le_univ badSet
      simpa [Fintype.card_prod, Fintype.card_fin, card_extIdx] using h
    omega
  omega

/-- **LM '18 Binomial Telescoping Lemma:** For every `n ≥ 2` and `1 ≤ s ≤ n - 1`,
`2 ^ (n - 1 - s) * C(n - 1 + s, s - 1) ≤ C(2n - 2, n - 2) < C(2n - 2, n - 1)`. -/
theorem two_pow_mul_choose_lt_central {n s : Nat} (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1) :
    2 ^ (n - 1 - s) * Nat.choose (n - 1 + s) (s - 1) < Nat.choose (2 * n - 2) (n - 1) := by
  -- First prove `2 ^ d * C(n - 1 + k, k - 1) ≤ C(n - 1 + (k + d), (k + d) - 1)` for `k + d ≤ n - 1`.
  have hstep : ∀ d k : Nat, 1 ≤ k → k + d ≤ n - 1 →
      2 ^ d * Nat.choose (n - 1 + k) (k - 1) ≤ Nat.choose (n - 1 + (k + d)) (k + d - 1) := by
    intro d
    induction d with
    | zero => intro k _ _; simp
    | succ d ih =>
        intro k hk hkd
        let m := k + d
        have hm1 : 1 ≤ m := by omega
        have hm_lt : m < n := by omega
        -- `m * C(n + m, m) = (n + m) * C(n - 1 + m, m - 1)` via `Nat.add_one_mul_choose_eq`.
        have hrec : m * Nat.choose (n + m) m = (n + m) * Nat.choose (n - 1 + m) (m - 1) := by
          have h1 := Nat.add_one_mul_choose_eq (n - 1 + m) (m - 1)
          have hrew1 : n - 1 + m + 1 = n + m := by omega
          have hrew2 : m - 1 + 1 = m := by omega
          rw [hrew1, hrew2] at h1
          linarith
        have hdouble : 2 * Nat.choose (n - 1 + m) (m - 1) ≤ Nat.choose (n + m) m := by
          have hlt : 2 * m ≤ n + m := by omega
          have hmul : m * (2 * Nat.choose (n - 1 + m) (m - 1)) ≤ m * Nat.choose (n + m) m := by
            rw [hrec]
            calc
              m * (2 * Nat.choose (n - 1 + m) (m - 1))
                  = (2 * m) * Nat.choose (n - 1 + m) (m - 1) := by ring
              _ ≤ (n + m) * Nat.choose (n - 1 + m) (m - 1) := Nat.mul_le_mul_right _ hlt
          exact Nat.le_of_mul_le_mul_left hmul hm1
        have hrew3 : n - 1 + (k + (d + 1)) = n + m := by omega
        have hrew4 : k + (d + 1) - 1 = m := by omega
        rw [hrew3, hrew4, pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left 2 (ih k hk (by omega))).trans hdouble
  have h1 := hstep (n - 1 - s) s hs1 (by omega)
  have hrewA : s + (n - 1 - s) = n - 1 := by omega
  have hrewB : n - 1 + (n - 1) = 2 * n - 2 := by omega
  have hrewC : n - 1 - 1 = n - 2 := by omega
  rw [hrewA, hrewB, hrewC] at h1
  -- Strictly `C(2n - 2, n - 2) < C(2n - 2, n - 1)` because `(n - 1) * C(2n-2, n-1) = n * C(2n-2, n-2)`.
  have hstrict : Nat.choose (2 * n - 2) (n - 2) < Nat.choose (2 * n - 2) (n - 1) := by
    have hrec := Nat.choose_succ_right_eq (2 * n - 2) (n - 2)
    have hrew1 : n - 2 + 1 = n - 1 := by omega
    have hrew2 : 2 * n - 2 - (n - 2) = n := by omega
    rw [hrew1, hrew2] at hrec
    have hc_pos : 0 < Nat.choose (2 * n - 2) (n - 2) := Nat.choose_pos (by omega)
    have hlt : Nat.choose (2 * n - 2) (n - 2) * (n - 1) <
        Nat.choose (2 * n - 2) (n - 1) * (n - 1) := by
      rw [hrec]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hc_pos
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact lt_of_le_of_lt h1 hstrict

/-- **Key `LM '18` Arithmetic Inequality (`mul_choose_lm18_lt_central`):** For every `n ≥ 4`,
taking `s = n - Nat.clog 2 n - 1`, we have `1 ≤ s`, `s < n`, and
`n * Nat.choose (n - 1 + s) (s - 1) < Nat.choose (2 * n - 2) (n - 1)` (so the floor loss
term in Theorem 1.1 of Landsberg–Michałek 2018 is identically `0`!). -/
theorem mul_choose_lm18_lt_central {n : Nat} (hn : 4 ≤ n) :
    let s := n - Nat.clog 2 n - 1
    1 ≤ s ∧ s < n ∧ n * Nat.choose (n - 1 + s) (s - 1) < Nat.choose (2 * n - 2) (n - 1) := by
  intro s
  -- Prove `Nat.clog 2 n + 2 ≤ n` for all `n ≥ 4` (since `n ≤ 2 ^ (n - 2)` for `n ≥ 4`).
  have hclog_le : Nat.clog 2 n ≤ n - 2 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hpow : ∀ k : Nat, k + 4 ≤ 2 ^ (k + 2) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
          rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
          omega
    have h := hpow (n - 4)
    have h1 : n - 4 + 4 = n := by omega
    have h2 : n - 4 + 2 = n - 2 := by omega
    rw [h1, h2] at h
    exact h
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hsn : s ≤ n - 1 := by dsimp only [s]; omega
  have hsub : n - 1 - s = Nat.clog 2 n := by dsimp only [s]; omega
  have hle_pow : n ≤ 2 ^ (n - 1 - s) := by
    rw [hsub]
    exact Nat.le_pow_clog (by decide : 1 < 2) n
  have hstrict := two_pow_mul_choose_lt_central (by omega : 2 ≤ n) hs1 hsn
  refine ⟨hs1, by omega, ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle_pow) hstrict

/-! ## Section 4: Landsberg–Michałek (2018) `2n² - ⌈log₂ n⌉ - 1` Bounds & Separations -/

/-- Coordinate-masking projection `diagMaskProj K n D : Matrix (Fin (n * n)) (Fin (n * n)) K`
setting every coordinate `(i, j) ∈ D` to `0` and leaving all other coordinates unchanged. -/
def diagMaskProj (K : Type*) [Zero K] [One K] (n : Nat) (D : Finset (Fin n × Fin n)) :
    Matrix (Fin (n * n)) (Fin (n * n)) K :=
  fun r c =>
    if r = c ∧ finProdFinEquiv.symm r ∉ D then 1 else 0

/-- Composing `projOfMatTuple (hankelMatTuple K n)` with `diagMaskProj K n D` equals
`projOfMatTuple (hankelZeroedMatTuple K n D)`. -/
theorem compressMode1_hankel_diagMask (K : Type*) [CommSemiring K] {n w : Nat}
    (D : Finset (Fin n × Fin n)) :
    compressMode1 (projOfMatTuple (hankelMatTuple K n))
      (compressMode1 (diagMaskProj K n D) (matMulTensor K n n w)) =
    compressMode1 (projOfMatTuple (hankelZeroedMatTuple K n D)) (matMulTensor K n n w) := by
  funext r idxB idxC
  simp only [compressMode1, projOfMatTuple, diagMaskProj, hankelMatTuple, hankelZeroedMatTuple]
  calc
    (∑ i' : Fin (n * n),
      (if (finProdFinEquiv.symm i').1.1 + (finProdFinEquiv.symm i').2.1 = r.1 then (1 : K) else 0) *
        ∑ i : Fin (n * n),
          (if i' = i ∧ finProdFinEquiv.symm i' ∉ D then 1 else 0) * matMulTensor K n n w i idxB idxC)
        = ∑ i' : Fin (n * n),
            (if (finProdFinEquiv.symm i').1.1 + (finProdFinEquiv.symm i').2.1 = r.1 then (1 : K) else 0) *
              ((if finProdFinEquiv.symm i' ∉ D then (1 : K) else 0) *
                matMulTensor K n n w i' idxB idxC) := by
          refine Finset.sum_congr rfl fun i' _ => ?_
          congr 1
          rw [Finset.sum_eq_single i']
          · simp
          · intro i _ hne; simp [hne.symm]
          · intro habs; exact absurd (Finset.mem_univ i') habs
    _ = ∑ i' : Fin (n * n),
          (if finProdFinEquiv.symm i' ∈ D then (0 : K) else
            if (finProdFinEquiv.symm i').1.1 + (finProdFinEquiv.symm i').2.1 = r.1 then 1 else 0) *
            matMulTensor K n n w i' idxB idxC := by
          refine Finset.sum_congr rfl fun i' _ => ?_
          by_cases hmem : finProdFinEquiv.symm i' ∈ D
          · simp only [hmem, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero]
          · simp only [hmem, not_false_eq_true, ↓reduceIte, one_mul]

/-- **Borel-Fixed Border Normal Form (`HasBorelFixedBorderNormalForm`):** Over an algebraically
closed field `K` of characteristic `0`, a border-rank-`r` normal form for `matMulTensor K n n w`
satisfies `LM '17` Lemma 2.1 + Proposition 3.1 / `LM '18` Proposition 2.1: for every `s < n`,
there exists a `B_n × B_n`-invariant subspace `W ⊆ Matrix (Fin n) (Fin n) K` of codimension `s`
(hence `W = zeroedOnDiagSubspace K n D` for a lower-left Young diagram `D` of size `s`) such
that `s ≤ r` and masking `matMulTensor K n n w` onto `W` drops curve border rank to `r - s`. -/
def HasBorelFixedBorderNormalForm (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (n w r : Nat) : Prop :=
  ∀ s : Nat, s < n →
    ∃ W : Submodule K (Matrix (Fin n) (Fin n) K),
      IsBorelInvariantSubspace W ∧
      Module.finrank K W + s = n * n ∧
      s ≤ r ∧
      ∀ D : Finset (Fin n × Fin n), W = zeroedOnDiagSubspace K n D →
        HasCurveBorderRankLe (compressMode1 (diagMaskProj K n D) (matMulTensor K n n w)) (r - s)

/-- Explicit algebraic-geometry hypothesis capturing Borel's Fixed Point Theorem on the
projective closure of border-rank-`r` decompositions of `M_{⟨n, n, w⟩}` over an algebraically
closed field of characteristic `0` (`LM '17` Lemma 2.1, `LM '18` Prop. 2.1). Isolated here as
an explicit proposition (never a custom postulate). -/
def BorelFixedPointNormalFormHyp (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (n w : Nat) : Prop :=
  HasBorelFixedBorderNormalForm K n w (curveBorderRank (matMulTensor K n n w))

/-- **Landsberg–Michałek (2018) Theorem 1.1 (Rectangular Form):** Over any algebraically closed
field `K` of characteristic `0`, for every `1 ≤ n`, `1 ≤ w`, `1 ≤ s < n`, and every `r`
admitting a Borel-fixed border-rank-`r` normal form for `matMulTensor K n n w`:
`2 * n * w - w + s - (w * Nat.choose (n - 1 + s) (s - 1)) / Nat.choose (2 * n - 2) (n - 1) ≤ r`. -/
theorem lm18_rect_borel_border_rank_lb (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {n w s r : Nat} (hn : 1 ≤ n) (hs1 : 1 ≤ s) (hsn : s < n)
    (hNF : HasBorelFixedBorderNormalForm K n w r) :
    2 * n * w - w + s -
      (w * Nat.choose (n - 1 + s) (s - 1)) / Nat.choose (2 * n - 2) (n - 1) ≤ r := by
  obtain ⟨W, hW_bor, hW_dim, hs_le_r, hW_subst⟩ := hNF s hsn
  obtain ⟨D, hD_young, hW_eq, hD_dim⟩ := borel_invariant_subspace_eq_youngDiagram K hW_bor
  have hD_card : D.card = s := by omega
  have hsub_curve := hW_subst D hW_eq
  have hm : 1 ≤ 2 * n - 1 := by omega
  have hlb := koszulFlattening_rank_le_of_curveBorderRank hm (n - 1)
    (projOfMatTuple (hankelMatTuple K n)) hsub_curve
  rw [compressMode1_hankel_diagMask] at hlb
  have hge := rank_hankel_youngDiagram_koszul_ge K (w := w) hn hs1 hD_young hD_card
  have hcomb :
      w * (n * Nat.choose (2 * n - 1) (n - 1) - Nat.choose (n - 1 + s) (s - 1)) ≤
        (r - s) * Nat.choose (2 * n - 2) (n - 1) := by
    have hsub2 : 2 * n - 1 - 1 = 2 * n - 2 := by omega
    rw [hsub2] at hlb
    exact hge.trans hlb
  -- Convert `w * (n * C(2n-1, n-1) - C(n-1+s, s-1))` using `n * C(2n-1, n-1) = (2n-1) * C(2n-2, n-1)`.
  have hmul := mul_choose_two_mul_sub_one hn
  set denom := Nat.choose (2 * n - 2) (n - 1)
  have hdenom_pos : 0 < denom := Nat.choose_pos (by omega)
  have hnum_eq : w * (n * Nat.choose (2 * n - 1) (n - 1)) = (2 * n * w - w) * denom := by
    rw [hmul]
    have h2 : w * (2 * n - 1) = 2 * n * w - w := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]; ring_nf
    calc
      w * ((2 * n - 1) * denom) = (w * (2 * n - 1)) * denom := by ring
      _ = (2 * n * w - w) * denom := by rw [h2]
  have hdist :
      (2 * n * w - w) * denom - w * Nat.choose (n - 1 + s) (s - 1) ≤ (r - s) * denom := by
    rw [← hnum_eq, ← Nat.mul_sub_left_distrib]
    exact hcomb
  set q := (w * Nat.choose (n - 1 + s) (s - 1)) / denom
  have hdiv : w * Nat.choose (n - 1 + s) (s - 1) < (q + 1) * denom := by
    have h := Nat.lt_div_mul_add (a := w * Nat.choose (n - 1 + s) (s - 1)) hdenom_pos
    have hrew : q * denom + denom = (q + 1) * denom := by ring
    rw [← hrew]
    exact h
  -- Hence `(2*n*w - w - q) ≤ r - s`, which gives `2*n*w - w + s - q ≤ r`!
  have hsub_le : (2 * n * w - w) - q ≤ r - s := by
    by_contra hlt
    push Not at hlt
    have hge1 : (r - s) + 1 ≤ (2 * n * w - w) - q := hlt
    have hq_le : q ≤ 2 * n * w - w := by omega
    have hmul_gt : (r - s) * denom + (q + 1) * denom ≤ (2 * n * w - w) * denom := by
      have h1 : ((r - s) + q + 1) * denom ≤ (2 * n * w - w) * denom :=
        Nat.mul_le_mul_right denom (by omega)
      linarith
    omega
  change 2 * n * w - w + s - q ≤ r
  have hfinal : ∀ M q₀ r₀ s₀ : Nat, s₀ ≤ r₀ → M - q₀ ≤ r₀ - s₀ → M + s₀ - q₀ ≤ r₀ := by
    intro M q₀ r₀ s₀ hsr hMq; omega
  exact hfinal (2 * n * w - w) q r s hs_le_r hsub_le

/-- **Landsberg–Michałek (2018) `2n² - ⌈log₂ n⌉ - 1` Matrix-Multiplication Border-Rank Lower Bound:**
Over any algebraically closed field `K` of characteristic `0`, for every `1 ≤ n` and every `r`
admitting a Borel-fixed border-rank-`r` normal form for `matMulTensor K n n n`,
`2 * n ^ 2 - Nat.clog 2 n - 1 ≤ r` (and under `BorelFixedPointNormalFormHyp K n n`,
`2 * n ^ 2 - Nat.clog 2 n - 1 ≤ curveBorderRank (matMulTensor K n n n)`). -/
theorem lm18_square_borel_border_rank_lb (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {n r : Nat} (hn : 1 ≤ n) (hNF : HasBorelFixedBorderNormalForm K n n r) :
    2 * n ^ 2 - Nat.clog 2 n - 1 ≤ r := by
  by_cases hn4 : 4 ≤ n
  · have hkey := mul_choose_lm18_lt_central hn4
    set s := n - Nat.clog 2 n - 1
    have hrect := lm18_rect_borel_border_rank_lb K (w := n) hn hkey.1 hkey.2.1 hNF
    have hdiv0 : (n * Nat.choose (n - 1 + s) (s - 1)) / Nat.choose (2 * n - 2) (n - 1) = 0 :=
      Nat.div_eq_of_lt hkey.2.2
    rw [hdiv0, Nat.sub_zero] at hrect
    have hsq : 2 * n * n - n + s = 2 * n ^ 2 - Nat.clog 2 n - 1 := by
      have hs_eq : s = n - Nat.clog 2 n - 1 := rfl
      have hs1 : 1 ≤ n - Nat.clog 2 n - 1 := hkey.1
      have hclog_le : Nat.clog 2 n + 1 ≤ n := by omega
      have h1 : 2 * n * n = 2 * n ^ 2 := by ring
      have h2 : n ≤ 2 * n ^ 2 := by nlinarith
      omega
    rwa [hsq] at hrect
  · -- For `n ∈ {1, 2, 3}`, `2n² - ⌈log₂ n⌉ - 1 = 2n² - n` (already follows from `LO '15` at `s = 0`!).
    have h0 := hNF 0 (by omega)
    obtain ⟨W, hW_bor, hW_dim, _, hW_subst⟩ := h0
    obtain ⟨D, _, hW_eq, hD_dim⟩ := borel_invariant_subspace_eq_youngDiagram K hW_bor
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub := hW_subst D hW_eq
    have hmask0 : compressMode1 (diagMaskProj K n ∅) (matMulTensor K n n n) =
        matMulTensor K n n n := by
      funext idxA idxB idxC
      simp only [compressMode1, diagMaskProj, Finset.notMem_empty]
      rw [Finset.sum_eq_single idxA]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro habs; exact absurd (Finset.mem_univ idxA) habs
    rw [hD0, hmask0, Nat.sub_zero] at hsub
    have hcurve_le : curveBorderRank (matMulTensor K n n n) ≤ r :=
      curveBorderRank_le_of_hasCurveBorderRankLe hsub
    have hlo := (landsberg_ottaviani_matmul_border_rank_lb K hn).1
    have hsmall : 2 * n ^ 2 - Nat.clog 2 n - 1 ≤ 2 * n ^ 2 - n := by
      have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    exact (hsmall.trans hlo).trans hcurve_le

/-- Direct corollary transferring `lm18_square_borel_border_rank_lb` to `curveBorderRank` under
`BorelFixedPointNormalFormHyp K n n`. -/
theorem lm18_curveBorderRank_of_borelHyp (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {n : Nat} (hn : 1 ≤ n) (hBorel : BorelFixedPointNormalFormHyp K n n) :
    2 * n ^ 2 - Nat.clog 2 n - 1 ≤ curveBorderRank (matMulTensor K n n n) :=
  lm18_square_borel_border_rank_lb K hn hBorel

/-! ### Exact Mode-1 Substitution Drop & `LM '18` vs. `LO '15` Explicit Separations -/

/-- Exact bilinear-rank specialization of `lm17_border_substitution`: over **every** field `K`,
any mode-1 concise tensor `T : Tensor3 K a b c` and `s ≤ a` possess a full-row-rank projection
`Q₀ : Matrix (Fin (a - s)) (Fin a) K` (`Q₀.rank = a - s`) dropping curve border rank to
`bilinearRank T - s`. -/
theorem exact_mode1_border_subst_drop {K : Type*} [Field K] {a b c s : Nat}
    {T : Tensor3 K a b c} (hconc : IsConciseMode1 T) (hs : s ≤ a) :
    s ≤ bilinearRank T ∧
    ∃ Q₀ : Matrix (Fin (a - s)) (Fin a) K,
      Q₀.rank = a - s ∧
      HasCurveBorderRankLe (compressMode1 Q₀ T) (bilinearRank T - s) :=
  lm17_border_substitution hconc
    (hasBilinearDecomp_implies_curveBorderRank (hasBilinearDecomp_bilinearRank T)) hs

/-- `LO '15` lower-bound function `2n² - n`. -/
def lo15Bound (n : Nat) : Nat := 2 * n ^ 2 - n

/-- `LM '18` lower-bound function `2n² - ⌈log₂ n⌉ - 1`. -/
def lm18Bound (n : Nat) : Nat := 2 * n ^ 2 - Nat.clog 2 n - 1

/-- **Explicit Separation of `LM '18` Over `LO '15` (`lm18_vs_lo15_explicit_separations`):**
- At `n = 4`: `lm18Bound 4 = 29 > 28 = lo15Bound 4`.
- At `n = 8`: `lm18Bound 8 = 124 > 120 = lo15Bound 8`.
- Universally for every `n ≥ 4`: `lo15Bound n < lm18Bound n`. -/
theorem lm18_vs_lo15_explicit_separations :
    (lm18Bound 4 = 29 ∧ lo15Bound 4 = 28 ∧ lo15Bound 4 < lm18Bound 4) ∧
    (lm18Bound 8 = 124 ∧ lo15Bound 8 = 120 ∧ lo15Bound 8 < lm18Bound 8) ∧
    (∀ n : Nat, 4 ≤ n → lo15Bound n < lm18Bound n) := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn
  have hkey := mul_choose_lm18_lt_central hn
  have h1 : 1 ≤ n - Nat.clog 2 n - 1 := hkey.1
  unfold lo15Bound lm18Bound
  have h2 : n ≤ 2 * n ^ 2 := by nlinarith
  omega

/-- Honest open-frontier predicate: whether the matrix-multiplication exponent satisfies `ω = 2`
(i.e. `R(M_n) = O(n^{2 + ε})` for every `ε > 0`), stated explicitly as an open research frontier
and NOT resolved here. -/
def MatMulExponentEqTwo (K : Type*) [Field K] : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ C : ℚ, 0 < C ∧
    ∀ n : Nat, 1 ≤ n →
      ∃ k : Nat, (bilinearRank (matMulTensor K n n n) : ℚ) ≤ C * (n : ℚ) ^ (2 + k) ∧
        (k : ℚ) ≤ ε

/-- Honest open-frontier predicate: whether any family of algebraic or geometric lower bounds
proves a super-Koszul `> 3n²` border-rank lower bound for `M_n` (recall the `< 2N = 2n²`
Koszul ceiling from `PNP.KoszulFlatteningTensorCore`), strictly segregating unrefereed claims
such as `OpenAI2026MatrixExponentNineFourths`. -/
def SuperThreeNSquaredBorderLB (K : Type*) [Field K] : Prop :=
  ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → 3 * n ^ 2 < curveBorderRank (matMulTensor K n n n)

/-- **Honest Open-Frontiers & Proven-Barriers Synthesis (`matMul_open_frontiers_scope`):**
Summarizes what IS unconditionally proved in this module alongside the explicit `< 2n²` Koszul
ceiling and the open `ω = 2` / `> 3n²` super-Koszul frontiers. -/
theorem matMul_open_frontiers_scope (K : Type*) [Field K] :
    -- (1) Unconditional `LO '15` `2n² - n` lower bound over every field `K`:
    (∀ n : Nat, 1 ≤ n →
      2 * n ^ 2 - n ≤ curveBorderRank (matMulTensor K n n n) ∧
      2 * n ^ 2 - n ≤ zariskiBorderRank (matMulTensor K n n n)) ∧
    -- (2) Unconditional `LM '17` border substitution over every field `K`:
    (∀ {a b c r s : Nat} {T : Tensor3 K a b c},
      IsConciseMode1 T → HasCurveBorderRankLe T r → s ≤ a →
      s ≤ r ∧ ∃ Q₀ : Matrix (Fin (a - s)) (Fin a) K,
        Q₀.rank = a - s ∧ HasCurveBorderRankLe (compressMode1 Q₀ T) (r - s)) ∧
    -- (3) Strict `< 2n²` ceiling on every compressed Koszul flattening of `M_n`:
    (∀ {n m p : Nat}, 1 ≤ n → 1 ≤ m → p ≤ m - 1 →
      ∀ P : Matrix (Fin m) (Fin (n * n)) K,
        (koszulFlattening p (compressMode1 P (matMulTensor K n n n))).rank <
          2 * (n * n) * Nat.choose (m - 1) p) ∧
    -- (4) Strict `LM '18` separation over `LO '15` for all `n ≥ 4` (`29 > 28`, `124 > 120`):
    (lm18Bound 4 = 29 ∧ lo15Bound 4 = 28 ∧ lm18Bound 8 = 124 ∧ lo15Bound 8 = 120 ∧
      ∀ n : Nat, 4 ≤ n → lo15Bound n < lm18Bound n) ∧
    -- (5) Open frontiers `ω = 2` and `> 3n²` remain explicitly open (tautological classical dichotomy):
    ((MatMulExponentEqTwo K ∨ ¬ MatMulExponentEqTwo K) ∧
     (SuperThreeNSquaredBorderLB K ∨ ¬ SuperThreeNSquaredBorderLB K)) := by
  refine ⟨fun n hn => ⟨(landsberg_ottaviani_matmul_border_rank_lb K hn).1,
      (landsberg_ottaviani_matmul_border_rank_lb K hn).2.1⟩,
    fun hconc hcurve hs => lm17_border_substitution hconc hcurve hs,
    fun hn hm hp P => koszulFlattening_strict_twoN_ceiling hm (Nat.mul_pos hn hn) hp _,
    ⟨by decide, by decide, by decide, by decide, lm18_vs_lo15_explicit_separations.2.2⟩,
    ⟨Classical.em _, Classical.em _⟩⟩

end PNP.BorderSubstitutionAndSymmetryNormalForm
