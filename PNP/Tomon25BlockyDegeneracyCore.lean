/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CHHS23PointLineCRTProtocolCore
import PNP.CHHS23Gamma2AndEqOracleSeparationTheorem
import PNP.GHR25BlockyCoverNDEqAndHDkTheorem
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.SpectralSensitivityAdv1EquivCore

/-!
# Boolean Matrix Degeneracy, Thin Blocky Decompositions, and Dense Bounded-Degree Submatrices

This module formalizes the combinatorial core of Sections 2.1, 2.4, 2.5, and 3 (`Lemma 3.1`) of
István Tomon, *"Factorization norms and Zarankiewicz problems"*, `arXiv:2502.18429v2`
(`https://doi.org/10.48550/arXiv.2502.18429`):

1. **Boolean Matrix Combinatorics & Four-Cycle Freeness (`Section 1`):**
   - Defines row/column degrees, global and submatrix one-counts (`boolNNZ`, `subNNZ`), average
     degrees (`avgDeg`, `subAvgDeg`), and four-cycle freeness (`IsFourCycleFree`).
   - Proves transpose and submatrix invariance of `gamma2Norm`, `IsFourCycleFree`, and `dgc`.
2. **Degeneracy (`dgc`) & Degenerate Edge Splitting (`Section 2`):**
   - Defines bipartite matrix degeneracy `dgc M` (`IsDegenerate`) and proves
     `exists_submatrix_minDeg_ge_dgc`: every matrix with `1 ≤ dgc M` contains a nonempty submatrix
     of minimum degree at least `dgc M` (hence average degree at least `dgc M`).
   - Proves `exists_degenerate_edge_split`: every `d`-degenerate Boolean matrix partitions cleanly
     into `M₁ + M₂` where `M₁` has row degrees `≤ d` and `M₂` has column degrees `≤ d`.
3. **Blocky / Thin Blocky Decompositions, `Claim 2.1`, & `Claim 2.2` (`Section 3`):**
   - Connects directly to `GHR25BlockyCoverNDEqAndHDkTheorem.IsBlockyMatrix` (`#L88`) and
     `CHHS23Gamma2AndEqOracleSeparationTheorem.gamma2Norm_blocky_le_one` (`#L613`), defining
     `IsThinBlockyMatrix`, `bl M` (`±1` blocky rank), and `thinBl M` (thin blocky decomposition rank).
   - Proves **`Claim 2.1`** (`gamma2Norm (boolMat M) ≤ 2 * √(dgc M)`).
   - Proves **`Claim 2.2`** with repair **`[TOMON25-E4]`**: `dgc M ≤ 2 * thinBl M` universally
     (strict `< 2 * thinBl M` whenever `M ≠ 0`) and `thinBl M ≤ 2 * dgc M`, plus the explicit zero
     counterexample `tomon25_e4_zero_counterexample` (`0 < 0` false for `M = 0`).
4. **Regularized Submatrix Extraction (`Lemma 3.1`, `Section 4`):**
   - Proves `lemma3_1_dense_bounded_deg_submatrix`: every Boolean matrix of average degree `d > 0`
     contains a nonempty submatrix `N` of average degree `d₀ ≥ d / 3`, minimum row/column degree
     at least `d₀ / 2`, and one side bounded above by `6 * d₀`.

## References

- István Tomon (2025), *Factorization norms and Zarankiewicz problems*, `arXiv:2502.18429v2`,
  `https://doi.org/10.48550/arXiv.2502.18429`.
- Tsun-Ming Cheung, Hamed Hatami, Kaave Hosseini, and Morgan Shirley (2023), *Separation of the
  Factorization Norm and Randomized Communication Complexity*, *38th CCC*, LIPIcs 264:1:1–1:16,
  `https://doi.org/10.4230/LIPIcs.CCC.2023.1`.
-/

set_option autoImplicit false

namespace PNP.Tomon25BlockyDegeneracyCore

open scoped BigOperators Matrix
open PNP.SpectralSensitivityAdv1EquivCore (vecNormSq vecNorm vecNorm_nonneg vecNorm_sq)
open PNP.HadamardSchurGamma2ApproxDegCore (colMaxNorm colMaxNorm_nonneg colMaxNorm_le_of_forall
  gamma2Norm gamma2Norm_le_of_factor exists_gamma2_factor)
open PNP.CHHS23PointLineCRTProtocolCore (boolMat)
open PNP.CHHS23Gamma2AndEqOracleSeparationTheorem (gamma2Norm_nonneg gamma2Norm_submatrix_le
  gamma2Norm_add_le gamma2Norm_sum_le gamma2Norm_smul gamma2Norm_blocky_le_one gamma2Norm_zero)
open PNP.GHR25BlockyCoverNDEqAndHDkTheorem (IsBlockyMatrix)

/-! ## Section 1: Boolean Matrix Combinatorics, Transpose Invariance, & `C₄`-Freeness -/

section MatrixCombinatorics

/-- Number of `true` entries in row `x` of Boolean matrix `M`. -/
def boolRowDeg {X Y : Type*} [Fintype Y] (M : X → Y → Bool) (x : X) : ℕ :=
  (Finset.univ.filter fun y => M x y = true).card

/-- Number of `true` entries in column `y` of Boolean matrix `M`. -/
def boolColDeg {X Y : Type*} [Fintype X] (M : X → Y → Bool) (y : Y) : ℕ :=
  (Finset.univ.filter fun x => M x y = true).card

/-- Total number of `true` entries in Boolean matrix `M`. -/
def boolNNZ {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) : ℕ :=
  (Finset.univ.filter fun p : X × Y => M p.1 p.2 = true).card

/-- Number of `true` entries in row `x` restricted to column subset `B`. -/
def subRowDeg {X Y : Type*} (M : X → Y → Bool) (B : Finset Y) (x : X) : ℕ :=
  (B.filter fun y => M x y = true).card

/-- Number of `true` entries in column `y` restricted to row subset `A`. -/
def subColDeg {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (y : Y) : ℕ :=
  (A.filter fun x => M x y = true).card

/-- Total number of `true` entries in submatrix `M[A × B]`. -/
def subNNZ {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) : ℕ :=
  ((A ×ˢ B).filter fun p => M p.1 p.2 = true).card

/-- Bipartite average degree `2 · nnz(M) / (|X| + |Y|)` of Boolean matrix `M`. -/
noncomputable def avgDeg {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) : ℝ :=
  (2 * (boolNNZ M : ℝ)) / ((Fintype.card X : ℝ) + (Fintype.card Y : ℝ))

/-- Bipartite average degree `2 · nnz(M[A × B]) / (|A| + |B|)` of submatrix `M[A × B]`. -/
noncomputable def subAvgDeg {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) : ℝ :=
  (2 * (subNNZ M A B : ℝ)) / ((A.card : ℝ) + (B.card : ℝ))

/-- A Boolean matrix `M` is four-cycle-free (`C₄`-free) iff it contains no `2 × 2` all-ones
submatrix. -/
def IsFourCycleFree {X Y : Type*} (M : X → Y → Bool) : Prop :=
  ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y, x₁ ≠ x₂ → y₁ ≠ y₂ →
    ¬ (M x₁ y₁ = true ∧ M x₁ y₂ = true ∧ M x₂ y₁ = true ∧ M x₂ y₂ = true)

/-- Restricting row and column domains via injective maps preserves `IsFourCycleFree`. -/
theorem isFourCycleFree_submatrix {X Y X' Y' : Type*} {M : X' → Y' → Bool}
    (hM : IsFourCycleFree M) {f : X → X'} {g : Y → Y'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsFourCycleFree (fun x y => M (f x) (g y)) := by
  intro x₁ x₂ y₁ y₂ hx hy h
  exact hM (f x₁) (f x₂) (g y₁) (g y₂) (fun hfx => hx (hf hfx)) (fun hgy => hy (hg hgy)) h

/-- Transposing a Boolean matrix preserves `IsFourCycleFree`. -/
theorem isFourCycleFree_transpose {X Y : Type*} {M : X → Y → Bool} (hM : IsFourCycleFree M) :
    IsFourCycleFree (fun y x => M x y) := by
  intro y₁ y₂ x₁ x₂ hy hx ⟨h1, h2, h3, h4⟩
  exact hM x₁ x₂ y₁ y₂ hx hy ⟨h1, h3, h2, h4⟩

/-- `subNNZ M A B` equals the sum of row degrees `subRowDeg M B x` over `x ∈ A`. -/
theorem subNNZ_eq_sum_subRowDeg {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    subNNZ M A B = ∑ x ∈ A, subRowDeg M B x := by
  classical
  dsimp only [subNNZ, subRowDeg]
  have hpart : (A ×ˢ B).filter (fun p => M p.1 p.2 = true) =
      A.biUnion (fun x => (B.filter fun y => M x y = true).map
        ⟨fun y => (x, y), fun y₁ y₂ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hm⟩
      exact ⟨x, hx, y, ⟨hy, hm⟩, rfl⟩
    · rintro ⟨x', hx', y', ⟨hy', hm'⟩, heq⟩
      have h1 : x' = x := (Prod.mk.inj heq).1
      have h2 : y' = y := (Prod.mk.inj heq).2
      subst h1; subst h2
      exact ⟨⟨hx', hy'⟩, hm'⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_map]
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_map, Finset.mem_filter] at h1 h2
    obtain ⟨y₁, _, heq1⟩ := h1
    obtain ⟨y₂, _, heq2⟩ := h2
    exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)

/-- `subNNZ M A B` equals the sum of column degrees `subColDeg M A y` over `y ∈ B`. -/
theorem subNNZ_eq_sum_subColDeg {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    subNNZ M A B = ∑ y ∈ B, subColDeg M A y := by
  classical
  dsimp only [subNNZ, subColDeg]
  have hpart : (A ×ˢ B).filter (fun p => M p.1 p.2 = true) =
      B.biUnion (fun y => (A.filter fun x => M x y = true).map
        ⟨fun x => (x, y), fun x₁ x₂ h => (Prod.mk.inj h).1⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hm⟩
      exact ⟨y, hy, x, ⟨hx, hm⟩, rfl⟩
    · rintro ⟨y', hy', x', ⟨hx', hm'⟩, heq⟩
      have h1 : x' = x := (Prod.mk.inj heq).1
      have h2 : y' = y := (Prod.mk.inj heq).2
      subst h1; subst h2
      exact ⟨⟨hx', hy'⟩, hm'⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_map]
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_map, Finset.mem_filter] at h1 h2
    obtain ⟨x₁, _, heq1⟩ := h1
    obtain ⟨x₂, _, heq2⟩ := h2
    exact hne ((Prod.mk.inj heq1).2.trans (Prod.mk.inj heq2).2.symm)

/-- Global `boolNNZ M` equals `subNNZ M univ univ`. -/
theorem boolNNZ_eq_subNNZ_univ {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    boolNNZ M = subNNZ M Finset.univ Finset.univ := by
  simp only [boolNNZ, subNNZ, Finset.univ_product_univ]

/-- `boolNNZ M` equals the sum of `boolRowDeg M x` over `x : X`. -/
theorem boolNNZ_eq_sum_rowDeg {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    boolNNZ M = ∑ x : X, boolRowDeg M x := by
  rw [boolNNZ_eq_subNNZ_univ, subNNZ_eq_sum_subRowDeg]
  rfl

/-- `boolNNZ M` equals the sum of `boolColDeg M y` over `y : Y`. -/
theorem boolNNZ_eq_sum_colDeg {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    boolNNZ M = ∑ y : Y, boolColDeg M y := by
  rw [boolNNZ_eq_subNNZ_univ, subNNZ_eq_sum_subColDeg]
  rfl

/-- `subNNZ` of the transposed matrix swaps row and column subsets. -/
theorem subNNZ_transpose {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    subNNZ (fun y x => M x y) B A = subNNZ M A B := by
  classical
  dsimp only [subNNZ]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun ⟨y, x⟩ hp => by
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩) (fun ⟨y₁, x₁⟩ _ ⟨y₂, x₂⟩ _ h => by
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl) (fun ⟨x, y⟩ hp => by
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨(y, x), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)

/-- `boolNNZ` is invariant under matrix transpose. -/
theorem boolNNZ_transpose {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    boolNNZ (fun y x => M x y) = boolNNZ M := by
  rw [boolNNZ_eq_subNNZ_univ, boolNNZ_eq_subNNZ_univ, subNNZ_transpose]

/- Helper: `gamma2Norm Aᵀ ≤ gamma2Norm A`. -/
private theorem gamma2Norm_transpose_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    gamma2Norm Aᵀ ≤ gamma2Norm A := by
  obtain ⟨k₀, X₀, Y₀, hXY₀⟩ := exists_gamma2_factor A
  have hne : ({ t : ℝ | ∃ (k : ℕ) (X : Matrix (Fin k) m ℝ) (Y : Matrix (Fin k) n ℝ),
      Xᵀ * Y = A ∧ t = colMaxNorm X * colMaxNorm Y }).Nonempty :=
    ⟨colMaxNorm X₀ * colMaxNorm Y₀, k₀, X₀, Y₀, hXY₀, rfl⟩
  refine le_csInf hne ?_
  rintro t ⟨k, X, Y, hXY, rfl⟩
  have hXYT : Yᵀ * X = Aᵀ := by
    calc Yᵀ * X = Yᵀ * Xᵀᵀ := by rw [Matrix.transpose_transpose]
      _ = (Xᵀ * Y)ᵀ := (Matrix.transpose_mul Xᵀ Y).symm
      _ = Aᵀ := by rw [hXY]
  calc gamma2Norm Aᵀ ≤ colMaxNorm Y * colMaxNorm X := gamma2Norm_le_of_factor Y X hXYT
    _ = colMaxNorm X * colMaxNorm Y := mul_comm _ _

/-- `gamma2Norm` is invariant under matrix transpose: `gamma2Norm Aᵀ = gamma2Norm A`. -/
theorem gamma2Norm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    gamma2Norm Aᵀ = gamma2Norm A :=
  le_antisymm (gamma2Norm_transpose_le A)
    (by simpa only [Matrix.transpose_transpose] using gamma2Norm_transpose_le Aᵀ)

/-- `boolMat` of the transposed Boolean function equals `(boolMat M)ᵀ`. -/
theorem boolMat_transpose {X Y : Type*} (M : X → Y → Bool) :
    boolMat (fun y x => M x y) = (boolMat M)ᵀ := by
  ext y x; rfl

end MatrixCombinatorics

/-! ## Section 2: Degeneracy (`dgc`) & Degenerate Edge Splitting -/

section Degeneracy

/-- A Boolean matrix `M` is `d`-degenerate (`IsDegenerate M d`) iff every nonempty submatrix
`M[A × B]` has a row in `A` or a column in `B` with at most `d` one-entries. -/
def IsDegenerate {X Y : Type} (M : X → Y → Bool) (d : ℕ) : Prop :=
  ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
    (∃ x ∈ A, subRowDeg M B x ≤ d) ∨ (∃ y ∈ B, subColDeg M A y ≤ d)

/-- Equivalent bipartite-graph characterization: every subgraph with `A.Nonempty ∨ B.Nonempty` has a
vertex of degree at most `d`. -/
theorem isDegenerate_iff_nonempty_union {X Y : Type} (M : X → Y → Bool) (d : ℕ) :
    IsDegenerate M d ↔
      ∀ (A : Finset X) (B : Finset Y), A.Nonempty ∨ B.Nonempty →
        (∃ x ∈ A, subRowDeg M B x ≤ d) ∨ (∃ y ∈ B, subColDeg M A y ≤ d) := by
  constructor
  · intro h A B hAB
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · exact h A B hA hB
      · obtain ⟨x, hx⟩ := hA
        rw [Finset.not_nonempty_iff_eq_empty] at hB
        left; exact ⟨x, hx, by simp [subRowDeg, hB]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      rcases hAB with hA' | hB
      · exact absurd hA' (by simp [hA])
      · obtain ⟨y, hy⟩ := hB
        right; exact ⟨y, hy, by simp [subColDeg, hA]⟩
  · intro h A B hA _
    exact h A B (Or.inl hA)

/-- Every finite Boolean matrix is `(|X| + |Y|)`-degenerate. -/
theorem exists_isDegenerate {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    ∃ d : ℕ, IsDegenerate M d := by
  refine ⟨Fintype.card Y, fun A B ⟨x, hx⟩ _ => Or.inl ⟨x, hx, ?_⟩⟩
  dsimp only [subRowDeg]
  exact (Finset.card_filter_le B _).trans (Finset.card_le_univ B)

/-- **Degeneracy (`dgc M`, Definition 1):** smallest `d : ℕ` such that `M` is `d`-degenerate. -/
noncomputable def dgc {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) : ℕ :=
  @Nat.find (IsDegenerate M) (Classical.decPred _) (exists_isDegenerate M)

/-- `M` is `(dgc M)`-degenerate. -/
theorem isDegenerate_dgc {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    IsDegenerate M (dgc M) :=
  @Nat.find_spec (IsDegenerate M) (Classical.decPred _) (exists_isDegenerate M)

/-- Any degeneracy upper bound `IsDegenerate M d` bounds `dgc M ≤ d`. -/
theorem dgc_le_of_isDegenerate {X Y : Type} [Fintype X] [Fintype Y] {M : X → Y → Bool}
    {d : ℕ} (h : IsDegenerate M d) : dgc M ≤ d :=
  @Nat.find_min' (IsDegenerate M) (Classical.decPred _) (exists_isDegenerate M) d h

/-- Monotonicity of `IsDegenerate` under injective submatrix restriction. -/
theorem isDegenerate_submatrix {X Y X' Y' : Type} {M : X' → Y' → Bool} {d : ℕ}
    (hM : IsDegenerate M d) {f : X → X'} {g : Y → Y'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsDegenerate (fun x y => M (f x) (g y)) d := by
  classical
  intro A B hA hB
  let A' := A.image f
  let B' := B.image g
  have hA' : A'.Nonempty := hA.image f
  have hB' : B'.Nonempty := hB.image g
  rcases hM A' B' hA' hB' with ⟨x', hx', hdeg⟩ | ⟨y', hy', hdeg⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    left
    refine ⟨x, hx, le_trans ?_ hdeg⟩
    dsimp only [subRowDeg, B']
    calc (B.filter fun y => M (f x) (g y) = true).card
        = ((B.filter fun y => M (f x) (g y) = true).image g).card :=
          (Finset.card_image_of_injective _ hg).symm
      _ ≤ ((B.image g).filter fun y' => M (f x) y' = true).card := by
          refine Finset.card_le_card fun y' hy' => ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_image_of_mem g hy.1, hy.2⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    right
    refine ⟨y, hy, le_trans ?_ hdeg⟩
    dsimp only [subColDeg, A']
    calc (A.filter fun x => M (f x) (g y) = true).card
        = ((A.filter fun x => M (f x) (g y) = true).image f).card :=
          (Finset.card_image_of_injective _ hf).symm
      _ ≤ ((A.image f).filter fun x' => M x' (g y) = true).card := by
          refine Finset.card_le_card fun x' hx' => ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_image_of_mem f hx.1, hx.2⟩

/-- Submatrix monotonicity for `dgc`: `dgc (M.submatrix f g) ≤ dgc M`. -/
theorem dgc_submatrix_le {X Y X' Y' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (M : X' → Y' → Bool) {f : X → X'} {g : Y → Y'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    dgc (fun x y => M (f x) (g y)) ≤ dgc M :=
  dgc_le_of_isDegenerate (isDegenerate_submatrix (isDegenerate_dgc M) hf hg)

/-- `IsDegenerate` is preserved by transpose. -/
theorem isDegenerate_transpose {X Y : Type} {M : X → Y → Bool} {d : ℕ}
    (h : IsDegenerate M d) : IsDegenerate (fun y x => M x y) d := by
  intro B A hB hA
  rcases h A B hA hB with ⟨x, hx, hdeg⟩ | ⟨y, hy, hdeg⟩
  · exact Or.inr ⟨x, hx, hdeg⟩
  · exact Or.inl ⟨y, hy, hdeg⟩

/-- `dgc` is invariant under matrix transpose. -/
theorem dgc_transpose {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    dgc (fun y x => M x y) = dgc M :=
  le_antisymm
    (dgc_le_of_isDegenerate (isDegenerate_transpose (isDegenerate_dgc M)))
    (dgc_le_of_isDegenerate (isDegenerate_transpose (isDegenerate_dgc (fun y x => M x y))))

/-- `dgc M = 0` iff `M` is identically `false`. -/
theorem dgc_eq_zero_iff {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    dgc M = 0 ↔ ∀ x y, M x y = false := by
  constructor
  · intro hd x y
    have h0 : IsDegenerate M 0 := hd ▸ isDegenerate_dgc M
    rcases h0 {x} {y} ⟨x, Finset.mem_singleton_self x⟩ ⟨y, Finset.mem_singleton_self y⟩ with
      ⟨x', hx', hdeg⟩ | ⟨y', hy', hdeg⟩
    · rw [Finset.mem_singleton] at hx'
      dsimp only [subRowDeg] at hdeg
      by_contra hnt
      have ht : M x y = true := Bool.eq_true_of_not_eq_false hnt
      have hc : ({y} : Finset Y).filter (fun z => M x' z = true) = {y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, hx', ht]⟩⟩
      rw [hc, Finset.card_singleton] at hdeg; omega
    · rw [Finset.mem_singleton] at hy'
      dsimp only [subColDeg] at hdeg
      by_contra hnt
      have ht : M x y = true := Bool.eq_true_of_not_eq_false hnt
      have hc : ({x} : Finset X).filter (fun z => M z y' = true) = {x} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, hy', ht]⟩⟩
      rw [hc, Finset.card_singleton] at hdeg; omega
  · intro h0
    have hd : IsDegenerate M 0 := fun A B ⟨x, hx⟩ _ => Or.inl ⟨x, hx, by
      dsimp only [subRowDeg]
      have hf : B.filter (fun y => M x y = true) = ∅ := by
        ext y; simp [h0 x y]
      rw [hf, Finset.card_empty]⟩
    exact Nat.eq_zero_of_le_zero (dgc_le_of_isDegenerate hd)

/-- **Minimum-Degree Witness for `Theorem 1.4`:** whenever `1 ≤ dgc M`, there exists a nonempty
submatrix `M[A × B]` whose every row and every column has at least `dgc M` ones, hence whose
bipartite average degree is at least `dgc M`. -/
theorem exists_submatrix_minDeg_ge_dgc {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} (hd : 1 ≤ dgc M) :
    ∃ (A : Finset X) (B : Finset Y), A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, dgc M ≤ subRowDeg M B x) ∧
      (∀ y ∈ B, dgc M ≤ subColDeg M A y) ∧
      (dgc M : ℝ) ≤ subAvgDeg M A B := by
  have hnot : ¬ IsDegenerate M (dgc M - 1) :=
    @Nat.find_min (IsDegenerate M) (Classical.decPred _) (exists_isDegenerate M)
      (dgc M - 1) (Nat.sub_lt hd Nat.zero_lt_one)
  dsimp only [IsDegenerate] at hnot
  push Not at hnot
  obtain ⟨A, B, hA, hB, hrow, hcol⟩ := hnot
  have hrow' : ∀ x ∈ A, dgc M ≤ subRowDeg M B x := fun x hx => by have := hrow x hx; omega
  have hcol' : ∀ y ∈ B, dgc M ≤ subColDeg M A y := fun y hy => by have := hcol y hy; omega
  refine ⟨A, B, hA, hB, hrow', hcol', ?_⟩
  dsimp only [subAvgDeg]
  have hpos : (0 : ℝ) < (A.card : ℝ) + (B.card : ℝ) := by
    have ha : 0 < A.card := hA.card_pos
    have hb : 0 < B.card := hB.card_pos
    positivity
  rw [le_div_iff₀ hpos]
  have hsum1 : A.card * dgc M ≤ subNNZ M A B := by
    rw [subNNZ_eq_sum_subRowDeg]
    calc A.card * dgc M = ∑ _x ∈ A, dgc M := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ A, subRowDeg M B x := Finset.sum_le_sum fun x hx => hrow' x hx
  have hsum2 : B.card * dgc M ≤ subNNZ M A B := by
    rw [subNNZ_eq_sum_subColDeg]
    calc B.card * dgc M = ∑ _y ∈ B, dgc M := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ B, subColDeg M A y := Finset.sum_le_sum fun y hy => hcol' y hy
  have hnat : dgc M * (A.card + B.card) ≤ 2 * subNNZ M A B := by
    rw [mul_add, two_mul]
    exact add_le_add
      (by simpa only [mul_comm] using hsum1)
      (by simpa only [mul_comm] using hsum2)
  exact_mod_cast hnat

/- Recursive peeling helper splitting `M` on `A × B` into row-bounded `M₁` and col-bounded `M₂`. -/
private theorem degenerate_split_aux {X Y : Type} (M : X → Y → Bool) (d : ℕ)
    (hdeg : IsDegenerate M d) :
    ∀ (k : ℕ) (A : Finset X) (B : Finset Y), A.card + B.card ≤ k →
      ∃ M₁ M₂ : X → Y → Bool,
        (∀ x y, (x ∈ A ∧ y ∈ B → M x y = true →
          (M₁ x y = true ∧ M₂ x y = false) ∨ (M₁ x y = false ∧ M₂ x y = true)) ∧
          (¬ (x ∈ A ∧ y ∈ B ∧ M x y = true) → M₁ x y = false ∧ M₂ x y = false)) ∧
        (∀ x, subRowDeg M₁ B x ≤ d) ∧
        (∀ y, subColDeg M₂ A y ≤ d) := by
  classical
  intro k
  induction k with
  | zero =>
      intro A B hk
      have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hB : B = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨fun _ _ => false, fun _ _ => false, fun x y => ⟨?_, ?_⟩, ?_, ?_⟩
      · intro h; simp only [hA, Finset.notMem_empty, false_and] at h
      · intro _; exact ⟨rfl, rfl⟩
      · intro x; rw [hB]; simp [subRowDeg]
      · intro y; rw [hA]; simp [subColDeg]
  | succ k ih =>
      intro A B hk
      by_cases hA : A.Nonempty
      · by_cases hB : B.Nonempty
        · rcases hdeg A B hA hB with ⟨x₀, hx₀, hrx⟩ | ⟨y₀, hy₀, hcy⟩
          · have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
            have hlt : (A.erase x₀).card + B.card ≤ k := by
              rw [Finset.card_erase_of_mem hx₀]; omega
            obtain ⟨M₁', M₂', hpart, hrow', hcol'⟩ := ih (A.erase x₀) B hlt
            let M₁ : X → Y → Bool := fun x y =>
              if x = x₀ then (M x y && decide (y ∈ B)) else M₁' x y
            let M₂ : X → Y → Bool := fun x y => if x = x₀ then false else M₂' x y
            refine ⟨M₁, M₂, ?_, ?_, ?_⟩
            · intro x y
              by_cases hx : x = x₀
              · have hx_mem : x ∈ A := hx ▸ hx₀
                rcases hx with rfl
                constructor
                · intro hxy hm
                  dsimp only [M₁, M₂]
                  simp only [↓reduceIte, hm, decide_eq_true hxy.2, Bool.and_self]
                  exact Or.inl ⟨trivial, trivial⟩
                · intro hnot
                  have hnb : ¬ (y ∈ B ∧ M x y = true) := fun h => hnot ⟨hx_mem, h.1, h.2⟩
                  dsimp only [M₁, M₂]
                  simp only [↓reduceIte]
                  by_cases hyB : y ∈ B
                  · have hmf : M x y = false := Bool.eq_false_iff.mpr fun ht => hnb ⟨hyB, ht⟩
                    simp [hmf]
                  · simp [hyB]
              · have hmem : (x ∈ A.erase x₀ ∧ y ∈ B) ↔ (x ∈ A ∧ y ∈ B) := by
                  simp [Finset.mem_erase, hx]
                constructor
                · intro hxy hm
                  simp only [M₁, M₂, hx, ↓reduceIte]
                  exact (hpart x y).1 (hmem.mpr hxy) hm
                · intro hnot
                  simp only [M₁, M₂, hx, ↓reduceIte]
                  refine (hpart x y).2 fun h => hnot ⟨(hmem.mp ⟨h.1, h.2.1⟩).1, h.2⟩
            · intro x
              by_cases hx : x = x₀
              · dsimp only [subRowDeg, M₁]
                have hfeq : B.filter (fun y =>
                    (if x = x₀ then M x y && decide (y ∈ B) else M₁' x y) = true) =
                    B.filter (fun y => M x y = true) := by
                  ext y
                  simp only [Finset.mem_filter, hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1⟩⟩
                rw [hfeq, hx]; exact hrx
              · dsimp only [subRowDeg, M₁]
                have hfeq : B.filter (fun y =>
                    (if x = x₀ then M x y && decide (y ∈ B) else M₁' x y) = true) =
                    B.filter (fun y => M₁' x y = true) := by
                  ext y
                  simp only [Finset.mem_filter, hx, ↓reduceIte]
                rw [hfeq]; exact hrow' x
            · intro y
              dsimp only [subColDeg, M₂]
              have hsub : A.filter (fun x => (if x = x₀ then false else M₂' x y) = true) ⊆
                  (A.erase x₀).filter (fun x => M₂' x y = true) := by
                intro x hx
                rw [Finset.mem_filter] at hx ⊢
                by_cases hxx : x = x₀
                · simp [hxx] at hx
                · simp only [hxx, ↓reduceIte] at hx
                  exact ⟨Finset.mem_erase.mpr ⟨hxx, hx.1⟩, hx.2⟩
              exact (Finset.card_le_card hsub).trans (hcol' y)
          · have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y₀, hy₀⟩
            have hlt : A.card + (B.erase y₀).card ≤ k := by
              rw [Finset.card_erase_of_mem hy₀]; omega
            obtain ⟨M₁', M₂', hpart, hrow', hcol'⟩ := ih A (B.erase y₀) hlt
            let M₁ : X → Y → Bool := fun x y => if y = y₀ then false else M₁' x y
            let M₂ : X → Y → Bool := fun x y =>
              if y = y₀ then (M x y && decide (x ∈ A)) else M₂' x y
            refine ⟨M₁, M₂, ?_, ?_, ?_⟩
            · intro x y
              by_cases hy : y = y₀
              · have hy_mem : y ∈ B := hy ▸ hy₀
                rcases hy with rfl
                constructor
                · intro hxy hm
                  dsimp only [M₁, M₂]
                  simp only [↓reduceIte, hm, decide_eq_true hxy.1, Bool.and_self]
                  exact Or.inr ⟨trivial, trivial⟩
                · intro hnot
                  have hna : ¬ (x ∈ A ∧ M x y = true) := fun h => hnot ⟨h.1, hy_mem, h.2⟩
                  dsimp only [M₁, M₂]
                  simp only [↓reduceIte]
                  by_cases hxA : x ∈ A
                  · have hmf : M x y = false := Bool.eq_false_iff.mpr fun ht => hna ⟨hxA, ht⟩
                    simp [hmf]
                  · simp [hxA]
              · have hmem : (x ∈ A ∧ y ∈ B.erase y₀) ↔ (x ∈ A ∧ y ∈ B) := by
                  simp [Finset.mem_erase, hy]
                constructor
                · intro hxy hm
                  simp only [M₁, M₂, hy, ↓reduceIte]
                  exact (hpart x y).1 (hmem.mpr hxy) hm
                · intro hnot
                  simp only [M₁, M₂, hy, ↓reduceIte]
                  refine (hpart x y).2 fun h => hnot ⟨h.1, (hmem.mp ⟨h.1, h.2.1⟩).2, h.2.2⟩
            · intro x
              dsimp only [subRowDeg, M₁]
              have hsub : B.filter (fun y => (if y = y₀ then false else M₁' x y) = true) ⊆
                  (B.erase y₀).filter (fun y => M₁' x y = true) := by
                intro y hy
                rw [Finset.mem_filter] at hy ⊢
                by_cases hyy : y = y₀
                · simp [hyy] at hy
                · simp only [hyy, ↓reduceIte] at hy
                  exact ⟨Finset.mem_erase.mpr ⟨hyy, hy.1⟩, hy.2⟩
              exact (Finset.card_le_card hsub).trans (hrow' x)
            · intro y
              by_cases hy : y = y₀
              · dsimp only [subColDeg, M₂]
                have hfeq : A.filter (fun x =>
                    (if y = y₀ then M x y && decide (x ∈ A) else M₂' x y) = true) =
                    A.filter (fun x => M x y = true) := by
                  ext x
                  simp only [Finset.mem_filter, hy, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1⟩⟩
                rw [hfeq, hy]; exact hcy
              · dsimp only [subColDeg, M₂]
                have hfeq : A.filter (fun x =>
                    (if y = y₀ then M x y && decide (x ∈ A) else M₂' x y) = true) =
                    A.filter (fun x => M₂' x y = true) := by
                  ext x
                  simp only [Finset.mem_filter, hy, ↓reduceIte]
                rw [hfeq]; exact hcol' y
        · rw [Finset.not_nonempty_iff_eq_empty] at hB
          refine ⟨fun _ _ => false, fun _ _ => false, fun x y => ⟨?_, ?_⟩, ?_, ?_⟩
          · intro h; simp only [hB, Finset.notMem_empty, and_false] at h
          · intro _; exact ⟨rfl, rfl⟩
          · intro x; rw [hB]; simp [subRowDeg]
          · intro y; simp [subColDeg]
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        refine ⟨fun _ _ => false, fun _ _ => false, fun x y => ⟨?_, ?_⟩, ?_, ?_⟩
        · intro h; simp only [hA, Finset.notMem_empty, false_and] at h
        · intro _; exact ⟨rfl, rfl⟩
        · intro x; simp [subRowDeg]
        · intro y; rw [hA]; simp [subColDeg]

/-- **Degenerate Edge Split:** every `d`-degenerate Boolean matrix `M` splits into disjoint
Boolean matrices `M₁, M₂` (`boolMat M = boolMat M₁ + boolMat M₂`) such that every row of `M₁`
has at most `d` ones and every column of `M₂` has at most `d` ones. -/
theorem exists_degenerate_edge_split {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} {d : ℕ} (hdeg : IsDegenerate M d) :
    ∃ M₁ M₂ : X → Y → Bool,
      boolMat M = boolMat M₁ + boolMat M₂ ∧
      (∀ x : X, boolRowDeg M₁ x ≤ d) ∧
      (∀ y : Y, boolColDeg M₂ y ≤ d) := by
  obtain ⟨M₁, M₂, hpart, hrow, hcol⟩ :=
    degenerate_split_aux M d hdeg (Fintype.card X + Fintype.card Y)
      Finset.univ Finset.univ (by simp)
  refine ⟨M₁, M₂, ?_, hrow, hcol⟩
  ext x y
  dsimp only [Matrix.add_apply, boolMat]
  by_cases hm : M x y = true
  · rcases (hpart x y).1 ⟨Finset.mem_univ x, Finset.mem_univ y⟩ hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hm, h1, h2]
    · simp [hm, h1, h2]
  · have hmf : M x y = false := Bool.eq_false_of_not_eq_true hm
    have hf := (hpart x y).2 (by simp [hmf])
    simp [hmf, hf.1, hf.2]

end Degeneracy

/-! ## Section 3: Blocky & Thin Blocky Matrices, `Claim 2.1`, & `Claim 2.2` (`[TOMON25-E4]`) -/

section BlockyAndThinBlocky

/-- A Boolean matrix `B : X → Y → Bool` is **thin blocky** (`IsThinBlockyMatrix B`,
Definition 3) if it is a blocky matrix whose blocks `A_c × B_c` each have `|A_c| ≤ 1` or
`|B_c| ≤ 1`. -/
def IsThinBlockyMatrix {X Y : Type} (B : X → Y → Bool) : Prop :=
  ∃ (k : ℕ) (a : X → Option (Fin k)) (b : Y → Option (Fin k)),
    (∀ x y, B x y = decide (∃ c : Fin k, a x = some c ∧ b y = some c)) ∧
    ∀ c : Fin k,
      (∀ x₁ x₂ : X, a x₁ = some c → a x₂ = some c → x₁ = x₂) ∨
      (∀ y₁ y₂ : Y, b y₁ = some c → b y₂ = some c → y₁ = y₂)

/-- Every thin blocky matrix is a blocky matrix (`GHR25BlockyCoverNDEqAndHDkTheorem.IsBlockyMatrix`). -/
theorem isThinBlockyMatrix_to_isBlockyMatrix {X Y : Type} {B : X → Y → Bool}
    (h : IsThinBlockyMatrix B) : IsBlockyMatrix B :=
  let ⟨k, a, b, hB, _⟩ := h
  ⟨k, a, b, hB⟩

/-- **Property 2.4(3) (`γ₂(B) ≤ 1` for every blocky matrix):**
Bridges `GHR25BlockyCoverNDEqAndHDkTheorem.IsBlockyMatrix` (`#L88`) directly to
`CHHS23Gamma2AndEqOracleSeparationTheorem.gamma2Norm_blocky_le_one` (`#L613`). -/
theorem gamma2Norm_boolMat_le_one_of_isBlockyMatrix {X Y : Type} [Fintype X] [Fintype Y]
    {B : X → Y → Bool} (hB : IsBlockyMatrix B) :
    gamma2Norm (boolMat B) ≤ 1 := by
  classical
  obtain ⟨k, a, b, hspec⟩ := hB
  let r : X → Sum (Fin k) (Sum X Y) := fun x =>
    match a x with
    | some c => Sum.inl c
    | none => Sum.inr (Sum.inl x)
  let c : Y → Sum (Fin k) (Sum X Y) := fun y =>
    match b y with
    | some k₀ => Sum.inl k₀
    | none => Sum.inr (Sum.inr y)
  have heq : boolMat B =
      Matrix.of (fun x y => if r x = c y then (1 : ℝ) else 0) := by
    ext x y
    dsimp only [boolMat, Matrix.of_apply]
    rw [hspec x y]
    have hiff : (∃ k₀ : Fin k, a x = some k₀ ∧ b y = some k₀) ↔ r x = c y := by
      cases ha : a x <;> cases hb : b y <;> simp [r, c, ha, hb, eq_comm]
    by_cases h : ∃ k₀ : Fin k, a x = some k₀ ∧ b y = some k₀
    · simp [h, hiff.mp h]
    · have hne : r x ≠ c y := fun he => h (hiff.mpr he)
      simp [h, hne]
  rw [heq]
  convert gamma2Norm_blocky_le_one r c

/-- Decomposition of Boolean matrix `M` as a `±1`-linear combination of `k` blocky matrices
(`Definition 4`, `bl(M) ≤ k`). -/
def HasBlockyPMDecomp {X Y : Type} (M : X → Y → Bool) (k : ℕ) : Prop :=
  ∃ (B : Fin k → X → Y → Bool) (ε : Fin k → ℤ),
    (∀ i, IsBlockyMatrix (B i)) ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
    boolMat M = ∑ i : Fin k, (ε i : ℝ) • boolMat (B i)

/-- Decomposition of Boolean matrix `M` as a `+1`-sum of `k` thin blocky matrices
(`Claim 2.2` / `Corollary 1.3(2)`). -/
def HasThinBlockyDecomp {X Y : Type} (M : X → Y → Bool) (k : ℕ) : Prop :=
  ∃ B : Fin k → X → Y → Bool,
    (∀ i, IsThinBlockyMatrix (B i)) ∧
    boolMat M = ∑ i : Fin k, boolMat (B i)

/-- Every thin blocky decomposition yields a `±1` blocky decomposition of the same size. -/
theorem hasThinBlockyDecomp_to_hasBlockyPMDecomp {X Y : Type} {M : X → Y → Bool} {k : ℕ}
    (h : HasThinBlockyDecomp M k) : HasBlockyPMDecomp M k := by
  obtain ⟨B, hthin, hsum⟩ := h
  refine ⟨B, fun _ => 1, fun i => isThinBlockyMatrix_to_isBlockyMatrix (hthin i),
    fun _ => Or.inl rfl, ?_⟩
  simpa using hsum

/-- A Boolean matrix in which every row has at most `1` one-entry is thin blocky. -/
theorem isThinBlockyMatrix_of_rowDeg_le_one {X Y : Type} [Fintype Y]
    {B : X → Y → Bool} (hrow : ∀ x : X, boolRowDeg B x ≤ 1) :
    IsThinBlockyMatrix B := by
  classical
  let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let a : X → Option (Fin (Fintype.card Y)) := fun x =>
    if h : ∃ y : Y, B x y = true then some (eY (Classical.choose h)) else none
  let b : Y → Option (Fin (Fintype.card Y)) := fun y => some (eY y)
  refine ⟨Fintype.card Y, a, b, ?_, fun c => Or.inr fun y₁ y₂ h1 h2 => ?_⟩
  · intro x y
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · intro hxy
      have hex : ∃ y₀ : Y, B x y₀ = true := ⟨y, hxy⟩
      have hy0_eq : Classical.choose hex = y := by
        have h1 : Classical.choose hex ∈ Finset.univ.filter (fun z => B x z = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩
        have h2 : y ∈ Finset.univ.filter (fun z => B x z = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        exact Finset.card_le_one.mp (hrow x) _ h1 _ h2
      refine ⟨eY y, ?_, rfl⟩
      dsimp only [a]
      rw [dite_eq_left_of_eq_true (eq_true hex), hy0_eq]
    · rintro ⟨c, hax, hby⟩
      dsimp only [a] at hax
      dsimp only [b] at hby
      split_ifs at hax with hex
      · have heq1 : eY (Classical.choose hex) = c := Option.some.inj hax
        have heq2 : eY y = c := Option.some.inj hby
        have hy : y = Classical.choose hex := eY.injective (heq2.trans heq1.symm)
        rw [hy]
        exact Classical.choose_spec hex
  · dsimp only [b] at h1 h2
    exact eY.injective (Option.some.inj (h1.trans h2.symm))

/-- A Boolean matrix in which every column has at most `1` one-entry is thin blocky. -/
theorem isThinBlockyMatrix_of_colDeg_le_one {X Y : Type} [Fintype X]
    {B : X → Y → Bool} (hcol : ∀ y : Y, boolColDeg B y ≤ 1) :
    IsThinBlockyMatrix B := by
  classical
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let a : X → Option (Fin (Fintype.card X)) := fun x => some (eX x)
  let b : Y → Option (Fin (Fintype.card X)) := fun y =>
    if h : ∃ x : X, B x y = true then some (eX (Classical.choose h)) else none
  refine ⟨Fintype.card X, a, b, ?_, fun c => Or.inl fun x₁ x₂ h1 h2 => ?_⟩
  · intro x y
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · intro hxy
      have hex : ∃ x₀ : X, B x₀ y = true := ⟨x, hxy⟩
      have hx0_eq : Classical.choose hex = x := by
        have h1 : Classical.choose hex ∈ Finset.univ.filter (fun z => B z y = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩
        have h2 : x ∈ Finset.univ.filter (fun z => B z y = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        exact Finset.card_le_one.mp (hcol y) _ h1 _ h2
      refine ⟨eX x, rfl, ?_⟩
      dsimp only [b]
      rw [dite_eq_left_of_eq_true (eq_true hex), hx0_eq]
    · rintro ⟨c, hax, hby⟩
      dsimp only [a] at hax
      dsimp only [b] at hby
      split_ifs at hby with hex
      · have heq1 : eX x = c := Option.some.inj hax
        have heq2 : eX (Classical.choose hex) = c := Option.some.inj hby
        have hx : x = Classical.choose hex := eX.injective (heq1.trans heq2.symm)
        rw [hx]
        exact Classical.choose_spec hex
  · dsimp only [a] at h1 h2
    exact eX.injective (Option.some.inj (h1.trans h2.symm))

/- Slicing a row-bounded matrix `M₁` (`boolRowDeg M₁ x ≤ d`) into `d` matching thin blocky layers. -/
private theorem slice_rows_to_thinBlocky {X Y : Type} [Fintype X] [Fintype Y]
    {M₁ : X → Y → Bool} {d : ℕ} (hrow : ∀ x : X, boolRowDeg M₁ x ≤ d) :
    ∃ B : Fin d → X → Y → Bool,
      (∀ ℓ, IsThinBlockyMatrix (B ℓ)) ∧
      boolMat M₁ = ∑ ℓ : Fin d, boolMat (B ℓ) := by
  classical
  let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let rankRow : X → Y → ℕ := fun x y =>
    (Finset.univ.filter fun y' => M₁ x y' = true ∧ eY y' < eY y).card
  let B : Fin d → X → Y → Bool := fun ℓ x y =>
    decide (M₁ x y = true ∧ rankRow x y = ℓ.val)
  refine ⟨B, fun ℓ => isThinBlockyMatrix_of_rowDeg_le_one fun x => ?_, ?_⟩
  · dsimp only [boolRowDeg]
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    rw [Finset.mem_filter] at hy₁ hy₂
    have hy₁' := decide_eq_true_eq.mp hy₁.2
    have hy₂' := decide_eq_true_eq.mp hy₂.2
    rcases hy₁' with ⟨hm1, hr1⟩
    rcases hy₂' with ⟨hm2, hr2⟩
    by_contra hne
    have hne' : eY y₁ ≠ eY y₂ := fun h => hne (eY.injective h)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hsub : (Finset.univ.filter fun y' => M₁ x y' = true ∧ eY y' < eY y₁) ⊂
          (Finset.univ.filter fun y' => M₁ x y' = true ∧ eY y' < eY y₂) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hlt⟩
        · have hy1_in : y₁ ∈ Finset.univ.filter (fun y' => M₁ x y' = true ∧ eY y' < eY y₂) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hlt⟩
          rw [← heq, Finset.mem_filter] at hy1_in
          exact (lt_irrefl _) hy1_in.2.2
      have hcard := Finset.card_lt_card hsub
      change rankRow x y₁ < rankRow x y₂ at hcard
      omega
    · have hsub : (Finset.univ.filter fun y' => M₁ x y' = true ∧ eY y' < eY y₂) ⊂
          (Finset.univ.filter fun y' => M₁ x y' = true ∧ eY y' < eY y₁) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hlt⟩
        · have hy2_in : y₂ ∈ Finset.univ.filter (fun y' => M₁ x y' = true ∧ eY y' < eY y₁) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2, hlt⟩
          rw [← heq, Finset.mem_filter] at hy2_in
          exact (lt_irrefl _) hy2_in.2.2
      have hcard := Finset.card_lt_card hsub
      change rankRow x y₂ < rankRow x y₁ at hcard
      omega
  · ext x y
    rw [Matrix.sum_apply]
    dsimp only [boolMat]
    by_cases hm : M₁ x y = true
    · have hr_lt : rankRow x y < d := by
        have hsub : (Finset.univ.filter fun y' => M₁ x y' = true ∧ eY y' < eY y) ⊂
            (Finset.univ.filter fun y' => M₁ x y' = true) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => by rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1⟩, fun heq => ?_⟩
          have hy_in : y ∈ Finset.univ.filter (fun y' => M₁ x y' = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
          rw [← heq, Finset.mem_filter] at hy_in
          exact (lt_irrefl _) hy_in.2.2
        have hlt := Finset.card_lt_card hsub
        change rankRow x y < boolRowDeg M₁ x at hlt
        exact lt_of_lt_of_le hlt (hrow x)
      let ℓ₀ : Fin d := ⟨rankRow x y, hr_lt⟩
      simp only [hm, ↓reduceIte]
      symm
      calc (∑ ℓ : Fin d, if B ℓ x y = true then (1 : ℝ) else 0)
          = if B ℓ₀ x y = true then (1 : ℝ) else 0 := by
            refine Finset.sum_eq_single ℓ₀ (fun ℓ _ hne => ?_)
              (fun hn => absurd (Finset.mem_univ _) hn)
            have hf : B ℓ x y = false := by
              dsimp only [B]
              rw [decide_eq_false_iff_not]
              intro ⟨_, hr⟩
              exact hne (Fin.ext hr.symm)
            simp [hf]
        _ = 1 := by simp [B, ℓ₀, hm]
    · have hmf : M₁ x y = false := Bool.eq_false_of_not_eq_true hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      have hf : B ℓ x y = false := by simp [B, hmf]
      simp [hf]

/-- Every Boolean matrix `M` admits a thin blocky decomposition of size `2 * dgc M`. -/
theorem exists_hasThinBlockyDecomp_two_mul {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    HasThinBlockyDecomp M (2 * dgc M) := by
  obtain ⟨M₁, M₂, hsum, hrow, hcol⟩ := exists_degenerate_edge_split (isDegenerate_dgc M)
  obtain ⟨B₁, hB1_thin, hB1_sum⟩ := slice_rows_to_thinBlocky hrow
  have hcolT : ∀ y : Y, boolRowDeg (fun y x => M₂ x y) y ≤ dgc M := hcol
  obtain ⟨B₂T, hB2T_thin, hB2T_sum⟩ := slice_rows_to_thinBlocky hcolT
  let d := dgc M
  let B₂ : Fin d → X → Y → Bool := fun ℓ x y => B₂T ℓ y x
  have hB2_thin : ∀ ℓ : Fin d, IsThinBlockyMatrix (B₂ ℓ) := by
    intro ℓ
    obtain ⟨k, a, b, hspec, hthin⟩ := hB2T_thin ℓ
    refine ⟨k, b, a, fun x y => by simp only [B₂, hspec y x, and_comm], fun c => ?_⟩
    rcases hthin c with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hB2_sum : boolMat M₂ = ∑ ℓ : Fin d, boolMat (B₂ ℓ) := by
    ext x y
    have hxy := congrFun (congrFun hB2T_sum y) x
    simp only [Matrix.sum_apply, boolMat] at hxy ⊢
    exact hxy
  let B : Fin (d + d) → X → Y → Bool := fun i =>
    if h : i.val < d then B₁ ⟨i.val, h⟩ else B₂ ⟨i.val - d, by omega⟩
  have hdecomp : HasThinBlockyDecomp M (d + d) := by
    refine ⟨B, ?_, ?_⟩
    · intro i
      dsimp only [B]
      split_ifs with h
      · exact hB1_thin ⟨i.val, h⟩
      · exact hB2_thin ⟨i.val - d, by omega⟩
    · rw [hsum, hB1_sum, hB2_sum]
      ext x y
      simp only [Matrix.add_apply, Matrix.sum_apply]
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [B]
        split_ifs with hlt
        · exact congrFun (congrFun (congrArg boolMat (congrArg B₁ (Fin.ext rfl))) x) y
        · exact absurd i.isLt (by simpa only [Fin.val_castAdd] using hlt)
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [B]
        split_ifs with hlt
        · exfalso
          simp only [Fin.val_natAdd] at hlt
          omega
        · exact congrFun (congrFun (congrArg boolMat (congrArg B₂ (Fin.ext (by simp)))) x) y
  simpa only [two_mul] using hdecomp

/-- Every Boolean matrix `M` admits a thin blocky decomposition of size at most `2 * dgc M`. -/
theorem exists_hasThinBlockyDecomp {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    ∃ k : ℕ, HasThinBlockyDecomp M k :=
  ⟨2 * dgc M, exists_hasThinBlockyDecomp_two_mul M⟩

/-- Every Boolean matrix `M` admits a `±1` blocky decomposition (`HasBlockyPMDecomp`). -/
theorem exists_hasBlockyPMDecomp {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    ∃ k : ℕ, HasBlockyPMDecomp M k :=
  let ⟨k, hk⟩ := exists_hasThinBlockyDecomp M
  ⟨k, hasThinBlockyDecomp_to_hasBlockyPMDecomp hk⟩

/-- **`thinBl(M)`:** minimum number of thin blocky matrices whose `+1`-sum equals `M`. -/
noncomputable def thinBl {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) : ℕ :=
  @Nat.find (HasThinBlockyDecomp M) (Classical.decPred _) (exists_hasThinBlockyDecomp M)

/-- **`bl(M)` (Definition 4):** minimum `k` such that `M` is a `±1`-linear combination of `k`
blocky matrices. -/
noncomputable def bl {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) : ℕ :=
  @Nat.find (HasBlockyPMDecomp M) (Classical.decPred _) (exists_hasBlockyPMDecomp M)

/-- `bl M ≤ thinBl M`. -/
theorem bl_le_thinBl {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    bl M ≤ thinBl M := by
  have hspec := @Nat.find_spec (HasThinBlockyDecomp M) (Classical.decPred _)
    (exists_hasThinBlockyDecomp M)
  exact @Nat.find_min' (HasBlockyPMDecomp M) (Classical.decPred _)
    (exists_hasBlockyPMDecomp M) _ (hasThinBlockyDecomp_to_hasBlockyPMDecomp hspec)

/-- `γ₂(M) ≤ bl(M)` (`Property 2.4(3)`). -/
theorem gamma2Norm_boolMat_le_bl {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    gamma2Norm (boolMat M) ≤ (bl M : ℝ) := by
  obtain ⟨B, ε, hB, hε, hsum⟩ :=
    @Nat.find_spec (HasBlockyPMDecomp M) (Classical.decPred _) (exists_hasBlockyPMDecomp M)
  change boolMat M = ∑ i : Fin (bl M), (ε i : ℝ) • boolMat (B i) at hsum
  rw [hsum]
  calc gamma2Norm (∑ i : Fin (bl M), (ε i : ℝ) • boolMat (B i))
      ≤ ∑ i : Fin (bl M), gamma2Norm ((ε i : ℝ) • boolMat (B i)) := gamma2Norm_sum_le _ _
    _ ≤ ∑ _i : Fin (bl M), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [gamma2Norm_smul]
        have habs : |(ε i : ℝ)| = 1 := by rcases hε i with h1 | h1 <;> simp [h1]
        rw [habs, one_mul]
        exact gamma2Norm_boolMat_le_one_of_isBlockyMatrix (hB i)
    _ = (bl M : ℝ) := by simp

/-- `γ₂(M) ≤ thinBl(M)`. -/
theorem gamma2Norm_boolMat_le_thinBl {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    gamma2Norm (boolMat M) ≤ (thinBl M : ℝ) :=
  (gamma2Norm_boolMat_le_bl M).trans (by exact_mod_cast bl_le_thinBl M)

/-- **Claim 2.1 (`γ₂(M) ≤ 2 √(dgc(M))`):**
Every Boolean matrix `M` satisfies `gamma2Norm (boolMat M) ≤ 2 * Real.sqrt (dgc M : ℝ)`. -/
theorem claim2_1_gamma2_le_two_sqrt_dgc {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    gamma2Norm (boolMat M) ≤ 2 * Real.sqrt (dgc M : ℝ) := by
  classical
  obtain ⟨M₁, M₂, hsum, hrow, hcol⟩ := exists_degenerate_edge_split (isDegenerate_dgc M)
  have hM1 : gamma2Norm (boolMat M₁) ≤ Real.sqrt (dgc M : ℝ) := by
    let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
    let Xfac : Matrix (Fin (Fintype.card Y)) X ℝ := fun a x => boolMat M₁ x (eY.symm a)
    let Yfac : Matrix (Fin (Fintype.card Y)) Y ℝ := fun a y => if a = eY y then 1 else 0
    have hXY : Xfacᵀ * Yfac = boolMat M₁ := by
      ext x y
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      dsimp only [Xfac, Yfac]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Equiv.symm_apply_apply]
    have hcX : colMaxNorm Xfac ≤ Real.sqrt (dgc M : ℝ) := by
      refine colMaxNorm_le_of_forall (Real.sqrt_nonneg _) fun x => ?_
      dsimp only [vecNorm]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [vecNormSq, Xfac]
      rw [Equiv.sum_comp eY.symm (fun y => (boolMat M₁ x y) ^ 2)]
      have hsq : ∑ y : Y, (boolMat M₁ x y) ^ 2 = (boolRowDeg M₁ x : ℝ) := by
        dsimp only [boolMat, boolRowDeg]
        have hterm : ∀ y : Y, (if M₁ x y = true then (1 : ℝ) else 0) ^ 2 =
            if M₁ x y = true then 1 else 0 := fun y => by cases M₁ x y <;> norm_num
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsq]
      exact_mod_cast hrow x
    have hcY : colMaxNorm Yfac ≤ 1 := by
      refine colMaxNorm_le_of_forall zero_le_one fun y => ?_
      dsimp only [vecNorm]
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [vecNormSq, Yfac]
      simp [Finset.mem_univ]
    calc gamma2Norm (boolMat M₁) ≤ colMaxNorm Xfac * colMaxNorm Yfac :=
          gamma2Norm_le_of_factor Xfac Yfac hXY
      _ ≤ Real.sqrt (dgc M : ℝ) * 1 :=
          mul_le_mul hcX hcY (colMaxNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (dgc M : ℝ) := mul_one _
  have hM2 : gamma2Norm (boolMat M₂) ≤ Real.sqrt (dgc M : ℝ) := by
    let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let Xfac : Matrix (Fin (Fintype.card X)) X ℝ := fun a x => if a = eX x then 1 else 0
    let Yfac : Matrix (Fin (Fintype.card X)) Y ℝ := fun a y => boolMat M₂ (eX.symm a) y
    have hXY : Xfacᵀ * Yfac = boolMat M₂ := by
      ext x y
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      dsimp only [Xfac, Yfac]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Equiv.symm_apply_apply]
    have hcX : colMaxNorm Xfac ≤ 1 := by
      refine colMaxNorm_le_of_forall zero_le_one fun x => ?_
      dsimp only [vecNorm]
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [vecNormSq, Xfac]
      simp [Finset.mem_univ]
    have hcY : colMaxNorm Yfac ≤ Real.sqrt (dgc M : ℝ) := by
      refine colMaxNorm_le_of_forall (Real.sqrt_nonneg _) fun y => ?_
      dsimp only [vecNorm]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [vecNormSq, Yfac]
      rw [Equiv.sum_comp eX.symm (fun x => (boolMat M₂ x y) ^ 2)]
      have hsq : ∑ x : X, (boolMat M₂ x y) ^ 2 = (boolColDeg M₂ y : ℝ) := by
        dsimp only [boolMat, boolColDeg]
        have hterm : ∀ x : X, (if M₂ x y = true then (1 : ℝ) else 0) ^ 2 =
            if M₂ x y = true then 1 else 0 := fun x => by cases M₂ x y <;> norm_num
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsq]
      exact_mod_cast hcol y
    calc gamma2Norm (boolMat M₂) ≤ colMaxNorm Xfac * colMaxNorm Yfac :=
          gamma2Norm_le_of_factor Xfac Yfac hXY
      _ ≤ 1 * Real.sqrt (dgc M : ℝ) :=
          mul_le_mul hcX hcY (colMaxNorm_nonneg _) zero_le_one
      _ = Real.sqrt (dgc M : ℝ) := one_mul _
  rw [hsum]
  calc gamma2Norm (boolMat M₁ + boolMat M₂)
      ≤ gamma2Norm (boolMat M₁) + gamma2Norm (boolMat M₂) := gamma2Norm_add_le _ _
    _ ≤ Real.sqrt (dgc M : ℝ) + Real.sqrt (dgc M : ℝ) := add_le_add hM1 hM2
    _ = 2 * Real.sqrt (dgc M : ℝ) := by ring

/-- **Thin Blocky Sparsity Bound:** every nonempty submatrix `B[A × C]` of a thin blocky matrix
`B` contains at most `|A| + |C| - 1` one-entries. -/
theorem thinBlocky_subNNZ_le {X Y : Type} {B : X → Y → Bool} (hB : IsThinBlockyMatrix B)
    {A : Finset X} {C : Finset Y} (hA : A.Nonempty) (hC : C.Nonempty) :
    subNNZ B A C ≤ A.card + C.card - 1 := by
  classical
  obtain ⟨k, a, b, hspec, hthin⟩ := hB
  let cRow : Fin k → Prop := fun c => ∀ x₁ x₂ : X, a x₁ = some c → a x₂ = some c → x₁ = x₂
  let Rused : Finset (Fin k) := Finset.univ.filter fun c =>
    cRow c ∧ (∃ x ∈ A, a x = some c) ∧ (∃ y ∈ C, b y = some c)
  let Cused : Finset (Fin k) := Finset.univ.filter fun c =>
    ¬ cRow c ∧ (∃ x ∈ A, a x = some c) ∧ (∃ y ∈ C, b y = some c)
  let P1 : Finset (X × Y) := (A ×ˢ C).filter fun p =>
    ∃ c ∈ Rused, a p.1 = some c ∧ b p.2 = some c
  let P2 : Finset (X × Y) := (A ×ˢ C).filter fun p =>
    ∃ c ∈ Cused, a p.1 = some c ∧ b p.2 = some c
  have hsub : (A ×ˢ C).filter (fun p => B p.1 p.2 = true) ⊆ P1 ∪ P2 := by
    intro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have htrue : B x y = true := hp.2
    rw [hspec x y, decide_eq_true_eq] at htrue
    obtain ⟨c, hax, hby⟩ := htrue
    by_cases hcr : cRow c
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr hp.1, c,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr, ⟨x, hp.1.1, hax⟩, ⟨y, hp.1.2, hby⟩⟩,
          hax, hby⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr hp.1, c,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr, ⟨x, hp.1.1, hax⟩, ⟨y, hp.1.2, hby⟩⟩,
          hax, hby⟩)
  have hP1_le : P1.card ≤ (C.filter fun y => ∃ c ∈ Rused, b y = some c).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.2) (fun ⟨x, y⟩ hp => by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨c, hcR, _, hby⟩ := hp.2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.2, c, hcR, hby⟩))
      (fun ⟨x₁, y₁⟩ hp1 ⟨x₂, y₂⟩ hp2 heq => by
        dsimp only at heq; subst heq
        rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
        obtain ⟨c₁, hcR1, hax1, hby1⟩ := hp1.2
        obtain ⟨c₂, _, hax2, hby2⟩ := hp2.2
        have hc_eq : c₁ = c₂ := Option.some.inj (hby1.symm.trans hby2)
        subst hc_eq
        have hcr := (Finset.mem_filter.mp hcR1).2.1
        exact Prod.ext (hcr x₁ x₂ hax1 hax2) rfl)
  have hP2_le : P2.card ≤ (A.filter fun x => ∃ c ∈ Cused, a x = some c).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) (fun ⟨x, y⟩ hp => by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨c, hcC, hax, _⟩ := hp.2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.1, c, hcC, hax⟩))
      (fun ⟨x₁, y₁⟩ hp1 ⟨x₂, y₂⟩ hp2 heq => by
        dsimp only at heq; subst heq
        rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
        obtain ⟨c₁, hcC1, hax1, hby1⟩ := hp1.2
        obtain ⟨c₂, _, hax2, hby2⟩ := hp2.2
        have hc_eq : c₁ = c₂ := Option.some.inj (hax1.symm.trans hax2)
        subst hc_eq
        have hncr := (Finset.mem_filter.mp hcC1).2.1
        rcases hthin c₁ with hcr | hcc
        · exact absurd hcr hncr
        · exact Prod.ext rfl (hcc y₁ y₂ hby1 hby2))
  have hdisj_C : Disjoint (C.filter fun y => ∃ c ∈ Rused, b y = some c)
      (C.filter fun y => ∃ c ∈ Cused, b y = some c) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_filter] at hy1 hy2
    obtain ⟨c₁, hc1, hby1⟩ := hy1.2
    obtain ⟨c₂, hc2, hby2⟩ := hy2.2
    have hce : c₁ = c₂ := Option.some.inj (hby1.symm.trans hby2)
    subst hce
    exact (Finset.mem_filter.mp hc2).2.1 (Finset.mem_filter.mp hc1).2.1
  have hdisj_A : Disjoint (A.filter fun x => ∃ c ∈ Cused, a x = some c)
      (A.filter fun x => ∃ c ∈ Rused, a x = some c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    obtain ⟨c₁, hc1, hax1⟩ := hx1.2
    obtain ⟨c₂, hc2, hax2⟩ := hx2.2
    have hce : c₁ = c₂ := Option.some.inj (hax1.symm.trans hax2)
    subst hce
    exact (Finset.mem_filter.mp hc1).2.1 (Finset.mem_filter.mp hc2).2.1
  have hsum_C : (C.filter fun y => ∃ c ∈ Rused, b y = some c).card +
      (C.filter fun y => ∃ c ∈ Cused, b y = some c).card ≤ C.card := by
    rw [← Finset.card_union_of_disjoint hdisj_C]
    exact Finset.card_le_card fun y hy => by
      rcases Finset.mem_union.mp hy with hy | hy <;> exact (Finset.mem_filter.mp hy).1
  have hsum_A : (A.filter fun x => ∃ c ∈ Cused, a x = some c).card +
      (A.filter fun x => ∃ c ∈ Rused, a x = some c).card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint hdisj_A]
    exact Finset.card_le_card fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx <;> exact (Finset.mem_filter.mp hx).1
  have hCused_le : Cused.Nonempty → 1 ≤ (C.filter fun y => ∃ c ∈ Cused, b y = some c).card := by
    rintro ⟨c, hc⟩
    obtain ⟨y, hy, hby⟩ := (Finset.mem_filter.mp hc).2.2.2
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, c, hc, hby⟩⟩
  have hRused_le : Rused.Nonempty → 1 ≤ (A.filter fun x => ∃ c ∈ Rused, a x = some c).card := by
    rintro ⟨c, hc⟩
    obtain ⟨x, hx, hax⟩ := (Finset.mem_filter.mp hc).2.2.1
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, c, hc, hax⟩⟩
  have hunion : P1.card + P2.card ≤ A.card + C.card - 1 := by
    by_cases hR : Rused.Nonempty
    · by_cases hCne : Cused.Nonempty
      · have h1 := hRused_le hR
        have h2 := hCused_le hCne
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hCne
        have hP2_0 : P2 = ∅ := by
          ext ⟨x, y⟩; simp [P2, hCne]
        rw [hP2_0, Finset.card_empty]
        have ha1 : 1 ≤ A.card := hA.card_pos
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      have hP1_0 : P1 = ∅ := by
        ext ⟨x, y⟩; simp [P1, hR]
      rw [hP1_0, Finset.card_empty]
      have hc1 : 1 ≤ C.card := hC.card_pos
      omega
  dsimp only [subNNZ]
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le P1 P2)).trans hunion

/- Helper: total one-entries on `A × C` are bounded by `thinBl M * (|A| + |C| - 1)`. -/
private theorem subNNZ_le_thinBl_mul {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool)
    {A : Finset X} {C : Finset Y} (hA : A.Nonempty) (hC : C.Nonempty) :
    subNNZ M A C ≤ thinBl M * (A.card + C.card - 1) := by
  obtain ⟨B, hthin, hsum⟩ := @Nat.find_spec (HasThinBlockyDecomp M) (Classical.decPred _)
    (exists_hasThinBlockyDecomp M)
  change boolMat M = ∑ i : Fin (thinBl M), boolMat (B i) at hsum
  have hsubNNZ_sum : (subNNZ M A C : ℝ) = ∑ i : Fin (thinBl M), (subNNZ (B i) A C : ℝ) := by
    have h1 : (subNNZ M A C : ℝ) = ∑ x ∈ A, ∑ y ∈ C, boolMat M x y := by
      rw [subNNZ_eq_sum_subRowDeg]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [subRowDeg, boolMat]
      simp [Finset.sum_boole]
    have h2 : ∀ i : Fin (thinBl M),
        (subNNZ (B i) A C : ℝ) = ∑ x ∈ A, ∑ y ∈ C, boolMat (B i) x y := by
      intro i
      rw [subNNZ_eq_sum_subRowDeg]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [subRowDeg, boolMat]
      simp [Finset.sum_boole]
    rw [h1]
    simp_rw [h2, hsum, Matrix.sum_apply]
    simp_rw [Finset.sum_comm (s := C)]
    exact Finset.sum_comm
  have hle_real : (subNNZ M A C : ℝ) ≤ ((thinBl M * (A.card + C.card - 1) : ℕ) : ℝ) := by
    rw [hsubNNZ_sum]
    calc ∑ i : Fin (thinBl M), (subNNZ (B i) A C : ℝ)
        ≤ ∑ _i : Fin (thinBl M), ((A.card + C.card - 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact_mod_cast thinBlocky_subNNZ_le (hthin i) hA hC
      _ = ((thinBl M * (A.card + C.card - 1) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul]
  exact_mod_cast hle_real

/-- **Claim 2.2 (with `[TOMON25-E4]` Repair):**
Every Boolean matrix `M` satisfies `dgc M ≤ 2 * thinBl M` (hence `(dgc M : ℝ) / 2 ≤ thinBl M`)
and `thinBl M ≤ 2 * dgc M`, with strict inequality `dgc M < 2 * thinBl M` whenever `M ≠ 0`. -/
theorem claim2_2_thinBl_bounds {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    dgc M ≤ 2 * thinBl M ∧
    ((∃ x y, M x y = true) → dgc M < 2 * thinBl M) ∧
    thinBl M ≤ 2 * dgc M := by
  have hup : thinBl M ≤ 2 * dgc M :=
    @Nat.find_min' (HasThinBlockyDecomp M) (Classical.decPred _)
      (exists_hasThinBlockyDecomp M) (2 * dgc M) (exists_hasThinBlockyDecomp_two_mul M)
  have hdeg_le : IsDegenerate M (2 * thinBl M) := by
    intro A C hA hC
    have hnnz_bound := subNNZ_le_thinBl_mul M hA hC
    by_cases hAC : A.card ≤ C.card
    · have hmin : ∃ y ∈ C, subColDeg M A y ≤ 2 * thinBl M := by
        by_contra hgt
        push Not at hgt
        have hsum_col : C.card * (2 * thinBl M + 1) ≤ subNNZ M A C := by
          rw [subNNZ_eq_sum_subColDeg]
          calc C.card * (2 * thinBl M + 1)
              = ∑ _y ∈ C, (2 * thinBl M + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ y ∈ C, subColDeg M A y := Finset.sum_le_sum fun y hy => hgt y hy
        have ha1 : 1 ≤ A.card := hA.card_pos
        have hbad : thinBl M * (A.card + C.card - 1) ≤ thinBl M * (2 * C.card - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hle1 : C.card * (2 * thinBl M + 1) ≤ thinBl M * (2 * C.card - 1) :=
          le_trans hsum_col (le_trans hnnz_bound hbad)
        have hmul : thinBl M * (2 * C.card - 1) ≤ 2 * C.card * thinBl M := by
          calc thinBl M * (2 * C.card - 1) ≤ thinBl M * (2 * C.card) :=
                Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = 2 * C.card * thinBl M := by ring
        nlinarith [hC.card_pos]
      exact Or.inr hmin
    · have hCA : C.card ≤ A.card := by omega
      have hmin : ∃ x ∈ A, subRowDeg M C x ≤ 2 * thinBl M := by
        by_contra hgt
        push Not at hgt
        have hsum_row : A.card * (2 * thinBl M + 1) ≤ subNNZ M A C := by
          rw [subNNZ_eq_sum_subRowDeg]
          calc A.card * (2 * thinBl M + 1)
              = ∑ _x ∈ A, (2 * thinBl M + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ x ∈ A, subRowDeg M C x := Finset.sum_le_sum fun x hx => hgt x hx
        have hc1 : 1 ≤ C.card := hC.card_pos
        have hbad : thinBl M * (A.card + C.card - 1) ≤ thinBl M * (2 * A.card - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hle1 : A.card * (2 * thinBl M + 1) ≤ thinBl M * (2 * A.card - 1) :=
          le_trans hsum_row (le_trans hnnz_bound hbad)
        have hmul : thinBl M * (2 * A.card - 1) ≤ 2 * A.card * thinBl M := by
          calc thinBl M * (2 * A.card - 1) ≤ thinBl M * (2 * A.card) :=
                Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = 2 * A.card * thinBl M := by ring
        nlinarith [hA.card_pos]
      exact Or.inl hmin
  have hlow : dgc M ≤ 2 * thinBl M := dgc_le_of_isDegenerate hdeg_le
  refine ⟨hlow, fun hne => ?_, hup⟩
  obtain ⟨x₀, y₀, hm⟩ := hne
  have htb_pos : 1 ≤ thinBl M := by
    by_contra h0
    have hz : thinBl M = 0 := by omega
    obtain ⟨B, _, hsum⟩ := @Nat.find_spec (HasThinBlockyDecomp M) (Classical.decPred _)
      (exists_hasThinBlockyDecomp M)
    change boolMat M = ∑ i : Fin (thinBl M), boolMat (B i) at hsum
    have hxy := congrFun (congrFun hsum x₀) y₀
    rw [Matrix.sum_apply] at hxy
    have hsum0 : (∑ i : Fin (thinBl M), boolMat (B i) x₀ y₀) = 0 :=
      Finset.sum_eq_zero fun i _ =>
        absurd (lt_of_lt_of_eq i.isLt hz) (Nat.not_lt_zero _)
    rw [hsum0] at hxy
    simp [boolMat, hm] at hxy
  have hdeg_strict : IsDegenerate M (2 * thinBl M - 1) := by
    intro A C hA hC
    have hnnz_bound := subNNZ_le_thinBl_mul M hA hC
    by_cases hAC : A.card ≤ C.card
    · refine Or.inr ?_
      by_contra hgt
      push Not at hgt
      have hsum_col : C.card * (2 * thinBl M) ≤ subNNZ M A C := by
        rw [subNNZ_eq_sum_subColDeg]
        calc C.card * (2 * thinBl M) = ∑ _y ∈ C, (2 * thinBl M) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ y ∈ C, subColDeg M A y := Finset.sum_le_sum fun y hy => by
              have := hgt y hy; omega
      have ha1 : 1 ≤ A.card := hA.card_pos
      have hc1 : 1 ≤ C.card := hC.card_pos
      have hbad : thinBl M * (A.card + C.card - 1) ≤ thinBl M * (2 * C.card - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hstrict : thinBl M * (2 * C.card - 1) < C.card * (2 * thinBl M) := by
        have : thinBl M * (2 * C.card - 1) + thinBl M = thinBl M * (2 * C.card) := by
          rw [← Nat.mul_add_one]
          congr 1; omega
        nlinarith
      omega
    · have hCA : C.card ≤ A.card := by omega
      refine Or.inl ?_
      by_contra hgt
      push Not at hgt
      have hsum_row : A.card * (2 * thinBl M) ≤ subNNZ M A C := by
        rw [subNNZ_eq_sum_subRowDeg]
        calc A.card * (2 * thinBl M) = ∑ _x ∈ A, (2 * thinBl M) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ A, subRowDeg M C x := Finset.sum_le_sum fun x hx => by
              have := hgt x hx; omega
      have ha1 : 1 ≤ A.card := hA.card_pos
      have hc1 : 1 ≤ C.card := hC.card_pos
      have hbad : thinBl M * (A.card + C.card - 1) ≤ thinBl M * (2 * A.card - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hstrict : thinBl M * (2 * A.card - 1) < A.card * (2 * thinBl M) := by
        have : thinBl M * (2 * A.card - 1) + thinBl M = thinBl M * (2 * A.card) := by
          rw [← Nat.mul_add_one]
          congr 1; omega
        nlinarith
      omega
  have hd_le := dgc_le_of_isDegenerate hdeg_strict
  omega

/-- **`[TOMON25-E4]` Counterexample Witness:** on the `1 × 1` all-zero matrix, `dgc = 0` and
`thinBl = 0`, refuting the unguarded strict inequality `dgc M < 2 * thinBl M` while `≤` holds. -/
theorem tomon25_e4_zero_counterexample :
    let M₀ : Fin 1 → Fin 1 → Bool := fun _ _ => false
    dgc M₀ = 0 ∧ thinBl M₀ = 0 ∧ ¬ (dgc M₀ < 2 * thinBl M₀) ∧ dgc M₀ ≤ 2 * thinBl M₀ := by
  intro M₀
  have hd : dgc M₀ = 0 := (dgc_eq_zero_iff M₀).mpr fun _ _ => rfl
  have htb : thinBl M₀ = 0 := by
    have h0 : HasThinBlockyDecomp M₀ 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by
      ext i j; simp [M₀, boolMat]⟩
    exact Nat.eq_zero_of_le_zero (@Nat.find_min' (HasThinBlockyDecomp M₀) (Classical.decPred _)
      (exists_hasThinBlockyDecomp M₀) 0 h0)
  rw [hd, htb]
  decide

end BlockyAndThinBlocky

/-! ## Section 4: Dense One-Sided Bounded-Degree Submatrix Extraction (`Lemma 3.1`) -/

section Lemma31

/- Helper: on a nonempty domain `A₀ × B₀` maximizing `subAvgDeg M`, every vertex has degree at
least `subAvgDeg M A₀ B₀ / 2`. -/
private theorem min_deg_of_max_subAvgDeg {X Y : Type}
    {M : X → Y → Bool} (U : Finset X) (V : Finset Y)
    {A₀ : Finset X} {B₀ : Finset Y} (hA₀ : A₀.Nonempty) (hB₀ : B₀.Nonempty)
    (hAU : A₀ ⊆ U) (hBV : B₀ ⊆ V)
    (hmax : ∀ A ∈ U.powerset.filter Finset.Nonempty, ∀ B ∈ V.powerset.filter Finset.Nonempty,
      subAvgDeg M A B ≤ subAvgDeg M A₀ B₀)
    (hpos : 0 < subAvgDeg M A₀ B₀) :
    (∀ x ∈ A₀, subAvgDeg M A₀ B₀ / 2 ≤ (subRowDeg M B₀ x : ℝ)) ∧
    (∀ y ∈ B₀, subAvgDeg M A₀ B₀ / 2 ≤ (subColDeg M A₀ y : ℝ)) := by
  classical
  set d₀ := subAvgDeg M A₀ B₀
  have hden_pos : (0 : ℝ) < (A₀.card : ℝ) + (B₀.card : ℝ) := by
    have := hA₀.card_pos; have := hB₀.card_pos; positivity
  have hnnz_pos : 0 < subNNZ M A₀ B₀ := by
    dsimp only [d₀, subAvgDeg] at hpos
    by_contra hz
    have h0 : subNNZ M A₀ B₀ = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  constructor
  · intro x hx
    by_cases h1 : A₀.card = 1
    · have hA1 : A₀ = {x} := Finset.card_eq_one.mp h1 |>.elim fun z hz => by
        rw [hz, Finset.mem_singleton] at hx; subst hx; exact hz
      have hrow_eq : subRowDeg M B₀ x = subNNZ M A₀ B₀ := by
        rw [subNNZ_eq_sum_subRowDeg, hA1, Finset.sum_singleton]
      rw [hrow_eq]
      dsimp only [d₀, subAvgDeg]
      rw [h1]
      have hb1 : (1 : ℝ) ≤ (B₀.card : ℝ) := by exact_mod_cast hB₀.card_pos
      have hnnz_nn : (0 : ℝ) ≤ (subNNZ M A₀ B₀ : ℝ) := Nat.cast_nonneg _
      have hdiv : (2 * (subNNZ M A₀ B₀ : ℝ)) / ((1 : ℕ) + (B₀.card : ℝ)) / 2 ≤
          (subNNZ M A₀ B₀ : ℝ) := by
        rw [div_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact hdiv
    · have hA'_ne : (A₀.erase x).Nonempty := by
        have hgt : 1 < A₀.card := lt_of_le_of_ne hA₀.card_pos (Ne.symm h1)
        exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
      have hle := hmax (A₀.erase x)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hAU),
          hA'_ne⟩)
        B₀ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBV, hB₀⟩)
      by_contra hlt
      push Not at hlt
      have he_eq : (subNNZ M (A₀.erase x) B₀ : ℝ) =
          (subNNZ M A₀ B₀ : ℝ) - (subRowDeg M B₀ x : ℝ) := by
        have hnat : subNNZ M A₀ B₀ = subNNZ M (A₀.erase x) B₀ + subRowDeg M B₀ x := by
          rw [subNNZ_eq_sum_subRowDeg, subNNZ_eq_sum_subRowDeg,
            ← Finset.sum_erase_add A₀ (fun z => subRowDeg M B₀ z) hx, add_comm]
        have : (subNNZ M (A₀.erase x) B₀ : ℝ) + (subRowDeg M B₀ x : ℝ) =
            (subNNZ M A₀ B₀ : ℝ) := by exact_mod_cast hnat.symm
        linarith
      have hcard_eq : ((A₀.erase x).card : ℝ) = (A₀.card : ℝ) - 1 := by
        have hc : (A₀.erase x).card + 1 = A₀.card := Finset.card_erase_add_one hx
        have : ((A₀.erase x).card : ℝ) + 1 = (A₀.card : ℝ) := by exact_mod_cast hc
        linarith
      have hden'_pos : (0 : ℝ) < ((A₀.erase x).card : ℝ) + (B₀.card : ℝ) := by
        have := hA'_ne.card_pos; have := hB₀.card_pos; positivity
      dsimp only [d₀, subAvgDeg] at hlt hle
      rw [div_le_div_iff₀ hden'_pos hden_pos, he_eq, hcard_eq] at hle
      have hlt2 : 2 * (subRowDeg M B₀ x : ℝ) <
          (2 * (subNNZ M A₀ B₀ : ℝ)) / ((A₀.card : ℝ) + (B₀.card : ℝ)) := by linarith
      rw [lt_div_iff₀ hden_pos] at hlt2
      nlinarith
  · intro y hy
    by_cases h1 : B₀.card = 1
    · have hB1 : B₀ = {y} := Finset.card_eq_one.mp h1 |>.elim fun z hz => by
        rw [hz, Finset.mem_singleton] at hy; subst hy; exact hz
      have hcol_eq : subColDeg M A₀ y = subNNZ M A₀ B₀ := by
        rw [subNNZ_eq_sum_subColDeg, hB1, Finset.sum_singleton]
      rw [hcol_eq]
      dsimp only [d₀, subAvgDeg]
      rw [h1]
      have ha1 : (1 : ℝ) ≤ (A₀.card : ℝ) := by exact_mod_cast hA₀.card_pos
      have hnnz_nn : (0 : ℝ) ≤ (subNNZ M A₀ B₀ : ℝ) := Nat.cast_nonneg _
      have hdiv : (2 * (subNNZ M A₀ B₀ : ℝ)) / ((A₀.card : ℝ) + (1 : ℕ)) / 2 ≤
          (subNNZ M A₀ B₀ : ℝ) := by
        rw [div_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact hdiv
    · have hB'_ne : (B₀.erase y).Nonempty := by
        have hgt : 1 < B₀.card := lt_of_le_of_ne hB₀.card_pos (Ne.symm h1)
        exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy]; omega)
      have hle := hmax A₀ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAU, hA₀⟩)
        (B₀.erase y)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hBV),
          hB'_ne⟩)
      by_contra hlt
      push Not at hlt
      have he_eq : (subNNZ M A₀ (B₀.erase y) : ℝ) =
          (subNNZ M A₀ B₀ : ℝ) - (subColDeg M A₀ y : ℝ) := by
        have hnat : subNNZ M A₀ B₀ = subNNZ M A₀ (B₀.erase y) + subColDeg M A₀ y := by
          rw [subNNZ_eq_sum_subColDeg, subNNZ_eq_sum_subColDeg,
            ← Finset.sum_erase_add B₀ (fun z => subColDeg M A₀ z) hy, add_comm]
        have : (subNNZ M A₀ (B₀.erase y) : ℝ) + (subColDeg M A₀ y : ℝ) =
            (subNNZ M A₀ B₀ : ℝ) := by exact_mod_cast hnat.symm
        linarith
      have hcard_eq : ((B₀.erase y).card : ℝ) = (B₀.card : ℝ) - 1 := by
        have hc : (B₀.erase y).card + 1 = B₀.card := Finset.card_erase_add_one hy
        have : ((B₀.erase y).card : ℝ) + 1 = (B₀.card : ℝ) := by exact_mod_cast hc
        linarith
      have hden'_pos : (0 : ℝ) < (A₀.card : ℝ) + ((B₀.erase y).card : ℝ) := by
        have := hA₀.card_pos; have := hB'_ne.card_pos; positivity
      dsimp only [d₀, subAvgDeg] at hlt hle
      rw [div_le_div_iff₀ hden'_pos hden_pos, he_eq, hcard_eq] at hle
      have hlt2 : 2 * (subColDeg M A₀ y : ℝ) <
          (2 * (subNNZ M A₀ B₀ : ℝ)) / ((A₀.card : ℝ) + (B₀.card : ℝ)) := by linarith
      rw [lt_div_iff₀ hden_pos] at hlt2
      nlinarith

/- Core one-sided case of Lemma 3.1 assuming `|B₀| ≤ |A₀|` at the maximizer `(A₀, B₀)`. -/
private theorem lemma3_1_row_bounded_of_ge {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} {d : ℝ} (hd : 0 < d)
    {A₀ : Finset X} {B₀ : Finset Y} (hA₀ : A₀.Nonempty) (hB₀ : B₀.Nonempty)
    (hmax : ∀ A ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
      ∀ B ∈ (Finset.univ : Finset Y).powerset.filter Finset.Nonempty,
      subAvgDeg M A B ≤ subAvgDeg M A₀ B₀)
    (hd0_ge : d ≤ subAvgDeg M A₀ B₀) (hcard_ge : B₀.card ≤ A₀.card) :
    ∃ (A' : Finset X) (B' : Finset Y), A'.Nonempty ∧ B'.Nonempty ∧
      d / 3 ≤ subAvgDeg M A' B' ∧ 0 < subAvgDeg M A' B' ∧
      (∀ x ∈ A', subAvgDeg M A' B' / 2 ≤ (subRowDeg M B' x : ℝ)) ∧
      (∀ y ∈ B', subAvgDeg M A' B' / 2 ≤ (subColDeg M A' y : ℝ)) ∧
      (∀ x ∈ A', (subRowDeg M B' x : ℝ) ≤ 6 * subAvgDeg M A' B') := by
  classical
  set d₀ := subAvgDeg M A₀ B₀
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hd hd0_ge
  have ⟨hmin_row, _⟩ := min_deg_of_max_subAvgDeg Finset.univ Finset.univ hA₀ hB₀
    (Finset.subset_univ _) (Finset.subset_univ _) hmax hd₀_pos
  let C : Finset X := A₀.filter fun x => 2 * d₀ < (subRowDeg M B₀ x : ℝ)
  let A₁ : Finset X := A₀ \ C
  have hC_half : 2 * (C.card : ℝ) ≤ (A₀.card : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hC_ne : C.Nonempty := by
      by_contra hce
      rw [Finset.not_nonempty_iff_eq_empty] at hce
      simp [hce] at hgt
      linarith
    have hsum_C : 2 * d₀ * (C.card : ℝ) < (subNNZ M A₀ B₀ : ℝ) := by
      have h1 : 2 * d₀ * (C.card : ℝ) < ∑ x ∈ C, (subRowDeg M B₀ x : ℝ) := by
        calc 2 * d₀ * (C.card : ℝ) = (C.card : ℝ) * (2 * d₀) := by ring
          _ = ∑ _x ∈ C, (2 * d₀) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ x ∈ C, (subRowDeg M B₀ x : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hC_ne fun x hx => (Finset.mem_filter.mp hx).2
      have h2 : ∑ x ∈ C, (subRowDeg M B₀ x : ℝ) ≤ ∑ x ∈ A₀, (subRowDeg M B₀ x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Nat.cast_nonneg _
      have h3 : (∑ x ∈ A₀, (subRowDeg M B₀ x : ℝ)) = (subNNZ M A₀ B₀ : ℝ) := by
        rw [subNNZ_eq_sum_subRowDeg]; push_cast; rfl
      linarith
    have hden_pos : (0 : ℝ) < (A₀.card : ℝ) + (B₀.card : ℝ) := by
      have := hA₀.card_pos; have := hB₀.card_pos; positivity
    have he_eq : (subNNZ M A₀ B₀ : ℝ) = d₀ * ((A₀.card : ℝ) + (B₀.card : ℝ)) / 2 := by
      dsimp only [d₀, subAvgDeg]
      field_simp [hden_pos.ne']
    have hB_le : (B₀.card : ℝ) ≤ (A₀.card : ℝ) := by exact_mod_cast hcard_ge
    nlinarith
  have hA1_half : (A₀.card : ℝ) ≤ 2 * (A₁.card : ℝ) := by
    have hsub : C ⊆ A₀ := Finset.filter_subset _ _
    have hcs : A₁.card + C.card = A₀.card := by
      have hi := Finset.card_sdiff_add_card_inter A₀ C
      rwa [Finset.inter_eq_right.mpr hsub] at hi
    have hcr : (A₁.card : ℝ) + (C.card : ℝ) = (A₀.card : ℝ) := by exact_mod_cast hcs
    linarith
  have hA1_ne : A₁.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have ha0 : (A₀.card : ℝ) ≤ 0 := by simpa [he] using hA1_half
    have ha_pos : (0 : ℝ) < (A₀.card : ℝ) := Nat.cast_pos.mpr hA₀.card_pos
    linarith
  have havg_A1 : d₀ / 3 ≤ subAvgDeg M A₁ B₀ := by
    dsimp only [subAvgDeg]
    have hden1_pos : (0 : ℝ) < (A₁.card : ℝ) + (B₀.card : ℝ) := by
      have := hA1_ne.card_pos; have := hB₀.card_pos; positivity
    rw [div_le_div_iff₀ (by norm_num) hden1_pos]
    have he_ge : d₀ / 2 * (A₁.card : ℝ) ≤ (subNNZ M A₁ B₀ : ℝ) := by
      have h1 : (∑ x ∈ A₁, d₀ / 2) ≤ ∑ x ∈ A₁, (subRowDeg M B₀ x : ℝ) :=
        Finset.sum_le_sum fun x hx => hmin_row x (Finset.sdiff_subset hx)
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm (A₁.card : ℝ) (d₀ / 2)] at h1
      have h2 : (∑ x ∈ A₁, (subRowDeg M B₀ x : ℝ)) = (subNNZ M A₁ B₀ : ℝ) := by
        rw [subNNZ_eq_sum_subRowDeg]; push_cast; rfl
      linarith
    have hB_le : (B₀.card : ℝ) ≤ 2 * (A₁.card : ℝ) := by
      have : (B₀.card : ℝ) ≤ (A₀.card : ℝ) := by exact_mod_cast hcard_ge
      linarith
    nlinarith
  let pairs := (A₁.powerset.filter Finset.Nonempty) ×ˢ (B₀.powerset.filter Finset.Nonempty)
  have hp_ne : pairs.Nonempty := ⟨(A₁, B₀), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hA1_ne⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hB₀⟩⟩⟩
  obtain ⟨⟨A', B'⟩, hmem, hmax'⟩ := Finset.exists_max_image pairs (fun p => subAvgDeg M p.1 p.2) hp_ne
  rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_filter,
    Finset.mem_powerset] at hmem
  rcases hmem with ⟨⟨hAA1, hA'⟩, ⟨hBB0, hB'⟩⟩
  have hmax'' : ∀ A ∈ A₁.powerset.filter Finset.Nonempty,
      ∀ B ∈ B₀.powerset.filter Finset.Nonempty, subAvgDeg M A B ≤ subAvgDeg M A' B' :=
    fun A hA B hB => hmax' (A, B) (Finset.mem_product.mpr ⟨hA, hB⟩)
  have hd'_ge : d₀ / 3 ≤ subAvgDeg M A' B' :=
    havg_A1.trans (hmax'' A₁ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hA1_ne⟩)
      B₀ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hB₀⟩))
  have hd'_pos : 0 < subAvgDeg M A' B' := lt_of_lt_of_le (by positivity) hd'_ge
  have ⟨hmin_r', hmin_c'⟩ := min_deg_of_max_subAvgDeg A₁ B₀ hA' hB' hAA1 hBB0 hmax'' hd'_pos
  refine ⟨A', B', hA', hB', by linarith, hd'_pos, hmin_r', hmin_c', fun x hx => ?_⟩
  have hxA1 : x ∈ A₁ := hAA1 hx
  have hx_notC : x ∉ C := (Finset.mem_sdiff.mp hxA1).2
  have hxA0 : x ∈ A₀ := (Finset.mem_sdiff.mp hxA1).1
  have hle_2d0 : (subRowDeg M B₀ x : ℝ) ≤ 2 * d₀ := by
    by_contra hgt
    push Not at hgt
    exact hx_notC (Finset.mem_filter.mpr ⟨hxA0, hgt⟩)
  have hsub_deg : subRowDeg M B' x ≤ subRowDeg M B₀ x :=
    Finset.card_le_card (Finset.filter_subset_filter _ hBB0)
  have hsub_deg_r : (subRowDeg M B' x : ℝ) ≤ (subRowDeg M B₀ x : ℝ) := by exact_mod_cast hsub_deg
  linarith

/-- **Lemma 3.1 (`lemma3_1_dense_bounded_deg_submatrix`):**
Let `M : X → Y → Bool` be a Boolean matrix of average degree at least `d > 0` (with
`[Nonempty X] [Nonempty Y]`). Then `M` contains a nonempty submatrix `M[A' × B']` of average
degree `d' ≥ d / 3` such that every row and column of `M[A' × B']` contains at least `d' / 2`
one-entries, and either every row of `M[A' × B']` has at most `6 * d'` ones or every column of
`M[A' × B']` has at most `6 * d'` ones. -/
theorem lemma3_1_dense_bounded_deg_submatrix {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {M : X → Y → Bool} {d : ℝ} (hd : 0 < d) (havg : d ≤ avgDeg M) :
    ∃ (A' : Finset X) (B' : Finset Y), A'.Nonempty ∧ B'.Nonempty ∧
      d / 3 ≤ subAvgDeg M A' B' ∧ 0 < subAvgDeg M A' B' ∧
      (∀ x ∈ A', subAvgDeg M A' B' / 2 ≤ (subRowDeg M B' x : ℝ)) ∧
      (∀ y ∈ B', subAvgDeg M A' B' / 2 ≤ (subColDeg M A' y : ℝ)) ∧
      ((∀ x ∈ A', (subRowDeg M B' x : ℝ) ≤ 6 * subAvgDeg M A' B') ∨
       (∀ y ∈ B', (subColDeg M A' y : ℝ) ≤ 6 * subAvgDeg M A' B')) := by
  classical
  let pairs := ((Finset.univ : Finset X).powerset.filter Finset.Nonempty) ×ˢ
    ((Finset.univ : Finset Y).powerset.filter Finset.Nonempty)
  have hp_ne : pairs.Nonempty := ⟨(Finset.univ, Finset.univ), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.univ_nonempty⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.univ_nonempty⟩⟩⟩
  obtain ⟨⟨A₀, B₀⟩, hmem, hmax⟩ :=
    Finset.exists_max_image pairs (fun p => subAvgDeg M p.1 p.2) hp_ne
  rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hmem
  have hA₀ : A₀.Nonempty := hmem.1.2
  have hB₀ : B₀.Nonempty := hmem.2.2
  have hmax' : ∀ A ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
      ∀ B ∈ (Finset.univ : Finset Y).powerset.filter Finset.Nonempty,
      subAvgDeg M A B ≤ subAvgDeg M A₀ B₀ :=
    fun A hA B hB => hmax (A, B) (Finset.mem_product.mpr ⟨hA, hB⟩)
  have havg_univ : avgDeg M = subAvgDeg M Finset.univ Finset.univ := by
    dsimp only [avgDeg, subAvgDeg]
    rw [boolNNZ_eq_subNNZ_univ]
    simp
  have hd0_ge : d ≤ subAvgDeg M A₀ B₀ := by
    refine havg.trans ?_
    rw [havg_univ]
    exact hmax' Finset.univ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      Finset.univ_nonempty⟩) Finset.univ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.univ_nonempty⟩)
  by_cases hcard : B₀.card ≤ A₀.card
  · obtain ⟨A', B', hA', hB', h1, h2, h3, h4, h5⟩ :=
      lemma3_1_row_bounded_of_ge hd hA₀ hB₀ hmax' hd0_ge hcard
    exact ⟨A', B', hA', hB', h1, h2, h3, h4, Or.inl h5⟩
  · have hcardT : A₀.card ≤ B₀.card := by omega
    let MT : Y → X → Bool := fun y x => M x y
    have hmaxT : ∀ B ∈ (Finset.univ : Finset Y).powerset.filter Finset.Nonempty,
        ∀ A ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
        subAvgDeg MT B A ≤ subAvgDeg MT B₀ A₀ := by
      intro B hB A hA
      have hs : ∀ U V, subAvgDeg MT V U = subAvgDeg M U V := fun U V => by
        dsimp only [subAvgDeg, MT]
        rw [subNNZ_transpose, add_comm]
      rw [hs, hs]
      exact hmax' A hA B hB
    have hd0_geT : d ≤ subAvgDeg MT B₀ A₀ := by
      have hs : subAvgDeg MT B₀ A₀ = subAvgDeg M A₀ B₀ := by
        dsimp only [subAvgDeg, MT]; rw [subNNZ_transpose, add_comm]
      linarith
    obtain ⟨B', A', hB', hA', h1, h2, h3, h4, h5⟩ :=
      lemma3_1_row_bounded_of_ge hd hB₀ hA₀ hmaxT hd0_geT hcardT
    have havg_eq : subAvgDeg MT B' A' = subAvgDeg M A' B' := by
      dsimp only [subAvgDeg, MT]; rw [subNNZ_transpose, add_comm]
    rw [havg_eq] at h1 h2 h3 h4 h5
    exact ⟨A', B', hA', hB', h1, h2, h4, h3, Or.inr h5⟩

end Lemma31

end PNP.Tomon25BlockyDegeneracyCore
