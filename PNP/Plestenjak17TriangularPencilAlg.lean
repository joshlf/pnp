/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Plestenjak17BivDetTransformCore

/-!
# Plestenjak (2017) Triangular Pencil Identity, Repaired Lemma 2, and Constructive Algorithm 3

This module formalizes Section 4 of Bor Plestenjak, *"Minimal determinantal representations of
bivariate polynomials"*, *Linear Algebra and its Applications* **533** (2017), pp. 338–357
(`doi:10.1016/j.laa.2017.07.013`, `arXiv:1607.03969`), together with verified repairs of published
indexing, update, and ordering defects:

1. **Unit-Lower-Triangular Pencil & Determinant Identity (`Section 1`, Paper Eqs. `(11)–(13)`):**
   - Over any commutative ring `R`, defines the recursive bivariate polynomials `qPolyStage α β k j`
     and the `n × n` pencil matrix `pencilMatrix P` (`A + x B + y C`).
   - Proves `det_pencilMatrix`: multiplying on the right by the unit-lower-triangular column matrix
     of `q_1, ..., q_{n-1}` reduces `det (A + x B + y C)` to
     `γ_{00} + γ_{10} x + ∑_{j=1}^{n-2} γ_j q_j + p_{n,0} x q_{n-1}`.
2. **Repaired Banded Lower-Triangular Haar Basis (`Section 2`, Paper Lemma 2):**
   - Repairs Lemma 2's printed index range `k = 1, ..., n - 2` (which omitted `k = n - 1`, invoked
     at Step 13 of Algorithm 3) by proving the banded lower-triangular Haar-basis property for all
     `1 ≤ k ≤ n - 1` (in particular `k = 2, ..., n - 1`), plus the explicit `k = n - 1` boundary
     matrix `!![1]`.
   - Defines constructive forward substitution `forwardSolve` and proves exact solution and
     uniqueness for any nonsingular lower-triangular system.
3. **Stage-Difference & Homogeneous-Part Lemmas (`Section 3`, Paper Eqs. `(15)–(21)`):**
   - Establishes the exact leading homogeneous part of `q^{(k)}_j`, its `y^j` coefficient
     `(-1)^j ∏_{i < j} ξ_i`, and the exact degree-`(j - k + 1)` homogeneous part of the stage
     difference `q^{(k)}_j - q^{(k-1)}_j`.
4. **Repaired Constructive Algorithm 3 & Remark 4 (`Section 4`, Paper Algorithm 3 & Remark 4):**
   - Repairs Algorithm 3 Line 14's `k = n - 1` coefficient overwrite bug by using `α_{j,ℓ}`
     uniformly across all rows `j = k, ..., n - 1`, and proves the exact `p_{n,0}(1 - α_{n-1,n-1}) x²`
     discrepancy witness when `α_{n-1,n-1}` is replaced by `1`.
   - Proves constructive correctness `plestenjak_algorithm3_correct` over **any** field `K`
     containing the `n - 1` simple roots `ξ`, allowing a single zero root placed last
     (`ξ_{n-1} = 0`, Remark 4), and proves the obstruction when `ξ_1 = 0` for `n ≥ 3`.
   - Includes the direct `1 × 1` linear case `linear_affineDetRep` for degree `≤ 1` polynomials.
-/

set_option autoImplicit false

namespace PNP.Plestenjak17TriangularPencilAlg

open scoped BigOperators Matrix Polynomial
open MvPolynomial
open PNP.CaiChenLiCharNe2HessianCore (AffineDetRep HasDetRep)
open PNP.Plestenjak17BivDetTransformCore

/-! ## Section 1: Unit-Lower-Triangular Pencil & Exact Determinant Identity -/

/-- Parameters defining Plestenjak's `n × n` bivariate pencil (Paper Eq. `(12)`). -/
structure PencilData (R : Type*) (n : ℕ) where
  -- Constant `(0, 0)` entry `γ_{00}`.
  γ00 : R
  -- `x`-coefficient `(0, 0)` entry `γ_{10}`.
  γ10 : R
  -- Leading `x`-coefficient `(0, n - 1)` entry `p_{n,0}`.
  pTop : R
  -- Top-row constants `γ_j` for `1 ≤ j ≤ n - 2`.
  γ : ℕ → R
  -- Subdiagonal `x`-coefficients `α_{j, ℓ}` for `1 ≤ ℓ ≤ j ≤ n - 1`.
  α : ℕ → ℕ → R
  -- Subdiagonal `y`-coefficients `β_{j, ℓ}` for `1 ≤ ℓ ≤ j ≤ n - 1`.
  β : ℕ → ℕ → R

/-- Linear form `f_{j, ℓ}(x, y) = α_{j, ℓ} x + β_{j, ℓ} y` (Paper Section 4). -/
noncomputable def linForm {R : Type*} [CommSemiring R] (α β : ℕ → ℕ → R) (j ℓ : ℕ) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.C (α j ℓ) * bivX + MvPolynomial.C (β j ℓ) * bivY

/-- Every `linForm` is homogeneous of degree `1`. -/
theorem linForm_isHomogeneous {R : Type*} [CommSemiring R] (α β : ℕ → ℕ → R) (j ℓ : ℕ) :
    (linForm α β j ℓ).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_C_mul_X (α j ℓ) 0).add
    (MvPolynomial.isHomogeneous_C_mul_X (β j ℓ) 1)

/-- Stage-`k` recursively defined bivariate polynomials `q^{(k)}_j(x, y)` (Paper Eq. `(15)`):
`q^{(k)}_0 = 1`, `q^{(k)}_j = ∑_{ℓ=1}^{min(j, k)} f_{j, ℓ} q^{(k)}_{j - ℓ}`. -/
noncomputable def qPolyStage {R : Type*} [CommSemiring R]
    (α β : ℕ → ℕ → R) (k : ℕ) : ℕ → MvPolynomial (Fin 2) R
  | 0 => 1
  | j + 1 =>
      ∑ ℓ : Fin (min (j + 1) k),
        linForm α β (j + 1) (ℓ.val + 1) * qPolyStage α β k (j - ℓ.val)

/-- Base value `qPolyStage α β k 0 = 1`. -/
@[simp] theorem qPolyStage_zero {R : Type*} [CommSemiring R] (α β : ℕ → ℕ → R) (k : ℕ) :
    qPolyStage α β k 0 = 1 := by
  rw [qPolyStage]

/-- Unfolding recurrence for `qPolyStage` indexed over `Finset.Icc 1 (min (j + 1) k)`. -/
theorem qPolyStage_succ {R : Type*} [CommSemiring R] (α β : ℕ → ℕ → R) (k j : ℕ) :
    qPolyStage α β k (j + 1) =
      ∑ ℓ ∈ Finset.Icc 1 (min (j + 1) k),
        linForm α β (j + 1) ℓ * qPolyStage α β k (j + 1 - ℓ) := by
  rw [qPolyStage]
  refine Finset.sum_nbij (fun ℓ : Fin (min (j + 1) k) => ℓ.val + 1) ?_ ?_ ?_ ?_
  · intro ℓ _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ℓ.isLt⟩
  · intro a _ b _ hab
    exact Fin.ext (Nat.succ.inj hab)
  · intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro ℓ _
    have hsub : j + 1 - (ℓ.val + 1) = j - ℓ.val := by omega
    rw [hsub]

/-- Unfolding recurrence for `qPolyStage` when `j ≤ k` (`min j k = j`), indexed over `range j`. -/
theorem qPolyStage_eq_sum_lt {R : Type*} [CommSemiring R] (α β : ℕ → ℕ → R) {k j : ℕ}
    (hj : j ≤ k) (hpos : 1 ≤ j) :
    qPolyStage α β k j =
      ∑ c ∈ Finset.range j, linForm α β j (j - c) * qPolyStage α β k c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [qPolyStage_succ, Nat.min_eq_left hj]
  refine Finset.sum_nbij (fun ℓ => m + 1 - ℓ) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha
    obtain ⟨_, hb2⟩ := Finset.mem_Icc.mp hb
    dsimp at hab
    omega
  · intro c hc
    have hclt : c < m + 1 := Finset.mem_range.mp hc
    exact ⟨m + 1 - c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
  · intro ℓ hℓ
    obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hℓ
    have hinv : m + 1 - (m + 1 - ℓ) = ℓ := by omega
    rw [hinv]

/-- Constant matrix `A` of Plestenjak's pencil `A + x B + y C` (Paper Algorithm 3). -/
def pencilMatA {R : Type*} [CommRing R] {n : ℕ} (P : PencilData R n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then P.γ00
      else if j.val = n - 1 then 0
      else P.γ j.val
    else if i = j then 1 else 0

/-- `x`-coefficient matrix `B` of Plestenjak's pencil `A + x B + y C` (Paper Algorithm 3). -/
def pencilMatB {R : Type*} [CommRing R] {n : ℕ} (P : PencilData R n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then P.γ10
      else if j.val = n - 1 then P.pTop
      else 0
    else if j.val < i.val then -(P.α i.val (i.val - j.val)) else 0

/-- `y`-coefficient matrix `C` of Plestenjak's pencil `A + x B + y C` (Paper Algorithm 3). -/
def pencilMatC {R : Type*} [CommRing R] {n : ℕ} (P : PencilData R n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i.val = 0 then 0
    else if j.val < i.val then -(P.β i.val (i.val - j.val)) else 0

/-- The bivariate polynomial matrix `A + x B + y C` associated to `P : PencilData R n`
(Paper Eq. `(12)`). -/
noncomputable def pencilMatrix {R : Type*} [CommRing R] {n : ℕ} (P : PencilData R n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin 2) R) :=
  Matrix.of fun i j =>
    MvPolynomial.C (pencilMatA P i j) + MvPolynomial.C (pencilMatB P i j) * bivX +
      MvPolynomial.C (pencilMatC P i j) * bivY

/-- Entrywise formula for `pencilMatrix P` matching Paper Eq. `(12)`. -/
theorem pencilMatrix_apply {R : Type*} [CommRing R] {n : ℕ} (_hn : 2 ≤ n) (P : PencilData R n)
    (i j : Fin n) :
    pencilMatrix P i j =
      if i.val = 0 then
        if j.val = 0 then MvPolynomial.C P.γ00 + MvPolynomial.C P.γ10 * bivX
        else if j.val = n - 1 then MvPolynomial.C P.pTop * bivX
        else MvPolynomial.C (P.γ j.val)
      else if i = j then 1
      else if j.val < i.val then -linForm P.α P.β i.val (i.val - j.val)
      else 0 := by
  simp only [pencilMatrix, pencilMatA, pencilMatB, pencilMatC, Matrix.of_apply, linForm]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, map_zero, zero_mul, add_zero]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte]
      by_cases hjn : j.val = n - 1
      · simp [hjn]
      · simp [hjn]
  · simp only [hi, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte]
      by_cases hlt : j.val < i.val
      · simp only [hlt, ↓reduceIte, map_neg, map_zero, zero_add]
        ring
      · simp [hlt]

/-- The expanded determinant polynomial `d(x, y)` of Paper Eq. `(13)`. -/
noncomputable def pencilDetPoly {R : Type*} [CommRing R] {n : ℕ} (P : PencilData R n) :
    MvPolynomial (Fin 2) R :=
  (MvPolynomial.C P.γ00 + MvPolynomial.C P.γ10 * bivX) +
    (∑ j ∈ Finset.Icc 1 (n - 2), MvPolynomial.C (P.γ j) * qPolyStage P.α P.β (n - 1) j) +
    MvPolynomial.C P.pTop * bivX * qPolyStage P.α P.β (n - 1) (n - 1)

/-- The unit lower-triangular column transformation matrix used in Paper Eq. `(12)–(13)`. -/
noncomputable def pencilUnitLower {R : Type*} [CommRing R] {n : ℕ} (P : PencilData R n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin 2) R) :=
  Matrix.of fun i j =>
    if j = i then 1
    else if j.val = 0 then qPolyStage P.α P.β (n - 1) i.val
    else 0

/-- `pencilUnitLower P` is lower triangular with `1`s on the diagonal, hence has determinant `1`. -/
theorem det_pencilUnitLower {R : Type*} [CommRing R] {n : ℕ} (P : PencilData R n) :
    (pencilUnitLower P).det = 1 := by
  have hlt : (pencilUnitLower P).IsLowerTriangular := by
    intro i j hij
    have hne : j ≠ i := ne_of_gt hij
    have hj0 : j.val ≠ 0 := by
      have : i.val < j.val := hij
      omega
    simp [pencilUnitLower, hne, hj0]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [pencilUnitLower]

/-- **Exact Unit-Lower-Triangular Determinant Identity (Paper Eqs. `(12)–(13)`):**
Over any commutative ring `R` and any `n ≥ 2`, `det (pencilMatrix P) = pencilDetPoly P`. -/
theorem det_pencilMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (P : PencilData R n) :
    (pencilMatrix P).det = pencilDetPoly P := by
  let M := pencilMatrix P
  let U := pencilUnitLower P
  have hdetU : U.det = 1 := det_pencilUnitLower P
  have hmul_det : M.det = (M * U).det := by
    rw [Matrix.det_mul, hdetU, mul_one]
  rw [hmul_det]
  have hcol0_top : (M * U) ⟨0, by omega⟩ ⟨0, by omega⟩ = pencilDetPoly P := by
    rw [Matrix.mul_apply]
    have h0_split : ∀ j : Fin n,
        M ⟨0, by omega⟩ j * U j ⟨0, by omega⟩ =
          if j.val = 0 then MvPolynomial.C P.γ00 + MvPolynomial.C P.γ10 * bivX
          else if j.val = n - 1 then
            MvPolynomial.C P.pTop * bivX * qPolyStage P.α P.β (n - 1) (n - 1)
          else MvPolynomial.C (P.γ j.val) * qPolyStage P.α P.β (n - 1) j.val := by
      intro j
      dsimp only [M]
      rw [pencilMatrix_apply hn P ⟨0, by omega⟩ j]
      simp only [↓reduceIte, U, pencilUnitLower, Matrix.of_apply]
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        simp [hj0, hj_eq.symm]
      · have hj_ne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
        simp only [hj0, hj_ne, ↓reduceIte]
        by_cases hjn : j.val = n - 1
        · simp [hjn]
        · simp [hjn]
    simp_rw [h0_split]
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have hnmem :
        (⟨n - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr
        ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ hnmem]
    simp only [↓reduceIte, show n - 1 ≠ 0 by omega]
    unfold pencilDetPoly
    have hmid :
        ∑ x ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase ⟨n - 1, by omega⟩,
          (if x.val = 0 then MvPolynomial.C P.γ00 + MvPolynomial.C P.γ10 * bivX
            else if x.val = n - 1 then
              MvPolynomial.C P.pTop * bivX * qPolyStage P.α P.β (n - 1) (n - 1)
            else MvPolynomial.C (P.γ x.val) * qPolyStage P.α P.β (n - 1) x.val) =
        ∑ j ∈ Finset.Icc 1 (n - 2), MvPolynomial.C (P.γ j) * qPolyStage P.α P.β (n - 1) j := by
      refine Finset.sum_nbij (fun x : Fin n => x.val) ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 : x ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxv0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
        have hxvn : x.val ≠ n - 1 := fun h => hx1 (Fin.ext h)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        refine ⟨⟨j, by omega⟩, ?_, rfl⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro x hx
        have hx1 : x ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxv0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
        have hxvn : x.val ≠ n - 1 := fun h => hx1 (Fin.ext h)
        simp [hxv0, hxvn]
    rw [hmid]
    ring
  have hcol0_rest : ∀ i : Fin n, i.val ≠ 0 → (M * U) i ⟨0, by omega⟩ = 0 := by
    intro i hi
    rw [Matrix.mul_apply]
    have hterm : ∀ j : Fin n, M i j * U j ⟨0, by omega⟩ =
        if j = i then qPolyStage P.α P.β (n - 1) i.val
        else if j.val < i.val then
          -(linForm P.α P.β i.val (i.val - j.val) * qPolyStage P.α P.β (n - 1) j.val)
        else 0 := by
      intro j
      dsimp only [M]
      rw [pencilMatrix_apply hn P i j]
      simp only [hi, ↓reduceIte, U, pencilUnitLower, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        have hi0 : (⟨0, by omega⟩ : Fin n) ≠ i := fun h => hi (congrArg Fin.val h).symm
        simp [hi0]
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        by_cases hlt : j.val < i.val
        · simp only [hlt, ↓reduceIte]
          by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            simp [hj0, hjeq.symm]
          · have hjne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
            simp [hjne]
        · simp [hlt]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hsub : ∑ x ∈ (Finset.univ : Finset (Fin n)).erase i,
        (if x = i then qPolyStage P.α P.β (n - 1) i.val
          else if x.val < i.val then
            -(linForm P.α P.β i.val (i.val - x.val) * qPolyStage P.α P.β (n - 1) x.val)
          else 0) =
        -(∑ c ∈ Finset.range i.val,
          linForm P.α P.β i.val (i.val - c) * qPolyStage P.α P.β (n - 1) c) := by
      rw [← Finset.sum_neg_distrib]
      have hfilt : ∑ x ∈ (Finset.univ : Finset (Fin n)).erase i,
          (if x = i then qPolyStage P.α P.β (n - 1) i.val
            else if x.val < i.val then
              -(linForm P.α P.β i.val (i.val - x.val) * qPolyStage P.α P.β (n - 1) x.val)
            else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n => x.val < i.val),
            -(linForm P.α P.β i.val (i.val - x.val) * qPolyStage P.α P.β (n - 1) x.val) := by
        have hstep : ∑ x ∈ (Finset.univ : Finset (Fin n)).erase i,
            (if x = i then qPolyStage P.α P.β (n - 1) i.val
              else if x.val < i.val then
                -(linForm P.α P.β i.val (i.val - x.val) * qPolyStage P.α P.β (n - 1) x.val)
              else 0) =
            ∑ x ∈ (Finset.univ : Finset (Fin n)).erase i,
              (if x.val < i.val then
                -(linForm P.α P.β i.val (i.val - x.val) * qPolyStage P.α P.β (n - 1) x.val)
              else 0) :=
          Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
        rw [hstep, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · intro ⟨_, hlt⟩; exact hlt
        · intro hlt; exact ⟨fun h => by subst h; omega, hlt⟩
      rw [hfilt]
      refine Finset.sum_nbij (fun x : Fin n => x.val) ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro c hc
        have hclt : c < i.val := Finset.mem_range.mp hc
        exact ⟨⟨c, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclt⟩, rfl⟩
      · intro x _; rfl
    rw [hsub, ← qPolyStage_eq_sum_lt P.α P.β (by omega : i.val ≤ n - 1) (by omega : 1 ≤ i.val)]
    ring
  have hcol_gt : ∀ i j : Fin n, j.val ≠ 0 → (M * U) i j = M i j := by
    intro i j hj
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [U, pencilUnitLower]
    · intro k _ hkj
      simp [U, pencilUnitLower, hkj.symm, hj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Matrix.det_succ_column_zero]
  rw [Fin.sum_univ_succ]
  have hrest_zero :
      ∑ i : Fin m, (-1 : MvPolynomial (Fin 2) R) ^ (i.succ : ℕ) *
        (M * U) i.succ 0 * ((M * U).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (M * U) i.succ 0 = 0 := hcol0_rest i.succ (Nat.succ_ne_zero i.val)
    rw [h0, mul_zero, zero_mul]
  rw [hrest_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  have htop : (M * U) 0 0 = pencilDetPoly P := hcol0_top
  rw [htop]
  have hsub_lt : ((M * U).submatrix (0 : Fin (m + 1)).succAbove Fin.succ).IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
    rw [hcol_gt a.succ b.succ (Nat.succ_ne_zero b.val)]
    dsimp only [M]
    rw [pencilMatrix_apply hn P a.succ b.succ]
    have hne : a.succ ≠ b.succ := fun h => ne_of_lt hab' (Fin.succ_injective _ h)
    have hnotlt : ¬ b < a := not_lt_of_gt hab'
    simp [hne, hnotlt]
  rw [Matrix.det_of_isLowerTriangular _ hsub_lt]
  have hprod1 : ∏ i : Fin m,
      ((M * U).submatrix (0 : Fin (m + 1)).succAbove Fin.succ) i i = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
    rw [hcol_gt i.succ i.succ (Nat.succ_ne_zero i.val)]
    dsimp only [M]
    rw [pencilMatrix_apply hn P i.succ i.succ]
    simp
  rw [hprod1, mul_one]

/-- Construct an `AffineDetRep R (pencilDetPoly P) n` directly from `P : PencilData R n`. -/
noncomputable def pencilAffineDetRep {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (P : PencilData R n) : AffineDetRep R (pencilDetPoly P) n :=
  mkBivAffineDetRep (pencilMatA P) (pencilMatB P) (pencilMatC P) (det_pencilMatrix hn P)

/-- Direct `1 × 1` affine determinantal representation for any bivariate polynomial of degree `≤ 1`
over any commutative ring `R`. -/
noncomputable def linear_affineDetRep {R : Type*} [CommRing R] {p : MvPolynomial (Fin 2) R}
    (hdeg : p.totalDegree ≤ 1) : AffineDetRep R p 1 :=
  mkBivAffineDetRep
    (Matrix.of fun _ _ => bivCoeff p 0 0)
    (Matrix.of fun _ _ => bivCoeff p 1 0)
    (Matrix.of fun _ _ => bivCoeff p 0 1) (by
      rw [Matrix.det_fin_one]
      simp only [Matrix.of_apply]
      conv_rhs => rw [bivPoly_eq_double_sum hdeg]
      simp [Finset.sum_range_succ, pow_zero, pow_one, mul_one]
      ring)

/-! ## Section 2: Repaired Banded Lower-Triangular Haar Basis (Paper Lemma 2) -/

/-- The `l`-th banded Haar polynomial `w_{l+1}(t) = ∏_{i < l} (t - ξ_i) ∏_{j ≥ l + k} (t - ξ_j)`
(Paper Eq. `(22)`, `0`-indexed `l : Fin (n - k)` for `1 ≤ k ≤ n - 1`). -/
noncomputable def wPoly {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    (k : ℕ) (l : Fin (n - k)) : Polynomial K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < l.val),
      (Polynomial.X - Polynomial.C (ξ i))) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => l.val + k ≤ j.val),
      (Polynomial.X - Polynomial.C (ξ j)))

/-- Every `wPoly ξ k l` is monic. -/
theorem wPoly_monic {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    (k : ℕ) (l : Fin (n - k)) : (wPoly ξ k l).Monic :=
  (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (ξ i)).mul
    (Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (ξ j))

private theorem card_filter_lt_fin {m a : ℕ} (ha : a ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < a)).card = a := by
  have hbij : (Finset.univ.filter (fun i : Fin m => i.val < a)).card =
      (Finset.range a).card := by
    refine Finset.card_nbij (fun i : Fin m => i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro x _ y _ hxy; exact Fin.ext hxy
    · intro c hc
      have hclt : c < a := Finset.mem_range.mp hc
      exact ⟨⟨c, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclt⟩, rfl⟩
  rw [hbij, Finset.card_range]

private theorem card_filter_ge_fin {m a : ℕ} (_ha : a ≤ m) :
    (Finset.univ.filter (fun i : Fin m => a ≤ i.val)).card = m - a := by
  have hbij : (Finset.univ.filter (fun i : Fin m => a ≤ i.val)).card =
      (Finset.Ico a m).card := by
    refine Finset.card_nbij (fun i : Fin m => i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
    · intro x _ y _ hxy; exact Fin.ext hxy
    · intro c hc
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hc
      exact ⟨⟨c, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Exact degree of `wPoly ξ k l`: `natDegree (wPoly ξ k l) = n - k - 1` for all `1 ≤ k ≤ n - 1`
(over any nontrivial commutative ring `K`). -/
theorem wPoly_natDegree {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ} (ξ : Fin (n - 1) → K)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (l : Fin (n - k)) :
    (wPoly ξ k l).natDegree = n - k - 1 := by
  unfold wPoly
  have hm1 : (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < l.val),
      (Polynomial.X - Polynomial.C (ξ i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (ξ i)
  have hm2 : (∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => l.val + k ≤ j.val),
      (Polynomial.X - Polynomial.C (ξ j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (ξ j)
  rw [hm1.natDegree_mul hm2]
  have hd1 : (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < l.val),
      (Polynomial.X - Polynomial.C (ξ i))).natDegree = l.val := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (ξ i)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_filter_lt_fin (by omega)
  have hd2 : (∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => l.val + k ≤ j.val),
      (Polynomial.X - Polynomial.C (ξ j))).natDegree = n - 1 - (l.val + k) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (ξ j)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_filter_ge_fin (by omega)
  rw [hd1, hd2]
  have hlt : l.val < n - k := l.isLt
  omega

/-- Strictly upper-triangular vanishing of `wPoly`: `wPoly ξ k l` vanishes at `ξ_r` for `r < l`. -/
theorem wPoly_eval_eq_zero_of_lt {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    {k : ℕ} (hk1 : 1 ≤ k) (_hkn : k ≤ n - 1) {r l : Fin (n - k)} (hrl : r.val < l.val) :
    (wPoly ξ k l).eval (ξ ⟨r.val, by omega⟩) = 0 := by
  unfold wPoly
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  have hmem : (⟨r.val, by omega⟩ : Fin (n - 1)) ∈
      Finset.univ.filter (fun i : Fin (n - 1) => i.val < l.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrl⟩
  have h0 : ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < l.val),
      (Polynomial.X - Polynomial.C (ξ i)).eval (ξ ⟨r.val, by omega⟩) = 0 :=
    Finset.prod_eq_zero hmem (by simp)
  rw [h0, zero_mul]

/-- Lower-band vanishing of `wPoly`: `wPoly ξ k l` vanishes at `ξ_r` whenever `l + k ≤ r`. -/
theorem wPoly_eval_eq_zero_of_band {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    {k : ℕ} (hk1 : 1 ≤ k) (_hkn : k ≤ n - 1) {r l : Fin (n - k)} (hband : l.val + k ≤ r.val) :
    (wPoly ξ k l).eval (ξ ⟨r.val, by omega⟩) = 0 := by
  unfold wPoly
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
  have hmem : (⟨r.val, by omega⟩ : Fin (n - 1)) ∈
      Finset.univ.filter (fun j : Fin (n - 1) => l.val + k ≤ j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hband⟩
  have h0 : ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => l.val + k ≤ j.val),
      (Polynomial.X - Polynomial.C (ξ j)).eval (ξ ⟨r.val, by omega⟩) = 0 :=
    Finset.prod_eq_zero hmem (by simp)
  rw [h0, mul_zero]

/-- Diagonal nonvanishing of `wPoly`: for injective `ξ` and `1 ≤ k ≤ n - 1`,
`(wPoly ξ k l).eval (ξ_l) ≠ 0`. -/
theorem wPoly_eval_diag_ne_zero {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {ξ : Fin (n - 1) → K} (hinj : Function.Injective ξ)
    {k : ℕ} (hk1 : 1 ≤ k) (_hkn : k ≤ n - 1) (l : Fin (n - k)) :
    (wPoly ξ k l).eval (ξ ⟨l.val, by omega⟩) ≠ 0 := by
  unfold wPoly
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
    (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  · have hilt : i.val < l.val := (Finset.mem_filter.mp hi).2
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr fun h => by
      have := congrArg Fin.val (hinj h); dsimp at this; omega
  · have hjge : l.val + k ≤ j.val := (Finset.mem_filter.mp hj).2
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr fun h => by
      have := congrArg Fin.val (hinj h); dsimp at this; omega

/-- The `(n - k) × (n - k)` Haar evaluation matrix `W_{r, l} = w_{l+1}(ξ_{r+1})`
(Paper Lemma 2 & Eq. `(24)`). -/
noncomputable def haarEvalMatrix {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) : Matrix (Fin (n - k)) (Fin (n - k)) K :=
  Matrix.of fun r l => (wPoly ξ k l).eval (ξ ⟨r.val, by omega⟩)

/-- `haarEvalMatrix` is lower triangular. -/
theorem haarEvalMatrix_isLowerTriangular {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (haarEvalMatrix ξ hk1 hkn).IsLowerTriangular := fun _ _ hlt =>
  wPoly_eval_eq_zero_of_lt ξ hk1 hkn hlt

/-- `haarEvalMatrix` is banded with lower bandwidth `k - 1` (`W_{r, l} = 0` for `l + k ≤ r`). -/
theorem haarEvalMatrix_banded {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) {r l : Fin (n - k)} (hband : l.val + k ≤ r.val) :
    haarEvalMatrix ξ hk1 hkn r l = 0 :=
  wPoly_eval_eq_zero_of_band ξ hk1 hkn hband

/-- `haarEvalMatrix` has nonzero diagonal entries and nonzero determinant (nonsingular). -/
theorem haarEvalMatrix_det_ne_zero {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {ξ : Fin (n - 1) → K} (hinj : Function.Injective ξ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (haarEvalMatrix ξ hk1 hkn).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ (haarEvalMatrix_isLowerTriangular ξ hk1 hkn)]
  exact Finset.prod_ne_zero_iff.mpr fun l _ => wPoly_eval_diag_ne_zero hinj hk1 hkn l

/-- Explicit `k = n - 1` boundary verification (repairing Lemma 2's omitted `k = n - 1` case):
when `k = n - 1`, `n - k = 1`, `wPoly ξ (n - 1) 0 = 1`, and `haarEvalMatrix` is the `1 × 1`
identity matrix `!![1]`. -/
theorem lemma2_boundary_k_eq_n_sub_one {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (ξ : Fin (n - 1) → K) :
    wPoly ξ (n - 1) ⟨0, by omega⟩ = 1 ∧
      haarEvalMatrix ξ (by omega : 1 ≤ n - 1) le_rfl ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
  have h1 : wPoly ξ (n - 1) ⟨0, by omega⟩ = 1 := by
    unfold wPoly
    have hf1 : Finset.univ.filter (fun i : Fin (n - 1) => i.val < 0) = ∅ := by
      ext i; simp
    have hf2 : Finset.univ.filter (fun j : Fin (n - 1) => 0 + (n - 1) ≤ j.val) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le, zero_add]; exact j.isLt
    rw [hf1, hf2]; simp
  refine ⟨h1, ?_⟩
  simp [haarEvalMatrix, h1]

/-- Recursive helper for constructive forward substitution on a lower-triangular `m × m` matrix. -/
noncomputable def forwardSolveAux {K : Type*} [Field K] {m : ℕ}
    (W : Matrix (Fin m) (Fin m) K) (rhs : Fin m → K) : (r : ℕ) → r < m → K
  | r, hr =>
      (rhs ⟨r, hr⟩ -
        ∑ l : Fin r, W ⟨r, hr⟩ ⟨l.val, by omega⟩ * forwardSolveAux W rhs l.val (by omega)) /
        W ⟨r, hr⟩ ⟨r, hr⟩

/-- Constructive forward substitution solving `W *ᵥ x = rhs` for lower-triangular nonsingular `W`. -/
noncomputable def forwardSolve {K : Type*} [Field K] {m : ℕ}
    (W : Matrix (Fin m) (Fin m) K) (rhs : Fin m → K) (r : Fin m) : K :=
  forwardSolveAux W rhs r.val r.isLt

private theorem forwardSolve_eq {K : Type*} [Field K] {m : ℕ} (W : Matrix (Fin m) (Fin m) K)
    (rhs : Fin m → K) (r : Fin m) :
    forwardSolve W rhs r =
      (rhs r - ∑ l : Fin r.val,
          W r ⟨l.val, by omega⟩ * forwardSolveAux W rhs l.val (by omega)) / W r r := by
  unfold forwardSolve
  rw [forwardSolveAux]

/-- Exact correctness of forward substitution: `W *ᵥ forwardSolve W rhs = rhs`. -/
theorem mulVec_forwardSolve {K : Type*} [Field K] {m : ℕ}
    {W : Matrix (Fin m) (Fin m) K} (hlt : W.IsLowerTriangular)
    (hdiag : ∀ r : Fin m, W r r ≠ 0) (rhs : Fin m → K) :
    W *ᵥ forwardSolve W rhs = rhs := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ l : Fin m, W r l * forwardSolve W rhs l =
      (∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < r.val),
          W r l * forwardSolve W rhs l) +
        W r r * forwardSolve W rhs r := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin m => l.val < r.val)]
    congr 1
    rw [Finset.sum_eq_single r]
    · intro l hl hne
      have hge : r.val ≤ l.val := Nat.not_lt.mp (Finset.mem_filter.mp hl).2
      have hrl : r < l := lt_of_le_of_ne hge (fun h => hne h.symm)
      rw [hlt hrl, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Nat.lt_irrefl r.val⟩) hnot
  rw [hsplit]
  have hsum_eq :
      ∑ l : Fin r.val,
        W r ⟨l.val, by omega⟩ * forwardSolveAux W rhs l.val (by omega) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < r.val),
        W r l * forwardSolve W rhs l := by
    refine Finset.sum_nbij (fun l : Fin r.val => (⟨l.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
    · intro a _ b _ hab
      have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext hv
    · intro l hl
      have hlt' : l.val < r.val := (Finset.mem_filter.mp hl).2
      exact ⟨⟨l.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro l _
      rfl
  rw [← hsum_eq, forwardSolve_eq, mul_div_cancel₀ _ (hdiag r)]
  ring

/-- Uniqueness of solutions to a lower-triangular nonsingular system. -/
theorem eq_forwardSolve_of_mulVec {K : Type*} [Field K] {m : ℕ}
    {W : Matrix (Fin m) (Fin m) K} (hlt : W.IsLowerTriangular)
    (hdiag : ∀ r : Fin m, W r r ≠ 0) {x rhs : Fin m → K} (hx : W *ᵥ x = rhs) :
    x = forwardSolve W rhs := by
  have h0 : W *ᵥ (x - forwardSolve W rhs) = 0 := by
    rw [Matrix.mulVec_sub, hx, mulVec_forwardSolve hlt hdiag rhs, sub_self]
  ext r
  have hstrong : ∀ k : ℕ, ∀ hk : k < m, (x - forwardSolve W rhs) ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hrow : (W *ᵥ (x - forwardSolve W rhs)) ⟨k, hk⟩ = 0 := congrFun h0 ⟨k, hk⟩
        rw [Matrix.mulVec, dotProduct] at hrow
        rw [Finset.sum_eq_single ⟨k, hk⟩] at hrow
        · exact (mul_eq_zero.mp hrow).resolve_left (hdiag ⟨k, hk⟩)
        · intro l _ hne
          by_cases hlt' : l.val < k
          · rw [ih l.val hlt' l.isLt, mul_zero]
          · have hgt : (⟨k, hk⟩ : Fin m) < l :=
              lt_of_le_of_ne (Nat.not_lt.mp hlt') (fun h => hne h.symm)
            rw [hlt hgt, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsub := hstrong r.val r.isLt
  exact sub_eq_zero.mp hsub

/-- **Repaired Lemma 2 (Plestenjak 2017, Lemma 2 — extended to `1 ≤ k ≤ n - 1`, covering
`k = 2, ..., n - 1`):** Over any field `K` and any injective `ξ : Fin (n - 1) → K`, the `n - k`
polynomials `wPoly ξ k l` (`l : Fin (n - k)`) form a basis of `{g : K[X] | g.natDegree < n - k}`,
with explicit forward-substitution coefficients solving `haarEvalMatrix ξ *ᵥ β = g ∘ ξ`. -/
theorem plestenjak_lemma2_haar_basis {K : Type*} [Field K] {n : ℕ}
    {ξ : Fin (n - 1) → K} (hinj : Function.Injective ξ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (∀ g : Polynomial K, g.natDegree < n - k →
      let β := forwardSolve (haarEvalMatrix ξ hk1 hkn) (fun r => g.eval (ξ ⟨r.val, by omega⟩))
      g = ∑ l : Fin (n - k), Polynomial.C (β l) * wPoly ξ k l) ∧
    (∀ c : Fin (n - k) → K,
      (∑ l : Fin (n - k), Polynomial.C (c l) * wPoly ξ k l) = 0 → c = 0) := by
  classical
  let W := haarEvalMatrix ξ hk1 hkn
  have hlt : W.IsLowerTriangular := haarEvalMatrix_isLowerTriangular ξ hk1 hkn
  have hdiag : ∀ r : Fin (n - k), W r r ≠ 0 := fun r => wPoly_eval_diag_ne_zero hinj hk1 hkn r
  constructor
  · intro g hdeg
    let rhs : Fin (n - k) → K := fun r => g.eval (ξ ⟨r.val, by omega⟩)
    have hfrom_sol : ∀ β : Fin (n - k) → K, W *ᵥ β = rhs →
        g = ∑ l : Fin (n - k), Polynomial.C (β l) * wPoly ξ k l := by
      intro β hsol
      let diff : Polynomial K := g - ∑ l : Fin (n - k), Polynomial.C (β l) * wPoly ξ k l
      have hdiff_deg : diff.natDegree < n - k := by
        have hsum_le : (∑ l : Fin (n - k), Polynomial.C (β l) * wPoly ξ k l).natDegree ≤ n - k - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le (n := n - k - 1) _ _ fun l _ => ?_
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [wPoly_natDegree ξ hk1 hkn l])
        have hsum_deg : (∑ l : Fin (n - k), Polynomial.C (β l) * wPoly ξ k l).natDegree < n - k := by
          omega
        exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hdeg hsum_deg)
      have hdiff_zero : diff = 0 := by
        by_contra hne
        let S : Finset K := Finset.univ.image fun r : Fin (n - k) => ξ ⟨r.val, by omega⟩
        have hcardS : S.card = n - k := by
          rw [Finset.card_image_of_injective _ fun a b hab => by
            have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext this]
          simp
        have hsub : S ⊆ diff.roots.toFinset := by
          intro x hx
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
          have hrow : (W *ᵥ β) r = rhs r := congrFun hsol r
          simp only [diff, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C]
          rw [Matrix.mulVec, dotProduct] at hrow
          have hsum_eval :
              ∑ l : Fin (n - k), β l * (wPoly ξ k l).eval (ξ ⟨r.val, by omega⟩) =
              ∑ l : Fin (n - k), W r l * β l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [W, haarEvalMatrix, Matrix.of_apply, mul_comm]
          rw [hsum_eval, hrow]
          exact sub_self _
        have hle1 : S.card ≤ diff.roots.toFinset.card := Finset.card_le_card hsub
        have hle2 : diff.roots.toFinset.card ≤ diff.roots.card := Multiset.toFinset_card_le _
        have hle3 : diff.roots.card ≤ diff.natDegree := Polynomial.card_roots' diff
        omega
      exact sub_eq_zero.mp hdiff_zero
    exact hfrom_sol (forwardSolve W rhs) (mulVec_forwardSolve hlt hdiag rhs)
  · intro c hc
    have hvec : W *ᵥ c = 0 := by
      ext r
      have hev := congrArg (Polynomial.eval (ξ ⟨r.val, by omega⟩)) hc
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_zero] at hev
      rw [Matrix.mulVec, dotProduct]
      have : ∑ l : Fin (n - k), W r l * c l =
          ∑ l : Fin (n - k), c l * (wPoly ξ k l).eval (ξ ⟨r.val, by omega⟩) :=
        Finset.sum_congr rfl fun l _ => by simp only [W, haarEvalMatrix, Matrix.of_apply, mul_comm]
      rw [this, hev]
      rfl
    have huniq := eq_forwardSolve_of_mulVec hlt hdiag hvec
    have hzero : W *ᵥ (0 : Fin (n - k) → K) = 0 := Matrix.mulVec_zero W
    have huniq0 := eq_forwardSolve_of_mulVec hlt hdiag hzero
    exact huniq.trans huniq0.symm

/-! ## Section 3: Homogeneous Bridge & Stage-Difference Lemmas for `qPolyStage` -/

/-- `R`-algebra homomorphism `H(x, y) ↦ H(t, 1)` sending bivariate polynomials to `R[X]`. -/
noncomputable def bivToUni {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval ![Polynomial.X, 1]

/-- `bivToUni` maps `bivX` to `Polynomial.X`. -/
@[simp] theorem bivToUni_bivX {R : Type*} [CommSemiring R] :
    bivToUni (bivX : MvPolynomial (Fin 2) R) = Polynomial.X := by
  simp [bivToUni]

/-- `bivToUni` maps `bivY` to `1`. -/
@[simp] theorem bivToUni_bivY {R : Type*} [CommSemiring R] :
    bivToUni (bivY : MvPolynomial (Fin 2) R) = 1 := by
  simp [bivToUni]

/-- `bivToUni` maps `C c` to `Polynomial.C c`. -/
@[simp] theorem bivToUni_C {R : Type*} [CommSemiring R] (c : R) :
    bivToUni (MvPolynomial.C c : MvPolynomial (Fin 2) R) = Polynomial.C c := by
  simp [bivToUni]

/-- Coefficient extraction for `bivToUni` on a degree-`d` homogeneous bivariate polynomial. -/
theorem coeff_bivToUni_of_isHomogeneous {R : Type*} [CommSemiring R] {d : ℕ}
    {H : MvPolynomial (Fin 2) R} (hH : H.IsHomogeneous d) (i : ℕ) :
    (bivToUni H).coeff i = if i ≤ d then bivCoeff H i (d - i) else 0 := by
  have hmdeg : ∀ m ∈ H.support, m 0 + m 1 = d := fun m hm => by
    have h := hH (MvPolynomial.mem_support_iff.mp hm)
    have hw : Finsupp.weight (1 : Fin 2 → ℕ) m = m.degree := by
      simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
    rw [hw, eq_bivExp m, bivExp_degree] at h
    exact h
  conv_lhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, Polynomial.finsetSum_coeff]
  by_cases hi : i ≤ d
  · rw [ite_eq_left hi]
    unfold bivCoeff
    by_cases hmem : bivExp i (d - i) ∈ H.support
    · rw [Finset.sum_eq_single (bivExp i (d - i))]
      · rw [monomial_bivExp]
        simp [bivToUni]
      · intro m hm hmne
        have hd := hmdeg m hm
        rw [eq_bivExp m, monomial_bivExp]
        simp only [bivToUni, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
          Polynomial.coeff_C_mul_X_pow]
        rw [ite_eq_right]
        intro h0
        apply hmne
        have h1 : m 1 = d - i := by omega
        rw [eq_bivExp m, ← h0, h1]
      · intro hnot; exact absurd hmem hnot
    · have hzero : H.coeff (bivExp i (d - i)) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hzero]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hd := hmdeg m hm
      rw [eq_bivExp m, monomial_bivExp]
      simp only [bivToUni, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        Polynomial.coeff_C_mul_X_pow]
      rw [ite_eq_right]
      intro h0
      apply hmem
      have h1 : m 1 = d - i := by omega
      rw [eq_bivExp m, ← h0, h1] at hm
      exact hm
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hd := hmdeg m hm
    rw [eq_bivExp m, monomial_bivExp]
    simp only [bivToUni, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      Polynomial.coeff_C_mul_X_pow]
    rw [ite_eq_right (by omega)]

/-- Two homogeneous bivariate polynomials of the same degree `d` are equal iff their `bivToUni`
images are equal. -/
theorem bivHom_eq_of_bivToUni_eq {R : Type*} [CommSemiring R] {d : ℕ}
    {H₁ H₂ : MvPolynomial (Fin 2) R} (h₁ : H₁.IsHomogeneous d) (h₂ : H₂.IsHomogeneous d)
    (heq : bivToUni H₁ = bivToUni H₂) : H₁ = H₂ := by
  apply bivPoly_ext
  intro i j
  by_cases hij : i + j = d
  · have hj : j = d - i := by omega
    rw [hj]
    have c1 := coeff_bivToUni_of_isHomogeneous h₁ i
    have c2 := coeff_bivToUni_of_isHomogeneous h₂ i
    rw [ite_eq_left (by omega)] at c1 c2
    rw [← c1, ← c2, heq]
  · change H₁.coeff (bivExp i j) = H₂.coeff (bivExp i j)
    rw [h₁.coeff_eq_zero (by rw [bivExp_degree]; exact hij),
      h₂.coeff_eq_zero (by rw [bivExp_degree]; exact hij)]

/-- If `p.totalDegree < d`, then its `d`-th homogeneous component is `0`. -/
theorem homogeneousComponent_eq_zero_of_totalDegree_lt {R : Type*} [CommSemiring R] {σ : Type*}
    {p : MvPolynomial σ R} {d : ℕ} (h : p.totalDegree < d) :
    MvPolynomial.homogeneousComponent d p = 0 := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hm
  · by_contra hne
    have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : m.degree ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hmem
    omega
  · rfl

/-- If `p.totalDegree ≤ d + 1` and `homogeneousComponent (d + 1) p = 0`, then `p.totalDegree ≤ d`. -/
theorem totalDegree_le_of_homogeneousComponent_eq_zero {R : Type*} [CommSemiring R] {σ : Type*}
    {p : MvPolynomial σ R} {d : ℕ} (hdeg : p.totalDegree ≤ d + 1)
    (h0 : MvPolynomial.homogeneousComponent (d + 1) p = 0) :
    p.totalDegree ≤ d := by
  refine Finset.sup_le fun m hm => ?_
  have hle : m.degree ≤ d + 1 :=
    (Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm).trans hdeg
  have hne : m.degree ≠ d + 1 := by
    intro heq
    have hc := congrArg (fun q : MvPolynomial σ R => q.coeff m) h0
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left heq] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  change m.degree ≤ d
  omega

/-- Multiplying a polynomial `p` of degree `≤ b` by a degree-`a` homogeneous polynomial `H`
gives degree `≤ a + b` and `(a + b)`-th homogeneous component `H * homogeneousComponent b p`. -/
theorem homogeneousComponent_mul_of_isHomogeneous {R : Type*} [CommSemiring R] {σ : Type*}
    {a b : ℕ} {H p : MvPolynomial σ R} (hH : H.IsHomogeneous a) (hp : p.totalDegree ≤ b) :
    (H * p).totalDegree ≤ a + b ∧
      MvPolynomial.homogeneousComponent (a + b) (H * p) =
        H * MvPolynomial.homogeneousComponent b p := by
  classical
  refine ⟨(MvPolynomial.totalDegree_mul H p).trans (Nat.add_le_add hH.totalDegree_le hp), ?_⟩
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hm : m.degree = a + b
  · rw [ite_eq_left hm, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    rw [Finset.mem_antidiagonal] at hxy
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : xy.1 ∈ H.support
    · have ha : xy.1.degree = a := by
        have h := hH (MvPolynomial.mem_support_iff.mp h1)
        have hw : Finsupp.weight (1 : σ → ℕ) xy.1 = xy.1.degree := by
          simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
        rwa [hw] at h
      have hb : xy.2.degree = b := by
        have hsum : xy.1.degree + xy.2.degree = a + b := by rw [← map_add, hxy, hm]
        omega
      rw [ite_eq_left hb]
    · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul, zero_mul]
  · rw [ite_eq_right hm]
    symm
    exact (hH.mul (MvPolynomial.homogeneousComponent_isHomogeneous b p)).coeff_eq_zero hm

/-- Product of linear factors `∏_{a ≤ i < b} (x - ξ_i y)` over `Fin (n - 1)`. -/
noncomputable def qHomRange {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    (a b : ℕ) : MvPolynomial (Fin 2) K :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => a ≤ i.val ∧ i.val < b),
    (bivX - MvPolynomial.C (ξ i) * bivY)

/-- `qHomRange ξ a a = 1`. -/
@[simp] theorem qHomRange_self {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K) (a : ℕ) :
    qHomRange ξ a a = 1 := by
  unfold qHomRange
  have hempty : Finset.univ.filter (fun i : Fin (n - 1) => a ≤ i.val ∧ i.val < a) = ∅ := by
    ext i; simp
  rw [hempty, Finset.prod_empty]

/-- Extending `qHomRange ξ a b` by one step at the right endpoint `b < n - 1`. -/
theorem qHomRange_succ {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n - 1) :
    qHomRange ξ a (b + 1) = (bivX - MvPolynomial.C (ξ ⟨b, hb⟩) * bivY) * qHomRange ξ a b := by
  unfold qHomRange
  have hins : Finset.univ.filter (fun i : Fin (n - 1) => a ≤ i.val ∧ i.val < b + 1) =
      insert ⟨b, hb⟩ (Finset.univ.filter (fun i : Fin (n - 1) => a ≤ i.val ∧ i.val < b)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro ⟨h1, h2⟩
      by_cases h : i.val = b
      · exact Or.inl (Fin.ext h)
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hab, Nat.lt_succ_self b⟩
      · exact ⟨h1, by omega⟩
  have hnotmem : (⟨b, hb⟩ : Fin (n - 1)) ∉
      Finset.univ.filter (fun i : Fin (n - 1) => a ≤ i.val ∧ i.val < b) := by
    simp
  rw [hins, Finset.prod_insert hnotmem]

/-- `qHomRange ξ a b` is homogeneous of degree `b - a` when `a ≤ b ≤ n - 1`. -/
theorem qHomRange_isHomogeneous {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    {a b : ℕ} (_hab : a ≤ b) (hb : b ≤ n - 1) :
    (qHomRange ξ a b).IsHomogeneous (b - a) := by
  unfold qHomRange
  have hprod := MvPolynomial.IsHomogeneous.prod
    (Finset.univ.filter (fun i : Fin (n - 1) => a ≤ i.val ∧ i.val < b))
    (fun i : Fin (n - 1) => bivX - MvPolynomial.C (ξ i) * bivY)
    (fun _ => 1) fun i _ =>
      (MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_C_mul_X (ξ i) 1)
  have hcard : (Finset.univ.filter (fun i : Fin (n - 1) => a ≤ i.val ∧ i.val < b)).card = b - a := by
    have hbij : (Finset.univ.filter (fun i : Fin (n - 1) => a ≤ i.val ∧ i.val < b)).card =
        (Finset.Ico a b).card := by
      refine Finset.card_nbij (fun i : Fin (n - 1) => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
      · intro x _ y _ hxy; exact Fin.ext hxy
      · intro c hc
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hc
        exact ⟨⟨c, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  simpa [hcard] using hprod

/-- `bivToUni` maps `qHomRange ξ 0 l * qHomRange ξ (l + k) (n - 1)` directly to `wPoly ξ k l`. -/
theorem bivToUni_qHomRange_mul {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    (k : ℕ) (l : Fin (n - k)) :
    bivToUni (qHomRange ξ 0 l.val * qHomRange ξ (l.val + k) (n - 1)) = wPoly ξ k l := by
  unfold qHomRange wPoly
  rw [map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr ?_ fun i _ => by simp [bivToUni]
    ext i; simp
  · refine Finset.prod_congr ?_ fun j _ => by simp [bivToUni]
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _; exact j.isLt

/-- Pure-`y` coefficient of `qHomRange ξ 0 j`: `bivCoeff (qHomRange ξ 0 j) 0 j = (-1)^j ∏_{i < j} ξ_i`. -/
theorem bivCoeff_zero_qHomRange {K : Type*} [CommRing K] {n : ℕ} (ξ : Fin (n - 1) → K)
    {j : ℕ} (hj : j ≤ n - 1) :
    bivCoeff (qHomRange ξ 0 j) 0 j =
      (-1 : K) ^ j * ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < j), ξ i := by
  induction j with
  | zero =>
      simp [bivCoeff, bivExp]
  | succ m ih =>
      rw [qHomRange_succ ξ (Nat.zero_le m) (by omega)]
      have hmul : ∀ (c : K) (P : MvPolynomial (Fin 2) K),
          bivCoeff ((bivX - MvPolynomial.C c * bivY) * P) 0 (m + 1) = -c * bivCoeff P 0 m := by
        intro c P
        rw [sub_mul, bivCoeff_sub]
        have hX0 : bivCoeff (bivX * P) 0 (m + 1) = 0 := by
          unfold bivCoeff
          rw [show (bivX : MvPolynomial (Fin 2) K) = MvPolynomial.monomial (Finsupp.single 0 1) 1
            from rfl, MvPolynomial.coeff_monomial_mul']
          rw [ite_eq_right]
          intro hle
          have := hle 0
          simp at this
        have hY : bivCoeff (MvPolynomial.C c * bivY * P) 0 (m + 1) = c * bivCoeff P 0 m := by
          rw [mul_assoc, bivCoeff_C_mul]
          congr 1
          unfold bivCoeff
          rw [show (bivY : MvPolynomial (Fin 2) K) = MvPolynomial.monomial (Finsupp.single 1 1) 1
            from rfl, MvPolynomial.coeff_monomial_mul']
          have hle : Finsupp.single (1 : Fin 2) 1 ≤ bivExp 0 (m + 1) := by
            intro a; fin_cases a <;> simp [bivExp]
          rw [ite_eq_left hle, one_mul]
          congr 1
          ext a; fin_cases a <;> simp [bivExp]
        rw [hX0, hY]
        ring
      rw [hmul, ih (by omega)]
      have hins : Finset.univ.filter (fun i : Fin (n - 1) => i.val < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter (fun i : Fin (n - 1) => i.val < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases h : i.val = m
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (by omega)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt hlt
      have hnotmem : (⟨m, by omega⟩ : Fin (n - 1)) ∉
          Finset.univ.filter (fun i : Fin (n - 1) => i.val < m) := by simp
      rw [hins, Finset.prod_insert hnotmem, pow_succ]
      ring

/-- Congruence for `qPolyStage`: if `(α₁, β₁)` and `(α₂, β₂)` agree on `1 ≤ ℓ ≤ k`, then
`qPolyStage α₁ β₁ k j = qPolyStage α₂ β₂ k j` for all `j`. -/
theorem qPolyStage_congr {R : Type*} [CommSemiring R] {α₁ β₁ α₂ β₂ : ℕ → ℕ → R} {k : ℕ}
    (hagree : ∀ j ℓ, 1 ≤ ℓ → ℓ ≤ k → α₁ j ℓ = α₂ j ℓ ∧ β₁ j ℓ = β₂ j ℓ) :
    ∀ j : ℕ, qPolyStage α₁ β₁ k j = qPolyStage α₂ β₂ k j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      cases j with
      | zero => rw [qPolyStage_zero, qPolyStage_zero]
      | succ m =>
          rw [qPolyStage_succ, qPolyStage_succ]
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
          have hlk : ℓ ≤ k := le_trans h2 (min_le_right _ _)
          obtain ⟨ha, hb⟩ := hagree (m + 1) ℓ h1 hlk
          rw [linForm, linForm, ha, hb, ih (m + 1 - ℓ) (by omega)]

/-- Stage invariance below `k`: if `j < k`, then `qPolyStage α β k j = qPolyStage α β (k - 1) j`. -/
theorem qPolyStage_eq_prev_of_lt {R : Type*} [CommSemiring R] (α β : ℕ → ℕ → R) {k : ℕ}
    (hk : 1 ≤ k) :
    ∀ j : ℕ, j < k → qPolyStage α β k j = qPolyStage α β (k - 1) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      cases j with
      | zero => rw [qPolyStage_zero, qPolyStage_zero]
      | succ m =>
          rw [qPolyStage_succ, qPolyStage_succ]
          have hmin : min (m + 1) k = min (m + 1) (k - 1) := by omega
          rw [hmin]
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hℓ
          rw [ih (m + 1 - ℓ) (by omega) (by omega)]

/-- Claim 1 (Leading homogeneous part & degree bound of `qPolyStage`):
Whenever the first subdiagonal satisfies `α j 1 = 1` and `β j 1 = -ξ ⟨j - 1, _⟩` for
`1 ≤ j ≤ n - 1`, every `qPolyStage α β k j` (`k ≥ 1`, `j ≤ n - 1`) has `totalDegree ≤ j`,
degree-`j` homogeneous part `qHomRange ξ 0 j`, and `y^j` coefficient `(-1)^j ∏_{i < j} ξ_i`. -/
theorem qPolyStage_degree_and_homPart {K : Type*} [CommRing K] {n : ℕ}
    {ξ : Fin (n - 1) → K} {α β : ℕ → ℕ → K} {k : ℕ} (hk : 1 ≤ k)
    (hsub1 : ∀ j (hj1 : 1 ≤ j) (hjn : j ≤ n - 1),
      α j 1 = 1 ∧ β j 1 = -ξ ⟨j - 1, by omega⟩) :
    ∀ j : ℕ, j ≤ n - 1 →
      (qPolyStage α β k j).totalDegree ≤ j ∧
      MvPolynomial.homogeneousComponent j (qPolyStage α β k j) = qHomRange ξ 0 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hjn
      cases j with
      | zero =>
          refine ⟨by simp, ?_⟩
          simp only [qPolyStage_zero, qHomRange_self]
          exact MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one (Fin 2) K)
      | succ m =>
          rw [qPolyStage_succ]
          have h1mem : 1 ∈ Finset.Icc 1 (min (m + 1) k) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          rw [← Finset.add_sum_erase _ _ h1mem]
          have hfirst_lin : linForm α β (m + 1) 1 = bivX - MvPolynomial.C (ξ ⟨m, by omega⟩) * bivY := by
            obtain ⟨ha, hb⟩ := hsub1 (m + 1) (Nat.succ_pos m) hjn
            have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨m, by omega⟩ :=
              Fin.ext (Nat.add_sub_cancel m 1)
            simp only [linForm, ha, hb, hidx, map_one, one_mul, map_neg]
            ring
          have hsub_m : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          obtain ⟨ih_deg, ih_hom⟩ := ih m (Nat.lt_succ_self m) (by omega)
          have h1_res := homogeneousComponent_mul_of_isHomogeneous (a := 1) (b := m)
            (linForm_isHomogeneous α β (m + 1) 1) ih_deg
          rw [show 1 + m = m + 1 by omega] at h1_res
          have hrest_deg :
              (∑ ℓ ∈ (Finset.Icc 1 (min (m + 1) k)).erase 1,
                linForm α β (m + 1) ℓ * qPolyStage α β k (m + 1 - ℓ)).totalDegree ≤ m := by
            refine MvPolynomial.totalDegree_finsetSum_le fun ℓ hℓ => ?_
            have hne1 : ℓ ≠ 1 := (Finset.mem_erase.mp hℓ).1
            obtain ⟨hge1, _⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2
            have hge2 : 2 ≤ ℓ := by omega
            have hq_deg := (ih (m + 1 - ℓ) (by omega) (by omega)).1
            exact (MvPolynomial.totalDegree_mul _ _).trans
              ((Nat.add_le_add (linForm_isHomogeneous α β (m + 1) ℓ).totalDegree_le hq_deg).trans
                (by omega))
          have hrest_hom0 : MvPolynomial.homogeneousComponent (m + 1)
              (∑ ℓ ∈ (Finset.Icc 1 (min (m + 1) k)).erase 1,
                linForm α β (m + 1) ℓ * qPolyStage α β k (m + 1 - ℓ)) = 0 :=
            homogeneousComponent_eq_zero_of_totalDegree_lt (by omega)
          rw [hsub_m]
          refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le h1_res.1 (by omega)), ?_⟩
          rw [map_add, hrest_hom0, add_zero, h1_res.2, hfirst_lin, ih_hom,
            qHomRange_succ ξ (Nat.zero_le m) (by omega)]

/-- Exact `y^j` coefficient of `qPolyStage α β k j` (needed for Eq. `(25)` `γ_{n-k}`). -/
theorem bivCoeff_zero_qPolyStage {K : Type*} [CommRing K] {n : ℕ}
    {ξ : Fin (n - 1) → K} {α β : ℕ → ℕ → K} {k : ℕ} (hk : 1 ≤ k)
    (hsub1 : ∀ j (hj1 : 1 ≤ j) (hjn : j ≤ n - 1),
      α j 1 = 1 ∧ β j 1 = -ξ ⟨j - 1, by omega⟩)
    {j : ℕ} (hj : j ≤ n - 1) :
    bivCoeff (qPolyStage α β k j) 0 j =
      (-1 : K) ^ j * ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < j), ξ i := by
  have hhom := (qPolyStage_degree_and_homPart hk hsub1 j hj).2
  have hc : bivCoeff (qPolyStage α β k j) 0 j =
      bivCoeff (MvPolynomial.homogeneousComponent j (qPolyStage α β k j)) 0 j := by
    unfold bivCoeff
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by rw [bivExp_degree]; omega)]
  rw [hc, hhom]
  exact bivCoeff_zero_qHomRange ξ hj

/-- Claim 2 (Exact stage-difference degree bound & leading homogeneous part, Paper Eq. `(19)`):
For `2 ≤ k ≤ j ≤ n - 1`, `qPolyStage α β k j - qPolyStage α β (k - 1) j` has total degree
`≤ j - k + 1` and `(j - k + 1)`-th homogeneous component equal to
`∑_{r=k}^j f_{r, k} qHomRange ξ 0 (r - k) * qHomRange ξ r j`. -/
theorem qPolyStage_diff_degree_and_homPart {K : Type*} [CommRing K] {n : ℕ}
    {ξ : Fin (n - 1) → K} {α β : ℕ → ℕ → K} {k : ℕ} (hk2 : 2 ≤ k) (_hkn : k ≤ n - 1)
    (hsub1 : ∀ j (hj1 : 1 ≤ j) (hjn : j ≤ n - 1),
      α j 1 = 1 ∧ β j 1 = -ξ ⟨j - 1, by omega⟩) :
    ∀ j : ℕ, k ≤ j → j ≤ n - 1 →
      (qPolyStage α β k j - qPolyStage α β (k - 1) j).totalDegree ≤ j - k + 1 ∧
      MvPolynomial.homogeneousComponent (j - k + 1)
        (qPolyStage α β k j - qPolyStage α β (k - 1) j) =
        ∑ r ∈ Finset.Icc k j,
          linForm α β r k * qHomRange ξ 0 (r - k) * qHomRange ξ r j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hkj hjn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [Nat.succ_eq_add_one] at hkj hjn ⊢
      rw [qPolyStage_succ, qPolyStage_succ]
      have hmin1 : min (m + 1) k = k := Nat.min_eq_right hkj
      have hmin2 : min (m + 1) (k - 1) = k - 1 := Nat.min_eq_right (by omega)
      rw [hmin1, hmin2]
      have hk_split : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hk_notmem : k ∉ Finset.Icc 1 (k - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hk_split, Finset.sum_insert hk_notmem]
      -- Rearrange difference into the `ℓ = k` term plus the sum over `ℓ = 1..k - 1`.
      have hdiff_eq :
          linForm α β (m + 1) k * qPolyStage α β k (m + 1 - k) +
            ∑ ℓ ∈ Finset.Icc 1 (k - 1), linForm α β (m + 1) ℓ * qPolyStage α β k (m + 1 - ℓ) -
            ∑ ℓ ∈ Finset.Icc 1 (k - 1),
              linForm α β (m + 1) ℓ * qPolyStage α β (k - 1) (m + 1 - ℓ) =
          linForm α β (m + 1) k * qPolyStage α β k (m + 1 - k) +
            ∑ ℓ ∈ Finset.Icc 1 (k - 1),
              linForm α β (m + 1) ℓ *
                (qPolyStage α β k (m + 1 - ℓ) - qPolyStage α β (k - 1) (m + 1 - ℓ)) := by
        rw [add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      rw [hdiff_eq]
      have htop_q := qPolyStage_degree_and_homPart (by omega : 1 ≤ k) hsub1 (m + 1 - k) (by omega)
      have htop_term := homogeneousComponent_mul_of_isHomogeneous (a := 1) (b := m + 1 - k)
        (linForm_isHomogeneous α β (m + 1) k) htop_q.1
      rw [show 1 + (m + 1 - k) = m + 1 - k + 1 by omega] at htop_term
      by_cases hbase : m + 1 = k
      · -- Base case `j = k`: every `m + 1 - ℓ < k`, so the sum over `ℓ = 1..k-1` is `0`!
        have hsum0 : ∑ ℓ ∈ Finset.Icc 1 (k - 1),
            linForm α β (m + 1) ℓ *
              (qPolyStage α β k (m + 1 - ℓ) - qPolyStage α β (k - 1) (m + 1 - ℓ)) = 0 := by
          refine Finset.sum_eq_zero fun ℓ hℓ => ?_
          obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hℓ
          rw [qPolyStage_eq_prev_of_lt α β (by omega) (m + 1 - ℓ) (by omega), sub_self, mul_zero]
        rw [hsum0, add_zero]
        refine ⟨htop_term.1, ?_⟩
        rw [htop_term.2, htop_q.2, hbase, Finset.Icc_self, Finset.sum_singleton, qHomRange_self,
          mul_one]
      · -- Inductive case `k < m + 1` (i.e. `k ≤ m`): split `ℓ = 1` from `ℓ ≥ 2`.
        have hkm : k ≤ m := by omega
        have h1mem : 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        rw [← Finset.add_sum_erase _ _ h1mem]
        have hfirst_lin :
            linForm α β (m + 1) 1 = bivX - MvPolynomial.C (ξ ⟨m, by omega⟩) * bivY := by
          obtain ⟨ha, hb⟩ := hsub1 (m + 1) (Nat.succ_pos m) hjn
          have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨m, by omega⟩ :=
              Fin.ext (Nat.add_sub_cancel m 1)
          simp only [linForm, ha, hb, hidx, map_one, one_mul, map_neg]
          ring
        obtain ⟨ih_deg, ih_hom⟩ := ih m (Nat.lt_succ_self m) hkm (by omega)
        have h1_sub : m + 1 - 1 = m := by omega
        have h1_term := homogeneousComponent_mul_of_isHomogeneous (a := 1) (b := m - k + 1)
          (linForm_isHomogeneous α β (m + 1) 1) ih_deg
        rw [show 1 + (m - k + 1) = m + 1 - k + 1 by omega] at h1_term
        have hrest_deg :
            (∑ ℓ ∈ (Finset.Icc 1 (k - 1)).erase 1,
              linForm α β (m + 1) ℓ *
                (qPolyStage α β k (m + 1 - ℓ) - qPolyStage α β (k - 1) (m + 1 - ℓ))).totalDegree ≤
              m + 1 - k := by
          refine MvPolynomial.totalDegree_finsetSum_le fun ℓ hℓ => ?_
          have hne1 : ℓ ≠ 1 := (Finset.mem_erase.mp hℓ).1
          obtain ⟨h1, _⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2
          have hge2 : 2 ≤ ℓ := by omega
          by_cases hlt_k : m + 1 - ℓ < k
          · rw [qPolyStage_eq_prev_of_lt α β (by omega) (m + 1 - ℓ) hlt_k, sub_self, mul_zero,
              MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · have hsub_deg := (ih (m + 1 - ℓ) (by omega) (by omega) (by omega)).1
            exact (MvPolynomial.totalDegree_mul _ _).trans
              ((Nat.add_le_add (linForm_isHomogeneous α β (m + 1) ℓ).totalDegree_le hsub_deg).trans
                (by omega))
        have hrest_hom0 :
            MvPolynomial.homogeneousComponent (m + 1 - k + 1)
              (∑ ℓ ∈ (Finset.Icc 1 (k - 1)).erase 1,
                linForm α β (m + 1) ℓ *
                  (qPolyStage α β k (m + 1 - ℓ) - qPolyStage α β (k - 1) (m + 1 - ℓ))) = 0 :=
          homogeneousComponent_eq_zero_of_totalDegree_lt (by omega)
        refine ⟨?_, ?_⟩
        · rw [h1_sub]
          exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le htop_term.1
              ((MvPolynomial.totalDegree_add _ _).trans (max_le h1_term.1 (by omega))))
        · rw [h1_sub, map_add, map_add, hrest_hom0, add_zero, htop_term.2, htop_q.2,
            h1_term.2, hfirst_lin, ih_hom]
          have hIcc_split : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hm_notmem : m + 1 ∉ Finset.Icc k m := by simp only [Finset.mem_Icc]; omega
          rw [hIcc_split, Finset.sum_insert hm_notmem, qHomRange_self, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          obtain ⟨_, hrm⟩ := Finset.mem_Icc.mp hr
          rw [qHomRange_succ ξ hrm (by omega)]
          ring

/-! ## Section 4: Repaired Constructive Algorithm 3 & Remark 4 -/

/-- Validated input bundle for Plestenjak's Algorithm 3 (`n ≥ 2`) over **any** field `K`
containing the `n - 1` simple roots `ξ` (with Remark 4's ordering guard allowing `ξ_{n-1} = 0`). -/
structure Alg3Input (K : Type*) [Field K] (n : ℕ) where
  -- Degree lower bound `n ≥ 2`.
  hn : 2 ≤ n
  -- Target bivariate polynomial `p` of degree `n`.
  p : MvPolynomial (Fin 2) K
  -- The `n - 1` simple roots `ξ₁, ..., ξ_{n-1}` (`0`-indexed).
  ξ : Fin (n - 1) → K
  -- Degree bound `p.totalDegree ≤ n`.
  hdeg : p.totalDegree ≤ n
  -- Leading `x^n` coefficient `p_{n,0} ≠ 0`.
  hlead : bivCoeff p n 0 ≠ 0
  -- Vanishing of `y^n` coefficient `p_{0,n} = 0`.
  h0n : bivCoeff p 0 n = 0
  -- Vanishing of `y^{n-1}` coefficient `p_{0,n-1} = 0`.
  h0n1 : bivCoeff p 0 (n - 1) = 0
  -- Simplicity of roots: `ξ` is injective.
  hinj : Function.Injective ξ
  -- Remark 4 ordering guard: `ξ₁, ..., ξ_{n-2}` are nonzero (only `ξ_{n-1}` may be `0`).
  hrem4 : ∀ i : Fin (n - 1), i.val + 1 < n - 1 → ξ i ≠ 0
  -- Leading degree-`n` homogeneous part `p_{n,0} x ∏ (x - ξ_i y)`.
  hhom : MvPolynomial.homogeneousComponent n p =
    MvPolynomial.C (bivCoeff p n 0) * bivX * qHomRange ξ 0 (n - 1)

/-- Mutable parameter state `(α, β, γ)` threaded through Algorithm 3's loop `k = 1..n - 1`. -/
structure Alg3State (K : Type*) (n : ℕ) where
  -- Subdiagonal `x`-coefficients `α_{j, ℓ}`.
  α : ℕ → ℕ → K
  -- Subdiagonal `y`-coefficients `β_{j, ℓ}`.
  β : ℕ → ℕ → K
  -- Top-row scalar coefficients `γ_j`.
  γ : ℕ → K

/-- Initial state `k = 1` of Algorithm 3 (`α_{j,ℓ} = 1`, `β_{j,1} = -ξ_{j-1}`, `γ = 0`). -/
def alg3Init {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n) : Alg3State K n where
  α := fun _ _ => 1
  β := fun j ℓ =>
    if h : ℓ = 1 ∧ 1 ≤ j ∧ j ≤ n - 1 then -inp.ξ ⟨j - 1, by omega⟩ else 0
  γ := fun _ => 0

/-- Residual polynomial `r^{(k)}` after stage `k` (Paper Eq. `(16)`). -/
noncomputable def alg3Residual {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n)
    (st : Alg3State K n) (k : ℕ) : MvPolynomial (Fin 2) K :=
  inp.p - MvPolynomial.C (bivCoeff inp.p n 0) * bivX * qPolyStage st.α st.β k (n - 1) -
    ∑ j ∈ Finset.Icc (n - k) (n - 2), MvPolynomial.C (st.γ j) * qPolyStage st.α st.β k j

/-- One repaired iteration step `k - 1 → k` (`2 ≤ k ≤ n - 1`) of Algorithm 3 (Paper Steps 7–20),
updating `α_{n-1, k}` uniformly across all rows (fixing Line 14's `k = n - 1` overwrite bug). -/
noncomputable def alg3Step {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n)
    (st : Alg3State K n) (k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) : Alg3State K n :=
  let r_prev := alg3Residual inp st (k - 1)
  let p_top := bivCoeff inp.p n 0
  let h : Polynomial K :=
    ∑ i ∈ Finset.range (n - k + 1),
      Polynomial.C (bivCoeff r_prev (i + 1) (n - k - i) / p_top) * Polynomial.X ^ i
  let α_top : K := h.coeff (n - k) - ((n - k - 1 : ℕ) : K)
  let g : Polynomial K :=
    h - Polynomial.X *
      ∑ l : Fin (n - k),
        Polynomial.C (if l.val + 1 = n - k then α_top else 1) * wPoly inp.ξ k l
  let W := haarEvalMatrix inp.ξ (by omega : 1 ≤ k) hkn
  let β_vec : Fin (n - k) → K :=
    forwardSolve W (fun r => g.eval (inp.ξ ⟨r.val, by omega⟩))
  let α' : ℕ → ℕ → K := fun j ℓ =>
    if j = n - 1 ∧ ℓ = k then α_top else st.α j ℓ
  let β' : ℕ → ℕ → K := fun j ℓ =>
    if hjk : ℓ = k ∧ k ≤ j ∧ j ≤ n - 1 then β_vec ⟨j - k, by omega⟩ else st.β j ℓ
  let s_k : MvPolynomial (Fin 2) K :=
    inp.p - MvPolynomial.C p_top * bivX * qPolyStage α' β' k (n - 1) -
      ∑ j ∈ Finset.Icc (n - k + 1) (n - 2), MvPolynomial.C (st.γ j) * qPolyStage α' β' k j
  let prod_ξ : K := ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < n - k), inp.ξ i
  let γ_new : K := (-1 : K) ^ (n - k) * bivCoeff s_k 0 (n - k) / prod_ξ
  let γ' : ℕ → K := fun j => if j = n - k then γ_new else st.γ j
  ⟨α', β', γ'⟩

/-- Recursive driver executing Algorithm 3 through stage `k` (`k ≤ n - 1`). -/
noncomputable def alg3Loop {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n) :
    (k : ℕ) → k ≤ n - 1 → Alg3State K n
  | 0, _ => alg3Init inp
  | 1, _ => alg3Init inp
  | k + 2, hk => alg3Step inp (alg3Loop inp (k + 1) (by omega)) (k + 2) (by omega) hk

/-- Loop invariant maintained at every stage `k` (`1 ≤ k ≤ n - 1`) of Algorithm 3. -/
def Alg3Invariant {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n)
    (st : Alg3State K n) (k : ℕ) : Prop :=
  (∀ j (hj1 : 1 ≤ j) (hjn : j ≤ n - 1), st.α j 1 = 1 ∧ st.β j 1 = -inp.ξ ⟨j - 1, by omega⟩) ∧
  (∀ j ℓ, j < n - 1 → st.α j ℓ = 1) ∧
  (alg3Residual inp st k).totalDegree ≤ n - k ∧
  bivCoeff (alg3Residual inp st k) 0 (n - k) = 0

/-- Base case `k = 1` of the Algorithm 3 loop invariant. -/
theorem alg3Init_invariant {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n) :
    Alg3Invariant inp (alg3Init inp) 1 := by
  have hsub1 : ∀ j (hj1 : 1 ≤ j) (hjn : j ≤ n - 1),
      (alg3Init inp).α j 1 = 1 ∧ (alg3Init inp).β j 1 = -inp.ξ ⟨j - 1, by omega⟩ := by
    intro j hj1 hjn
    refine ⟨rfl, ?_⟩
    simp [alg3Init, hj1, hjn]
  have hlt : ∀ j ℓ, j < n - 1 → (alg3Init inp).α j ℓ = 1 := fun _ _ _ => rfl
  have hr1 : alg3Residual inp (alg3Init inp) 1 =
      inp.p - MvPolynomial.C (bivCoeff inp.p n 0) * bivX *
        qPolyStage (alg3Init inp).α (alg3Init inp).β 1 (n - 1) := by
    unfold alg3Residual
    have hempty : Finset.Icc (n - 1) (n - 2) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; have := inp.hn; omega
    rw [hempty, Finset.sum_empty, sub_zero]
  have hq1 := qPolyStage_degree_and_homPart (k := 1) le_rfl hsub1 (n - 1) le_rfl
  have hmul1 := homogeneousComponent_mul_of_isHomogeneous (a := 1) (b := n - 1)
    (MvPolynomial.isHomogeneous_C_mul_X (bivCoeff inp.p n 0) 0) hq1.1
  have hn_eq : 1 + (n - 1) = n := by have := inp.hn; omega
  rw [hn_eq] at hmul1
  have hdeg_le_n : (alg3Residual inp (alg3Init inp) 1).totalDegree ≤ n := by
    rw [hr1]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le inp.hdeg hmul1.1)
  have hhom_zero : MvPolynomial.homogeneousComponent n (alg3Residual inp (alg3Init inp) 1) = 0 := by
    rw [hr1, map_sub, inp.hhom, hmul1.2, hq1.2, sub_self]
  have hn_succ : n - 1 + 1 = n := by have := inp.hn; omega
  have hdeg_r1 : (alg3Residual inp (alg3Init inp) 1).totalDegree ≤ n - 1 :=
    totalDegree_le_of_homogeneousComponent_eq_zero (d := n - 1)
      (by rwa [hn_succ]) (by rwa [hn_succ])
  have h0_r1 : bivCoeff (alg3Residual inp (alg3Init inp) 1) 0 (n - 1) = 0 := by
    rw [hr1, bivCoeff_sub, inp.h0n1, zero_sub, neg_eq_zero, mul_assoc, bivCoeff_C_mul]
    have hX0 : bivCoeff (bivX * qPolyStage (alg3Init inp).α (alg3Init inp).β 1 (n - 1)) 0 (n - 1) = 0 := by
      unfold bivCoeff
      rw [show (bivX : MvPolynomial (Fin 2) K) = MvPolynomial.monomial (Finsupp.single 0 1) 1
        from rfl, MvPolynomial.coeff_monomial_mul']
      rw [ite_eq_right]
      intro hle
      have := hle 0
      simp at this
    rw [hX0, mul_zero]
  exact ⟨hsub1, hlt, hdeg_r1, h0_r1⟩

/-- Inductive step of Algorithm 3: `alg3Step` preserves `Alg3Invariant` from `k - 1` to `k`. -/
theorem alg3Step_invariant {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n)
    {st : Alg3State K n} {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    (hinv : Alg3Invariant inp st (k - 1)) :
    Alg3Invariant inp (alg3Step inp st k hk2 hkn) k := by
  obtain ⟨hsub1, hlt_α, hr_deg, hr_0⟩ := hinv
  set r_prev := alg3Residual inp st (k - 1)
  set p_top := bivCoeff inp.p n 0
  set h : Polynomial K :=
    ∑ i ∈ Finset.range (n - k + 1),
      Polynomial.C (bivCoeff r_prev (i + 1) (n - k - i) / p_top) * Polynomial.X ^ i
  set α_top : K := h.coeff (n - k) - ((n - k - 1 : ℕ) : K)
  set g : Polynomial K :=
    h - Polynomial.X *
      ∑ l : Fin (n - k),
        Polynomial.C (if l.val + 1 = n - k then α_top else 1) * wPoly inp.ξ k l
  set W := haarEvalMatrix inp.ξ (by omega : 1 ≤ k) hkn
  set β_vec : Fin (n - k) → K :=
    forwardSolve W (fun r => g.eval (inp.ξ ⟨r.val, by omega⟩))
  set st' := alg3Step inp st k hk2 hkn
  -- First two parts of `Alg3Invariant` for `st'`.
  have hagree : ∀ j ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → st'.α j ℓ = st.α j ℓ ∧ st'.β j ℓ = st.β j ℓ := by
    intro j ℓ _ hlk
    have hne : ℓ ≠ k := by omega
    refine ⟨?_, ?_⟩
    · simp only [st', alg3Step, hne, and_false, ↓reduceIte]
    · simp only [st', alg3Step, hne, false_and, ↓reduceDIte]
  have hsub1' : ∀ j (hj1 : 1 ≤ j) (hjn : j ≤ n - 1),
      st'.α j 1 = 1 ∧ st'.β j 1 = -inp.ξ ⟨j - 1, by omega⟩ := by
    intro j hj1 hjn
    obtain ⟨ha, hb⟩ := hagree j 1 le_rfl (by omega)
    rw [ha, hb]
    exact hsub1 j hj1 hjn
  have hlt_α' : ∀ j ℓ, j < n - 1 → st'.α j ℓ = 1 := by
    intro j ℓ hjlt
    have hne : j ≠ n - 1 := by omega
    simp only [st', alg3Step, hne, false_and, ↓reduceIte]
    exact hlt_α j ℓ hjlt
  have hq_prev_eq : ∀ j, qPolyStage st'.α st'.β (k - 1) j = qPolyStage st.α st.β (k - 1) j :=
    qPolyStage_congr hagree
  -- Show `g.natDegree < n - k`.
  have hh_deg : h.natDegree ≤ n - k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hi' : i ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hi'
  have hXsum_deg :
      (Polynomial.X * ∑ l : Fin (n - k),
        Polynomial.C (if l.val + 1 = n - k then α_top else 1) * wPoly inp.ξ k l).natDegree ≤
      n - k := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X]
    have hs : (∑ l : Fin (n - k),
        Polynomial.C (if l.val + 1 = n - k then α_top else 1) * wPoly inp.ξ k l).natDegree ≤
        n - k - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (by rw [wPoly_natDegree inp.ξ (by omega) hkn l])
    omega
  have hg_coeff_top : g.coeff (n - k) = 0 := by
    simp only [g, Polynomial.coeff_sub]
    have hXcoeff : (Polynomial.X * ∑ l : Fin (n - k),
        Polynomial.C (if l.val + 1 = n - k then α_top else 1) * wPoly inp.ξ k l).coeff (n - k) =
        ∑ l : Fin (n - k), (if l.val + 1 = n - k then α_top else 1) := by
      have hpos : n - k = (n - k - 1) + 1 := by omega
      set S := ∑ l : Fin (n - k),
        Polynomial.C (if l.val + 1 = n - k then α_top else 1) * wPoly inp.ξ k l
      conv_lhs => rw [hpos]
      rw [Polynomial.coeff_X_mul]
      dsimp only [S]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.coeff_C_mul]
      have hlc : (wPoly inp.ξ k l).coeff (n - k - 1) = 1 := by
        rw [← wPoly_natDegree inp.ξ (by omega) hkn l]
        exact (wPoly_monic inp.ξ k l).leadingCoeff
      rw [hlc, mul_one]
    rw [hXcoeff]
    have hlast : (⟨n - k - 1, by omega⟩ : Fin (n - k)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hlast]
    have hlast_eq : (if (⟨n - k - 1, by omega⟩ : Fin (n - k)).val + 1 = n - k then α_top else 1) =
        α_top := by simp [show n - k - 1 + 1 = n - k by omega]
    rw [hlast_eq]
    have hrest_sum : ∑ x ∈ (Finset.univ : Finset (Fin (n - k))).erase ⟨n - k - 1, by omega⟩,
        (if x.val + 1 = n - k then α_top else 1) = ((n - k - 1 : ℕ) : K) := by
      have h1 : ∀ x ∈ (Finset.univ : Finset (Fin (n - k))).erase ⟨n - k - 1, by omega⟩,
          (if x.val + 1 = n - k then α_top else 1) = (1 : K) := by
        intro x hx
        have hne : x ≠ ⟨n - k - 1, by omega⟩ := (Finset.mem_erase.mp hx).1
        have hne' : x.val ≠ n - k - 1 := fun h => hne (Fin.ext h)
        have hv : x.val + 1 ≠ n - k := by omega
        simp [hv]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hlast,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hrest_sum]
    simp only [α_top]
    ring
  have hg_deg : g.natDegree < n - k := by
    have hle : g.natDegree ≤ n - k :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hh_deg hXsum_deg)
    by_cases h0 : g = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have hne : g.natDegree ≠ n - k := by
        intro heq
        have hlc : g.coeff g.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [heq] at hlc
        exact hlc hg_coeff_top
      omega
  -- Apply Repaired Lemma 2 to express `g` in the `wPoly` basis.
  have hg_repr : g = ∑ l : Fin (n - k), Polynomial.C (β_vec l) * wPoly inp.ξ k l :=
    (plestenjak_lemma2_haar_basis inp.hinj (by omega : 1 ≤ k) hkn).1 g hg_deg
  have hh_repr : h = ∑ l : Fin (n - k),
      (Polynomial.C (if l.val + 1 = n - k then α_top else 1) * Polynomial.X +
        Polynomial.C (β_vec l)) * wPoly inp.ξ k l := by
    have hadd : h = g + Polynomial.X * ∑ l : Fin (n - k),
        Polynomial.C (if l.val + 1 = n - k then α_top else 1) * wPoly inp.ξ k l := by
      simp [g]
    rw [hadd, hg_repr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  -- Relate `h` to `H`, the homogeneous degree-`(n - k)` quotient of `r_prev`'s top component.
  let H : MvPolynomial (Fin 2) K :=
    ∑ i ∈ Finset.range (n - k + 1),
      MvPolynomial.C (bivCoeff r_prev (i + 1) (n - k - i) / p_top) *
        bivX ^ i * bivY ^ (n - k - i)
  have hH_hom : H.IsHomogeneous (n - k) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
    have hi' : i ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← monomial_bivExp]
    exact MvPolynomial.isHomogeneous_monomial _ (by rw [bivExp_degree]; omega)
  have hH_uni : bivToUni H = h := by
    simp only [H, h, map_sum, map_mul, map_pow, bivToUni_C, bivToUni_bivX, bivToUni_bivY,
      one_pow, mul_one]
  have hr_top : MvPolynomial.homogeneousComponent (n - k + 1) r_prev =
      MvPolynomial.C p_top * bivX * H := by
    have hhom_lhs : (MvPolynomial.homogeneousComponent (n - k + 1) r_prev).IsHomogeneous (n - k + 1) :=
      MvPolynomial.homogeneousComponent_isHomogeneous _ _
    have hhom_rhs : (MvPolynomial.C p_top * bivX * H).IsHomogeneous (n - k + 1) := by
      have hm := (MvPolynomial.isHomogeneous_C_mul_X p_top 0).mul hH_hom
      rwa [show 1 + (n - k) = n - k + 1 by omega] at hm
    apply bivHom_eq_of_bivToUni_eq hhom_lhs hhom_rhs
    rw [map_mul, map_mul, bivToUni_C, bivToUni_bivX, hH_uni]
    ext a
    rw [coeff_bivToUni_of_isHomogeneous hhom_lhs a]
    cases a with
    | zero =>
        rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero]
        have hc0 : bivCoeff (MvPolynomial.homogeneousComponent (n - k + 1) r_prev) 0 (n - k + 1) =
            bivCoeff r_prev 0 (n - k + 1) := by
          unfold bivCoeff
          rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by rw [bivExp_degree]; omega)]
        rw [hc0, show n - k + 1 = n - (k - 1) by omega, hr_0]
        simp [mul_assoc]
    | succ i =>
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        by_cases hi : i + 1 ≤ n - k + 1
        · rw [ite_eq_left hi]
          have hci : bivCoeff (MvPolynomial.homogeneousComponent (n - k + 1) r_prev)
              (i + 1) (n - k + 1 - (i + 1)) = bivCoeff r_prev (i + 1) (n - k - i) := by
            unfold bivCoeff
            rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by rw [bivExp_degree]; omega)]
            congr 2; omega
          rw [hci]
          have hh_i : h.coeff i = bivCoeff r_prev (i + 1) (n - k - i) / p_top := by
            simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          rw [hh_i, mul_div_cancel₀ _ inp.hlead]
        · rw [ite_eq_right hi]
          have hh_i : h.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hh_i, mul_zero]
  -- Match `homogeneousComponent (n - k) (q^{(k)}_{n-1} - q^{(k-1)}_{n-1})` with `H`!
  have hdiff_top := qPolyStage_diff_degree_and_homPart hk2 hkn hsub1' (n - 1) hkn le_rfl
  rw [show n - 1 - k + 1 = n - k by omega] at hdiff_top
  have hdiff_eq_H :
      MvPolynomial.homogeneousComponent (n - k)
        (qPolyStage st'.α st'.β k (n - 1) - qPolyStage st'.α st'.β (k - 1) (n - 1)) = H := by
    apply bivHom_eq_of_bivToUni_eq
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _) hH_hom
    rw [hH_uni, hdiff_top.2, map_sum, hh_repr]
    symm
    refine Finset.sum_nbij (fun l : Fin (n - k) => l.val + k) ?_ ?_ ?_ ?_
    · intro l _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; dsimp at hab; exact Fin.ext (by omega)
    · intro r hr
      obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
      exact ⟨⟨r - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro l _
      rw [mul_assoc, map_mul]
      have hq_uni :
          bivToUni (qHomRange inp.ξ 0 (l.val + k - k) * qHomRange inp.ξ (l.val + k) (n - 1)) =
          wPoly inp.ξ k l := by
        rw [Nat.add_sub_cancel]
        exact bivToUni_qHomRange_mul inp.ξ k l
      rw [hq_uni]
      refine congrArg (· * wPoly inp.ξ k l) ?_
      have hα_val : st'.α (l.val + k) k = if l.val + 1 = n - k then α_top else 1 := by
        by_cases htop : l.val + k = n - 1
        · have h1 : l.val + 1 = n - k := by omega
          simp only [st', alg3Step, htop, h1, and_self, ↓reduceIte]; rfl
        · have h2 : l.val + 1 ≠ n - k := by omega
          rw [hlt_α' (l.val + k) k (by omega), ite_eq_right h2]
      have hβ_val : st'.β (l.val + k) k = β_vec l := by
        have hcond : k = k ∧ k ≤ l.val + k ∧ l.val + k ≤ n - 1 := ⟨rfl, by omega, by omega⟩
        have hidx : (⟨l.val + k - k, by omega⟩ : Fin (n - k)) = l := Fin.ext (by dsimp; omega)
        simp only [st', alg3Step, hcond, and_self, ↓reduceDIte, hidx]; rfl
      simp only [linForm, map_add, map_mul, bivToUni_C, bivToUni_bivX, bivToUni_bivY, mul_one,
        hα_val, hβ_val]
  -- Bound the degree of the intermediate residual `s_k` by `n - k`.
  set s_k : MvPolynomial (Fin 2) K :=
    inp.p - MvPolynomial.C p_top * bivX * qPolyStage st'.α st'.β k (n - 1) -
      ∑ j ∈ Finset.Icc (n - k + 1) (n - 2),
        MvPolynomial.C (st.γ j) * qPolyStage st'.α st'.β k j
  have hs_diff : s_k = r_prev -
      MvPolynomial.C p_top * bivX *
        (qPolyStage st'.α st'.β k (n - 1) - qPolyStage st'.α st'.β (k - 1) (n - 1)) -
      ∑ j ∈ Finset.Icc (n - k + 1) (n - 2),
        MvPolynomial.C (st.γ j) *
          (qPolyStage st'.α st'.β k j - qPolyStage st'.α st'.β (k - 1) j) := by
    have hIcc_eq : Finset.Icc (n - (k - 1)) (n - 2) = Finset.Icc (n - k + 1) (n - 2) := by
      congr 1; omega
    simp only [s_k, r_prev, alg3Residual, hIcc_eq, ← hq_prev_eq]
    rw [Finset.sum_congr rfl (fun j _ => mul_sub _ _ _), Finset.sum_sub_distrib]
    ring
  have hmul_diff := homogeneousComponent_mul_of_isHomogeneous (a := 1) (b := n - k)
    (MvPolynomial.isHomogeneous_C_mul_X p_top 0) hdiff_top.1
  rw [show 1 + (n - k) = n - k + 1 by omega] at hmul_diff
  have hγ_diff_deg :
      (∑ j ∈ Finset.Icc (n - k + 1) (n - 2),
        MvPolynomial.C (st.γ j) *
          (qPolyStage st'.α st'.β k j - qPolyStage st'.α st'.β (k - 1) j)).totalDegree ≤
      n - k := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
    obtain ⟨_, hj2⟩ := Finset.mem_Icc.mp hj
    by_cases hjk : j < k
    · rw [qPolyStage_eq_prev_of_lt st'.α st'.β (by omega) j hjk, sub_self, mul_zero,
        MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · have hd := (qPolyStage_diff_degree_and_homPart hk2 hkn hsub1' j (by omega) (by omega)).1
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; omega)
  have hs_le_succ : s_k.totalDegree ≤ n - k + 1 := by
    rw [hs_diff]
    have hr_deg' : r_prev.totalDegree ≤ n - k + 1 := by
      simpa [show n - (k - 1) = n - k + 1 by omega] using hr_deg
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le hr_deg' hmul_diff.1)) (by omega))
  have hs_hom0 : MvPolynomial.homogeneousComponent (n - k + 1) s_k = 0 := by
    rw [hs_diff, map_sub, map_sub, hr_top, hmul_diff.2, hdiff_eq_H, sub_self,
      homogeneousComponent_eq_zero_of_totalDegree_lt (by omega : _ < n - k + 1), sub_zero]
  have hs_deg : s_k.totalDegree ≤ n - k :=
    totalDegree_le_of_homogeneousComponent_eq_zero hs_le_succ hs_hom0
  -- Relate `alg3Residual inp st' k` to `s_k - C γ_new * q^{(k)}_{n-k}`.
  set prod_ξ : K := ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < n - k), inp.ξ i
  set γ_new : K := (-1 : K) ^ (n - k) * bivCoeff s_k 0 (n - k) / prod_ξ
  have hres_eq : alg3Residual inp st' k =
      s_k - MvPolynomial.C γ_new * qPolyStage st'.α st'.β k (n - k) := by
    unfold alg3Residual
    have hIcc_split : Finset.Icc (n - k) (n - 2) =
        insert (n - k) (Finset.Icc (n - k + 1) (n - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n - k ∉ Finset.Icc (n - k + 1) (n - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc_split, Finset.sum_insert hnotmem]
    have hγ_self : st'.γ (n - k) = γ_new := by simp only [st', alg3Step, ↓reduceIte]; rfl
    have hγ_rest : ∑ j ∈ Finset.Icc (n - k + 1) (n - 2),
        MvPolynomial.C (st'.γ j) * qPolyStage st'.α st'.β k j =
        ∑ j ∈ Finset.Icc (n - k + 1) (n - 2),
          MvPolynomial.C (st.γ j) * qPolyStage st'.α st'.β k j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hj
      have hne : j ≠ n - k := by omega
      simp only [st', alg3Step, hne, ↓reduceIte]
    rw [hγ_self, hγ_rest]
    simp only [s_k, p_top]
    ring
  have hprod_ne : prod_ξ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hilt : i.val < n - k := (Finset.mem_filter.mp hi).2
    exact inp.hrem4 i (by omega)
  have hr_deg' : (alg3Residual inp st' k).totalDegree ≤ n - k := by
    rw [hres_eq]
    have hq_deg := (qPolyStage_degree_and_homPart (by omega : 1 ≤ k) hsub1' (n - k) (by omega)).1
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le hs_deg ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hq_deg)))
  have hr_0' : bivCoeff (alg3Residual inp st' k) 0 (n - k) = 0 := by
    rw [hres_eq, bivCoeff_sub, bivCoeff_C_mul,
      bivCoeff_zero_qPolyStage (by omega : 1 ≤ k) hsub1' (by omega)]
    change bivCoeff s_k 0 (n - k) -
      ((-1 : K) ^ (n - k) * bivCoeff s_k 0 (n - k) / prod_ξ) *
        ((-1 : K) ^ (n - k) * prod_ξ) = 0
    have hsq1 : ((-1 : K) ^ (n - k)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp [hprod_ne]
    rw [hsq1]
    ring
  exact ⟨hsub1', hlt_α', hr_deg', hr_0'⟩

/-- Full loop invariant for `alg3Loop inp k hk` (`1 ≤ k ≤ n - 1`). -/
theorem alg3Loop_invariant {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (hkn : k ≤ n - 1),
      Alg3Invariant inp (alg3Loop inp k hkn) k := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ m ih =>
      intro _ hkn
      cases m with
      | zero =>
          exact alg3Init_invariant inp
      | succ m' =>
          exact alg3Step_invariant inp (by omega) hkn (ih (by omega) (by omega))

/-- Extract the final `PencilData K n` produced by repaired Algorithm 3. -/
noncomputable def alg3PencilData {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n) :
    PencilData K n :=
  let st := alg3Loop inp (n - 1) le_rfl
  let r_fin := alg3Residual inp st (n - 1)
  { γ00 := bivCoeff r_fin 0 0
    γ10 := bivCoeff r_fin 1 0
    pTop := bivCoeff inp.p n 0
    γ := st.γ
    α := st.α
    β := st.β }

/-- **Constructive Correctness of Repaired Algorithm 3 (Paper Algorithm 3 & Remark 4):**
Over **any** field `K` and any `n ≥ 2`, `alg3PencilData inp` yields an exact `n × n`
determinantal representation `det (A + x B + y C) = inp.p`. -/
theorem plestenjak_algorithm3_det_eq {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n) :
    (pencilMatrix (alg3PencilData inp)).det = inp.p := by
  rw [det_pencilMatrix inp.hn]
  have hinv := alg3Loop_invariant inp (n - 1) (by have := inp.hn; omega) le_rfl
  set st := alg3Loop inp (n - 1) le_rfl
  set r_fin := alg3Residual inp st (n - 1)
  have hr_deg : r_fin.totalDegree ≤ 1 := by
    have := hinv.2.2.1; rwa [show n - (n - 1) = 1 by have := inp.hn; omega] at this
  have hr_01 : bivCoeff r_fin 0 1 = 0 := by
    have := hinv.2.2.2; rwa [show n - (n - 1) = 1 by have := inp.hn; omega] at this
  have hr_lin : MvPolynomial.C (bivCoeff r_fin 0 0) + MvPolynomial.C (bivCoeff r_fin 1 0) * bivX =
      r_fin := by
    conv_rhs => rw [bivPoly_eq_double_sum hr_deg]
    simp [Finset.sum_range_succ, pow_zero, pow_one, mul_one, hr_01]
  have hIcc : Finset.Icc (n - (n - 1)) (n - 2) = Finset.Icc 1 (n - 2) := by
    congr 1; have := inp.hn; omega
  unfold pencilDetPoly alg3PencilData
  change (MvPolynomial.C (bivCoeff r_fin 0 0) + MvPolynomial.C (bivCoeff r_fin 1 0) * bivX) +
      (∑ j ∈ Finset.Icc 1 (n - 2), MvPolynomial.C (st.γ j) * qPolyStage st.α st.β (n - 1) j) +
      MvPolynomial.C (bivCoeff inp.p n 0) * bivX * qPolyStage st.α st.β (n - 1) (n - 1) = inp.p
  rw [hr_lin]
  simp only [r_fin, alg3Residual, hIcc]
  ring

/-- Constructive `AffineDetRep K inp.p n` produced by repaired Algorithm 3. -/
noncomputable def alg3Build {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n) :
    AffineDetRep K inp.p n :=
  mkBivAffineDetRep
    (pencilMatA (alg3PencilData inp))
    (pencilMatB (alg3PencilData inp))
    (pencilMatC (alg3PencilData inp))
    (plestenjak_algorithm3_det_eq inp)

/-- Existence form of Algorithm 3 correctness: `HasDetRep K inp.p n`. -/
theorem plestenjak_algorithm3_correct {K : Type*} [Field K] {n : ℕ} (inp : Alg3Input K n) :
    HasDetRep K inp.p n :=
  ⟨alg3Build inp⟩

/-- **Remark 4 (Positive Theorem):** Algorithm 3 succeeds verbatim even when one root of `v(ξ)` is
zero, provided that zero root is ordered last (`ξ_{n-1} = 0`). -/
theorem plestenjak_remark4_zero_root_last {K : Type*} [Field K] {n : ℕ}
    (inp : Alg3Input K n) (_hlast : inp.ξ ⟨n - 2, by have := inp.hn; omega⟩ = 0) :
    HasDetRep K inp.p n :=
  plestenjak_algorithm3_correct inp

/-- **Remark 4 Ordering Obstruction (`[Plest17-E4]`):** If `n ≥ 3` and a zero root is placed first
(`ξ₁ = 0`, `0`-indexed `ξ 0 = 0`), then for EVERY step `2 ≤ k ≤ n - 1`, `q^{(k)}_{n-k}` has zero
coefficient at `y^{n-k}`, so no choice of `γ_{n-k}` can cancel a nonzero `y^{n-k}` term in `s^{(k)}`. -/
theorem plestenjak_remark4_first_root_zero_obstruction {K : Type*} [Field K] {n : ℕ}
    (hn : 3 ≤ n) {ξ : Fin (n - 1) → K} (hξ0 : ξ ⟨0, by omega⟩ = 0)
    {α β : ℕ → ℕ → K} {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    (hsub1 : ∀ j (hj1 : 1 ≤ j) (hjn : j ≤ n - 1),
      α j 1 = 1 ∧ β j 1 = -ξ ⟨j - 1, by omega⟩) :
    bivCoeff (qPolyStage α β k (n - k)) 0 (n - k) = 0 := by
  rw [bivCoeff_zero_qPolyStage (by omega : 1 ≤ k) hsub1 (by omega)]
  have hmem : (⟨0, by omega⟩ : Fin (n - 1)) ∈
      Finset.univ.filter (fun i : Fin (n - 1) => i.val < n - k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  have hprod0 : ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < n - k), ξ i = 0 :=
    Finset.prod_eq_zero hmem hξ0
  rw [hprod0, mul_zero]

/-- **Algorithm 3 Line 14 Discrepancy Witness (`[Plest17-E3]`):** Replacing `α_{n-1, n-1}` with `1`
(as in an unguarded execution of Algorithm 3 Line 14 at `k = n - 1`) changes the determinant of
the pencil by `p_{n,0} (1 - α_{n-1, n-1}) x²`, which is nonzero whenever `p_{n,0} ≠ 0` and
`α_{n-1, n-1} ≠ 1`. -/
theorem plestenjak_e3_line14_discrepancy {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (P : PencilData R n) :
    let P_bug : PencilData R n :=
      { P with α := fun j ℓ => if j = n - 1 ∧ ℓ = n - 1 then 1 else P.α j ℓ }
    (pencilMatrix P_bug).det - (pencilMatrix P).det =
      MvPolynomial.C (P.pTop * (1 - P.α (n - 1) (n - 1))) * bivX ^ 2 := by
  intro P_bug
  rw [det_pencilMatrix hn P_bug, det_pencilMatrix hn P]
  have hagree_lt : ∀ j < n - 1,
      qPolyStage P_bug.α P_bug.β (n - 1) j = qPolyStage P.α P.β (n - 1) j := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
        cases j with
        | zero => rw [qPolyStage_zero, qPolyStage_zero]
        | succ m =>
            rw [qPolyStage_succ, qPolyStage_succ]
            refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hℓ
            have hne : m + 1 ≠ n - 1 := by omega
            have hlin : linForm P_bug.α P_bug.β (m + 1) ℓ = linForm P.α P.β (m + 1) ℓ := by
              simp [linForm, P_bug, hne]
            rw [hlin, ih (m + 1 - ℓ) (by omega) (by omega)]
  have hq_top : qPolyStage P_bug.α P_bug.β (n - 1) (n - 1) -
      qPolyStage P.α P.β (n - 1) (n - 1) =
      MvPolynomial.C (1 - P.α (n - 1) (n - 1)) * bivX := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    rw [Nat.succ_eq_add_one] at hm
    rw [hm, qPolyStage_succ, qPolyStage_succ, Nat.min_self, ← Finset.sum_sub_distrib]
    have hmem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_eq_single (m + 1)]
    · rw [Nat.sub_self, qPolyStage_zero, qPolyStage_zero, mul_one, mul_one]
      have hα : P_bug.α (m + 1) (m + 1) = 1 := by simp [P_bug, hm]
      have hβ : P_bug.β (m + 1) (m + 1) = P.β (m + 1) (m + 1) := rfl
      simp only [linForm, hα, hβ, map_sub, map_one]
      ring
    · intro ℓ hℓ hne
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
      have hlin : linForm P_bug.α P_bug.β (m + 1) ℓ = linForm P.α P.β (m + 1) ℓ := by
        simp [linForm, P_bug, hm, hne]
      have hq : qPolyStage P_bug.α P_bug.β (m + 1) (m + 1 - ℓ) =
          qPolyStage P.α P.β (m + 1) (m + 1 - ℓ) := by
        rw [← hm]; exact hagree_lt (n - 1 - ℓ) (by omega)
      rw [hlin, hq, sub_self]
    · intro hnot; exact absurd hmem hnot
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 (n - 2), MvPolynomial.C (P_bug.γ j) *
        qPolyStage P_bug.α P_bug.β (n - 1) j =
      ∑ j ∈ Finset.Icc 1 (n - 2), MvPolynomial.C (P.γ j) *
        qPolyStage P.α P.β (n - 1) j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hj
    rw [hagree_lt j (by omega)]
  unfold pencilDetPoly
  rw [hsum_eq]
  change (MvPolynomial.C P.γ00 + MvPolynomial.C P.γ10 * bivX) +
      (∑ j ∈ Finset.Icc 1 (n - 2), MvPolynomial.C (P.γ j) * qPolyStage P.α P.β (n - 1) j) +
      MvPolynomial.C P.pTop * bivX * qPolyStage P_bug.α P_bug.β (n - 1) (n - 1) -
      ((MvPolynomial.C P.γ00 + MvPolynomial.C P.γ10 * bivX) +
        (∑ j ∈ Finset.Icc 1 (n - 2), MvPolynomial.C (P.γ j) * qPolyStage P.α P.β (n - 1) j) +
        MvPolynomial.C P.pTop * bivX * qPolyStage P.α P.β (n - 1) (n - 1)) = _
  calc _ = MvPolynomial.C P.pTop * bivX *
          (qPolyStage P_bug.α P_bug.β (n - 1) (n - 1) - qPolyStage P.α P.β (n - 1) (n - 1)) := by
            ring
    _ = MvPolynomial.C P.pTop * bivX * (MvPolynomial.C (1 - P.α (n - 1) (n - 1)) * bivX) := by
          rw [hq_top]
    _ = MvPolynomial.C (P.pTop * (1 - P.α (n - 1) (n - 1))) * bivX ^ 2 := by
          rw [map_mul]; ring

end PNP.Plestenjak17TriangularPencilAlg
