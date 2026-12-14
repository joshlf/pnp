/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Independent
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.KS86Chan96OutputSensitiveHullCore
import PNP.RationalPolyhedronBitSizeCore
import PNP.Vavasis09ExactNMFAndP1Core

/-!
# Bounded Intermediate Simplex, Repaired Theorem 3, Lemma 1, and Theorem 5 (Vavasis 2009)

This module formalizes the geometric core of Stephen A. Vavasis, *On the complexity of
nonnegative matrix factorization* (*SIAM J. Optim.* **20**(3):1364–1377, 2009/2010,
https://doi.org/10.1137/070709967 , https://arxiv.org/abs/0708.4149 ):

1. **Polyhedra, `BoundedIntermediateSimplex`, and Rational Polyhedron Bridge (`Section 1`):**
   - Defines `polyhedron A b = {x | A *ᵥ x ≥ b}`, recession-cone boundedness
     `IsBoundedPolyhedron A`, `IntermediateSimplexInstance` (requiring `d ≥ 1`, i.e., `k ≥ 2`,
     and `A : Matrix (Fin n) (Fin d) K` matching the `n` inequalities of Vavasis Section 2),
     `BoundedIntermediateSimplexInstance`, and `HasIntermediateSimplex`.
   - Bridges rational polyhedra directly to `PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron`.
   - Proves the determinant characterization of affine independence
     (`affineIndependent_iff_isUnit_det_homMatrix`) and that any `d + 1` points whose convex hull
     covers a full-affine-rank point set are automatically affinely independent.
2. **Formal Refutations of Literal Unbounded Theorem 3 (`Section 2`):**
   - `nc1_*`: Explicit `4 × 3` counterexample (`P = [0, 1] × [0, ∞)`, `S = {0, 1}²`) satisfying
     every side-constraint of literal unbounded `INTERMEDIATE SIMPLEX` and admitting a `RestrictedP1`
     solution `Q` (with `q_{3,3} = 0`, representing a recession ray), yet admitting NO bounded
     triangle `T ⊂ P` covering `S`.
   - `nc2_*`: Explicit `k = 2` witness (`P = [0, ∞)`, `S = {0, 1}`) with a valid `RestrictedP1`
     solution `Q = [[2, -1], [0, 1]]` having negative last-column entry `q_{0,1} = -1 < 0`, plus a
     bounded `P = [0, 1]` witness with `q_{i,k} ∈ {2, 3} ≠ 1` showing positive row-rescaling is
     necessary even on bounded polytopes.
3. **Repaired Theorem 3 for Bounded Polytopes (`Section 3`):**
   - Proves `vavasis_theorem3_last_col_pos`: for any bounded polytope `P` (`IsBoundedPolyhedron A`)
     with `rank([A, b]) = d + 1` and nonempty `S ⊆ P`, every `RestrictedP1` solution `Q` satisfies
     `Q i (Fin.last d) > 0` for all `i`.
   - Rescaling each row `i` of `Q` by `(Q i (Fin.last d))⁻¹` establishes the exact equivalence
     `HasIntermediateSimplex A b pts ↔ HasP1Solution (simplexW0 pts) (simplexH0 A b)`
     (`vavasis_theorem3_repaired_iff`) and the inverse bijection
     `restrictedP1_to_boundedIntermediateSimplex` over any linearly ordered field `K`.
4. **Lemma 1 (2-D Variable Gadget) and Planar Orientation Bridge (`Section 4`):**
   - Proves via pure ordered-field linear arithmetic (`vavasis_lemma1_unique`) that the unique
     triangles inside `[0, 1]²` covering `{(0, 1/2), (1, 1/2), (1/2, 1/4), (1/2, 3/4)}` are
     `T₀ = conv{(0, 0), (0, 1), (1, 1/2)}` and `T₁ = conv{(1, 0), (1, 1), (0, 1/2)}`.
   - Bridges the `ℝ` specialization directly to `PNP.KS86Chan96OutputSensitiveHullCore.direction`
     and `carrier`.
5. **Theorem 5 Projected LP Characterization (`Section 5`):**
   - Clarifies that given `d = k - 1` vertices `v₁, ..., v_d ∈ P`, the feasible set of the final
     vertex `v_k` is the coordinate projection of an extended-formulation linear system in
     `(v_k, α, α*)`-space with at most `m * (d + 1)` equalities and `n + m * (d + 1)` inequalities
     (imposing `0` constraints for points already in `conv(v₁, ..., v_d)` and forcing
     `α* ≥ 1 > 0` automatically), bridged over `ℚ` to
     `PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace PNP.Vavasis09BoundedIntermediateSimplexCore

open PNP.Vavasis09ExactNMFAndP1Core

/-! ## Section 1: Polyhedra, Boundedness, Simplex Matrices, and Convexity Helpers -/

section PolyhedraAndSimplices

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Half-space polyhedron `P = {x ∈ K^d | A *ᵥ x ≥ b}` matching Vavasis Section 2. -/
def polyhedron {n d : ℕ} (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) : Set (Fin d → K) :=
  {x | ∀ j : Fin n, b j ≤ (A *ᵥ x) j}

/-- Recession-cone boundedness of `P = {x | A *ᵥ x ≥ b}`: the only vector `r` with `A *ᵥ r ≥ 0`
is `r = 0`. -/
def IsBoundedPolyhedron {n d : ℕ} (A : Matrix (Fin n) (Fin d) K) : Prop :=
  ∀ r : Fin d → K, (∀ j : Fin n, 0 ≤ (A *ᵥ r) j) → r = 0

/-- Every rational `polyhedron A b = {x | A *ᵥ x ≥ b}` satisfies
`PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron` (via `-A *ᵥ x ≤ -b`). -/
theorem polyhedron_isRationalPolyhedron {n d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℚ) (b : Fin n → ℚ) :
    PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron (polyhedron A b) := by
  refine ⟨n, -A, -b, ?_⟩
  ext x
  simp only [polyhedron, Set.mem_ofPred_eq, Pi.le_def, Matrix.neg_mulVec, neg_le_neg_iff]

/-- Every polyhedron `polyhedron A b` is convex. -/
theorem convex_polyhedron {n d : ℕ} (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) :
    Convex K (polyhedron A b) := by
  intro x hx y hy α β hα hβ hαβ j
  have hx' : b j ≤ (A *ᵥ x) j := hx j
  have hy' : b j ≤ (A *ᵥ y) j := hy j
  have hlin : (A *ᵥ (α • x + β • y)) j = α * (A *ᵥ x) j + β * (A *ᵥ y) j := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  have h1 : α * b j ≤ α * (A *ᵥ x) j := mul_le_mul_of_nonneg_left hx' hα
  have h2 : β * b j ≤ β * (A *ᵥ y) j := mul_le_mul_of_nonneg_left hy' hβ
  calc
    b j = (α + β) * b j := by rw [hαβ, one_mul]
    _ = α * b j + β * b j := by ring
    _ ≤ α * (A *ᵥ x) j + β * (A *ᵥ y) j := add_le_add h1 h2

/-- Homogeneous point matrix `W₀ ∈ K^{m × (d + 1)}` whose `r`-th row is `[pts r; 1]`. -/
def simplexW0 {m d : ℕ} (pts : Fin m → Fin d → K) : Matrix (Fin m) (Fin (d + 1)) K :=
  fun r col => if h : col.val < d then pts r ⟨col.val, h⟩ else 1

/-- Homogeneous vertex matrix `Q ∈ K^{(d + 1) × (d + 1)}` whose `i`-th row is `[g i; 1]`. -/
def homMatrix {d : ℕ} (g : Fin (d + 1) → Fin d → K) : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  simplexW0 g

/-- Homogeneous half-space matrix `H₀ = [Aᵀ; -bᵀ] ∈ K^{(d + 1) × n}` encoding `A x ≥ b`. -/
def simplexH0 {n d : ℕ} (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) :
    Matrix (Fin (d + 1)) (Fin n) K :=
  fun row j => if h : row.val < d then A j ⟨row.val, h⟩ else -b j

/-- Augmented matrix `[A, b] ∈ K^{n × (d + 1)}` formed by appending `b` as the last column of `A`. -/
def augMatrix {n d : ℕ} (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) :
    Matrix (Fin n) (Fin (d + 1)) K :=
  fun j col => if h : col.val < d then A j ⟨col.val, h⟩ else b j

/-- Appending a final vector `vLast : Fin d → K` to `v : Fin d → Fin d → K` to form a family of
`d + 1` points in `K^d`. -/
def snocVec {d : ℕ} (v : Fin d → Fin d → K) (vLast : Fin d → K) : Fin (d + 1) → Fin d → K :=
  fun i => if h : i.val < d then v ⟨i.val, h⟩ else vLast

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- First `d` entries of `simplexW0 pts r` recover `pts r`. -/
@[simp] theorem simplexW0_castSucc {m d : ℕ} (pts : Fin m → Fin d → K) (r : Fin m) (a : Fin d) :
    simplexW0 pts r a.castSucc = pts r a := by
  simp [simplexW0, a.isLt]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Last entry of `simplexW0 pts r` is `1`. -/
@[simp] theorem simplexW0_last {m d : ℕ} (pts : Fin m → Fin d → K) (r : Fin m) :
    simplexW0 pts r (Fin.last d) = 1 := by
  simp [simplexW0]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- First `d` rows of `simplexH0 A b` equal `Aᵀ`. -/
@[simp] theorem simplexH0_castSucc {n d : ℕ} (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K)
    (a : Fin d) (j : Fin n) :
    simplexH0 A b a.castSucc j = A j a := by
  simp [simplexH0, a.isLt]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Last row of `simplexH0 A b` equals `-b`. -/
@[simp] theorem simplexH0_last {n d : ℕ} (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K)
    (j : Fin n) :
    simplexH0 A b (Fin.last d) j = -b j := by
  simp [simplexH0]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- First `d` columns of `augMatrix A b` equal `A`. -/
@[simp] theorem augMatrix_castSucc {n d : ℕ} (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K)
    (j : Fin n) (a : Fin d) :
    augMatrix A b j a.castSucc = A j a := by
  simp [augMatrix, a.isLt]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Last column of `augMatrix A b` equals `b`. -/
@[simp] theorem augMatrix_last {n d : ℕ} (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K)
    (j : Fin n) :
    augMatrix A b j (Fin.last d) = b j := by
  simp [augMatrix]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- First `d` entries of `snocVec v vLast` equal `v`. -/
@[simp] theorem snocVec_castSucc {d : ℕ} (v : Fin d → Fin d → K) (vLast : Fin d → K) (j : Fin d) :
    snocVec v vLast j.castSucc = v j := by
  simp [snocVec, j.isLt]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Last entry of `snocVec v vLast` equals `vLast`. -/
@[simp] theorem snocVec_last {d : ℕ} (v : Fin d → Fin d → K) (vLast : Fin d → K) :
    snocVec v vLast (Fin.last d) = vLast := by
  simp [snocVec]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Exact entry formula for `(simplexW0 pts * simplexH0 A b) r j = (A *ᵥ pts r) j - b j`. -/
theorem simplexW0_mul_simplexH0_apply {m n d : ℕ}
    (pts : Fin m → Fin d → K) (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K)
    (r : Fin m) (j : Fin n) :
    (simplexW0 pts * simplexH0 A b) r j = (A *ᵥ pts r) j - b j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [simplexW0_castSucc, simplexW0_last, simplexH0_castSucc, simplexH0_last, one_mul]
  rw [Matrix.mulVec, dotProduct, sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- `simplexW0 pts * simplexH0 A b` is entrywise nonnegative iff every point `pts r` lies in
`polyhedron A b`. -/
theorem entrywiseNonneg_simplexW0_mul_simplexH0_iff {m n d : ℕ}
    (pts : Fin m → Fin d → K) (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) :
    EntrywiseNonneg (simplexW0 pts * simplexH0 A b) ↔ ∀ r : Fin m, pts r ∈ polyhedron A b := by
  constructor
  · intro h r j
    have hij := h r j
    rw [simplexW0_mul_simplexH0_apply] at hij
    linarith
  · intro h r j
    rw [simplexW0_mul_simplexH0_apply]
    exact sub_nonneg.mpr (h r j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `simplexH0 A b` and `augMatrix A b` have the exact same rank. -/
theorem simplexH0_rank_eq_augMatrix_rank {n d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) :
    (simplexH0 A b).rank = (augMatrix A b).rank := by
  let sgn : Fin (d + 1) → K := fun i => if i.val < d then 1 else -1
  have hD : Matrix.diagonal sgn * (augMatrix A b)ᵀ = simplexH0 A b := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.transpose_apply]
    by_cases h : i.val < d
    · simp [sgn, augMatrix, simplexH0, h]
    · simp [sgn, augMatrix, simplexH0, h]
  have hDinv : Matrix.diagonal sgn * Matrix.diagonal sgn = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h : i.val < d <;> simp [sgn, h]
    · simp [hij]
  have hle : (simplexH0 A b).rank ≤ (augMatrix A b).rank := by
    calc
      (simplexH0 A b).rank = (Matrix.diagonal sgn * (augMatrix A b)ᵀ).rank := by rw [hD]
      _ ≤ (augMatrix A b)ᵀ.rank := Matrix.rank_mul_le_right _ _
      _ = (augMatrix A b).rank := Matrix.rank_transpose _
  have hge : (augMatrix A b).rank ≤ (simplexH0 A b).rank := by
    have hrec : Matrix.diagonal sgn * simplexH0 A b = (augMatrix A b)ᵀ := by
      rw [← hD, ← Matrix.mul_assoc, hDinv, Matrix.one_mul]
    calc
      (augMatrix A b).rank = (augMatrix A b)ᵀ.rank := (Matrix.rank_transpose _).symm
      _ = (Matrix.diagonal sgn * simplexH0 A b).rank := by rw [hrec]
      _ ≤ (simplexH0 A b).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- Characterization of membership in the convex hull of a finite indexed family
`v : Fin k → Fin d → K` as an explicit convex combination over `Fin k`. -/
theorem mem_convexHull_range_iff {k d : ℕ} {v : Fin k → Fin d → K} {x : Fin d → K} :
    x ∈ convexHull K (Set.range v) ↔
      ∃ w : Fin k → K, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • v i = x) := by
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hw1, hcomb⟩
    classical
    let w' : Fin k → K := fun i => if i ∈ s then w i else 0
    refine ⟨w', ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ s
      · simp [w', hi, hw0 i hi]
      · simp [w', hi]
    · have : ∑ i : Fin k, w' i = ∑ i ∈ s, w i := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · exact Finset.sum_congr rfl fun i hi => by simp [w', hi]
        · intro i _ hi; simp [w', hi]
      rw [this, hw1]
    · rw [Finset.affineCombination_eq_linear_combination s v w hw1] at hcomb
      rw [← hcomb, ← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun i hi => by simp [w', hi]
      · intro i _ hi; simp [w', hi]
  · rintro ⟨w, hw0, hw1, hsum⟩
    refine ⟨Finset.univ, w, fun i _ => hw0 i, hw1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ v w hw1]
    exact hsum

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A family `g : Fin (d + 1) → Fin d → K` is affinely independent if and only if its homogeneous
matrix `homMatrix g` has unit determinant. -/
theorem affineIndependent_iff_isUnit_det_homMatrix {d : ℕ} (g : Fin (d + 1) → Fin d → K) :
    AffineIndependent K g ↔ IsUnit (homMatrix g).det := by
  rw [affineIndependent_iff_of_fintype, ← Matrix.det_transpose, isUnit_det_iff_rank_eq]
  have hker_iff : (homMatrix g)ᵀ.rank = d + 1 ↔
      ∀ w : Fin (d + 1) → K, (homMatrix g)ᵀ *ᵥ w = 0 → ∀ i, w i = 0 := by
    constructor
    · intro hr w hw i
      have hsum := LinearMap.finrank_range_add_finrank_ker (homMatrix g)ᵀ.mulVecLin
      have hr' : Module.finrank K (LinearMap.range (homMatrix g)ᵀ.mulVecLin) = d + 1 := by
        simpa [Matrix.rank] using hr
      have hdom : Module.finrank K (Fin (d + 1) → K) = d + 1 := by simp
      have hker0 : Module.finrank K (LinearMap.ker (homMatrix g)ᵀ.mulVecLin) = 0 := by omega
      have hbot := Submodule.finrank_eq_zero.mp hker0
      have hmem : w ∈ LinearMap.ker (homMatrix g)ᵀ.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact hw
      rw [hbot] at hmem
      have hw0 : w = 0 := by simpa using hmem
      exact congrFun hw0 i
    · intro hinj
      have hbot : LinearMap.ker (homMatrix g)ᵀ.mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro w hw
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
        exact funext (hinj w hw)
      have hsum := LinearMap.finrank_range_add_finrank_ker (homMatrix g)ᵀ.mulVecLin
      rw [hbot, finrank_bot, add_zero] at hsum
      have hdom : Module.finrank K (Fin (d + 1) → K) = d + 1 := by simp
      simpa [Matrix.rank] using hsum.trans hdom
  rw [hker_iff]
  have hmul_iff : ∀ w : Fin (d + 1) → K,
      ((homMatrix g)ᵀ *ᵥ w = 0) ↔
        (∑ i, w i = 0 ∧ Finset.univ.weightedVSub g w = 0) := by
    intro w
    constructor
    · intro h
      have hlast : ∑ i, w i = 0 := by
        have := congrFun h (Fin.last d)
        simpa [homMatrix, Matrix.mulVec, dotProduct] using this
      refine ⟨hlast, ?_⟩
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hlast]
      ext a
      have ha := congrFun h a.castSucc
      simp only [homMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        simplexW0_castSucc, Pi.zero_apply] at ha
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert ha using 1
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · rintro ⟨hsum, hlin⟩
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum] at hlin
      ext idx
      refine Fin.lastCases ?_ (fun a => ?_) idx
      · simpa [homMatrix, Matrix.mulVec, dotProduct] using hsum
      · have ha := congrFun hlin a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
        simp only [homMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          simplexW0_castSucc, Pi.zero_apply]
        convert ha using 1
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · intro h w hw
    obtain ⟨h1, h2⟩ := (hmul_iff w).mp hw
    exact h w h1 h2
  · intro h w h1 h2
    exact h w ((hmul_iff w).mpr ⟨h1, h2⟩)

/-- If `pts : Fin m → Fin d → K` has full affine rank `(simplexW0 pts).rank = d + 1` and every
point `pts r` lies in `convexHull K (Set.range g)` for `g : Fin (d + 1) → Fin d → K`, then `g` is
automatically affinely independent. -/
theorem affineIndependent_of_covers_fullRank {m d : ℕ}
    (pts : Fin m → Fin d → K) (g : Fin (d + 1) → Fin d → K)
    (hrk : (simplexW0 pts).rank = d + 1)
    (hcov : ∀ r : Fin m, pts r ∈ convexHull K (Set.range g)) :
    AffineIndependent K g := by
  have hex : ∀ r : Fin m, ∃ w : Fin (d + 1) → K,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • g i = pts r) :=
    fun r => mem_convexHull_range_iff.mp (hcov r)
  choose W _ hW1 hWg using hex
  have hfac : simplexW0 pts = Matrix.of W * homMatrix g := by
    ext r idx
    refine Fin.lastCases ?_ (fun a => ?_) idx
    · simp only [simplexW0_last, homMatrix, Matrix.mul_apply, Matrix.of_apply, mul_one]
      exact (hW1 r).symm
    · simp only [simplexW0_castSucc, homMatrix, Matrix.mul_apply, Matrix.of_apply]
      have ha := congrFun (hWg r) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
      exact ha.symm
  have hge : d + 1 ≤ (homMatrix g).rank := by
    calc
      d + 1 = (simplexW0 pts).rank := hrk.symm
      _ = (Matrix.of W * homMatrix g).rank := by rw [hfac]
      _ ≤ (homMatrix g).rank := Matrix.rank_mul_le_right _ _
  have hle : (homMatrix g).rank ≤ d + 1 := by simpa using Matrix.rank_le_width (homMatrix g)
  rw [affineIndependent_iff_isUnit_det_homMatrix, isUnit_det_iff_rank_eq]
  exact le_antisymm hle hge

/-- **Valid `INTERMEDIATE SIMPLEX` instance (Vavasis Section 2, with `d ≥ 1` guard, i.e. `k ≥ 2`):**
`A ∈ K^{n × d}`, `b ∈ K^n` with `rank([A, b]) = d + 1`, and `pts : Fin m → K^d` affinely spanning
`K^d` (`rank(simplexW0 pts) = d + 1`) and contained in `polyhedron A b`. -/
def IntermediateSimplexInstance {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K) : Prop :=
  1 ≤ d ∧ (augMatrix A b).rank = d + 1 ∧ (simplexW0 pts).rank = d + 1 ∧
    ∀ r : Fin m, pts r ∈ polyhedron A b

/-- **Valid `BOUNDED INTERMEDIATE SIMPLEX` instance:** an `IntermediateSimplexInstance` whose
polyhedron `P = {x | A *ᵥ x ≥ b}` is bounded (`IsBoundedPolyhedron A`). -/
def BoundedIntermediateSimplexInstance {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K) : Prop :=
  IntermediateSimplexInstance A b pts ∧ IsBoundedPolyhedron A

/-- **Solution predicate for `INTERMEDIATE SIMPLEX`:** there exists a `d`-simplex `T = conv(g)`
(with `d + 1` affinely independent vertices `g : Fin (d + 1) → K^d`) such that `S ⊆ T ⊆ P`. -/
def HasIntermediateSimplex {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K) : Prop :=
  ∃ g : Fin (d + 1) → Fin d → K,
    AffineIndependent K g ∧ (∀ i : Fin (d + 1), g i ∈ polyhedron A b) ∧
      (∀ r : Fin m, pts r ∈ convexHull K (Set.range g))

end PolyhedraAndSimplices

/-! ## Section 2: Formal Refutations of Literal Unbounded Theorem 3 (`NC1` and `NC2`) -/

section Theorem3Refutations

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `NC1` constraint matrix `A ∈ K^{3 × 2}` defining the unbounded strip `[0, 1] × [0, ∞)`. -/
def nc1A (K : Type*) [Field K] : Matrix (Fin 3) (Fin 2) K :=
  !![1, 0; -1, 0; 0, 1]

/-- `NC1` right-hand side `b ∈ K^3` defining `x₀ ≥ 0`, `-x₀ ≥ -1`, `x₁ ≥ 0`. -/
def nc1b (K : Type*) [Field K] : Fin 3 → K := ![0, -1, 0]

/-- `NC1` point set `S = {(0,0), (1,0), (0,1), (1,1)} ⊂ [0, 1] × [0, ∞)`. -/
def nc1Pts (K : Type*) [Field K] : Fin 4 → Fin 2 → K :=
  ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]

/-- `NC1` nonsingular `3 × 3` matrix `Q` solving `RestrictedP1` with recession-ray row `[0, 1, 0]`
(`q_{2,2} = 0`). -/
def nc1Q (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, 1; 1, 0, 1; 0, 1, 0]

/-- Explicit characterization of `polyhedron (nc1A K) (nc1b K)` as `[0, 1] × [0, ∞)`. -/
theorem mem_nc1Polyhedron_iff (x : Fin 2 → K) :
    x ∈ polyhedron (nc1A K) (nc1b K) ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [nc1A, nc1b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
    exact ⟨h0, by linarith, h2⟩
  · rintro ⟨h0, h1, h2⟩ j
    fin_cases j
    · simpa [nc1A, nc1b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simp [nc1A, nc1b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    · simpa [nc1A, nc1b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2

/-- `nc1A K` is NOT bounded: `(0, 1)` is a nonzero recession ray. -/
theorem nc1_not_bounded : ¬ IsBoundedPolyhedron (nc1A K) := by
  intro hbd
  have hr : ∀ j : Fin 3, 0 ≤ (nc1A K *ᵥ ![0, 1]) j := by
    intro j
    fin_cases j <;> simp [nc1A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 := hbd ![0, 1] hr
  have := congrFun h0 1
  simp at this

/-- `(nc1A K, nc1b K, nc1Pts K)` satisfies EVERY side-constraint of literal unbounded
`IntermediateSimplexInstance`. -/
theorem nc1_intermediateSimplexInstance :
    IntermediateSimplexInstance (nc1A K) (nc1b K) (nc1Pts K) := by
  have haug_det : (augMatrix (nc1A K) (nc1b K)).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [augMatrix, nc1A, nc1b]
  have haug_rk : (augMatrix (nc1A K) (nc1b K)).rank = 3 :=
    (isUnit_det_iff_rank_eq _).mp (by rw [haug_det]; exact isUnit_one)
  have hW_rk : (simplexW0 (nc1Pts K)).rank = 3 := by
    have hle : (simplexW0 (nc1Pts K)).rank ≤ 3 := by
      simpa using Matrix.rank_le_width (simplexW0 (nc1Pts K))
    let L : Matrix (Fin 3) (Fin 4) K := !![-1, 1, 0, 0; -1, 0, 1, 0; 1, 0, 0, 0]
    have hLW : L * simplexW0 (nc1Pts K) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, simplexW0, nc1Pts, Matrix.mul_apply, Fin.sum_univ_four]
    have hge : 3 ≤ (simplexW0 (nc1Pts K)).rank := by
      calc
        3 = (1 : Matrix (Fin 3) (Fin 3) K).rank := by simp
        _ = (L * simplexW0 (nc1Pts K)).rank := by rw [hLW]
        _ ≤ (simplexW0 (nc1Pts K)).rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle hge
  refine ⟨by omega, haug_rk, hW_rk, ?_⟩
  intro r
  rw [mem_nc1Polyhedron_iff]
  fin_cases r <;> simp [nc1Pts]

/-- The `NC1` matrices `(simplexW0 (nc1Pts K), simplexH0 (nc1A K) (nc1b K))` form a valid
`RestrictedP1Instance` that IS solvable via `nc1Q K` (and therefore its product has exact rank-`3`
NMF). -/
theorem nc1_hasP1Solution :
    RestrictedP1Instance (simplexW0 (nc1Pts K)) (simplexH0 (nc1A K) (nc1b K)) ∧
      HasP1Solution (simplexW0 (nc1Pts K)) (simplexH0 (nc1A K) (nc1b K)) ∧
      HasExactNMF (simplexW0 (nc1Pts K) * simplexH0 (nc1A K) (nc1b K)) 3 := by
  have hinst := nc1_intermediateSimplexInstance (K := K)
  rcases hinst with ⟨_, haug_rk, hW_rk, hpts⟩
  have hH_rk : (simplexH0 (nc1A K) (nc1b K)).rank = 3 := by
    rw [simplexH0_rank_eq_augMatrix_rank]; exact haug_rk
  have hnn : EntrywiseNonneg (simplexW0 (nc1Pts K) * simplexH0 (nc1A K) (nc1b K)) :=
    (entrywiseNonneg_simplexW0_mul_simplexH0_iff _ _ _).mpr hpts
  have hrest : RestrictedP1Instance (simplexW0 (nc1Pts K)) (simplexH0 (nc1A K) (nc1b K)) := by
    refine ⟨⟨by omega, hW_rk, hH_rk, hnn⟩, ?_⟩
    intro _ i
    simp [simplexW0]
  let Qinv : Matrix (Fin 3) (Fin 3) K := !![-1, 1, 0; 0, 0, 1; 1, 0, 0]
  have hQQinv : nc1Q K * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nc1Q, Qinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hQunit : IsUnit (nc1Q K).det := by
    have hdet : (nc1Q K).det * Qinv.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hQQinv
    exact isUnit_iff_ne_zero.mpr fun h0 => by
      rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  have hQinv_eq : (nc1Q K)⁻¹ = Qinv := by
    calc
      (nc1Q K)⁻¹ = (nc1Q K)⁻¹ * (nc1Q K * Qinv) := by rw [hQQinv, Matrix.mul_one]
      _ = ((nc1Q K)⁻¹ * nc1Q K) * Qinv := by rw [← Matrix.mul_assoc]
      _ = Qinv := by rw [Matrix.nonsing_inv_mul _ hQunit, Matrix.one_mul]
  have hWQ : EntrywiseNonneg (simplexW0 (nc1Pts K) * (nc1Q K)⁻¹) := by
    rw [hQinv_eq]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [simplexW0, nc1Pts, Qinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hQH : EntrywiseNonneg (nc1Q K * simplexH0 (nc1A K) (nc1b K)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [nc1Q, simplexH0, nc1A, nc1b, Matrix.mul_apply, Fin.sum_univ_three]
  have hsol : HasP1Solution (simplexW0 (nc1Pts K)) (simplexH0 (nc1A K) (nc1b K)) :=
    ⟨nc1Q K, hQunit, hWQ, hQH⟩
  have hnmf : HasExactNMF (simplexW0 (nc1Pts K) * simplexH0 (nc1A K) (nc1b K)) 3 :=
    (vavasis_theorem1_p1_iff_exactNMF _ _ hrest.1).2.mpr hsol
  exact ⟨hrest, hsol, hnmf⟩

/-- **Refutation of literal unbounded Theorem 3 (`NC1`):** NO triangle `T ⊆ [0, 1] × [0, ∞)` covers
the four unit-square vertices `S = {(0,0), (1,0), (0,1), (1,1)}`, even though the corresponding
`RestrictedP1` instance has a solution (`nc1_hasP1Solution`). -/
theorem nc1_not_hasIntermediateSimplex :
    ¬ HasIntermediateSimplex (nc1A K) (nc1b K) (nc1Pts K) := by
  rintro ⟨g, _, hgP, hcov⟩
  have hg : ∀ i : Fin 3, 0 ≤ g i 0 ∧ g i 0 ≤ 1 ∧ 0 ≤ g i 1 :=
    fun i => (mem_nc1Polyhedron_iff (g i)).mp (hgP i)
  obtain ⟨w0, hw0_nn, hw0_sum, hw0_eq⟩ := mem_convexHull_range_iff.mp (hcov 0)
  have hpos0 : ∃ a : Fin 3, 0 < w0 a := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin 3, w0 i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hw0_nn i)
    linarith
  obtain ⟨a, ha_pos⟩ := hpos0
  have hga : g a 0 = 0 ∧ g a 1 = 0 := by
    have hx0 : ∑ i : Fin 3, w0 i * g i 0 = 0 := by
      have := congrFun hw0_eq 0
      simpa [nc1Pts, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hy0 : ∑ i : Fin 3, w0 i * g i 1 = 0 := by
      have := congrFun hw0_eq 1
      simpa [nc1Pts, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have h1 : w0 a * g a 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw0_nn i) (hg i).1).mp hx0 a
        (Finset.mem_univ a)
    have h2 : w0 a * g a 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw0_nn i) (hg i).2.2).mp hy0 a
        (Finset.mem_univ a)
    exact ⟨(mul_eq_zero.mp h1).resolve_left ha_pos.ne',
      (mul_eq_zero.mp h2).resolve_left ha_pos.ne'⟩
  obtain ⟨w1, hw1_nn, hw1_sum, hw1_eq⟩ := mem_convexHull_range_iff.mp (hcov 1)
  have hpos1 : ∃ b : Fin 3, 0 < w1 b := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin 3, w1 i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hw1_nn i)
    linarith
  obtain ⟨b, hb_pos⟩ := hpos1
  have hgb : g b 0 = 1 ∧ g b 1 = 0 := by
    have hx1 : ∑ i : Fin 3, w1 i * g i 0 = 1 := by
      have := congrFun hw1_eq 0
      simpa [nc1Pts, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hx1' : ∑ i : Fin 3, w1 i * (1 - g i 0) = 0 := by
      have : ∑ i : Fin 3, w1 i * (1 - g i 0) = (∑ i : Fin 3, w1 i) - ∑ i : Fin 3, w1 i * g i 0 := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [this, hw1_sum, hx1, sub_self]
    have hy1 : ∑ i : Fin 3, w1 i * g i 1 = 0 := by
      have := congrFun hw1_eq 1
      simpa [nc1Pts, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have h1 : w1 b * (1 - g b 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hw1_nn i) (sub_nonneg.mpr (hg i).2.1)).mp hx1' b (Finset.mem_univ b)
    have h2 : w1 b * g b 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw1_nn i) (hg i).2.2).mp hy1 b
        (Finset.mem_univ b)
    have hgb0 : 1 - g b 0 = 0 := (mul_eq_zero.mp h1).resolve_left hb_pos.ne'
    exact ⟨by linarith, (mul_eq_zero.mp h2).resolve_left hb_pos.ne'⟩
  have hab : a ≠ b := by
    intro h; subst h; linarith [hga.1, hgb.1]
  have hex_c : ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (
      first
      | exact ⟨(0 : Fin 3), by decide, by decide, fun i => by fin_cases i <;> simp⟩
      | exact ⟨(1 : Fin 3), by decide, by decide, fun i => by fin_cases i <;> simp⟩
      | exact ⟨(2 : Fin 3), by decide, by decide, fun i => by fin_cases i <;> simp⟩)
  obtain ⟨c, hca, hcb, hall⟩ := hex_c
  obtain ⟨u, hu_nn, _, hu_eq⟩ := mem_convexHull_range_iff.mp (hcov 2)
  have huc_pos : 0 < u c := by
    have hy : ∑ i : Fin 3, u i * g i 1 = 1 := by
      have := congrFun hu_eq 1
      simpa [nc1Pts, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [Finset.sum_eq_single c] at hy
    · by_contra hle
      push Not at hle
      have huc0 : u c = 0 := le_antisymm hle (hu_nn c)
      rw [huc0, zero_mul] at hy
      exact zero_ne_one hy
    · intro i _ hic
      rcases hall i with rfl | rfl | rfl
      · simp [hga.2]
      · simp [hgb.2]
      · exact absurd rfl hic
    · intro h; exact False.elim (h (Finset.mem_univ c))
  have hgc0 : g c 0 = 0 := by
    have hx : ∑ i : Fin 3, u i * g i 0 = 0 := by
      have := congrFun hu_eq 0
      simpa [nc1Pts, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hc0 : u c * g c 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hu_nn i) (hg i).1).mp hx c
        (Finset.mem_univ c)
    exact (mul_eq_zero.mp hc0).resolve_left huc_pos.ne'
  obtain ⟨v, hv_nn, hv_sum, hv_eq⟩ := mem_convexHull_range_iff.mp (hcov 3)
  have hvc_pos : 0 < v c := by
    have hy : ∑ i : Fin 3, v i * g i 1 = 1 := by
      have := congrFun hv_eq 1
      simpa [nc1Pts, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [Finset.sum_eq_single c] at hy
    · by_contra hle
      push Not at hle
      have hvc0 : v c = 0 := le_antisymm hle (hv_nn c)
      rw [hvc0, zero_mul] at hy
      exact zero_ne_one hy
    · intro i _ hic
      rcases hall i with rfl | rfl | rfl
      · simp [hga.2]
      · simp [hgb.2]
      · exact absurd rfl hic
    · intro h; exact False.elim (h (Finset.mem_univ c))
  have hvx : ∑ i : Fin 3, v i * g i 0 = 1 := by
    have := congrFun hv_eq 0
    simpa [nc1Pts, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hvx' : ∑ i : Fin 3, v i * (1 - g i 0) = 0 := by
    have : ∑ i : Fin 3, v i * (1 - g i 0) = (∑ i : Fin 3, v i) - ∑ i : Fin 3, v i * g i 0 := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [this, hv_sum, hvx, sub_self]
  have hvc_zero : v c * (1 - g c 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hv_nn i) (sub_nonneg.mpr (hg i).2.1)).mp hvx' c (Finset.mem_univ c)
  rw [hgc0, sub_zero, mul_one] at hvc_zero
  linarith

/-- `NC2` (`k = 2` negative last-column witness): constraint matrix for `P = {x | x ≥ 0 ∧ x ≥ -1}`. -/
def nc2A (K : Type*) [Field K] : Matrix (Fin 2) (Fin 1) K := !![1; 1]

/-- `NC2` right-hand side `b = [0, -1]`. -/
def nc2b (K : Type*) [Field K] : Fin 2 → K := ![0, -1]

/-- `NC2` point set `S = {0, 1}`. -/
def nc2Pts (K : Type*) [Field K] : Fin 2 → Fin 1 → K := ![ ![0], ![1] ]

/-- `NC2` valid `RestrictedP1` solution `Q = [[2, -1], [0, 1]]` with negative entry `q_{0,1} = -1`. -/
def nc2Q (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![2, -1; 0, 1]

/-- **`NC2` Witness:** `(nc2A, nc2b, nc2Pts)` yields a valid `RestrictedP1Instance` solved by
`nc2Q K`, even though `nc2Q K 0 1 = -1 < 0` (so literal columns of `Qᵀ` do NOT yield simplex
vertices without boundedness and positive row-rescaling). -/
theorem nc2_witness :
    RestrictedP1Instance (simplexW0 (nc2Pts K)) (simplexH0 (nc2A K) (nc2b K)) ∧
      IsUnit (nc2Q K).det ∧
      EntrywiseNonneg (simplexW0 (nc2Pts K) * (nc2Q K)⁻¹) ∧
      EntrywiseNonneg (nc2Q K * simplexH0 (nc2A K) (nc2b K)) ∧
      nc2Q K 0 1 < 0 := by
  have hWdet : (simplexW0 (nc2Pts K)).det = -1 := by
    rw [Matrix.det_fin_two]; simp [simplexW0, nc2Pts]
  have hWrk : (simplexW0 (nc2Pts K)).rank = 2 :=
    (isUnit_det_iff_rank_eq _).mp (by rw [hWdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hHdet : (simplexH0 (nc2A K) (nc2b K)).det = 1 := by
    rw [Matrix.det_fin_two]; simp [simplexH0, nc2A, nc2b]
  have hHrk : (simplexH0 (nc2A K) (nc2b K)).rank = 2 :=
    (isUnit_det_iff_rank_eq _).mp (by rw [hHdet]; exact isUnit_one)
  have hnn : EntrywiseNonneg (simplexW0 (nc2Pts K) * simplexH0 (nc2A K) (nc2b K)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [simplexW0, simplexH0, nc2Pts, nc2A, nc2b, Matrix.mul_apply, Fin.sum_univ_two]
  have hrest : RestrictedP1Instance (simplexW0 (nc2Pts K)) (simplexH0 (nc2A K) (nc2b K)) := by
    refine ⟨⟨by omega, hWrk, hHrk, hnn⟩, ?_⟩
    intro _ i
    simp [simplexW0]
  let Qinv : Matrix (Fin 2) (Fin 2) K := !![(1 : K) / 2, (1 : K) / 2; 0, 1]
  have hQQinv : nc2Q K * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nc2Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hQunit : IsUnit (nc2Q K).det := by
    have hdet : (nc2Q K).det * Qinv.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hQQinv
    exact isUnit_iff_ne_zero.mpr fun h0 => by
      rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  have hQinv_eq : (nc2Q K)⁻¹ = Qinv := by
    calc
      (nc2Q K)⁻¹ = (nc2Q K)⁻¹ * (nc2Q K * Qinv) := by rw [hQQinv, Matrix.mul_one]
      _ = ((nc2Q K)⁻¹ * nc2Q K) * Qinv := by rw [← Matrix.mul_assoc]
      _ = Qinv := by rw [Matrix.nonsing_inv_mul _ hQunit, Matrix.one_mul]
  have hWQ : EntrywiseNonneg (simplexW0 (nc2Pts K) * (nc2Q K)⁻¹) := by
    rw [hQinv_eq]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [simplexW0, nc2Pts, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hQH : EntrywiseNonneg (nc2Q K * simplexH0 (nc2A K) (nc2b K)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [nc2Q, simplexH0, nc2A, nc2b, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hrest, hQunit, hWQ, hQH, by simp [nc2Q]⟩

/-- Even for the bounded `1`-polytope `P = [0, 1]` and `S = {0, 1}`, a valid `RestrictedP1`
solution `Q = [[0, 2], [3, 3]]` can have strictly positive non-unit last-column entries `2, 3 ≠ 1`,
demonstrating that positive row-rescaling by `(Q i (Fin.last d))⁻¹` is genuinely required. -/
theorem nc2_bounded_row_rescaling_necessary :
    let A : Matrix (Fin 2) (Fin 1) K := !![1; -1]
    let b : Fin 2 → K := ![0, -1]
    let Q : Matrix (Fin 2) (Fin 2) K := !![0, 2; 3, 3]
    BoundedIntermediateSimplexInstance A b (nc2Pts K) ∧
      IsUnit Q.det ∧
      EntrywiseNonneg (simplexW0 (nc2Pts K) * Q⁻¹) ∧
      EntrywiseNonneg (Q * simplexH0 A b) ∧
      Q 0 1 ≠ 1 ∧ Q 1 1 ≠ 1 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 1) K := !![1; -1]
  let b : Fin 2 → K := ![0, -1]
  let Q : Matrix (Fin 2) (Fin 2) K := !![0, 2; 3, 3]
  have haug_det : (augMatrix A b).det = -1 := by
    rw [Matrix.det_fin_two]; simp [augMatrix, A, b]
  have haug_rk : (augMatrix A b).rank = 2 :=
    (isUnit_det_iff_rank_eq _).mp (by rw [haug_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hWdet : (simplexW0 (nc2Pts K)).det = -1 := by
    rw [Matrix.det_fin_two]; simp [simplexW0, nc2Pts]
  have hWrk : (simplexW0 (nc2Pts K)).rank = 2 :=
    (isUnit_det_iff_rank_eq _).mp (by rw [hWdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hpts : ∀ r : Fin 2, nc2Pts K r ∈ polyhedron A b := by
    intro r j
    fin_cases r <;> fin_cases j <;>
      simp [A, b, nc2Pts, Matrix.mulVec, dotProduct]
  have hbd : IsBoundedPolyhedron A := by
    intro r hr
    have h0 := hr 0
    have h1 := hr 1
    simp [A, Matrix.mulVec, dotProduct] at h0 h1
    ext i; fin_cases i; change r 0 = 0; linarith
  let Qinv : Matrix (Fin 2) (Fin 2) K := !![-(1 : K) / 2, (1 : K) / 3; (1 : K) / 2, 0]
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hQunit : IsUnit Q.det := by
    have hdet : Q.det * Qinv.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hQQinv
    exact isUnit_iff_ne_zero.mpr fun h0 => by
      rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  have hQinv_eq : Q⁻¹ = Qinv := by
    calc
      Q⁻¹ = Q⁻¹ * (Q * Qinv) := by rw [hQQinv, Matrix.mul_one]
      _ = (Q⁻¹ * Q) * Qinv := by rw [← Matrix.mul_assoc]
      _ = Qinv := by rw [Matrix.nonsing_inv_mul _ hQunit, Matrix.one_mul]
  have hWQ : EntrywiseNonneg (simplexW0 (nc2Pts K) * Q⁻¹) := by
    rw [hQinv_eq]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [simplexW0, nc2Pts, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hQH : EntrywiseNonneg (Q * simplexH0 A b) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, simplexH0, A, b, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨⟨by omega, haug_rk, hWrk, hpts⟩, hbd⟩, hQunit, hWQ, hQH, ?_, ?_⟩
  · change (2 : K) ≠ 1; norm_num
  · change (3 : K) ≠ 1; norm_num

end Theorem3Refutations

/-! ## Section 3: Repaired Theorem 3 (`BoundedIntermediateSimplex ↔ RestrictedP1`) -/

section RepairedTheorem3

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every `IntermediateSimplexInstance` corresponds to a valid `RestrictedP1Instance` via
`(simplexW0 pts, simplexH0 A b)`. -/
theorem intermediateSimplex_to_restrictedP1 {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K)
    (hinst : IntermediateSimplexInstance A b pts) :
    RestrictedP1Instance (simplexW0 pts) (simplexH0 A b) := by
  rcases hinst with ⟨_, haug_rk, hW_rk, hpts⟩
  have hH_rk : (simplexH0 A b).rank = d + 1 := by
    rw [simplexH0_rank_eq_augMatrix_rank]; exact haug_rk
  have hnn : EntrywiseNonneg (simplexW0 pts * simplexH0 A b) :=
    (entrywiseNonneg_simplexW0_mul_simplexH0_iff pts A b).mpr hpts
  refine ⟨⟨by omega, hW_rk, hH_rk, hnn⟩, ?_⟩
  intro _ r
  simp [simplexW0]

/-- **Theorem 3 Forward Direction (unbounded-safe):** Any intermediate simplex `T = conv(g)` with
`S ⊆ T ⊆ P` produces a `RestrictedP1` solution `Q = homMatrix g`. -/
theorem vavasis_theorem3_forward {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K)
    (hsol : HasIntermediateSimplex A b pts) :
    HasP1Solution (simplexW0 pts) (simplexH0 A b) := by
  rcases hsol with ⟨g, hind, hgP, hcov⟩
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K := homMatrix g
  have hQunit : IsUnit Q.det := (affineIndependent_iff_isUnit_det_homMatrix g).mp hind
  have hQH : EntrywiseNonneg (Q * simplexH0 A b) :=
    (entrywiseNonneg_simplexW0_mul_simplexH0_iff g A b).mpr hgP
  have hex : ∀ r : Fin m, ∃ w : Fin (d + 1) → K,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • g i = pts r) :=
    fun r => mem_convexHull_range_iff.mp (hcov r)
  choose W hWnn hW1 hWg using hex
  have hfac : simplexW0 pts = Matrix.of W * Q := by
    ext r idx
    refine Fin.lastCases ?_ (fun a => ?_) idx
    · simp only [simplexW0_last, Q, homMatrix, Matrix.mul_apply, Matrix.of_apply, mul_one]
      exact (hW1 r).symm
    · simp only [simplexW0_castSucc, Q, homMatrix, Matrix.mul_apply, Matrix.of_apply]
      have ha := congrFun (hWg r) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
      exact ha.symm
  have hWQ : simplexW0 pts * Q⁻¹ = Matrix.of W := by
    rw [hfac, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQunit, Matrix.mul_one]
  exact ⟨Q, hQunit, hWQ.symm ▸ fun r i => hWnn r i, hQH⟩

/-- **Core Positivity Lemma for Repaired Theorem 3:** When `P = {x | A *ᵥ x ≥ b}` is bounded
(`IsBoundedPolyhedron A`), `rank([A, b]) = d + 1`, and `S ⊆ P` is nonempty (implied by
`rank(simplexW0 pts) = d + 1`), EVERY valid `RestrictedP1` solution `Q` has strictly positive
last column `0 < Q i (Fin.last d)` for every `i`. -/
theorem vavasis_theorem3_last_col_pos {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K)
    (hinst : BoundedIntermediateSimplexInstance A b pts)
    (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hQunit : IsUnit Q.det) (hQH : EntrywiseNonneg (Q * simplexH0 A b)) :
    ∀ i : Fin (d + 1), 0 < Q i (Fin.last d) := by
  rcases hinst with ⟨⟨_, haug_rk, hW_rk, hpts⟩, hbd⟩
  have hm : 1 ≤ m := by
    have := Matrix.rank_le_height (simplexW0 pts)
    omega
  let x₀ : Fin d → K := pts ⟨0, hm⟩
  have hx₀ : x₀ ∈ polyhedron A b := hpts ⟨0, hm⟩
  have hH_rk : (simplexH0 A b).rank = d + 1 := by
    rw [simplexH0_rank_eq_augMatrix_rank]; exact haug_rk
  intro i
  let y : Fin d → K := fun a => Q i a.castSucc
  let c : K := Q i (Fin.last d)
  have hrow_ineq : ∀ j : Fin n, c * b j ≤ (A *ᵥ y) j := by
    intro j
    have hij := hQH i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hij
    simp only [simplexH0_castSucc, simplexH0_last] at hij
    have hAy : (A *ᵥ y) j = ∑ a : Fin d, Q i a.castSucc * A j a := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← hAy] at hij
    change 0 ≤ (A *ᵥ y) j + c * -b j at hij
    linarith
  rcases lt_trichotomy c 0 with hneg | hzero | hpos
  · let t : K := -c
    have ht : 0 < t := neg_pos.mpr hneg
    have hrec : ∀ j : Fin n, 0 ≤ (A *ᵥ (t • x₀ + y)) j := by
      intro j
      have h1 : b j ≤ (A *ᵥ x₀) j := hx₀ j
      have h2 : c * b j ≤ (A *ᵥ y) j := hrow_ineq j
      have hlin : (A *ᵥ (t • x₀ + y)) j = t * (A *ᵥ x₀) j + (A *ᵥ y) j := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin]
      have ht1 : t * b j ≤ t * (A *ᵥ x₀) j := mul_le_mul_of_nonneg_left h1 ht.le
      have htc : t * b j + c * b j = 0 := by simp [t]
      linarith
    have hy_sum : t • x₀ + y = 0 := hbd (t • x₀ + y) hrec
    have hy_eq : y = c • x₀ := by
      ext a
      have ha := congrFun hy_sum a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t] at ha ⊢
      linarith
    have hAx0_eq : ∀ j : Fin n, (A *ᵥ x₀) j = b j := by
      intro j
      have h1 : b j ≤ (A *ᵥ x₀) j := hx₀ j
      have h2 : c * b j ≤ (A *ᵥ y) j := hrow_ineq j
      rw [hy_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h2
      have h3 : t * ((A *ᵥ x₀) j - b j) ≤ 0 := by
        have : t * ((A *ᵥ x₀) j - b j) = -(c * (A *ᵥ x₀) j - c * b j) := by simp [t]; ring
        linarith
      have h4 : 0 ≤ t * ((A *ᵥ x₀) j - b j) := mul_nonneg ht.le (sub_nonneg.mpr h1)
      have h5 : t * ((A *ᵥ x₀) j - b j) = 0 := le_antisymm h3 h4
      have h6 : (A *ᵥ x₀) j - b j = 0 := (mul_eq_zero.mp h5).resolve_left ht.ne'
      linarith
    let z : Fin (d + 1) → K := fun col => if h : col.val < d then x₀ ⟨col.val, h⟩ else 1
    have hz_ne : z ≠ 0 := by
      intro h0
      have := congrFun h0 (Fin.last d)
      simp [z] at this
    have hz_ker : (simplexH0 A b)ᵀ *ᵥ z = 0 := by
      ext j
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [Matrix.transpose_apply, simplexH0_castSucc, simplexH0_last, z,
        Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl, mul_one, Pi.zero_apply]
      have hsum : ∑ a : Fin d, A j a * x₀ a = (A *ᵥ x₀) j := rfl
      rw [hsum, hAx0_eq j, add_neg_cancel]
    have hker_ne_zero : Module.finrank K (LinearMap.ker (simplexH0 A b)ᵀ.mulVecLin) ≠ 0 := by
      intro h0
      have hbot := Submodule.finrank_eq_zero.mp h0
      have hmem : z ∈ LinearMap.ker (simplexH0 A b)ᵀ.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact hz_ker
      rw [hbot] at hmem
      have hz0 : z = 0 := by simpa using hmem
      exact hz_ne hz0
    have hsum := LinearMap.finrank_range_add_finrank_ker (simplexH0 A b)ᵀ.mulVecLin
    have hH_rkT : (simplexH0 A b)ᵀ.rank = d + 1 := by
      rw [Matrix.rank_transpose]; exact hH_rk
    have hr' : Module.finrank K (LinearMap.range (simplexH0 A b)ᵀ.mulVecLin) = d + 1 := by
      simpa [Matrix.rank] using hH_rkT
    have hdom : Module.finrank K (Fin (d + 1) → K) = d + 1 := by simp
    omega
  · have hy0 : y = 0 := hbd y fun j => by simpa [hzero] using hrow_ineq j
    have hrow0 : ∀ col : Fin (d + 1), Q i col = 0 := by
      intro col
      refine Fin.lastCases ?_ (fun a => ?_) col
      · exact hzero
      · exact congrFun hy0 a
    have hdet0 : Q.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hrow0
    exact False.elim (IsUnit.ne_zero hQunit hdet0)
  · exact hpos

/-- **Repaired Theorem 3 Converse (Bounded Polytopes):** Given a `BoundedIntermediateSimplexInstance`
and a `RestrictedP1` solution `Q`, rescaling row `i` of `Q` by `(Q i (Fin.last d))⁻¹ > 0` produces
an intermediate `d`-simplex `T = conv(g)` with `S ⊆ T ⊆ P`. -/
theorem vavasis_theorem3_repaired_converse {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K)
    (hinst : BoundedIntermediateSimplexInstance A b pts)
    (hsol : HasP1Solution (simplexW0 pts) (simplexH0 A b)) :
    HasIntermediateSimplex A b pts := by
  rcases hsol with ⟨Q, hQunit, hWQ, hQH⟩
  have hpos : ∀ i : Fin (d + 1), 0 < Q i (Fin.last d) :=
    vavasis_theorem3_last_col_pos A b pts hinst Q hQunit hQH
  let s : Fin (d + 1) → K := fun i => (Q i (Fin.last d))⁻¹
  let sInv : Fin (d + 1) → K := fun i => Q i (Fin.last d)
  let Q' : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.diagonal s * Q
  have hD_mul : Matrix.diagonal s * Matrix.diagonal sInv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [s, sInv, inv_mul_cancel₀ (hpos i).ne']
    · simp [hij]
  have hD_det : IsUnit (Matrix.diagonal s).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hpos i).ne')
  have hQ'unit : IsUnit Q'.det := by
    rw [Matrix.det_mul]; exact hD_det.mul hQunit
  have hQ'inv : Q'⁻¹ = Q⁻¹ * Matrix.diagonal sInv := by
    have hmul : Q' * (Q⁻¹ * Matrix.diagonal sInv) = 1 := by
      calc
        Q' * (Q⁻¹ * Matrix.diagonal sInv)
            = Matrix.diagonal s * (Q * Q⁻¹) * Matrix.diagonal sInv := by
              change (Matrix.diagonal s * Q) * (Q⁻¹ * Matrix.diagonal sInv) = _
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal s * Matrix.diagonal sInv := by
              rw [Matrix.mul_nonsing_inv Q hQunit, Matrix.mul_one]
        _ = 1 := hD_mul
    calc
      Q'⁻¹ = Q'⁻¹ * (Q' * (Q⁻¹ * Matrix.diagonal sInv)) := by rw [hmul, Matrix.mul_one]
      _ = (Q'⁻¹ * Q') * (Q⁻¹ * Matrix.diagonal sInv) := by rw [← Matrix.mul_assoc]
      _ = Q⁻¹ * Matrix.diagonal sInv := by rw [Matrix.nonsing_inv_mul Q' hQ'unit, Matrix.one_mul]
  let g : Fin (d + 1) → Fin d → K := fun i a => Q' i a.castSucc
  have hQ'_eq_hom : Q' = homMatrix g := by
    ext i col
    refine Fin.lastCases ?_ (fun a => ?_) col
    · simp only [Q', homMatrix, simplexW0_last, Matrix.diagonal_mul, s]
      exact inv_mul_cancel₀ (hpos i).ne'
    · simp [g, homMatrix]
  have hind : AffineIndependent K g :=
    (affineIndependent_iff_isUnit_det_homMatrix g).mpr (hQ'_eq_hom ▸ hQ'unit)
  have hQ'H : EntrywiseNonneg (Q' * simplexH0 A b) := by
    have : Q' * simplexH0 A b = Matrix.diagonal s * (Q * simplexH0 A b) := Matrix.mul_assoc _ _ _
    rw [this]
    exact entrywiseNonneg_diagonal_mul (fun i => inv_nonneg.mpr (hpos i).le) hQH
  have hgP : ∀ i : Fin (d + 1), g i ∈ polyhedron A b := by
    rw [hQ'_eq_hom] at hQ'H
    exact (entrywiseNonneg_simplexW0_mul_simplexH0_iff g A b).mp hQ'H
  have hWQ' : EntrywiseNonneg (simplexW0 pts * Q'⁻¹) := by
    have : simplexW0 pts * Q'⁻¹ = (simplexW0 pts * Q⁻¹) * Matrix.diagonal sInv := by
      rw [hQ'inv, Matrix.mul_assoc]
    rw [this]
    exact entrywiseNonneg_mul_diagonal hWQ (fun i => (hpos i).le)
  have hcov : ∀ r : Fin m, pts r ∈ convexHull K (Set.range g) := by
    intro r
    rw [mem_convexHull_range_iff]
    let w : Fin (d + 1) → K := fun i => (simplexW0 pts * Q'⁻¹) r i
    have hmul : (simplexW0 pts * Q'⁻¹) * homMatrix g = simplexW0 pts := by
      rw [← hQ'_eq_hom, Matrix.mul_assoc, Matrix.nonsing_inv_mul Q' hQ'unit, Matrix.mul_one]
    refine ⟨w, fun i => hWQ' r i, ?_, ?_⟩
    · have hlast := congrFun (congrFun hmul r) (Fin.last d)
      rw [Matrix.mul_apply] at hlast
      simpa [w, homMatrix] using hlast
    · ext a
      have ha := congrFun (congrFun hmul r) a.castSucc
      rw [Matrix.mul_apply] at ha
      simpa [w, homMatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha
  exact ⟨g, hind, hgP, hcov⟩

/-- **Vavasis (2009) Repaired Theorem 3 (Master Equivalence for Bounded Polytopes):** For any
`BoundedIntermediateSimplexInstance A b pts`, `(simplexW0 pts, simplexH0 A b)` is a valid
`RestrictedP1Instance`, and `HasIntermediateSimplex A b pts` holds if and only if
`HasP1Solution (simplexW0 pts) (simplexH0 A b)` holds, if and only if
`HasExactNMF (simplexW0 pts * simplexH0 A b) (d + 1)` holds. -/
theorem vavasis_theorem3_repaired_iff {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K)
    (hinst : BoundedIntermediateSimplexInstance A b pts) :
    RestrictedP1Instance (simplexW0 pts) (simplexH0 A b) ∧
      (HasIntermediateSimplex A b pts ↔ HasP1Solution (simplexW0 pts) (simplexH0 A b)) ∧
      (HasIntermediateSimplex A b pts ↔
        HasExactNMF (simplexW0 pts * simplexH0 A b) (d + 1)) := by
  have hrest := intermediateSimplex_to_restrictedP1 A b pts hinst.1
  have hiff1 : HasIntermediateSimplex A b pts ↔ HasP1Solution (simplexW0 pts) (simplexH0 A b) :=
    ⟨vavasis_theorem3_forward A b pts, vavasis_theorem3_repaired_converse A b pts hinst⟩
  have hiff2 : HasExactNMF (simplexW0 pts * simplexH0 A b) (d + 1) ↔
      HasP1Solution (simplexW0 pts) (simplexH0 A b) :=
    (vavasis_theorem1_p1_iff_exactNMF _ _ hrest.1).2
  exact ⟨hrest, hiff1, hiff1.trans hiff2.symm⟩

/-- **Inverse Bijection (`RestrictedP1 → BoundedIntermediateSimplex`):** Any `RestrictedP1Instance`
`(W₀, H₀)` of rank `d + 1 ≥ 2` whose induced polyhedron is bounded (`IsBoundedPolyhedron`)
recovers a `BoundedIntermediateSimplexInstance (A, b, pts)` with `simplexW0 pts = W₀`,
`simplexH0 A b = H₀`, and `HasP1Solution W₀ H₀ ↔ HasIntermediateSimplex A b pts`. -/
theorem restrictedP1_to_boundedIntermediateSimplex {m n d : ℕ} (hd : 1 ≤ d)
    (W₀ : Matrix (Fin m) (Fin (d + 1)) K) (H₀ : Matrix (Fin (d + 1)) (Fin n) K)
    (hinst : RestrictedP1Instance W₀ H₀)
    (hbd : IsBoundedPolyhedron (fun j a => H₀ a.castSucc j)) :
    let A : Matrix (Fin n) (Fin d) K := fun j a => H₀ a.castSucc j
    let b : Fin n → K := fun j => -H₀ (Fin.last d) j
    let pts : Fin m → Fin d → K := fun r a => W₀ r a.castSucc
    BoundedIntermediateSimplexInstance A b pts ∧
      simplexW0 pts = W₀ ∧ simplexH0 A b = H₀ ∧
      (HasP1Solution W₀ H₀ ↔ HasIntermediateSimplex A b pts) := by
  dsimp only
  let A : Matrix (Fin n) (Fin d) K := fun j a => H₀ a.castSucc j
  let b : Fin n → K := fun j => -H₀ (Fin.last d) j
  let pts : Fin m → Fin d → K := fun r a => W₀ r a.castSucc
  have hW_eq : simplexW0 pts = W₀ := by
    ext r col
    refine Fin.lastCases ?_ (fun a => ?_) col
    · have h1 := hinst.2 (Nat.succ_pos d) r
      rw [simplexW0_last]
      exact h1.symm
    · simp [pts]
  have hH_eq : simplexH0 A b = H₀ := by
    ext row j
    refine Fin.lastCases ?_ (fun a => ?_) row
    · simp [simplexH0_last, b]
    · rw [simplexH0_castSucc]
  rcases hinst with ⟨⟨_, hWrk, hHrk, hnn⟩, _⟩
  have haug_rk : (augMatrix A b).rank = d + 1 := by
    rw [← simplexH0_rank_eq_augMatrix_rank, hH_eq]; exact hHrk
  have hpts_in : ∀ r : Fin m, pts r ∈ polyhedron A b :=
    (entrywiseNonneg_simplexW0_mul_simplexH0_iff pts A b).mp (by rwa [hW_eq, hH_eq])
  have hbis : BoundedIntermediateSimplexInstance A b pts :=
    ⟨⟨hd, haug_rk, hW_eq.symm ▸ hWrk, hpts_in⟩, hbd⟩
  have hiff := (vavasis_theorem3_repaired_iff A b pts hbis).2.1
  rw [hW_eq, hH_eq] at hiff
  exact ⟨hbis, hW_eq, hH_eq, hiff.symm⟩

end RepairedTheorem3

/-! ## Section 4: Lemma 1 (2-D Variable Gadget) and Planar Orientation Bridge -/

section Lemma1

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Constraint matrix for the unit square `[0, 1]²` in Vavasis Lemma 1. -/
def gadgetA (K : Type*) [Field K] : Matrix (Fin 4) (Fin 2) K :=
  !![1, 0; -1, 0; 0, 1; 0, -1]

/-- Right-hand side for the unit square `[0, 1]²` in Vavasis Lemma 1. -/
def gadgetb (K : Type*) [Field K] : Fin 4 → K := ![0, -1, 0, -1]

/-- The four target points `{(0, 1/2), (1, 1/2), (1/2, 1/4), (1/2, 3/4)}` of Vavasis Lemma 1. -/
def gadgetS (K : Type*) [Field K] : Fin 4 → Fin 2 → K :=
  ![![0, 1 / 2], ![1, 1 / 2], ![1 / 2, 1 / 4], ![1 / 2, 3 / 4]]

/-- The three vertices `{(0, 0), (0, 1), (1, 1/2)}` of triangle `T₀` in Vavasis Lemma 1. -/
def gadgetT0 (K : Type*) [Field K] : Fin 3 → Fin 2 → K :=
  ![![0, 0], ![0, 1], ![1, 1 / 2]]

/-- The three vertices `{(1, 0), (1, 1), (0, 1/2)}` of triangle `T₁` in Vavasis Lemma 1. -/
def gadgetT1 (K : Type*) [Field K] : Fin 3 → Fin 2 → K :=
  ![![1, 0], ![1, 1], ![0, 1 / 2]]

/-- Coordinate characterization of the unit square `polyhedron (gadgetA K) (gadgetb K)`. -/
theorem mem_gadgetP_iff (p : Fin 2 → K) :
    p ∈ polyhedron (gadgetA K) (gadgetb K) ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [gadgetA, gadgetb, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
    exact ⟨h0, by linarith, h2, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ j
    fin_cases j
    · simpa [gadgetA, gadgetb, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simp [gadgetA, gadgetb, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
    · simpa [gadgetA, gadgetb, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
    · simp [gadgetA, gadgetb, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith

/-- The Lemma 1 instance satisfies all side-constraints of `BoundedIntermediateSimplexInstance`. -/
theorem gadget_boundedIntermediateSimplexInstance :
    BoundedIntermediateSimplexInstance (gadgetA K) (gadgetb K) (gadgetS K) := by
  have haug_rk : (augMatrix (gadgetA K) (gadgetb K)).rank = 3 := by
    have hle : (augMatrix (gadgetA K) (gadgetb K)).rank ≤ 3 := by
      simpa using Matrix.rank_le_width (augMatrix (gadgetA K) (gadgetb K))
    let L : Matrix (Fin 3) (Fin 4) K := !![1, 0, 0, 0; 0, 0, 1, 0; -1, -1, 0, 0]
    have hLA : L * augMatrix (gadgetA K) (gadgetb K) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, augMatrix, gadgetA, gadgetb, Matrix.mul_apply, Fin.sum_univ_four]
    have hge : 3 ≤ (augMatrix (gadgetA K) (gadgetb K)).rank := by
      calc
        3 = (1 : Matrix (Fin 3) (Fin 3) K).rank := by simp
        _ = (L * augMatrix (gadgetA K) (gadgetb K)).rank := by rw [hLA]
        _ ≤ (augMatrix (gadgetA K) (gadgetb K)).rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle hge
  have hW_rk : (simplexW0 (gadgetS K)).rank = 3 := by
    have hle : (simplexW0 (gadgetS K)).rank ≤ 3 := by
      simpa using Matrix.rank_le_width (simplexW0 (gadgetS K))
    let L : Matrix (Fin 3) (Fin 4) K := !![-1, 1, 0, 0; 2, 2, -4, 0; 0, -1, 2, 0]
    have hLW : L * simplexW0 (gadgetS K) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, simplexW0, gadgetS, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    have hge : 3 ≤ (simplexW0 (gadgetS K)).rank := by
      calc
        3 = (1 : Matrix (Fin 3) (Fin 3) K).rank := by simp
        _ = (L * simplexW0 (gadgetS K)).rank := by rw [hLW]
        _ ≤ (simplexW0 (gadgetS K)).rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle hge
  have hpts : ∀ r : Fin 4, gadgetS K r ∈ polyhedron (gadgetA K) (gadgetb K) := by
    intro r
    rw [mem_gadgetP_iff]
    fin_cases r <;> simp [gadgetS] <;> norm_num
  have hbd : IsBoundedPolyhedron (gadgetA K) := by
    intro r hr
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
    simp [gadgetA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
    ext a
    fin_cases a
    · change r 0 = 0; linarith
    · change r 1 = 0; linarith
  exact ⟨⟨by omega, haug_rk, hW_rk, hpts⟩, hbd⟩

/-- `T₀ = conv{(0, 0), (0, 1), (1, 1/2)}` is a valid solution to Lemma 1. -/
theorem vavasis_lemma1_T0_solves :
    AffineIndependent K (gadgetT0 K) ∧
      (∀ i : Fin 3, gadgetT0 K i ∈ polyhedron (gadgetA K) (gadgetb K)) ∧
      (∀ r : Fin 4, gadgetS K r ∈ convexHull K (Set.range (gadgetT0 K))) := by
  have hdet : (homMatrix (gadgetT0 K)).det = -1 := by
    rw [Matrix.det_fin_three]; simp [homMatrix, simplexW0, gadgetT0]
  have hind : AffineIndependent K (gadgetT0 K) :=
    (affineIndependent_iff_isUnit_det_homMatrix _).mpr
      (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hP : ∀ i : Fin 3, gadgetT0 K i ∈ polyhedron (gadgetA K) (gadgetb K) := by
    intro i; rw [mem_gadgetP_iff]; fin_cases i <;> simp [gadgetT0]
    norm_num
  have hcov : ∀ r : Fin 4, gadgetS K r ∈ convexHull K (Set.range (gadgetT0 K)) := by
    intro r
    rw [mem_convexHull_range_iff]
    fin_cases r
    · refine ⟨![1 / 2, 1 / 2, 0], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_three]; ring
      · ext a; fin_cases a <;> simp [gadgetS, gadgetT0, Fin.sum_univ_three]
    · refine ⟨![0, 0, 1], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_three]
      · ext a; fin_cases a <;> simp [gadgetS, gadgetT0, Fin.sum_univ_three]
    · refine ⟨![1 / 2, 0, 1 / 2], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_three]; ring
      · ext a; fin_cases a <;> simp [gadgetS, gadgetT0, Fin.sum_univ_three]
        ring
    · refine ⟨![0, 1 / 2, 1 / 2], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_three]; ring
      · ext a; fin_cases a <;> simp [gadgetS, gadgetT0, Fin.sum_univ_three]
        ring
  exact ⟨hind, hP, hcov⟩

/-- `T₁ = conv{(1, 0), (1, 1), (0, 1/2)}` is a valid solution to Lemma 1. -/
theorem vavasis_lemma1_T1_solves :
    AffineIndependent K (gadgetT1 K) ∧
      (∀ i : Fin 3, gadgetT1 K i ∈ polyhedron (gadgetA K) (gadgetb K)) ∧
      (∀ r : Fin 4, gadgetS K r ∈ convexHull K (Set.range (gadgetT1 K))) := by
  have hdet : (homMatrix (gadgetT1 K)).det = 1 := by
    rw [Matrix.det_fin_three]; simp [homMatrix, simplexW0, gadgetT1]
  have hind : AffineIndependent K (gadgetT1 K) :=
    (affineIndependent_iff_isUnit_det_homMatrix _).mpr (by rw [hdet]; exact isUnit_one)
  have hP : ∀ i : Fin 3, gadgetT1 K i ∈ polyhedron (gadgetA K) (gadgetb K) := by
    intro i; rw [mem_gadgetP_iff]; fin_cases i <;> simp [gadgetT1]
    norm_num
  have hcov : ∀ r : Fin 4, gadgetS K r ∈ convexHull K (Set.range (gadgetT1 K)) := by
    intro r
    rw [mem_convexHull_range_iff]
    fin_cases r
    · refine ⟨![0, 0, 1], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_three]
      · ext a; fin_cases a <;> simp [gadgetS, gadgetT1, Fin.sum_univ_three]
    · refine ⟨![1 / 2, 1 / 2, 0], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_three]; ring
      · ext a; fin_cases a <;> simp [gadgetS, gadgetT1, Fin.sum_univ_three]
        norm_num
    · refine ⟨![1 / 2, 0, 1 / 2], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_three]; ring
      · ext a; fin_cases a <;> simp [gadgetS, gadgetT1, Fin.sum_univ_three]
        ring
    · refine ⟨![0, 1 / 2, 1 / 2], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_three]; ring
      · ext a; fin_cases a <;> simp [gadgetS, gadgetT1, Fin.sum_univ_three]
        ring
  exact ⟨hind, hP, hcov⟩

private theorem fin3_third_idx {K : Type*} [AddCommMonoid K] (a b : Fin 3) (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧
      (∀ i : Fin 3, i = a ∨ i = b ∨ i = c) ∧
      (∀ f : Fin 3 → K, f 0 + f 1 + f 2 = f a + f b + f c) := by
  match a, b with
  | 0, 0 => exact absurd rfl hab
  | 0, 1 => exact ⟨2, by decide, by decide, fun i => by fin_cases i <;> simp, fun f => rfl⟩
  | 0, 2 => exact ⟨1, by decide, by decide, fun i => by fin_cases i <;> simp, fun f => by ac_rfl⟩
  | 1, 0 => exact ⟨2, by decide, by decide, fun i => by fin_cases i <;> simp, fun f => by ac_rfl⟩
  | 1, 1 => exact absurd rfl hab
  | 1, 2 => exact ⟨0, by decide, by decide, fun i => by fin_cases i <;> simp, fun f => by ac_rfl⟩
  | 2, 0 => exact ⟨1, by decide, by decide, fun i => by fin_cases i <;> simp, fun f => by ac_rfl⟩
  | 2, 1 => exact ⟨0, by decide, by decide, fun i => by fin_cases i <;> simp, fun f => by ac_rfl⟩
  | 2, 2 => exact absurd rfl hab

private theorem set_triple_eq_perm {α : Type*} (x y z : α) :
    ({x, z, y} : Set α) = {x, y, z} ∧ ({y, z, x} : Set α) = {x, y, z} ∧
      ({z, x, y} : Set α) = {x, y, z} ∧ ({z, y, x} : Set α) = {x, y, z} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

private theorem lemma1_case_left_edge {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : Fin 3 → Fin 2 → K) (a b c : Fin 3)
    (hv : ∀ i : Fin 3, 0 ≤ v i 0 ∧ v i 0 ≤ 1 ∧ 0 ≤ v i 1 ∧ v i 1 ≤ 1)
    (ha0 : v a 0 = 0) (hb1 : v b 0 = 1) (hc0 : v c 0 = 0)
    (w1 w2 w3 : Fin 3 → K)
    (hw1_nn : ∀ i, 0 ≤ w1 i) (hw2_nn : ∀ i, 0 ≤ w2 i) (hw3_nn : ∀ i, 0 ≤ w3 i)
    (hsum_w1 : w1 a + w1 b + w1 c = 1) (hsum_w2 : w2 a + w2 b + w2 c = 1)
    (hsum_w3 : w3 a + w3 b + w3 c = 1)
    (hx_w1 : w1 a * v a 0 + w1 b * v b 0 + w1 c * v c 0 = 1)
    (hy_w1 : w1 a * v a 1 + w1 b * v b 1 + w1 c * v c 1 = 1 / 2)
    (hx_w2 : w2 a * v a 0 + w2 b * v b 0 + w2 c * v c 0 = 1 / 2)
    (hy_w2 : w2 a * v a 1 + w2 b * v b 1 + w2 c * v c 1 = 1 / 4)
    (hx_w3 : w3 a * v a 0 + w3 b * v b 0 + w3 c * v c 0 = 1 / 2)
    (hy_w3 : w3 a * v a 1 + w3 b * v b 1 + w3 c * v c 1 = 3 / 4) :
    v b = ![1, 1 / 2] ∧ ((v a = ![0, 0] ∧ v c = ![0, 1]) ∨ (v a = ![0, 1] ∧ v c = ![0, 0])) := by
  have hhalf_sq : (1 / 2 : K) * (1 / 2) = 1 / 4 := by norm_num
  have hw1a : w1 a = 0 := by
    have hwa := hw1_nn a; have hwc := hw1_nn c
    rw [ha0, hb1, hc0] at hx_w1; linarith
  have hw1c : w1 c = 0 := by
    have hwa := hw1_nn a; have hwc := hw1_nn c
    rw [ha0, hb1, hc0] at hx_w1; linarith
  have hw1b : w1 b = 1 := by rw [hw1a, hw1c] at hsum_w1; linarith
  have hvb1 : v b 1 = 1 / 2 := by rw [hw1a, hw1b, hw1c] at hy_w1; linarith
  have hw2b : w2 b = 1 / 2 := by rw [ha0, hb1, hc0] at hx_w2; linarith
  have hw3b : w3 b = 1 / 2 := by rw [ha0, hb1, hc0] at hx_w3; linarith
  have hzero_ac : w2 a * v a 1 + w2 c * v c 1 = 0 := by
    rw [hw2b, hvb1, hhalf_sq] at hy_w2; linarith
  have hwa_va := mul_nonneg (hw2_nn a) (hv a).2.2.1
  have hwc_vc := mul_nonneg (hw2_nn c) (hv c).2.2.1
  have h2a0 : w2 a * v a 1 = 0 := by linarith
  have h2c0 : w2 c * v c 1 = 0 := by linarith
  have hone_ac : w3 a * (1 - v a 1) + w3 c * (1 - v c 1) = 0 := by
    rw [hw3b, hvb1, hhalf_sq] at hy_w3; rw [hw3b] at hsum_w3; linarith
  have h3a_va := mul_nonneg (hw3_nn a) (sub_nonneg.mpr (hv a).2.2.2)
  have h3c_vc := mul_nonneg (hw3_nn c) (sub_nonneg.mpr (hv c).2.2.2)
  have h3a0 : w3 a * (1 - v a 1) = 0 := by linarith
  have h3c0 : w3 c * (1 - v c 1) = 0 := by linarith
  have hmin0 : v a 1 = 0 ∨ v c 1 = 0 := by
    by_cases h : w2 a = 0
    · have hwc_ne : w2 c ≠ 0 := by linarith
      exact Or.inr ((mul_eq_zero.mp h2c0).resolve_left hwc_ne)
    · exact Or.inl ((mul_eq_zero.mp h2a0).resolve_left h)
  have hmax1 : v a 1 = 1 ∨ v c 1 = 1 := by
    by_cases h : w3 a = 0
    · have hwc_ne : w3 c ≠ 0 := by linarith
      have := (mul_eq_zero.mp h3c0).resolve_left hwc_ne
      exact Or.inr (by linarith)
    · have := (mul_eq_zero.mp h3a0).resolve_left h
      exact Or.inl (by linarith)
  have hvb_eq : v b = ![1, 1 / 2] := by ext k; fin_cases k <;> [exact hb1; exact hvb1]
  refine ⟨hvb_eq, ?_⟩
  rcases hmin0 with hva0 | hvc0 <;> rcases hmax1 with hva1 | hvc1
  · linarith
  · exact Or.inl ⟨by ext k; fin_cases k <;> [exact ha0; exact hva0],
      by ext k; fin_cases k <;> [exact hc0; exact hvc1]⟩
  · exact Or.inr ⟨by ext k; fin_cases k <;> [exact ha0; exact hva1],
      by ext k; fin_cases k <;> [exact hc0; exact hvc0]⟩
  · linarith

private theorem lemma1_case_right_edge {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : Fin 3 → Fin 2 → K) (a b c : Fin 3)
    (hv : ∀ i : Fin 3, 0 ≤ v i 0 ∧ v i 0 ≤ 1 ∧ 0 ≤ v i 1 ∧ v i 1 ≤ 1)
    (ha0 : v a 0 = 0) (hb1 : v b 0 = 1) (hc1 : v c 0 = 1)
    (w0 w2 w3 : Fin 3 → K)
    (hw0_nn : ∀ i, 0 ≤ w0 i) (hw2_nn : ∀ i, 0 ≤ w2 i) (hw3_nn : ∀ i, 0 ≤ w3 i)
    (hsum_w0 : w0 a + w0 b + w0 c = 1) (hsum_w2 : w2 a + w2 b + w2 c = 1)
    (hsum_w3 : w3 a + w3 b + w3 c = 1)
    (hx_w0 : w0 a * v a 0 + w0 b * v b 0 + w0 c * v c 0 = 0)
    (hy_w0 : w0 a * v a 1 + w0 b * v b 1 + w0 c * v c 1 = 1 / 2)
    (hx_w2 : w2 a * v a 0 + w2 b * v b 0 + w2 c * v c 0 = 1 / 2)
    (hy_w2 : w2 a * v a 1 + w2 b * v b 1 + w2 c * v c 1 = 1 / 4)
    (hx_w3 : w3 a * v a 0 + w3 b * v b 0 + w3 c * v c 0 = 1 / 2)
    (hy_w3 : w3 a * v a 1 + w3 b * v b 1 + w3 c * v c 1 = 3 / 4) :
    v a = ![0, 1 / 2] ∧ ((v b = ![1, 0] ∧ v c = ![1, 1]) ∨ (v b = ![1, 1] ∧ v c = ![1, 0])) := by
  have hhalf_sq : (1 / 2 : K) * (1 / 2) = 1 / 4 := by norm_num
  have hw0b : w0 b = 0 := by
    have hwb := hw0_nn b; have hwc := hw0_nn c
    rw [ha0, hb1, hc1] at hx_w0; linarith
  have hw0c : w0 c = 0 := by
    have hwb := hw0_nn b; have hwc := hw0_nn c
    rw [ha0, hb1, hc1] at hx_w0; linarith
  have hw0a : w0 a = 1 := by rw [hw0b, hw0c] at hsum_w0; linarith
  have hva1 : v a 1 = 1 / 2 := by rw [hw0a, hw0b, hw0c] at hy_w0; linarith
  have hw2a : w2 a = 1 / 2 := by rw [ha0, hb1, hc1] at hx_w2; linarith
  have hw3a : w3 a = 1 / 2 := by rw [ha0, hb1, hc1] at hx_w3; linarith
  have hzero_bc : w2 b * v b 1 + w2 c * v c 1 = 0 := by
    rw [hw2a, hva1, hhalf_sq] at hy_w2; linarith
  have hwb_vb := mul_nonneg (hw2_nn b) (hv b).2.2.1
  have hwc_vc := mul_nonneg (hw2_nn c) (hv c).2.2.1
  have h2b0 : w2 b * v b 1 = 0 := by linarith
  have h2c0 : w2 c * v c 1 = 0 := by linarith
  have hone_bc : w3 b * (1 - v b 1) + w3 c * (1 - v c 1) = 0 := by
    rw [hw3a, hva1, hhalf_sq] at hy_w3; rw [hw3a] at hsum_w3; linarith
  have h3b_vb := mul_nonneg (hw3_nn b) (sub_nonneg.mpr (hv b).2.2.2)
  have h3c_vc := mul_nonneg (hw3_nn c) (sub_nonneg.mpr (hv c).2.2.2)
  have h3b0 : w3 b * (1 - v b 1) = 0 := by linarith
  have h3c0 : w3 c * (1 - v c 1) = 0 := by linarith
  have hmin0 : v b 1 = 0 ∨ v c 1 = 0 := by
    by_cases h : w2 b = 0
    · have hwc_ne : w2 c ≠ 0 := by linarith
      exact Or.inr ((mul_eq_zero.mp h2c0).resolve_left hwc_ne)
    · exact Or.inl ((mul_eq_zero.mp h2b0).resolve_left h)
  have hmax1 : v b 1 = 1 ∨ v c 1 = 1 := by
    by_cases h : w3 b = 0
    · have hwc_ne : w3 c ≠ 0 := by linarith
      have := (mul_eq_zero.mp h3c0).resolve_left hwc_ne
      exact Or.inr (by linarith)
    · have := (mul_eq_zero.mp h3b0).resolve_left h
      exact Or.inl (by linarith)
  have hva_eq : v a = ![0, 1 / 2] := by ext k; fin_cases k <;> [exact ha0; exact hva1]
  refine ⟨hva_eq, ?_⟩
  rcases hmin0 with hvb0 | hvc0 <;> rcases hmax1 with hvb1 | hvc1
  · linarith
  · exact Or.inl ⟨by ext k; fin_cases k <;> [exact hb1; exact hvb0],
      by ext k; fin_cases k <;> [exact hc1; exact hvc1]⟩
  · exact Or.inr ⟨by ext k; fin_cases k <;> [exact hb1; exact hvb1],
      by ext k; fin_cases k <;> [exact hc1; exact hvc0]⟩
  · linarith

private theorem lemma1_case_interior {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : Fin 3 → Fin 2 → K) (a b c : Fin 3)
    (hv : ∀ i : Fin 3, 0 ≤ v i 0 ∧ v i 0 ≤ 1 ∧ 0 ≤ v i 1 ∧ v i 1 ≤ 1)
    (ha0 : v a 0 = 0) (hb1 : v b 0 = 1) (hc0 : v c 0 ≠ 0) (hc1 : v c 0 ≠ 1)
    (w0 w1 w2 w3 : Fin 3 → K)
    (hw0_nn : ∀ i, 0 ≤ w0 i) (hw1_nn : ∀ i, 0 ≤ w1 i)
    (hw2_nn : ∀ i, 0 ≤ w2 i) (hw3_nn : ∀ i, 0 ≤ w3 i)
    (hsum_w0 : w0 a + w0 b + w0 c = 1) (hsum_w1 : w1 a + w1 b + w1 c = 1)
    (hsum_w2 : w2 a + w2 b + w2 c = 1) (hsum_w3 : w3 a + w3 b + w3 c = 1)
    (hx_w0 : w0 a * v a 0 + w0 b * v b 0 + w0 c * v c 0 = 0)
    (hy_w0 : w0 a * v a 1 + w0 b * v b 1 + w0 c * v c 1 = 1 / 2)
    (hx_w1 : w1 a * v a 0 + w1 b * v b 0 + w1 c * v c 0 = 1)
    (hy_w1 : w1 a * v a 1 + w1 b * v b 1 + w1 c * v c 1 = 1 / 2)
    (hy_w2 : w2 a * v a 1 + w2 b * v b 1 + w2 c * v c 1 = 1 / 4)
    (hy_w3 : w3 a * v a 1 + w3 b * v b 1 + w3 c * v c 1 = 3 / 4) : False := by
  have hvc_pos : 0 < v c 0 := lt_of_le_of_ne (hv c).1 (Ne.symm hc0)
  have hvc_lt1 : v c 0 < 1 := lt_of_le_of_ne (hv c).2.1 hc1
  have hw0b : w0 b = 0 := by
    have hwb := hw0_nn b; have hwc := mul_nonneg (hw0_nn c) (hv c).1
    rw [ha0, hb1] at hx_w0; linarith
  have hw0c : w0 c = 0 := by
    rw [ha0, hb1, hw0b] at hx_w0
    have hprod : w0 c * v c 0 = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hvc_pos.ne'
  have hw0a : w0 a = 1 := by rw [hw0b, hw0c] at hsum_w0; linarith
  have hva1 : v a 1 = 1 / 2 := by rw [hw0a, hw0b, hw0c] at hy_w0; linarith
  have hw1a : w1 a = 0 := by
    have hwa := hw1_nn a; have hwc := mul_nonneg (hw1_nn c) (sub_nonneg.mpr (hv c).2.1)
    rw [ha0, hb1] at hx_w1; linarith
  have hw1c : w1 c = 0 := by
    rw [ha0, hb1, hw1a] at hx_w1
    rw [hw1a] at hsum_w1
    have hprod : w1 c * (1 - v c 0) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right (sub_pos.mpr hvc_lt1).ne'
  have hw1b : w1 b = 1 := by rw [hw1a, hw1c] at hsum_w1; linarith
  have hvb1 : v b 1 = 1 / 2 := by rw [hw1a, hw1b, hw1c] at hy_w1; linarith
  have hlt_half : w2 c * (v c 1 - 1 / 2) = -(1 / 4) := by
    rw [hva1, hvb1] at hy_w2; linarith
  have hgt_half : w3 c * (v c 1 - 1 / 2) = 1 / 4 := by
    rw [hva1, hvb1] at hy_w3; linarith
  have hvc_lt : v c 1 < 1 / 2 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ w2 c * (v c 1 - 1 / 2) := mul_nonneg (hw2_nn c) (sub_nonneg.mpr hge)
    linarith
  have hvc_gt : 1 / 2 < v c 1 := by
    by_contra hle
    push Not at hle
    have : w3 c * (v c 1 - 1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw3_nn c) (by linarith)
    linarith
  linarith

/-- **Vavasis (2009) Lemma 1 (Pure Ordered-Field Uniqueness):** Any three points `v : Fin 3 → K²`
in `[0, 1]²` whose convex hull covers `{(0, 1/2), (1, 1/2), (1/2, 1/4), (1/2, 3/4)}` must have
vertex set equal to either `T₀ = {(0, 0), (0, 1), (1, 1/2)}` or
`T₁ = {(1, 0), (1, 1), (0, 1/2)}`. -/
theorem vavasis_lemma1_unique (v : Fin 3 → Fin 2 → K)
    (hvP : ∀ i : Fin 3, v i ∈ polyhedron (gadgetA K) (gadgetb K))
    (hcov : ∀ r : Fin 4, gadgetS K r ∈ convexHull K (Set.range v)) :
    Set.range v = Set.range (gadgetT0 K) ∨ Set.range v = Set.range (gadgetT1 K) := by
  have hv : ∀ i : Fin 3, 0 ≤ v i 0 ∧ v i 0 ≤ 1 ∧ 0 ≤ v i 1 ∧ v i 1 ≤ 1 :=
    fun i => (mem_gadgetP_iff (v i)).mp (hvP i)
  have extract (r : Fin 4) : ∃ w : Fin 3 → K,
      (∀ i, 0 ≤ w i) ∧ (w 0 + w 1 + w 2 = 1) ∧
      (w 0 * v 0 0 + w 1 * v 1 0 + w 2 * v 2 0 = gadgetS K r 0) ∧
      (w 0 * v 0 1 + w 1 * v 1 1 + w 2 * v 2 1 = gadgetS K r 1) := by
    obtain ⟨w, hw0, hw1, hweq⟩ := mem_convexHull_range_iff.mp (hcov r)
    refine ⟨w, hw0, by simpa [Fin.sum_univ_three] using hw1, ?_, ?_⟩
    · have := congrFun hweq 0
      simpa [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    · have := congrFun hweq 1
      simpa [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  obtain ⟨w0, hw0_nn, hw0_sum, hw0_x, hw0_y⟩ := extract 0
  obtain ⟨w1, hw1_nn, hw1_sum, hw1_x, hw1_y⟩ := extract 1
  obtain ⟨w2, hw2_nn, hw2_sum, hw2_x, hw2_y⟩ := extract 2
  obtain ⟨w3, hw3_nn, hw3_sum, hw3_x, hw3_y⟩ := extract 3
  simp only [gadgetS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at hw0_x hw0_y hw1_x hw1_y hw2_x hw2_y hw3_x hw3_y
  have left_edge_zero : ∀ i : Fin 3, 0 < w0 i → v i 0 = 0 := by
    intro i hi
    have h0 := mul_nonneg (hw0_nn 0) (hv 0).1
    have h1 := mul_nonneg (hw0_nn 1) (hv 1).1
    have h2 := mul_nonneg (hw0_nn 2) (hv 2).1
    have hprod : w0 i * v i 0 = 0 := by
      fin_cases i
      · change w0 0 * v 0 0 = 0; linarith
      · change w0 1 * v 1 0 = 0; linarith
      · change w0 2 * v 2 0 = 0; linarith
    exact (mul_eq_zero.mp hprod).resolve_left hi.ne'
  have right_edge_one : ∀ i : Fin 3, 0 < w1 i → v i 0 = 1 := by
    intro i hi
    have h0 := mul_nonneg (hw1_nn 0) (sub_nonneg.mpr (hv 0).2.1)
    have h1 := mul_nonneg (hw1_nn 1) (sub_nonneg.mpr (hv 1).2.1)
    have h2 := mul_nonneg (hw1_nn 2) (sub_nonneg.mpr (hv 2).2.1)
    have hsum' : w1 0 * (1 - v 0 0) + w1 1 * (1 - v 1 0) + w1 2 * (1 - v 2 0) = 0 := by linarith
    have hprod : w1 i * (1 - v i 0) = 0 := by
      fin_cases i
      · change w1 0 * (1 - v 0 0) = 0; linarith
      · change w1 1 * (1 - v 1 0) = 0; linarith
      · change w1 2 * (1 - v 2 0) = 0; linarith
    have hsub := (mul_eq_zero.mp hprod).resolve_left hi.ne'
    linarith
  have hex0 : ∃ a : Fin 3, v a 0 = 0 := by
    by_cases h0 : 0 < w0 0
    · exact ⟨0, left_edge_zero 0 h0⟩
    · by_cases h1 : 0 < w0 1
      · exact ⟨1, left_edge_zero 1 h1⟩
      · have h2 : 0 < w0 2 := by have := hw0_nn 0; have := hw0_nn 1; linarith
        exact ⟨2, left_edge_zero 2 h2⟩
  have hex1 : ∃ b : Fin 3, v b 0 = 1 := by
    by_cases h0 : 0 < w1 0
    · exact ⟨0, right_edge_one 0 h0⟩
    · by_cases h1 : 0 < w1 1
      · exact ⟨1, right_edge_one 1 h1⟩
      · have h2 : 0 < w1 2 := by have := hw1_nn 0; have := hw1_nn 1; linarith
        exact ⟨2, right_edge_one 2 h2⟩
  obtain ⟨a, ha0⟩ := hex0
  obtain ⟨b, hb1⟩ := hex1
  have hab : a ≠ b := by intro h; subst h; linarith
  obtain ⟨c, _, _, hall_idx, hperm⟩ := fin3_third_idx (K := K) a b hab
  have hsum_w0 : w0 a + w0 b + w0 c = 1 := by rw [← hperm w0]; exact hw0_sum
  have hsum_w1 : w1 a + w1 b + w1 c = 1 := by rw [← hperm w1]; exact hw1_sum
  have hsum_w2 : w2 a + w2 b + w2 c = 1 := by rw [← hperm w2]; exact hw2_sum
  have hsum_w3 : w3 a + w3 b + w3 c = 1 := by rw [← hperm w3]; exact hw3_sum
  have hx_w0 : w0 a * v a 0 + w0 b * v b 0 + w0 c * v c 0 = 0 := by
    rw [← hperm fun i => w0 i * v i 0]; exact hw0_x
  have hy_w0 : w0 a * v a 1 + w0 b * v b 1 + w0 c * v c 1 = 1 / 2 := by
    rw [← hperm fun i => w0 i * v i 1]; exact hw0_y
  have hx_w1 : w1 a * v a 0 + w1 b * v b 0 + w1 c * v c 0 = 1 := by
    rw [← hperm fun i => w1 i * v i 0]; exact hw1_x
  have hy_w1 : w1 a * v a 1 + w1 b * v b 1 + w1 c * v c 1 = 1 / 2 := by
    rw [← hperm fun i => w1 i * v i 1]; exact hw1_y
  have hx_w2 : w2 a * v a 0 + w2 b * v b 0 + w2 c * v c 0 = 1 / 2 := by
    rw [← hperm fun i => w2 i * v i 0]; exact hw2_x
  have hy_w2 : w2 a * v a 1 + w2 b * v b 1 + w2 c * v c 1 = 1 / 4 := by
    rw [← hperm fun i => w2 i * v i 1]; exact hw2_y
  have hx_w3 : w3 a * v a 0 + w3 b * v b 0 + w3 c * v c 0 = 1 / 2 := by
    rw [← hperm fun i => w3 i * v i 0]; exact hw3_x
  have hy_w3 : w3 a * v a 1 + w3 b * v b 1 + w3 c * v c 1 = 3 / 4 := by
    rw [← hperm fun i => w3 i * v i 1]; exact hw3_y
  have range_eq_of_triple (pA pB pC : Fin 2 → K) (T : Fin 3 → Fin 2 → K)
      (hva : v a = pA) (hvb : v b = pB) (hvc : v c = pC)
      (hT : Set.range T = {pA, pB, pC}) : Set.range v = Set.range T := by
    rw [hT]
    ext q
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases hall_idx i with rfl | rfl | rfl
      · exact Or.inl hva
      · exact Or.inr (Or.inl hvb)
      · exact Or.inr (Or.inr hvc)
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, hva⟩
      · exact ⟨b, hvb⟩
      · exact ⟨c, hvc⟩
  have hT0_range : Set.range (gadgetT0 K) = {(![0, 0] : Fin 2 → K), ![0, 1], ![1, 1 / 2]} := by
    ext q; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [gadgetT0]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hT1_range : Set.range (gadgetT1 K) = {(![1, 0] : Fin 2 → K), ![1, 1], ![0, 1 / 2]} := by
    ext q; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [gadgetT1]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  by_cases hc0 : v c 0 = 0
  · left
    obtain ⟨hvb_eq, hcases⟩ := lemma1_case_left_edge v a b c hv ha0 hb1 hc0 w1 w2 w3
      hw1_nn hw2_nn hw3_nn hsum_w1 hsum_w2 hsum_w3 hx_w1 hy_w1 hx_w2 hy_w2 hx_w3 hy_w3
    rcases hcases with ⟨hva_eq, hvc_eq⟩ | ⟨hva_eq, hvc_eq⟩
    · exact range_eq_of_triple ![0, 0] ![1, 1 / 2] ![0, 1] (gadgetT0 K) hva_eq hvb_eq hvc_eq
        (hT0_range.trans (set_triple_eq_perm (![0, 0] : Fin 2 → K) ![0, 1] ![1, 1 / 2]).1.symm)
    · exact range_eq_of_triple ![0, 1] ![1, 1 / 2] ![0, 0] (gadgetT0 K) hva_eq hvb_eq hvc_eq
        (hT0_range.trans (set_triple_eq_perm (![0, 0] : Fin 2 → K) ![0, 1] ![1, 1 / 2]).2.1.symm)
  · by_cases hc1 : v c 0 = 1
    · right
      obtain ⟨hva_eq, hcases⟩ := lemma1_case_right_edge v a b c hv ha0 hb1 hc1 w0 w2 w3
        hw0_nn hw2_nn hw3_nn hsum_w0 hsum_w2 hsum_w3 hx_w0 hy_w0 hx_w2 hy_w2 hx_w3 hy_w3
      rcases hcases with ⟨hvb_eq, hvc_eq⟩ | ⟨hvb_eq, hvc_eq⟩
      · exact range_eq_of_triple ![0, 1 / 2] ![1, 0] ![1, 1] (gadgetT1 K) hva_eq hvb_eq hvc_eq
          (hT1_range.trans (set_triple_eq_perm (![1, 0] : Fin 2 → K) ![1, 1] ![0, 1 / 2]).2.2.1.symm)
      · exact range_eq_of_triple ![0, 1 / 2] ![1, 1] ![1, 0] (gadgetT1 K) hva_eq hvb_eq hvc_eq
          (hT1_range.trans (set_triple_eq_perm (![1, 0] : Fin 2 → K) ![1, 1] ![0, 1 / 2]).2.2.2.symm)
    · exact False.elim (lemma1_case_interior v a b c hv ha0 hb1 hc0 hc1 w0 w1 w2 w3
        hw0_nn hw1_nn hw2_nn hw3_nn hsum_w0 hsum_w1 hsum_w2 hsum_w3
        hx_w0 hy_w0 hx_w1 hy_w1 hy_w2 hy_w3)

/-- Clockwise vertex array for `T₀` in `ℝ × ℝ`, aligned with `KS86Chan96OutputSensitiveHullCore`. -/
noncomputable def gadgetT0Arr : Array (ℝ × ℝ) := #[(0, 0), (0, 1), (1, 1 / 2)]

/-- Clockwise vertex array for `T₁` in `ℝ × ℝ`, aligned with `KS86Chan96OutputSensitiveHullCore`. -/
noncomputable def gadgetT1Arr : Array (ℝ × ℝ) := #[(1, 0), (0, 1 / 2), (1, 1)]

/-- `gadgetT0Arr` has nonnegative clockwise `KS86Chan96OutputSensitiveHullCore.direction` on all
four Lemma 1 target points and all its own vertices, and covers all four target points in
`KS86Chan96OutputSensitiveHullCore.carrier gadgetT0Arr`. -/
theorem gadgetT0Arr_ks86_bridge :
    (∀ i j : Fin gadgetT0Arr.size,
      0 ≤ PNP.KS86Chan96OutputSensitiveHullCore.direction
        gadgetT0Arr[i] gadgetT0Arr[PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext i]
        gadgetT0Arr[j]) ∧
    (∀ r : Fin 4, ∀ i : Fin gadgetT0Arr.size,
      0 ≤ PNP.KS86Chan96OutputSensitiveHullCore.direction
        gadgetT0Arr[i] gadgetT0Arr[PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext i]
        (gadgetS ℝ r 0, gadgetS ℝ r 1)) ∧
    (∀ r : Fin 4,
      (gadgetS ℝ r 0, gadgetS ℝ r 1) ∈
        PNP.KS86Chan96OutputSensitiveHullCore.carrier gadgetT0Arr) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [gadgetT0Arr, PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext,
        PNP.KS86Chan96OutputSensitiveHullCore.direction_apply]
  · intro r i
    fin_cases r <;> fin_cases i <;>
      simp [gadgetT0Arr, gadgetS, PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext,
        PNP.KS86Chan96OutputSensitiveHullCore.direction_apply] <;> norm_num
  · intro r
    let toProd : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (p 0, p 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmem := (vavasis_lemma1_T0_solves (K := ℝ)).2.2 r
    have hmap := LinearMap.image_convexHull toProd (Set.range (gadgetT0 ℝ))
    have himg : toProd (gadgetS ℝ r) ∈ convexHull ℝ (toProd '' Set.range (gadgetT0 ℝ)) := by
      rw [← hmap]; exact ⟨gadgetS ℝ r, hmem, rfl⟩
    refine convexHull_mono ?_ himg
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact ⟨⟨0, by decide⟩, by simp [toProd, gadgetT0, gadgetT0Arr]⟩
    · exact ⟨⟨1, by decide⟩, by simp [toProd, gadgetT0, gadgetT0Arr]⟩
    · exact ⟨⟨2, by decide⟩, by simp [toProd, gadgetT0, gadgetT0Arr]⟩

/-- `gadgetT1Arr` has nonnegative clockwise `KS86Chan96OutputSensitiveHullCore.direction` on all
four Lemma 1 target points and all its own vertices, and covers all four target points in
`KS86Chan96OutputSensitiveHullCore.carrier gadgetT1Arr`. -/
theorem gadgetT1Arr_ks86_bridge :
    (∀ i j : Fin gadgetT1Arr.size,
      0 ≤ PNP.KS86Chan96OutputSensitiveHullCore.direction
        gadgetT1Arr[i] gadgetT1Arr[PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext i]
        gadgetT1Arr[j]) ∧
    (∀ r : Fin 4, ∀ i : Fin gadgetT1Arr.size,
      0 ≤ PNP.KS86Chan96OutputSensitiveHullCore.direction
        gadgetT1Arr[i] gadgetT1Arr[PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext i]
        (gadgetS ℝ r 0, gadgetS ℝ r 1)) ∧
    (∀ r : Fin 4,
      (gadgetS ℝ r 0, gadgetS ℝ r 1) ∈
        PNP.KS86Chan96OutputSensitiveHullCore.carrier gadgetT1Arr) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [gadgetT1Arr, PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext,
        PNP.KS86Chan96OutputSensitiveHullCore.direction_apply]
  · intro r i
    fin_cases r <;> fin_cases i <;>
      simp [gadgetT1Arr, gadgetS, PNP.KS86Chan96OutputSensitiveHullCore.cyclicNext,
        PNP.KS86Chan96OutputSensitiveHullCore.direction_apply] <;> norm_num
  · intro r
    let toProd : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (p 0, p 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmem := (vavasis_lemma1_T1_solves (K := ℝ)).2.2 r
    have hmap := LinearMap.image_convexHull toProd (Set.range (gadgetT1 ℝ))
    have himg : toProd (gadgetS ℝ r) ∈ convexHull ℝ (toProd '' Set.range (gadgetT1 ℝ)) := by
      rw [← hmap]; exact ⟨gadgetS ℝ r, hmem, rfl⟩
    refine convexHull_mono ?_ himg
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact ⟨⟨0, by decide⟩, by simp [toProd, gadgetT1, gadgetT1Arr]⟩
    · exact ⟨⟨2, by decide⟩, by simp [toProd, gadgetT1, gadgetT1Arr]⟩
    · exact ⟨⟨1, by decide⟩, by simp [toProd, gadgetT1, gadgetT1Arr]⟩

end Lemma1

/-! ## Section 5: Theorem 5 Projected LP Characterization -/

section Theorem5

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Feasibility predicate for positioning the last vertex `vLast` of a `d`-simplex given fixed
vertices `v : Fin d → Fin d → K`: `vLast ∈ P` and `S ⊆ conv(v₀, ..., v_{d-1}, vLast)`. -/
def LastVertexFeasible {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K)
    (v : Fin d → Fin d → K) (vLast : Fin d → K) : Prop :=
  vLast ∈ polyhedron A b ∧ ∀ r : Fin m, pts r ∈ convexHull K (Set.range (snocVec v vLast))

/-- Whenever `pts` has full affine rank `(simplexW0 pts).rank = d + 1` and all fixed vertices
`v j` lie in `P`, any `LastVertexFeasible` point `vLast` completes `v` to a genuine intermediate
`d`-simplex (affinely independent vertices with `S ⊆ T ⊆ P`). -/
theorem lastVertexFeasible_implies_simplex {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K)
    (v : Fin d → Fin d → K) (vLast : Fin d → K)
    (hrk : (simplexW0 pts).rank = d + 1)
    (hvP : ∀ j : Fin d, v j ∈ polyhedron A b)
    (hfeas : LastVertexFeasible A b pts v vLast) :
    AffineIndependent K (snocVec v vLast) ∧
      (∀ i : Fin (d + 1), snocVec v vLast i ∈ polyhedron A b) ∧
      (∀ r : Fin m, pts r ∈ convexHull K (Set.range (snocVec v vLast))) := by
  refine ⟨affineIndependent_of_covers_fullRank pts (snocVec v vLast) hrk hfeas.2, ?_, hfeas.2⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hfeas.1
  · simpa using hvP j

/-- **Vavasis (2009) Theorem 5 (Projected Extended-Formulation Linear System over any ordered field
`K`):** Given `v : Fin d → K^d` with `v j ∈ P`, a candidate final vertex `vLast` is feasible if
and only if `vLast ∈ P` and, for every active point `pts r ∉ conv(v)` (imposing `0` constraints
for points already in `conv(v)`), there exist nonnegative multipliers `α : Fin d → K` and
`αstar : K` (automatically `1 ≤ αstar`) satisfying the `d + 1` linear equalities
`∑ j, α j + 1 = αstar` and `∑ j, α j • v j + vLast = αstar • pts r`. -/
theorem vavasis_theorem5_projected_lp {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) K) (b : Fin n → K) (pts : Fin m → Fin d → K)
    (v : Fin d → Fin d → K) (vLast : Fin d → K) :
    LastVertexFeasible A b pts v vLast ↔
      vLast ∈ polyhedron A b ∧
        ∀ r : Fin m, pts r ∉ convexHull K (Set.range v) →
          ∃ (α : Fin d → K) (αstar : K),
            (∀ j : Fin d, 0 ≤ α j) ∧ 1 ≤ αstar ∧
            (∑ j : Fin d, α j + 1 = αstar) ∧
            (∑ j : Fin d, α j • v j + vLast = αstar • pts r) := by
  constructor
  · rintro ⟨hvLastP, hcov⟩
    refine ⟨hvLastP, fun r hrnot => ?_⟩
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := mem_convexHull_range_iff.mp (hcov r)
    rw [Fin.sum_univ_castSucc] at hw_sum hw_eq
    simp only [snocVec_castSucc, snocVec_last] at hw_eq
    have hlast_pos : 0 < w (Fin.last d) := by
      refine lt_of_le_of_ne (hw_nn (Fin.last d)) ?_
      intro h0
      apply hrnot
      rw [mem_convexHull_range_iff]
      refine ⟨fun j => w j.castSucc, fun j => hw_nn j.castSucc, ?_, ?_⟩
      · simpa [← h0] using hw_sum
      · simpa [← h0] using hw_eq
    let α : Fin d → K := fun j => w j.castSucc / w (Fin.last d)
    let αstar : K := (w (Fin.last d))⁻¹
    have hα_nn : ∀ j : Fin d, 0 ≤ α j := fun j => div_nonneg (hw_nn j.castSucc) hlast_pos.le
    have hα_sum : ∑ j : Fin d, α j + 1 = αstar := by
      have hdiv : ∑ j : Fin d, w j.castSucc / w (Fin.last d) =
          (∑ j : Fin d, w j.castSucc) / w (Fin.last d) := (Finset.sum_div _ _ _).symm
      rw [hdiv]
      change (∑ j : Fin d, w j.castSucc) / w (Fin.last d) + 1 = (w (Fin.last d))⁻¹
      have hne : w (Fin.last d) ≠ 0 := hlast_pos.ne'
      field_simp [hne]
      linarith
    have hαstar_ge1 : 1 ≤ αstar := by
      have : 0 ≤ ∑ j : Fin d, α j := Finset.sum_nonneg fun j _ => hα_nn j
      linarith
    have hα_vec : ∑ j : Fin d, α j • v j + vLast = αstar • pts r := by
      ext a
      have ha := congrFun hw_eq a
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
      have hne : w (Fin.last d) ≠ 0 := hlast_pos.ne'
      have hdiv : ∑ j : Fin d, w j.castSucc / w (Fin.last d) * v j a =
          (∑ j : Fin d, w j.castSucc * v j a) / w (Fin.last d) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hne]
      change (∑ j : Fin d, w j.castSucc / w (Fin.last d) * v j a) + vLast a =
        (w (Fin.last d))⁻¹ * pts r a
      rw [hdiv]
      field_simp [hne]
      linarith
    exact ⟨α, αstar, hα_nn, hαstar_ge1, hα_sum, hα_vec⟩
  · rintro ⟨hvLastP, hact⟩
    refine ⟨hvLastP, fun r => ?_⟩
    by_cases hmem : pts r ∈ convexHull K (Set.range v)
    · refine convexHull_mono ?_ hmem
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, by simp⟩
    · obtain ⟨α, αstar, hα_nn, hαstar_ge1, hα_sum, hα_vec⟩ := hact r hmem
      have hαstar_pos : 0 < αstar := lt_of_lt_of_le zero_lt_one hαstar_ge1
      rw [mem_convexHull_range_iff]
      let w : Fin (d + 1) → K := fun i => if h : i.val < d then α ⟨i.val, h⟩ / αstar else αstar⁻¹
      refine ⟨w, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i.val < d
        · simp [w, h, div_nonneg (hα_nn ⟨i.val, h⟩) hαstar_pos.le]
        · simp [w, h, inv_nonneg.mpr hαstar_pos.le]
      · rw [Fin.sum_univ_castSucc]
        have hw_c : ∀ j : Fin d, w j.castSucc = α j / αstar := fun j => by simp [w, j.isLt]
        have hw_l : w (Fin.last d) = αstar⁻¹ := by simp [w]
        simp only [hw_c, hw_l]
        rw [← Finset.sum_div]
        have hne : αstar ≠ 0 := hαstar_pos.ne'
        field_simp [hne]
        exact hα_sum
      · ext a
        rw [Fin.sum_univ_castSucc]
        have hw_c : ∀ j : Fin d, w j.castSucc = α j / αstar := fun j => by simp [w, j.isLt]
        have hw_l : w (Fin.last d) = αstar⁻¹ := by simp [w]
        have ha := congrFun hα_vec a
        simp only [hw_c, hw_l, snocVec_castSucc, snocVec_last, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at ha ⊢
        have hne : αstar ≠ 0 := hαstar_pos.ne'
        have hdiv : ∑ j : Fin d, α j / αstar * v j a =
            (∑ j : Fin d, α j * v j a) / αstar := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hne]
        rw [hdiv]
        field_simp [hne]
        linarith

/-- Finset of active point indices `r : Fin m` NOT already in `convexHull ℚ (Set.range v)`. -/
noncomputable def theorem5ActiveFinset {m d : ℕ}
    (pts : Fin m → Fin d → ℚ) (v : Fin d → Fin d → ℚ) : Finset (Fin m) :=
  letI := Classical.decPred fun r : Fin m => pts r ∉ convexHull ℚ (Set.range v)
  Finset.univ.filter fun r : Fin m => pts r ∉ convexHull ℚ (Set.range v)

/-- Membership characterization for `theorem5ActiveFinset`. -/
theorem mem_theorem5ActiveFinset_iff {m d : ℕ}
    (pts : Fin m → Fin d → ℚ) (v : Fin d → Fin d → ℚ) (r : Fin m) :
    r ∈ theorem5ActiveFinset pts v ↔ pts r ∉ convexHull ℚ (Set.range v) := by
  classical
  simp [theorem5ActiveFinset]

/-- Order-preserving index of active points in Theorem 5. -/
noncomputable def theorem5ActiveEquiv {m d : ℕ}
    (pts : Fin m → Fin d → ℚ) (v : Fin d → Fin d → ℚ) :
    Fin (theorem5ActiveFinset pts v).card ≃ {r : Fin m // r ∈ theorem5ActiveFinset pts v} :=
  (theorem5ActiveFinset pts v).equivFin.symm

/-- Index bound helper for extended-formulation coordinates `d + idx * (d + 1) + off`. -/
theorem extCoord_lt {d mAct idx off : ℕ} (hidx : idx < mAct) (hoff : off ≤ d) :
    d + idx * (d + 1) + off < d + mAct * (d + 1) := by
  have hmul : (idx + 1) * (d + 1) ≤ mAct * (d + 1) := Nat.mul_le_mul_right (d + 1) hidx
  have hexp : idx * (d + 1) + (d + 1) = (idx + 1) * (d + 1) := by ring
  omega

/-- Extended-formulation polyhedron in `(vLast, α, αstar) ∈ ℚ^{d + m_act * (d + 1)}` for Theorem 5
over `ℚ`, with at most `m * (d + 1)` equalities and `n + m * (d + 1)` inequalities. -/
noncomputable def theorem5ExtPolyhedron {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℚ) (b : Fin n → ℚ) (pts : Fin m → Fin d → ℚ)
    (v : Fin d → Fin d → ℚ) :
    Set (Fin (d + (theorem5ActiveFinset pts v).card * (d + 1)) → ℚ) :=
  let mAct := (theorem5ActiveFinset pts v).card
  {z | (fun a : Fin d => z ⟨a.val, by omega⟩) ∈ polyhedron A b ∧
    (∀ (idx : Fin mAct) (j : Fin d), 0 ≤ z ⟨d + idx.val * (d + 1) + j.val,
      extCoord_lt idx.isLt (Nat.le_of_lt j.isLt)⟩) ∧
    (∀ idx : Fin mAct, 0 ≤ z ⟨d + idx.val * (d + 1) + d, extCoord_lt idx.isLt (le_refl d)⟩) ∧
    (∀ idx : Fin mAct,
      (∑ j : Fin d, z ⟨d + idx.val * (d + 1) + j.val,
        extCoord_lt idx.isLt (Nat.le_of_lt j.isLt)⟩) + 1 =
        z ⟨d + idx.val * (d + 1) + d, extCoord_lt idx.isLt (le_refl d)⟩) ∧
    (∀ idx : Fin mAct,
      (∑ j : Fin d, z ⟨d + idx.val * (d + 1) + j.val,
        extCoord_lt idx.isLt (Nat.le_of_lt j.isLt)⟩ • v j) +
        (fun a : Fin d => z ⟨a.val, by omega⟩) =
        z ⟨d + idx.val * (d + 1) + d, extCoord_lt idx.isLt (le_refl d)⟩ •
          pts (theorem5ActiveEquiv pts v idx).val)}

/-- **Vavasis (2009) Theorem 5 Rational Polyhedron & Projection Theorem:** Over `ℚ`, the extended
formulation `theorem5ExtPolyhedron A b pts v` is a `RationalPolyhedronBitSizeCore.IsRationalPolyhedron`
with `m_act * (d + 1) ≤ m * (d + 1)` linear equalities and `n + m_act * (d + 1) ≤ n + m * (d + 1)`
linear inequalities, and its coordinate projection onto the first `d` coordinates equals the exact
feasible set `{vLast | LastVertexFeasible A b pts v vLast}`. -/
theorem vavasis_theorem5_rational_polyhedron_projection {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℚ) (b : Fin n → ℚ) (pts : Fin m → Fin d → ℚ)
    (v : Fin d → Fin d → ℚ) :
    let mAct := (theorem5ActiveFinset pts v).card
    mAct * (d + 1) ≤ m * (d + 1) ∧
    n + mAct * (d + 1) ≤ n + m * (d + 1) ∧
    PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron (theorem5ExtPolyhedron A b pts v) ∧
    {vLast : Fin d → ℚ | LastVertexFeasible A b pts v vLast} =
      (fun (z : Fin (d + mAct * (d + 1)) → ℚ) (a : Fin d) => z ⟨a.val, by omega⟩) ''
        theorem5ExtPolyhedron A b pts v := by
  dsimp only
  set mAct := (theorem5ActiveFinset pts v).card
  have hmAct_le : mAct ≤ m := by
    calc
      mAct ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  refine ⟨Nat.mul_le_mul_right (d + 1) hmAct_le,
    Nat.add_le_add_left (Nat.mul_le_mul_right (d + 1) hmAct_le) n, ?_, ?_⟩
  · let N := d + mAct * (d + 1)
    let vIdx (a : Fin d) : Fin N := ⟨a.val, by omega⟩
    let aIdx (idx : Fin mAct) (j : Fin d) : Fin N :=
      ⟨d + idx.val * (d + 1) + j.val, extCoord_lt idx.isLt (Nat.le_of_lt j.isLt)⟩
    let sIdx (idx : Fin mAct) : Fin N :=
      ⟨d + idx.val * (d + 1) + d, extCoord_lt idx.isLt (le_refl d)⟩
    let R := n + mAct * (d + 1) + 2 * (mAct * (d + 1))
    let RowType :=
      Fin n ⊕ (Fin mAct × Fin (d + 1)) ⊕ (Bool × Fin mAct × Fin (d + 1))
    have hcard : Fintype.card RowType = R := by
      simp [RowType, R]; ring
    let eRow : Fin R ≃ RowType := (finCongr hcard.symm).trans (Fintype.equivFin RowType).symm
    let rowVec : RowType → Fin N → ℚ
      | .inl j => fun col => if h : col.val < d then -A j ⟨col.val, h⟩ else 0
      | .inr (.inl (idx, k)) =>
          Fin.lastCases
            (fun col => if col = sIdx idx then -1 else 0)
            (fun j col => if col = aIdx idx j then -1 else 0) k
      | .inr (.inr (sgn, idx, k)) =>
          let c : ℚ := if sgn then 1 else -1
          Fin.lastCases
            (fun col =>
              if col = sIdx idx then -c
              else if ∃ j : Fin d, col = aIdx idx j then c else 0)
            (fun a col =>
              if col = vIdx a then c
              else if col = sIdx idx then -c * pts (theorem5ActiveEquiv pts v idx).val a
              else
                if h : ∃ j : Fin d, col = aIdx idx j then
                  let j : Fin d := ⟨col.val - (d + idx.val * (d + 1)), by
                    rcases h with ⟨j0, hj0⟩
                    have hval := congrArg Fin.val hj0
                    have hjlt := j0.isLt
                    simp only [aIdx] at hval
                    omega⟩
                  c * v j a
                else 0) k
    let rowRhs : RowType → ℚ
      | .inl j => -b j
      | .inr (.inl _) => 0
      | .inr (.inr (sgn, _, k)) =>
          Fin.lastCases (if sgn then -1 else 1) (fun _ => 0) k
    let M : Matrix (Fin R) (Fin N) ℚ := fun r col => rowVec (eRow r) col
    let rhs : Fin R → ℚ := fun r => rowRhs (eRow r)
    have hdot_inl (j : Fin n) (z : Fin N → ℚ) :
        rowVec (.inl j) ⬝ᵥ z = -(A *ᵥ (fun a => z (vIdx a))) j := by
      rw [dotProduct, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      have hsub : (Finset.univ.image vIdx) ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (by
          intro a1 _ a2 _ h
          exact Fin.ext (by simpa [vIdx] using congrArg Fin.val h))]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [rowVec, vIdx, a.isLt]
      · intro col _ hcol
        have hge : ¬ col.val < d := by
          intro hlt
          exact hcol (Finset.mem_image.mpr ⟨⟨col.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [rowVec, hge]
    have hdot_nonneg_a (idx : Fin mAct) (j : Fin d) (z : Fin N → ℚ) :
        rowVec (.inr (.inl (idx, j.castSucc))) ⬝ᵥ z = -z (aIdx idx j) := by
      rw [dotProduct, Finset.sum_eq_single (aIdx idx j)]
      · simp [rowVec]
      · intro col _ hne; simp [rowVec, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hdot_nonneg_s (idx : Fin mAct) (z : Fin N → ℚ) :
        rowVec (.inr (.inl (idx, Fin.last d))) ⬝ᵥ z = -z (sIdx idx) := by
      rw [dotProduct, Finset.sum_eq_single (sIdx idx)]
      · simp [rowVec]
      · intro col _ hne; simp [rowVec, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hdot_eq_sum (sgn : Bool) (idx : Fin mAct) (z : Fin N → ℚ) :
        rowVec (.inr (.inr (sgn, idx, Fin.last d))) ⬝ᵥ z =
          (if sgn then (1 : ℚ) else -1) * ((∑ j : Fin d, z (aIdx idx j)) - z (sIdx idx)) := by
      let c : ℚ := if sgn then 1 else -1
      let S : Finset (Fin N) := insert (sIdx idx) (Finset.univ.image (aIdx idx))
      have hsNotMem : sIdx idx ∉ Finset.univ.image (aIdx idx) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j h
        have hv := congrArg Fin.val h
        have hjlt := j.isLt
        simp only [aIdx, sIdx] at hv
        omega
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_insert hsNotMem,
          Finset.sum_image (f := fun col => rowVec (.inr (.inr (sgn, idx, Fin.last d))) col * z col)
            (fun j1 _ j2 _ h => Fin.ext (by
              have hv := congrArg Fin.val h; simp only [aIdx] at hv; omega))]
        have hterm_s : rowVec (.inr (.inr (sgn, idx, Fin.last d))) (sIdx idx) * z (sIdx idx) =
            -c * z (sIdx idx) := by simp [rowVec, c]
        have hterm_a : ∀ j : Fin d,
            rowVec (.inr (.inr (sgn, idx, Fin.last d))) (aIdx idx j) * z (aIdx idx j) =
              c * z (aIdx idx j) := by
          intro j
          have hne : aIdx idx j ≠ sIdx idx := fun h =>
            hsNotMem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
          have hex : ∃ j' : Fin d, aIdx idx j = aIdx idx j' := ⟨j, rfl⟩
          simp [rowVec, c, hne, hex]
        rw [hterm_s, Finset.sum_congr rfl fun j _ => hterm_a j, ← Finset.mul_sum]
        ring
      · intro col _ hcol
        have hns : col ≠ sIdx idx := fun h => hcol (Finset.mem_insert.mpr (Or.inl h))
        have hna : ¬ ∃ j : Fin d, col = aIdx idx j := by
          rintro ⟨j, rfl⟩
          exact hcol (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
        simp [rowVec, hns, hna]
    have hdot_eq_vec (sgn : Bool) (idx : Fin mAct) (a : Fin d) (z : Fin N → ℚ) :
        rowVec (.inr (.inr (sgn, idx, a.castSucc))) ⬝ᵥ z =
          (if sgn then (1 : ℚ) else -1) *
            ((∑ j : Fin d, z (aIdx idx j) * v j a) + z (vIdx a) -
              z (sIdx idx) * pts (theorem5ActiveEquiv pts v idx).val a) := by
      let c : ℚ := if sgn then 1 else -1
      let S : Finset (Fin N) :=
        insert (vIdx a) (insert (sIdx idx) (Finset.univ.image (aIdx idx)))
      have hv_ne_s : vIdx a ≠ sIdx idx := fun h => by
        have hv := congrArg Fin.val h; have halt := a.isLt; simp only [vIdx, sIdx] at hv; omega
      have hv_ne_a : ∀ j : Fin d, vIdx a ≠ aIdx idx j := fun j h => by
        have hv := congrArg Fin.val h; have halt := a.isLt; simp only [vIdx, aIdx] at hv; omega
      have hs_ne_a : ∀ j : Fin d, sIdx idx ≠ aIdx idx j := fun j h => by
        have hv := congrArg Fin.val h; have hjlt := j.isLt; simp only [sIdx, aIdx] at hv; omega
      have hvNotMem : vIdx a ∉ insert (sIdx idx) (Finset.univ.image (aIdx idx)) := by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        exact ⟨hv_ne_s, fun j h => hv_ne_a j h.symm⟩
      have hsNotMem : sIdx idx ∉ Finset.univ.image (aIdx idx) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun j h => hs_ne_a j h.symm
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_insert hvNotMem, Finset.sum_insert hsNotMem,
          Finset.sum_image (f := fun col => rowVec (.inr (.inr (sgn, idx, a.castSucc))) col * z col)
            (fun j1 _ j2 _ h => Fin.ext (by
              have hv := congrArg Fin.val h; simp only [aIdx] at hv; omega))]
        have hterm_v : rowVec (.inr (.inr (sgn, idx, a.castSucc))) (vIdx a) * z (vIdx a) =
            c * z (vIdx a) := by simp [rowVec, c]
        have hterm_s : rowVec (.inr (.inr (sgn, idx, a.castSucc))) (sIdx idx) * z (sIdx idx) =
            -c * pts (theorem5ActiveEquiv pts v idx).val a * z (sIdx idx) := by
          simp [rowVec, c, hv_ne_s.symm]
        have hterm_a : ∀ j : Fin d,
            rowVec (.inr (.inr (sgn, idx, a.castSucc))) (aIdx idx j) * z (aIdx idx j) =
              c * (z (aIdx idx j) * v j a) := by
          intro j
          have h1 : aIdx idx j ≠ vIdx a := (hv_ne_a j).symm
          have h2 : aIdx idx j ≠ sIdx idx := (hs_ne_a j).symm
          have hex : ∃ j' : Fin d, aIdx idx j = aIdx idx j' := ⟨j, rfl⟩
          simp only [rowVec, Fin.lastCases_castSucc, h1, ↓reduceIte, h2, hex, dite_true]
          have hj_eq : (⟨(aIdx idx j).val - (d + idx.val * (d + 1)), by
              have hjlt := j.isLt; simp only [aIdx]; omega⟩ : Fin d) = j := by
            ext; simp [aIdx]
          rw [hj_eq]
          change c * v j a * z (aIdx idx j) = c * (z (aIdx idx j) * v j a)
          ring
        rw [hterm_v, hterm_s, Finset.sum_congr rfl fun j _ => hterm_a j, ← Finset.mul_sum]
        ring
      · intro col _ hcol
        have hnv : col ≠ vIdx a := fun h => hcol (Finset.mem_insert.mpr (Or.inl h))
        have hns : col ≠ sIdx idx := fun h =>
          hcol (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h))))
        have hna : ¬ ∃ j : Fin d, col = aIdx idx j := by
          rintro ⟨j, rfl⟩
          exact hcol (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))))
        simp [rowVec, hnv, hns, hna]
    refine ⟨R, M, rhs, ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq, Pi.le_def]
    have hM_iff : (∀ r : Fin R, (M *ᵥ z) r ≤ rhs r) ↔
        ∀ rt : RowType, rowVec rt ⬝ᵥ z ≤ rowRhs rt := by
      constructor
      · intro h rt
        simpa [M, rhs, Matrix.mulVec] using h (eRow.symm rt)
      · intro h r
        simpa [M, rhs, Matrix.mulVec] using h (eRow r)
    rw [hM_iff]
    constructor
    · rintro ⟨hvP, hα, hαs, hsum, hvec⟩ rt
      rcases rt with j | ⟨idx, k⟩ | ⟨sgn, idx, k⟩
      · rw [hdot_inl]; simp only [rowRhs]; exact neg_le_neg (hvP j)
      · refine Fin.lastCases ?_ (fun j => ?_) k
        · rw [hdot_nonneg_s]; simp only [rowRhs]; exact neg_nonpos.mpr (hαs idx)
        · rw [hdot_nonneg_a]; simp only [rowRhs]; exact neg_nonpos.mpr (hα idx j)
      · refine Fin.lastCases ?_ (fun a => ?_) k
        · rw [hdot_eq_sum]
          have hs := hsum idx
          cases sgn <;> simp only [rowRhs, Fin.lastCases_last, ↓reduceIte, Bool.false_eq_true] <;>
            linarith
        · rw [hdot_eq_vec]
          have hv := congrFun (hvec idx) a
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
          cases sgn <;> simp only [rowRhs, Fin.lastCases_castSucc, ↓reduceIte, Bool.false_eq_true] <;>
            linarith
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j
        have := h (.inl j); rw [hdot_inl] at this; simp only [rowRhs] at this; linarith
      · intro idx j
        have := h (.inr (.inl (idx, j.castSucc)))
        rw [hdot_nonneg_a] at this; simp only [rowRhs] at this; linarith
      · intro idx
        have := h (.inr (.inl (idx, Fin.last d)))
        rw [hdot_nonneg_s] at this; simp only [rowRhs] at this; linarith
      · intro idx
        have ht := h (.inr (.inr (true, idx, Fin.last d)))
        have hf := h (.inr (.inr (false, idx, Fin.last d)))
        rw [hdot_eq_sum] at ht hf
        simp only [rowRhs, Fin.lastCases_last, ↓reduceIte, Bool.false_eq_true] at ht hf
        linarith
      · intro idx
        ext a
        have ht := h (.inr (.inr (true, idx, a.castSucc)))
        have hf := h (.inr (.inr (false, idx, a.castSucc)))
        rw [hdot_eq_vec] at ht hf
        simp only [rowRhs, Fin.lastCases_castSucc, ↓reduceIte, Bool.false_eq_true] at ht hf
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        linarith
  · ext vLast
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    rw [vavasis_theorem5_projected_lp]
    constructor
    · rintro ⟨hvLastP, hact⟩
      have hex : ∀ idx : Fin mAct, ∃ p : (Fin d → ℚ) × ℚ,
          (∀ j : Fin d, 0 ≤ p.1 j) ∧ 1 ≤ p.2 ∧
          (∑ j : Fin d, p.1 j + 1 = p.2) ∧
          (∑ j : Fin d, p.1 j • v j + vLast = p.2 • pts (theorem5ActiveEquiv pts v idx).val) := by
        intro idx
        have hnot : pts (theorem5ActiveEquiv pts v idx).val ∉ convexHull ℚ (Set.range v) :=
          (mem_theorem5ActiveFinset_iff pts v _).mp (theorem5ActiveEquiv pts v idx).property
        obtain ⟨α, αstar, h1, h2, h3, h4⟩ := hact _ hnot
        exact ⟨(α, αstar), h1, h2, h3, h4⟩
      choose sol hα_nn hαs_ge1 hsum hvec using hex
      let z : Fin (d + mAct * (d + 1)) → ℚ := fun col =>
        if h : col.val < d then vLast ⟨col.val, h⟩
        else
          let rem := col.val - d
          let idxVal := rem / (d + 1)
          let off := rem % (d + 1)
          if hidx : idxVal < mAct then
            if hoff : off < d then (sol ⟨idxVal, hidx⟩).1 ⟨off, hoff⟩
            else (sol ⟨idxVal, hidx⟩).2
          else 0
      have hz_v : ∀ a : Fin d, z ⟨a.val, by omega⟩ = vLast a := by
        intro a; simp [z, a.isLt]
      have hz_a : ∀ (idx : Fin mAct) (j : Fin d),
          z ⟨d + idx.val * (d + 1) + j.val, extCoord_lt idx.isLt (Nat.le_of_lt j.isLt)⟩ =
            (sol idx).1 j := by
        intro idx j
        have hnotlt : ¬ (d + idx.val * (d + 1) + j.val < d) := by omega
        have hrem : d + idx.val * (d + 1) + j.val - d = j.val + idx.val * (d + 1) := by omega
        have hdiv : (j.val + idx.val * (d + 1)) / (d + 1) = idx.val := by
          rw [Nat.add_mul_div_right _ _ (Nat.succ_pos d), Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (j.val + idx.val * (d + 1)) % (d + 1) = j.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        simp only [z, hnotlt, ↓reduceDIte, hrem, hdiv, hmod, idx.isLt, j.isLt, Fin.eta]
      have hz_s : ∀ idx : Fin mAct,
          z ⟨d + idx.val * (d + 1) + d, extCoord_lt idx.isLt (le_refl d)⟩ = (sol idx).2 := by
        intro idx
        have hnotlt : ¬ (d + idx.val * (d + 1) + d < d) := by omega
        have hrem : d + idx.val * (d + 1) + d - d = d + idx.val * (d + 1) := by omega
        have hdiv : (d + idx.val * (d + 1)) / (d + 1) = idx.val := by
          rw [Nat.add_mul_div_right _ _ (Nat.succ_pos d), Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (d + idx.val * (d + 1)) % (d + 1) = d := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        simp only [z, hnotlt, ↓reduceDIte, hrem, hdiv, hmod, idx.isLt, lt_irrefl, Fin.eta]
      refine ⟨z, ?_, funext hz_v⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [funext hz_v] using hvLastP
      · intro idx j; rw [hz_a]; exact hα_nn idx j
      · intro idx; rw [hz_s]; linarith [hαs_ge1 idx]
      · intro idx; simpa [hz_a, hz_s] using hsum idx
      · intro idx; simpa [hz_a, hz_s, funext hz_v] using hvec idx
    · rintro ⟨z, ⟨hvP, hα, _, hsum, hvec⟩, rfl⟩
      refine ⟨hvP, fun r hrnot => ?_⟩
      have hmem : r ∈ theorem5ActiveFinset pts v := (mem_theorem5ActiveFinset_iff pts v r).mpr hrnot
      let idx := (theorem5ActiveEquiv pts v).symm ⟨r, hmem⟩
      have hidx : (theorem5ActiveEquiv pts v idx).val = r := by simp [idx]
      let α : Fin d → ℚ := fun j =>
        z ⟨d + idx.val * (d + 1) + j.val, extCoord_lt idx.isLt (Nat.le_of_lt j.isLt)⟩
      let αstar : ℚ := z ⟨d + idx.val * (d + 1) + d, extCoord_lt idx.isLt (le_refl d)⟩
      have hα_nn : ∀ j, 0 ≤ α j := hα idx
      have hα_sum : ∑ j : Fin d, α j + 1 = αstar := hsum idx
      have hαstar_ge1 : 1 ≤ αstar := by
        have : 0 ≤ ∑ j : Fin d, α j := Finset.sum_nonneg fun j _ => hα_nn j
        linarith
      exact ⟨α, αstar, hα_nn, hαstar_ge1, hα_sum, hidx ▸ hvec idx⟩

end Theorem5

end PNP.Vavasis09BoundedIntermediateSimplexCore
