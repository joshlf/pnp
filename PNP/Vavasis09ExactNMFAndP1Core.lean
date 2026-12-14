/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SATCertificate

/-!
# Exact Nonnegative Matrix Factorization, Problem `P1`, Theorems 1–2, and Ranks 1–2 (Vavasis 2009)

This module formalizes Sections 1–2 of Stephen A. Vavasis, *On the complexity of nonnegative
matrix factorization* (*SIAM J. Optim.* **20**(3):1364–1377, 2009/2010,
https://doi.org/10.1137/070709967 , https://arxiv.org/abs/0708.4149 ) over any linearly ordered
field `K` (specializing directly to both `ℚ` and `ℝ`):

1. **Exact NMF, `P1`, and `RestrictedP1` (`Section 1`):**
   - Defines entrywise nonnegativity (`EntrywiseNonneg`, `VecNonneg`), `HasExactNMF`,
     `ExactNMFInstance`, `P1Instance`, `HasP1Solution`, and `RestrictedP1Instance`.
   - Proves constructive full-rank factorizations and explicit Gram-based left and right inverses
     over any linearly ordered field (`exists_left_inv_of_rank_eq`, `exists_right_inv_of_rank_eq`,
     `exists_full_rank_factorization`).
   - Note on codomain dimension: for `A : Matrix (Fin m) (Fin n) K`, `Range(A)` is a subspace of
     `Fin m → K` (correcting the printed `ℝ^n` typo in Vavasis Section 2, Theorem 1).
2. **Theorem 1 (`EXACT NMF ↔ P1`, `Section 2`):**
   - `vavasis_theorem1_p1_iff_exactNMF`, `vavasis_theorem1_exactNMF_to_p1`, and
     `vavasis_theorem1_p1_to_exactNMF` prove exact equivalence between `HasExactNMF` and
     `HasP1Solution` via left/right inverses of full-rank factors.
3. **Theorem 2 (`P1 ↔ RestrictedP1`, `Section 3`):**
   - Deletes identically zero rows of `W₀` without changing rank or solvability (`deleteZeroRows`).
   - Constructs an explicit nonsingular permutation-and-shear matrix `qHat` with closed-form
     inverse `qHatInv` satisfying `qHat *ᵥ (H₀ *ᵥ e) = e_k`, eliminating any external matrix
     inversion oracle, followed by positive diagonal rescaling to force the last column of `W₀` to
     be all ones (`vavasis_theorem2_p1_to_restrictedP1`, `vavasis_theorem2_restrictedP1_to_p1`).
4. **Ranks 1 and 2 Exact NMF Solvability and Unbounded-Ray Witness (`Section 4`):**
   - Proves that every nonnegative matrix of rank `1` or rank `2` over a linearly ordered field
     admits an exact nonnegative factorization (`vavasis_rank1_hasExactNMF`,
     `vavasis_rank2_hasExactNMF`), using the bounded `1`-simplex `conv{min S, max S}` in the
     rank-`2` case.
   - Formalizes the explicit `3 × 2` witness `nc3W0`, `nc3H0` whose induced `1`-dimensional
     polyhedron `P = [0, ∞)` is an unbounded ray and therefore NOT a bounded `1`-simplex
     (`nc3_polyhedron_unbounded`, `nc3_polyhedron_not_simplex`), while the repaired bounded
     interval `conv{0, 2} ⊂ P` yields an exact rank-`2` nonnegative factorization.
5. **Binary Decision Languages for `EXACT NMF` (`Section 5`):**
   - Defines a self-delimiting binary codec (`NatNMFInstance`, `encodeRawNMF`, `decodeRawNMF`) for
     nonnegative integer matrices and the binary decision languages `exactNMFWord` (over `ℝ`) and
     `exactNMFWordRat` (over `ℚ`), with exact decode–encode roundtrip and `Primrec` proofs.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace PNP.Vavasis09ExactNMFAndP1Core

/-! ## Section 1: Nonnegativity, Exact NMF, `P1`, and `RestrictedP1` -/

section Definitions

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Entrywise nonnegativity of an `m × n` matrix over a linearly ordered field `K`. -/
def EntrywiseNonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ i j, 0 ≤ M i j

/-- Entrywise nonnegativity of a vector in `K^m`. -/
def VecNonneg {m : ℕ} (v : Fin m → K) : Prop :=
  ∀ i, 0 ≤ v i

/-- Product of two entrywise nonnegative matrices is entrywise nonnegative. -/
theorem entrywiseNonneg_mul {m k n : ℕ} {A : Matrix (Fin m) (Fin k) K}
    {B : Matrix (Fin k) (Fin n) K}
    (hA : EntrywiseNonneg A) (hB : EntrywiseNonneg B) :
    EntrywiseNonneg (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hA i r) (hB r j)

/-- Scaling an entrywise nonnegative matrix by a nonnegative scalar preserves nonnegativity. -/
theorem entrywiseNonneg_smul {m n : ℕ} {c : K} {A : Matrix (Fin m) (Fin n) K}
    (hc : 0 ≤ c) (hA : EntrywiseNonneg A) :
    EntrywiseNonneg (c • A) := fun i j => mul_nonneg hc (hA i j)

/-- Left-multiplying an entrywise nonnegative matrix by a nonnegative diagonal matrix preserves
entrywise nonnegativity. -/
theorem entrywiseNonneg_diagonal_mul {m n : ℕ} {d : Fin m → K} {A : Matrix (Fin m) (Fin n) K}
    (hd : ∀ i, 0 ≤ d i) (hA : EntrywiseNonneg A) :
    EntrywiseNonneg (Matrix.diagonal d * A) := by
  intro i j
  rw [Matrix.diagonal_mul]
  exact mul_nonneg (hd i) (hA i j)

/-- Right-multiplying an entrywise nonnegative matrix by a nonnegative diagonal matrix preserves
entrywise nonnegativity. -/
theorem entrywiseNonneg_mul_diagonal {m n : ℕ} {A : Matrix (Fin m) (Fin n) K} {d : Fin n → K}
    (hA : EntrywiseNonneg A) (hd : ∀ j, 0 ≤ d j) :
    EntrywiseNonneg (A * Matrix.diagonal d) := by
  intro i j
  rw [Matrix.mul_diagonal]
  exact mul_nonneg (hA i j) (hd j)

/-- Multiplying an entrywise nonnegative matrix by an entrywise nonnegative vector yields an
entrywise nonnegative vector. -/
theorem entrywiseNonneg_mulVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) K} {v : Fin n → K}
    (hA : EntrywiseNonneg A) (hv : VecNonneg v) :
    VecNonneg (A *ᵥ v) := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hv j)

/-- **Exact NMF solution predicate (`EXACT NMF`):** `A ∈ K^{m × n}` admits an exact rank-`k`
nonnegative matrix factorization `A = W * H` with `W ∈ K^{m × k}`, `H ∈ K^{k × n}` both entrywise
nonnegative. -/
def HasExactNMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (k : ℕ) : Prop :=
  ∃ (W : Matrix (Fin m) (Fin k) K) (H : Matrix (Fin k) (Fin n) K),
    EntrywiseNonneg W ∧ EntrywiseNonneg H ∧ W * H = A

/-- **Valid `EXACT NMF` instance:** `k ≥ 1`, `A` is entrywise nonnegative, and `A.rank = k`. -/
def ExactNMFInstance {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (k : ℕ) : Prop :=
  1 ≤ k ∧ EntrywiseNonneg A ∧ A.rank = k

/-- **Valid `P1` instance (Vavasis Section 2):** `k ≥ 1`, `W₀ ∈ K^{m × k}` and `H₀ ∈ K^{k × n}`
each have rank `k`, and `W₀ * H₀` is entrywise nonnegative. -/
def P1Instance {m k n : ℕ} (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K) :
    Prop :=
  1 ≤ k ∧ W₀.rank = k ∧ H₀.rank = k ∧ EntrywiseNonneg (W₀ * H₀)

/-- **Solution to `P1` (and `RestrictedP1`):** there exists a nonsingular `Q ∈ K^{k × k}` such that
both `W₀ * Q⁻¹` and `Q * H₀` are entrywise nonnegative. -/
def HasP1Solution {m k n : ℕ} (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K) :
    Prop :=
  ∃ Q : Matrix (Fin k) (Fin k) K,
    IsUnit Q.det ∧ EntrywiseNonneg (W₀ * Q⁻¹) ∧ EntrywiseNonneg (Q * H₀)

/-- **Valid `RestrictedP1` instance (Vavasis Section 2):** a `P1` instance `(W₀, H₀)` whose last
column of `W₀` (index `k - 1`) is identically `1`. -/
def RestrictedP1Instance {m k n : ℕ}
    (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K) : Prop :=
  P1Instance W₀ H₀ ∧ ∀ (hk : 0 < k) (i : Fin m), W₀ i ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 1

/-- Scaling an exact NMF matrix by a strictly positive scalar preserves `HasExactNMF`. -/
theorem hasExactNMF_smul_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) K} {c : K} (hc : 0 < c) :
    HasExactNMF (c • A) k ↔ HasExactNMF A k := by
  constructor
  · rintro ⟨W, H, hW, hH, hWH⟩
    refine ⟨c⁻¹ • W, H, entrywiseNonneg_smul (inv_nonneg.mpr hc.le) hW, hH, ?_⟩
    rw [Matrix.smul_mul, hWH, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  · rintro ⟨W, H, hW, hH, hWH⟩
    refine ⟨c • W, H, entrywiseNonneg_smul hc.le hW, hH, ?_⟩
    rw [Matrix.smul_mul, hWH]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Scaling a matrix by a nonzero scalar preserves matrix rank. -/
theorem rank_smul_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) {c : K} (hc : c ≠ 0) :
    (c • A).rank = A.rank := by
  have hdiag : Matrix.diagonal (fun _ : Fin m => c) * A = c • A := by
    ext i j
    simp [Matrix.diagonal_mul]
  have h1 : (c • A).rank ≤ A.rank := by
    rw [← hdiag]
    exact Matrix.rank_mul_le_right _ A
  have h2 : A.rank ≤ (c • A).rank := by
    have heq : Matrix.diagonal (fun _ : Fin m => c⁻¹) * (c • A) = A := by
      ext i j
      simp [Matrix.diagonal_mul, hc]
    calc
      A.rank = (Matrix.diagonal (fun _ : Fin m => c⁻¹) * (c • A)).rank := by rw [heq]
      _ ≤ (c • A).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm h1 h2

/-- Scaling an `EXACT NMF` instance by a strictly positive scalar yields an equivalent
`ExactNMFInstance`. -/
theorem exactNMFInstance_smul_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) K} {c : K}
    (hc : 0 < c) :
    ExactNMFInstance (c • A) k ↔ ExactNMFInstance A k := by
  constructor
  · rintro ⟨hk, hnn, hrk⟩
    refine ⟨hk, ?_, ?_⟩
    · have hinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
      have := entrywiseNonneg_smul hinv hnn
      simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using this
    · rwa [rank_smul_eq A hc.ne'] at hrk
  · rintro ⟨hk, hnn, hrk⟩
    exact ⟨hk, entrywiseNonneg_smul hc.le hnn, by rw [rank_smul_eq A hc.ne', hrk]⟩

end Definitions

/-! ## Section 2: Full-Rank Factorizations, Left/Right Inverses, and Theorem 1 -/

section FieldHelpers

variable {K : Type*} [Field K]

/-- A square `k × k` matrix over a field has rank `k` if and only if its determinant is a unit. -/
theorem isUnit_det_iff_rank_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) K) :
    IsUnit M.det ↔ M.rank = k := by
  constructor
  · intro h
    simpa using Matrix.rank_of_det_ne_zero (IsUnit.ne_zero h)
  · intro hr
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot]
      have hker := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      have hr' : Module.finrank K (LinearMap.range M.mulVecLin) = k := by
        simpa [Matrix.rank] using hr
      have hdom : Module.finrank K (Fin k → K) = k := by simp
      have hker0 : Module.finrank K (LinearMap.ker M.mulVecLin) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hker0
    let e : (Fin k → K) ≃ₗ[K] (Fin k → K) := LinearEquiv.ofInjectiveEndo M.mulVecLin hinj
    let N : Matrix (Fin k) (Fin k) K := LinearMap.toMatrix' e.symm.toLinearMap
    have hMN : M * N = 1 := by
      apply LinearMap.toMatrix'.symm.injective
      ext v i
      have hcomp : M.mulVecLin (e.symm (Pi.single v 1)) = Pi.single v 1 :=
        e.apply_symm_apply (Pi.single v 1)
      have := congrFun hcomp i
      simpa [N, Matrix.mulVec_mulVec] using this
    have hdet : M.det * N.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hMN
    exact isUnit_iff_ne_zero.mpr fun h0 => by
      rw [h0, zero_mul] at hdet
      exact zero_ne_one hdet

/-- Every matrix `A ∈ K^{m × n}` of rank `k` admits a rank-revealing factorization `A = W₀ * H₀`
with `W₀ ∈ K^{m × k}`, `H₀ ∈ K^{k × n}`, `W₀.rank = k`, and `H₀.rank = k`. Note that
`LinearMap.range A.mulVecLin` is a `k`-dimensional subspace of `Fin m → K` (codomain dimension `m`,
not `n`). -/
theorem exists_full_rank_factorization {m n k : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (hA : A.rank = k) :
    ∃ (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K),
      W₀.rank = k ∧ H₀.rank = k ∧ W₀ * H₀ = A := by
  have hfr : Module.finrank K (LinearMap.range A.mulVecLin) = k := by
    simpa [Matrix.rank] using hA
  let b : Module.Basis (Fin k) K (LinearMap.range A.mulVecLin) :=
    (Module.finBasis K (LinearMap.range A.mulVecLin)).reindex (finCongr hfr)
  let colInRange (c : Fin n) : LinearMap.range A.mulVecLin :=
    ⟨fun i => A i c, ⟨Pi.single c 1, by
      ext i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single c]
      · simp
      · intro x _ hx
        simp [Pi.single_eq_of_ne hx]
      · intro h
        exact False.elim (h (Finset.mem_univ _))⟩⟩
  let W₀ : Matrix (Fin m) (Fin k) K := fun i j => (b j).val i
  let H₀ : Matrix (Fin k) (Fin n) K := fun j c => b.repr (colInRange c) j
  have hWH : W₀ * H₀ = A := by
    ext i c
    have hsum := b.sum_repr (colInRange c)
    have hval := congrArg (fun v : LinearMap.range A.mulVecLin => v.val i) hsum
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    rw [Matrix.mul_apply]
    change ∑ j : Fin k, (b j).val i * (b.repr (colInRange c) j) = (colInRange c).val i
    rw [← hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hWle : W₀.rank ≤ k := by simpa using Matrix.rank_le_width W₀
  have hWge : k ≤ W₀.rank := by
    calc
      k = A.rank := hA.symm
      _ = (W₀ * H₀).rank := by rw [hWH]
      _ ≤ W₀.rank := Matrix.rank_mul_le_left W₀ H₀
  have hHle : H₀.rank ≤ k := by simpa using Matrix.rank_le_height H₀
  have hHge : k ≤ H₀.rank := by
    calc
      k = A.rank := hA.symm
      _ = (W₀ * H₀).rank := by rw [hWH]
      _ ≤ H₀.rank := Matrix.rank_mul_le_right W₀ H₀
  exact ⟨W₀, H₀, le_antisymm hWle hWge, le_antisymm hHle hHge, hWH⟩

/-- Permutation matrix swapping coordinates `p` and `l` in `Fin k`. -/
def swapMatrix {k : ℕ} (p l : Fin k) : Matrix (Fin k) (Fin k) K :=
  fun i j => if i = Equiv.swap p l j then 1 else 0

/-- Column-`l` shear matrix replacing column `l` of the `k × k` identity by `w`. -/
def shearMatrix {k : ℕ} (l : Fin k) (w : Fin k → K) : Matrix (Fin k) (Fin k) K :=
  fun i j => if j = l then w i else if i = j then 1 else 0

/-- Closed-form inverse of `shearMatrix l w` when `w l ≠ 0`. -/
def shearInvMatrix {k : ℕ} (l : Fin k) (w : Fin k → K) : Matrix (Fin k) (Fin k) K :=
  fun i j =>
    if j = l then (if i = l then (w l)⁻¹ else -(w i) * (w l)⁻¹)
    else if i = j then 1 else 0

/-- `swapMatrix p l` is an involution: `swapMatrix p l * swapMatrix p l = 1`. -/
theorem swapMatrix_mul_self {k : ℕ} (p l : Fin k) :
    (swapMatrix p l : Matrix (Fin k) (Fin k) K) * swapMatrix p l = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap p l i)]
  · simp [swapMatrix]
  · intro r _ hr
    have hne : i ≠ Equiv.swap p l r := by
      intro h
      apply hr
      rw [h, Equiv.swap_apply_self]
    simp [swapMatrix, hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Action of `swapMatrix p l` on a vector `v` permutes entries by `Equiv.swap p l`. -/
theorem swapMatrix_mulVec {k : ℕ} (p l : Fin k) (v : Fin k → K) :
    (swapMatrix p l : Matrix (Fin k) (Fin k) K) *ᵥ v = fun i => v (Equiv.swap p l i) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (Equiv.swap p l i)]
  · simp [swapMatrix]
  · intro r _ hr
    have hne : i ≠ Equiv.swap p l r := by
      intro h
      apply hr
      rw [h, Equiv.swap_apply_self]
    simp [swapMatrix, hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Left inverse identity: `shearInvMatrix l w * shearMatrix l w = 1` whenever `w l ≠ 0`. -/
theorem shearInvMatrix_mul_shearMatrix {k : ℕ} (l : Fin k) (w : Fin k → K) (hw : w l ≠ 0) :
    shearInvMatrix l w * shearMatrix l w = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hjl : j = l
  · subst hjl
    by_cases hil : i = j
    · subst hil
      rw [Finset.sum_eq_single i]
      · simp [shearInvMatrix, shearMatrix, inv_mul_cancel₀ hw]
      · intro r _ hr
        simp [shearInvMatrix, shearMatrix, hr, Ne.symm hr]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hil]
        simp [shearInvMatrix, shearMatrix, hil, mul_assoc, inv_mul_cancel₀ hw]
      · intro r _ hr
        have hri : r ≠ i := fun h => hr (by simp [h])
        have hrj : r ≠ j := fun h => hr (by simp [h])
        simp [shearInvMatrix, shearMatrix, hrj, Ne.symm hri]
  · rw [Finset.sum_eq_single j]
    · simp [shearInvMatrix, shearMatrix, hjl]
    · intro r _ hr
      simp [shearMatrix, hjl, hr]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Right inverse identity: `shearMatrix l w * shearInvMatrix l w = 1` whenever `w l ≠ 0`. -/
theorem shearMatrix_mul_shearInvMatrix {k : ℕ} (l : Fin k) (w : Fin k → K) (hw : w l ≠ 0) :
    shearMatrix l w * shearInvMatrix l w = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hjl : j = l
  · subst hjl
    by_cases hil : i = j
    · subst hil
      rw [Finset.sum_eq_single i]
      · simp [shearInvMatrix, shearMatrix, mul_inv_cancel₀ hw]
      · intro r _ hr
        simp [shearMatrix, hr, Ne.symm hr]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hil]
        simp [shearInvMatrix, shearMatrix, hil]
      · intro r _ hr
        have hri : r ≠ i := fun h => hr (by simp [h])
        have hrj : r ≠ j := fun h => hr (by simp [h])
        simp [shearMatrix, hrj, Ne.symm hri]
  · rw [Finset.sum_eq_single j]
    · simp [shearInvMatrix, shearMatrix, hjl]
    · intro r _ hr
      simp [shearInvMatrix, hjl, hr]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Constructive permutation-and-shear matrix `Q̂ = S⁻¹ * P_{p,l}` mapping `v` (with `v p ≠ 0`) to
the `l`-th standard basis vector `e_l`. -/
def qHat {k : ℕ} (p l : Fin k) (v : Fin k → K) : Matrix (Fin k) (Fin k) K :=
  shearInvMatrix l (fun i => v (Equiv.swap p l i)) * swapMatrix p l

/-- Closed-form inverse `Q̂⁻¹ = P_{p,l} * S` of `qHat p l v`. -/
def qHatInv {k : ℕ} (p l : Fin k) (v : Fin k → K) : Matrix (Fin k) (Fin k) K :=
  swapMatrix p l * shearMatrix l (fun i => v (Equiv.swap p l i))

/-- `qHat p l v * qHatInv p l v = 1` whenever `v p ≠ 0`. -/
theorem qHat_mul_qHatInv {k : ℕ} (p l : Fin k) (v : Fin k → K) (hv : v p ≠ 0) :
    qHat p l v * qHatInv p l v = 1 := by
  have hw : (fun i => v (Equiv.swap p l i)) l ≠ 0 := by simpa using hv
  calc
    qHat p l v * qHatInv p l v
        = shearInvMatrix l (fun i => v (Equiv.swap p l i)) *
            (swapMatrix p l * swapMatrix p l) *
            shearMatrix l (fun i => v (Equiv.swap p l i)) := by
          simp [qHat, qHatInv, Matrix.mul_assoc]
    _ = shearInvMatrix l (fun i => v (Equiv.swap p l i)) *
          shearMatrix l (fun i => v (Equiv.swap p l i)) := by
          rw [swapMatrix_mul_self, Matrix.mul_one]
    _ = 1 := shearInvMatrix_mul_shearMatrix l _ hw

/-- `qHatInv p l v * qHat p l v = 1` whenever `v p ≠ 0`. -/
theorem qHatInv_mul_qHat {k : ℕ} (p l : Fin k) (v : Fin k → K) (hv : v p ≠ 0) :
    qHatInv p l v * qHat p l v = 1 := by
  have hw : (fun i => v (Equiv.swap p l i)) l ≠ 0 := by simpa using hv
  calc
    qHatInv p l v * qHat p l v
        = swapMatrix p l *
            (shearMatrix l (fun i => v (Equiv.swap p l i)) *
              shearInvMatrix l (fun i => v (Equiv.swap p l i))) *
            swapMatrix p l := by
          simp [qHat, qHatInv, Matrix.mul_assoc]
    _ = swapMatrix p l * swapMatrix p l := by
          rw [shearMatrix_mul_shearInvMatrix l _ hw, Matrix.mul_one]
    _ = 1 := swapMatrix_mul_self p l

/-- `qHat p l v` is nonsingular whenever `v p ≠ 0`. -/
theorem qHat_isUnit_det {k : ℕ} (p l : Fin k) (v : Fin k → K) (hv : v p ≠ 0) :
    IsUnit (qHat p l v).det := by
  have hdet : (qHat p l v).det * (qHatInv p l v).det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det (qHat_mul_qHatInv p l v hv)
  exact isUnit_iff_ne_zero.mpr fun h0 => by
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet

/-- The matrix inverse `(qHat p l v)⁻¹` equals the closed-form `qHatInv p l v`. -/
theorem qHat_inv_eq {k : ℕ} (p l : Fin k) (v : Fin k → K) (hv : v p ≠ 0) :
    (qHat p l v)⁻¹ = qHatInv p l v := by
  calc
    (qHat p l v)⁻¹ = (qHat p l v)⁻¹ * (qHat p l v * qHatInv p l v) := by
      rw [qHat_mul_qHatInv p l v hv, Matrix.mul_one]
    _ = ((qHat p l v)⁻¹ * qHat p l v) * qHatInv p l v := by rw [Matrix.mul_assoc]
    _ = qHatInv p l v := by
      rw [Matrix.nonsing_inv_mul _ (qHat_isUnit_det p l v hv), Matrix.one_mul]

/-- `qHatInv p l v` maps the `l`-th standard basis vector `Pi.single l 1` back to `v`. -/
theorem qHatInv_mulVec_single {k : ℕ} (p l : Fin k) (v : Fin k → K) :
    qHatInv p l v *ᵥ Pi.single l 1 = v := by
  rw [qHatInv, ← Matrix.mulVec_mulVec]
  have hshear : shearMatrix l (fun i => v (Equiv.swap p l i)) *ᵥ Pi.single l 1 =
      fun i => v (Equiv.swap p l i) := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single l]
    · simp [shearMatrix]
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hshear, swapMatrix_mulVec]
  ext i
  simp

/-- `qHat p l v` maps `v` to the `l`-th standard basis vector `Pi.single l 1` whenever `v p ≠ 0`. -/
theorem qHat_mulVec_eq_single {k : ℕ} (p l : Fin k) (v : Fin k → K) (hv : v p ≠ 0) :
    qHat p l v *ᵥ v = Pi.single l 1 := by
  calc
    qHat p l v *ᵥ v = qHat p l v *ᵥ (qHatInv p l v *ᵥ Pi.single l 1) := by
      rw [qHatInv_mulVec_single]
    _ = (qHat p l v * qHatInv p l v) *ᵥ Pi.single l 1 := by rw [Matrix.mulVec_mulVec]
    _ = Pi.single l 1 := by rw [qHat_mul_qHatInv p l v hv, Matrix.one_mulVec]

end FieldHelpers

section Theorem1

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every full-column-rank matrix `W₀ ∈ K^{m × k}` (`W₀.rank = k`) over a linearly ordered field
admits an explicit left inverse `L = (W₀ᵀ * W₀)⁻¹ * W₀ᵀ` with `L * W₀ = 1`. -/
theorem exists_left_inv_of_rank_eq {m k : ℕ} (W₀ : Matrix (Fin m) (Fin k) K)
    (hW : W₀.rank = k) :
    ∃ L : Matrix (Fin k) (Fin m) K, L * W₀ = 1 := by
  have hgram_rank : (W₀ᵀ * W₀).rank = k := by
    rw [Matrix.rank_transpose_mul_self, hW]
  have hunit : IsUnit (W₀ᵀ * W₀).det := (isUnit_det_iff_rank_eq (W₀ᵀ * W₀)).mpr hgram_rank
  refine ⟨(W₀ᵀ * W₀)⁻¹ * W₀ᵀ, ?_⟩
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

/-- Every full-row-rank matrix `H₀ ∈ K^{k × n}` (`H₀.rank = k`) over a linearly ordered field
admits an explicit right inverse `R = H₀ᵀ * (H₀ * H₀ᵀ)⁻¹` with `H₀ * R = 1`. -/
theorem exists_right_inv_of_rank_eq {k n : ℕ} (H₀ : Matrix (Fin k) (Fin n) K)
    (hH : H₀.rank = k) :
    ∃ R : Matrix (Fin n) (Fin k) K, H₀ * R = 1 := by
  have hgram_rank : (H₀ * H₀ᵀ).rank = k := by
    rw [Matrix.rank_self_mul_transpose, hH]
  have hunit : IsUnit (H₀ * H₀ᵀ).det := (isUnit_det_iff_rank_eq (H₀ * H₀ᵀ)).mpr hgram_rank
  refine ⟨H₀ᵀ * (H₀ * H₀ᵀ)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit]

/-- The product `W₀ * H₀` of a full-column-rank `m × k` matrix and a full-row-rank `k × n` matrix
has exact rank `k`. -/
theorem rank_mul_eq_of_full_rank {m k n : ℕ}
    (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K)
    (hW : W₀.rank = k) (hH : H₀.rank = k) :
    (W₀ * H₀).rank = k := by
  obtain ⟨L, hL⟩ := exists_left_inv_of_rank_eq W₀ hW
  obtain ⟨R, hR⟩ := exists_right_inv_of_rank_eq H₀ hH
  have hle : (W₀ * H₀).rank ≤ k := by
    calc
      (W₀ * H₀).rank ≤ W₀.rank := Matrix.rank_mul_le_left W₀ H₀
      _ = k := hW
  have hge : k ≤ (W₀ * H₀).rank := by
    have h1 : L * (W₀ * H₀) * R = (1 : Matrix (Fin k) (Fin k) K) := by
      calc
        L * (W₀ * H₀) * R = (L * W₀) * (H₀ * R) := by simp [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin k) (Fin k) K) * 1 := by rw [hL, hR]
        _ = 1 := Matrix.mul_one 1
    calc
      k = (1 : Matrix (Fin k) (Fin k) K).rank := by simp
      _ = (L * (W₀ * H₀) * R).rank := by rw [h1]
      _ ≤ (L * (W₀ * H₀)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (W₀ * H₀).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- **Vavasis (2009) Theorem 1 (Core Equivalence):** For any `P1` instance `(W₀, H₀)`, the product
`A = W₀ * H₀` is a valid `EXACT NMF` instance of rank `k`, and `A` admits an exact rank-`k` NMF if
and only if `(W₀, H₀)` admits a `P1` solution `Q`. -/
theorem vavasis_theorem1_p1_iff_exactNMF {m k n : ℕ}
    (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K)
    (hinst : P1Instance W₀ H₀) :
    ExactNMFInstance (W₀ * H₀) k ∧ (HasExactNMF (W₀ * H₀) k ↔ HasP1Solution W₀ H₀) := by
  rcases hinst with ⟨hk, hW, hH, hnn⟩
  have hrk : (W₀ * H₀).rank = k := rank_mul_eq_of_full_rank W₀ H₀ hW hH
  refine ⟨⟨hk, hnn, hrk⟩, ?_⟩
  constructor
  · rintro ⟨W, H, hWnn, hHnn, hWH⟩
    obtain ⟨L, hL⟩ := exists_left_inv_of_rank_eq W₀ hW
    obtain ⟨R, hR⟩ := exists_right_inv_of_rank_eq H₀ hH
    let P : Matrix (Fin k) (Fin k) K := L * W
    let Q : Matrix (Fin k) (Fin k) K := H * R
    have hPQ : P * Q = 1 := by
      calc
        P * Q = L * (W * H) * R := by simp [P, Q, Matrix.mul_assoc]
        _ = L * (W₀ * H₀) * R := by rw [hWH]
        _ = (L * W₀) * (H₀ * R) := by simp [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin k) (Fin k) K) * 1 := by rw [hL, hR]
        _ = 1 := Matrix.mul_one 1
    have hQunit : IsUnit Q.det := by
      have hdet : P.det * Q.det = 1 := by
        simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hPQ
      exact isUnit_iff_ne_zero.mpr fun h0 => by
        rw [h0, mul_zero] at hdet
        exact zero_ne_one hdet
    have hPeq : P = Q⁻¹ := by
      calc
        P = P * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQunit, Matrix.mul_one]
        _ = (P * Q) * Q⁻¹ := by rw [← Matrix.mul_assoc]
        _ = (1 : Matrix (Fin k) (Fin k) K) * Q⁻¹ := by rw [hPQ]
        _ = Q⁻¹ := Matrix.one_mul _
    have hWQ : W * Q = W₀ := by
      calc
        W * Q = (W * H) * R := by rw [Matrix.mul_assoc]
        _ = (W₀ * H₀) * R := by rw [hWH]
        _ = W₀ * (H₀ * R) := by rw [Matrix.mul_assoc]
        _ = W₀ := by rw [hR, Matrix.mul_one]
    have hW_eq : W₀ * Q⁻¹ = W := by
      calc
        W₀ * Q⁻¹ = (W * Q) * Q⁻¹ := by rw [hWQ]
        _ = W * (Q * Q⁻¹) := by rw [Matrix.mul_assoc]
        _ = W := by rw [Matrix.mul_nonsing_inv Q hQunit, Matrix.mul_one]
    have hPH : P * H = H₀ := by
      calc
        P * H = L * (W * H) := by rw [Matrix.mul_assoc]
        _ = L * (W₀ * H₀) := by rw [hWH]
        _ = (L * W₀) * H₀ := by rw [← Matrix.mul_assoc]
        _ = H₀ := by rw [hL, Matrix.one_mul]
    have hH_eq : Q * H₀ = H := by
      calc
        Q * H₀ = Q * (P * H) := by rw [hPH]
        _ = (Q * Q⁻¹) * H := by rw [hPeq, ← Matrix.mul_assoc]
        _ = H := by rw [Matrix.mul_nonsing_inv Q hQunit, Matrix.one_mul]
    exact ⟨Q, hQunit, hW_eq.symm ▸ hWnn, hH_eq.symm ▸ hHnn⟩
  · rintro ⟨Q, hQunit, hWQnn, hQHnn⟩
    refine ⟨W₀ * Q⁻¹, Q * H₀, hWQnn, hQHnn, ?_⟩
    calc
      (W₀ * Q⁻¹) * (Q * H₀) = W₀ * (Q⁻¹ * Q) * H₀ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q⁻¹, ← Matrix.mul_assoc]
      _ = W₀ * (1 : Matrix (Fin k) (Fin k) K) * H₀ := by rw [Matrix.nonsing_inv_mul Q hQunit]
      _ = W₀ * H₀ := by rw [Matrix.mul_one]

/-- **Vavasis (2009) Theorem 1 (`EXACT NMF → P1`):** Every valid `EXACT NMF` instance `(A, k)`
reduces to a `P1` instance `(W₀, H₀)` with `W₀ * H₀ = A` preserving yes-instances. -/
theorem vavasis_theorem1_exactNMF_to_p1 {m n k : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (hinst : ExactNMFInstance A k) :
    ∃ (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K),
      P1Instance W₀ H₀ ∧ W₀ * H₀ = A ∧ (HasExactNMF A k ↔ HasP1Solution W₀ H₀) := by
  rcases hinst with ⟨hk, hnn, hrk⟩
  obtain ⟨W₀, H₀, hW, hH, hWH⟩ := exists_full_rank_factorization A hrk
  have hp1 : P1Instance W₀ H₀ := ⟨hk, hW, hH, hWH.symm ▸ hnn⟩
  have hiff := (vavasis_theorem1_p1_iff_exactNMF W₀ H₀ hp1).2
  rw [hWH] at hiff
  exact ⟨W₀, H₀, hp1, hWH, hiff⟩

/-- **Vavasis (2009) Theorem 1 (`P1 → EXACT NMF`):** Every valid `P1` instance `(W₀, H₀)` maps to
the `EXACT NMF` instance `(W₀ * H₀, k)` preserving yes-instances. -/
theorem vavasis_theorem1_p1_to_exactNMF {m k n : ℕ}
    (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K)
    (hinst : P1Instance W₀ H₀) :
    ExactNMFInstance (W₀ * H₀) k ∧ (HasP1Solution W₀ H₀ ↔ HasExactNMF (W₀ * H₀) k) := by
  have h := vavasis_theorem1_p1_iff_exactNMF W₀ H₀ hinst
  exact ⟨h.1, h.2.symm⟩

end Theorem1

/-! ## Section 3: Zero-Row Deletion, Constructive Shear `Q̂`, and Theorem 2 -/

section Theorem2

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Predicate asserting that no row of `W` is identically zero. -/
def HasNoZeroRow {m k : ℕ} (W : Matrix (Fin m) (Fin k) K) : Prop :=
  ∀ i : Fin m, ∃ j : Fin k, W i j ≠ 0

/-- The vector of all ones in `K^n`. -/
def allOnesVec (n : ℕ) : Fin n → K := fun _ => 1

/-- Finset of indices of rows of `W` that are not identically zero. -/
noncomputable def nonzeroRowFinset {m k : ℕ} (W : Matrix (Fin m) (Fin k) K) : Finset (Fin m) :=
  letI := Classical.decPred fun i : Fin m => ∃ j : Fin k, W i j ≠ 0
  Finset.univ.filter fun i : Fin m => ∃ j : Fin k, W i j ≠ 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Membership characterization for `nonzeroRowFinset W`. -/
theorem mem_nonzeroRowFinset_iff {m k : ℕ} (W : Matrix (Fin m) (Fin k) K) (i : Fin m) :
    i ∈ nonzeroRowFinset W ↔ ∃ j : Fin k, W i j ≠ 0 := by
  classical
  simp [nonzeroRowFinset]

/-- Order-preserving enumeration of the nonzero rows of `W` by `Fin (nonzeroRowFinset W).card`. -/
noncomputable def nonzeroRowEquiv {m k : ℕ} (W : Matrix (Fin m) (Fin k) K) :
    Fin (nonzeroRowFinset W).card ≃ {i : Fin m // i ∈ nonzeroRowFinset W} :=
  (nonzeroRowFinset W).equivFin.symm

/-- Submatrix obtained from `W` by deleting all identically zero rows. -/
noncomputable def deleteZeroRows {m k : ℕ} (W : Matrix (Fin m) (Fin k) K) :
    Matrix (Fin (nonzeroRowFinset W).card) (Fin k) K :=
  fun i j => W (nonzeroRowEquiv W i).val j

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every row of `deleteZeroRows W` has at least one nonzero entry. -/
theorem deleteZeroRows_hasNoZeroRow {m k : ℕ} (W : Matrix (Fin m) (Fin k) K) :
    HasNoZeroRow (deleteZeroRows W) := by
  intro i
  exact (mem_nonzeroRowFinset_iff W (nonzeroRowEquiv W i).val).mp (nonzeroRowEquiv W i).property

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Deleting identically zero rows of `W` preserves the kernel of `W.mulVecLin` and hence preserves
the rank of `W`. -/
theorem deleteZeroRows_rank {m k : ℕ} (W : Matrix (Fin m) (Fin k) K) :
    (deleteZeroRows W).rank = W.rank := by
  have hker : LinearMap.ker (deleteZeroRows W).mulVecLin = LinearMap.ker W.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      ext r
      by_cases hr : ∃ j : Fin k, W r j ≠ 0
      · have hmem : r ∈ nonzeroRowFinset W := (mem_nonzeroRowFinset_iff W r).mpr hr
        let idx := (nonzeroRowEquiv W).symm ⟨r, hmem⟩
        have hidx : (nonzeroRowEquiv W idx).val = r := by
          simp [idx]
        have hv := congrFun h idx
        simpa [deleteZeroRows, Matrix.mulVec, dotProduct, hidx] using hv
      · push Not at hr
        simp [Matrix.mulVec, dotProduct, hr]
    · intro h
      ext i
      have hv := congrFun h (nonzeroRowEquiv W i).val
      simpa [deleteZeroRows, Matrix.mulVec, dotProduct] using hv
  have h1 := LinearMap.finrank_range_add_finrank_ker (deleteZeroRows W).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  rw [hker] at h1
  have hfr : Module.finrank K (LinearMap.range (deleteZeroRows W).mulVecLin) =
      Module.finrank K (LinearMap.range W.mulVecLin) := by omega
  simpa [Matrix.rank] using hfr

omit [IsStrictOrderedRing K] in
/-- Deleting identically zero rows of `W` preserves entrywise nonnegativity of `W * H`. -/
theorem deleteZeroRows_mul_nonneg {m k n : ℕ}
    (W : Matrix (Fin m) (Fin k) K) (H : Matrix (Fin k) (Fin n) K)
    (hnn : EntrywiseNonneg (W * H)) :
    EntrywiseNonneg (deleteZeroRows W * H) := by
  intro i j
  have := hnn (nonzeroRowEquiv W i).val j
  simpa [deleteZeroRows, Matrix.mul_apply] using this

omit [IsStrictOrderedRing K] in
/-- Deleting identically zero rows of `W` preserves `HasP1Solution`. -/
theorem deleteZeroRows_hasP1Solution_iff {m k n : ℕ}
    (W : Matrix (Fin m) (Fin k) K) (H : Matrix (Fin k) (Fin n) K) :
    HasP1Solution (deleteZeroRows W) H ↔ HasP1Solution W H := by
  constructor
  · rintro ⟨Q, hQ, hWQ, hQH⟩
    refine ⟨Q, hQ, ?_, hQH⟩
    intro r j
    by_cases hr : ∃ c : Fin k, W r c ≠ 0
    · have hmem : r ∈ nonzeroRowFinset W := (mem_nonzeroRowFinset_iff W r).mpr hr
      let idx := (nonzeroRowEquiv W).symm ⟨r, hmem⟩
      have hidx : (nonzeroRowEquiv W idx).val = r := by simp [idx]
      have := hWQ idx j
      simpa [deleteZeroRows, Matrix.mul_apply, hidx] using this
    · push Not at hr
      simp [Matrix.mul_apply, hr]
  · rintro ⟨Q, hQ, hWQ, hQH⟩
    refine ⟨Q, hQ, ?_, hQH⟩
    intro i j
    have := hWQ (nonzeroRowEquiv W i).val j
    simpa [deleteZeroRows, Matrix.mul_apply] using this

/-- If `W₁` has no identically zero row, `H₀` has full row rank `k`, and `W₁ * H₀ ≥ 0`, then every
row sum `((W₁ * H₀) *ᵥ allOnesVec n) i` is strictly positive. -/
theorem rowSum_pos_of_noZeroRow {m k n : ℕ}
    (W₁ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K)
    (hno0 : HasNoZeroRow W₁) (hH : H₀.rank = k) (hnn : EntrywiseNonneg (W₁ * H₀)) :
    ∀ i : Fin m, 0 < ((W₁ * H₀) *ᵥ allOnesVec n) i := by
  intro i
  have hge : 0 ≤ ((W₁ * H₀) *ᵥ allOnesVec n) i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun c _ => by simpa [allOnesVec] using hnn i c
  refine lt_of_le_of_ne hge ?_
  intro hzero
  have hsum0 : ∑ c : Fin n, (W₁ * H₀) i c = 0 := by
    simpa [Matrix.mulVec, dotProduct, allOnesVec] using hzero.symm
  have hrow0 : ∀ c : Fin n, (W₁ * H₀) i c = 0 := by
    intro c
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hnn i x).mp hsum0 c (Finset.mem_univ c)
  obtain ⟨R, hR⟩ := exists_right_inv_of_rank_eq H₀ hH
  obtain ⟨j₀, hj₀⟩ := hno0 i
  have hWrow : W₁ i j₀ = 0 := by
    have hmul : (W₁ * H₀ * R) i j₀ = W₁ i j₀ := by
      rw [Matrix.mul_assoc, hR, Matrix.mul_one]
    rw [← hmul, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => by simp [hrow0 c]
  exact hj₀ hWrow

/-- Under the hypotheses of `P1` after zero-row deletion (`k ≥ 1`, `W₁.rank = k`, `H₀.rank = k`,
`HasNoZeroRow W₁`, `W₁ * H₀ ≥ 0`), the vector `H₀ *ᵥ allOnesVec n` has at least one nonzero entry. -/
theorem exists_pivot_of_noZeroRow {m k n : ℕ}
    (W₁ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K)
    (hk : 1 ≤ k) (hW : W₁.rank = k) (hH : H₀.rank = k)
    (hno0 : HasNoZeroRow W₁) (hnn : EntrywiseNonneg (W₁ * H₀)) :
    ∃ p : Fin k, (H₀ *ᵥ allOnesVec n) p ≠ 0 := by
  have hm : 1 ≤ m := by
    have := Matrix.rank_le_height W₁
    omega
  let i₀ : Fin m := ⟨0, hm⟩
  have hpos : 0 < ((W₁ * H₀) *ᵥ allOnesVec n) i₀ :=
    rowSum_pos_of_noZeroRow W₁ H₀ hno0 hH hnn i₀
  by_contra hall
  push Not at hall
  have hvec0 : H₀ *ᵥ allOnesVec n = 0 := funext hall
  have : ((W₁ * H₀) *ᵥ allOnesVec n) i₀ = 0 := by
    rw [← Matrix.mulVec_mulVec, hvec0, Matrix.mulVec_zero, Pi.zero_apply]
  linarith

/-- **Vavasis (2009) Theorem 2 (`P1 → RestrictedP1`):** Every valid `P1` instance `(W₀, H₀)`
constructively reduces via zero-row deletion, explicit permutation-and-shear `qHat`, and positive
diagonal rescaling to a `RestrictedP1` instance `(W₂, H₂)` preserving yes-instances. -/
theorem vavasis_theorem2_p1_to_restrictedP1 {m k n : ℕ}
    (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K)
    (hinst : P1Instance W₀ H₀) :
    ∃ (m' : ℕ) (W₂ : Matrix (Fin m') (Fin k) K) (H₂ : Matrix (Fin k) (Fin n) K),
      RestrictedP1Instance W₂ H₂ ∧ (HasP1Solution W₂ H₂ ↔ HasP1Solution W₀ H₀) := by
  rcases hinst with ⟨hk, hW, hH, hnn⟩
  let m' := (nonzeroRowFinset W₀).card
  let W₁ : Matrix (Fin m') (Fin k) K := deleteZeroRows W₀
  have hno0 : HasNoZeroRow W₁ := deleteZeroRows_hasNoZeroRow W₀
  have hW₁_rank : W₁.rank = k := by simpa [W₁] using deleteZeroRows_rank W₀ |>.trans hW
  have hW₁_nn : EntrywiseNonneg (W₁ * H₀) := deleteZeroRows_mul_nonneg W₀ H₀ hnn
  have hW₁_sol : HasP1Solution W₁ H₀ ↔ HasP1Solution W₀ H₀ :=
    deleteZeroRows_hasP1Solution_iff W₀ H₀
  have hkpos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  let l : Fin k := ⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩
  obtain ⟨p, hp⟩ := exists_pivot_of_noZeroRow W₁ H₀ hk hW₁_rank hH hno0 hW₁_nn
  let v : Fin k → K := H₀ *ᵥ allOnesVec n
  let Qh : Matrix (Fin k) (Fin k) K := qHat p l v
  let QhI : Matrix (Fin k) (Fin k) K := qHatInv p l v
  have hQh_unit : IsUnit Qh.det := qHat_isUnit_det p l v hp
  have hQh_mul : Qh * QhI = 1 := qHat_mul_qHatInv p l v hp
  have hQhI_mul : QhI * Qh = 1 := qHatInv_mul_qHat p l v hp
  have hQhI_unit : IsUnit QhI.det := by
    have hdet : Qh.det * QhI.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hQh_mul
    exact isUnit_iff_ne_zero.mpr fun h0 => by
      rw [h0, mul_zero] at hdet
      exact zero_ne_one hdet
  have hcol_eq : ∀ i : Fin m', (W₁ * QhI) i l = ((W₁ * H₀) *ᵥ allOnesVec n) i := by
    intro i
    have h1 : (W₁ * QhI) i l = ((W₁ * QhI) *ᵥ Pi.single l 1) i := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single l]
      · simp
      · intro x _ hx
        simp [Pi.single_eq_of_ne hx]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [h1, ← Matrix.mulVec_mulVec, qHatInv_mulVec_single, Matrix.mulVec_mulVec]
  have hrow_pos : ∀ i : Fin m', 0 < ((W₁ * H₀) *ᵥ allOnesVec n) i :=
    rowSum_pos_of_noZeroRow W₁ H₀ hno0 hH hW₁_nn
  let d : Fin m' → K := fun i => (((W₁ * H₀) *ᵥ allOnesVec n) i)⁻¹
  let dInv : Fin m' → K := fun i => ((W₁ * H₀) *ᵥ allOnesVec n) i
  have hd_pos : ∀ i, 0 < d i := fun i => inv_pos.mpr (hrow_pos i)
  have hdInv_pos : ∀ i, 0 < dInv i := hrow_pos
  have hD_mul : Matrix.diagonal dInv * Matrix.diagonal d = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [d, dInv, mul_inv_cancel₀ (hrow_pos i).ne']
    · simp [hij]
  let W₂ : Matrix (Fin m') (Fin k) K := Matrix.diagonal d * (W₁ * QhI)
  let H₂ : Matrix (Fin k) (Fin n) K := Qh * H₀
  have hW₂_rank : W₂.rank = k := by
    have hle : W₂.rank ≤ k := by simpa using Matrix.rank_le_width W₂
    have hge : k ≤ W₂.rank := by
      have hrec : Matrix.diagonal dInv * W₂ * Qh = W₁ := by
        calc
          Matrix.diagonal dInv * W₂ * Qh
              = (Matrix.diagonal dInv * Matrix.diagonal d) * (W₁ * (QhI * Qh)) := by
                change Matrix.diagonal dInv * (Matrix.diagonal d * (W₁ * QhI)) * Qh = _
                simp only [Matrix.mul_assoc]
          _ = (1 : Matrix (Fin m') (Fin m') K) * (W₁ * (1 : Matrix (Fin k) (Fin k) K)) := by
                rw [hD_mul, hQhI_mul]
          _ = W₁ := by rw [Matrix.one_mul, Matrix.mul_one]
      calc
        k = W₁.rank := hW₁_rank.symm
        _ = (Matrix.diagonal dInv * W₂ * Qh).rank := by rw [hrec]
        _ ≤ (Matrix.diagonal dInv * W₂).rank := Matrix.rank_mul_le_left _ _
        _ ≤ W₂.rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle hge
  have hH₂_rank : H₂.rank = k := by
    have hle : H₂.rank ≤ k := by simpa using Matrix.rank_le_height H₂
    have hge : k ≤ H₂.rank := by
      have hrec : QhI * H₂ = H₀ := by
        calc
          QhI * H₂ = (QhI * Qh) * H₀ := by rw [← Matrix.mul_assoc]
          _ = H₀ := by rw [hQhI_mul, Matrix.one_mul]
      calc
        k = H₀.rank := hH.symm
        _ = (QhI * H₂).rank := by rw [hrec]
        _ ≤ H₂.rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle hge
  have hW₂H₂ : W₂ * H₂ = Matrix.diagonal d * (W₁ * H₀) := by
    calc
      W₂ * H₂ = Matrix.diagonal d * (W₁ * (QhI * Qh) * H₀) := by
        change Matrix.diagonal d * (W₁ * QhI) * (Qh * H₀) = _
        rw [Matrix.mul_assoc (Matrix.diagonal d), Matrix.mul_assoc W₁,
          ← Matrix.mul_assoc QhI, ← Matrix.mul_assoc W₁]
      _ = Matrix.diagonal d * (W₁ * H₀) := by rw [hQhI_mul, Matrix.mul_one]
  have hW₂H₂_nn : EntrywiseNonneg (W₂ * H₂) := by
    rw [hW₂H₂]
    exact entrywiseNonneg_diagonal_mul (fun i => (hd_pos i).le) hW₁_nn
  have hlast : ∀ (hk' : 0 < k) (i : Fin m'),
      W₂ i ⟨k - 1, Nat.sub_lt hk' Nat.zero_lt_one⟩ = 1 := by
    intro _ i
    change (Matrix.diagonal d * (W₁ * QhI)) i l = 1
    rw [Matrix.diagonal_mul, hcol_eq i]
    exact inv_mul_cancel₀ (hrow_pos i).ne'
  have hsol_iff : HasP1Solution W₂ H₂ ↔ HasP1Solution W₁ H₀ := by
    constructor
    · rintro ⟨Q', hQ'unit, hW₂Q', hQ'H₂⟩
      let Q : Matrix (Fin k) (Fin k) K := Q' * Qh
      have hQunit : IsUnit Q.det := by
        rw [Matrix.det_mul]
        exact hQ'unit.mul hQh_unit
      have hQinv : Q⁻¹ = QhI * Q'⁻¹ := by
        have hmul : Q * (QhI * Q'⁻¹) = 1 := by
          calc
            Q * (QhI * Q'⁻¹) = Q' * (Qh * QhI) * Q'⁻¹ := by
              change (Q' * Qh) * (QhI * Q'⁻¹) = _
              rw [Matrix.mul_assoc Q', ← Matrix.mul_assoc Qh, ← Matrix.mul_assoc Q']
            _ = Q' * Q'⁻¹ := by rw [hQh_mul, Matrix.mul_one]
            _ = 1 := Matrix.mul_nonsing_inv Q' hQ'unit
        calc
          Q⁻¹ = Q⁻¹ * (Q * (QhI * Q'⁻¹)) := by rw [hmul, Matrix.mul_one]
          _ = (Q⁻¹ * Q) * (QhI * Q'⁻¹) := by rw [← Matrix.mul_assoc]
          _ = QhI * Q'⁻¹ := by rw [Matrix.nonsing_inv_mul Q hQunit, Matrix.one_mul]
      have hW₁Q : Matrix.diagonal dInv * (W₂ * Q'⁻¹) = W₁ * Q⁻¹ := by
        calc
          Matrix.diagonal dInv * (W₂ * Q'⁻¹)
              = (Matrix.diagonal dInv * Matrix.diagonal d) * (W₁ * (QhI * Q'⁻¹)) := by
                change Matrix.diagonal dInv * ((Matrix.diagonal d * (W₁ * QhI)) * Q'⁻¹) = _
                simp only [Matrix.mul_assoc]
          _ = W₁ * Q⁻¹ := by rw [hD_mul, Matrix.one_mul, ← hQinv]
      have hQH₀ : Q * H₀ = Q' * H₂ := by
        change (Q' * Qh) * H₀ = Q' * (Qh * H₀)
        rw [Matrix.mul_assoc]
      exact ⟨Q, hQunit,
        hW₁Q ▸ entrywiseNonneg_diagonal_mul (fun i => (hdInv_pos i).le) hW₂Q',
        hQH₀.symm ▸ hQ'H₂⟩
    · rintro ⟨Q, hQunit, hW₁Q, hQH₀⟩
      let Q' : Matrix (Fin k) (Fin k) K := Q * QhI
      have hQ'unit : IsUnit Q'.det := by
        rw [Matrix.det_mul]
        exact hQunit.mul hQhI_unit
      have hQ'inv : Q'⁻¹ = Qh * Q⁻¹ := by
        have hmul : Q' * (Qh * Q⁻¹) = 1 := by
          calc
            Q' * (Qh * Q⁻¹) = Q * (QhI * Qh) * Q⁻¹ := by
              change (Q * QhI) * (Qh * Q⁻¹) = _
              rw [Matrix.mul_assoc Q, ← Matrix.mul_assoc QhI, ← Matrix.mul_assoc Q]
            _ = Q * Q⁻¹ := by rw [hQhI_mul, Matrix.mul_one]
            _ = 1 := Matrix.mul_nonsing_inv Q hQunit
        calc
          Q'⁻¹ = Q'⁻¹ * (Q' * (Qh * Q⁻¹)) := by rw [hmul, Matrix.mul_one]
          _ = (Q'⁻¹ * Q') * (Qh * Q⁻¹) := by rw [← Matrix.mul_assoc]
          _ = Qh * Q⁻¹ := by rw [Matrix.nonsing_inv_mul Q' hQ'unit, Matrix.one_mul]
      have hW₂Q' : W₂ * Q'⁻¹ = Matrix.diagonal d * (W₁ * Q⁻¹) := by
        calc
          W₂ * Q'⁻¹ = Matrix.diagonal d * (W₁ * (QhI * Qh) * Q⁻¹) := by
            change Matrix.diagonal d * (W₁ * QhI) * Q'⁻¹ = _
            rw [hQ'inv, Matrix.mul_assoc (Matrix.diagonal d), Matrix.mul_assoc W₁,
              ← Matrix.mul_assoc QhI, ← Matrix.mul_assoc W₁]
          _ = Matrix.diagonal d * (W₁ * Q⁻¹) := by rw [hQhI_mul, Matrix.mul_one]
      have hQ'H₂ : Q' * H₂ = Q * H₀ := by
        calc
          Q' * H₂ = Q * (QhI * Qh) * H₀ := by
            change (Q * QhI) * (Qh * H₀) = _
            rw [Matrix.mul_assoc Q, ← Matrix.mul_assoc QhI, ← Matrix.mul_assoc Q]
          _ = Q * H₀ := by rw [hQhI_mul, Matrix.mul_one]
      exact ⟨Q', hQ'unit,
        hW₂Q'.symm ▸ entrywiseNonneg_diagonal_mul (fun i => (hd_pos i).le) hW₁Q,
        hQ'H₂.symm ▸ hQH₀⟩
  exact ⟨m', W₂, H₂, ⟨⟨hk, hW₂_rank, hH₂_rank, hW₂H₂_nn⟩, hlast⟩, hsol_iff.trans hW₁_sol⟩

omit [IsStrictOrderedRing K] in
/-- **Vavasis (2009) Theorem 2 (`RestrictedP1 → P1`):** Every `RestrictedP1` instance is already a
`P1` instance with identical solution predicate. -/
theorem vavasis_theorem2_restrictedP1_to_p1 {m k n : ℕ}
    (W₀ : Matrix (Fin m) (Fin k) K) (H₀ : Matrix (Fin k) (Fin n) K)
    (hinst : RestrictedP1Instance W₀ H₀) :
    P1Instance W₀ H₀ :=
  hinst.1

end Theorem2

/-! ## Section 4: Ranks 1 and 2 Exact NMF Solvability and Unbounded-Ray Witness -/

section RankOneAndTwo

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every rank-`1` `RestrictedP1` instance is unconditionally solvable (via `Q = 1`). -/
theorem restrictedP1_rank1_hasSolution {m n : ℕ}
    (W₀ : Matrix (Fin m) (Fin 1) K) (H₀ : Matrix (Fin 1) (Fin n) K)
    (hinst : RestrictedP1Instance W₀ H₀) :
    HasP1Solution W₀ H₀ := by
  rcases hinst with ⟨⟨_, hW, _, hnn⟩, hlast⟩
  have hm : 1 ≤ m := by
    have := Matrix.rank_le_height W₀
    omega
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) K)⁻¹ = 1 := by
    calc
      (1 : Matrix (Fin 1) (Fin 1) K)⁻¹
          = (1 : Matrix (Fin 1) (Fin 1) K)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = 1 := Matrix.nonsing_inv_mul 1 (by simp)
  refine ⟨1, by simp, ?_, ?_⟩
  · intro i j
    fin_cases j
    have h1 : W₀ i 0 = 1 := hlast Nat.zero_lt_one i
    rw [h1inv, Matrix.mul_one]
    change 0 ≤ W₀ i 0
    rw [h1]
    exact zero_le_one
  · intro i j
    fin_cases i
    have h1 : W₀ ⟨0, hm⟩ 0 = 1 := hlast Nat.zero_lt_one ⟨0, hm⟩
    have hprod := hnn ⟨0, hm⟩ j
    rw [Matrix.mul_apply, Fin.sum_univ_one, h1, one_mul] at hprod
    simpa using hprod

/-- Every entrywise nonnegative matrix of rank `1` over a linearly ordered field admits an exact
rank-`1` nonnegative matrix factorization. -/
theorem vavasis_rank1_hasExactNMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (hinst : ExactNMFInstance A 1) :
    HasExactNMF A 1 := by
  obtain ⟨W₀, H₀, hp1, _, hiff1⟩ := vavasis_theorem1_exactNMF_to_p1 A hinst
  obtain ⟨m', W₂, H₂, hrest, hiff2⟩ := vavasis_theorem2_p1_to_restrictedP1 W₀ H₀ hp1
  exact hiff1.mpr (hiff2.mp (restrictedP1_rank1_hasSolution W₂ H₂ hrest))

/-- Every rank-`2` `RestrictedP1` instance is unconditionally solvable via the bounded `1`-simplex
`T = conv{min S, max S}` spanned by the minimum and maximum first coordinates of `W₀`. -/
theorem restrictedP1_rank2_hasSolution {m n : ℕ}
    (W₀ : Matrix (Fin m) (Fin 2) K) (H₀ : Matrix (Fin 2) (Fin n) K)
    (hinst : RestrictedP1Instance W₀ H₀) :
    HasP1Solution W₀ H₀ := by
  rcases hinst with ⟨⟨_, hW, _, hnn⟩, hlast⟩
  have hm : 2 ≤ m := by
    have := Matrix.rank_le_height W₀
    omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let x : Fin m → K := fun i => W₀ i 0
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ x hne
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ x hne
  have hle_mm : x iMin ≤ x iMax := hiMin iMax (Finset.mem_univ _)
  have hne_mm : x iMin ≠ x iMax := by
    intro heq
    have hconst : ∀ i : Fin m, W₀ i 0 = x iMin := by
      intro i
      exact le_antisymm (heq ▸ hiMax i (Finset.mem_univ _)) (hiMin i (Finset.mem_univ _))
    have h1 : ∀ i : Fin m, W₀ i 1 = 1 := fun i => hlast (by omega) i
    let v : Fin 2 → K := ![1, -x iMin]
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [v] at this
    have hv_ker : W₀ *ᵥ v = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [v, hconst i, h1 i]
    have hker_ne_zero : Module.finrank K (LinearMap.ker W₀.mulVecLin) ≠ 0 := by
      intro h0
      have hbot := Submodule.finrank_eq_zero.mp h0
      have hv_mem : v ∈ LinearMap.ker W₀.mulVecLin := by
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv_ker
      rw [hbot] at hv_mem
      have hv0 : v = 0 := by simpa using hv_mem
      exact hv_ne hv0
    have hsum := LinearMap.finrank_range_add_finrank_ker W₀.mulVecLin
    have hr : Module.finrank K (LinearMap.range W₀.mulVecLin) = 2 := by simpa [Matrix.rank] using hW
    have hdom : Module.finrank K (Fin 2 → K) = 2 := by simp
    omega
  have hlt : x iMin < x iMax := lt_of_le_of_ne hle_mm hne_mm
  let a : K := x iMin
  let b : K := x iMax
  have hba : 0 < b - a := sub_pos.mpr hlt
  let Q : Matrix (Fin 2) (Fin 2) K := !![a, 1; b, 1]
  let Qinv : Matrix (Fin 2) (Fin 2) K := (b - a)⁻¹ • !![-1, 1; b, -a]
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hba.ne'] <;> ring
  have hQunit : IsUnit Q.det := by
    have hdet : Q.det * Qinv.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hQQinv
    exact isUnit_iff_ne_zero.mpr fun h0 => by
      rw [h0, zero_mul] at hdet
      exact zero_ne_one hdet
  have hQinv_eq : Q⁻¹ = Qinv := by
    calc
      Q⁻¹ = Q⁻¹ * (Q * Qinv) := by rw [hQQinv, Matrix.mul_one]
      _ = (Q⁻¹ * Q) * Qinv := by rw [Matrix.mul_assoc]
      _ = Qinv := by rw [Matrix.nonsing_inv_mul Q hQunit, Matrix.one_mul]
  refine ⟨Q, hQunit, ?_, ?_⟩
  · rw [hQinv_eq]
    intro i j
    have h1 : W₀ i 1 = 1 := hlast (by omega) i
    have hmin_i : a ≤ W₀ i 0 := hiMin i (Finset.mem_univ _)
    have hmax_i : W₀ i 0 ≤ b := hiMax i (Finset.mem_univ _)
    fin_cases j
    · simp only [Qinv, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h1]
      have heq : W₀ i 0 * ((b - a)⁻¹ * ![-1, 1] 0) + 1 * ((b - a)⁻¹ * ![b, -a] 0) =
          (b - a)⁻¹ * (b - W₀ i 0) := by
        simp; ring
      change 0 ≤ W₀ i 0 * ((b - a)⁻¹ * ![-1, 1] 0) + 1 * ((b - a)⁻¹ * ![b, -a] 0)
      rw [heq]
      exact mul_nonneg (inv_nonneg.mpr hba.le) (sub_nonneg.mpr hmax_i)
    · simp only [Qinv, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h1]
      have heq : W₀ i 0 * ((b - a)⁻¹ * ![-1, 1] 1) + 1 * ((b - a)⁻¹ * ![b, -a] 1) =
          (b - a)⁻¹ * (W₀ i 0 - a) := by
        simp; ring
      change 0 ≤ W₀ i 0 * ((b - a)⁻¹ * ![-1, 1] 1) + 1 * ((b - a)⁻¹ * ![b, -a] 1)
      rw [heq]
      exact mul_nonneg (inv_nonneg.mpr hba.le) (sub_nonneg.mpr hmin_i)
  · intro i j
    have h1Min : W₀ iMin 1 = 1 := hlast (by omega) iMin
    have h1Max : W₀ iMax 1 = 1 := hlast (by omega) iMax
    fin_cases i
    · have hprod := hnn iMin j
      rw [Matrix.mul_apply, Fin.sum_univ_two, h1Min] at hprod
      simpa [Q, a, x, Matrix.mul_apply, Fin.sum_univ_two] using hprod
    · have hprod := hnn iMax j
      rw [Matrix.mul_apply, Fin.sum_univ_two, h1Max] at hprod
      simpa [Q, b, x, Matrix.mul_apply, Fin.sum_univ_two] using hprod

/-- **Vavasis (2009) Rank-2 Corollary (Repaired via `conv{min S, max S}`):** Every entrywise
nonnegative matrix of rank `2` over a linearly ordered field admits an exact rank-`2` nonnegative
matrix factorization. -/
theorem vavasis_rank2_hasExactNMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (hinst : ExactNMFInstance A 2) :
    HasExactNMF A 2 := by
  obtain ⟨W₀, H₀, hp1, _, hiff1⟩ := vavasis_theorem1_exactNMF_to_p1 A hinst
  obtain ⟨m', W₂, H₂, hrest, hiff2⟩ := vavasis_theorem2_p1_to_restrictedP1 W₀ H₀ hp1
  exact hiff1.mpr (hiff2.mp (restrictedP1_rank2_hasSolution W₂ H₂ hrest))

/-- Explicit `3 × 2` factor `W₀` for the unbounded-ray rank-`2` refutation witness: points
`S = {0, 1, 2}` with all-ones last column. -/
def nc3W0 (K : Type*) [Field K] : Matrix (Fin 3) (Fin 2) K :=
  !![0, 1; 1, 1; 2, 1]

/-- Explicit `2 × 2` factor `H₀` for the unbounded-ray rank-`2` refutation witness, encoding
`P = {x : x + 1 ≥ 0 ∧ x ≥ 0} = [0, ∞)`. -/
def nc3H0 (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![1, 1; 1, 0]

/-- The `1`-dimensional polyhedron `P = {x ∈ K¹ | H₀ᵀ [x; 1] ≥ 0}` induced by `(nc3W0, nc3H0)`. -/
def nc3Polyhedron (K : Type*) [Field K] [LinearOrder K] : Set (Fin 1 → K) :=
  {x | ∀ j : Fin 2, 0 ≤ nc3H0 K 0 j * x 0 + nc3H0 K 1 j}

/-- `(nc3W0 K, nc3H0 K)` is a valid rank-`2` `RestrictedP1` instance. -/
theorem nc3_restrictedP1 : RestrictedP1Instance (nc3W0 K) (nc3H0 K) := by
  have hHdet : (nc3H0 K).det = -1 := by
    simp [nc3H0, Matrix.det_fin_two]
  have hHrk : (nc3H0 K).rank = 2 :=
    (isUnit_det_iff_rank_eq (nc3H0 K)).mp (by rw [hHdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hWrk : (nc3W0 K).rank = 2 := by
    have hle : (nc3W0 K).rank ≤ 2 := by simpa using Matrix.rank_le_width (nc3W0 K)
    let L : Matrix (Fin 2) (Fin 3) K := !![-1, 1, 0; 1, 0, 0]
    have hLW : L * nc3W0 K = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L, nc3W0, Matrix.mul_apply, Fin.sum_univ_three]
    have hge : 2 ≤ (nc3W0 K).rank := by
      calc
        2 = (1 : Matrix (Fin 2) (Fin 2) K).rank := by simp
        _ = (L * nc3W0 K).rank := by rw [hLW]
        _ ≤ (nc3W0 K).rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle hge
  have hnn : EntrywiseNonneg (nc3W0 K * nc3H0 K) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [nc3W0, nc3H0, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals positivity
  refine ⟨⟨by omega, hWrk, hHrk, hnn⟩, ?_⟩
  intro _ i
  fin_cases i <;> simp [nc3W0]

/-- The `1`-dimensional polyhedron `nc3Polyhedron K` equals the half-line `{x | 0 ≤ x 0}`. -/
theorem nc3_polyhedron_eq_nonneg :
    nc3Polyhedron K = {x : Fin 1 → K | 0 ≤ x 0} := by
  ext x
  simp only [nc3Polyhedron, Set.mem_ofPred_eq, Fin.forall_fin_two, nc3H0, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, add_zero]
  constructor
  · intro h; exact h.2
  · intro hx; exact ⟨by linarith, hx⟩

/-- `nc3Polyhedron K` is unbounded above. -/
theorem nc3_polyhedron_unbounded : ∀ M : K, ∃ x ∈ nc3Polyhedron K, M < x 0 := by
  intro M
  refine ⟨fun _ => max 0 (M + 1), ?_, ?_⟩
  · rw [nc3_polyhedron_eq_nonneg]
    exact le_max_left 0 (M + 1)
  · exact lt_of_lt_of_le (lt_add_one M) (le_max_right 0 (M + 1))

/-- **Refutation of literal rank-`2` `"T = P"` claim:** `nc3Polyhedron K` is NOT equal to any
bounded `1`-simplex `conv{a, b}`. -/
theorem nc3_polyhedron_not_simplex :
    ¬ ∃ (a b : Fin 1 → K), nc3Polyhedron K = convexHull K ({a, b} : Set (Fin 1 → K)) := by
  rintro ⟨a, b, heq⟩
  obtain ⟨x, hxP, hgt⟩ := nc3_polyhedron_unbounded (max (a 0) (b 0))
  rw [heq] at hxP
  let M : K := max (a 0) (b 0)
  have hsub : convexHull K ({a, b} : Set (Fin 1 → K)) ⊆ {y : Fin 1 → K | y 0 ≤ M} := by
    refine convexHull_min ?_ ?_
    · intro y hy
      rcases hy with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · intro y hy z hz α β hα hβ hαβ
      change α * y 0 + β * z 0 ≤ M
      have h1 : α * y 0 ≤ α * M := mul_le_mul_of_nonneg_left hy hα
      have h2 : β * z 0 ≤ β * M := mul_le_mul_of_nonneg_left hz hβ
      calc
        α * y 0 + β * z 0 ≤ α * M + β * M := add_le_add h1 h2
        _ = (α + β) * M := by ring
        _ = M := by rw [hαβ, one_mul]
  have hle : x 0 ≤ M := hsub hxP
  linarith

/-- The repaired bounded `1`-simplex `T = conv{0, 2} ⊂ nc3Polyhedron K` covers all three points
`S = {0, 1, 2}` and witnesses `HasExactNMF (nc3W0 K * nc3H0 K) 2`. -/
theorem nc3_repaired_simplex_solves :
    let a : Fin 1 → K := ![0]
    let b : Fin 1 → K := ![2]
    a ∈ nc3Polyhedron K ∧ b ∈ nc3Polyhedron K ∧
      (∀ i : Fin 3, (fun _ => nc3W0 K i 0) ∈ convexHull K ({a, b} : Set (Fin 1 → K))) ∧
      HasExactNMF (nc3W0 K * nc3H0 K) 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nc3_polyhedron_eq_nonneg]; norm_num
  · rw [nc3_polyhedron_eq_nonneg]; norm_num
  · intro i
    have hmem_pair (c : K) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
        (1 - c) • (![0] : Fin 1 → K) + c • (![2] : Fin 1 → K) ∈
          convexHull K ({(![0] : Fin 1 → K), ![2]} : Set (Fin 1 → K)) :=
      (convex_convexHull K _)
        (subset_convexHull K _ (Set.mem_insert _ _))
        (subset_convexHull K _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)
    fin_cases i
    · convert hmem_pair 0 (by norm_num) (by norm_num) using 1
      ext j; fin_cases j; simp [nc3W0]
    · convert hmem_pair (1 / 2) (by norm_num) (by norm_num) using 1
      ext j; fin_cases j; simp [nc3W0]
    · convert hmem_pair 1 (by norm_num) (by norm_num) using 1
      ext j; fin_cases j; simp [nc3W0]
  · have hinst := nc3_restrictedP1 (K := K)
    exact (vavasis_theorem1_p1_iff_exactNMF (nc3W0 K) (nc3H0 K) hinst.1).2.mpr
      (restrictedP1_rank2_hasSolution (nc3W0 K) (nc3H0 K) hinst)

end RankOneAndTwo

/-! ## Section 5: Binary Codec and Decision Languages `exactNMFWord` / `exactNMFWordRat` -/

section BinaryExactNMFCodec

open PNP.SATCertificate

/-- LSB-first binary bit expansion of `v : Nat` (`0 ↦ []`, `v > 0 ↦` `Nat.log 2 v + 1` bits). -/
def binBits (v : Nat) : Word :=
  if v = 0 then []
  else (List.range (Nat.log 2 v + 1)).map fun i => ((v / 2 ^ i) % 2 == 1)

/-- Self-delimiting binary encoding of a natural number: `unary (binBits v).length ++ binBits v`. -/
def encodeNatBin (v : Nat) : Word :=
  unary (binBits v).length ++ binBits v

/-- Decode an LSB-first bit list into a natural number. -/
def decodeBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeBits bs

/-- Parse one self-delimiting binary natural number from the front of `xs`. -/
def parseNatBin (xs : Word) : Option (Nat × Word) := do
  let (len, rest) ← parseUnary xs
  if len ≤ rest.length then some (decodeBits (rest.take len), rest.drop len) else none

/-- `decodeBits (binBits v) = v` for every natural number `v`. -/
theorem decodeBits_binBits (v : Nat) : decodeBits (binBits v) = v := by
  have hmod : ∀ (k x : Nat),
      decodeBits ((List.range k).map fun i => ((x / 2 ^ i) % 2 == 1)) = x % 2 ^ k := by
    intro k; induction k with
    | zero => intro x; simp [decodeBits, Nat.mod_one]
    | succ k ih =>
        intro x
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, decodeBits]
        have hmap : ((List.range k).map ((fun i => ((x / 2 ^ i) % 2 == 1)) ∘ (· + 1))) =
            (List.range k).map fun i => (((x / 2) / 2 ^ i) % 2 == 1) :=
          List.map_congr_left fun i _ => by simp only [Function.comp_apply, Nat.pow_succ', Nat.div_div_eq_div_mul]
        rw [hmap, ih (x / 2)]
        have hbit : (if ((x / 2 ^ 0) % 2 == 1) = true then 1 else 0) = x % 2 := by
          simp only [Nat.pow_zero, Nat.div_one, beq_iff_eq]; split_ifs <;> omega
        rw [hbit, Nat.pow_succ']
        have h1 := Nat.div_add_mod x 2; have h2 := Nat.div_add_mod (x / 2) (2 ^ k)
        have hlt : x % 2 + 2 * ((x / 2) % 2 ^ k) < 2 * 2 ^ k := by
          have := Nat.mod_lt x (by decide : 0 < 2)
          have := Nat.mod_lt (x / 2) (Nat.two_pow_pos k); omega
        have heq : x = 2 * 2 ^ k * ((x / 2) / 2 ^ k) + (x % 2 + 2 * ((x / 2) % 2 ^ k)) := by linarith
        symm; conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  unfold binBits; split_ifs with hv
  · simp [hv, decodeBits]
  · rw [hmod, Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) v)]

/-- `parseNatBin` is an exact left inverse to `encodeNatBin` on arbitrary suffixes. -/
theorem parseNatBin_encodeNatBin_append (v : Nat) (rest : Word) :
    parseNatBin (encodeNatBin v ++ rest) = some (v, rest) := by
  simp only [parseNatBin, encodeNatBin, List.append_assoc, bind, Option.bind, parseUnary_append,
    List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left, decodeBits_binBits]

/-- Bit-length bound for `encodeNatBin v`: at most `2 * v + 3` bits (in fact `O(log(v + 2))`). -/
theorem encodeNatBin_length_le (v : Nat) : (encodeNatBin v).length ≤ 2 * v + 3 := by
  have hlog : Nat.log 2 v ≤ v := Nat.log_le_self 2 v
  by_cases hv : v = 0
  · simp [encodeNatBin, binBits, hv, unary_length]
  · simp [encodeNatBin, binBits, hv, unary_length]; omega

/-- Parse exactly `cnt` self-delimiting binary natural numbers from `xs`. -/
def parseNatBinList : Nat → Word → Option (List Nat × Word)
  | 0, xs => some ([], xs)
  | cnt + 1, xs => do
      let (v, r1) ← parseNatBin xs
      let (vs, r2) ← parseNatBinList cnt r1
      pure (v :: vs, r2)

/-- `parseNatBinList` recovers `ns` from `ns.flatMap encodeNatBin ++ rest`. -/
theorem parseNatBinList_flatMap_append (ns : List Nat) (rest : Word) :
    parseNatBinList ns.length (ns.flatMap encodeNatBin ++ rest) = some (ns, rest) := by
  induction ns with
  | nil => simp [parseNatBinList]
  | cons v ns ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseNatBinList,
        bind, Option.bind, parseNatBin_encodeNatBin_append, ih, pure]

/-- A decoded nonnegative integer-matrix `EXACT NMF` instance `(m, n, k, entries)`. -/
structure NatNMFInstance where
  -- Number of rows `m`.
  m : Nat
  -- Number of columns `n`.
  n : Nat
  -- Target factorization rank `k`.
  k : Nat
  -- Row-major flat entry list of length `m * n`.
  flat : List Nat
  -- Length invariant `flat.length = m * n`.
  hflat : flat.length = m * n

/-- Coerce a `NatNMFInstance` into a `Matrix (Fin I.m) (Fin I.n) K` over any field `K`. -/
def NatNMFInstance.toMatrix (I : NatNMFInstance) (K : Type*) [Field K] :
    Matrix (Fin I.m) (Fin I.n) K :=
  fun r c => (I.flat.getD (r.val * I.n + c.val) 0 : K)

/-- Encode an integer matrix `(m, n, k, rows)` into a self-delimiting binary `Word`. -/
def encodeRawNMF (m n k : Nat) (rows : List (List Nat)) : Word :=
  encodeNatBin m ++ encodeNatBin n ++ encodeNatBin k ++
    rows.flatMap (fun row => row.flatMap encodeNatBin)

/-- Decode a self-delimiting binary `Word` into a `NatNMFInstance`, requiring an empty remainder. -/
def decodeRawNMF (xs : Word) : Option NatNMFInstance := do
  let (m, r1) ← parseNatBin xs
  let (n, r2) ← parseNatBin r1
  let (k, r3) ← parseNatBin r2
  let (flat, r4) ← parseNatBinList (m * n) r3
  if hlen : flat.length = m * n then
    if r4.isEmpty then some ⟨m, n, k, flat, hlen⟩ else none
  else none

/-- `decodeRawNMF` is a left inverse to `encodeRawNMF` whenever `rows` is a rectangular `m × n`
table of natural numbers. -/
theorem decodeRawNMF_encodeRawNMF (m n k : Nat) (rows : List (List Nat))
    (hm : rows.length = m) (hn : ∀ row ∈ rows, row.length = n) :
    ∃ hlen : rows.flatten.length = m * n,
      decodeRawNMF (encodeRawNMF m n k rows) = some ⟨m, n, k, rows.flatten, hlen⟩ := by
  have hflat_len : rows.flatten.length = m * n := by
    induction rows generalizing m with
    | nil => subst hm; simp
    | cons row rs ih =>
        cases m with
        | zero => simp at hm
        | succ m' =>
            simp only [List.length_cons, Nat.succ.injEq] at hm
            rw [List.flatten_cons, List.length_append, hn row (by simp),
              ih m' hm (fun r hr => hn r (List.mem_cons_of_mem _ hr))]; ring
  have hflat_enc : ∀ L : List (List Nat),
      L.flatMap (fun row => row.flatMap encodeNatBin) = L.flatten.flatMap encodeNatBin := by
    intro L; induction L with
    | nil => rfl
    | cons row rs ih => simp only [List.flatMap_cons, List.flatten_cons, List.flatMap_append, ih]
  refine ⟨hflat_len, ?_⟩
  unfold decodeRawNMF encodeRawNMF; rw [hflat_enc rows]
  simp only [List.append_assoc, bind, Option.bind, parseNatBin_encodeNatBin_append]
  have hnil : rows.flatten.flatMap encodeNatBin = rows.flatten.flatMap encodeNatBin ++ [] := by simp
  have hres := parseNatBinList_flatMap_append rows.flatten []
  rw [hflat_len] at hres
  rw [hnil, hres]; simp [hflat_len]

/-- Binary decision language for **Real `EXACT NMF`** (`exactNMFWord`): accepts valid binary
encodings of nonnegative integer matrices `(m, n, k, A)` satisfying `ExactNMFInstance (A : ℝ) k`
and `HasExactNMF (A : ℝ) k`. -/
noncomputable def exactNMFWord (xs : Word) : Bool :=
  letI := Classical.propDecidable
  match decodeRawNMF xs with
  | none => false
  | some I => decide (ExactNMFInstance (I.toMatrix ℝ) I.k ∧ HasExactNMF (I.toMatrix ℝ) I.k)

/-- Binary decision language for **Rational `EXACT NMF`** (`exactNMFWordRat`): accepts valid binary
encodings of nonnegative integer matrices `(m, n, k, A)` satisfying `ExactNMFInstance (A : ℚ) k`
and `HasExactNMF (A : ℚ) k`. -/
noncomputable def exactNMFWordRat (xs : Word) : Bool :=
  letI := Classical.propDecidable
  match decodeRawNMF xs with
  | none => false
  | some I => decide (ExactNMFInstance (I.toMatrix ℚ) I.k ∧ HasExactNMF (I.toMatrix ℚ) I.k)

section PrimrecBinaryCodec
open Primrec

private theorem foldl_count_all {L : List Nat} {P : Nat → Prop} [DecidablePred P] (s : Nat)
    (h : ∀ x ∈ L, P x) :
    L.foldl (fun acc x => if P x then acc + 1 else acc) s = s + L.length := by
  induction L generalizing s with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons, h x (by simp), ↓reduceIte]
      rw [ih (s + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy))]; omega

private theorem foldl_count_none {L : List Nat} {P : Nat → Prop} [DecidablePred P] (s : Nat)
    (h : ∀ x ∈ L, ¬ P x) :
    L.foldl (fun acc x => if P x then acc + 1 else acc) s = s := by
  induction L generalizing s with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, h x (by simp), ↓reduceIte]
      exact ih s (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem natLog2_eq_foldl (v : Nat) :
    Nat.log 2 v =
      (List.range (v + 1)).foldl (fun acc i => if 2 ^ i ≤ v then acc + 1 else acc) 0 - 1 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hlog_le : Nat.log 2 v ≤ v := Nat.log_le_self 2 v
    have hsplit : List.range (v + 1) =
        List.range (Nat.log 2 v + 1) ++
          (List.range (v - Nat.log 2 v)).map (· + (Nat.log 2 v + 1)) := by
      have hlen : Nat.log 2 v + 1 + (v - Nat.log 2 v) = v + 1 := by omega
      conv_lhs => rw [← hlen, List.range_add]
      simp [Nat.add_comm]
    rw [hsplit, List.foldl_append, foldl_count_all 0 (fun i hi => by
      simp only [List.mem_range] at hi
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_log_le_self 2 hv)),
      foldl_count_none _ (fun i hi => by
        simp only [List.mem_map, List.mem_range] at hi
        rcases hi with ⟨j, _, rfl⟩
        exact Nat.not_le_of_lt (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) v)
          (Nat.pow_le_pow_right (by decide) (by omega))))]
    simp

private theorem natLog2_primrec : Primrec (fun v : Nat => Nat.log 2 v) := by
  have hcnt : Primrec (fun v : Nat =>
      (List.range (v + 1)).foldl (fun acc i => if 2 ^ i ≤ v then acc + 1 else acc) 0) :=
    list_foldl (list_range.comp succ) (const 0)
      (Primrec.ite (nat_le.comp (PNP.ClockedDiagonal.pow_primrec.comp (const 2) (snd.comp snd)) fst)
        (succ.comp (fst.comp snd)) (fst.comp snd)).to₂
  exact (nat_sub.comp hcnt (const 1)).of_eq fun v => (natLog2_eq_foldl v).symm

private theorem binBits_primrec : Primrec binBits := by
  have hmap := list_map (list_range.comp (succ.comp natLog2_primrec))
    (Primrec.ite (Primrec.eq.comp
      (nat_mod.comp (nat_div.comp fst (PNP.ClockedDiagonal.pow_primrec.comp (const 2) snd)) (const 2))
      (const 1)) (const true) (const false)).to₂
  refine (Primrec.ite (Primrec.eq.comp Primrec.id (const 0)) (const ([] : Word)) hmap).of_eq fun v => ?_
  simp only [binBits, id]; split_ifs with hv
  · rfl
  · exact List.map_congr_left fun i _ => by
      by_cases h : (v / 2 ^ i) % 2 = 1 <;> simp [h]

private theorem encodeNatBin_primrec : Primrec encodeNatBin :=
  list_append.comp (unary_primrec.comp (list_length.comp binBits_primrec)) binBits_primrec

/-- `encodeRawNMF` is primitive recursive. -/
theorem encodeRawNMF_primrec :
    Primrec (fun a : (Nat × (Nat × Nat)) × List (List Nat) =>
      encodeRawNMF a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  let Dom := (Nat × (Nat × Nat)) × List (List Nat)
  have hf : Primrec (fun a : Dom => a.1) := fst
  have hm := encodeNatBin_primrec.comp (fst.comp hf)
  have hn := encodeNatBin_primrec.comp (fst.comp (snd.comp hf))
  have hk := encodeNatBin_primrec.comp (snd.comp (snd.comp hf))
  have hrows : Primrec (fun a : Dom =>
      a.2.flatMap fun row => row.flatMap encodeNatBin) :=
    list_flatMap snd (list_flatMap snd (encodeNatBin_primrec.comp snd).to₂).to₂
  exact (list_append.comp (list_append.comp (list_append.comp hm hn) hk) hrows).of_eq fun _ => rfl

end PrimrecBinaryCodec

end BinaryExactNMFCodec

end PNP.Vavasis09ExactNMFAndP1Core
